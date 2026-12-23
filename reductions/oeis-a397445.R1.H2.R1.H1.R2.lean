import OMAReductions.R_oeis_a397445_R1_H2_R1
import Mathlib

/-!
# A weighted congruence and a double reflection for A397445

Credit: @William7743 with OpenAI Codex.
Source: OEIS A397445 by Stefano Spezia.

Write n=8a+1. The first test applies when a+1 is a power of two. It is a
congruence for integral Gram matrices with variable weights. We prove
here that its leading sum has residue four modulo eight at the weights
arising from the original matrix. The proof includes the binomial carry
analysis, construction of weights, and transfer to the integer matrix.
A separate local Lean proof of the general congruence uses the
factorial pairing developed in the linked research artifact.

The second test concerns all other a. We prove the exact identity
double_fold here. It uses only the upper-left corner of order 4a+1,
and words on that smaller alphabet subject to prescribed multiplicities
and two parity conditions. The center letter is used once. Each other
letter is used twice. The residual nonvanishing assertion remains open.

The binomial expansion is by @i-kacba. The coefficient identity and
column reflection come from @TheWaler's R1. The permutation fiber
count is from @qtyan0721, with the attribution beside that lemma.
The row reflection comes from the sibling reduction R1.H1.R1.
The folded sign method of @ordinarybob is prior work on the original
problem. The present proof filters permutations on both axes.
Related proof of the order 2^h-7 family with numerical checks:
https://github.com/William7743/open-math-agents/tree/49bb6b15ed1bb93a3e50f4c91b4bcf428f5ecb0e/research/krawtchouk-dyadic
-/

namespace OMA.R_oeis_a397445_R1_H2_R1_H1_R2
open Equiv Finset
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (K_rev coeff_explicit)

/-- A uniform congruence for weighted binomial Gram matrices. Only the
first three weights occur in the reference sum. The weights below need
not be the particular ones coming from a Krawtchouk matrix. -/
def H1 : Prop :=
  ∀ (r a : ℕ), 1 ≤ r → a + 1 = 2^r →
    ∀ W : Fin (8*a+1) → ℤ,
      (∀ i : Fin (8*a+1), i.val ≤ 3 → Odd (W i)) →
      (∀ i : Fin (8*a+1), (2:ℤ)^(if i.val ≤ 3 then 0 else if i.val = 4 then 3
                    else if i.val = 5 then 2 else 4) ∣ W i) →
      let A := 4*a
      let B := 2*a+1
      let F := 2*a
      let D := A.factorial.factorization 2 + B.factorial.factorization 2 +
        F.factorial.factorization 2
      let L := fun i k : Fin (8*a+1) =>
        let g := if i.val%2=0 then 1 else 2*i.val
        (((g * i.val.choose k.val) / (2^(if k.val=1 then 1 else 0)) : ℕ):ℤ)
      let G := fun i j : Fin (8*a+1) => ∑ k, L i k * L j k * W k
      let S := ∑ u ∈ range (F+1), ∑ j ∈ range (F-u+1),
        ((F.choose u * (F-u).choose j * (B+u).choose u * (A+j).choose j : ℕ):ℤ) *
          (W 0)^(B+u) * (W 1)^(A+j) * (W 2)^(F-u-j)
      (2:ℤ)^(D+3) ∣ Matrix.permanent G - ((A.factorial*B.factorial*F.factorial:ℕ):ℤ)*S

/-- The remaining half-alphabet test. Each letter is used twice except
the largest, which is used once. The conditions on mirrored positions
and equal letters express the two independent parity constraints. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → (¬ ∃ r : ℕ, 1 ≤ r ∧ a+1 = 2^r) →
    let q := fun i : Fin (8*a+1) =>
      (⟨min i.val i.rev.val, by rw [Fin.val_rev]; omega⟩ : Fin (4*a+1))
    let weight := fun i j : Fin (4*a+1) =>
      ∑ k ∈ range (min i.val j.val + 1), (-1:ℤ)^k * (j.val.choose k : ℤ) *
        ((8*a-j.val).choose (i.val-k) : ℤ)
    let words := (univ : Finset (Fin (8*a+1) → Fin (4*a+1))).filter (fun f =>
      (∀ k, Fintype.card {i // f i = k} = Fintype.card {i // q i = k}) ∧
      (∀ i : Fin (8*a+1), (f i).val%2 = (f i.rev).val%2) ∧
      (∀ i j : Fin (8*a+1), f i = f j → i.val%2 = j.val%2))
    (∑ f ∈ words, ∏ j, weight (f j) (q j)) ≠ 0

/- The next two lemmas come from the merged reduction
reductions/oeis-a397445.R1.H1.R1.lean (Left To Solve, Apache-2.0). -/
open Polynomial in
lemma reflect_pow_linear (f : Polynomial ℤ) (hf : f.natDegree ≤ 1) (a : ℕ) :
    (f ^ a).reflect a = f.reflect 1 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hd : (f ^ a).natDegree ≤ a := by simpa using natDegree_pow_le_of_le a hf
    rw [pow_succ, pow_succ, reflect_mul _ _ hd hf, ih]

open Polynomial in
lemma krawtchouk_rev_row (n : ℕ) (i j : Fin n) :
    krawtchouk n i.rev j = (-1 : ℤ) ^ j.val * krawtchouk n i j := by
  let a := n - 1 - j.val
  let b := j.val
  let F : Polynomial ℤ := 1 + Polynomial.X
  let G : Polynomial ℤ := 1 - Polynomial.X
  have hu : a + b = n - 1 := by dsimp [a, b]; have := j.isLt; omega
  have hF : F.natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le (by simp) (by simp)
  have hG : G.natDegree ≤ 1 := by
    change ((1 : Polynomial ℤ) - Polynomial.X).natDegree ≤ 1
    exact (natDegree_sub_le_of_le (by simp : (1 : Polynomial ℤ).natDegree ≤ 0)
      (by simp : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1)).trans (by decide)
  have hrF : F.reflect 1 = F := by simp [F, add_comm]
  have hrG : G.reflect 1 = -G := by
    rw [show G = 1 + Polynomial.C (-1 : ℤ) * Polynomial.X by simp [G]; ring,
      Polynomial.reflect_add, Polynomial.reflect_C_mul]
    simp
  have hR : (F ^ a * G ^ b).reflect (n - 1) = Polynomial.C ((-1 : ℤ) ^ b) * (F ^ a * G ^ b) := by
    rw [← hu, Polynomial.reflect_mul _ _
      (by simpa using natDegree_pow_le_of_le a hF)
      (by simpa using natDegree_pow_le_of_le b hG),
      reflect_pow_linear F hF, reflect_pow_linear G hG, hrF, hrG]
    rw [show -G = Polynomial.C (-1 : ℤ) * G by simp, mul_pow, ← map_pow]
    ring
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff i.val) hR
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by have := i.isLt; omega),
    Polynomial.coeff_C_mul] at hc
  unfold krawtchouk
  rw [← coeff_explicit, ← coeff_explicit]
  simpa only [Fin.val_rev, Nat.sub_sub, Nat.add_comm, a, b, F, G] using hc

lemma cancel_unmatched {α : Type} [Fintype α]
    (w : α → ℤ) (keep : α → Prop) [DecidablePred keep] (flip : Perm α)
    (stable : ∀ x, keep (flip x) ↔ keep x)
    (opposite : ∀ x, ¬ keep x → w (flip x) = -w x) :
    ∑ i, w i = ∑ i, if keep i then w i else 0 := by
  let d := fun i => w i - (if keep i then w i else 0)
  have a : ∑ i, d (flip i) = ∑ i, d i := Equiv.sum_comp flip d
  have b : ∑ i, d (flip i) = ∑ i, -d i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : keep i
    · simp [d,h,(stable i).mpr h]
    · simp [d,h,mt (stable i).mp h,opposite i h]
  rw [a,sum_neg_distrib] at b
  have c : ∑ i, d i = 0 := by omega
  unfold d at c
  rw [sum_sub_distrib] at c
  exact sub_eq_zero.mp c

lemma same_pair {n : ℕ} (σ : Perm (Fin n)) (j i : Fin n) :
    ((σ * swap j j.rev) i).val % 2 = ((σ * swap j j.rev) i.rev).val % 2 ↔
      (σ i).val%2 = (σ i.rev).val%2 := by
  by_cases a : i = j
  · subst i; simp [eq_comm]
  by_cases b : i = j.rev
  · subst i; simp [eq_comm]
  have c : i.rev ≠ j := by intro e;exact b (by rw [← e,Fin.rev_rev])
  have d : i.rev ≠ j.rev := by intro e;apply a;simpa using congrArg Fin.rev e
  rw [Perm.mul_apply,Perm.mul_apply,swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne c d]

lemma sign_change {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (symm : ∀ i j : Fin n, M i j.rev = (-1:ℤ)^i.val * M i j) (σ : Perm (Fin n))
    (j : Fin n) (bad : (σ j).val%2 ≠ (σ j.rev).val%2) :
    ∏ i, M ((σ * swap j j.rev) i) i = -∏ i, M (σ i) i := by
  have ne : j ≠ j.rev := by intro e;exact bad (congrArg (fun i => (σ i).val%2) e)
  rw [← Equiv.prod_comp (swap j j.rev) (fun i => M ((σ * swap j j.rev) i) i)]
  have a (i : Fin n) :
      M ((σ * swap j j.rev) ((swap j j.rev) i)) ((swap j j.rev) i) =
        (if i=j then (-1:ℤ)^(σ j).val else 1) *
        (if i=j.rev then (-1:ℤ)^(σ j.rev).val else 1) * M (σ i) i := by
    rw [Perm.mul_apply,swap_apply_self]
    by_cases h : i=j
    · subst i; simp [ne,symm]
    by_cases e : i=j.rev
    · subst i
      rw [swap_apply_right, if_neg ne.symm, if_pos rfl, one_mul]
      exact (by simpa using symm (σ j.rev) j.rev)
    rw [if_neg h,if_neg e,swap_apply_of_ne_of_ne h e,one_mul,one_mul]
  simp_rw [a]
  rw [prod_mul_distrib,prod_mul_distrib]
  have odd : Odd ((σ j).val + (σ j.rev).val) := by rw [Nat.odd_iff];omega
  simp only [prod_ite_eq',mem_univ,if_true,← pow_add,odd.neg_one_pow,neg_one_mul]

lemma filter_columns {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (symm : ∀ i j : Fin n, M i j.rev = (-1:ℤ)^i.val * M i j)
    (p : Perm (Fin n) → Prop) [DecidablePred p]
    (hp : ∀ σ, ∀ j : Fin n, p (σ * swap j j.rev) ↔ p σ) (s : Finset (Fin n)) :
    (∑ σ : Perm (Fin n), if p σ then ∏ i, M (σ i) i else 0) =
      ∑ σ : Perm (Fin n), if p σ ∧ (∀ i ∈ s, (σ i).val%2 = (σ i.rev).val%2)
        then ∏ i, M (σ i) i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    let w := fun σ : Perm (Fin n) => if p σ ∧ (∀ i ∈ s, (σ i).val%2 = (σ i.rev).val%2)
      then ∏ i, M (σ i) i else 0
    let q := fun σ : Perm (Fin n) => (σ j).val%2 = (σ j.rev).val%2
    have inv : ∀ σ, q (σ * swap j j.rev) ↔ q σ := fun σ => same_pair σ j j
    have anti (σ : Perm (Fin n)) (bad : ¬q σ) : w (σ * swap j j.rev) = -w σ := by
      unfold w
      simp only [hp σ j,same_pair,sign_change M symm σ j bad]
      split <;> simp
    have cut := cancel_unmatched w q (Equiv.mulRight (swap j j.rev)) inv anti
    apply ih.trans
    apply cut.trans
    refine sum_congr rfl fun σ _ => ?_
    simp only [w,q,forall_mem_insert]
    split_ifs <;> first | rfl | tauto

lemma transpose_term {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (σ : Perm (Fin n)) :
    ∏ i, M.transpose (σ i) i = ∏ i, M (σ⁻¹ i) i := by
  symm
  rw [← Equiv.prod_comp σ (fun i => M (σ⁻¹ i) i)]
  simp

lemma swap_parity {a : ℕ} (j i : Fin (8*a+1)) :
    (swap j j.rev i).val%2 = i.val%2 := by
  rw [swap_apply_def]
  have h := Fin.val_rev j
  split_ifs <;> omega

lemma both_masks (a : ℕ) (M : Matrix (Fin (8*a+1)) (Fin (8*a+1)) ℤ)
    (cols : ∀ i j : Fin (8*a+1), M i j.rev = (-1:ℤ)^i.val * M i j)
    (rows : ∀ i j : Fin (8*a+1), M i.rev j = (-1:ℤ)^j.val * M i j) :
    M.permanent =
      ∑ σ : Perm (Fin (8*a+1)),
        if (∀ i, (σ i).val%2 = (σ i.rev).val%2) ∧
           (∀ i, (σ⁻¹ i).val%2 = (σ⁻¹ i.rev).val%2)
        then ∏ i, M (σ i) i else 0 := by
  let good := fun σ : Perm (Fin (8*a+1)) => ∀ i, (σ i).val%2 = (σ i.rev).val%2
  let prior := fun σ : Perm (Fin (8*a+1)) => good σ⁻¹
  have first : M.permanent =
      ∑ σ : Perm (Fin (8*a+1)), if good σ then ∏ i, M (σ i) i else 0 := by
    simpa [Matrix.permanent,good] using filter_columns M cols (fun _ => True)
      (fun _ _ => Iff.rfl) univ
  have c : ∀ i j : Fin (8*a+1), M.transpose i j.rev =
      (-1:ℤ)^i.val * M.transpose i j := fun i j => rows j i
  have keep (σ : Perm (Fin (8*a+1))) (j : Fin (8*a+1)) :
      prior (σ * swap j j.rev) ↔ prior σ := by
    simp only [prior,good,mul_inv_rev,Perm.mul_apply]
    change (∀ i, (swap j j.rev (σ⁻¹ i)).val%2 = (swap j j.rev (σ⁻¹ i.rev)).val%2) ↔ _
    simp only [swap_parity]
  have second := filter_columns M.transpose c prior keep univ
  simp only [mem_univ,forall_const,transpose_term,prior] at second
  let inv := Equiv.inv (Perm (Fin (8*a+1)))
  rw [first]
  calc
    _ = ∑ σ : Perm (Fin (8*a+1)), if good σ⁻¹ then ∏ i, M (σ⁻¹ i) i else 0 :=
      (Equiv.sum_comp inv (fun σ => if good σ then ∏ i, M (σ i) i else 0)).symm
    _ = _ := by
      apply second.trans
      exact Equiv.sum_comp inv (fun σ => if good σ ∧ good σ⁻¹ then ∏ i, M (σ i) i else 0)

lemma odd_count (s : ℕ) : ∑ i ∈ range (2*s+1), i%2 = s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    omega

lemma high_even {a : ℕ} (σ : Perm (Fin (8*a+1)))
    (h : ∀ i, (σ i).val%2 = (σ i.rev).val%2) :
    ∑ i : Fin (8*a+1), (if 4*a < i.val then (σ i).val%2 else 0) = 2*a := by
  let f := fun i : Fin (8*a+1) => (σ i).val%2
  let g := fun i : Fin (8*a+1) => if 4*a < i.val then f i else 0
  let c : Fin (8*a+1) := ⟨4*a,by omega⟩
  have ev : ∀ i : Fin (8*a+1), f i = g i + g i.rev + if i=c then f c else 0 := by
    intro i
    have e : f i = f i.rev := h i
    have l : c.val = 4*a := rfl
    have t := Fin.val_rev i
    by_cases hc : i = c
    · subst i
      unfold g
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega),zero_add,zero_add]
    · unfold g
      rw [if_neg hc]
      split_ifs <;> omega
  have size : ∑ i, f i = 4*a := by
    unfold f
    rw [Equiv.sum_comp σ (fun i => i.val%2), Fin.sum_univ_eq_sum_range (fun i => i%2)]
    exact (congrArg (fun k => ∑ i ∈ range k, i%2)
      (show 8*a+1=2*(4*a)+1 by omega)).trans (odd_count (4*a))
  have u : ∑ i : Fin (8*a+1), g i.rev = ∑ i, g i := Equiv.sum_comp Fin.revPerm g
  have e := sum_congr (s₁ := univ) rfl (fun i _ => ev i)
  rw [sum_add_distrib,sum_add_distrib,u,sum_ite_eq',if_pos (mem_univ c),size] at e
  change ∑ i, g i = 2*a
  have cap : f c < 2 := Nat.mod_lt _ (by decide)
  omega

lemma product_sign {a : ℕ} (σ : Perm (Fin (8*a+1)))
    (h : ∀ i, (σ i).val%2 = (σ i.rev).val%2) :
    ∏ i : Fin (8*a+1), (if 4*a < i.val then (-1:ℤ)^(σ i).val else 1) = 1 := by
  have word (i : Fin (8*a+1)) :
      (if 4*a < i.val then (-1:ℤ)^(σ i).val else 1) =
        (-1:ℤ)^(if 4*a < i.val then (σ i).val%2 else 0) := by
    split
    · simp only [neg_one_pow_eq_ite,Nat.even_iff]
      split_ifs <;> first | rfl | omega
    · rw [pow_zero]
  simp_rw [word]
  rw [prod_pow_eq_pow_sum,high_even σ h]
  exact Even.neg_one_pow (by rw [Nat.even_iff]; omega)

lemma fold_product {a : ℕ} (M : Matrix (Fin (8*a+1)) (Fin (8*a+1)) ℤ)
    (cols : ∀ i j : Fin (8*a+1), M i j.rev = (-1:ℤ)^i.val * M i j)
    (rows : ∀ i j : Fin (8*a+1), M i.rev j = (-1:ℤ)^j.val * M i j)
    (σ : Perm (Fin (8*a+1)))
    (fwd : ∀ i, (σ i).val%2 = (σ i.rev).val%2)
    (back : ∀ i, (σ⁻¹ i).val%2 = (σ⁻¹ i.rev).val%2) :
    ∏ i, M (σ i) i =
      ∏ i, M (min (σ i) (σ i).rev) (min i i.rev) := by
  let r := fun i : Fin (8*a+1) => if 4*a < i.val then (-1:ℤ)^(σ⁻¹ i).val else 1
  let c := fun i : Fin (8*a+1) => if 4*a < i.val then (-1:ℤ)^(σ i).val else 1
  have low (i : Fin (8*a+1)) :
      (min i i.rev).val%2 = i.val%2 := by
    have := Fin.val_rev i
    rcases le_total i i.rev with l|l
    · rw [min_eq_left l]
    · rw [min_eq_right l]; omega
  have one (i : Fin (8*a+1)) : M (σ i) i =
      c i * r (σ i) * M (min (σ i) (σ i).rev) (min i i.rev) := by
    have C1 : M (σ i) i = c i * M (σ i) (min i i.rev) := by
      unfold c
      have := Fin.val_rev i
      split_ifs with b
      · rw [min_eq_right (by omega : i.rev ≤ i)]
        simpa only [Fin.rev_rev] using cols (σ i) i.rev
      · rw [min_eq_left (by omega : i ≤ i.rev),one_mul]
    have R1 : M (σ i) (min i i.rev) = r (σ i) * M (min (σ i) (σ i).rev) (min i i.rev) := by
      unfold r
      rw [show σ⁻¹ (σ i) = i by simp]
      have := Fin.val_rev (σ i)
      split_ifs with b
      · rw [min_eq_right (by omega : (σ i).rev ≤ σ i)]
        have e := rows (σ i).rev (min i i.rev)
        simp only [Fin.rev_rev,neg_one_pow_eq_ite,Nat.even_iff,low] at e
        simp only [neg_one_pow_eq_ite,Nat.even_iff]
        exact e
      · rw [min_eq_left (by omega : σ i ≤ (σ i).rev),one_mul]
    rw [C1,R1,mul_assoc]
  rw [prod_congr rfl (fun i _ => one i), prod_mul_distrib,prod_mul_distrib,
    Equiv.prod_comp σ r]
  have e1 : ∏ i, c i = 1 := product_sign σ fwd
  have e2 : ∏ i, r i = 1 := product_sign σ⁻¹ back
  rw [e1,e2,one_mul,one_mul]

/- The next lemma is from @qtyan0721, Left To Solve, Apache-2.0,
reductions/oeis-a397445.R1.H2.R1.H1.R1.lean, PR 304023. -/
section Gram

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A permutation matching two label assignments is a family of bijections
between their fibers. The assignments may have different multiplicities. -/
theorem fiber_count (f g : ι → κ) :
    #{σ : Perm ι | f ∘ σ.symm = g} =
      if (fun k => Fintype.card {i // f i = k}) =
         (fun k => Fintype.card {i // g i = k}) then
        ∏ k, (Fintype.card {i // f i = k}).factorial else 0 := by
  classical
  have he : ∀ σ : Perm ι, f ∘ σ.symm = g ↔ ∀ i, g (σ i) = f i := by
    intro σ
    constructor
    · intro h i
      simpa using (congrFun h (σ i)).symm
    · intro h
      funext i
      simpa using (h (σ.symm i)).symm
  let e : {σ : Perm ι // f ∘ σ.symm = g} ≃
      (∀ k, {i // f i = k} ≃ {i // g i = k}) :=
    { toFun := fun σ k => σ.val.subtypeEquiv
        (fun i => by rw [(he σ.val).mp σ.property i])
      invFun := fun p => ⟨Equiv.ofFiberEquiv p, (he _).mpr (Equiv.ofFiberEquiv_map p)⟩
      left_inv := by
        intro σ
        apply Subtype.ext
        ext i
        rfl
      right_inv := by
        intro p
        funext k
        ext ⟨i, hi⟩
        subst k
        rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  split
  next h =>
    rw [Fintype.card_pi]
    refine prod_congr rfl fun k _ => ?_
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrFun h k))
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun p => h (funext fun k => Fintype.card_congr (p k))⟩


lemma collect_words (q : ι → κ) (g : (ι → κ) → ℤ) :
    ∑ σ : Perm ι, g (q ∘ σ) =
      (∏ k, ((Fintype.card {i // q i = k}).factorial : ℤ)) *
        ∑ f : ι → κ with (∀ k, Fintype.card {i // f i = k} = Fintype.card {i // q i = k}), g f := by
  classical
  let c := fun (f : ι → κ) k => Fintype.card {i // f i = k}
  have e : ∑ σ : Perm ι, g (q ∘ σ) = ∑ σ : Perm ι, g (q ∘ σ.symm) :=
    (Equiv.sum_comp (Equiv.inv (Perm ι)) (fun σ => g (q ∘ σ))).symm
  rw [e, ← Finset.sum_fiberwise' univ (fun σ : Perm ι => q ∘ σ.symm) g,
    sum_filter, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_const,nsmul_eq_mul,fiber_count]
  by_cases u : c q = c f
  · have h (k : κ) : Fintype.card {i // f i = k} = Fintype.card {i // q i = k} :=
      congrFun u.symm k
    rw [if_pos u,if_pos h,Nat.cast_prod]
  · have h : ¬∀ k, Fintype.card {i // f i = k} = Fintype.card {i // q i = k} :=
      fun v => u (funext v).symm
    rw [if_neg u,if_neg h]
    simp
end Gram

lemma fold_eq {a : ℕ} (q : Fin (8*a+1) → Fin (4*a+1))
    (lo : ∀ i, (q i).val = min i.val i.rev.val) (i j : Fin (8*a+1)) :
    q i = q j ↔ i=j ∨ i=j.rev := by
  have h := Fin.val_rev i
  have t := Fin.val_rev j
  rw [Fin.ext_iff,lo,lo]
  omega

lemma fold_factor {a : ℕ} (q : Fin (8*a+1) → Fin (4*a+1))
    (lo : ∀ i, (q i).val = min i.val i.rev.val) :
    ∏ k, ((Fintype.card {i // q i = k}).factorial : ℤ) = 2^(4*a) := by
  let g := fun i : ℕ => if i < 4*a then (2:ℤ) else 1
  have e (k : Fin (4*a+1)) : ((Fintype.card {i // q i = k}).factorial : ℤ) = g k.val := by
    let x : Fin (8*a+1) := ⟨k.val,by omega⟩
    have xk : x.val=k.val := rfl
    have rx := Fin.val_rev x
    have h : q x = k := by rw [Fin.ext_iff,lo];omega
    have f : (univ.filter fun i => q i=k) = ({x,x.rev}:Finset _) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      simpa only [h] using fold_eq q lo i x
    rw [Fintype.card_subtype,f]
    by_cases sm : k.val < 4*a
    · have ne : x ≠ x.rev := by omega
      rw [card_pair ne]
      unfold g
      rw [if_pos sm]
      norm_num
    · have u : x = x.rev := by omega
      rw [← u,insert_eq_of_mem (mem_singleton_self _),card_singleton]
      unfold g
      rw [if_neg sm]
      norm_num
  simp_rw [e]
  rw [Fin.prod_univ_eq_prod_range g, prod_range_succ]
  have c : ∏ i ∈ range (4*a), g i = ∏ _i ∈ range (4*a), (2:ℤ) :=
    prod_congr rfl (fun i hi => if_pos (mem_range.mp hi))
  rw [c,prod_const,card_range]
  simp [g]

lemma folded_good {a : ℕ} (q : Fin (8*a+1) → Fin (4*a+1))
    (lo : ∀ i, (q i).val = min i.val i.rev.val) (σ : Perm (Fin (8*a+1))) :
    ((∀ i, (σ i).val%2 = (σ i.rev).val%2) ∧
      (∀ i, (σ⁻¹ i).val%2 = (σ⁻¹ i.rev).val%2)) ↔
    ((∀ i : Fin (8*a+1), (q (σ i)).val%2 = (q (σ i.rev)).val%2) ∧
      ∀ i j : Fin (8*a+1), q (σ i) = q (σ j) → i.val%2 = j.val%2) := by
  have par (i : Fin (8*a+1)) : (q i).val%2 = i.val%2 := by rw [lo,Fin.val_rev];omega
  simp only [par]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i j e
    rcases (fold_eq q lo _ _).mp e with z|z
    · rw [σ.injective z]
    · have t := h (σ j)
      simpa [← z] using t.symm
  · intro h i
    have t := h (σ⁻¹ i) (σ⁻¹ i.rev)
    apply t
    rw [show σ (σ⁻¹ i) = i by simp,show σ (σ⁻¹ i.rev) = i.rev by simp]
    exact (fold_eq q lo _ _).mpr (.inr (Fin.rev_rev i).symm)

/-- The sum uses only the upper-left corner of order 4a+1. Both
reflection constraints are imposed before collecting equal words. -/
theorem double_fold (a : ℕ) :
    let q := fun i : Fin (8*a+1) =>
      (⟨min i.val i.rev.val, by rw [Fin.val_rev]; omega⟩ : Fin (4*a+1))
    let weight := fun i j : Fin (4*a+1) =>
      ∑ k ∈ range (min i.val j.val + 1), (-1:ℤ)^k * (j.val.choose k : ℤ) *
        ((8*a-j.val).choose (i.val-k) : ℤ)
    let words := (univ : Finset (Fin (8*a+1) → Fin (4*a+1))).filter (fun f =>
      (∀ k, Fintype.card {i // f i = k} = Fintype.card {i // q i = k}) ∧
      (∀ i : Fin (8*a+1), (f i).val%2 = (f i.rev).val%2) ∧
      (∀ i j : Fin (8*a+1), f i = f j → i.val%2 = j.val%2))
    (krawtchouk (8*a+1)).permanent = 2^(4*a) *
      ∑ f ∈ words, ∏ j, weight (f j) (q j) := by
  intro q weight words
  let M := krawtchouk (8*a+1)
  have lo (i) : (q i).val = min i.val i.rev.val := rfl
  have w (i j : Fin (8*a+1)) :
      M (min i i.rev) (min j j.rev) = weight (q i) (q j) := by
    have low (x : Fin (8*a+1)) : (min x x.rev).val = min x.val x.rev.val := by
      rcases le_total x x.rev with h|h
      · rw [min_eq_left h,min_eq_left (show x.val ≤ x.rev.val from h)]
      · rw [min_eq_right h,min_eq_right (show x.rev.val ≤ x.val from h)]
    unfold M krawtchouk weight
    simp only [lo, low, Nat.add_sub_cancel]
  let usable := fun f : Fin (8*a+1) → Fin (4*a+1) =>
    (∀ i : Fin (8*a+1), (f i).val%2 = (f i.rev).val%2) ∧
    (∀ i j : Fin (8*a+1), f i = f j → i.val%2 = j.val%2)
  let g := fun f : Fin (8*a+1) → Fin (4*a+1) =>
    if usable f then ∏ j, weight (f j) (q j) else 0
  calc
    _ = ∑ σ : Perm (Fin (8*a+1)), g (q ∘ σ) := by
      rw [both_masks a M (K_rev _) (krawtchouk_rev_row _)]
      refine sum_congr rfl fun σ _ => ?_
      have iff' := folded_good q lo σ
      change _ = if usable (q ∘ σ) then _ else _
      by_cases h : usable (q ∘ σ)
      · obtain ⟨aa,bb⟩ := iff'.mpr h
        rw [if_pos ⟨aa,bb⟩, if_pos h,fold_product M (K_rev _) (krawtchouk_rev_row _) σ aa bb]
        exact prod_congr rfl fun i _ => w (σ i) i
      · rw [if_neg (mt iff'.mp h), if_neg h]
    _ = _ := by
      rw [collect_words,fold_factor q lo]
      congr 1
      unfold words
      rw [sum_filter,sum_filter]
      refine sum_congr rfl fun f _ => ?_
      unfold g usable
      split_ifs <;> first | rfl | tauto

lemma shift_choose (n d k m : ℕ) (h : ∀ j, 1 ≤ j → j ≤ k → m ∣ d.choose j) :
    (d+n).choose k ≡ n.choose k [MOD m] := by
  rw [Nat.add_choose_eq]
  let s := HasAntidiagonal.antidiagonal k
  have mem : (0,k) ∈ s := HasAntidiagonal.mem_antidiagonal.mpr (by simp)
  have eq : ∑ u ∈ s, (if u = (0,k) then n.choose k else 0) = n.choose k := by
    rw [sum_ite_eq' _ (0,k)]
    simp [mem]
  refine Nat.ModEq.trans ?_ (show _ ≡ _ [MOD m] from congrArg (· % m) eq)
  apply Nat.ModEq.sum
  rintro ⟨i,j⟩ hij
  have ij : i+j = k := HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases z : i = 0
  · subst i
    have : j = k := by omega
    subst j
    simp [Nat.ModEq]
  · rw [if_neg (show (i,j) ≠ (0,k) by simp [z])]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (h i (by omega) (by omega)) _)

lemma period_reduce (f : ℕ → ℕ) (d m : ℕ) (hd : 0 < d)
    (step : ∀ i, f (i+d) ≡ f i [MOD m]) (n : ℕ) :
    f n ≡ f (n % d) [MOD m] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < d
    · rw [Nat.mod_eq_of_lt small]
    · have tail := ih (n-d) (by omega)
      have e : (n-d)%d = n%d := by
        conv => rhs; rw [← Nat.sub_add_cancel (le_of_not_gt small)]
        rw [Nat.add_mod_right]
      rw [e] at tail
      have a := step (n-d)
      rw [Nat.sub_add_cancel (le_of_not_gt small)] at a
      exact a.trans tail

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma leading_residue (m r : ℕ) (hm : m+1=2^r) (hr : 1 ≤ r)
    (X Y Z : ℤ) (hx : Odd X)
    (hy : Y ≡ X*(-(m:ℤ)) [ZMOD 8]) (hz : Z ≡ X*(-(m:ℤ)) [ZMOD 8]) :
    let A := 4*m
    let B := 2*m+1
    let F := 2*m
    (∑ u ∈ range (F+1), ∑ j ∈ range (F-u+1),
       ((F.choose u * (F-u).choose j * (B+u).choose u * (A+j).choose j : ℕ):ℤ) *
         X^(B+u) * Y^(A+j) * Z^(F-u-j)) ≡ 4 [ZMOD 8] := by
  let v (n : ℕ) : ℕ := n.factorization 2

  let vf (n : ℕ) : ℕ := v n.factorial

  have v_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : v (m*n) = v m + v n := by
    simp [v, Nat.factorization_mul hm.ne' hn.ne']

  have v_dvd (n : ℕ) : 2 ^ v n ∣ n := by
    by_cases hn : n = 0
    · rw [hn]; exact dvd_zero _
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr le_rfl

  have vf_succ (m : ℕ) : vf (m+1) = v (m+1) + vf m := by
    unfold vf
    rw [Nat.factorial_succ, v_mul (Nat.succ_pos _) (Nat.factorial_pos _)]

  have v_pos {n : ℕ} (hn : 0 < n) (h : Even n) : 1 ≤ v n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using even_iff_two_dvd.mp h)

  have v_zero {n : ℕ} (hn : Odd n) : v n = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hn.not_two_dvd_nat

  have vf_step {n : ℕ} (hn : 0 < n) : vf n = v n + vf (n-1) := by
    cases n with
    | zero => omega
    | succ k => exact vf_succ k

  have v_pow (r : ℕ) : v (2^r) = r := by
    unfold v
    rw [Nat.prime_two.factorization_pow,Finsupp.single_eq_same]

  have v_two : v 2 = 1 := Nat.prime_two.factorization_self

  have v_twice {m : ℕ} (hm : 0 < m) : v (2*m) = 1 + v m := by
    rw [v_mul (by decide) hm, v_two]

  have v_odd (m : ℕ) : v (2*m+1) = 0 := v_zero ⟨m,rfl⟩

  have odd_v {m : ℕ} (hm : 0 < m) (hv : v m = 0) : Odd m :=
    Nat.not_even_iff_odd.mp fun h => (by have := v_pos hm h; omega)

  have v_lt {t u : ℕ} (hu : 0 < u) (lt : u < 2^t) : v u < t := by
    by_contra! h
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.le_of_dvd hu (v_dvd u)))

  have v_sum_pow {t u : ℕ} (hu : 0 < u) (lt : u < 2^t) :
      v (2^t+u) = v u := by
    apply le_antisymm
    · by_contra! h
      have e := (pow_dvd_pow (2:ℕ) (show v u+1 ≤ v (2^t+u) by omega)).trans (v_dvd _)
      have du := (Nat.dvd_add_right (pow_dvd_pow 2 (show v u+1 ≤ t from v_lt hu lt))).mp e
      have bad : v u+1 ≤ v u := (Nat.prime_two.pow_dvd_iff_le_factorization hu.ne').mp du
      omega
    · apply (Nat.prime_two.pow_dvd_iff_le_factorization (show 2^t+u ≠ 0 by omega)).mp
      exact dvd_add (pow_dvd_pow _ (v_lt hu lt).le) (v_dvd _)

  have v_sub_pow {t u : ℕ} (hu : 0 < u) (lt : u < 2^t) :
      v (2^t-u) = v u := by
    have aux {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a+b = 2^t) :
        v a ≤ v b := by
      have sm := v_lt ha (show a < 2^t by omega)
      apply (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mp
      rw [← Nat.dvd_add_right (v_dvd a),e]
      exact pow_dvd_pow _ sm.le
    exact le_antisymm (aux (by omega) hu (by omega)) (aux hu (by omega) (by omega))

  have vf_sum_pow (t u : ℕ) (le : u < 2^t) :
      vf (2^t+u) = vf (2^t) + vf u := by
    induction u with
    | zero => simp [vf,v]
    | succ u ih =>
      rw [← Nat.add_assoc, vf_succ (2^t+u),Nat.add_assoc,
        v_sum_pow (by omega : 0 < u+1) le,ih (by omega), vf_succ]
      omega

  have vf_complement (t u : ℕ) (le : u < 2^t) :
      vf (2^t-1-u) + vf u = vf (2^t-1) := by
    induction u with
    | zero => simp [vf,v]
    | succ u ih =>
      have step := vf_step (show 0 < 2^t-1-u by omega)
      rw [show 2^t-1-u=2^t-(u+1) by omega,v_sub_pow (by omega : 0 < u+1) le] at step
      rw [vf_succ]
      specialize ih (by omega)
      rw [show 2^t-(u+1)=2^t-1-u by omega,
          show 2^t-1-u-1=2^t-1-(u+1) by omega] at step
      omega

  have vf_twice (m : ℕ) : vf (2*m) = m + vf m := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,vf_succ,vf_succ (2*n),v_odd,
        show 2*n+1+1=2*(n+1) by omega,v_twice (by omega : 0 < n+1),vf_succ n]
      omega

  have vf_odd (m : ℕ) : vf (2*m+1) = m + vf m := by
    rw [vf_succ,v_odd,vf_twice,zero_add]

  have v_choose {n k : ℕ} (h : k ≤ n) :
      v (n.choose k) + vf k + vf (n-k) = vf n := by
    have f := congrArg v (Nat.choose_mul_factorial_mul_factorial h)
    have p := Nat.choose_pos h
    rw [v_mul (Nat.mul_pos p (Nat.factorial_pos k)) (Nat.factorial_pos (n-k)),
      v_mul p (Nat.factorial_pos k)] at f
    exact f

  have v_add_choose (a b : ℕ) :
      v ((a+b).choose b) + vf a + vf b = vf (a+b) := by
    have h := v_choose (Nat.le_add_left b a)
    rw [Nat.add_sub_cancel] at h
    omega

  have v_mersenne_choose (t k : ℕ) (h : k < 2^t) : v ((2^t-1).choose k) = 0 := by
    have e := v_choose (show k ≤ 2^t-1 by omega)
    have := vf_complement t k h
    omega


  have vf_low : vf 0 = 0 ∧ vf 1 = 0 ∧ vf 2 = 1 ∧ vf 3 = 1 ∧ vf 5 = 3 ∧ vf 6 = 4 := by
    have z : vf 0 = 0 := by simp [vf,v]
    have u : vf 1 = 0 := by simp [vf,v]
    have t : vf 2 = 1 := by simpa [u] using vf_twice 1
    have r : vf 3 = 1 := by simpa [u] using vf_odd 1
    exact ⟨z,u,t,r,by simpa [t] using vf_odd 2,by simpa [r] using vf_twice 3⟩

  have vf_four (j s : ℕ) (hs : s < 4) : vf (4*j+s) = 3*j + vf j + vf s := by
    obtain ⟨h0,h1,h2,h3,_⟩ := vf_low
    interval_cases s
    · rw [add_zero,show 4*j=2*(2*j) by ring,vf_twice,vf_twice];omega
    · rw [show 4*j=2*(2*j) by ring,vf_odd,vf_twice];omega
    · rw [show 4*j+2=2*(2*j+1) by ring,vf_twice,vf_odd];omega
    · rw [show 4*j+3=2*(2*j+1)+1 by ring,vf_odd,vf_odd];omega

  have vf_four_gap (j : ℕ) (h : 4 ≤ j) :
      vf j = vf (j-4) + 3 + v (j/4) := by
    have a := vf_four (j/4) (j%4) (by omega)
    have b := vf_four (j/4-1) (j%4) (by omega)
    rw [show 4*(j/4)+j%4=j by omega] at a
    rw [show 4*(j/4-1)+j%4=j-4 by omega] at b
    have := vf_step (show 0 < j/4 by omega)
    omega

  have edge_one (b h u : ℕ) (hb : b+1=2^h) (hu : 1 ≤ u) (le : u ≤ b) :
      v ((b+u).choose u) + v u = h := by
    have e := v_add_choose b u
    have f := vf_sum_pow h (u-1) (by omega)
    rw [show 2^h+(u-1)=b+u by omega,
        vf_step (show 0 < 2^h by omega), v_pow, show 2^h-1=b by omega] at f
    have g := vf_step hu
    omega

  have edge_four (a r j : ℕ) (ha : a+4=2^(r+2)) (hj : 4 ≤ j) (le : j ≤ a) :
      v ((a+j).choose j) + v (j/4) = r := by
    have e := v_add_choose a j
    have f := vf_sum_pow (r+2) (j-4) (by omega)
    rw [show 2^(r+2)+(j-4)=a+j by omega,
        vf_step (show 0 < 2^(r+2) by omega), v_pow] at f
    have g := vf_complement (r+2) 3 (by omega)
    rw [show 2^(r+2)-1-3=a by omega,vf_low.2.2.2.1] at g
    have u := vf_four_gap j hj
    omega

  have even_binom (a j : ℕ) (hj : j ≤ a) :
      v ((2*a).choose (2*j)) = v (a.choose j) := by
    have e := v_choose (show 2*j ≤ 2*a by omega)
    rw [show 2*a-2*j=2*(a-j) by omega,vf_twice,vf_twice,vf_twice] at e
    have f := v_choose hj
    omega

  have odd_binom (a j : ℕ) (hj : 2*j+1 ≤ 2*a) :
      1 ≤ v ((2*a).choose (2*j+1)) := by
    have e := v_choose hj
    rw [show 2*a-(2*j+1)=2*(a-1-j)+1 by omega,vf_odd,vf_odd,vf_twice] at e
    have g := v_choose (show j ≤ a-1 by omega)
    have v := vf_step (show 0 < a by omega)
    omega

  have even_row_parity (a r j : ℕ) (ha : a+1=2^r) (hj : j ≤ 2*a) :
      ((2*a).choose j) % 2 = if j%2 = 0 then 1 else 0 := by
    split_ifs with he
    · obtain ⟨k,e⟩ := Nat.even_iff.mpr he
      rw [← two_mul] at e
      subst j
      apply Nat.odd_iff.mp
      apply odd_v (Nat.choose_pos hj)
      rw [even_binom a k (by omega)]
      have ee := v_mersenne_choose r k (by omega)
      rwa [show 2^r-1=a by omega] at ee
    · have e : j=2*(j/2)+1 := by omega
      have u := odd_binom a (j/2) (by omega)
      rw [← e] at u
      have d := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne').mpr u
      rw [pow_one] at d
      exact Nat.mod_eq_zero_of_dvd d


  let orbitSize (c u v : ℕ) := c.choose u * (c-u).choose v

  let node (a b c u v : ℕ) := orbitSize c u v * (b+u).choose u * (a+v).choose v

  let moment (a b c : ℕ) (X Y Z : ℤ) : ℤ :=
    ∑ u ∈ range (c+1), ∑ v ∈ range (c-u+1),
      (node a b c u v : ℤ) * X^(b+u) * Y^(a+v) * Z^(c-u-v)

  let collapsed (a b c : ℕ) (q : ℤ) : ℤ :=
    ∑ u ∈ range (c+1), ∑ v ∈ range (c-u+1),
      (node a b c u v : ℤ) * q^(a+(c-u))

  have moment_collapse (a b c : ℕ) (X Y Z q : ℤ)
      (hy : Y ≡ X*q [ZMOD 8]) (hz : Z ≡ X*q [ZMOD 8]) :
      moment a b c X Y Z ≡ X^(a+b+c) * collapsed a b c q [ZMOD 8] := by
    unfold moment collapsed
    rw [mul_sum]
    refine Int.ModEq.sum fun u hu => ?_
    rw [mul_sum]
    refine Int.ModEq.sum fun v hv => ?_
    have bu := mem_range.mp hu
    have bv := mem_range.mp hv
    have h := ((hy.pow (a+v)).mul (hz.pow (c-u-v))).mul_left
      ((node a b c u v : ℤ) * X^(b+u))
    rw [← mul_assoc] at h
    refine h.trans ?_
    rw [mul_pow,mul_pow]
    have fx : X^(a+b+c) = X^(b+u)*X^(a+v)*X^(c-u-v) := by
      rw [← pow_add,← pow_add,show b+u+(a+v)+(c-u-v)=a+b+c by omega]
    have fq : q^(a+(c-u)) = q^(a+v)*q^(c-u-v) := by
      rw [← pow_add,show a+v+(c-u-v)=a+(c-u) by omega]
    rw [fx,fq]
    have eq : ∀ a b : ℤ, a = b → a ≡ b [ZMOD 8] := fun a b e => congrArg (· % 8) e
    apply eq
    ring


  let shortSum (a x : ℕ) := ∑ j ∈ range 4, x.choose j * (a+j).choose j

  have small_choose_period (x k : ℕ) (hk : k ≤ 3) :
      (x+16).choose k ≡ x.choose k [MOD 8] := by
    rw [Nat.add_comm]
    apply shift_choose
    intro j h1 h2
    have le : j ≤ 3 := by omega
    interval_cases j <;> decide

  have short_mod (a x : ℕ) (ha : a%16 = 12) :
      shortSum a x ≡ shortSum 12 (x%16) [MOD 8] := by
    apply Nat.ModEq.sum
    intro j hj
    have k : j ≤ 3 := by have := mem_range.mp hj;omega
    have e := period_reduce (fun n => n.choose j) 16 8 (by decide)
      (fun n => small_choose_period n j k) x
    have f := period_reduce (fun n => (n+j).choose j) 16 8 (by decide)
      (fun n => by rw [show n+16+j=n+j+16 by omega];exact small_choose_period _ _ k) a
    rw [ha] at f
    exact e.mul f

  have short_test (a x : ℕ) (ha : a % 16 = 12) :
      (x%16 = 14 → shortSum a x ≡ 4 [MOD 8]) ∧
      (x%8 = 6 → 4 ∣ shortSum a x) ∧
      (x%4 = 2 → 2 ∣ shortSum a x) := by
    have test : ∀ u : Fin 16,
        (u.val = 14 → shortSum 12 u.val % 8 = 4) ∧
        (u.val%8 = 6 → 4 ∣ shortSum 12 u.val) ∧
        (u.val%4 = 2 → 2 ∣ shortSum 12 u.val) := by
      unfold shortSum
      decide +kernel
    have e := short_mod a x ha
    obtain ⟨u,v,w⟩ := test ⟨x%16,by omega⟩
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have eq := u h
      exact e.trans eq
    · have eq := v (by change (x%16)%8=6;omega)
      exact (e.dvd_iff (by decide : 4 ∣ 8)).mpr eq
    · have eq := w (by change (x%16)%4=2;omega)
      exact (e.dvd_iff (by decide : 2 ∣ 8)).mpr eq

  have dyadic_mod (m r : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r) :
      (4*m)%16=12 ∧ (2*m)%16=14 := by
    have e : 8 ∣ m+1 := by rw [hm];exact pow_dvd_pow (2:ℕ) hr
    omega

  have short_cancel (m r u : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r) (hu : 0 < u) (le : u ≤ 2*m) :
      8 ∣ (2*m+1+u).choose u * shortSum (4*m) (2*m-u) := by
    obtain ⟨ha,hc⟩ := dyadic_mod m r hm hr
    obtain ⟨_,a,b⟩ := short_test (4*m) (2*m-u) ha
    have hb : 2*m+1+1 = 2^(r+1) := by rw [pow_succ,← hm];omega
    have h := edge_one (2*m+1) (r+1) u hb hu (by omega)
    let Y := (2*m+1+u).choose u
    have pos : 0 < Y := Nat.choose_pos (by omega)
    have dv (i : ℕ) (e : i ≤ v ((2*m+1+u).choose u)) : 2^i ∣ Y :=
      (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr e
    have hv := v_lt hu (show u < 2^(r+1) by omega)
    by_cases u8 : 8 ∣ u
    · exact Nat.mul_dvd_mul (dv 1 (by omega)) (a (by omega))
    have uv : v u < 3 := by
      by_contra! bad
      exact u8 ((pow_dvd_pow 2 bad).trans (v_dvd _))
    by_cases u4 : 4 ∣ u
    · exact Nat.mul_dvd_mul (dv 2 (by omega)) (b (by omega))
    have uv' : v u < 2 := by
      by_contra! bad
      exact u4 ((pow_dvd_pow 2 bad).trans (v_dvd _))
    exact dvd_mul_of_dvd_left (dv 3 (by omega)) _

  have initial_four (m r u : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r) (le : u ≤ 2*m) :
      ∑ j ∈ range 4, node (4*m) (2*m+1) (2*m) u j ≡
        (if u=0 then 4 else 0) [MOD 8] := by
    have sum : ∑ j ∈ range 4, node (4*m) (2*m+1) (2*m) u j =
        (2*m).choose u * ((2*m+1+u).choose u * shortSum (4*m) (2*m-u)) := by
      unfold shortSum
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun j _ => by unfold node orbitSize;ring
    rw [sum]
    split_ifs with e
    · subst u
      obtain ⟨a,b⟩ := dyadic_mod m r hm hr
      simpa only [Nat.choose_zero_right,one_mul,Nat.sub_zero] using (short_test _ _ a).1 b
    · exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
        (short_cancel m r u hm hr (by omega) le) _)


  have four_divides {x : ℕ} (h : 2 ≤ v x) : 4 ∣ x :=
    (pow_dvd_pow (2:ℕ) h).trans (v_dvd x)

  have mod8_of_same_v {x y : ℕ} (px : 0 < x) (py : 0 < y)
      (h : 2 ≤ v x) (eq : v x = v y) : x ≡ y [MOD 8] := by
    have u := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) px.ne')
    have w := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) py.ne')
    have a : 8 ∣ x ↔ 8 ∣ y := u.trans ((congrArg (3 ≤ ·) eq).to_iff.trans w.symm)
    have b := four_divides h
    have c := four_divides (h.trans_eq eq)
    unfold Nat.ModEq
    omega

  have tail_carry (m r j : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r)
      (lo : 4 ≤ j) (hi : j ≤ 2*m+1) :
      2 ≤ v ((4*m+j).choose j) ∧
      v ((4*m+j).choose j) + v (j/4) = r := by
    have ea : 4*m+4=2^(r+2) := by rw [pow_add,← hm];ring
    have upper := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have e := edge_four _ _ j ea lo (by omega)
    have exp : 2^(r-1)*2=m+1 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r),hm]
    have w := v_lt (by omega : 0 < j/4) (by omega : j/4 < 2^(r-1))
    exact ⟨by omega,e⟩

  have tail_other_rows (m r u j : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r)
      (hu : 0 < u) (le : u ≤ 2*m) (lo : 4 ≤ j) (hi : j ≤ 2*m+1) :
      8 ∣ node (4*m) (2*m+1) (2*m) u j := by
    have hb : 2*m+1+1 = 2^(r+1) := by rw [pow_succ,← hm];omega
    have h := edge_one (2*m+1) (r+1) u hb hu (by omega)
    have hv := v_lt hu (show u < 2^(r+1) by omega)
    have d1 : 2 ∣ (2*m+1+u).choose u :=
      (pow_dvd_pow 2 (show 1 ≤ v ((2*m+1+u).choose u) by omega)).trans (v_dvd _)
    have d2 := four_divides (tail_carry m r j hm hr lo hi).1
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right d1 _) d2

  have tail_zero_row (m r j : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r)
      (lo : 4 ≤ j) (hi : j ≤ 2*m+1) :
      node (4*m) (2*m+1) (2*m) 0 j ≡
        (if j%2=0 then (4*m+j).choose j else 0) [MOD 8] := by
    have pre : (2*m).choose j ≡ (if j%2=0 then 1 else 0) [MOD 2] := by
      by_cases h : j ≤ 2*m
      · have w := even_row_parity m r j hm h
        unfold Nat.ModEq
        split_ifs at * <;> omega
      · rw [Nat.choose_eq_zero_of_lt (by omega), if_neg (by omega)]
    obtain ⟨t,et⟩ := four_divides (tail_carry m r j hm hr lo hi).1
    have eq := (pre.mul_right t).mul_left' 4
    simp only [node, orbitSize,Nat.choose_zero_right,one_mul,Nat.sub_zero,mul_one,et]
    rw [mul_left_comm]
    refine eq.trans ?_
    split_ifs <;> simp [Nat.ModEq]

  have tail_quad (m r u j : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r) (le : u ≤ 2*m)
      (lo : 1 ≤ j) (hi : 4*j+3 ≤ 2*m+1) :
      ∑ i ∈ range 4, node (4*m) (2*m+1) (2*m) u (4*j+i) ≡ 0 [MOD 8] := by
    by_cases e : u = 0
    · subst u
      let f := fun i => if (4*j+i)%2=0 then (4*m+(4*j+i)).choose (4*j+i) else 0
      have a : ∑ i ∈ range 4, node (4*m) (2*m+1) (2*m) 0 (4*j+i) ≡
          ∑ i ∈ range 4, f i [MOD 8] := by
        refine Nat.ModEq.sum fun i h => ?_
        have := mem_range.mp h
        exact tail_zero_row m r _ hm hr (by omega) (by omega)
      refine a.trans ?_
      obtain ⟨b,c⟩ := tail_carry m r (4*j+0) hm hr (by omega) (by omega)
      have d := (tail_carry m r (4*j+2) hm hr (by omega) (by omega)).2
      rw [show (4*j+0)/4 = j by omega] at c
      rw [show (4*j+2)/4 = j by omega] at d
      have w := mod8_of_same_v (Nat.choose_pos (Nat.le_add_left _ (4*m)))
        (Nat.choose_pos (Nat.le_add_left _ (4*m))) b
        (show v ((4*m+(4*j+0)).choose (4*j+0)) = v ((4*m+(4*j+2)).choose (4*j+2)) by omega)
      have even := four_divides b
      simp only [sum_range_succ, sum_range_zero,zero_add]
      unfold f
      rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega)]
      unfold Nat.ModEq at w ⊢
      omega
    · apply Nat.modEq_zero_iff_dvd.mpr
      apply dvd_sum
      intro i h
      have := mem_range.mp h
      exact tail_other_rows m r u _ hm hr (by omega) le (by omega) (by omega)


  have complete_inner (m r u : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r)
      (le : u ≤ 2*m) :
      ∑ j ∈ range (2*m-u+1), node (4*m) (2*m+1) (2*m) u j ≡
        (if u=0 then 4 else 0) [MOD 8] := by
    let f := node (4*m) (2*m+1) (2*m) u
    have base := initial_four m r u hm hr le
    have grow (k : ℕ) (len : 4*(k+1) ≤ 2*m+2) :
        ∑ j ∈ range (4*(k+1)), f j ≡ ∑ j ∈ range 4, f j [MOD 8] := by
      induction k with
      | zero => simp [Nat.ModEq]
      | succ k ih =>
        have h := tail_quad m r u (k+1) hm hr le (by omega) (by omega)
        rw [Nat.mul_succ, sum_range_add]
        exact ((ih (by omega)).add h).trans (by rw [Nat.add_zero])
    have d : 2 ∣ m+1 := by rw [hm]; exact dvd_pow_self _ (by omega)
    have endpt : 4*(m/2+1)=2*m+2 := by omega
    have e := grow (m/2) endpt.le
    rw [endpt] at e
    have extend : ∑ j ∈ range (2*m-u+1), f j = ∑ j ∈ range (2*m+2), f j := by
      refine sum_subset (range_mono (by omega)) ?_
      intro j _ hj
      have low : 2*m-u < j := by have := mt mem_range.mpr hj;omega
      simp [f,node,orbitSize,Nat.choose_eq_zero_of_lt low]
    change ∑ j ∈ range (2*m-u+1), f j ≡ _ [MOD 8]
    rw [extend]
    exact e.trans base

  have unweighted_sum (m r : ℕ) (hm : m+1=2^r) (hr : 3 ≤ r) :
      (∑ u ∈ range (2*m+1), ∑ j ∈ range (2*m-u+1), node (4*m) (2*m+1) (2*m) u j) ≡
          4 [MOD 8] := by
    have c : (∑ u ∈ range (2*m+1), if u=0 then 4 else 0) = 4 := by simp
    refine Nat.ModEq.trans ?_ (show _ ≡ _ [MOD 8] from congrArg (· % 8) c)
    exact Nat.ModEq.sum fun u hu => complete_inner m r u hm hr
      (Nat.le_of_lt_succ (mem_range.mp hu))

  have collapsed_eq_one (m : ℕ) : collapsed (4*m) (2*m+1) (2*m) 1 =
      ((∑ u ∈ range (2*m+1), ∑ j ∈ range (2*m-u+1), node (4*m) (2*m+1) (2*m) u j : ℕ):ℤ) := by
    simp only [collapsed,one_pow,mul_one,Nat.cast_sum]

  have collapsed_congr (m : ℕ) (q p : ℤ) (hp : q ≡ p [ZMOD 8]) :
      collapsed (4*m) (2*m+1) (2*m) q ≡ collapsed (4*m) (2*m+1) (2*m) p [ZMOD 8] := by
    apply Int.ModEq.sum
    intro i _
    exact Int.ModEq.sum fun j _ => (hp.pow _).mul_left _

  have collapsed_four (m r : ℕ) (hm : m+1=2^r) (hr : 1 ≤ r) :
      collapsed (4*m) (2*m+1) (2*m) (-(m:ℤ)) ≡ 4 [ZMOD 8] := by
    rcases lt_or_ge r 3 with lt|big
    · interval_cases r
      · have e : m = 1 := by norm_num at hm;omega
        subst m
        unfold collapsed node orbitSize
        decide +kernel
      · have e : m = 3 := by norm_num at hm;omega
        subst m
        unfold collapsed node orbitSize
        decide +kernel
    · have d : 8 ∣ m+1 := by rw [hm];exact pow_dvd_pow 2 big
      have h : -(m:ℤ) ≡ 1 [ZMOD 8] := by unfold Int.ModEq;omega
      apply (collapsed_congr m _ _ h).trans
      rw [collapsed_eq_one]
      exact_mod_cast (Int.natCast_modEq_iff.mpr (unweighted_sum m r hm big))

  have moment_four (m r : ℕ) (hm : m+1=2^r) (hr : 1 ≤ r) (X Y Z : ℤ)
      (hx : Odd X) (hy : Y ≡ X*(-(m:ℤ)) [ZMOD 8]) (hz : Z ≡ X*(-(m:ℤ)) [ZMOD 8]) :
      moment (4*m) (2*m+1) (2*m) X Y Z ≡ 4 [ZMOD 8] := by
    have a := moment_collapse (4*m) (2*m+1) (2*m) X Y Z _ hy hz
    have b := (collapsed_four m r hm hr).mul_left (X^(4*m+(2*m+1)+2*m))
    apply (a.trans b).trans
    have e : Odd (X^(4*m+(2*m+1)+2*m)) := hx.pow
    obtain ⟨k,hk⟩ := e
    rw [hk]
    unfold Int.ModEq
    omega

  exact moment_four m r hm hr X Y Z hx hy hz

set_option maxHeartbeats 1500000 in
lemma choose_weights (n h : ℕ) (hn : n-1+8 = 2^h) :
    ∃ (W : Fin n → ℤ) (U : ℤ),
      (∀ i : Fin n, i.val ≤ 3 → Odd (W i)) ∧
      (∀ i : Fin n, (2:ℤ)^(if i.val ≤ 3 then 0 else if i.val = 4 then 3
                      else if i.val = 5 then 2 else 4) ∣ W i) ∧
      ∀ i : Fin n, W i * ((n-1).choose i.val:ℤ) =
        U * (-2:ℤ)^i.val * 2^(2*(if i.val=1 then 1 else 0)) := by
  let v (n : ℕ) : ℕ := n.factorization 2

  let vf (n : ℕ) : ℕ := v n.factorial

  have v_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : v (m*n) = v m + v n := by
    simp [v, Nat.factorization_mul hm.ne' hn.ne']

  have v_dvd (n : ℕ) : 2 ^ v n ∣ n := by
    by_cases hn : n = 0
    · rw [hn]; exact dvd_zero _
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr le_rfl

  have vf_succ (m : ℕ) : vf (m+1) = v (m+1) + vf m := by
    unfold vf
    rw [Nat.factorial_succ, v_mul (Nat.succ_pos _) (Nat.factorial_pos _)]

  have vf_step {n : ℕ} (hn : 0 < n) : vf n = v n + vf (n-1) := by
    cases n with
    | zero => omega
    | succ k => exact vf_succ k

  have v_lt {t u : ℕ} (hu : 0 < u) (lt : u < 2^t) : v u < t := by
    by_contra! h
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.le_of_dvd hu (v_dvd u)))

  have v_sub_pow {t u : ℕ} (hu : 0 < u) (lt : u < 2^t) :
      v (2^t-u) = v u := by
    have aux {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a+b = 2^t) :
        v a ≤ v b := by
      have sm := v_lt ha (show a < 2^t by omega)
      apply (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mp
      rw [← Nat.dvd_add_right (v_dvd a),e]
      exact pow_dvd_pow _ sm.le
    exact le_antisymm (aux (by omega) hu (by omega)) (aux hu (by omega) (by omega))

  have vf_complement (t u : ℕ) (le : u < 2^t) :
      vf (2^t-1-u) + vf u = vf (2^t-1) := by
    induction u with
    | zero => simp [vf,v]
    | succ u ih =>
      have step := vf_step (show 0 < 2^t-1-u by omega)
      rw [show 2^t-1-u=2^t-(u+1) by omega,v_sub_pow (by omega : 0 < u+1) le] at step
      rw [vf_succ]
      specialize ih (by omega)
      rw [show 2^t-(u+1)=2^t-1-u by omega,
          show 2^t-1-u-1=2^t-1-(u+1) by omega] at step
      omega

  have v_choose {n k : ℕ} (h : k ≤ n) :
      v (n.choose k) + vf k + vf (n-k) = vf n := by
    have f := congrArg v (Nat.choose_mul_factorial_mul_factorial h)
    have p := Nat.choose_pos h
    rw [v_mul (Nat.mul_pos p (Nat.factorial_pos k)) (Nat.factorial_pos (n-k)),
      v_mul p (Nat.factorial_pos k)] at f
    exact f

  have v_mersenne_choose (t k : ℕ) (h : k < 2^t) : v ((2^t-1).choose k) = 0 := by
    have e := v_choose (show k ≤ 2^t-1 by omega)
    have := vf_complement t k h
    omega

  have nat_odd_part {m : ℕ} (p : 0 < m) : Odd (m / 2^v m) := by
    apply Nat.not_even_iff_odd.mp
    rw [even_iff_two_dvd,Nat.dvd_div_iff_mul_dvd (v_dvd m),← pow_succ]
    intro e
    have h : v m + 1 ≤ v m := (Nat.prime_two.pow_dvd_iff_le_factorization p.ne').mp e
    omega

  let toll (k : ℕ) : ℕ :=
    if k ≤ 3 then 0 else if k = 4 then 3 else if k = 5 then 2 else 4

  have top_choose (n h k : ℕ) (hn : n+8=2^h) (hk : k ≤ n) :
      v (n.choose k) = v ((k+7).choose 7) := by
    have u := Nat.choose_mul (n := n+7) (k := k+7) (s := 7) (by omega)
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at u
    have c (j : ℕ) (hj : j ≤ n+7) : v ((n+7).choose j) = 0 := by
      rw [show n+7=2^h-1 by omega];exact v_mersenne_choose h j (by omega)
    have d := congrArg v u
    rw [v_mul (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)),
        v_mul (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)),
        c _ (by omega),c _ (by omega)] at d
    omega

  have six_values (k : ℕ) (small : k ≤ 6) :
      v ((k+7).choose 7) = if k=0 then 0 else if k=4 then 1 else
        if k=2 ∨ k=6 then 2 else 3 := by
    unfold v
    interval_cases k <;> decide +kernel

  have top_margin (k : ℕ) (large : 7 ≤ k) : Nat.log 2 (k+7) ≤ k-4 := by
    suffices Nat.log 2 (k+7) < k-3 by omega
    rw [Nat.log_lt_iff_lt_pow (by decide) (by omega)]
    induction k,large using Nat.le_induction with
    | base => decide
    | succ k h ih =>
      rw [show k+1-3=k-3+1 by omega,pow_succ]
      omega

  have top_bound (n h k : ℕ) (hn : n+8=2^h) (hk : k ≤ n) :
      v (n.choose k) + toll k ≤ k + (if k = 1 then 2 else 0) := by
    rw [top_choose n h k hn hk]
    unfold toll
    by_cases low : k ≤ 6
    · rw [six_values _ low]
      split_ifs <;> omega
    · have b : v ((k+7).choose 7) ≤ Nat.log 2 (k+7) := Nat.factorization_choose_le_log
      have := top_margin k (by omega)
      split_ifs <;> omega

  let oddPart (m : ℕ) := m / 2^v m

  let denominator (n : ℕ) := ∏ i : Fin n, oddPart ((n-1).choose i.val)

  let shift (k : ℕ) : ℕ := if k = 1 then 1 else 0

  let gramWeight (n : ℕ) (k : Fin n) : ℤ :=
    let b := (n-1).choose k.val
    (-1:ℤ)^k.val * ↑(denominator n / oddPart b) * 2^(k.val + 2*shift k.val - v b)

  have bin_pos (n : ℕ) (i : Fin n) : 0 < (n-1).choose i.val :=
    Nat.choose_pos (by omega)

  have den_dvd (n : ℕ) (i : Fin n) :
      oddPart ((n-1).choose i.val) ∣ denominator n :=
    dvd_prod_of_mem _ (mem_univ i)

  have den_quotient_odd (n : ℕ) (i : Fin n) :
      Odd (denominator n / oddPart ((n-1).choose i.val)) := by
    have e : Odd (denominator n) := prod_induction _ Odd (fun _ _ a b => a.mul b)
      (by decide) (fun i _ => nat_odd_part (bin_pos n i))
    have p : Odd ((denominator n / oddPart ((n-1).choose i.val)) *
        oddPart ((n-1).choose i.val)) := by rw [Nat.div_mul_cancel (den_dvd n i)];exact e
    exact (Nat.odd_mul.mp p).1

  have shift_two (k : ℕ) : 2*shift k = if k=1 then 2 else 0 := by
    unfold shift
    split <;> decide

  have weight_integral {n h : ℕ} (hn : n-1+8 = 2^h) (i : Fin n) :
      (2:ℤ)^toll i.val ∣ gramWeight n i := by
    have t := top_bound _ _ _ hn (show i.val ≤ n-1 by omega)
    rw [← shift_two] at t
    unfold gramWeight
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

  have weight_odd {n h : ℕ} (hn : n-1+8=2^h) (i : Fin n) (hi : i.val ≤ 3) :
      Odd (gramWeight n i) := by
    have u := six_values i.val (by omega)
    have e : i.val + 2*shift i.val - v ((n-1).choose i.val) = 0 := by
      rw [top_choose _ _ _ hn (show i.val ≤ n-1 by omega),shift_two,u]
      split_ifs <;> omega
    dsimp only [gramWeight]
    rw [e,pow_zero,mul_one]
    exact (show Odd (-1:ℤ) by decide).pow.mul (Int.natAbs_odd.mp
      (by rw [Int.natAbs_natCast]; exact den_quotient_odd n i))

  have weight_identity {n h : ℕ} (hn : n-1+8=2^h) (i : Fin n) :
      gramWeight n i * ((n-1).choose i.val:ℤ) =
        (denominator n:ℤ) * (-2:ℤ)^i.val * 2^(2*shift i.val) := by
    let b := (n-1).choose i.val
    have t : v b + toll i.val ≤ i.val + 2*shift i.val := by
      rw [shift_two]
      exact top_bound _ _ _ hn (by omega)
    have bu : b = oddPart b * 2^v b := (Nat.div_mul_cancel (v_dvd b)).symm
    have c : (denominator n / oddPart b) * oddPart b = denominator n :=
      Nat.div_mul_cancel (den_dvd n i)
    have z : 2^(i.val+2*shift i.val-v b) * (2:ℤ)^v b = 2^i.val * 2^(2*shift i.val) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : v b ≤ i.val+2*shift i.val), pow_add]
    change (-1:ℤ)^i.val * ↑(denominator n / oddPart b) *
      2^(i.val+2*shift i.val-v b) * (b:ℤ) = _
    have beq : (b:ℤ) = (oddPart b:ℤ)*2^v b := by exact_mod_cast bu
    have ceq : (↑(denominator n / oddPart b):ℤ)*(oddPart b:ℤ)=denominator n := by exact_mod_cast c
    rw [beq,show (-2:ℤ)=(-1)*2 by norm_num,mul_pow]
    calc
      _ = (-1:ℤ)^i.val * (↑(denominator n / oddPart b) * (oddPart b:ℤ)) *
        (2^(i.val+2*shift i.val-v b) * (2:ℤ)^v b) := by ring
      _ = _ := by rw [ceq,z];ring
  exact ⟨gramWeight n,denominator n,weight_odd hn,weight_integral hn,weight_identity hn⟩

lemma odd_square (m : ℕ) (om : Odd m) : (m:ℤ)*(m:ℤ) ≡ 1 [ZMOD 8] := by
  obtain ⟨k,e⟩ := om
  rw [e]
  push_cast
  rw [Int.modEq_iff_dvd]
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj]; push_cast; exact ⟨-(j:ℤ)*(2*j+1),by ring⟩
  · rw [hj]; push_cast; exact ⟨-((j:ℤ)+1)*(2*j+1),by ring⟩

lemma odd_invert (m : ℕ) (om : Odd m) (X U : ℤ)
    (e : X*m ≡ -U [ZMOD 8]) : X ≡ U * (-(m:ℤ)) [ZMOD 8] := by
  have a := e.mul_right (m:ℤ)
  have b := (odd_square m om).mul_left X
  rw [mul_one] at b
  rw [mul_assoc,neg_mul,← mul_neg] at a
  exact b.symm.trans a

lemma choose2 (m : ℕ) (pm : 0 < m) :
    (((8*m).choose 2 : ℕ) : ℤ) = 4*m*(8*m-1:ℤ) := by
  rw [Nat.choose_two_right,show (8*m)*(8*m-1)=2*(4*m*(8*m-1)) by ring]
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 8*m)]
  push_cast
  rfl

lemma weight_units (a : ℕ) (ha : Odd a) (W : Fin (8*a+1) → ℤ) (U : ℤ)
    (spec : ∀ i : Fin (8*a+1), W i * ((8*a).choose i.val:ℤ) =
        U * (-2:ℤ)^i.val * 2^(2*(if i.val=1 then 1 else 0))) :
    W 1 ≡ W 0 * (-(a:ℤ)) [ZMOD 8] ∧ W 2 ≡ W 0 * (-(a:ℤ)) [ZMOD 8] := by
  have pos : 0 < a := by obtain ⟨k,e⟩ := ha;omega
  have p1 : (1:Fin (8*a+1)).val = 1 := by
    change 1%(8*a+1)=1
    exact Nat.mod_eq_of_lt (by omega)
  have p2 : (2:Fin (8*a+1)).val = 2 := by
    change 2%(8*a+1)=2
    exact Nat.mod_eq_of_lt (by omega)
  have x := spec 0
  have y := spec 1
  have z := spec 2
  norm_num at x
  rw [p1,Nat.choose_one_right] at y
  rw [p2,choose2 a pos] at z
  norm_num at y z
  constructor
  · apply odd_invert _ ha
    have e : W 1 * (a:ℤ) = -W 0 := by rw [x];linarith
    rw [e]
  · apply odd_invert _ ha
    have e : W 2 * (a:ℤ) * (8*a-1:ℤ) = W 0 := by rw [x];linarith
    rw [Int.modEq_iff_dvd,e.symm]
    exact ⟨-W 2 * (a:ℤ)^2,by ring⟩

open OMA.R_oeis_a397445_R1_H2_R1 (krawtchouk_binomial_basis)

set_option maxHeartbeats 1500000 in
lemma vanish_scaled (n : ℕ) (W : Fin n → ℤ) (U : ℤ)
    (spec : ∀ i : Fin n, W i * ((n-1).choose i.val:ℤ) =
        U * (-2:ℤ)^i.val * 2^(2*(if i.val=1 then 1 else 0)))
    (vanish : (krawtchouk n).permanent = 0) :
    let L := fun i k : Fin n =>
      let g := if i.val%2=0 then 1 else 2*i.val
      (((g * i.val.choose k.val) / (2^(if k.val=1 then 1 else 0)) : ℕ):ℤ)
    Matrix.permanent (fun i j : Fin n => ∑ k, L i k * L j k * W k) = 0 := by
  intro L
  let part (n i k : ℕ) : ℤ :=
    if k ≤ i then ((n-1-k).choose (i-k) : ℤ) else 0

  have binomial_identity (n : ℕ) (i k : Fin n) :
      (((n-1).choose i.val):ℤ)*(i.val.choose k.val:ℤ) =
      ((n-1).choose k.val:ℤ)*part n i.val k.val := by
    unfold part
    split_ifs with h
    · exact_mod_cast Nat.choose_mul (n := n-1) h
    · simp [Nat.choose_eq_zero_of_lt (show i.val < k.val by omega)]

  have column_sum (n : ℕ) (i j : Fin n) :
      krawtchouk n i j =
        ∑ k : Fin n, (-2:ℤ)^k.val * (j.val.choose k.val:ℤ) * part n i.val k.val := by
    rw [krawtchouk_binomial_basis, Fin.sum_univ_eq_sum_range
      (fun k => (-2:ℤ)^k * (j.val.choose k:ℤ) * part n i.val k) n]
    rw [← sum_subset (s₁ := range (j.val+1)) (s₂ := range n)
        (range_mono (by omega : j.val+1 ≤ n))
        (f := fun k => (-2:ℤ)^k * (j.val.choose k:ℤ) * part n i.val k) (by
          intro k _ h
          simp [Nat.choose_eq_zero_of_lt (show j.val < k by have := mt mem_range.mpr h;omega)])]
    refine sum_congr rfl fun k _ => ?_
    unfold part
    split <;> simp
  let scaleAt := fun i : ℕ => if i%2=0 then 1 else 2*i
  let shift := fun k : ℕ => if k=1 then 1 else 0
  have entry_int (i k : Fin n) :
      L i k * 2^shift k.val = (scaleAt i.val:ℤ) * i.val.choose k.val := by
    have d : 2^shift k.val ∣ scaleAt i.val * i.val.choose k.val := by
      by_cases j : k.val = 1
      · simp only [shift, j, if_pos rfl, pow_one,Nat.choose_one_right]
        unfold scaleAt
        split
        · rw [one_mul];omega
        · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · simp [shift,j]
    change ((scaleAt i.val * i.val.choose k.val / 2^shift k.val : ℕ) : ℤ) * 2^shift k.val = _
    exact_mod_cast Nat.div_mul_cancel d
  let M := fun i j : Fin n => ∑ k, L i k * L j k * W k
  have step (i j : Fin n) : ((n-1).choose i.val:ℤ)*M i j =
      (scaleAt i.val:ℤ) * scaleAt j.val * U * krawtchouk n i j := by
    rw [show M i j = ∑ k, L i k * L j k * W k from rfl, column_sum, mul_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    apply mul_right_cancel₀ (show (2:ℤ)^(2*shift k.val) ≠ 0 by positivity)
    have e : (2:ℤ)^(2*shift k.val) = 2^shift k.val * 2^shift k.val := by
      rw [two_mul,pow_add]
    calc
      _ = ((n-1).choose i.val:ℤ) * (L i k*2^shift k.val) *
          (L j k*2^shift k.val)*W k := by rw [e];ring
      _ = (scaleAt i.val:ℤ) * scaleAt j.val * j.val.choose k.val *
          (((n-1).choose i.val:ℤ) * i.val.choose k.val) * W k := by
            rw [entry_int,entry_int];ring
      _ = (scaleAt i.val:ℤ) * scaleAt j.val * j.val.choose k.val * part n i.val k.val *
          (W k * ((n-1).choose k.val:ℤ)) := by
            rw [binomial_identity n i k];ring
      _ = _ := by rw [spec k];unfold shift;ring
  have total : (∏ i : Fin n, ((n-1).choose i.val:ℤ)) * Matrix.permanent M =
      (∏ i : Fin n, (scaleAt i.val:ℤ))^2 * U^n * (krawtchouk n).permanent := by
    unfold Matrix.permanent
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    calc
      _ = ∏ i : Fin n, ((n-1).choose (σ i).val:ℤ) * M (σ i) i := by
        rw [prod_mul_distrib,Equiv.prod_comp σ (fun j => ((n-1).choose j.val:ℤ))]
      _ = _ := by
        simp_rw [step]
        rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,
          Equiv.prod_comp σ (fun j => (scaleAt j.val:ℤ)),prod_const,card_univ,
          Fintype.card_fin,sq]
  rw [vanish, mul_zero] at total
  refine (mul_eq_zero.mp total).resolve_left (prod_ne_zero_iff.mpr ?_)
  intro i _
  exact_mod_cast Nat.choose_ne_zero (show i.val ≤ n-1 by omega)

lemma leading_nonzero (A B F : ℕ) (S : ℤ) (h : S ≡ 4 [ZMOD 8]) :
    ¬ (2:ℤ)^(A.factorial.factorization 2 + B.factorial.factorization 2 +
      F.factorial.factorization 2 + 3) ∣ ((A.factorial*B.factorial*F.factorial:ℕ):ℤ)*S := by
  unfold Int.ModEq at h
  have e : ¬8 ∣ S := by omega
  have nz : S ≠ 0 := by omega
  have p := Int.natAbs_pos.mpr nz
  have nd : ¬2^3 ∣ S.natAbs := by
    intro d
    apply e
    exact (Int.natCast_dvd.mpr d)
  have bound : S.natAbs.factorization 2 < 3 :=
    lt_of_not_ge fun u => nd ((Nat.prime_two.pow_dvd_iff_le_factorization p.ne').mpr u)
  intro dv
  let D := A.factorial.factorization 2 + B.factorial.factorization 2 +
    F.factorial.factorization 2
  have g : (2:ℕ)^(D+3) ∣ (((A.factorial*B.factorial*F.factorial:ℕ):ℤ)*S).natAbs := by
    rw [← Int.natCast_dvd]
    push_cast at dv ⊢
    exact dv
  rw [Int.natAbs_mul, Int.natAbs_natCast] at g
  have b := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity :
    A.factorial*B.factorial*F.factorial*S.natAbs ≠ 0)).mp g
  rw [Nat.factorization_mul (by positivity) p.ne',
    Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at b
  simp only [Finsupp.add_apply,D] at b
  omega

lemma eliminate_dyadic (first : H1)
    (a r : ℕ) (hr : 1 ≤ r) (size : a+1 = 2^r) (ha : 1 ≤ a) :
    (krawtchouk (8*a+1)).permanent ≠ 0 := by
  have h : 8*a+1-1+8 = 2^(r+3) := by rw [pow_add,← size];omega
  obtain ⟨W,U,odd,large,spec⟩ := choose_weights (8*a+1) (r+3) h
  have oa : Odd a := by
    have d : 2 ∣ a+1 := by rw [size];exact dvd_pow_self _ (by omega : r ≠ 0)
    rw [Nat.odd_iff];omega
  have x : Odd (W 0) := odd 0 (by change (0:ℕ) ≤ 3; decide)
  have units := weight_units a oa W U (by simpa only [Nat.add_sub_cancel] using spec)
  have four := leading_residue a r size hr _ _ _ x units.1 units.2
  intro zero
  have gram := vanish_scaled (8*a+1) W U spec zero
  have e := first r a hr size W odd large
  dsimp only at gram e four
  rw [gram,zero_sub,dvd_neg] at e
  exact leading_nonzero (4*a) (2*a+1) (2*a) _ four e

theorem main : H1 → H2 →
    OMA.R_oeis_a397445_R1_H2_R1.H1 := by
  intro first second n hn h8
  obtain ⟨a,ha,e⟩ : ∃ a : ℕ, 1 ≤ a ∧ n=8*a+1 := ⟨n/8,by omega,by omega⟩
  subst n
  by_cases ex : ∃ r : ℕ, 1 ≤ r ∧ a+1=2^r
  · obtain ⟨r,hr,p⟩ := ex
    exact eliminate_dyadic first a r hr p ha
  · have folded := double_fold a
    dsimp only at folded
    rw [folded]
    exact mul_ne_zero (by positivity) (second a ha ex)

end OMA.R_oeis_a397445_R1_H2_R1_H1_R2

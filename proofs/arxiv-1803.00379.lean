import OMAStatements.S_arxiv_1803_00379
import Mathlib

-- Lemma lem.L,AB of arXiv:1803.00379. Work in the ring of additive endomorphisms of R: left
-- multiplication l_i by A_i, right multiplication r_i by A_i and ad_i = r_i - l_i all commute,
-- so they lie in a commutative subalgebra. There l_i = r_i - ad_i, and the binomial theorem in
-- each coordinate gives Π_i l_i^{α_i} = Σ_{γ ≤ α} binom(α, γ) (-1)^{|γ|} (Π_i r_i^{α_i-γ_i}) (Π_i ad_i^{γ_i}).
-- Applied to L this reads A^α L = Σ_{γ ≤ α} binom(α, γ) (-1)^{|γ|} L_γ A^{α-γ}; the γ = 0 term is
-- L A^α, and moving it to the left gives the lemma.

namespace OMA.Proof_arxiv_1803_00379

open OMA.S_arxiv_1803_00379 Finset

section

variable {R : Type} [Ring R]

def lm (a : R) : AddMonoid.End R := AddMonoidHom.mulLeft a
def rm (a : R) : AddMonoid.End R := AddMonoidHom.mulRight a

lemma lm_apply (a x : R) : lm a x = a * x := rfl
lemma rm_apply (a x : R) : rm a x = x * a := rfl

lemma lm_mul (a b : R) : lm (a * b) = lm a * lm b := by
  ext x
  show a * b * x = a * (b * x)
  rw [mul_assoc]

lemma rm_mul (a b : R) : rm (a * b) = rm b * rm a := by
  ext x
  show x * (a * b) = x * a * b
  rw [mul_assoc]

lemma lm_one : lm (1 : R) = 1 := by
  ext x
  show 1 * x = x
  rw [one_mul]

lemma rm_one : rm (1 : R) = 1 := by
  ext x
  show x * 1 = x
  rw [mul_one]

lemma lm_pow (a : R) (k : ℕ) : lm a ^ k = lm (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, lm_one]
  | succ k ih => rw [pow_succ, ih, pow_succ, lm_mul]

lemma rm_pow (a : R) (k : ℕ) : rm a ^ k = rm (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, rm_one]
  | succ k ih => rw [pow_succ, ih, pow_succ', rm_mul]

lemma lm_list (l : List R) : (l.map lm).prod = lm l.prod := by
  induction l with
  | nil => simp [lm_one]
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, lm_mul]

lemma rm_list (l : List R) : (l.reverse.map rm).prod = rm l.prod := by
  induction l with
  | nil => simp [rm_one]
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.prod_cons, rm_mul]
    simp

lemma ofFn_apply {n : ℕ} (F : Fin n → AddMonoid.End R) (x : R) :
    (List.ofFn F).prod x = (List.ofFn fun i => (F i : R → R)).foldr (fun f g => f ∘ g) id x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.foldr_cons]
    show F 0 ((List.ofFn fun i => F i.succ).prod x) = _
    rw [ih]
    rfl

lemma foldr_ids (l : List (R → R)) (h : ∀ f ∈ l, f = id) :
    l.foldr (fun f g => f ∘ g) id = id := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.foldr_cons, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),
      h f List.mem_cons_self]
    rfl

end

set_option maxRecDepth 4000 in
theorem main_proof : ∀ (R : Type) [Ring R] (n : ℕ) (A : Fin n → R) (L : R),
    (∀ i j, A i * A j = A j * A i) → ∀ α : Fin n → ℕ,
      L * Apow A α - Apow A α * L =
        ∑ γ ∈ (Fintype.piFinset fun i => Finset.range (α i + 1)).filter (· ≠ 0),
          (((∏ i, (α i).choose (γ i) : ℕ) : ℤ) * (-1) ^ (∑ i, γ i - 1)) •
            (Lsub A L γ * Apow A (α - γ)) := by
  intro R _ n A L hA α
  set S : Set (AddMonoid.End R) := Set.range (fun i => lm (A i)) ∪ Set.range (fun i => rm (A i))
    with hS
  have hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · rw [← lm_mul, ← lm_mul, hA]
    · ext x
      exact (mul_assoc _ _ _).symm
    · ext x
      exact mul_assoc _ _ _
    · rw [← rm_mul, ← rm_mul, hA]
  set C := Algebra.adjoin ℤ S
  have hmc : ∀ a b : C, a * b = b * a :=
    fun a b => (Algebra.isMulCommutative_adjoin ℤ hcomm).is_comm.comm a b
  letI : CommRing C := { (inferInstance : Ring C) with mul_comm := hmc }
  let l : Fin n → C := fun i => ⟨lm (A i), Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩
  let r : Fin n → C := fun i => ⟨rm (A i), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  let d : Fin n → C := fun i => r i - l i
  set z : (Fin n → ℕ) → ℤ := fun γ => ((∏ i, (α i).choose (γ i) : ℕ) : ℤ) * (-1) ^ (∑ i, γ i)
    with hz
  -- the binomial expansion in the commutative ring C
  have key : ∏ i, l i ^ α i =
      ∑ γ ∈ Fintype.piFinset (fun i => range (α i + 1)),
        z γ • ((∏ i, r i ^ (α i - γ i)) * ∏ i, d i ^ γ i) := by
    have hl : ∀ i, l i = (-1 : C) * d i + r i := by intro i; simp only [d]; ring
    rw [Finset.prod_congr rfl (fun i _ => by rw [hl i, add_pow])]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [hz, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, zsmul_eq_mul]
    push_cast
    ring
  -- evaluation of products at L
  have hval : ∀ c : C, (c : AddMonoid.End R) = Subalgebra.val C c := fun c => rfl
  have evL : ∀ k : Fin n → ℕ, ((∏ i, l i ^ k i : C) : AddMonoid.End R) = lm (Apow A k) := by
    intro k
    rw [← List.prod_ofFn, hval, map_list_prod, List.map_ofFn]
    unfold Apow
    rw [← lm_list, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    simp [l, lm_pow]
  have evR : ∀ k : Fin n → ℕ, ((∏ i, r i ^ k i : C) : AddMonoid.End R) = rm (Apow A k) := by
    intro k
    rw [← List.prod_ofFn, ← List.prod_reverse, hval, map_list_prod, List.map_reverse,
      List.map_ofFn]
    unfold Apow
    rw [← rm_list, List.map_reverse, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.reverse
    apply congrArg List.ofFn
    funext i
    simp [r, rm_pow]
  have evD : ∀ γ : Fin n → ℕ, ((∏ i, d i ^ γ i : C) : AddMonoid.End R) L = Lsub A L γ := by
    intro γ
    rw [← List.prod_ofFn, hval, map_list_prod, List.map_ofFn, ofFn_apply]
    unfold Lsub
    congr 2
  have key' := congrArg (fun c : C => (c : AddMonoid.End R) L) key
  simp only [evL] at key'
  rw [show ((∑ γ ∈ Fintype.piFinset (fun i => range (α i + 1)),
        z γ • ((∏ i, r i ^ (α i - γ i)) * ∏ i, d i ^ γ i) : C) : AddMonoid.End R) L =
      ∑ γ ∈ Fintype.piFinset (fun i => range (α i + 1)),
        z γ • (Lsub A L γ * Apow A (α - γ)) by
    rw [hval, map_sum]
    erw [AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_zsmul]
    show z γ • ((C.val ((∏ i, r i ^ (α i - γ i)) * ∏ i, d i ^ γ i)) L) = _
    rw [map_mul]
    show z γ • ((C.val (∏ i, r i ^ (α i - γ i))) ((C.val (∏ i, d i ^ γ i)) L)) = _
    rw [← hval, ← hval, evD, evR]
    rfl] at key'
  rw [lm_apply] at key'
  have h0 : (0 : Fin n → ℕ) ∈ Fintype.piFinset (fun i => range (α i + 1)) := by
    simp [Fintype.mem_piFinset]
  rw [← Finset.add_sum_erase _ _ h0] at key'
  have hL0 : Lsub A L 0 = L := by
    unfold Lsub
    rw [foldr_ids]
    · rfl
    · intro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      rfl
  have hz0 : z 0 = 1 := by simp [hz]
  rw [hz0, hL0, one_smul, tsub_zero] at key'
  rw [key', Finset.filter_ne', ← sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hne : γ ≠ 0 := Finset.ne_of_mem_erase hγ
  have hpos : 1 ≤ ∑ i, γ i := by
    by_contra hc
    apply hne
    funext i
    have := Finset.sum_eq_zero_iff.mp (show ∑ i, γ i = 0 by omega) i (Finset.mem_univ i)
    simpa using this
  rw [← neg_smul]
  congr 1
  simp only [hz]
  obtain ⟨m, hm⟩ : ∃ m, ∑ i, γ i = m + 1 := ⟨∑ i, γ i - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  ring

end OMA.Proof_arxiv_1803_00379

open OMA.Proof_arxiv_1803_00379 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00379.main := main_proof

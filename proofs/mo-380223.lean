import OMAStatements.S_mo_380223
import Mathlib

-- Problem: mo-380223
-- Upstream: https://mathoverflow.net/questions/380223
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_380223
namespace OMA.Aux_mo_380223
open CliffordAlgebra
variable {α : Type} [Fintype α] [DecidableEq α]

lemma rel : Relations (generator (α := α)) := by
  intro i j
  unfold generator
  rw [ι_mul_ι_add_swap]
  unfold QuadraticMap.polar
  have evalQ (x : α → ℂ) : form α x = ∑ i, (1 : ℂ) • (x i * x i) := QuadraticMap.weightedSumSquares_apply _ _
  simp only [evalQ, one_smul, Pi.add_apply,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp
      norm_num
    · simp [h]
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

lemma expansion {A : Type} [Ring A] [Algebra ℂ A] (L : (α → ℂ) →ₗ[ℂ] A) (x : α → ℂ) :
    L x = ∑ i, x i • L (Pi.single i 1) := by
  conv => lhs; rw [← (Pi.basisFun ℂ α).sum_repr x]
  simp [Pi.basisFun_apply]

lemma universal {A : Type} [Ring A] [Algebra ℂ A] (g : α → A) (h : Relations g) :
    ∃! F : CliffordAlgebra (form α) →ₐ[ℂ] A, ∀ i, F (generator i) = g i := by
  let L := (Pi.basisFun ℂ α).constr ℂ g
  have e (i : α) : L (Pi.single i 1) = g i := by
    rw [← Pi.basisFun_apply]
    exact Module.Basis.constr_basis _ _ _ _
  have sq (x : α → ℂ) : L x * L x = algebraMap ℂ A (form α x) := by
    apply (smul_right_injective A (show (2 : ℂ) ≠ 0 by norm_num))
    dsimp only
    rw [two_smul, expansion L x]
    simp only [Finset.sum_mul, Finset.mul_sum, e, smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
    conv => lhs; rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, smul_smul]
    simp_rw [show ∀ i j, (x i * x j) • (g j * g i) + (x j * x i) • (g i * g j) =
        (x i * x j) • (if i = j then (2 : A) else 0) from fun i j => by
          rw [mul_comm (x j), ← smul_add, add_comm, h]]
    simp [form, QuadraticMap.weightedSumSquares_apply, Algebra.smul_def,
      Finset.mul_sum, map_ofNat, mul_two, two_mul]
  refine ⟨lift _ ⟨L, sq⟩, fun i => (lift_ι_apply L sq _).trans (e i), ?_⟩
  intro F hF
  apply hom_ext
  apply (Pi.basisFun ℂ α).ext
  intro i
  rw [Pi.basisFun_apply]
  exact (hF i).trans ((lift_ι_apply L sq _).trans (e i)).symm

variable {n : ℕ}

lemma cons (i : Fin n) (l : List (Fin n)) :
    word (i :: l) = generator i * word l := rfl

lemma insertWord (i : Fin n) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    ∃ (m : List (Fin n)) (c : ℂ), m.Pairwise (· < ·) ∧
      (∀ k ∈ m, k = i ∨ k ∈ l) ∧ generator i * word l = c • word m := by
  by_cases a : ∀ k ∈ l, i < k
  · exact ⟨i :: l, 1, List.pairwise_cons.mpr ⟨a, hl⟩,
      fun k hk => List.mem_cons.mp hk, by rw [one_smul, cons]⟩
  induction l with
  | nil => simp at a
  | cons j l ih =>
    obtain ⟨b, d⟩ := List.pairwise_cons.mp hl
    have ji : j ≤ i := le_of_not_gt fun h => a (by
      simp only [List.mem_cons]
      rintro k (rfl | hk)
      · exact h
      · exact h.trans (b k hk))
    rcases ji.eq_or_lt with rfl | lt
    · refine ⟨l, 1, d, fun k hk => Or.inr (List.mem_cons_of_mem _ hk), ?_⟩
      rw [cons, ← mul_assoc, one_smul]
      have q : form (Fin n) (Pi.single j 1) = 1 := by
        simp [form, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]
      unfold generator
      rw [ι_sq_scalar, q, map_one, one_mul]
    · have step : ∃ (m : List (Fin n)) (c : ℂ), m.Pairwise (· < ·) ∧
          (∀ k ∈ m, k = i ∨ k ∈ l) ∧ generator i * word l = c • word m := by
        by_cases t : ∀ k ∈ l, i < k
        · exact ⟨i :: l, 1, List.pairwise_cons.mpr ⟨t, d⟩,
            fun k hk => List.mem_cons.mp hk, by rw [one_smul, cons]⟩
        exact ih d t
      obtain ⟨m,c,hm,sub,eq⟩ := step
      refine ⟨j :: m, -c, List.pairwise_cons.mpr ⟨?_, hm⟩, ?_, ?_⟩
      · intro k hk
        rcases sub k hk with rfl | h
        · exact lt
        exact b k h
      · simp only [List.mem_cons]
        grind
      · have r := rel i j
        rw [if_neg lt.ne'] at r
        rw [cons, ← mul_assoc, eq_neg_of_add_eq_zero_left r, neg_mul, mul_assoc,
          eq, cons, mul_smul_comm, neg_smul]

lemma spanning (n : ℕ) :
    Submodule.span ℂ (Set.range fun l : {l : List (Fin n) // l.Pairwise (· < ·)} =>
      word l.val) = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun l : {l : List (Fin n) // l.Pairwise (· < ·)} =>
      word l.val)
  have mem (l : List (Fin n)) (hl : l.Pairwise (· < ·)) : word l ∈ S :=
    Submodule.subset_span ⟨⟨l,hl⟩,rfl⟩
  apply top_unique
  intro x hxTop
  clear hxTop
  change x ∈ S
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r (mem [] .nil)
  | add x y hx hy => exact S.add_mem hx hy
  | ι_mul x v hx =>
    rw [expansion _ v, Finset.sum_mul]
    apply S.sum_mem
    intro i _
    rw [smul_mul_assoc]
    apply S.smul_mem
    change generator i * x ∈ S
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨l,hl⟩,rfl⟩ := hy
      obtain ⟨m,c,hm,_,e⟩ := insertWord i l hl
      exact e.symm ▸ S.smul_mem c (mem m hm)
    | zero => rw [mul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact S.smul_mem c ha

noncomputable def pref (j : Fin n) (s : Fin n → Bool) :=
  ∏ k ∈ Finset.univ.filter (· < j), sign (s k)

lemma signs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

lemma prefSq (j : Fin n) (s : Fin n → Bool) : pref j s * pref j s = 1 := by
  simp [pref, ← Finset.prod_mul_distrib, signs]

lemma toggle (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

lemma prefFlip (i j : Fin n) (s : Fin n → Bool) :
    pref j (S_mo_380223.flip i s) = (if i < j then -1 else 1) * pref j s := by
  have e (k : Fin n) : sign (S_mo_380223.flip i s k) = (if i = k then -1 else 1) * sign (s k) := by
    by_cases h : i = k
    · subst k
      simp [S_mo_380223.flip, toggle]
    · simp [S_mo_380223.flip, h, Ne.symm h]
  simp only [pref, e, Finset.prod_mul_distrib]
  simp

lemma twice (i : Fin n) (s : Fin n → Bool) : S_mo_380223.flip i (S_mo_380223.flip i s) = s := by
  funext k
  by_cases h : k = i <;> simp [S_mo_380223.flip, h]

lemma commuteFlip (i j : Fin n) (s : Fin n → Bool) :
    S_mo_380223.flip i (S_mo_380223.flip j s) = S_mo_380223.flip j (S_mo_380223.flip i s) := by
  by_cases h : i = j
  · rw [h]
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> simp_all [S_mo_380223.flip]

lemma act (i : Fin n) (y : Bool) (f : SpinSpace n) (s : Fin n → Bool) :
    pauliString i y f s =
      pref i s * (if y then -Complex.I * sign (s i) else 1) * f (S_mo_380223.flip i s) := rfl

lemma pauliRel (n : ℕ) : Relations (fun p : Fin n × Bool => pauliString p.1 p.2) := by
  rintro ⟨i,y⟩ ⟨j,z⟩
  apply LinearMap.ext
  intro f
  funext s
  rw [show (2 : Module.End ℂ (SpinSpace n)) = 1 + 1 by exact one_add_one_eq_two.symm]
  simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, act, prefFlip]
  by_cases h : i = j
  · subst j
    simp only [twice, lt_self_iff_false, if_false, one_mul]
    have p : pref i s ^ 2 = 1 := by rw [sq, prefSq]
    have t : sign (s i) ^ 2 = 1 := by rw [sq, signs]
    cases y <;> cases z <;>
      simp [S_mo_380223.flip, toggle] <;>
      ring_nf <;> simp [p, t, Complex.I_sq]
  · rw [commuteFlip j i]
    cases y <;> cases z <;> rcases lt_or_gt_of_ne h with a | a <;>
      simp [h, Ne.symm h, a, a.not_gt, S_mo_380223.flip] <;> ring

lemma commutator (i j k : Fin n) :
    (generator i * generator j) * generator k - generator k * (generator i * generator j) =
    (if j = k then (2 : ℂ) else 0) • generator i -
    (if i = k then (2 : ℂ) else 0) • generator j := by
  rw [show (generator i * generator j) * generator k - generator k * (generator i * generator j) =
      generator i * (generator j * generator k + generator k * generator j) -
      (generator i * generator k + generator k * generator i) * generator j by noncomm_ring,
    rel j k, rel i k]
  split_ifs <;> simp [mul_two, two_mul, two_smul]

end OMA.Aux_mo_380223
open OMA.Aux_mo_380223

theorem OMA.solution : type_of% @OMA.S_mo_380223.main := by
  constructor
  · intro n
    exact ⟨rel, fun _ _ _ g h => universal g h, spanning n, commutator⟩
  intro n
  refine ⟨universal _ (pauliRel n), ?_, ?_⟩
  · intro j f s
    rw [Module.End.mul_apply, act, act, twice, prefFlip]
    simp [S_mo_380223.flip, toggle]
    ring_nf
    rw [Complex.I_sq, sq, prefSq]
    ring
  · intro i j h f s
    have lt : i < j := by omega
    have e : pref j s = sign (s i) * pref i s := by
      have u : Finset.univ.filter (· < j) = insert i (Finset.univ.filter (· < i)) := by
        ext k
        simp
        omega
      unfold pref
      rw [u, Finset.prod_insert (by simp)]
    rw [Module.End.mul_apply, act, act, prefFlip, if_pos lt, e]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring_nf
    simp [sq, Complex.I_mul_I, signs, prefSq]

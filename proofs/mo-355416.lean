import OMAStatements.S_mo_355416
import Mathlib

open OMA.S_mo_355416

namespace AgentA
noncomputable def p {m : ℕ} (x : Fin m × Fin m) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim (fun i => if i = x.1 then 1 else 0) (fun i => if i = x.2 then 1 else 0)

lemma norm_p {m : ℕ} (x : Fin m × Fin m) : normOne (p x) = 2 := by
  classical
  simp only [normOne, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [apply_ite abs, abs_one, abs_zero]
  norm_num

lemma delta_distance {m : ℕ} (a b : Fin m) :
    (∑ i : Fin m, |(if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)|) =
      if a = b then 0 else 2 := by
  classical
  split_ifs with h
  · subst b
    simp
  · have hf : ∀ i : Fin m,
        |(if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)| =
          (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      intro i
      by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all
    simp_rw [hf]
    rw [Finset.sum_add_distrib]
    norm_num

lemma distance_p {m : ℕ} (x y : Fin m × Fin m) :
    normOne (p x - p y) =
      (if x.1 = y.1 then 0 else 2) + (if x.2 = y.2 then 0 else 2) := by
  classical
  simp only [normOne, Fintype.sum_sum_type, Pi.sub_apply, p, Sum.elim_inl, Sum.elim_inr]
  rw [delta_distance, delta_distance]

lemma gram_p {m : ℕ} (x y : Fin m × Fin m) :
    gram p x y = -4 + 6 * (if x.1 = y.1 then 1 else 0) +
      6 * (if x.2 = y.2 then 1 else 0) - 4 * (if x = y then 1 else 0) := by
  classical
  rw [gram, norm_p, norm_p, distance_p]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp_all [Prod.ext_iff] <;> norm_num

lemma injective_p {m : ℕ} : Function.Injective (@p m) := by
  classical
  intro x y h
  have h₁ := congrFun h (Sum.inl x.1)
  have h₂ := congrFun h (Sum.inr x.2)
  simp only [p, Sum.elim_inl, Sum.elim_inr, ite_true] at h₁ h₂
  apply Prod.ext
  · by_contra hn
    simp [hn] at h₁
  · by_contra hn
    simp [hn] at h₂
end AgentA

open Finset
namespace Hamming
noncomputable def v (m : ℕ) (j : Fin m × Fin m) (x : Fin (m+1) × Fin (m+1)) : ℝ :=
  (if x = (j.1.castSucc,j.2.castSucc) then 1 else 0) -
  (if x = (j.1.castSucc,Fin.last m) then 1 else 0) -
  (if x = (Fin.last m,j.2.castSucc) then 1 else 0) +
  (if x = (Fin.last m,Fin.last m) then 1 else 0)
noncomputable def G (m : ℕ) (x y : Fin (m+1) × Fin (m+1)) : ℝ :=
  -4 + 6*(if x.1=y.1 then 1 else 0) + 6*(if x.2=y.2 then 1 else 0) - 4*(if x=y then 1 else 0)
lemma v_coord (m : ℕ) (j k : Fin m × Fin m) : v m j (k.1.castSucc,k.2.castSucc) = if k=j then 1 else 0 := by
  simp [v, Prod.ext_iff]
lemma li (m : ℕ) : LinearIndependent ℝ (v m) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h := congrFun hg (k.1.castSucc,k.2.castSucc)
  simpa [Finset.sum_apply, v_coord] using h
lemma eigen (m : ℕ) (j : Fin m × Fin m) (x : Fin (m+1) × Fin (m+1)) :
    (∑ y, G m x y * v m j y) = -4 * v m j x := by
  classical
  simp only [v, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G]
  split_ifs <;> ring
lemma size (ε : ℝ) (he : 0 < ε) : ∃ m : ℕ,
    (1-ε)*((m+1:ℕ):ℝ)^2 < (m:ℝ)^2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 / ε) 2)
  refine ⟨m, ?_⟩
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hm2 : (2:ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hεm : 4 < (m:ℝ) * ε := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hm)
  have hprod := mul_lt_mul_of_pos_right hεm (by linarith : (0:ℝ) < m)
  have hextra := mul_nonneg he.le (by linarith : (0:ℝ) ≤ 2*(m:ℝ)+1)
  push_cast
  nlinarith
end Hamming

theorem OMA.solution : type_of% @OMA.S_mo_355416.main := by
  intro ε he
  obtain ⟨m, hm⟩ := Hamming.size ε he
  refine ⟨Fin (m+1) × Fin (m+1), Fin m × Fin m,
    Fin (m+1) ⊕ Fin (m+1), inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨AgentA.p, AgentA.injective_p, ?_, Hamming.v m, Hamming.li m, ?_, ?_⟩
  · simp
  · intro j
    refine ⟨-4, by norm_num, ?_⟩
    intro x
    simpa only [AgentA.gram_p, Hamming.G] using Hamming.eigen m j x
  · simpa [Fintype.card_prod, pow_two] using hm

import OMAStatements.S_mo_114805
import Mathlib
open OMA.S_mo_114805
namespace Work
variable {A : Type*} [Ring A] [Algebra ℂ A]
def center (φ : A →ₗ[ℂ] ℂ) (x : Fin 2 × A) : Fin 2 × A :=
  (x.1, x.2 - φ x.2 • (1 : A))
def total (t : List (ℂ × Word A)) : A :=
  (t.map (fun p => p.1 • wordProduct p.2)).sum
lemma total_cons (x : Fin 2 × A) (t : List (ℂ × Word A)) :
    total (t.map (fun p => (p.1, x :: p.2))) = x.2 * total t := by
  induction t with
  | nil => simp [total]
  | cons p t ih => simpa [total, wordProduct, mul_add, mul_smul_comm] using congrArg (fun z => p.1 • (x.2 * wordProduct p.2) + z) ih
lemma total_scale (c : ℂ) (t : List (ℂ × Word A)) :
    total (t.map (fun p => (c * p.1, p.2))) = c • total t := by
  induction t with
  | nil => simp [total]
  | cons p t ih => simpa [total, smul_add, mul_smul] using congrArg (fun z => (c * p.1) • wordProduct p.2 + z) ih
lemma expansion (φ : A →ₗ[ℂ] ℂ) (w : Word A) :
    wordProduct (w.map (center φ)) = wordProduct w + total (properTerms φ w) := by
  induction w with
  | nil => simp [wordProduct, properTerms, total]
  | cons x xs ih =>
    have ht : total (properTerms φ (x :: xs)) =
        x.2 * total (properTerms φ xs) + (-φ x.2) • (wordProduct xs + total (properTerms φ xs)) := by
      simp only [properTerms, total, List.map_append, List.sum_append]
      change total ((properTerms φ xs).map (fun p => (p.1, x :: p.2))) +
        total (((1, xs) :: properTerms φ xs).map (fun p => (-φ x.2 * p.1, p.2))) = _
      rw [total_cons, total_scale]
      simp [total]
    rw [ht]
    change (x.2 - φ x.2 • 1) * wordProduct (xs.map (center φ)) = _
    rw [ih]
    simp [wordProduct, sub_mul, mul_add, smul_mul_assoc, smul_add, neg_smul]
    noncomm_ring
lemma eval_total (φ : A →ₗ[ℂ] ℂ) (t : List (ℂ × Word A)) :
    φ (total t) = (t.map (fun p => p.1 * φ (wordProduct p.2))).sum := by
  induction t with
  | nil => simp [total]
  | cons p t ih => simpa [total, map_add, map_smul] using congrArg (fun z => p.1 * φ (wordProduct p.2) + z) ih
end Work

theorem OMA.solution : type_of% @OMA.S_mo_114805.main := by
  intro A _ _ φ S h1 hf
  refine ⟨?_, ?_, ?_⟩
  · intro w hn hc hm
    have hz : φ (wordProduct (w.map (Work.center φ))) = 0 := by
      apply hf
      · simpa using hn
      · simpa [List.isChain_map, Work.center] using hc
      · intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        constructor
        · exact (S x.1).sub_mem (hm x hx) ((S x.1).smul_mem (S x.1).one_mem _)
        · simp [Work.center, map_sub, map_smul, h1]
    rw [Work.expansion, map_add, Work.eval_total] at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro w
    induction w with
    | nil => simp [properTerms]
    | cons x xs ih =>
      intro p hp
      simp only [properTerms, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · simpa using ih q hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · have := ih q hq; simp only [List.length_cons]; omega
  · intro u v i x y
    simp [wordProduct, List.map_append, List.prod_append, mul_assoc]

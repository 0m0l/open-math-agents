import OMAStatements.S_mo_114805
import Mathlib

open OMA.S_mo_114805

theorem OMA.negsum {α B : Type*} [AddCommGroup B] (l : List α) (f : α → B) :
    (l.map fun p => -f p).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; abel

theorem OMA.key {A : Type*} [Ring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ) (w : Word A) :
    (w.map fun p => p.2 - algebraMap ℂ A (φ p.2)).prod =
      wordProduct w + ((properTerms φ w).map fun p => p.1 • wordProduct p.2).sum := by
  induction w with
  | nil => simp [properTerms, wordProduct]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [properTerms, List.map_append, List.map_map, List.sum_append, List.map_cons,
      List.sum_cons, Function.comp_def, wordProduct, List.prod_cons]
    rw [sub_mul, mul_add, mul_add]
    have h1 : x.2 * ((properTerms φ xs).map fun p => p.1 • (p.2.map Prod.snd).prod).sum =
        ((properTerms φ xs).map fun p => p.1 • (x.2 * (p.2.map Prod.snd).prod)).sum := by
      rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro p _
      simp
    have h2 : ((properTerms φ xs).map fun p => (-φ x.2 * p.1) • (p.2.map Prod.snd).prod).sum =
        -(algebraMap ℂ A (φ x.2) * ((properTerms φ xs).map fun p => p.1 • (p.2.map Prod.snd).prod).sum) := by
      rw [← List.sum_map_mul_left, ← OMA.negsum]; congr 1; apply List.map_congr_left; intro p _
      simp [Algebra.smul_def, mul_assoc]
    have h3 : (-φ x.2 * 1) • (xs.map Prod.snd).prod = -(algebraMap ℂ A (φ x.2) * (xs.map Prod.snd).prod) := by
      simp [Algebra.smul_def]
    rw [h1, h2, h3]
    abel

theorem OMA.lengths {A : Type*} [Ring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ) (w : Word A) :
    ∀ p, p ∈ properTerms φ w → p.2.length < w.length := by
  induction w with
  | nil => intro p hp; simp [properTerms] at hp
  | cons x xs ih =>
    intro p hp
    simp only [properTerms, List.mem_append, List.mem_map, List.mem_cons] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq | hq, rfl⟩
    · have := ih q hq; simp; omega
    · subst hq; simp
    · have := ih q hq; simp; omega

theorem OMA.solution : type_of% @OMA.S_mo_114805.main := by
  intro A _ _ φ S hφ1 hfree
  refine ⟨?_, fun w p hp => OMA.lengths φ w p hp, ?_⟩
  · intro w hne hch hS
    have hcen : ∀ b : A, φ (b - algebraMap ℂ A (φ b)) = 0 := by
      intro b
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one, sub_self]
    have h0 := hfree (w.map fun p => (p.1, p.2 - algebraMap ℂ A (φ p.2)))
      (by simpa using hne)
      (by rw [List.isChain_map]; exact hch)
      (by
        intro p hp
        rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact ⟨Subalgebra.sub_mem _ (hS q hq) (Subalgebra.algebraMap_mem _ _), hcen q.2⟩)
    have hw : wordProduct (w.map fun p => (p.1, p.2 - algebraMap ℂ A (φ p.2))) =
        (w.map fun p => p.2 - algebraMap ℂ A (φ p.2)).prod := by
      simp [wordProduct, List.map_map, Function.comp_def]
    rw [hw, OMA.key, map_add, map_list_sum, List.map_map] at h0
    apply eq_neg_of_add_eq_zero_left
    rw [← h0]
    congr 2
    apply List.map_congr_left
    intro p _
    simp
  · intro u v i x y
    congr 1
    simp [wordProduct, List.map_append, List.prod_append, List.prod_cons, mul_assoc]

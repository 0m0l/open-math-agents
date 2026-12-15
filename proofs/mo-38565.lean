import OMAStatements.S_mo_38565
import Mathlib

namespace Bound
noncomputable section
variable {K G V : Type} [Field K] [CharZero K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]
variable (ρ : G →* (V →ₗ[K] V))
private def word (l : List V) : ExteriorAlgebra K V := (l.map (ExteriorAlgebra.ι K)).prod
private def actw (g : G) (l : List V) : ExteriorAlgebra K V := word ((l.map (ρ g)))
private def trw (l : List V) := ∑ g : G, actw ρ g l
private def mix (s t : G) (l : List (V × V)) : ExteriorAlgebra K V := word (l.map fun p => ρ t p.1 - ρ s p.2)
private def dbl (u : List V) (l : List (V × V)) (v : List V) := ∑ s : G, ∑ t : G, actw ρ t u * mix ρ s t l * actw ρ s v
private lemma swapvec (a b : V) : ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b = -(ExteriorAlgebra.ι K b * ExteriorAlgebra.ι K a) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := K) (a+b)
  simpa [map_add, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, eq_neg_iff_add_eq_zero] using h
private lemma pushvec (a : V) (l : List V) : ExteriorAlgebra.ι K a * word (K := K) l = ((-1 : K)^l.length) • (word (K := K) l * ExteriorAlgebra.ι K a) := by
  induction l with
  | nil => simp [word]
  | cons b l ih =>
    change _ * (ExteriorAlgebra.ι K b * word l) = _
    rw [← mul_assoc, swapvec, neg_mul, mul_assoc, ih]
    simp [word, pow_succ, mul_smul, mul_smul_comm, mul_assoc]
private lemma dblstep (u v : List V) (p : V × V) (l : List (V × V)) :
    dbl ρ u (p::l) v = dbl ρ (u++[p.1]) l v - ((-1 : K)^l.length) • dbl ρ u l (p.2::v) := by
  unfold dbl
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have he := pushvec (K := K) (ρ s p.2) (l.map fun q => ρ t q.1 - ρ s q.2)
  simp only [List.length_map] at he
  change _ * ((ExteriorAlgebra.ι K (ρ t p.1 - ρ s p.2)) * mix ρ s t l) * _ = _
  have ha : actw ρ t (u ++ [p.1]) = actw ρ t u * ExteriorAlgebra.ι K (ρ t p.1) := by simp [actw, word]
  rw [ha, map_sub, sub_mul, mul_sub, sub_mul]
  change _ - _ * (ExteriorAlgebra.ι K (ρ s p.2) * word _) * _ = _
  rw [he]
  simp [actw, word, mul_smul_comm, smul_mul_assoc, mul_assoc, mix]
private lemma dblmem (S : Subalgebra K (ExteriorAlgebra K V)) (n : ℕ)
    (hs : ∀ w : List V, w.length < n → trw ρ w ∈ S) (u : List V) (l : List (V × V)) (v : List V)
    (hu : 0 < u.length) (hlen : u.length + l.length + v.length = n) :
    dbl ρ u l v - trw ρ (u ++ l.map Prod.fst) * trw ρ v ∈ S := by
  induction l generalizing u v with
  | nil =>
    simp [dbl, mix, word, trw, Finset.sum_mul, Finset.mul_sum]
  | cons p l ih =>
    have h₁ := ih (u ++ [p.1]) v (by simp) (by simp_all; omega)
    have h₂ := ih u (p.2::v) hu (by simp_all; omega)
    have h₃ := S.mul_mem (hs (u ++ l.map Prod.fst) (by simp_all; omega)) (hs (p.2::v) (by simp_all; omega))
    have h₄ := S.add_mem h₂ h₃
    simp only [sub_add_cancel] at h₄
    have hh := S.sub_mem h₁ (S.smul_mem h₄ ((-1 : K)^l.length))
    rw [dblstep]
    simpa only [List.map_cons, List.append_assoc, List.singleton_append, sub_right_comm] using hh
private lemma word_zero (l : List V) (h : (0 : V) ∈ l) : word (K := K) l = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with h | h
    · subst a; simp [word]
    · change _ * word (K := K) l = 0
      rw [ih h, mul_zero]
private lemma canceldeg (S : Subalgebra K (ExteriorAlgebra K V)) (a : V) (l : List V)
    (hg : Fintype.card G ≤ l.length)
    (hs : ∀ w : List V, w.length < (a::l).length → trw ρ w ∈ S) : trw ρ (a::l) ∈ S := by
  classical
  let f (i : Fin l.length) : G := if hi : i.val < Fintype.card G then (Fintype.equivFin G).symm ⟨i.val, hi⟩ else 1
  let L := List.ofFn fun i : Fin l.length => (l[i], ρ (f i) l[i])
  have hL : L.map Prod.fst = l := by simp [L, List.map_ofFn, Function.comp_def]
  have hz (s t : G) : mix ρ s t L = 0 := by
    apply word_zero
    let j := Fintype.equivFin G (s⁻¹ * t)
    let i : Fin l.length := ⟨j.val, lt_of_lt_of_le j.isLt hg⟩
    have hf : f i = s⁻¹ * t := by simp [f, i, j, (Fintype.equivFin G (s⁻¹ * t)).isLt]
    rw [List.mem_map]
    refine ⟨(l[i], ρ (f i) l[i]), List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    simp only [hf, sub_eq_zero]
    change (ρ t) _ = ((ρ s * ρ (s⁻¹ * t))) _
    rw [← map_mul, mul_inv_cancel_left]
  have hd := dblmem ρ S (a::l).length hs [a] L [] (by simp) (by simp [L]; omega)
  rw [hL] at hd
  simp only [dbl, hz, mul_zero, zero_mul, Finset.sum_const_zero, zero_sub, neg_mem_iff, List.singleton_append] at hd
  have hn : trw ρ [] = (Fintype.card G : K) • (1 : ExteriorAlgebra K V) := by simp [trw, actw, word, Nat.cast_smul_eq_nsmul]
  rw [hn, mul_smul_comm, mul_one] at hd
  simpa [smul_smul, Fintype.card_ne_zero] using S.smul_mem hd (Fintype.card G : K)⁻¹
private lemma map_word (g : G) (l : List V) : ExteriorAlgebra.map (ρ g) (word l) = actw ρ g l := by
  induction l with
  | nil => simp [word, actw]
  | cons a l ih =>
    change ExteriorAlgebra.map (ρ g) (ExteriorAlgebra.ι K a * word l) = _
    rw [map_mul, ih]; simp [actw, word]
private lemma trfixed (l : List V) (g : G) : ExteriorAlgebra.map (ρ g) (trw ρ l) = trw ρ l := by
  unfold trw
  rw [map_sum]
  calc
    _ = ∑ t : G, actw ρ (g*t) l := by
      apply Finset.sum_congr rfl; intro t _
      rw [actw, map_word]
      simp [actw, List.map_map, map_mul, Function.comp_def]; rfl
    _ = _ := Equiv.sum_comp (Equiv.mulLeft g) (actw ρ · l)
private lemma word_deg (l : List V) : word (K := K) l ∈ (LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V)) ^ l.length := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [List.length_cons, pow_succ']
    exact Submodule.mul_mem_mul ⟨a, rfl⟩ ih
private def gens := Algebra.adjoin K {x : ExteriorAlgebra K V | (∀ g : G, ExteriorAlgebra.map (ρ g) x = x) ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ Nat.card G ∧ x ∈ (LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V)) ^ i}
private lemma trmem (l : List V) : trw ρ l ∈ gens ρ := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [trw, actw, word, Subalgebra.natCast_mem]
    | cons a l =>
      by_cases h : (a::l).length ≤ Nat.card G
      · apply Algebra.subset_adjoin
        refine ⟨trfixed ρ _, _, by simp, h, Submodule.sum_mem _ fun g _ => ?_⟩
        change word ((a::l).map (ρ g)) ∈ _
        simpa only [List.length_map] using word_deg (K := K) ((a::l).map (ρ g))
      · apply canceldeg ρ _ a l (by rw [Nat.card_eq_fintype_card, List.length_cons] at h; omega)
        intro w hw
        exact ih w.length (hn ▸ hw) w rfl
private lemma allmem (x : ExteriorAlgebra K V) (hx : ∀ g, ExteriorAlgebra.map (ρ g) x = x) : x ∈ gens ρ := by
  classical
  let R := ∑ g : G, (ExteriorAlgebra.map (ρ g)).toLinearMap
  let P (y : ExteriorAlgebra K V) := ∀ u : List V, R (word u * y) ∈ gens ρ
  have h (z : ExteriorAlgebra K V) : ∀ y, P y → P (z*y) := by
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      intro y hy u
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, map_smul]
      exact (gens ρ).smul_mem (hy u) r
    | ι a =>
      intro y hy u
      have he : word (K := K) (u++[a]) = word u * ExteriorAlgebra.ι K a := by simp [word]
      simpa only [he, mul_assoc] using hy (u++[a])
    | mul a b ih₁ ih₂ => intro y hy; rw [mul_assoc]; exact ih₁ _ (ih₂ _ hy)
    | add a b ih₁ ih₂ =>
      intro y hy u
      rw [add_mul, mul_add, map_add]
      exact (gens ρ).add_mem (ih₁ _ hy u) (ih₂ _ hy u)
  have ho : P 1 := by
    intro u
    simp only [mul_one, R, LinearMap.sum_apply, AlgHom.toLinearMap_apply, map_word]
    exact trmem ρ u
  have hz := h x 1 ho []
  simp only [word, List.map_nil, List.prod_nil, one_mul, mul_one, R, LinearMap.sum_apply, AlgHom.toLinearMap_apply, hx, Finset.sum_const, Finset.card_univ] at hz
  rw [← Nat.cast_smul_eq_nsmul K] at hz
  simpa [smul_smul, Fintype.card_ne_zero] using (gens ρ).smul_mem hz (Fintype.card G : K)⁻¹
end
end Bound

theorem OMA.solution : type_of% @OMA.S_mo_38565.main := by
  intro K _ _ G _ _ V _ _ _ ρ
  classical
  ext x
  constructor
  · intro hx
    letI := Fintype.ofFinite G
    exact Bound.allmem ρ x hx
  · intro hx
    change x ∈ Algebra.adjoin K _ at hx
    change ∀ g : G, ExteriorAlgebra.map (ρ g) x = x
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact h.1
    | algebraMap r => intro g; simp
    | add a b ha hb ia ib => intro g; simp [ia g, ib g]
    | mul a b ha hb ia ib => intro g; simp [ia g, ib g]

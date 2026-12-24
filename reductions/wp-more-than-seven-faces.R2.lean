import OMAStatements.S_wp_more_than_seven_faces

-- Reduction wp-more-than-seven-faces.R2 of Polyhedra with more than seven mutually adjacent faces
-- Credit: @yuka30240
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_more_than_seven_faces_R2

open OMA.S_wp_more_than_seven_faces
open Finset

-- The chamber problem is algebraic. Signs are positive on the chosen inner
-- sides. The scale is eight so all the coefficients can be integral.
def H1 : Prop :=
  ∃ (n : ℕ) (_ : 7 < n) (A : Fin n → (E3 →ₗ[ℝ] ℝ)) (b : Fin n → ℝ)
    (T : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℤ),
  let h := fun i x => b i - A i x
  let cell := fun s : Fin n → Bool => ∃ x : E3, ∀ i, if s i then 0 < h i x else h i x < 0
  let P := fun s : Fin n → Bool =>
    ∑ t ∈ T, c t * ∏ i ∈ t, if s i then (1:ℤ) else -1
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∃! x : E3, h i x = 0 ∧ h j x = 0 ∧ h k x = 0) ∧
  (∀ x : E3, (univ.filter fun i => h i x = 0).card ≤ 3) ∧
  (∀ t ∈ T, t.card = 1 ∨ (t.card = 3 ∧ (c t = 1 ∨ c t = -1))) ∧
  (∀ i j, i ≠ j → (T.filter fun t => i ∈ t ∧ j ∈ t).card = 2) ∧
  (∀ i j k, i ≠ j → i ≠ k →
    Relation.ReflTransGen (fun u v => u ≠ v ∧ i ≠ u ∧ i ≠ v ∧ {i,u,v} ∈ T) j k) ∧
  (∀ s, cell s → P s = 0 ∨ P s = 8) ∧
  (∀ s t, cell s → cell t → s ≤ t → P s ≤ P t)

-- Reconstruction from a binary labeling of the open regions. Opposite
-- realizable signs have label zero. At a meeting point of three planes,
-- the alternating sum on its eight regions detects a trihedral corner.
-- P outside the realizable sign vectors is immaterial.
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 7 < n) (A : Fin n → (E3 →ₗ[ℝ] ℝ)) (b : Fin n → ℝ)
    (T : Finset (Finset (Fin n))) (P : (Fin n → Bool) → ℤ),
  let h := fun i x => b i - A i x
  let cell := fun s : Fin n → Bool => ∃ x : E3, ∀ i, if s i then 0 < h i x else h i x < 0
  let diff := fun i (f : (Fin n → Bool) → ℤ) s =>
    f (Function.update s i true) - f (Function.update s i false)
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∃! x : E3, h i x = 0 ∧ h j x = 0 ∧ h k x = 0) →
  (∀ x : E3, (univ.filter fun i => h i x = 0).card ≤ 3) →
  (∀ t ∈ T, t.card = 1 ∨ t.card = 3) →
  (∀ i j, i ≠ j → (T.filter fun t => i ∈ t ∧ j ∈ t).card = 2) →
  (∀ i j k, i ≠ j → i ≠ k →
    Relation.ReflTransGen (fun u v => u ≠ v ∧ i ≠ u ∧ i ≠ v ∧ {i,u,v} ∈ T) j k) →
  (∀ s, cell s → P s = 0 ∨ P s = 8) →
  (∀ s t, cell s → cell t → s ≤ t → P s ≤ P t) →
  (∀ s, cell s → cell (fun i => !(s i)) → P s = 0) →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ (x : E3) (s : Fin n → Bool),
    h i x = 0 → h j x = 0 → h k x = 0 →
    (∀ a, a ≠ i → a ≠ j → a ≠ k → if s a then 0 < h a x else h a x < 0) →
    |diff i (diff j (diff k P)) s| = if {i,j,k} ∈ T then 8 else 0) →
  ∃ D : Fin n → Set E3, IsMutuallyAdjacentPolyhedron D

section
variable {ι : Type} [DecidableEq ι]

lemma change_sign (t : Finset ι) (i : ι) (s : ι → Bool) :
    (∏ j ∈ t, if Function.update s i true j then (1:ℤ) else -1) -
    (∏ j ∈ t, if Function.update s i false j then (1:ℤ) else -1) =
    (if i ∈ t then 2 else 0) * ∏ j ∈ t.erase i, if s j then (1:ℤ) else -1 := by
  have fixed (u : Finset ι) (h : i ∉ u) (a : Bool) :
      (∏ j ∈ u, if Function.update s i a j then (1:ℤ) else -1) =
        ∏ j ∈ u, if s j then (1:ℤ) else -1 := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj))]
  by_cases h : i ∈ t
  · have aux (a : Bool) :
        (∏ j ∈ t, if Function.update s i a j then (1:ℤ) else -1) =
        (if a then (1:ℤ) else -1) * ∏ j ∈ t.erase i, if s j then (1:ℤ) else -1 := by
      rw [← mul_prod_erase t (fun j => if Function.update s i a j then (1:ℤ) else -1) h]
      rw [Function.update_self, fixed _ (notMem_erase _ _) a]
    rw [aux true, aux false, if_pos h]
    simp
    ring
  · rw [fixed t h true, fixed t h false, if_neg h, zero_mul, sub_self]

lemma extract (T : Finset (Finset ι)) (c : Finset ι → ℤ)
    (hc : ∀ t ∈ T, t.card = 1 ∨ (t.card = 3 ∧ (c t = 1 ∨ c t = -1)))
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s : ι → Bool) :
    let P := fun r : ι → Bool =>
      ∑ t ∈ T, c t * ∏ a ∈ t, if r a then (1:ℤ) else -1
    let diff := fun u (f : (ι → Bool) → ℤ) r =>
      f (Function.update r u true) - f (Function.update r u false)
    |diff i (diff j (diff k P)) s| = if {i,j,k} ∈ T then 8 else 0 := by
  let d := fun u (f : (ι → Bool) → ℤ) r =>
    f (Function.update r u true) - f (Function.update r u false)
  let g := fun (t : Finset ι) (r : ι → Bool) =>
    c t * ∏ a ∈ t, if r a then (1:ℤ) else -1
  let P := fun r => ∑ t ∈ T, g t r
  change |d i (d j (d k P)) s| = _
  have sep : d i (d j (d k P)) s = ∑ t ∈ T, d i (d j (d k (g t))) s := by
    simp only [d, P, sum_sub_distrib]
  have elt (t : Finset ι) (ht : t ∈ T) :
      d i (d j (d k (g t))) s = if {i,j,k} = t then 8 * c t else 0 := by
    have eval : d i (d j (d k (g t))) s =
        c t * ((if k ∈ t then 2 else 0) * ((if j ∈ t.erase k then 2 else 0) *
        ((if i ∈ (t.erase k).erase j then 2 else 0) *
        (∏ a ∈ ((t.erase k).erase j).erase i, if s a then (1:ℤ) else -1)))) := by
      simp only [d,g,← mul_sub,change_sign]
    rw [eval]
    by_cases h : ({i,j,k} : Finset ι) = t
    · rw [if_pos h]
      subst t
      have small : ((({i,j,k} : Finset ι).erase k).erase j).erase i = ∅ := by
        ext a
        simp only [mem_erase,mem_insert,mem_singleton,notMem_empty,iff_false]
        tauto
      rw [small, prod_empty]
      simp [hij,hik,hjk]
      ring
    · rw [if_neg h]
      by_cases hk : k ∈ t
      · by_cases hj : j ∈ t.erase k
        · have hi : i ∉ (t.erase k).erase j := by
            intro h'
            have ii : i ∈ t := mem_of_mem_erase (mem_of_mem_erase h')
            have jj : j ∈ t := mem_of_mem_erase hj
            have sub : ({i,j,k} : Finset ι) ⊆ t := by
              intro a ha
              simp only [mem_insert, mem_singleton] at ha
              rcases ha with rfl|rfl|rfl <;> assumption
            have card : ({i,j,k} : Finset ι).card = 3 := by simp [hij,hik,hjk]
            apply h
            refine eq_of_subset_of_card_le sub ?_
            rw [card]
            rcases hc t ht with e|⟨e,_⟩ <;> omega
          rw [if_neg hi]; ring
        · rw [if_neg hj]; ring
      · rw [if_neg hk]; ring
  rw [sep, sum_congr rfl elt, sum_ite_eq]
  by_cases t : ({i,j,k} : Finset ι) ∈ T
  · have card : ({i,j,k} : Finset ι).card = 3 := by simp [hij,hik,hjk]
    rcases hc _ t with h|⟨_,h|h⟩
    · omega
    · norm_num [t,h]
    · norm_num [t,h]
  · simp [t]

end

variable {ι : Type}

lemma reverse_signs (T : Finset (Finset ι)) (c : Finset ι → ℤ)
    (hc : ∀ t ∈ T, t.card = 1 ∨ t.card = 3) (s : ι → Bool) :
    let P := fun r : ι → Bool =>
      ∑ t ∈ T, c t * ∏ a ∈ t, if r a then (1:ℤ) else -1
    P (fun a => !(s a)) = -(P s) := by
  dsimp only
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  have flip (i : ι) :
      (if !(s i) then (1:ℤ) else -1) = -(if s i then (1:ℤ) else -1) := by
    cases s i <;> simp
  simp only [flip, prod_neg]
  rcases hc t ht with e | e <;> norm_num [e]

theorem main : H1 → H2 → type_of% @OMA.S_wp_more_than_seven_faces.main := by
  intro build realize
  obtain ⟨n,hn,A,b,T,c,hg,hg',ht,hpair,hlink,hval,hmono⟩ := build
  let P := fun s : Fin n → Bool =>
    ∑ t ∈ T, c t * ∏ i ∈ t, if s i then (1:ℤ) else -1
  have size : ∀ t ∈ T, t.card = 1 ∨ t.card = 3 := by
    intro t h
    exact (ht t h).imp_right And.left
  refine ⟨n, hn, realize n hn A b T P hg hg' size hpair hlink hval hmono ?_ ?_⟩
  · intro s hs hs'
    have hv : P s = 0 ∨ P s = 8 := hval s hs
    have hw : P (fun i => !(s i)) = 0 ∨ P (fun i => !(s i)) = 8 := hval _ hs'
    have eq : P (fun i => !(s i)) = -P s := reverse_signs T c size s
    omega
  · intro i j k hij hik hjk x s _ _ _ _
    exact extract T c ht i j k hij hik hjk s

end OMA.R_wp_more_than_seven_faces_R2

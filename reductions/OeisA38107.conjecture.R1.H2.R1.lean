import OMAReductions.R_OeisA38107_conjecture_R1

-- Reduction OeisA38107.conjecture.R1.H2.R1 of step OeisA38107.conjecture.R1.H2
-- Credit: @Falcury

namespace OMA.R_OeisA38107_conjecture_R1_H2_R1

open Finset OeisA38107
open scoped Classical

/-- The diagonal contributes |S|² quadruples and swapping the two
summands contributes |S|²-|S| further quadruples. -/
lemma extreme {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G)
    (bound : S.addEnergy S + S.card ≤ 2*S.card^2)
    (x y z w : G) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (eq : x+y = z+w) : x = z ∨ x = w := by
  let D := S.diag ×ˢ S.diag
  let f (p : G × G) := (p,p.swap)
  let B := S.offDiag.image f
  let E := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun v =>
    v.1.1 + v.2.1 = v.1.2 + v.2.2
  have dis : Disjoint D B := by
    rw [disjoint_left]
    intro v h hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (mem_offDiag.mp hp).2.2 (mem_diag.mp (mem_product.mp h).1).2
  have sub : D ∪ B ⊆ E := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := v
      simp only [D,mem_product,mem_diag] at h
      obtain ⟨⟨ha,rfl⟩,⟨hc,rfl⟩⟩ := h
      simp [E,ha,hc]
    · obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
      simp [E,f,ha,hb,add_comm]
  have size : E.card ≤ (D ∪ B).card := by
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    change E.card + S.card ≤ 2*S.card^2 at bound
    rw [card_union_of_disjoint dis]
    simp only [D,B,card_product,diag_card,card_image_of_injective _ inj,offDiag_card]
    rw [sq] at bound
    omega
  have all := eq_of_subset_of_card_le sub size
  have hit : ((x,z),(y,w)) ∈ E := by simp [E,hx,hy,hz,hw,eq]
  rw [← all] at hit
  rcases mem_union.mp hit with h | h
  · exact Or.inl (mem_diag.mp (mem_product.mp h).1).2
  · obtain ⟨⟨a,b⟩,_,he⟩ := mem_image.mp h
    simp only [f,Prod.swap_prod_mk,Prod.mk.injEq] at he
    exact Or.inr (he.1.1.symm.trans he.2.2)

lemma four (x y : ℝ) (h : Int.fract x = Int.fract y) :
    ((4*x : ℝ) : AddCircle (1 : ℝ)) = ((4*y : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨4*(⌊x⌋-⌊y⌋), ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  unfold Int.fract at h
  linarith

lemma early (j u : ℕ) (hj : 1 < j) (hj2 : j ≤ 2) (hu : 1 < u) (hu3 : u ≤ 3) :
    Int.fract (∑ i ∈ Icc j 2, (1 : ℝ) / a i) ≠
      Int.fract (∑ i ∈ Icc u 3, (1 : ℝ) / a i) := by
  have jr : j = 2 := by omega
  have ii : Icc (2:ℕ) 3 = {2,3} := by decide
  subst j
  rcases (show u = 2 ∨ u = 3 by omega) with rfl | rfl <;>
    norm_num [ii, a_2, a_3, Int.fract]

/-- The scaled residues of the initial sums do not repeat once
the two small denominators have been removed. -/
def H1 : Prop :=
  let P (n : ℕ) : AddCircle (1 : ℝ) :=
    ↑(4 * ∑ i ∈ range n, (1 : ℝ) / a i)
  Set.InjOn P (Set.Ici 4)

/-- Energy of the image set, with multiplicities discarded. -/
def H2 : Prop := ∀ N : ℕ,
  let P (n : ℕ) : AddCircle (1 : ℝ) :=
    ↑(4 * ∑ i ∈ range n, (1 : ℝ) / a i)
  let S := (Icc 4 N).image P
  S.addEnergy S + S.card ≤ 2*S.card^2

lemma ordered (distinct : H1) (energy : H2)
    (j k u v : ℕ) (hj : 1 < j) (hjk : j ≤ k) (hu : 1 < u) (huv : u ≤ v)
    (lt : k < v)
    (h : Int.fract (∑ i ∈ Icc j k, (1 : ℝ) / a i) =
      Int.fract (∑ i ∈ Icc u v, (1 : ℝ) / a i)) : False := by
  by_cases small : v ≤ 3
  · have hk : k = 2 := by omega
    have hv : v = 3 := by omega
    subst k v
    exact early j u hj hjk hu huv h
  let P (n : ℕ) : AddCircle (1 : ℝ) := ↑(4 * ∑ i ∈ range n, (1 : ℝ) / a i)
  have interval (l r : ℕ) (lr : l ≤ r) :
      ((4 * ∑ i ∈ Icc l r, (1 : ℝ) / a i : ℝ) : AddCircle (1 : ℝ)) = P (r+1) - P l := by
    dsimp only [P]
    rw [← AddCircle.coe_sub, ← mul_sub, ← sum_range_add_sum_Ico _ (show l ≤ r+1 by omega),
      add_sub_cancel_left, Finset.Ico_add_one_right_eq_Icc]
  have eq := four _ _ h
  rw [interval j k hjk,interval u v huv] at eq
  have eqn : P (v+1) + P j = P (k+1) + P u := by
    exact (sub_eq_sub_iff_add_eq_add.mp eq.symm)
  have init (n : ℕ) (hn : 2 ≤ n) : P (max 4 n) = P n := by
    by_cases hn' : 4 ≤ n
    · rw [max_eq_right hn']
    have p0 : P 2 = 0 := by simp [P,sum_range_succ,a_0,a_1]
    have p3 : P 3 = 0 := by
      rw [show 3 = 2+1 by rfl]
      simp only [P,sum_range_succ,range_zero,sum_empty,a_0,a_1,a_2]
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨2,by norm_num [zsmul_eq_mul]⟩
    have p4 : P 4 = 0 := by
      simp only [P,sum_range_succ,range_zero,sum_empty,a_0,a_1,a_2,a_3]
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨3,by norm_num [zsmul_eq_mul]⟩
    rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> simp [p0,p3,p4]
  let S := (Icc 4 (v+1)).image P
  have mem (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ v+1) : P n ∈ S :=
    mem_image.mpr ⟨max 4 n,mem_Icc.mpr ⟨by omega,by omega⟩,init n lo⟩
  have sep (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ v) : P (v+1) ≠ P n := by
    intro e
    rw [← init n lo] at e
    have he : v+1 = max 4 n :=
      distinct (show v+1 ∈ Set.Ici 4 from by simp; omega)
        (show max 4 n ∈ Set.Ici 4 from Set.mem_Ici.mpr (le_max_left 4 n)) e
    omega
  exact (extreme S (energy (v+1)) _ _ _ _ (mem (v+1) (by omega) le_rfl)
    (mem j hj (by omega)) (mem (k+1) (by omega) (by omega)) (mem u hu (by omega)) eqn).elim
      (sep (k+1) (by omega) (by omega)) (sep u hu huv)

theorem main : H1 → H2 → OMA.R_OeisA38107_conjecture_R1.H2 := by
  intro distinct energy j k u v hj hjk hu huv h
  rcases lt_trichotomy k v with lt | eq | gt
  · exact (ordered distinct energy j k u v hj hjk hu huv lt h).elim
  · exact eq
  · exact (ordered distinct energy u v j k hu huv hj hjk gt h.symm).elim

end OMA.R_OeisA38107_conjecture_R1_H2_R1

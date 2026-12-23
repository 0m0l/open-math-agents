import OMAReductions.R_arxiv_2506_17118_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology Classical

open Equiv Finset

private theorem drop_one {n : ℕ} (a b : Fin n) (I J : Finset (Fin n)) :
    (I ∩ J).card ≤ (I.image (swap a b) ∩ J).card + 1 := by
  let c := if a ∈ I then a else b
  have sub : I ∩ J ⊆ insert c (I.image (swap a b) ∩ J) := by
    intro x hx
    obtain ⟨hi,hj⟩ := mem_inter.mp hx
    by_cases h : x = c
    · exact mem_insert.mpr (.inl h)
    refine mem_insert.mpr (.inr (mem_inter.mpr ⟨?_,hj⟩))
    by_cases ha : x = a
    · subst x
      simp [c,hi] at h
    by_cases hb : x = b
    · subst x
      have hm : a ∈ I := by by_contra hm; simp [c,hm] at h
      exact mem_image.mpr ⟨a,hm,swap_apply_left _ _⟩
    exact mem_image.mpr ⟨x,hi,swap_apply_of_ne_of_ne ha hb⟩
  exact (card_le_card sub).trans (card_insert_le _ _)

private theorem path {n : ℕ} (σ : Perm (Fin n)) :
    ∃ P : Finset (Perm (Fin n)), P.card ≤ σ.support.card + 1 ∧
      ∀ (I J : Finset (Fin n)) (m : ℕ),
      ((I ∩ J).card ≤ m ∧ m ≤ (I.image σ ∩ J).card ∨
       (I.image σ ∩ J).card ≤ m ∧ m ≤ (I ∩ J).card) →
      ∃ τ ∈ P, (I.image τ ∩ J).card = m := by
  by_cases h : σ = 1
  · subst σ
    exact ⟨{1},by simp,fun I J m ht => by
      simp only [Perm.coe_one,image_id] at ht
      exact ⟨1,by simp,by simp only [Perm.coe_one,image_id]; omega⟩⟩
  obtain ⟨a,ha⟩ : ∃ a, σ a ≠ a := by
    by_contra! h'
    exact h (Equiv.ext h')
  let τ := swap a (σ a) * σ
  have ss : τ.support ⊂ σ.support := by
    refine ⟨?_,fun h' => (Perm.mem_support.mp (h' (Perm.mem_support.mpr ha))) ?_⟩
    · intro i hi
      apply Perm.mem_support.mpr
      intro he
      apply (Perm.mem_support.mp hi)
      have hia : i ≠ a := by intro e; subst i; contradiction
      have hib : i ≠ σ a := fun e => hia (σ.injective (he.trans e))
      simp only [τ,Perm.mul_apply,he,swap_apply_of_ne_of_ne hia hib]
    · simp [τ]
  have lt := card_lt_card ss
  obtain ⟨Q,hq,hQ⟩ := path τ
  refine ⟨insert σ Q,(card_insert_le _ _).trans (by omega),fun I J m hm => ?_⟩
  by_cases hσ : (I.image σ ∩ J).card = m
  · exact ⟨σ,mem_insert_self _ _,hσ⟩
  have e : (I.image σ).image (swap a (σ a)) = I.image τ := by rw [image_image]; rfl
  have e' : (I.image τ).image (swap a (σ a)) = I.image σ := by
    rw [← e,image_image]
    have hid : (swap a (σ a)) ∘ (swap a (σ a)) = id := by funext i; simp
    rw [hid,image_id]
  have b := drop_one a (σ a) (I.image σ) J
  have b' := drop_one a (σ a) (I.image τ) J
  rw [e] at b
  rw [e'] at b'
  obtain ⟨r,hr,er⟩ := hQ I J m (by omega)
  exact ⟨r,mem_insert_of_mem hr,er⟩
termination_by σ.support.card

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1_H3_R1.H1 := by
  intro n k hn _
  have : NeZero n := ⟨hn.ne'⟩
  let R (t : Fin n) := Equiv.addRight t
  choose Q hQ hit using fun t => path (R t)
  refine ⟨univ.biUnion Q,?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ : Fin n, (n + 1) := by
        apply sum_le_sum
        intro t _
        exact (hQ t).trans (Nat.add_le_add_right (by simpa using card_le_univ (R t).support) _)
      _ = _ := by simp
  intro I J hi hj
  let f (t : Fin n) := (I.image (R t) ∩ J).card
  have total : ∑ t, f t = k * k := by
    have row (t) : f t = ∑ i ∈ I, if i + t ∈ J then 1 else 0 := by
      unfold f
      rw [card_eq_sum_ones,← sum_ite_mem, sum_image (R t).injective.injOn]
      rfl
    simp_rw [row]
    rw [sum_comm]
    have col (i : Fin n) : (∑ t : Fin n, if i + t ∈ J then 1 else 0) = k := by
      calc
        _ = ∑ y : Fin n, if y ∈ J then 1 else 0 :=
          Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun t => rfl)
        _ = k := by simp [sum_ite_mem,hj]
    simp [col,hi]
  let m := k * k / n
  have above : ∃ t, m ≤ f t := by
    have le : (∑ _ : Fin n, m) ≤ ∑ t, f t := by
      rw [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
      exact Nat.div_mul_le_self _ _
    obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty le
    exact ⟨t,ht⟩
  have below : ∃ t, f t ≤ m := by
    by_contra! h
    have le : (∑ _ : Fin n, (m+1)) ≤ ∑ t, f t :=
      sum_le_sum fun t _ => h t
    rw [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at le
    exact ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self m)).not_ge le
  have ex : ∃ t, ((I ∩ J).card ≤ m ∧ m ≤ f t ∨ f t ≤ m ∧ m ≤ (I ∩ J).card) := by
    rcases le_total (I ∩ J).card m with h|h
    · obtain ⟨t,ht⟩ := above
      exact ⟨t,Or.inl ⟨h,ht⟩⟩
    · obtain ⟨t,ht⟩ := below
      exact ⟨t,Or.inr ⟨ht,h⟩⟩
  obtain ⟨t,ht⟩ := ex
  obtain ⟨σ,hσ,e⟩ := hit t I J m ht
  exact ⟨σ,mem_biUnion.mpr ⟨t,mem_univ _,hσ⟩,e⟩

import OMAStatements.S_arxiv_2404_05727
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05727.main := by
  intro d p _ hp I J hc
  classical
  have sq : ∀ i : ZMod d, OMA.S_arxiv_2404_05727.ell i ^ 2 = 0 := by
    intro i
    unfold OMA.S_arxiv_2404_05727.ell
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  generalize hx : (OMA.S_arxiv_2404_05727.ell : ZMod d → OMA.S_arxiv_2404_05727.R d) = x at sq ⊢
  split_ifs with h
  · subst h
    have e1 : I.prod (fun i => (p : OMA.S_arxiv_2404_05727.R d) * x i - x (i + 1))
        = I.prod (fun i => (p : OMA.S_arxiv_2404_05727.R d) * x i + (if i ∈ I then -1 else 1) * x (i+1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_pos hi]; ring
    have e2 : (Iᶜ : Finset (ZMod d)).prod (fun i => (p : OMA.S_arxiv_2404_05727.R d) * x i + x (i + 1))
        = (Iᶜ : Finset (ZMod d)).prod (fun i => (p : OMA.S_arxiv_2404_05727.R d) * x i + (if i ∈ I then -1 else 1) * x (i+1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Finset.mem_compl.1 hi)]; ring
    rw [e1, e2, Finset.prod_mul_prod_compl, Finset.prod_add]
    have shift : ∏ i : ZMod d, x (i+1) = ∏ i : ZMod d, x i :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod d)) x
    have sign : (∏ i : ZMod d, (if i ∈ I then (-1 : OMA.S_arxiv_2404_05727.R d) else 1)) = (-1) ^ I.card := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have ne : (Finset.univ : Finset (ZMod d)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    rw [Finset.sum_eq_add (Finset.univ : Finset (ZMod d)) ∅ ne]
    · rw [Finset.sdiff_self, Finset.prod_empty, Finset.prod_empty, Finset.sdiff_empty,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib, shift, sign, Finset.prod_const,
        Finset.card_univ, ZMod.card]
      ring
    · intro S _ hS
      have : ∃ i, i ∉ S ∧ i + 1 ∈ S := by
        by_contra hcon
        push Not at hcon
        obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
          by_contra h2
          push Not at h2
          exact hS.1 (Finset.eq_univ_iff_forall.2 h2)
        have all : ∀ n : ℕ, a + (n : ZMod d) ∉ S := by
          intro n
          induction n with
          | zero => simpa using ha
          | succ n ih =>
            rw [Nat.cast_succ, ← add_assoc]
            exact hcon _ ih
        apply hS.2
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b
        have := all (b - a).val
        rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
      obtain ⟨i, hi, hi1⟩ := this
      rw [← Finset.mul_prod_erase S _ hi1,
        ← Finset.mul_prod_erase (Finset.univ \ S) _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)]
      have z : x (i+1) * x (i+1) = 0 := by rw [← pow_two]; exact sq _
      linear_combination ((p : OMA.S_arxiv_2404_05727.R d) * (if i ∈ I then -1 else 1) *
        (∏ j ∈ S.erase (i+1), (p : OMA.S_arxiv_2404_05727.R d) * x j) *
        (∏ j ∈ (Finset.univ \ S).erase i, (if j ∈ I then -1 else 1) * x (j+1))) * z
    · intro h; exact absurd (Finset.mem_powerset.2 (Finset.Subset.refl _)) h
    · intro h; exact absurd (Finset.empty_mem_powerset _) h
  · have : ∃ i, i ∈ I ∧ i ∉ J := by
      by_contra hcon
      push Not at hcon
      exact h (Finset.eq_of_subset_of_card_le hcon hc.ge)
    obtain ⟨i, hi, hj⟩ := this
    rw [← Finset.mul_prod_erase I _ hi,
      ← Finset.mul_prod_erase Jᶜ _ (Finset.mem_compl.2 hj)]
    have z : ((p : OMA.S_arxiv_2404_05727.R d) * x i - x (i+1)) * ((p : OMA.S_arxiv_2404_05727.R d) * x i + x (i+1)) = 0 := by
      linear_combination (p : OMA.S_arxiv_2404_05727.R d)^2 * sq i - sq (i+1)
    rw [mul_mul_mul_comm, z, zero_mul]

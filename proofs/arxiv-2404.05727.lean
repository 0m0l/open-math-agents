import OMAStatements.S_arxiv_2404_05727

open OMA.S_arxiv_2404_05727
open scoped BigOperators

namespace OMA.P_arxiv_2404_05727

lemma ell_sq {d : ℕ} (i : ZMod d) : ell i ^ 2 = 0 := by
  unfold ell
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

lemma crossing {d : ℕ} [NeZero d] (S : Finset (ZMod d))
    (he : S ≠ ∅) (hu : S ≠ Finset.univ) :
    ∃ i, i ∉ S ∧ i + 1 ∈ S := by
  classical
  by_contra h
  have step (i : ZMod d) (hi : i ∉ S) : i + 1 ∉ S :=
    fun hn => h ⟨i, hi, hn⟩
  have hsub : ¬ Finset.univ ⊆ S := fun hs =>
    hu (Finset.Subset.antisymm (Finset.subset_univ S) hs)
  obtain ⟨a, -, ha⟩ := Finset.not_subset.mp hsub
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have all (n : ℕ) : a + (n : ZMod d) ∉ S := by
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa only [Nat.cast_succ, ← add_assoc] using step _ ih
  apply all (b - a).val
  rwa [ZMod.natCast_zmod_val, add_comm a, sub_add_cancel]

lemma mixed {d : ℕ} [NeZero d] (q : R d) (c : ZMod d → R d)
    (S : Finset (ZMod d)) (he : S ≠ ∅) (hu : S ≠ Finset.univ) :
    (∏ i ∈ S, q * ell i) * (∏ i ∈ Sᶜ, c i * ell (i + 1)) = 0 := by
  classical
  obtain ⟨i, hi, hj⟩ := crossing S he hu
  have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
  rw [← Finset.mul_prod_erase S (fun j => q * ell j) hj,
    ← Finset.mul_prod_erase Sᶜ (fun j => c j * ell (j + 1)) hic]
  calc
    _ = ell (i + 1) ^ 2 *
        (q * c i * (∏ j ∈ S.erase (i + 1), q * ell j) *
          (∏ j ∈ Sᶜ.erase i, c j * ell (j + 1))) := by ring
    _ = 0 := by rw [ell_sq, zero_mul]

end OMA.P_arxiv_2404_05727

open OMA.P_arxiv_2404_05727

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05727.main := by
  classical
  intro d p hd _ I J hcard
  let q : R d := p
  change (∏ i ∈ I, (q * ell i - ell (i + 1))) *
    (∏ i ∈ (Jᶜ : Finset (ZMod d)), (q * ell i + ell (i + 1))) =
    if I = J then (q ^ d + (-1 : R d) ^ I.card) * (∏ i : ZMod d, ell i) else 0
  by_cases hIJ : I = J
  · subst J
    rw [if_pos rfl]
    let c (i : ZMod d) : R d := if i ∈ I then -1 else 1
    have combine :
        (∏ i ∈ I, (q * ell i - ell (i + 1))) *
            (∏ i ∈ Iᶜ, (q * ell i + ell (i + 1))) =
          ∏ i : ZMod d, (q * ell i + c i * ell (i + 1)) := by
      rw [← Finset.prod_mul_prod_compl I (fun i => q * ell i + c i * ell (i + 1))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [show c i = (-1 : R d) from if_pos hi]
        ring
      · exact Finset.prod_congr rfl (fun i hi => by simp [c, Finset.mem_compl.mp hi])
    have sign : (∏ i : ZMod d, c i) = (-1 : R d) ^ I.card := by
      rw [← Finset.prod_mul_prod_compl I c]
      have h₁ : (∏ i ∈ I, c i) = ∏ _i ∈ I, (-1 : R d) :=
        Finset.prod_congr rfl (fun i hi => if_pos hi)
      have h₂ : (∏ i ∈ Iᶜ, c i) = ∏ _i ∈ Iᶜ, (1 : R d) :=
        Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_compl.mp hi))
      rw [h₁, h₂]
      simp
    have rotate : (∏ i : ZMod d, ell (i + 1)) = ∏ i : ZMod d, ell i :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod d)) _ _ (fun _ => rfl)
    let T (S : Finset (ZMod d)) : R d :=
      (∏ i ∈ S, q * ell i) * (∏ i ∈ Sᶜ, c i * ell (i + 1))
    have reduce : (∑ S : Finset (ZMod d), T S) = ∑ S ∈ {∅, Finset.univ}, T S := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hS
      have h : S ≠ ∅ ∧ S ≠ Finset.univ := by simpa using hS
      exact mixed q c S h.1 h.2
    rw [combine, Fintype.prod_add]
    change (∑ S, T S) = _
    rw [reduce]
    have hne : (∅ : Finset (ZMod d)) ∉ ({Finset.univ} : Finset (Finset (ZMod d))) := by
      simp [Ne.symm (Finset.univ_nonempty : (Finset.univ : Finset (ZMod d)).Nonempty).ne_empty]
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    simp only [T, Finset.prod_empty, Finset.compl_empty, Finset.compl_univ, one_mul, mul_one,
      Finset.prod_mul_distrib, sign, rotate, Finset.prod_const, Finset.card_univ, ZMod.card]
    rw [add_comm, add_mul]
    simp
  · rw [if_neg hIJ]
    have hn : ¬ I ⊆ J := fun hs => hIJ (Finset.eq_of_subset_of_card_le hs hcard.ge)
    obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp hn
    have hjc : i ∈ Jᶜ := Finset.mem_compl.mpr hj
    rw [← Finset.mul_prod_erase I (fun j => q * ell j - ell (j + 1)) hi,
      ← Finset.mul_prod_erase Jᶜ (fun j => q * ell j + ell (j + 1)) hjc]
    calc
      _ = (q ^ 2 * ell i ^ 2 - ell (i + 1) ^ 2) *
          ((∏ j ∈ I.erase i, (q * ell j - ell (j + 1))) *
            (∏ j ∈ Jᶜ.erase i, (q * ell j + ell (j + 1)))) := by ring
      _ = 0 := by simp [ell_sq]

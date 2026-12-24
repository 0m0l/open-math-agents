import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2

/-! An anchored subset bound using one weighted sum identity. -/

-- The anchored subset argument follows the original R2.H1 proof.
-- The replacement multiplicities also occur in @DTitovAI's R2.H2.R3.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.08366.min_modulus.R2.H2.R3.H1.lean
open Finset Arxiv.«2607.08366»

/-- Replace T in the all-ones multiset by S padded with copies of the anchor.
The same sum identity checks both the length and the total weight. -/
private theorem replaceSubset {N : ℕ} {A : Finset (ZMod N)} (valid : IsValidMod A)
    {a : ZMod N} (ha : a ∈ A) {S T : Finset (ZMod N)}
    (hs : S ⊆ A.erase a) (ht : T ⊆ A.erase a) (le : S.card ≤ T.card)
    (eq : ∑ x ∈ S, (x - a) = ∑ x ∈ T, (x - a)) : S = T := by
  classical
  have s := hs.trans (erase_subset _ _)
  have t := ht.trans (erase_subset _ _)
  let m (x : ZMod N) := (if x ∉ T then 1 else 0) + (if x ∈ S then 1 else 0) +
    (if x = a then T.card - S.card else 0)
  have total {G : Type} [AddCommMonoid G] (f : ZMod N → G) :
      ∑ x ∈ A, m x • f x =
        (∑ x ∈ A \ T, f x) + (∑ x ∈ S, f x) + (T.card - S.card) • f a := by
    have keep : A.filter (· ∈ S) = S := by ext x; simp; grind
    have rest : A.filter (· ∉ T) = A \ T := by ext x; simp
    simp only [m, add_smul, ite_smul, one_smul, zero_smul, sum_add_distrib]
    rw [← sum_filter, ← sum_filter, rest, keep, sum_ite_eq']
    simp [ha]
  have size : ∑ x ∈ A, m x = A.card := by
    have h := total (fun _ => (1 : ℕ))
    simp [card_sdiff_of_subset t] at h
    have := card_le_card t
    omega
  have weight : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    simp_rw [← nsmul_eq_mul]
    rw [total (fun x => x), add_assoc, ← sum_sdiff t (f := fun x => x)]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at eq
    rw [nsmul_eq_mul, Nat.cast_sub le]
    linear_combination eq
  have h := valid m size weight
  ext x
  by_cases hx : x ∈ A.erase a
  · have one := h x (mem_erase.mp hx).2
    simp only [m, if_neg (mem_erase.mp hx).1] at one
    grind
  · exact iff_of_false (mt (@hs x) hx) (mt (@ht x) hx)

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2.H1 := by
  intro n N pos A size valid
  let _ : NeZero N := ⟨pos.ne'⟩
  by_cases hn : n = 0
  · simpa [hn] using (show 1 ≤ N from pos)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  let f (S : Finset (ZMod N)) := ∑ x ∈ S, (x - a)
  have inj : Set.InjOn f (A.erase a).powerset := by
    intro S hs T ht eq
    rcases le_total S.card T.card with le | le
    · exact replaceSubset valid ha (mem_powerset.mp hs) (mem_powerset.mp ht) le eq
    · exact (replaceSubset valid ha (mem_powerset.mp ht) (mem_powerset.mp hs) le eq.symm).symm
  have bound := ((A.erase a).powerset.image f).card_le_univ
  rwa [card_image_of_injOn inj, card_powerset, card_erase_of_mem ha, size, ZMod.card] at bound

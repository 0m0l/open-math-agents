import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-!
# Large union-closed families via integer Boolean Fourier analysis

This file proves `OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1`:
for any union-closed family `F` of subsets of `Fin m` (`m ≥ 5`) containing `Finset.univ` with
`2 ^ m < 2 * F.card + m`, some coordinate `k : Fin m` lies in at least half of the sets in `F`.

The proof follows Karpas's Boolean Fourier method directly in integer arithmetic:
1. Exact Parseval and total-influence identities for `f A = if A ∈ F then 1 else -1`.
2. Every set outside `F` covers at most one set in `F` (by union-closure), bounding total
   positive influence `∑ k, p k ≤ 2 ^ m - F.card`.
3. Under the contradiction assumption `∀ k, 2 * d k < F.card` and `Finset.univ ∈ F`, every
   degree-1 Fourier coefficient satisfies `2 ≤ c {k} ≤ 2 ^ m - 2`, giving
   `D * (2 ^ m + D) ≥ m * (2 ^ m - 2)` where `D = 2 ^ m - 2 * F.card < m`, contradicting
   `m ^ 2 + 1 < 2 ^ m` for `m ≥ 5`.
-/

namespace OMA.KarpasLargeUC

private def chi {m : ℕ} (S A : Finset (Fin m)) : ℤ :=
  (-1 : ℤ) ^ (A ∩ S).card

private def flip {m : ℕ} (k : Fin m) (A : Finset (Fin m)) : Finset (Fin m) :=
  if k ∈ A then A.erase k else insert k A

private lemma flip_involutive {m : ℕ} (k : Fin m) (A : Finset (Fin m)) :
    flip k (flip k A) = A := by
  unfold flip
  by_cases hk : k ∈ A
  · simp [hk, Finset.insert_erase hk]
  · simp [hk, Finset.erase_insert hk]

private lemma flip_bijective {m : ℕ} (k : Fin m) : Function.Bijective (flip k) :=
  Function.Involutive.bijective (flip_involutive k)

private lemma chi_comm {m : ℕ} (S A : Finset (Fin m)) : chi S A = chi A S := by
  simp [chi, Finset.inter_comm]

private lemma chi_empty {m : ℕ} (A : Finset (Fin m)) : chi ∅ A = 1 := by
  simp [chi]

private lemma chi_singleton {m : ℕ} (k : Fin m) (A : Finset (Fin m)) :
    chi {k} A = if k ∈ A then -1 else 1 := by
  unfold chi
  by_cases hk : k ∈ A
  · have h : A ∩ {k} = {k} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ hk, hx⟩⟩
    simp [hk, h]
  · have h : A ∩ {k} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hx hxk
      exact hk (hxk ▸ hx)
    simp [hk, h]

private lemma chi_flip {m : ℕ} (k : Fin m) (S A : Finset (Fin m)) :
    chi S (flip k A) = if k ∈ S then -chi S A else chi S A := by
  unfold chi flip
  by_cases hkS : k ∈ S
  · simp only [hkS, ↓reduceIte]
    by_cases hkA : k ∈ A
    · simp only [hkA, ↓reduceIte]
      have h : A.erase k ∩ S = (A ∩ S).erase k := by
        ext x; simp
      have hkAS : k ∈ A ∩ S := Finset.mem_inter.mpr ⟨hkA, hkS⟩
      rw [h, Finset.card_erase_of_mem hkAS]
      have hpos : 1 ≤ (A ∩ S).card := Finset.card_pos.mpr ⟨k, hkAS⟩
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpos
      rw [ht, Nat.add_sub_cancel_left, pow_add]
      ring
    · simp only [hkA, ↓reduceIte]
      have h : insert k A ∩ S = insert k (A ∩ S) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hS⟩
        · rintro (rfl | ⟨hx, hS⟩)
          · exact ⟨Or.inl rfl, hkS⟩
          · exact ⟨Or.inr hx, hS⟩
      have hkAS : k ∉ A ∩ S := fun h => hkA (Finset.mem_inter.mp h).1
      rw [h, Finset.card_insert_of_notMem hkAS, pow_succ]
      ring
  · simp only [hkS, ↓reduceIte]
    by_cases hkA : k ∈ A
    · simp only [hkA, ↓reduceIte]
      have h : A.erase k ∩ S = A ∩ S := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hx⟩, hS⟩ => ⟨hx, hS⟩,
          fun ⟨hx, hS⟩ => ⟨⟨fun hxk => hkS (hxk ▸ hS), hx⟩, hS⟩⟩
      rw [h]
    · simp only [hkA, ↓reduceIte]
      have h : insert k A ∩ S = A ∩ S := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hS⟩
          · exact absurd hS hkS
          · exact ⟨hx, hS⟩
        · exact fun ⟨hx, hS⟩ => ⟨Or.inr hx, hS⟩
      rw [h]

private lemma chi_mul {m : ℕ} (S T A : Finset (Fin m)) :
    chi S A * chi T A = chi (symmDiff S T) A := by
  unfold chi
  rw [← pow_add]
  have h1 : (A ∩ S).card = (A ∩ (S \ T)).card + (A ∩ (S ∩ T)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; exact hx1.2.2 hx2.2.2
  have h2 : (A ∩ T).card = (A ∩ (T \ S)).card + (A ∩ (S ∩ T)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; exact hx1.2.2 hx2.2.1
  have h3 : (A ∩ symmDiff S T).card = (A ∩ (S \ T)).card + (A ∩ (T \ S)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp [Finset.mem_symmDiff]; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; exact hx1.2.2 hx2.2.1
  have hcard : (A ∩ S).card + (A ∩ T).card = (A ∩ symmDiff S T).card + 2 * (A ∩ (S ∩ T)).card := by
    omega
  rw [hcard, pow_add, pow_mul]
  norm_num

private lemma sum_chi {m : ℕ} (S : Finset (Fin m)) :
    ∑ A : Finset (Fin m), chi S A = if S = ∅ then (2 : ℤ) ^ m else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [chi_empty]
  · simp only [hS, ↓reduceIte]
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hsum : ∑ A : Finset (Fin m), chi S A = ∑ A : Finset (Fin m), chi S (flip k A) :=
      (Fintype.sum_bijective (flip k) (flip_bijective k) _ _ (fun _ => rfl)).symm
    have hneg : ∑ A : Finset (Fin m), chi S (flip k A) = -(∑ A : Finset (Fin m), chi S A) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [chi_flip, if_pos hk]
    linarith

private lemma sum_chi_mul_chi {m : ℕ} (A B : Finset (Fin m)) :
    ∑ S : Finset (Fin m), chi S A * chi S B = if A = B then (2 : ℤ) ^ m else 0 := by
  have h : ∑ S : Finset (Fin m), chi S A * chi S B =
      ∑ S : Finset (Fin m), chi (symmDiff A B) S := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_comm S A, chi_comm S B, chi_mul]
  have hsd : symmDiff A B = ∅ ↔ A = B := by
    simp [← Finset.bot_eq_empty]
  rw [h, sum_chi]
  simp only [hsd]

private lemma parseval {m : ℕ} (f : Finset (Fin m) → ℤ) (hf : ∀ A, f A ^ 2 = 1) :
    ∑ S : Finset (Fin m), (∑ A : Finset (Fin m), f A * chi S A) ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
  have h1 : ∑ S : Finset (Fin m), (∑ A : Finset (Fin m), f A * chi S A) ^ 2 =
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        f A * f B * ∑ S : Finset (Fin m), chi S A * chi S B := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [h1]
  have h2 : ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        f A * f B * ∑ S : Finset (Fin m), chi S A * chi S B =
      ∑ A : Finset (Fin m), (2 : ℤ) ^ m := by
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [sum_chi_mul_chi]
    rw [Finset.sum_eq_single A]
    · simp only [↓reduceIte, ← sq, hf A, one_mul]
    · intro B _ hBA
      simp [Ne.symm hBA]
    · intro hnot
      exact absurd (Finset.mem_univ A) hnot
  rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, sq]

private lemma sum_flip_coeff {m : ℕ} (f : Finset (Fin m) → ℤ) (k : Fin m) :
    (∑ S : Finset (Fin m), (if k ∈ S then (1 : ℤ) else 0) *
        (∑ A : Finset (Fin m), f A * chi S A) ^ 2) * 2 =
      (2 : ℤ) ^ m * ∑ A : Finset (Fin m), (f A ^ 2 - f A * f (flip k A)) := by
  let c : Finset (Fin m) → ℤ := fun S => ∑ A : Finset (Fin m), f A * chi S A
  have hcf : ∀ S : Finset (Fin m),
      ∑ B : Finset (Fin m), f (flip k B) * chi S B = (if k ∈ S then -1 else 1) * c S := by
    intro S
    have hbij : ∑ B : Finset (Fin m), f (flip k B) * chi S B =
        ∑ B : Finset (Fin m), f (flip k (flip k B)) * chi S (flip k B) :=
      (Fintype.sum_bijective (flip k) (flip_bijective k) _ _ (fun _ => rfl)).symm
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [flip_involutive, chi_flip]
    split_ifs <;> ring
  have hdot : ∑ S : Finset (Fin m), c S * (∑ B : Finset (Fin m), f (flip k B) * chi S B) =
      (2 : ℤ) ^ m * ∑ A : Finset (Fin m), f A * f (flip k A) := by
    have h1 : ∑ S : Finset (Fin m), c S * (∑ B : Finset (Fin m), f (flip k B) * chi S B) =
        ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
          f A * f (flip k B) * ∑ S : Finset (Fin m), chi S A * chi S B := by
      simp_rw [c, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [sum_chi_mul_chi]
    rw [Finset.sum_eq_single A]
    · simp only [↓reduceIte]; ring
    · intro B _ hBA
      simp [Ne.symm hBA]
    · intro hnot
      exact absurd (Finset.mem_univ A) hnot
  have hsame : ∑ S : Finset (Fin m), c S * c S =
      (2 : ℤ) ^ m * ∑ A : Finset (Fin m), f A ^ 2 := by
    have h1 : ∑ S : Finset (Fin m), c S * c S =
        ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
          f A * f B * ∑ S : Finset (Fin m), chi S A * chi S B := by
      simp_rw [c, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [sum_chi_mul_chi]
    rw [Finset.sum_eq_single A]
    · simp only [↓reduceIte]; ring
    · intro B _ hBA
      simp [Ne.symm hBA]
    · intro hnot
      exact absurd (Finset.mem_univ A) hnot
  have hsub : (∑ S : Finset (Fin m), (if k ∈ S then (1 : ℤ) else 0) * c S ^ 2) * 2 =
      (∑ S : Finset (Fin m), c S * c S) -
        ∑ S : Finset (Fin m), c S * (∑ B : Finset (Fin m), f (flip k B) * chi S B) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hcf S]
    split_ifs <;> ring
  rw [hsub, hsame, hdot, ← mul_sub, ← Finset.sum_sub_distrib]

private lemma sum_by_mem {m : ℕ} (k : Fin m) (g : Finset (Fin m) → ℤ) :
    ∑ A : Finset (Fin m), g A =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A), (g A + g (insert k A)) := by
  rw [Finset.sum_add_distrib]
  have hsplit : ∑ A : Finset (Fin m), g A =
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A), g A) +
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∈ A), g A) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset (Fin m) => k ∈ A) g).symm
  rw [hsplit]
  congr 1
  refine Finset.sum_nbij' (fun A => A.erase k) (fun A => insert k A) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp
  · intro A hA
    simp
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact Finset.insert_erase hA
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact Finset.erase_insert hA
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [Finset.insert_erase hA]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun a => ¬ P a)).card = s.card := by
  simpa using Finset.sum_filter_add_sum_filter_not s P (fun _ => (1 : ℕ))

private lemma two_pow_gt_sq_add_one {m : ℕ} (hm : 5 ≤ m) : m ^ 2 + 1 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 + 1 < 2 * (k ^ 2 + 1) := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

end OMA.KarpasLargeUC

theorem OMA.solution :
    OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m F hm huc huniv hcard
  by_contra hnone
  push Not at hnone
  let f : Finset (Fin m) → ℤ := fun A => if A ∈ F then 1 else -1
  let c : Finset (Fin m) → ℤ := fun S => ∑ A : Finset (Fin m), f A * OMA.KarpasLargeUC.chi S A
  let p : Fin m → ℤ := fun k =>
    ((Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∈ F ∧ insert k A ∉ F)).card : ℤ)
  let q : Fin m → ℤ := fun k =>
    ((Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∉ F ∧ insert k A ∈ F)).card : ℤ)
  let N : ℤ := (2 : ℤ) ^ m
  have hf_sq : ∀ A : Finset (Fin m), f A ^ 2 = 1 := by
    intro A; dsimp [f]; split_ifs <;> norm_num
  have hparseval : ∑ S : Finset (Fin m), c S ^ 2 = N ^ 2 :=
    OMA.KarpasLargeUC.parseval f hf_sq
  have hc_empty : c ∅ = 2 * (F.card : ℤ) - N := by
    have hsum : c ∅ = ∑ A : Finset (Fin m), (if A ∈ F then (1 : ℤ) else -1) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      simp [f, OMA.KarpasLargeUC.chi_empty]
    rw [hsum]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset (Fin m) => A ∈ F)
      (fun A => if A ∈ F then (1 : ℤ) else -1)
    rw [← hsplit]
    have h1 : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A ∈ F),
        (if A ∈ F then (1 : ℤ) else -1) = (F.card : ℤ) := by
      have hfilt : Finset.univ.filter (fun A : Finset (Fin m) => A ∈ F) = F := by
        ext A; simp
      rw [hfilt]
      calc
        ∑ A ∈ F, (if A ∈ F then (1 : ℤ) else -1) = ∑ _A ∈ F, (1 : ℤ) :=
          Finset.sum_congr rfl fun A hA => by simp [hA]
        _ = (F.card : ℤ) := by simp
    have h2 : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A ∉ F),
        (if A ∈ F then (1 : ℤ) else -1) = -((2 ^ m - F.card : ℕ) : ℤ) := by
      have hcard_compl : (Finset.univ.filter (fun A : Finset (Fin m) => A ∉ F)).card =
          2 ^ m - F.card := by
        have htot := OMA.KarpasLargeUC.card_filter_add_not (Finset.univ : Finset (Finset (Fin m)))
          (fun A => A ∈ F)
        have hfilt : Finset.univ.filter (fun A : Finset (Fin m) => A ∈ F) = F := by
          ext A; simp
        rw [hfilt, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
        omega
      calc
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A ∉ F),
            (if A ∈ F then (1 : ℤ) else -1)
          = ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A ∉ F), (-1 : ℤ) := by
            refine Finset.sum_congr rfl fun A hA => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp [hA]
        _ = -((2 ^ m - F.card : ℕ) : ℤ) := by
          rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]; ring
    have hFle : F.card ≤ 2 ^ m := by
      calc
        F.card ≤ (Finset.univ : Finset (Finset (Fin m))).card := Finset.card_le_univ F
        _ = 2 ^ m := by simp
    rw [h1, h2, Nat.cast_sub hFle]
    dsimp [N]
    ring
  have hc_single_pq : ∀ k : Fin m, c {k} = 2 * (p k - q k) := by
    intro k
    have hsum : c {k} = ∑ A : Finset (Fin m), f A * OMA.KarpasLargeUC.chi {k} A := rfl
    rw [hsum, OMA.KarpasLargeUC.sum_by_mem k]
    have hterm : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A),
        f A * OMA.KarpasLargeUC.chi {k} A +
          f (insert k A) * OMA.KarpasLargeUC.chi {k} (insert k A) =
        (if A ∈ F ∧ insert k A ∉ F then (2 : ℤ) else 0) -
          (if A ∉ F ∧ insert k A ∈ F then (2 : ℤ) else 0) := by
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rw [OMA.KarpasLargeUC.chi_singleton, OMA.KarpasLargeUC.chi_singleton,
        if_neg hA, if_pos (Finset.mem_insert_self k A)]
      dsimp [f]
      by_cases h1 : A ∈ F <;> by_cases h2 : insert k A ∈ F <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hp : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A),
        (if A ∈ F ∧ insert k A ∉ F then (2 : ℤ) else 0) = 2 * p k := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
      dsimp [p]
      ring
    have hq : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A),
        (if A ∉ F ∧ insert k A ∈ F then (2 : ℤ) else 0) = 2 * q k := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
      dsimp [q]
      ring
    rw [hp, hq]
    ring
  have hc_single_card : ∀ k : Fin m, c {k} = 2 * ((F.card : ℤ) - 2 * ((F.filter (k ∈ ·)).card : ℤ)) := by
    intro k
    rw [hc_single_pq k]
    have hFnot : (F.filter (k ∉ ·)).card =
        (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∈ F ∧ insert k A ∈ F)).card +
        (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∈ F ∧ insert k A ∉ F)).card := by
      have h1 : F.filter (k ∉ ·) =
          Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∈ F) := by
        ext A; simp [and_comm]
      rw [h1]
      have h2 := OMA.KarpasLargeUC.card_filter_add_not
        (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∈ F))
        (fun A => insert k A ∈ F)
      simp only [Finset.filter_filter, and_assoc] at h2
      exact h2.symm
    have hFin : (F.filter (k ∈ ·)).card =
        (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∈ F ∧ insert k A ∈ F)).card +
        (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∉ F ∧ insert k A ∈ F)).card := by
      have hbij : (F.filter (k ∈ ·)).card =
          (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ insert k A ∈ F)).card := by
        refine Finset.card_bij (fun A _ => A.erase k) ?_ ?_ ?_
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
          exact ⟨Finset.notMem_erase k A, by rw [Finset.insert_erase hA.2]; exact hA.1⟩
        · intro A1 hA1 A2 hA2 heq
          simp only [Finset.mem_filter] at hA1 hA2
          rw [← Finset.insert_erase hA1.2, ← Finset.insert_erase hA2.2, heq]
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          exact ⟨insert k A, Finset.mem_filter.mpr ⟨hA.2, Finset.mem_insert_self k A⟩,
            Finset.erase_insert hA.1⟩
      rw [hbij]
      have h2 := OMA.KarpasLargeUC.card_filter_add_not
        (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ insert k A ∈ F))
        (fun A => A ∈ F)
      simp only [Finset.filter_filter] at h2
      have heq1 : Finset.univ.filter (fun A : Finset (Fin m) => (k ∉ A ∧ insert k A ∈ F) ∧ A ∈ F) =
          Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∈ F ∧ insert k A ∈ F) := by
        ext A; simp; tauto
      have heq2 : Finset.univ.filter (fun A : Finset (Fin m) => (k ∉ A ∧ insert k A ∈ F) ∧ A ∉ F) =
          Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A ∧ A ∉ F ∧ insert k A ∈ F) := by
        ext A; simp; tauto
      rw [heq1, heq2] at h2
      exact h2.symm
    have hFtot : (F.filter (k ∈ ·)).card + (F.filter (k ∉ ·)).card = F.card :=
      OMA.KarpasLargeUC.card_filter_add_not F (fun A => k ∈ A)
    dsimp [p, q]
    omega
  have hinf_k : ∀ k : Fin m,
      ∑ S : Finset (Fin m), (if k ∈ S then (1 : ℤ) else 0) * c S ^ 2 = 2 * N * (p k + q k) := by
    intro k
    have h1 := OMA.KarpasLargeUC.sum_flip_coeff f k
    have h2 : ∑ A : Finset (Fin m), (f A ^ 2 - f A * f (OMA.KarpasLargeUC.flip k A)) =
        4 * (p k + q k) := by
      rw [OMA.KarpasLargeUC.sum_by_mem k]
      have hterm : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A),
          (f A ^ 2 - f A * f (OMA.KarpasLargeUC.flip k A)) +
          (f (insert k A) ^ 2 - f (insert k A) * f (OMA.KarpasLargeUC.flip k (insert k A))) =
          (if A ∈ F ∧ insert k A ∉ F then (4 : ℤ) else 0) +
          (if A ∉ F ∧ insert k A ∈ F then (4 : ℤ) else 0) := by
        intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        have hfl1 : OMA.KarpasLargeUC.flip k A = insert k A := by
          simp [OMA.KarpasLargeUC.flip, hA]
        have hfl2 : OMA.KarpasLargeUC.flip k (insert k A) = A := by
          simp [OMA.KarpasLargeUC.flip, Finset.erase_insert hA]
        rw [hfl1, hfl2]
        dsimp [f]
        by_cases h1 : A ∈ F <;> by_cases h2 : insert k A ∈ F <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hp : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A),
          (if A ∈ F ∧ insert k A ∉ F then (4 : ℤ) else 0) = 4 * p k := by
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
        dsimp [p]; ring
      have hq : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A),
          (if A ∉ F ∧ insert k A ∈ F then (4 : ℤ) else 0) = 4 * q k := by
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
        dsimp [q]; ring
      rw [hp, hq]; ring
    rw [h2] at h1
    dsimp [c, N] at h1 ⊢
    linarith
  have hinf_total : ∑ S : Finset (Fin m), (S.card : ℤ) * c S ^ 2 =
      2 * N * ∑ k : Fin m, (p k + q k) := by
    have h1 : ∑ S : Finset (Fin m), (S.card : ℤ) * c S ^ 2 =
        ∑ k : Fin m, ∑ S : Finset (Fin m), (if k ∈ S then (1 : ℤ) else 0) * c S ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hinf_k k
  have hinf_lb : 2 * N ^ 2 - 2 * c ∅ ^ 2 - ∑ k : Fin m, c {k} ^ 2 ≤
      ∑ S : Finset (Fin m), (S.card : ℤ) * c S ^ 2 := by
    have hsingle_sum : ∑ k : Fin m, c {k} ^ 2 =
        ∑ S : Finset (Fin m), if S.card = 1 then c S ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun k => ({k} : Finset (Fin m)))
        (fun S => if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, by omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k _; simp
      · intro S _; exact Finset.mem_univ _
      · intro k _
        simp only [Finset.card_singleton, ↓reduceDIte]
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton k)).choose_spec
        exact Finset.singleton_injective hspec.symm
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [hS, ↓reduceDIte]
        exact (Finset.card_eq_one.mp hS).choose_spec.symm
      · intro k _; rfl
    have h0_sum : c ∅ ^ 2 = ∑ S : Finset (Fin m), if S = ∅ then c S ^ 2 else 0 := by
      simp
    rw [← hparseval, hsingle_sum, h0_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsq : 0 ≤ c S ^ 2 := sq_nonneg (c S)
    by_cases hS0 : S = ∅
    · subst hS0; simp
    · by_cases hS1 : S.card = 1
      · simp [hS0, hS1]; linarith
      · have hS2 : 2 ≤ S.card := by
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          omega
        simp only [hS0, hS1, ↓reduceIte, sub_zero]
        have hS2z : (2 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hS2
        nlinarith
  have hp_sum_le : ∑ k : Fin m, p k ≤ N - (F.card : ℤ) := by
    have hcard_compl : ((Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F)).card : ℤ) =
        N - (F.card : ℤ) := by
      have htot := OMA.KarpasLargeUC.card_filter_add_not
        (Finset.univ : Finset (Finset (Fin m))) (fun A => A ∈ F)
      have hfilt : Finset.univ.filter (fun A : Finset (Fin m) => A ∈ F) = F := by
        ext A; simp
      rw [hfilt, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
      have htot_z : (F.card : ℤ) +
          ((Finset.univ.filter (fun A : Finset (Fin m) => A ∉ F)).card : ℤ) = N := by
        dsimp [N]
        exact_mod_cast htot
      omega
    rw [← hcard_compl]
    have hp_eq : ∀ k : Fin m, p k =
        ((Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F ∧ k ∈ B ∧ B.erase k ∈ F)).card : ℤ) := by
      intro k
      dsimp [p]
      congr 1
      refine Finset.card_bij (fun A _ => insert k A) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
        exact ⟨hA.2.2, Finset.mem_insert_self k A, by rw [Finset.erase_insert hA.1]; exact hA.2.1⟩
      · intro A1 hA1 A2 hA2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hA2
        rw [← Finset.erase_insert hA1.1, ← Finset.erase_insert hA2.1, heq]
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
        refine ⟨B.erase k, ?_, Finset.insert_erase hB.2.1⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.notMem_erase k B, hB.2.2, by rw [Finset.insert_erase hB.2.1]; exact hB.1⟩
    have hswap : ∑ k : Fin m, p k =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F),
          ((Finset.univ.filter (fun k : Fin m => k ∈ B ∧ B.erase k ∈ F)).card : ℤ) := by
      simp_rw [hp_eq]
      have h1 : ∀ k : Fin m,
          ((Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F ∧ k ∈ B ∧ B.erase k ∈ F)).card : ℤ) =
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F),
            if k ∈ B ∧ B.erase k ∈ F then (1 : ℤ) else 0 := by
        intro k
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    calc
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F),
          ((Finset.univ.filter (fun k : Fin m => k ∈ B ∧ B.erase k ∈ F)).card : ℤ)
        ≤ ∑ _B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F), (1 : ℤ) := by
          refine Finset.sum_le_sum fun B hB => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
          have hle1 : (Finset.univ.filter (fun k : Fin m => k ∈ B ∧ B.erase k ∈ F)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro k1 hk1 k2 hk2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
            by_contra hne
            have hunion : B.erase k1 ∪ B.erase k2 = B := by
              ext x
              simp only [Finset.mem_union, Finset.mem_erase]
              constructor
              · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
              · intro hx
                by_cases hx1 : x = k1
                · right; exact ⟨hx1 ▸ hne, hx⟩
                · left; exact ⟨hx1, hx⟩
            have hBin : B ∈ F := hunion ▸ huc _ hk1.2 _ hk2.2
            exact hB hBin
          exact_mod_cast hle1
      _ = ((Finset.univ.filter (fun B : Finset (Fin m) => B ∉ F)).card : ℤ) := by simp
  have hc_quad : ∀ k : Fin m, 2 * (N - 2) ≤ c {k} * (N - c {k}) := by
    intro k
    have hk_lt : 2 * (F.filter (k ∈ ·)).card < F.card := hnone k
    have hc_ge : 2 ≤ c {k} := by
      rw [hc_single_card k]
      omega
    have hdk_pos : 1 ≤ (F.filter (k ∈ ·)).card :=
      Finset.card_pos.mpr ⟨Finset.univ, Finset.mem_filter.mpr ⟨huniv, Finset.mem_univ k⟩⟩
    have hFnot_le : (F.filter (k ∉ ·)).card ≤ 2 ^ (m - 1) := by
      have hsub : F.filter (k ∉ ·) ⊆ Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A) :=
        fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ A, (Finset.mem_filter.mp hA).2⟩
      have hhalf : (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A)).card = 2 ^ (m - 1) := by
        have htot := OMA.KarpasLargeUC.card_filter_add_not
          (Finset.univ : Finset (Finset (Fin m))) (fun A => k ∈ A)
        have heq : (Finset.univ.filter (fun A : Finset (Fin m) => k ∈ A)).card =
            (Finset.univ.filter (fun A : Finset (Fin m) => k ∉ A)).card := by
          refine Finset.card_bij (fun A _ => A.erase k) ?_ ?_ ?_
          · intro A _; simp
          · intro A1 hA1 A2 hA2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hA2
            rw [← Finset.insert_erase hA1, ← Finset.insert_erase hA2, heq]
          · intro A hA
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
            exact ⟨insert k A, by simp, Finset.erase_insert hA⟩
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, heq] at htot
        have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        omega
      exact (Finset.card_le_card hsub).trans (le_of_eq hhalf)
    have hFtot : (F.filter (k ∈ ·)).card + (F.filter (k ∉ ·)).card = F.card :=
      OMA.KarpasLargeUC.card_filter_add_not F (fun A => k ∈ A)
    have h2m_z : N = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
      dsimp [N]
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      exact_mod_cast h2m
    have hc_le : c {k} ≤ N - 2 := by
      rw [hc_single_card k]
      omega
    nlinarith
  have hsum_quad : 2 * (m : ℤ) * (N - 2) ≤ ∑ k : Fin m, c {k} * (N - c {k}) := by
    calc
      2 * (m : ℤ) * (N - 2) = ∑ _k : Fin m, 2 * (N - 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ k : Fin m, c {k} * (N - c {k}) := Finset.sum_le_sum fun k _ => hc_quad k
  have hmaster : 4 * N * ∑ k : Fin m, p k ≥
      2 * N ^ 2 - 2 * c ∅ ^ 2 + ∑ k : Fin m, c {k} * (N - c {k}) := by
    have hdiff_sum : N * ∑ k : Fin m, c {k} = 2 * N * ∑ k : Fin m, (p k - q k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc_single_pq k]; ring
    have hcomb : 4 * N * ∑ k : Fin m, p k =
        (∑ S : Finset (Fin m), (S.card : ℤ) * c S ^ 2) + N * ∑ k : Fin m, c {k} := by
      rw [hinf_total, hdiff_sum, ← mul_add, ← Finset.sum_add_distrib]
      have : ∑ k : Fin m, (p k + q k + (p k - q k)) = 2 * ∑ k : Fin m, p k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this]; ring
    have hrearr : ∑ k : Fin m, c {k} * (N - c {k}) =
        N * ∑ k : Fin m, c {k} - ∑ k : Fin m, c {k} ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hD_ineq : (N - 2 * (F.card : ℤ)) * (N + (N - 2 * (F.card : ℤ))) ≥
      (m : ℤ) * (N - 2) := by
    have h4p : 4 * N * ∑ k : Fin m, p k ≤ 4 * N * (N - (F.card : ℤ)) :=
      mul_le_mul_of_nonneg_left hp_sum_le (by positivity)
    rw [hc_empty] at hmaster
    nlinarith
  have hD_lt : N - 2 * (F.card : ℤ) ≤ (m : ℤ) - 1 := by
    have hcard_z : N < 2 * (F.card : ℤ) + (m : ℤ) := by
      dsimp [N]; exact_mod_cast hcard
    omega
  have hND_nonneg : 0 ≤ N + (N - 2 * (F.card : ℤ)) := by
    have hFle : F.card ≤ 2 ^ m := by
      calc
        F.card ≤ (Finset.univ : Finset (Finset (Fin m))).card := Finset.card_le_univ F
        _ = 2 ^ m := by simp
    have hFle_z : (F.card : ℤ) ≤ N := by dsimp [N]; exact_mod_cast hFle
    linarith
  have h2m_gt : (m : ℤ) ^ 2 + 1 < N := by
    dsimp [N]
    exact_mod_cast OMA.KarpasLargeUC.two_pow_gt_sq_add_one hm
  by_cases hD0 : N - 2 * (F.card : ℤ) ≤ 0
  · have hprod_le : (N - 2 * (F.card : ℤ)) * (N + (N - 2 * (F.card : ℤ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hD0 hND_nonneg
    nlinarith
  · push Not at hD0
    nlinarith

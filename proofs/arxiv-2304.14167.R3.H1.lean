import OMAReductions.R_arxiv_2304_14167_R3

/-!
Proof of `OMA.R_arxiv_2304_14167_R3.H1`: Parseval / Walsh-Hadamard bridge on `(Finset.Icc 1 n).powerset`.
For any sum-intersecting family `𝓕` and sum-free subset `S`, no `A, B ∈ 𝓕` can satisfy
`A ∆ B = (Icc 1 n) \ S` (else `A ∩ B ⊆ S` would contain a sum in `S`), so the weighted character
energy vanishes and the `-1/3` floor on `T ≠ ∅` yields `4 * 𝓕.card ≤ 2 ^ n`.
-/

namespace OMA.Proof_arxiv_2304_14167_R3_H1

open OMA.S_arxiv_2304_14167 Finset

private lemma neg_one_pow_inter_mul (T A B : Finset ℕ) :
    (-1 : ℝ) ^ (T ∩ A).card * (-1 : ℝ) ^ (T ∩ B).card = (-1 : ℝ) ^ (T ∩ symmDiff A B).card := by
  let X := T ∩ A
  let Y := T ∩ B
  have hsd : T ∩ symmDiff A B = symmDiff X Y := by
    ext x
    simp only [mem_inter, mem_symmDiff, X, Y]
    tauto
  have h1 : X.card = (X \ Y).card + (X ∩ Y).card := (card_sdiff_add_card_inter X Y).symm
  have h2 : Y.card = (Y \ X).card + (Y ∩ X).card := (card_sdiff_add_card_inter Y X).symm
  have hdisj : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    simp only [mem_sdiff] at hx1 hx2
    exact hx2.2 hx1.1
  have hcard_sd : (symmDiff X Y).card = (X \ Y).card + (Y \ X).card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint hdisj]
  have hsum : X.card + Y.card = (T ∩ symmDiff A B).card + 2 * (X ∩ Y).card := by
    rw [hsd, hcard_sd, h1, h2, inter_comm Y X]
    omega
  rw [← pow_add, hsum, pow_add, pow_mul]
  norm_num

private lemma symmDiff_subset_of {U A B : Finset ℕ} (hA : A ⊆ U) (hB : B ⊆ U) :
    symmDiff A B ⊆ U := by
  intro x hx
  simp only [mem_symmDiff] at hx
  rcases hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
  · exact hA hxA
  · exact hB hxB

private lemma sum_powerset_neg_one_inter (U V : Finset ℕ) (hV : V ⊆ U) :
    ∑ T ∈ U.powerset, (-1 : ℝ) ^ (T ∩ V).card = if V = ∅ then (2 ^ U.card : ℝ) else 0 := by
  by_cases hV0 : V = ∅
  · subst hV0
    simp only [inter_empty, card_empty, pow_zero, sum_const, card_powerset, nsmul_eq_mul, mul_one,
      ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hV0]
    obtain ⟨u, huV⟩ := Finset.nonempty_iff_ne_empty.mpr hV0
    have huU : u ∈ U := hV huV
    let f : Finset ℕ → Finset ℕ := fun T => if u ∈ T then T.erase u else insert u T
    have hf_mem : ∀ T ∈ U.powerset, f T ∈ U.powerset := by
      intro T hT
      rw [mem_powerset] at hT ⊢
      dsimp only [f]
      split_ifs
      · exact (erase_subset u T).trans hT
      · exact insert_subset_iff.mpr ⟨huU, hT⟩
    have hf_inv : ∀ T ∈ U.powerset, f (f T) = T := by
      intro T _
      dsimp only [f]
      split_ifs with h1 h2 h3
      · exfalso; exact mem_erase.mp h2 |>.1 rfl
      · exact insert_erase h1
      · exact erase_insert h1
      · exfalso; exact h3 (mem_insert_self u T)
    have hf_neg : ∀ T, (-1 : ℝ) ^ (f T ∩ V).card = - (-1 : ℝ) ^ (T ∩ V).card := by
      intro T
      dsimp only [f]
      split_ifs with huT
      · have hinter : T.erase u ∩ V = (T ∩ V).erase u := by
          ext x; simp [mem_inter, mem_erase]
        have huTV : u ∈ T ∩ V := mem_inter.mpr ⟨huT, huV⟩
        rw [hinter, card_erase_of_mem huTV]
        have hpos : 1 ≤ (T ∩ V).card := Finset.card_pos.mpr ⟨u, huTV⟩
        have heq : (T ∩ V).card = ((T ∩ V).card - 1) + 1 := by omega
        conv_rhs => rw [heq, pow_succ]
        ring
      · have hinter : insert u T ∩ V = insert u (T ∩ V) := by
          ext x
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | hxT, hxV⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxT, hxV⟩
          · rintro (rfl | ⟨hxT, hxV⟩)
            · exact ⟨Or.inl rfl, huV⟩
            · exact ⟨Or.inr hxT, hxV⟩
        have huTV : u ∉ T ∩ V := fun h => huT (mem_inter.mp h).1
        rw [hinter, card_insert_of_notMem huTV, pow_succ]
        ring
    have hsum_eq : ∑ T ∈ U.powerset, (-1 : ℝ) ^ (T ∩ V).card =
        ∑ T ∈ U.powerset, (-1 : ℝ) ^ (f T ∩ V).card := by
      refine Finset.sum_bij (fun T _ => f T) hf_mem ?_ ?_ (fun T hT => by rw [hf_inv T hT])
      · intro T₁ hT₁ T₂ hT₂ he
        have := congrArg f he
        rwa [hf_inv T₁ hT₁, hf_inv T₂ hT₂] at this
      · intro T hT
        exact ⟨f T, hf_mem T hT, hf_inv T hT⟩
    simp_rw [hf_neg, Finset.sum_neg_distrib] at hsum_eq
    linarith

theorem main_proof : OMA.R_arxiv_2304_14167_R3.H1 := by
  intro n 𝓕 hsub hsi ⟨w, hw_nn, hw_sf, hw_sum, hw_floor⟩
  by_cases hF0 : 𝓕.card = 0
  · rw [hF0, mul_zero]
    exact Nat.zero_le _
  let U : Finset ℕ := Finset.Icc 1 n
  let P : Finset (Finset ℕ) := U.powerset
  let fhat : Finset ℕ → ℝ := fun T => ∑ A ∈ 𝓕, (-1 : ℝ) ^ (T ∩ A).card
  have hUcard : U.card = n := by simp [U]
  have hparseval : ∑ T ∈ P, fhat T ^ 2 = (2 ^ n : ℝ) * (𝓕.card : ℝ) := by
    have hsq : ∀ T, fhat T ^ 2 =
        ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, (-1 : ℝ) ^ (T ∩ symmDiff A B).card := by
      intro T
      dsimp only [fhat]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => neg_one_pow_inter_mul T A B
    simp_rw [hsq]
    rw [Finset.sum_comm]
    calc
      ∑ A ∈ 𝓕, ∑ T ∈ P, ∑ B ∈ 𝓕, (-1 : ℝ) ^ (T ∩ symmDiff A B).card
          = ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, ∑ T ∈ P, (-1 : ℝ) ^ (T ∩ symmDiff A B).card := by
              refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, (if symmDiff A B = ∅ then (2 ^ n : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
            rw [sum_powerset_neg_one_inter U (symmDiff A B)
              (symmDiff_subset_of (hsub A hA) (hsub B hB)), hUcard]
      _ = ∑ A ∈ 𝓕, (2 ^ n : ℝ) := by
            refine Finset.sum_congr rfl fun A hA => ?_
            have hite : ∀ B, (if symmDiff A B = ∅ then (2 ^ n : ℝ) else 0) =
                (if B = A then (2 ^ n : ℝ) else 0) := by
              intro B
              by_cases hBA : B = A
              · subst hBA; simp
              · have hne : symmDiff A B ≠ ∅ := by
                  intro heq
                  apply hBA
                  ext x
                  have hx := Finset.ext_iff.mp heq x
                  simp only [mem_symmDiff, notMem_empty, iff_false, not_or, not_and,
                    not_not] at hx
                  exact ⟨fun h => hx.2 h, fun h => hx.1 h⟩
                simp [hne, hBA]
            simp_rw [hite, Finset.sum_ite_eq', if_pos hA]
      _ = (2 ^ n : ℝ) * (𝓕.card : ℝ) := by
            simp [mul_comm]
  have hS_zero : ∀ S ∈ P, w S ≠ 0 →
      ∑ T ∈ P, (-1 : ℝ) ^ (T \ S).card * fhat T ^ 2 = 0 := by
    intro S hS hwS
    let Sc := U \ S
    have hSc_sub : Sc ⊆ U := sdiff_subset
    have hterm : ∀ T ∈ P, (-1 : ℝ) ^ (T \ S).card * fhat T ^ 2 =
        ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, (-1 : ℝ) ^ (T ∩ symmDiff Sc (symmDiff A B)).card := by
      intro T hT
      have hTsub : T ⊆ U := mem_powerset.mp hT
      have hsdiff : T \ S = T ∩ Sc := by
        ext x; simp only [mem_sdiff, mem_inter, Sc]; exact ⟨fun ⟨hxT, hxS⟩ => ⟨hxT, hTsub hxT, hxS⟩, fun ⟨hxT, _, hxS⟩ => ⟨hxT, hxS⟩⟩
      rw [hsdiff, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [neg_one_pow_inter_mul T Sc A, neg_one_pow_inter_mul T (symmDiff Sc A) B,
        symmDiff_assoc]
    calc
      ∑ T ∈ P, (-1 : ℝ) ^ (T \ S).card * fhat T ^ 2
          = ∑ T ∈ P, ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, (-1 : ℝ) ^ (T ∩ symmDiff Sc (symmDiff A B)).card :=
              Finset.sum_congr rfl hterm
      _ = ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, ∑ T ∈ P, (-1 : ℝ) ^ (T ∩ symmDiff Sc (symmDiff A B)).card := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ _A ∈ 𝓕, ∑ _B ∈ 𝓕, (0 : ℝ) := by
            refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
            have hsub' : symmDiff Sc (symmDiff A B) ⊆ U :=
              symmDiff_subset_of hSc_sub (symmDiff_subset_of (hsub A hA) (hsub B hB))
            have hne : symmDiff Sc (symmDiff A B) ≠ ∅ := by
              intro heq
              have hAB_S : A ∩ B ⊆ S := by
                intro x hx
                rw [mem_inter] at hx
                have hxU : x ∈ U := hsub A hA hx.1
                by_contra hxS
                have hxSc : x ∈ Sc := mem_sdiff.mpr ⟨hxU, hxS⟩
                have hxsd : x ∈ symmDiff Sc (symmDiff A B) := by
                  rw [mem_symmDiff]
                  left
                  refine ⟨hxSc, ?_⟩
                  rw [mem_symmDiff]
                  tauto
                rw [heq] at hxsd
                exact Finset.notMem_empty x hxsd
              obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hsi A hA B hB
              exact hw_sf S hS hwS x (hAB_S hx) y (hAB_S hy) (hxyz ▸ hAB_S hz)
            rw [sum_powerset_neg_one_inter U _ hsub', if_neg hne]
      _ = 0 := by simp
  have hweighted_zero :
      ∑ T ∈ P, (∑ S ∈ P, w S * (-1 : ℝ) ^ (T \ S).card) * fhat T ^ 2 = 0 := by
    calc
      ∑ T ∈ P, (∑ S ∈ P, w S * (-1 : ℝ) ^ (T \ S).card) * fhat T ^ 2
          = ∑ T ∈ P, ∑ S ∈ P, w S * ((-1 : ℝ) ^ (T \ S).card * fhat T ^ 2) := by
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ S ∈ P, w S * ∑ T ∈ P, (-1 : ℝ) ^ (T \ S).card * fhat T ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]
      _ = 0 := by
            refine Finset.sum_eq_zero fun S hS => ?_
            by_cases hwS : w S = 0
            · simp [hwS]
            · rw [hS_zero S hS hwS, mul_zero]
  have hemp : (∅ : Finset ℕ) ∈ P := Finset.mem_powerset.mpr (Finset.empty_subset U)
  have hsplit := Finset.add_sum_erase P
    (fun T => (∑ S ∈ P, w S * (-1 : ℝ) ^ (T \ S).card) * fhat T ^ 2) hemp
  have hT0 : (∑ S ∈ P, w S * (-1 : ℝ) ^ ((∅ : Finset ℕ) \ S).card) * fhat ∅ ^ 2 =
      (𝓕.card : ℝ) ^ 2 := by
    have hf0 : fhat ∅ = (𝓕.card : ℝ) := by simp [fhat]
    simp only [empty_sdiff, card_empty, pow_zero, mul_one, hf0]
    dsimp only [P, U]
    rw [hw_sum, one_mul]
  have htail_ge : -(1 : ℝ) / 3 * ∑ T ∈ P.erase ∅, fhat T ^ 2 ≤
      ∑ T ∈ P.erase ∅, (∑ S ∈ P, w S * (-1 : ℝ) ^ (T \ S).card) * fhat T ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    rw [Finset.mem_erase] at hT
    have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT.1
    exact mul_le_mul_of_nonneg_right (hw_floor T hT.2 hT_ne) (sq_nonneg _)
  have htail_sum : ∑ T ∈ P.erase ∅, fhat T ^ 2 =
      (2 ^ n : ℝ) * (𝓕.card : ℝ) - (𝓕.card : ℝ) ^ 2 := by
    have hs := Finset.add_sum_erase P (fun T => fhat T ^ 2) hemp
    have hf0 : fhat ∅ ^ 2 = (𝓕.card : ℝ) ^ 2 := by simp [fhat]
    linarith
  have hineq : 4 * (𝓕.card : ℝ) ^ 2 ≤ (2 ^ n : ℝ) * (𝓕.card : ℝ) := by
    linarith
  have hFpos : (0 : ℝ) < (𝓕.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hF0
  have hreal : 4 * (𝓕.card : ℝ) ≤ (2 ^ n : ℝ) := by nlinarith
  exact_mod_cast hreal

end OMA.Proof_arxiv_2304_14167_R3_H1

theorem OMA.solution : OMA.R_arxiv_2304_14167_R3.H1 :=
  OMA.Proof_arxiv_2304_14167_R3_H1.main_proof

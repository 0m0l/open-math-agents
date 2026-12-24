import OMAStatements.S_mo_417658
open OMA.S_mo_417658
open MvPolynomial
namespace OMAAux_S_mo_417658
open MvPolynomial
theorem main_aux :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ), 1 ≤ d →
      veroneseIdeal k n d =
        Ideal.span {F | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2}  := by
  intro k _ _ n d hd
  set I := veroneseIdeal k n d with hI
  set J := Ideal.span {F | F ∈ I ∧ F.IsHomogeneous 2} with hJ
  refine le_antisymm ?_ (Ideal.span_le.mpr fun F hF => hF.1)
  classical
  let Z : Multiset (Mon n d) → MvPolynomial (Mon n d) k := fun A => (A.map X).prod
  let wt : Multiset (Mon n d) → (Fin (n+1) → ℕ) := fun A => (A.map Subtype.val).sum
  have heval : ∀ (x : Fin (n+1) → k) A, aeval (veronese k n d x) (Z A) = ∏ i, x i ^ wt A i := by
    intro x A
    induction A using Multiset.induction_on with
    | empty => simp [Z, wt]
    | cons a A ih =>
      have e : Z (a ::ₘ A) = X a * Z A := by simp [Z]
      have e' : wt (a ::ₘ A) = a.1 + wt A := by simp [wt]
      rw [e, e', map_mul, aeval_X, ih]
      unfold veronese
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Pi.add_apply, pow_add]
  have hquad : ∀ a a' b b' : Mon n d, a.1 + a'.1 = b.1 + b'.1 →
      Ideal.Quotient.mk J (X a * X a') = Ideal.Quotient.mk J (X b * X b') := by
    intro a a' b b' h
    rw [Ideal.Quotient.eq]
    refine Ideal.subset_span ⟨?_, ?_⟩
    · rw [hI]
      unfold veroneseIdeal
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨x, rfl⟩
      have h2 : ∀ p q : Mon n d, aeval (veronese k n d x) (X p * X q : MvPolynomial (Mon n d) k) = ∏ i, x i ^ (p.1 + q.1) i := by
        intro p q
        have := heval x (p ::ₘ q ::ₘ 0)
        simpa [Z, wt] using this
      rw [map_sub, h2, h2, h, sub_self]
    · exact ((isHomogeneous_X k a).mul (isHomogeneous_X k a')).sub
        ((isHomogeneous_X k b).mul (isHomogeneous_X k b'))
  let dst : Mon n d → Mon n d → ℕ := fun a b => ∑ i, ((a.1 i - b.1 i) + (b.1 i - a.1 i))
  have hmove : ∀ (m : ℕ) (b a : Mon n d) (A : Multiset (Mon n d)), dst a b = m →
      (∀ i, b.1 i ≤ wt (a ::ₘ A) i) →
      ∃ A' : Multiset (Mon n d), Ideal.Quotient.mk J (Z (a ::ₘ A)) = Ideal.Quotient.mk J (Z (b ::ₘ A'))
        ∧ wt (a ::ₘ A) = wt (b ::ₘ A') := by
    intro m b
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a A hm hle
      by_cases hab : a = b
      · exact ⟨A, by rw [hab], by rw [hab]⟩
      have hsumeq : ∑ i, a.1 i = ∑ i, b.1 i := by rw [a.2, b.2]
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hi : ∃ i, a.1 i < b.1 i := by
        by_contra h
        push Not at h
        apply hne
        funext i
        exact ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).mp hsumeq.symm i (Finset.mem_univ _)).symm
      have hj : ∃ j, b.1 j < a.1 j := by
        by_contra h
        push Not at h
        apply hne
        funext i
        exact (Finset.sum_eq_sum_iff_of_le fun i _ => h i).mp hsumeq i (Finset.mem_univ _)
      obtain ⟨i, hi⟩ := hi
      obtain ⟨j, hj⟩ := hj
      have hij : i ≠ j := fun h => by rw [h] at hi; omega
      have ha' : ∃ a' ∈ A, 1 ≤ a'.1 i := by
        by_contra h
        push Not at h
        have h0 : wt A i = 0 := by
          have : ∀ B : Multiset (Mon n d), (∀ c ∈ B, c.1 i < 1) → wt B i = 0 := by
            intro B
            induction B using Multiset.induction_on with
            | empty => intro _; simp [wt]
            | cons c B ihB =>
              intro hB
              have e : wt (c ::ₘ B) = c.1 + wt B := by simp [wt]
              rw [e, Pi.add_apply, ihB (fun x hx => hB x (Multiset.mem_cons_of_mem hx))]
              have := hB c (Multiset.mem_cons_self _ _)
              omega
          exact this A h
        have e : wt (a ::ₘ A) = a.1 + wt A := by simp [wt]
        have := hle i
        rw [e, Pi.add_apply, h0] at this
        omega
      obtain ⟨a', ha'A, ha'i⟩ := ha'
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ha'A
      let c : Fin (n+1) → ℕ := fun l => if l = i then a.1 l + 1 else if l = j then a.1 l - 1 else a.1 l
      let c' : Fin (n+1) → ℕ := fun l => if l = i then a'.1 l - 1 else if l = j then a'.1 l + 1 else a'.1 l
      have hcc : c + c' = a.1 + a'.1 := by
        funext l
        simp only [Pi.add_apply, c, c']
        by_cases h1 : l = i
        · rw [if_pos h1, if_pos h1, h1]; omega
        by_cases h2 : l = j
        · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, h2]; omega
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
      have hcs : ∑ l, c l = d := by
        have key : ∀ l, c l + (if l = j then 1 else 0) = a.1 l + (if l = i then 1 else 0) := by
          intro l
          simp only [c]
          by_cases h1 : l = i
          · rw [if_pos h1, if_pos h1, if_neg (fun h => hij (h1.symm.trans h))]
          by_cases h2 : l = j
          · rw [if_neg h1, if_pos h2, if_pos h2, if_neg h1, h2]; omega
          rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
        have := Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => key l)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
          Finset.sum_ite_eq' Finset.univ i] at this
        simp only [Finset.mem_univ, if_true] at this
        have := a.2
        omega
      have hcs' : ∑ l, c' l = d := by
        have h1 : ∑ l, (c + c') l = ∑ l, (a.1 + a'.1) l := by rw [hcc]
        simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
        rw [hcs, a.2, a'.2] at h1
        omega
      let C0 : Mon n d := ⟨c, hcs⟩
      let C1 : Mon n d := ⟨c', hcs'⟩
      have hdst : dst C0 b < m := by
        rw [← hm]
        refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
        · show (c l - b.1 l) + (b.1 l - c l) ≤ (a.1 l - b.1 l) + (b.1 l - a.1 l)
          simp only [c]
          by_cases h1 : l = i
          · rw [if_pos h1, h1]; omega
          by_cases h2 : l = j
          · rw [if_neg h1, if_pos h2, h2]; omega
          rw [if_neg h1, if_neg h2]
        · show (c i - b.1 i) + (b.1 i - c i) < (a.1 i - b.1 i) + (b.1 i - a.1 i)
          simp only [c, if_true]
          omega
      have hw : wt (a ::ₘ a' ::ₘ R) = wt (C0 ::ₘ C1 ::ₘ R) := by
        have e : ∀ p q : Mon n d, wt (p ::ₘ q ::ₘ R) = (p.1 + q.1) + wt R := by
          intro p q
          simp [wt, add_assoc]
        rw [e, e]
        show _ = (c + c') + wt R
        rw [hcc]
      have hz : Ideal.Quotient.mk J (Z (a ::ₘ a' ::ₘ R)) = Ideal.Quotient.mk J (Z (C0 ::ₘ C1 ::ₘ R)) := by
        have e : ∀ p q : Mon n d, Z (p ::ₘ q ::ₘ R) = (X p * X q) * Z R := by
          intro p q
          simp [Z, mul_assoc]
        rw [e, e, map_mul, map_mul (Ideal.Quotient.mk J) (X C0 * X C1),
          hquad a a' C0 C1 hcc.symm]
      obtain ⟨A', h1, h2⟩ := ih (dst C0 b) hdst C0 (C1 ::ₘ R) rfl (fun l => by rw [← hw]; exact hle l)
      exact ⟨A', hz.trans h1, hw.trans h2⟩
  have hcard : ∀ A : Multiset (Mon n d), ∑ i, wt A i = Multiset.card A * d := by
    intro A
    induction A using Multiset.induction_on with
    | empty => simp [wt]
    | cons a A ih =>
      have e : wt (a ::ₘ A) = a.1 + wt A := by simp [wt]
      rw [e, Multiset.card_cons]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [ih, a.2]
      ring
  have hZ : ∀ B A : Multiset (Mon n d), wt A = wt B → Ideal.Quotient.mk J (Z A) = Ideal.Quotient.mk J (Z B) := by
    intro B
    induction B using Multiset.induction_on with
    | empty =>
      intro A h
      have h1 := hcard A
      rw [h] at h1
      have : wt (0 : Multiset (Mon n d)) = 0 := by simp [wt]
      rw [this] at h1
      simp only [Pi.zero_apply, Finset.sum_const_zero] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · rw [Multiset.card_eq_zero.mp h2]
      · omega
    | cons b B ih =>
      intro A h
      have e : wt (b ::ₘ B) = b.1 + wt B := by simp [wt]
      have hA : A ≠ 0 := by
        intro h0
        rw [h0] at h
        have h1 := hcard (b ::ₘ B)
        rw [← h] at h1
        have : wt (0 : Multiset (Mon n d)) = 0 := by simp [wt]
        rw [this] at h1
        simp only [Pi.zero_apply, Finset.sum_const_zero, Multiset.card_cons] at h1
        have : 0 < (Multiset.card B + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd
        omega
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hA
      obtain ⟨A0, rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨A', h1, h2⟩ := hmove _ b a A0 rfl (fun i => by
        rw [h, e, Pi.add_apply]; exact Nat.le_add_right _ _)
      have e' : wt (b ::ₘ A') = b.1 + wt A' := by simp [wt]
      have h3 : wt A' = wt B := by
        rw [h2, e', e] at h
        exact add_left_cancel h
      have eZ : ∀ C : Multiset (Mon n d), Z (b ::ₘ C) = X b * Z C := fun C => by simp [Z]
      rw [h1, eZ, eZ, map_mul, map_mul, ih A' h3]
  intro F hF
  let W : (Mon n d →₀ ℕ) → (Fin (n+1) → ℕ) := fun m => wt (Finsupp.toMultiset m)
  have hmon : ∀ m : Mon n d →₀ ℕ, monomial m (1:k) = Z (Finsupp.toMultiset m) := by
    intro m
    rw [monomial_eq, C_1, one_mul]
    simp only [Z, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
    rw [Finsupp.prod_mapDomain_index (h := fun a e => a ^ e) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have hFs : F = ∑ m ∈ F.support, C (coeff m F) * Z (Finsupp.toMultiset m) := by
    conv_lhs => rw [as_sum F]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hmon, C_mul_monomial, mul_one]
  have hcoef : ∀ w : Fin (n+1) → ℕ, ∑ m ∈ F.support with W m = w, coeff m F = 0 := by
    let P : MvPolynomial (Fin (n+1)) k := ∑ m ∈ F.support, monomial (Finsupp.equivFunOnFinite.symm (W m)) (coeff m F)
    have hP : P = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero]
      have h1 : aeval (veronese k n d x) F = 0 := by
        rw [hI] at hF
        unfold veroneseIdeal at hF
        rw [mem_vanishingIdeal_iff] at hF
        exact hF _ ⟨x, rfl⟩
      rw [hFs, map_sum] at h1
      simp only [P, map_sum]
      rw [← h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, aeval_C, heval, eval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    intro w
    have := congrArg (coeff (Finsupp.equivFunOnFinite.symm w)) hP
    simp only [P, coeff_sum, coeff_monomial, coeff_zero, Equiv.apply_eq_iff_eq] at this
    rw [Finset.sum_filter]
    exact this
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  let c : (Fin (n+1) → ℕ) → (MvPolynomial (Mon n d) k ⧸ J) := fun w =>
    if h : ∃ A, wt A = w then Ideal.Quotient.mk J (Z h.choose) else 0
  have hc : ∀ m : Mon n d →₀ ℕ, Ideal.Quotient.mk J (Z (Finsupp.toMultiset m)) = c (W m) := by
    intro m
    have h : ∃ A, wt A = W m := ⟨Finsupp.toMultiset m, rfl⟩
    simp only [c, dif_pos h]
    exact hZ _ _ h.choose_spec.symm
  rw [hFs, map_sum]
  simp only [map_mul, hc]
  rw [← Finset.sum_fiberwise_of_maps_to (t := F.support.image W) (g := W) (fun m hm => Finset.mem_image_of_mem _ hm)]
  refine Finset.sum_eq_zero fun w _ => ?_
  have : ∑ m ∈ F.support with W m = w, Ideal.Quotient.mk J (C (coeff m F)) * c (W m)
      = (∑ m ∈ F.support with W m = w, Ideal.Quotient.mk J (C (coeff m F))) * c w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  rw [this, ← map_sum, ← map_sum, hcoef, map_zero, map_zero, zero_mul]
end OMAAux_S_mo_417658

theorem OMA.solution : type_of% @OMA.S_mo_417658.main := by exact @OMAAux_S_mo_417658.main_aux

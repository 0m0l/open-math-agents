import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1

/-!
# From adjacent Hilbert function bounds to a single lex ideal

A degree slice of a lex ideal plus the prescribed powers determines a largest
lex segment contained in that slice. Taking the whole segment matters because
the powers can hide part of the boundary. We show that multiplication by any
variable takes these segments into the next ones, using only an upper bound
on the dimension in the next degree.
-/

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1

open MvPolynomial
open OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1 (mem_monomialIdeal_iff_support)

section

variable {n : ℕ} {K : Type} [Field K]

/-- A monomial above a variable multiple has a divisor above the original
monomial. Remove a variable after the first difference when possible. -/
private lemma lex_divisor {u w : Fin n →₀ ℕ} (i : Fin n)
    (hd : w.degree = u.degree + 1) (hle : toLex (u + Finsupp.single i 1) ≤ toLex w) :
    ∃ (v : Fin n →₀ ℕ) (k : Fin n), v.degree = u.degree ∧ toLex u ≤ toLex v ∧
      w = v + Finsupp.single k 1 := by
  have hlt : toLex u < toLex w := by
    refine lt_of_lt_of_le ?_ hle
    apply Finsupp.Lex.lt_iff.mpr
    exact ⟨i, fun j hj => by simp [hj.ne'], by simp⟩
  obtain ⟨j, he, hj⟩ := Finsupp.Lex.lt_iff.mp hlt
  change ∀ a < j, u a = w a at he
  change u j < w j at hj
  have cut (k : Fin n) (hk : 0 < w k) :
      ∃ v : Fin n →₀ ℕ, w = v + Finsupp.single k 1 ∧ v.degree = u.degree := by
    have hs : Finsupp.single k 1 ≤ w := Finsupp.single_le_iff.mpr hk
    refine ⟨_, (tsub_add_cancel_of_le hs).symm, ?_⟩
    have eq := congrArg Finsupp.degree (tsub_add_cancel_of_le hs)
    rw [map_add, Finsupp.degree_single, hd] at eq
    exact Nat.add_right_cancel eq
  by_cases later : ∃ k, j < k ∧ 0 < w k
  · obtain ⟨k, hjk, hk⟩ := later
    obtain ⟨v, rfl, hv⟩ := cut k hk
    refine ⟨v, k, hv, le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨j, ?_, ?_⟩), rfl⟩
    · intro a ha
      simpa [Finsupp.single_apply, (ha.trans hjk).ne'] using he a ha
    · simpa [Finsupp.single_apply, hjk.ne'] using hj
  obtain ⟨v, rfl, hv⟩ := cut j (by omega)
  refine ⟨v, j, hv, ?_, rfl⟩
  have hbefore (a : Fin n) (ha : a < j) : u a = v a := by
    simpa [Finsupp.single_apply, ha.ne'] using he a ha
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hj
  by_cases h : u j < v j
  · exact (Finsupp.Lex.lt_iff.mpr ⟨j, hbefore, h⟩).le
  have hsub : v ≤ u := by
    intro a
    rcases lt_trichotomy a j with ha | rfl | ha
    · exact (hbefore a ha).ge
    · exact le_of_not_gt h
    · have hz := not_lt.mp (fun hp => later ⟨a, ha, hp⟩)
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg ha.ne, add_zero] at hz
      exact hz.trans (Nat.zero_le _)
  have hz : u - v = 0 := by
    apply (Finsupp.degree_eq_zero_iff _).mp
    have eq := congrArg Finsupp.degree (tsub_add_cancel_of_le hsub)
    rw [map_add, hv] at eq
    omega
  have : u = v := le_antisymm (tsub_eq_zero_iff_le.mp hz) hsub
  rw [this]

private lemma support_in_lex {L : Ideal (MvPolynomial (Fin n) K)} (hL : IsLexIdeal L)
    {p : MvPolynomial (Fin n) K} (hp : p ∈ L) {u : Fin n →₀ ℕ} (hu : u ∈ p.support) :
    monomial u (1 : K) ∈ L := by
  let S : Set (Fin n →₀ ℕ) := {v | monomial v (1 : K) ∈ L}
  have closed : ∀ v ∈ S, ∀ i, v + Finsupp.single i 1 ∈ S := by
    intro v hv i
    change monomial (v + Finsupp.single i 1) (1 : K) ∈ L
    simpa only [X, monomial_mul, mul_one] using L.mul_mem_right (X i) hv
  apply (mem_monomialIdeal_iff_support closed p).mp _ u hu
  obtain ⟨T, ht⟩ := hL.1
  have hsub : L ≤ Ideal.span ((fun v => monomial v (1 : K)) '' S) := by
    conv_lhs => rw [ht]
    apply Ideal.span_mono
    apply Set.image_mono
    intro v hv
    change monomial v (1 : K) ∈ L
    rw [ht]
    exact Ideal.subset_span ⟨v, hv, rfl⟩
  exact hsub hp


/-- To compare two sums with a fixed homogeneous ideal, test only the
monomials in the lex summand of the source. -/
private lemma slice_le {L P J : Ideal (MvPolynomial (Fin n) K)} (e : ℕ)
    (hL : IsLexIdeal L) (hP : letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
      P.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (h : ∀ u : Fin n →₀ ℕ, u.degree = e → monomial u (1 : K) ∈ L →
      monomial u (1 : K) ∈ J + P) :
    (L + P).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤
      (J + P).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e := by
  intro p hp
  refine ⟨?_, hp.2⟩
  change p ∈ J + P
  have hsum : p ∈ L ⊔ P := by rw [← Submodule.add_eq_sup]; exact hp.1
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsum
  have hcomp : homogeneousComponent e a ∈ J + P := by
    rw [(homogeneousComponent e a).as_sum]
    apply Ideal.sum_mem
    intro u hu
    have hn := MvPolynomial.mem_support_iff.mp hu
    rw [coeff_homogeneousComponent] at hn
    split at hn
    next hd =>
      have hu' := h u hd (support_in_lex hL ha (MvPolynomial.mem_support_iff.mpr hn))
      simpa only [C_mul_monomial, mul_one] using
        (J + P).mul_mem_left (C (coeff u (homogeneousComponent e a))) hu'
    next => exact (hn rfl).elim
  have hbp : homogeneousComponent e b ∈ J + P := by
    rw [Submodule.add_eq_sup]
    exact (le_sup_right : P ≤ J ⊔ P) (homogeneousComponent_mem_of_mem hP hb e)
  have eq := congrArg (homogeneousComponent e) hab
  rw [map_add, homogeneousComponent_eq_self ((mem_homogeneousSubmodule e p).mp hp.2)] at eq
  rw [← eq]
  exact (J + P).add_mem hcomp hbp

/-- The dimensions order the slices since lex segments of one degree
are nested, and adding the same subspace preserves comparability. -/
private lemma compare_slices {L J P : Ideal (MvPolynomial (Fin n) K)} (e : ℕ)
    (hL : IsLexIdeal L) (hJ : IsLexIdeal J)
    (hP : letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
      P.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (hd : hilbertFunction (L + P) e ≤ hilbertFunction (J + P) e) :
    (L + P).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤
      (J + P).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e := by
  have hfin : Module.Finite K (homogeneousSubmodule (Fin n) K e) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K e)
  have hleft : Module.Finite K
      ((L + P).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e : Submodule K _) :=
    Submodule.finiteDimensional_of_le inf_le_right
  by_cases hall : ∀ u : Fin n →₀ ℕ, u.degree = e → monomial u (1 : K) ∈ L →
      monomial u (1 : K) ∈ J
  · apply slice_le e hL hP
    intro u hu hm
    rw [Submodule.add_eq_sup]
    exact (le_sup_left : J ≤ J ⊔ P) (hall u hu hm)
  push Not at hall
  obtain ⟨u, hu, hmu, hnu⟩ := hall
  apply ge_of_eq
  apply Submodule.eq_of_le_of_finrank_le _ hd
  apply slice_le e hJ hP
  intro v hv hmv
  have hlt : toLex u < toLex v := by
    rcases lt_trichotomy (toLex u) (toLex v) with h | h | h
    · exact h
    · have : u = v := toLex.injective h
      exact (hnu (this.symm ▸ hmv)).elim
    · exact (hnu (hJ.2 u v (hu.trans hv.symm) h hmv)).elim
  rw [Submodule.add_eq_sup]
  exact (le_sup_left : L ≤ L ⊔ P) (hL.2 v u (hv.trans hu.symm) hlt hmu)

/-- Local one-step growth bounds suffice even if the witnesses at successive
degrees are unrelated. The common summand may be any homogeneous ideal. -/
theorem glue_slices (I P : Ideal (MvPolynomial (Fin n) K))
    (hP : letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
      P.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (h : ∀ e, ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction I e = hilbertFunction (L + P) e ∧
      hilbertFunction (L + P) (e + 1) ≤ hilbertFunction I (e + 1)) :
    ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + P) e := by
  classical
  choose A hA heq hg using h
  let S : Set (Fin n →₀ ℕ) := {u | ∀ v : Fin n →₀ ℕ, v.degree = u.degree →
    toLex u ≤ toLex v → monomial v (1 : K) ∈ A u.degree + P}
  have closed : ∀ u ∈ S, ∀ i, u + Finsupp.single i 1 ∈ S := by
    intro u hu i w hw hle
    rw [map_add, Finsupp.degree_single] at hw ⊢
    obtain ⟨v, k, hv, huv, hwv⟩ := lex_divisor i hw hle
    have hmul : monomial w (1 : K) ∈ A u.degree + P := by
      rw [hwv]
      simpa only [X, monomial_mul, mul_one] using
        (A u.degree + P).mul_mem_right (X k) (hu v hv huv)
    have hdim := (hg u.degree).trans_eq (heq (u.degree + 1))
    have hc := compare_slices _ (hA u.degree) (hA (u.degree + 1)) hP hdim
    exact (hc (x := monomial w (1 : K))
      ⟨hmul, (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial 1 hw)⟩).1
  let L := Ideal.span ((fun u => monomial u (1 : K)) '' S)
  have mem (u : Fin n →₀ ℕ) : monomial u (1 : K) ∈ L ↔ u ∈ S := by
    rw [show L = _ from rfl, mem_monomialIdeal_iff_support closed]
    simp [MvPolynomial.support_monomial]
  have lex : IsLexIdeal L := by
    refine ⟨⟨S, rfl⟩, ?_⟩
    intro u v hdeg hlt hv
    apply (mem u).mpr
    intro w hw hle
    rw [hdeg]
    exact (mem v).mp hv w (hw.trans hdeg) (hlt.le.trans hle)
  refine ⟨L, lex, fun e => ?_⟩
  rw [heq e]
  have eq : (A e + P).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e =
      (L + P).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e := by
    apply le_antisymm
    · apply slice_le e (hA e) hP
      intro u hu hmu
      rw [Submodule.add_eq_sup]
      apply (le_sup_left : L ≤ L ⊔ P)
      apply (mem u).mpr
      intro v hv hle
      rw [hu, Submodule.add_eq_sup]
      apply (le_sup_left : A e ≤ A e ⊔ P)
      rcases hle.eq_or_lt with he | hl
      · rwa [← toLex.injective he]
      · exact (hA e).2 v u hv hl hmu
    · apply slice_le e lex hP
      intro u hu hmu
      simpa only [hu] using (mem u).mp hmu u rfl le_rfl
  unfold hilbertFunction
  rw [eq]

end

/-- At a generator degree, add just the new forms to the subspace
before computing its growth. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] {c : ℕ} (hc : c ≤ n), 6 ≤ c →
    ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
      (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
      ∀ (f : Fin c → MvPolynomial (Fin n) K),
        (∀ i, (f i).IsHomogeneous (d i)) →
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
        ∀ e : ℕ, (∃ i, d i = e + 1) →
        ∀ V : Submodule K (MvPolynomial (Fin n) K), V ≤ homogeneousSubmodule (Fin n) K e →
          (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V →
          let J := Ideal.span (f '' {i | d i = e + 1} ∪ (V : Set (MvPolynomial (Fin n) K)))
          J ≠ ⊤ → ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
            hilbertFunction J e = hilbertFunction (L + purePowersIdeal hc d) e ∧
            hilbertFunction (L + purePowersIdeal hc d) (e + 1) ≤ hilbertFunction J (e + 1)

/-- Between generator degrees the bound involves only the growth of
the ideal generated by the subspace itself. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] {c : ℕ} (hc : c ≤ n), 6 ≤ c →
    ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
      (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
      ∀ (f : Fin c → MvPolynomial (Fin n) K),
        (∀ i, (f i).IsHomogeneous (d i)) →
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
        ∀ e : ℕ, (∀ i, d i ≠ e + 1) →
        ∀ V : Submodule K (MvPolynomial (Fin n) K), V ≤ homogeneousSubmodule (Fin n) K e →
          (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V →
          let J := Ideal.span (V : Set (MvPolynomial (Fin n) K))
          J ≠ ⊤ → ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
            hilbertFunction J e = hilbertFunction (L + purePowersIdeal hc d) e ∧
            hilbertFunction (L + purePowersIdeal hc d) (e + 1) ≤ hilbertFunction J (e + 1)

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1.H2 := by
  intro jump gap n K _ _
  let _ : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
  intro c hc h6 d hd h2 hslow I hproper _ _ f hdeg hinc hreg
  apply glue_slices I (purePowersIdeal hc d)
  · unfold purePowersIdeal
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    refine ⟨d i, (mem_homogeneousSubmodule (d i) _).mpr ?_⟩
    simpa [mul_one] using (isHomogeneous_X K (Fin.castLE hc i)).pow (d i)
  intro e
  let V := I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e
  let J := Ideal.span (f '' {i | d i = e + 1} ∪ (V : Set (MvPolynomial (Fin n) K)))
  have hf : Ideal.span (Set.range f) ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hinc)
  have contains : (Ideal.span (Set.range f)).restrictScalars K ⊓
      homogeneousSubmodule (Fin n) K e ≤ V := fun _ hp => ⟨hf hp.1, hp.2⟩
  have hsub : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro p (⟨i, _, rfl⟩ | hp)
    · exact hinc i
    · exact hp.1
  have hproperJ : J ≠ ⊤ := fun he => hproper (top_unique (he ▸ hsub))
  have hlocal : ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction J e = hilbertFunction (L + purePowersIdeal hc d) e ∧
      hilbertFunction (L + purePowersIdeal hc d) (e + 1) ≤ hilbertFunction J (e + 1) := by
    by_cases fresh : ∃ i, d i = e + 1
    · exact jump n K hc h6 d hd h2 hslow f hdeg hreg e fresh V inf_le_right contains hproperJ
    push Not at fresh
    have hnone : {i | d i = e + 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fresh
    have heq : J = Ideal.span (V : Set (MvPolynomial (Fin n) K)) := by
      simp only [J, hnone, Set.image_empty, Set.empty_union]
    rw [heq] at hproperJ ⊢
    exact gap n K hc h6 d hd h2 hslow f hdeg hreg e fresh V inf_le_right contains hproperJ
  obtain ⟨L, hL, he, hnext⟩ := hlocal
  refine ⟨L, hL, Eq.trans ?_ he, hnext.trans ?_⟩
  · have eq : I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e =
        J.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e := by
      apply le_antisymm
      · exact fun _ hp => ⟨Ideal.subset_span (Or.inr hp), hp.2⟩
      · exact fun _ hp => ⟨hsub hp.1, hp.2⟩
    unfold hilbertFunction
    rw [eq]
  · have hfin : Module.Finite K (homogeneousSubmodule (Fin n) K (e + 1)) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K (e + 1))
    have hpiece : Module.Finite K
        (I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e + 1) : Submodule K _) :=
      Submodule.finiteDimensional_of_le inf_le_right
    apply Submodule.finrank_mono
    exact fun _ hp => ⟨hsub hp.1, hp.2⟩

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1

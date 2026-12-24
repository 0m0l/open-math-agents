import OMAStatements.S_mo_371302

open OMA.S_mo_371302
open Module

theorem OMA.solution : type_of% @OMA.S_mo_371302.main := by
  classical
  intro K L _ _ _ _ hn
  letI : Finite K := Finite.of_injective _ (algebraMap K L).injective
  letI : Fintype K := Fintype.ofFinite K
  let n := finrank K L
  let p := n.minFac
  let m := n / p
  have hn' : 1 < n := hn
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hm : m ≤ n := Nat.div_le_self _ _
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hg : Function.Bijective (fun i : Fin n => g ^ i.val) :=
    FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  have hc : Nat.card (L ≃ₐ[K] L) = n := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hg)]
    simp
  letI : IsGalois K L := IsGalois.of_card_aut_eq_finrank K L hc
  let b := IsGalois.normalBasis K L
  have hb (s t : L ≃ₐ[K] L) : s (b t) = b (s * t) := by
    change s (IsGalois.normalBasis K L t) = IsGalois.normalBasis K L (s * t)
    rw [IsGalois.normalBasis_apply (e := t), IsGalois.normalBasis_apply (e := s * t)]
    rfl
  have hcoord (s t : L ≃ₐ[K] L) (x : L) :
      b.coord (s * t) (s x) = b.coord t x := by
    have h : (b.coord (s * t)).comp s.toLinearEquiv.toLinearMap = b.coord t := by
      apply b.ext
      intro u
      change b.coord (s * t) (s (b u)) = b.coord t (b u)
      rw [hb]
      simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, mul_left_cancel_iff]
    exact LinearMap.congr_fun h x
  let v : Fin (n - m) → L := fun i => b (g ^ (m + i.val))
  have hv : LinearIndependent K v := by
    let f : Fin (n - m) → L ≃ₐ[K] L := fun i => g ^ (m + i.val)
    have hf : Function.Injective f := by
      intro i j h
      have hh := hg.1 (a₁ := ⟨m + i.val, by omega⟩) (a₂ := ⟨m + j.val, by omega⟩) h
      apply Fin.ext
      have he := congr_arg Fin.val hh
      change m + i.val = m + j.val at he
      omega
    exact b.linearIndependent.comp f hf
  let V := Submodule.span K (Set.range v)
  refine ⟨⟨V, finrank_span_eq_card hv |>.trans (by rw [Fintype.card_fin]), ?_⟩, ?_⟩
  · intro x hx hx0
    by_contra ht
    let D := IntermediateField.adjoin K {x}
    let d := finrank K D
    let r := finrank D L
    have hmul : d * r = n := Module.finrank_mul_finrank K D L
    have hr : 2 ≤ r := by
      have hpos : 0 < r := Module.finrank_pos
      have hne : r ≠ 1 := fun h => ht (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
      omega
    have hpr : p ≤ r := Nat.minFac_le_of_dvd hr ⟨d, by rw [mul_comm]; exact hmul.symm⟩
    have hd : d ≤ m := by
      apply Nat.le_div_iff_mul_le hp.pos |>.2
      calc
        d * p ≤ d * r := Nat.mul_le_mul_left _ hpr
        _ = n := hmul
    have hdpos : 0 < d := Module.finrank_pos
    have hxfix : (g ^ d) x = x := by
      letI : Fintype D := Fintype.ofFinite D
      let y : D := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
      have hy := FiniteField.pow_card y
      have hcard : Fintype.card D = Fintype.card K ^ d := Module.card_eq_pow_finrank
      rw [hcard] at hy
      have hy' := congr_arg (fun z : D => (z : L)) hy
      simpa [g, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, y] using hy'
    have hzero (i : ℕ) (hi : i < m) : b.coord (g ^ i) x = 0 := by
      have hle : V ≤ LinearMap.ker (b.coord (g ^ i)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change v j ∈ LinearMap.ker (b.coord (g ^ i))
        rw [LinearMap.mem_ker]
        change b.coord (g ^ i) (b (g ^ (m + j.val))) = 0
        have hne : g ^ (m + j.val) ≠ g ^ i := by
          intro h
          have hh := hg.1 (a₁ := ⟨m + j.val, by omega⟩) (a₂ := ⟨i, by omega⟩) h
          have he := congr_arg Fin.val hh
          change m + j.val = i at he
          omega
        simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg hne]
      exact hle hx
    have hall (i : ℕ) : i < n → b.coord (g ^ i) x = 0 := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        by_cases him : i < m
        · exact hzero i him
        · have h := hcoord (g ^ d) (g ^ (i - d)) x
          rw [hxfix, ← pow_add, show d + (i - d) = i by omega] at h
          rw [h]
          exact ih (i - d) (by omega) (by omega)
    apply hx0
    apply (b.forall_coord_eq_zero_iff).mp
    intro s
    obtain ⟨i, rfl⟩ := hg.2 s
    exact hall i.val i.isLt
  · rintro k ⟨W, rfl, hW⟩
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := L ≃ₐ[K] L) p (hc.symm ▸ hpd)
    let E := IntermediateField.fixedField (Subgroup.zpowers s)
    have hE : finrank E L = p := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hs]
    have hdim : finrank K E = m := by
      have h := Module.finrank_mul_finrank K E L
      rw [hE] at h
      exact (Nat.div_eq_of_eq_mul_left hp.pos h.symm).symm
    have hne : E ≠ ⊤ := by
      intro h
      have : finrank E L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr h
      rw [hE] at this
      exact hp.ne_one this
    have hdis : Disjoint W E.toSubmodule := by
      rw [Submodule.disjoint_def]
      intro x hx hxE
      by_contra h0
      have had : IntermediateField.adjoin K {x} ≤ E :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxE)
      rw [hW x hx h0] at had
      exact hne (top_le_iff.mp had)
    have hh := Submodule.finrank_add_finrank_le_of_disjoint hdis
    change finrank K W + finrank K E ≤ n at hh
    rw [hdim] at hh
    change finrank K W ≤ n - m
    omega

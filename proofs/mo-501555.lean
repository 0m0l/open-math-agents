import OMAStatements.S_mo_501555
open Cardinal Ordinal Set

namespace OMA.Aux_mo501555
open OMA.S_mo_501555

lemma kappa_gt : (2 : Cardinal.{0}) ^ Cardinal.aleph0 < cSucc := by
  unfold cSucc; exact Order.lt_succ _

lemma kappa_inf : Cardinal.aleph0 ≤ cSucc := by
  have : Cardinal.aleph0 < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := Cardinal.cantor _
  exact (this.trans kappa_gt).le

lemma noAD (γ : Ordinal.{0}) (hγ : γ ≠ 0) (hc : γ.cof ≤ Cardinal.aleph0)
    (hlt : γ < cSucc.ord) : ¬ HasAlmostDisjointCofinal γ := by
  rintro ⟨X, hX1, hX2⟩
  have hcof : Order.cof (Set.Iio γ) ≤ Cardinal.aleph0 := by
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof]
    exact Cardinal.lift_le_aleph0.mpr hc
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq (Set.Iio γ)
  have hcount : s.Countable := (Cardinal.le_aleph0_iff_set_countable).mp (hsc ▸ hcof)
  have hpos : (0 : Ordinal) < γ := pos_iff_ne_zero.mpr hγ
  obtain ⟨b, hb, -⟩ := hs (⟨0, hpos⟩ : Set.Iio γ)
  obtain ⟨f, hf⟩ := hcount.exists_eq_range ⟨b, hb⟩
  have hfc : ∀ a : Set.Iio γ, ∃ n, a ≤ f n := by
    intro a
    obtain ⟨c, hc, hac⟩ := hs a
    rw [hf] at hc
    obtain ⟨n, rfl⟩ := hc
    exact ⟨n, hac⟩
  have key : ∀ i : Set.Iio cSucc.ord, ∀ n : ℕ, ∃ y : Set.Iio γ, y.1 ∈ X i.1 ∧ (f n).1 ≤ y.1 := by
    intro i n
    obtain ⟨hsub, hcf⟩ := hX1 i.1 i.2
    obtain ⟨x, hx, hle⟩ := hcf (f n).1 (f n).2
    exact ⟨⟨x, hsub hx⟩, hx, hle⟩
  choose g hg1 hg2 using key
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have h1 := Cardinal.mk_le_of_injective hinj
    have hcard : γ.card ≤ 2 ^ Cardinal.aleph0 := by
      have := Cardinal.lt_ord.mp hlt
      exact Order.lt_succ_iff.mp this
    have h2 : Cardinal.lift.{1, 0} γ.card ≤ Cardinal.lift.{1, 0} (2 ^ Cardinal.aleph0) :=
      Cardinal.lift_le.mpr hcard
    have h3 : #(ℕ → Set.Iio γ) ≤ Cardinal.lift.{1, 0} (2 ^ Cardinal.aleph0) := by
      rw [Cardinal.mk_arrow]
      simp only [Cardinal.mk_Iio_ordinal, Cardinal.lift_id',
        Cardinal.mk_nat, Cardinal.lift_aleph0]
      calc (Cardinal.lift.{1, 0} γ.card) ^ Cardinal.aleph0
          ≤ (Cardinal.lift.{1, 0} (2 ^ Cardinal.aleph0)) ^ Cardinal.aleph0 :=
            Cardinal.power_le_power_right h2
        _ = Cardinal.lift.{1, 0} (2 ^ Cardinal.aleph0) := by
            rw [← Cardinal.lift_aleph0.{1,0}, ← Cardinal.lift_power, ← Cardinal.power_mul,
              Cardinal.aleph0_mul_aleph0]
    have h4 : Cardinal.lift.{1, 0} cSucc ≤ Cardinal.lift.{1, 0} (2 ^ Cardinal.aleph0) := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord] at h1
      exact h1.trans h3
    exact absurd (Cardinal.lift_le.mp h4) (not_le.mpr kappa_gt)
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  have main : ∀ i j : Set.Iio cSucc.ord, i.1 < j.1 → g i = g j → False := by
    intro i j hlt' heq
    obtain ⟨δ, hδ, hδ'⟩ := hX2 i.1 j.1 hlt' j.2
    obtain ⟨n, hn⟩ := hfc ⟨δ, hδ⟩
    have e1 := hg1 i n
    have e2 := hg1 j n
    rw [← heq] at e2
    have := hδ' _ ⟨e1, e2⟩
    have h5 := hg2 i n
    have h6 : δ ≤ (f n).1 := hn
    exact absurd (this.trans_le (h6.trans h5)) (lt_irrefl _)
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact main i j h hij
  · exact hne (Subtype.ext h)
  · exact main j i h hij.symm


lemma exists_ad : HasAlmostDisjointCofinal cSucc.ord := by
  set S := Set.Iio cSucc.ord with hS
  have hSc : #S = Cardinal.lift.{1, 0} cSucc := by
    rw [hS, Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
  have hinf : Cardinal.aleph0 ≤ Cardinal.lift.{1, 0} cSucc := by
    rw [← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.mpr kappa_inf
  have hmul : #(S × S) = #S := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hSc]
    exact Cardinal.mul_eq_self hinf
  obtain ⟨e⟩ := Cardinal.eq.mp hmul
  refine ⟨fun i => if h : i < cSucc.ord then {x | ∃ ξ : S, x = (e (⟨i, h⟩, ξ)).1} else ∅, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    refine ⟨?_, ?_⟩
    · rintro x ⟨ξ, rfl⟩
      exact (e (⟨i, hi⟩, ξ)).2
    · intro β hβ
      by_contra hcon
      push Not at hcon
      let F : S → Set.Iio β := fun ξ => ⟨(e (⟨i, hi⟩, ξ)).1, hcon _ ⟨ξ, rfl⟩⟩
      have hF : Function.Injective F := by
        intro a b hab
        have hab' : (F a).1 = (F b).1 := congrArg Subtype.val hab
        have : (e (⟨i, hi⟩, a)) = e (⟨i, hi⟩, b) := Subtype.ext hab'
        have := e.injective this
        simpa using this
      have := Cardinal.mk_le_of_injective hF
      rw [hSc, Cardinal.mk_Iio_ordinal] at this
      have h2 := Cardinal.lift_le.mp this
      have h3 := Cardinal.lt_ord.mp hβ
      exact absurd h2 (not_le.mpr h3)
  · intro i j hij hj
    refine ⟨0, ?_, ?_⟩
    · exact lt_of_le_of_lt (by simp : (0 : Ordinal.{0}) ≤ i) (hij.trans hj)
    · rintro x ⟨hx1, hx2⟩
      exfalso
      have hi : i < cSucc.ord := hij.trans hj
      simp only [hi, hj, dite_true] at hx1 hx2
      obtain ⟨a, rfl⟩ := hx1
      obtain ⟨b, hb⟩ := hx2
      have := e.injective (Subtype.ext hb.symm)
      have h7 := congrArg (fun p => p.1.1) this
      simp at h7
      exact hij.ne h7.symm

end OMA.Aux_mo501555

theorem OMA.solution : type_of% @OMA.S_mo_501555.main := by
  open OMA.S_mo_501555 OMA.Aux_mo501555 in
  have hlimit : Order.IsSuccLimit cSucc.ord := Cardinal.isSuccLimit_ord kappa_inf
  have hne : {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ HasAlmostDisjointCofinal γ}.Nonempty :=
    ⟨_, hlimit, exists_ad⟩
  have hleast := (⟨csInf_mem hne, fun x hx => csInf_le' hx⟩ :
    IsLeast {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ HasAlmostDisjointCofinal γ}
      (sInf {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ HasAlmostDisjointCofinal γ}))
  refine ⟨_, hleast, ?_⟩
  set α := sInf {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ HasAlmostDisjointCofinal γ} with hα
  have hle : α ≤ cSucc.ord := hleast.2 ⟨hlimit, exists_ad⟩
  obtain ⟨hαl, hαa⟩ := hleast.1
  by_contra hcon
  push Not at hcon
  have hα0 : α ≠ 0 := hαl.ne_bot
  rcases hle.lt_or_eq with h | h
  · exact noAD α hα0 (by simpa using hcon) h hαa
  · have h0 : Cardinal.aleph0 < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := Cardinal.cantor _
    have hreg : Cardinal.IsRegular cSucc := Cardinal.isRegular_succ h0.le
    have hc : α.cof = cSucc := by rw [h]; exact hreg.cof_ord
    rw [hc] at hcon
    exact absurd (h0.trans kappa_gt) (not_lt.mpr hcon)

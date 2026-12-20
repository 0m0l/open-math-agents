import OMAStatements.S_mo_233632
import Mathlib

private lemma idx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0) : (LinearMap.range (Matrix.toLin' A)).toAddSubgroup.index = A.det.natAbs := by
  classical
  let b := Pi.basisFun ℤ (Fin n)
  have hi : Function.Injective A.mulVec := by
    rw [Matrix.mulVec_injective_iff]
    exact Matrix.linearIndependent_cols_of_det_ne_zero h
  let e := LinearEquiv.ofInjective (Matrix.toLin' A) hi
  rw [AddSubgroup.index_eq_natAbs_det b _ (b.map e), Module.Basis.det_apply]
  congr 2
  ext i j
  change A.mulVec (b j) i = A i j
  simp [b, Pi.basisFun_apply, Matrix.col]

theorem OMA.solution : type_of% @OMA.S_mo_233632.main := by
  classical
  intro n A T h
  let N := (LinearMap.range (Matrix.toLin' A)).toAddSubgroup
  let Q := (Fin n → ℤ) ⧸ N
  have hc : Nat.card Q = A.det.natAbs := idx A h
  letI : Finite Q := Nat.finite_of_card_ne_zero (hc ▸ Int.natAbs_ne_zero.mpr h)
  letI := Fintype.ofFinite Q
  let f : T → Q := fun x => (x.val : Q)
  have he (x y : Fin n → ℤ) : (x : Q) = (y : Q) ↔ x-y ∈ N := QuotientAddGroup.eq_iff_sub_mem
  have hi : Function.Injective f ↔ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u-v ∉ Set.range A.mulVec := by
    constructor
    · intro hf u hu v hv hn hm
      apply hn
      exact congrArg Subtype.val (hf (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) ((he u v).2 hm))
    · intro H x y hh
      apply Subtype.ext
      by_contra hn
      exact H _ x.property _ y.property hn ((he _ _).1 hh)
  have hb := Fintype.bijective_iff_injective_and_card f
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, hc] at hb
  constructor
  · rintro ⟨hd, hs⟩
    have hin : Function.Injective f := hi.mpr (by
      intro u hu v hv hn hm
      exact hd 0 N.zero_mem (u-v) hm (Ne.symm (sub_ne_zero.mpr hn)) u hu v hv (by abel))
    have sur : Function.Surjective f := by
      intro q
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective N q
      obtain ⟨u,hu,l,hl,rfl⟩ := hs z
      exact ⟨⟨u,hu⟩,(he _ _).2 (by simpa using N.neg_mem hl)⟩
    exact ⟨(hb.mp ⟨hin,sur⟩).2,hi.mp hin⟩
  · rintro ⟨hc',hd⟩
    obtain ⟨hin,hs⟩ := hb.mpr ⟨hi.mpr hd,hc'⟩
    constructor
    · intro a ha b hb' hn u hu v hv eq
      have hx : u-v = b-a := by rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using eq
      have huv : u = v := by by_contra hh; exact hd _ hu _ hv hh (hx ▸ N.sub_mem hb' ha)
      exact hn (add_left_cancel (huv ▸ eq))
    · intro z
      obtain ⟨u,hu⟩ := hs (z : Q)
      exact ⟨u,u.property,z-u,(he _ _).1 hu.symm,by abel⟩

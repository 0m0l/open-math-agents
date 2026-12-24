import OMAReductions.R_mo_161149_R1
import Mathlib

open OMA.S_mo_161149 in
theorem OMA.solution : OMA.R_mo_161149_R1.H1 := by
  intro k U hU hk
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hku, hIu⟩ := isOpen_pi_iff.mp hW k.1 hk
  let H : AddSubgroup V := ⨅ ι ∈ I, ι.toAddSubgroup
  let Φ : V →+ (Π ι : ↥I, V ⧸ ι.1.toAddSubgroup) :=
    { toFun := fun x ι => QuotientAddGroup.mk x
      map_zero' := by ext ι; rfl
      map_add' := fun x y => by ext ι; rfl }
  have hH_le : H ≤ AddMonoidHom.ker Φ := by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    ext ι
    have hxι : x ∈ ι.1.toAddSubgroup :=
      (AddSubgroup.mem_iInf.mp ((AddSubgroup.mem_iInf.mp hx) ι.1)) ι.2
    exact (QuotientAddGroup.eq_zero_iff x).mpr hxι
  have : ∀ ι : ↥I, Finite (V ⧸ ι.1.toAddSubgroup) := fun ι => by
    have := ι.1.isFiniteIndex'
    exact AddSubgroup.finite_quotient_of_finiteIndex
  have : Finite (V ⧸ H) :=
    Finite.of_injective (QuotientAddGroup.lift H Φ hH_le) (by
      intro a b hab
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H b
      simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk] at hab
      have hmem : x - y ∈ H := by
        rw [AddSubgroup.mem_iInf]
        intro ι
        rw [AddSubgroup.mem_iInf]
        intro hι
        have hιeq := congrFun hab ⟨ι, hι⟩
        change QuotientAddGroup.mk x = QuotientAddGroup.mk y at hιeq
        exact (QuotientAddGroup.eq_zero_iff (x - y)).mp (by
          change QuotientAddGroup.mk' ι.toAddSubgroup (x - y) = 0
          rw [map_sub, sub_eq_zero]
          exact hιeq)
      have h0 : QuotientAddGroup.mk' H (x - y) = 0 :=
        (QuotientAddGroup.eq_zero_iff (x - y)).mpr hmem
      simpa [map_sub, sub_eq_zero] using h0)
  let N : FiniteIndexNormalAddSubgroup V :=
    { toAddSubgroup := H
      isNormal' := inferInstance
      isFiniteIndex' := ⟨AddSubgroup.index_ne_zero_of_finite⟩ }
  refine ⟨N, fun t ht => ?_⟩
  apply hIu
  intro ι hι
  have hle : N ≤ ι := biInf_le (fun κ : FiniteIndexNormalAddSubgroup V => κ.toAddSubgroup) hι
  have htι : t.1 ι = k.1 ι := by
    rw [← t.2 hle, ← k.2 hle]
    exact congrArg (qmap hle) ht
  rw [htι]
  exact (hku ι hι).2

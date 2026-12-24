-- Credit: @longvvy
import OMAReductions.R_arxiv_2608_27718_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2608_27718_R1.H2 := by
  classical
  intro n S hcov
  unfold OMA.S_arxiv_2608_27718.zeroFreeCount
  let rep (K : {K : ConjClasses (Equiv.Perm (Fin n)) // OMA.S_arxiv_2608_27718.ZeroFree K}) :
      Equiv.Perm (Fin n) := (ConjClasses.exists_rep K.1).choose
  have hrep : ∀ K, ConjClasses.mk (rep K) = K.1 :=
    fun K => (ConjClasses.exists_rep K.1).choose_spec
  let f : {K : ConjClasses (Equiv.Perm (Fin n)) // OMA.S_arxiv_2608_27718.ZeroFree K} → S :=
    fun K => ⟨((rep K).cycleType.count 2, (rep K).cycleType.count 3),
      (hcov (rep K) ((hrep K).symm ▸ K.2)).2⟩
  have hfinj : Function.Injective f := by
    intro K₁ K₂ heq
    have hpair : ((rep K₁).cycleType.count 2, (rep K₁).cycleType.count 3) =
        ((rep K₂).cycleType.count 2, (rep K₂).cycleType.count 3) :=
      congr_arg Subtype.val heq
    have hc2 : (rep K₁).cycleType.count 2 = (rep K₂).cycleType.count 2 := (Prod.ext_iff.mp hpair).1
    have hc3 : (rep K₁).cycleType.count 3 = (rep K₂).cycleType.count 3 := (Prod.ext_iff.mp hpair).2
    have hm1 : ∀ m ∈ (rep K₁).cycleType, m = 2 ∨ m = 3 := (hcov (rep K₁) ((hrep K₁).symm ▸ K₁.2)).1
    have hm2 : ∀ m ∈ (rep K₂).cycleType, m = 2 ∨ m = 3 := (hcov (rep K₂) ((hrep K₂).symm ▸ K₂.2)).1
    have hct : (rep K₁).cycleType = (rep K₂).cycleType := by
      ext m
      by_cases h2 : m = 2
      · subst h2; exact hc2
      · by_cases h3 : m = 3
        · subst h3; exact hc3
        · have hz1 : (rep K₁).cycleType.count m = 0 :=
            Multiset.count_eq_zero.mpr fun hm => by rcases hm1 m hm with rfl | rfl <;> contradiction
          have hz2 : (rep K₂).cycleType.count m = 0 :=
            Multiset.count_eq_zero.mpr fun hm => by rcases hm2 m hm with rfl | rfl <;> contradiction
          exact hz1.trans hz2.symm
    have his : ConjClasses.mk (rep K₁) = ConjClasses.mk (rep K₂) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
    exact Subtype.ext ((hrep K₁).symm.trans (his.trans (hrep K₂)))
  calc Nat.card {K : ConjClasses (Equiv.Perm (Fin n)) // OMA.S_arxiv_2608_27718.ZeroFree K}
      ≤ Nat.card S := Nat.card_le_card_of_injective f hfinj
    _ = S.card := by simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

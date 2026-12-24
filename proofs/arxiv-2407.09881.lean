import OMAStatements.S_arxiv_2407_09881
import Mathlib
-- Credit: @pankajarm

/-- The hom (m, n) ↦ a^m b^n for commuting a and b. -/
def OMA.S_arxiv_2407_09881.pairHom {H : Type} [Group H] (a b : H) (hab : Commute a b) :
    Multiplicative (ℤ × ℤ) →* H where
  toFun x := a ^ (Multiplicative.toAdd x).1 * b ^ (Multiplicative.toAdd x).2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    have h : Commute (b ^ (Multiplicative.toAdd x).2) (a ^ (Multiplicative.toAdd y).1) :=
      (hab.zpow_zpow _ _).symm
    calc a ^ (Multiplicative.toAdd x).1 * a ^ (Multiplicative.toAdd y).1 *
          (b ^ (Multiplicative.toAdd x).2 * b ^ (Multiplicative.toAdd y).2)
        = a ^ (Multiplicative.toAdd x).1 * (b ^ (Multiplicative.toAdd x).2 *
            a ^ (Multiplicative.toAdd y).1) * b ^ (Multiplicative.toAdd y).2 := by
          rw [h.eq]; group
      _ = _ := by group

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881.main := by
  intro G H _ _ _ φ χ μ lon hc hμ hl hne
  set a := φ μ
  set b := φ lon
  have hab : Commute a b := hc.map φ
  let ψ := OMA.S_arxiv_2407_09881.pairHom a b hab
  have hψ : ∀ x, ψ x = a ^ (Multiplicative.toAdd x).1 * b ^ (Multiplicative.toAdd x).2 :=
    fun _ => rfl
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rw [hψ] at hx
    have hm : (Multiplicative.toAdd x).1 = 0 := by
      have h1 := congrArg χ hx
      rw [map_mul, map_zpow, map_zpow, hl, one_zpow, mul_one, map_one] at h1
      exact (IsMulTorsionFree.zpow_eq_one_iff_right hμ).1 h1
    have hn : (Multiplicative.toAdd x).2 = 0 := by
      rw [hm, zpow_zero, one_mul] at hx
      exact (IsMulTorsionFree.zpow_eq_one_iff_right hne).1 hx
    have : Multiplicative.toAdd x = 0 := Prod.ext hm hn
    simpa using congrArg Multiplicative.ofAdd this
  have hrange : ψ.range = (Subgroup.closure {μ, lon}).map φ := by
    rw [MonoidHom.map_closure, Set.image_pair]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hψ]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [a, b])) _)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [a, b])) _)
    · rw [Subgroup.closure_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨Multiplicative.ofAdd (1, 0), by simp [hψ, a, b]⟩
      · exact ⟨Multiplicative.ofAdd (0, 1), by simp [hψ, a, b]⟩
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)⟩

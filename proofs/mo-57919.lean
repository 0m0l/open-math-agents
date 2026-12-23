import OMAStatements.S_mo_57919
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OMA.S_mo_57919.Proof

private lemma end_prod_decomp {E₁ E₂ : Type} [AddCommGroup E₁] [AddCommGroup E₂]
    (hEnd₁ : ∀ φ : E₁ →+ E₁, ∃ m : ℤ, ∀ x, φ x = m • x)
    (hEnd₂ : ∀ φ : E₂ →+ E₂, ∃ m : ℤ, ∀ x, φ x = m • x)
    (hHom₁₂ : ∀ φ : E₁ →+ E₂, ∀ x, φ x = 0)
    (hHom₂₁ : ∀ φ : E₂ →+ E₁, ∀ x, φ x = 0)
    (ψ : (E₁ × E₂) →+ (E₁ × E₂)) :
    ∃ m₁ m₂ : ℤ, ∀ x : E₁, ∀ y : E₂, ψ (x, y) = (m₁ • x, m₂ • y) := by
  let φ₁₁ := (AddMonoidHom.fst E₁ E₂).comp (ψ.comp (AddMonoidHom.inl E₁ E₂))
  let φ₁₂ := (AddMonoidHom.snd E₁ E₂).comp (ψ.comp (AddMonoidHom.inl E₁ E₂))
  let φ₂₁ := (AddMonoidHom.fst E₁ E₂).comp (ψ.comp (AddMonoidHom.inr E₁ E₂))
  let φ₂₂ := (AddMonoidHom.snd E₁ E₂).comp (ψ.comp (AddMonoidHom.inr E₁ E₂))
  obtain ⟨m₁, hm₁⟩ := hEnd₁ φ₁₁
  obtain ⟨m₂, hm₂⟩ := hEnd₂ φ₂₂
  refine ⟨m₁, m₂, fun x y => ?_⟩
  have hxy : (x, y) = (x, (0 : E₂)) + ((0 : E₁), y) := by ext <;> simp
  rw [hxy, ψ.map_add]
  apply Prod.ext
  · simp only [Prod.fst_add]
    have hx : (ψ (x, (0 : E₂))).1 = m₁ • x := hm₁ x
    have hy : (ψ ((0 : E₁), y)).1 = 0 := hHom₂₁ φ₂₁ y
    rw [hx, hy, add_zero]
  · simp only [Prod.snd_add]
    have hx : (ψ (x, (0 : E₂))).2 = 0 := hHom₁₂ φ₁₂ x
    have hy : (ψ ((0 : E₁), y)).2 = m₂ • y := hm₂ y
    rw [hx, hy, zero_add]

private lemma zsmul_inv_eq_pm_one {E : Type} [AddCommGroup E]
    (hfaith : ∀ m : ℤ, (∀ x : E, m • x = 0) → m = 0)
    (m n : ℤ) (h : ∀ x : E, n • (m • x) = x) :
    m = 1 ∨ m = -1 := by
  have hzero : ∀ x : E, (n * m - 1) • x = 0 := by
    intro x
    simp [sub_zsmul, mul_zsmul, h x]
  have hmul : n * m = 1 := sub_eq_zero.mp (hfaith _ hzero)
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul).imp And.right And.right

end OMA.S_mo_57919.Proof

open OMA.S_mo_57919

theorem OMA.solution : type_of% @OMA.S_mo_57919.main := by
  intro E₁ E₂ _ _ P₁ P₂ hord₁ hord₂ hEnd₁ hEnd₂ hfaith₁ hfaith₂ hHom₁₂ hHom₂₁
  constructor
  · let g : (E₁ × E₂) →+ (E₁ × E₂) :=
      { toFun := fun p => (p.1, (2 : ℤ) • p.2)
        map_zero' := by ext <;> simp [two_zsmul]
        map_add' := fun p q => by
          apply Prod.ext
          · rfl
          · exact zsmul_add p.2 q.2 (2 : ℤ) }
    have hg_mem : kerP P₁ P₂ ≤ (kerP' P₁ P₂).comap g := by
      rintro p ⟨k, rfl⟩
      refine ⟨k, Prod.ext rfl ?_⟩
      change (2 : ℤ) • -(k • P₂) = -(k • ((2 : ℤ) • P₂))
      rw [zsmul_neg, ← mul_zsmul, mul_comm (2 : ℤ) k, mul_zsmul]
    refine ⟨QuotientAddGroup.map (kerP P₁ P₂) (kerP' P₁ P₂) g hg_mem, ?_, ?_⟩
    · intro x
      change QuotientAddGroup.mk (g (x, (0 : E₂))) = QuotientAddGroup.mk (x, (0 : E₂))
      simp [g, two_zsmul]
    · intro x y
      rfl
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨m₁, m₂, hm⟩ :=
      OMA.S_mo_57919.Proof.end_prod_decomp hEnd₁ hEnd₂ hHom₁₂ hHom₂₁ Φ.toAddMonoidHom
    obtain ⟨n₁, n₂, hn⟩ :=
      OMA.S_mo_57919.Proof.end_prod_decomp hEnd₁ hEnd₂ hHom₁₂ hHom₂₁ Φ.symm.toAddMonoidHom
    have hcomp (x : E₁) (y : E₂) : (n₁ • (m₁ • x), n₂ • (m₂ • y)) = (x, y) := by
      have h := Φ.symm_apply_apply (x, y)
      change Φ.symm.toAddMonoidHom (Φ.toAddMonoidHom (x, y)) = (x, y) at h
      rwa [hm, hn] at h
    have hm₁_pm := OMA.S_mo_57919.Proof.zsmul_inv_eq_pm_one hfaith₁ m₁ n₁
      (fun x => congrArg Prod.fst (hcomp x 0))
    have hm₂_pm := OMA.S_mo_57919.Proof.zsmul_inv_eq_pm_one hfaith₂ m₂ n₂
      (fun y => congrArg Prod.snd (hcomp 0 y))
    have hp_mem : (P₁, -P₂) ∈ kerP P₁ P₂ := ⟨1, by simp⟩
    obtain ⟨k, hk⟩ := hΦ (P₁, -P₂) hp_mem
    have hΦ_val : Φ (P₁, -P₂) = (m₁ • P₁, -(m₂ • P₂)) := by
      change Φ.toAddMonoidHom (P₁, -P₂) = _
      simpa only [zsmul_neg] using hm P₁ (-P₂)
    rw [hΦ_val] at hk
    have hk₁ : k • P₁ = m₁ • P₁ := congrArg Prod.fst hk.symm
    have hk₂ : k • ((2 : ℤ) • P₂) = m₂ • P₂ := neg_inj.mp (congrArg Prod.snd hk.symm)
    have hdvd₁ : (5 : ℤ) ∣ (k - m₁) := by
      apply (hord₁ _).mp
      simp [sub_zsmul, hk₁]
    have hdvd₂ : (5 : ℤ) ∣ (k * 2 - m₂) := by
      apply (hord₂ _).mp
      simp [sub_zsmul, mul_zsmul, hk₂]
    have hdvd := dvd_sub (dvd_mul_of_dvd_right hdvd₁ 2) hdvd₂
    have heq : 2 * (k - m₁) - (k * 2 - m₂) = m₂ - 2 * m₁ := by omega
    rw [heq] at hdvd
    rcases hm₁_pm with rfl | rfl <;> rcases hm₂_pm with rfl | rfl <;> omega

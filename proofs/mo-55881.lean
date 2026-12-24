import OMAStatements.S_mo_55881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_55881.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Dieudonné ring W[F, V] power and semilinear commutation laws
    intro R _ F V p σ hFV hVF hFa haV
    have hFp : F * p = p * F := by rw [← hVF, ← mul_assoc, hFV, hVF]
    have hVp : V * p = p * V := by rw [← hFV, ← mul_assoc, hVF, hFV]
    have hFpn : ∀ n : ℕ, F * p ^ n = p ^ n * F := fun n ↦ (Commute.pow_right hFp n).eq
    have hVpn : ∀ n : ℕ, V * p ^ n = p ^ n * V := fun n ↦ (Commute.pow_right hVp n).eq
    refine ⟨?_, ?_, ?_⟩
    · intro n; induction n with
      | zero => simp
      | succ n ih =>
        constructor
        · calc F ^ (n + 1) * V ^ (n + 1)
              = F * (F ^ n * V ^ n) * V := by rw [pow_succ', pow_succ]; simp only [mul_assoc]
            _ = F * p ^ n * V := by rw [ih.1]
            _ = p ^ n * (F * V) := by rw [hFpn n, mul_assoc]
            _ = p ^ (n + 1) := by rw [hFV, ← pow_succ]
        · calc V ^ (n + 1) * F ^ (n + 1)
              = V * (V ^ n * F ^ n) * F := by rw [pow_succ', pow_succ]; simp only [mul_assoc]
            _ = V * p ^ n * F := by rw [ih.2]
            _ = p ^ n * (V * F) := by rw [hVpn n, mul_assoc]
            _ = p ^ (n + 1) := by rw [hVF, ← pow_succ]
    · intro n; induction n with
      | zero => intro a; simp
      | succ n ih =>
        intro a
        calc F ^ (n + 1) * a = F * (F ^ n * a) := by rw [pow_succ', mul_assoc]
          _ = F * (σ^[n] a * F ^ n) := by rw [ih a]
          _ = (F * σ^[n] a) * F ^ n := by rw [← mul_assoc]
          _ = σ (σ^[n] a) * (F * F ^ n) := by rw [hFa, mul_assoc]
          _ = σ^[n + 1] a * F ^ (n + 1) := by rw [← Function.iterate_succ_apply' σ n a, ← pow_succ']
    · intro n; induction n with
      | zero => intro a; simp
      | succ n ih =>
        intro a
        calc σ^[n + 1] a * V ^ (n + 1)
            = σ (σ^[n] a) * V * V ^ n := by rw [Function.iterate_succ_apply' σ n a, pow_succ', ← mul_assoc]
          _ = V * (σ^[n] a * V ^ n) := by rw [haV, mul_assoc]
          _ = V * (V ^ n * a) := by rw [ih a]
          _ = V ^ (n + 1) * a := by rw [← mul_assoc, ← pow_succ']
  · -- 2. Dieudonné module injectivity, Hodge filtration, and Perrin-Riou logarithm submodule
    intro M _ p F V hFV hVF
    refine ⟨fun x ↦ ⟨⟨V x, hFV x⟩, ⟨F x, hVF x⟩⟩, fun htf ↦ ?_, fun L ↦ ?_⟩
    · have hFinj : Function.Injective F := by
        intro x y hxy
        have h0 : p • (x - y) = 0 := by rw [← hVF (x - y), map_sub, hxy, sub_self, map_zero]
        exact sub_eq_zero.mp (htf _ h0)
      have hVinj : Function.Injective V := by
        intro x y hxy
        have h0 : p • (x - y) = 0 := by rw [← hFV (x - y), map_sub, hxy, sub_self, map_zero]
        exact sub_eq_zero.mp (htf _ h0)
      refine ⟨hFinj, hVinj, fun x ↦ ?_⟩
      constructor
      · rintro ⟨y, hy⟩
        have hFx : F x = F (V y) := by rw [hFV y]; exact hy.symm
        exact ⟨y, (hFinj hFx).symm⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, (hFV y).symm⟩
    · ext z
      simp only [AddSubgroup.mem_map, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (hFV y).symm⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨V y, ⟨y, hy, rfl⟩, hFV y⟩
  · -- 3. Unique factorization through M ⧸ L
    intro M C _ _ L θ
    constructor
    · rintro ⟨θ', hθ', _⟩ x hx
      rw [AddMonoidHom.mem_ker, ← hθ', AddMonoidHom.comp_apply]
      have h0 : QuotientAddGroup.mk' L x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
      rw [h0, map_zero]
    · intro hle
      refine ⟨QuotientAddGroup.lift L θ hle, by ext x; rfl, fun θ' hθ' ↦ ?_⟩
      apply AddMonoidHom.ext; intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L q
      change θ' (QuotientAddGroup.mk' L x) = θ x
      rw [← hθ']; rfl
  · -- 4. Cartier duality index identity: [K : H] = p^(h - d)
    intro G _ H K p h d hp hdh hHK hH hK
    have hmul : H.relIndex K * K.index = H.index :=
      AddSubgroup.relIndex_mul_index hHK
    rw [hH, hK] at hmul
    have hpow : p ^ (h - d) * p ^ d = p ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hdh]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos d) (hmul.trans hpow.symm)

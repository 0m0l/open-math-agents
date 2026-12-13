import OMAStatements.S_mo_375627

open OMA.S_mo_375627

namespace OMA.P_mo_375627

def J (n : ℕ) : Ideal (ℕ → ℚ) where
  carrier := {g | ∀ k, k < n → g k = 0}
  add_mem' := by
    intro a b ha hb k hk
    show a k + b k = 0
    rw [ha k hk, hb k hk, add_zero]
  zero_mem' := by
    intro k _
    rfl
  smul_mem' := by
    intro c x hx k hk
    show c k * x k = 0
    rw [hx k hk, mul_zero]

theorem notArt : ¬ IsArtinianRing (ℕ → ℚ) := by
  intro h
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := ℕ → ℚ) (M := ℕ → ℚ)
    ⟨fun n => OrderDual.toDual (J n), by
      intro a b hab
      show J b ≤ J a
      intro g hg
      show ∀ k, k < a → g k = 0
      intro k hk
      exact hg k (lt_of_lt_of_le hk hab)⟩
  have h1 := hn (n + 1) (Nat.le_succ n)
  have h2 : J n = J (n + 1) := h1
  have h3 : (Pi.single n 1 : ℕ → ℚ) ∈ J n := by
    show ∀ k, k < n → (Pi.single n 1 : ℕ → ℚ) k = 0
    intro k hk
    exact Pi.single_eq_of_ne (Nat.ne_of_lt hk) 1
  rw [h2] at h3
  have h4 : (Pi.single n 1 : ℕ → ℚ) n = 0 := h3 n (Nat.lt_succ_self n)
  rw [Pi.single_eq_same] at h4
  exact one_ne_zero h4

theorem idem (I : Ideal (ℕ → ℚ)) : IsIdempotentElem I := by
  show I * I = I
  refine le_antisymm Ideal.mul_le_right ?_
  intro x hx
  have h : x * x * (fun k => (x k)⁻¹) = x := by
    funext k
    show x k * x k * (x k)⁻¹ = x k
    by_cases hk : x k = 0
    · simp [hk]
    · rw [mul_assoc, mul_inv_cancel₀ hk, mul_one]
  have h' : x * x * (fun k => (x k)⁻¹) ∈ I * I :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hx hx)
  rw [h] at h'
  exact h'

theorem proj (I : Ideal (ℕ → ℚ)) (hI : I.FG) (M : Type) [AddCommGroup M] [Module (ℕ → ℚ) M]
    [Module.Projective (ℕ → ℚ) M] : Module.Projective (ℕ → ℚ) (AdicCompletion I M) := by
  obtain ⟨e, he, hIe⟩ := (Ideal.isIdempotentElem_iff_of_fg I hI).mp (idem I)
  have heI : e ∈ I := by
    rw [hIe]
    exact Submodule.mem_span_singleton_self e
  have hepow : ∀ n, e ∈ I ^ n := by
    intro n
    have h0 : e ^ (n + 1) ∈ I ^ (n + 1) := Ideal.pow_mem_pow heI (n + 1)
    rw [he.pow_succ_eq] at h0
    exact Ideal.pow_le_pow_right (Nat.le_succ n) h0
  have he' : e * e = e := he
  have hker : (I ^ 1 • ⊤ : Submodule (ℕ → ℚ) M) ≤
      LinearMap.ker ((1 - e) • (LinearMap.id : M →ₗ[ℕ → ℚ] M)) := by
    rw [pow_one, Submodule.smul_le]
    intro r hr m _
    rw [hIe, Submodule.mem_span_singleton] at hr
    obtain ⟨a, rfl⟩ := hr
    rw [LinearMap.mem_ker]
    show (1 - e) • ((a • e) • m) = 0
    rw [smul_smul]
    have h0 : (1 - e) * (a • e) = 0 := by
      rw [smul_eq_mul]
      calc (1 - e) * (a * e) = a * (e - e * e) := by ring
        _ = 0 := by rw [he', sub_self, mul_zero]
    rw [h0, zero_smul]
  refine Module.Projective.of_split (M := M)
    ((Submodule.liftQ _ ((1 - e) • (LinearMap.id : M →ₗ[ℕ → ℚ] M)) hker).comp
      (AdicCompletion.eval I M 1)) (AdicCompletion.of I M) ?_
  apply LinearMap.ext
  intro x
  apply AdicCompletion.ext
  intro n
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective (I ^ (n + 1) • ⊤ : Submodule (ℕ → ℚ) M)
    (x.val (n + 1))
  have h1 : x.val 1 = Submodule.mkQ (I ^ 1 • ⊤ : Submodule (ℕ → ℚ) M) m := by
    have h0 := x.2 (show 1 ≤ n + 1 from Nat.succ_le_succ (Nat.zero_le n))
    rw [← hm] at h0
    exact h0.symm.trans (Submodule.factor_mk _ m)
  have hn : x.val n = Submodule.mkQ (I ^ n • ⊤ : Submodule (ℕ → ℚ) M) m := by
    have h0 := x.2 (Nat.le_succ n)
    rw [← hm] at h0
    exact h0.symm.trans (Submodule.factor_mk _ m)
  show Submodule.mkQ (I ^ n • ⊤ : Submodule (ℕ → ℚ) M)
    (Submodule.liftQ _ ((1 - e) • (LinearMap.id : M →ₗ[ℕ → ℚ] M)) hker (x.val 1)) = x.val n
  rw [h1, hn]
  show Submodule.mkQ (I ^ n • ⊤ : Submodule (ℕ → ℚ) M) ((1 - e) • m) = Submodule.mkQ _ m
  rw [sub_smul, one_smul, map_sub, sub_eq_self, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (hepow n) Submodule.mem_top

end OMA.P_mo_375627

theorem OMA.solution : type_of% @OMA.S_mo_375627.main := by
  refine ⟨OMA.P_mo_375627.notArt, ?_⟩
  intro I hI M _ _ _
  exact OMA.P_mo_375627.proj I hI M

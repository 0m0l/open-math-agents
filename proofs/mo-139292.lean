import OMAStatements.S_mo_139292

-- Credit: @mjkang-estrella

namespace OMA.P_mo_139292

theorem memE {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (E : ℤ → ℤ → Submodule K M) {p a b : ℤ} (h : a = b) {x : M} (hx : x ∈ E p a) :
    x ∈ E p b := h ▸ hx

theorem powMem {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (E : ℤ → ℤ → Submodule K M) (L : M →ₗ[K] M)
    (hL : ∀ p q, ∀ x ∈ E p q, L x ∈ E p (q + 2)) :
    ∀ (j : ℕ) p q, ∀ x ∈ E p q, (L ^ j) x ∈ E p (q + 2 * j) := by
  intro j
  induction j with
  | zero => intro p q x hx; simpa using hx
  | succ j ih =>
    intro p q x hx
    rw [pow_succ', Module.End.mul_apply]
    exact memE E (by push_cast; ring) (hL _ _ _ (ih p q x hx))

theorem commPow {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (L d : M →ₗ[K] M) (hcomm : d ∘ₗ L = L ∘ₗ d) (j : ℕ) (x : M) :
    d ((L ^ j) x) = (L ^ j) (d x) := by
  have hc : Commute d L := hcomm
  have := (hc.pow_right j).eq
  exact congrArg (fun f : M →ₗ[K] M => f x) this

end OMA.P_mo_139292

open OMA.P_mo_139292 in
theorem OMA.solution : type_of% @OMA.S_mo_139292.main := by
  intro K M _ _ _ E L d n r hr hneg hL hd hcomm hinj hsurj
  -- injectivity of smaller powers
  have hinj' : ∀ p (k j : ℕ), j ≤ k → ∀ y ∈ E p (n - k), (L ^ j) y = 0 → y = 0 := by
    intro p k j hjk y hy h0
    apply hinj p k y hy
    have : L ^ k = L ^ (k - j) * L ^ j := by rw [← pow_add]; congr 1; omega
    rw [this, Module.End.mul_apply, h0, map_zero]
  have Lpow_succ : ∀ (j : ℕ) (z : M), (L ^ (j + 1)) z = (L ^ j) (L z) := by
    intro j z; rw [pow_succ, Module.End.mul_apply]
  -- one step of the induction: primitive decomposition
  have step : ∀ q : ℤ, 0 ≤ q → q ≤ n → (∀ p', ∀ y ∈ E p' (q - 2), d y = 0) →
      ∀ p, ∀ x ∈ E p q, d x = 0 := by
    intro q hq0 hqn H p x hx
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = n - q := ⟨(n - q).toNat, by omega⟩
    have h1 : (L ^ (i + 1)) x ∈ E p (n + ((i + 2 : ℕ) : ℤ)) :=
      memE E (by push_cast; omega) (powMem E L hL (i + 1) p q x hx)
    obtain ⟨y, hy, hyx⟩ := hsurj p (i + 2) _ h1
    have hy' : y ∈ E p (q - 2) := memE E (by push_cast; omega) hy
    set x' := x - L y with hx'
    have hx'mem : x' ∈ E p q := by
      refine Submodule.sub_mem _ hx ?_
      exact memE E (by omega) (hL p (q - 2) y hy')
    have hprim : (L ^ (i + 1)) x' = 0 := by
      rw [hx', map_sub, ← hyx, show i + 2 = (i + 1) + 1 from rfl, Lpow_succ, sub_self]
    have hdx' : d x' ∈ E (p + r) (n - ((i + r - 1 : ℕ) : ℤ)) :=
      memE E (by push_cast [show 1 ≤ i + r by omega]; omega) (hd p q x' hx'mem)
    have hz : d x' = 0 := by
      apply hinj' (p + r) (i + r - 1) (i + 1) (by omega) _ hdx'
      rw [← commPow L d hcomm, hprim, map_zero]
    have hxsplit : x = x' + L y := by rw [hx']; abel
    have hdLy : d (L y) = 0 := by
      have := LinearMap.congr_fun hcomm y
      simp only [LinearMap.comp_apply] at this
      rw [this, H p y hy', map_zero]
    rw [hxsplit, map_add, hz, hdLy, add_zero]
  have trivNeg : ∀ q : ℤ, q < 0 → ∀ p, ∀ x ∈ E p q, d x = 0 := by
    intro q hq p x hx
    rw [hneg p q hq] at hx
    simp [(Submodule.mem_bot K).1 hx]
  have low : ∀ t : ℕ, ∀ q : ℤ, q ≤ t → q ≤ n → ∀ p, ∀ x ∈ E p q, d x = 0 := by
    intro t
    induction t with
    | zero =>
      intro q hq hqn
      rcases lt_or_ge q 0 with h | h
      · exact trivNeg q h
      · exact step q h hqn (trivNeg (q - 2) (by omega))
    | succ t ih =>
      intro q hq hqn
      rcases lt_or_ge q 0 with h | h
      · exact trivNeg q h
      · exact step q h hqn (ih (q - 2) (by push_cast at hq ⊢; omega) (by omega))
  intro p q x hx
  rcases le_or_gt q n with hqn | hqn
  · exact low q.toNat q (by omega) hqn p x hx
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = q - n := ⟨(q - n).toNat, by omega⟩
    obtain ⟨z, hz, rfl⟩ := hsurj p i x (memE E (by omega) hx)
    rw [commPow L d hcomm, low (n - i : ℤ).toNat (n - i) (by omega) (by omega) p z hz, map_zero]

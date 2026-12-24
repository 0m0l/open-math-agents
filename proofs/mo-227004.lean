import OMAStatements.S_mo_227004

open OMA.S_mo_227004

namespace OMA.P_mo_227004

theorem splitRational {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : A →+ B) (ht : IsTorsionFreeGroup B) (hr : IsRationalEquiv j)
    (s : B →+ A) (hs : ∀ x, s (j x) = x) : Function.Bijective j := by
  refine ⟨hr.1, ?_⟩
  intro y
  obtain ⟨k, hk, x, hx⟩ := hr.2 y
  have hsx : k • s y = x := by
    simpa [hs] using congrArg s hx
  have hzero : k • (y - j (s y)) = 0 := by
    rw [nsmul_sub, ← map_nsmul, hsx, hx, sub_self]
  exact ⟨s y, (sub_eq_zero.mp (ht k _ hk hzero)).symm⟩

end OMA.P_mo_227004

theorem OMA.solution : type_of% @OMA.S_mo_227004.main := by
  classical
  refine ⟨?_, OMA.P_mo_227004.splitRational, ?_⟩
  · intro R _ n m e₁ e₂ h₁ h₂
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [karDirectSum, Matrix.fromBlocks_multiply, h₁, h₂]
    · simp [karCompl, mul_sub, sub_mul, h₁]
    · simp [karCompl, mul_sub, h₁]
    · simp [karCompl, sub_mul, h₁]
    · simp [karCompl]
  · intro R M N _ _ actM actN hM hN f hf _ hpos
    have rightInv (s : ∀ i, N i →+ M i) (hs : ∀ i x, s i (f i x) = x)
        (i : ℕ) (hi : 1 ≤ i) (y : N i) : f i (s i y) = y := by
      obtain ⟨x, rfl⟩ := (hpos i hi).2 y
      rw [hs]
    refine ⟨rightInv, ?_, ?_⟩
    · intro ht hr s hs i
      cases i with
      | zero => exact OMA.P_mo_227004.splitRational (f 0) ht hr (s 0) (hs 0)
      | succ i => exact hpos (i + 1) (Nat.succ_pos i)
    · intro s₀ hs₀ he₀
      constructor
      · rintro ⟨s, h₀, hs, he⟩ i hi r y hy
        have hz := he i 0 r y
        rw [h₀, hy, hM] at hz
        have hy' := rightInv s hs (i + 0) (by simpa using hi) (actN i 0 r y)
        rw [hz, map_zero] at hy'
        exact hy'.symm
      · intro hker
        let e (n : ℕ) : M (n + 1) ≃+ N (n + 1) :=
          AddEquiv.ofBijective (f (n + 1)) (hpos (n + 1) (Nat.succ_pos n))
        let s : ∀ i, N i →+ M i
          | 0 => s₀
          | n + 1 => (e n).symm.toAddMonoidHom
        have hs : ∀ i x, s i (f i x) = x := by
          intro i x
          cases i with
          | zero => exact hs₀ x
          | succ n => exact (e n).symm_apply_apply x
        refine ⟨s, rfl, hs, ?_⟩
        intro i j r y
        cases j with
        | zero =>
          cases i with
          | zero => exact he₀ r y
          | succ i =>
            have hi : 1 ≤ i + 1 := Nat.succ_pos i
            apply (hpos (i + 1 + 0) (by simpa using hi)).1
            rw [rightInv s hs _ (by simpa using hi), hf]
            change actN (i + 1) 0 r y = actN (i + 1) 0 r (f 0 (s₀ y))
            have hk : s₀ (y - f 0 (s₀ y)) = 0 := by
              rw [map_sub, hs₀, sub_self]
            calc
              actN (i + 1) 0 r y =
                  actN (i + 1) 0 r ((y - f 0 (s₀ y)) + f 0 (s₀ y)) := by
                    rw [sub_add_cancel]
              _ = actN (i + 1) 0 r (f 0 (s₀ y)) := by
                    rw [hN, hker (i + 1) hi r _ hk, zero_add]
        | succ j =>
          have hj : 1 ≤ j + 1 := Nat.succ_pos j
          have hij : 1 ≤ i + (j + 1) := by omega
          apply (hpos _ hij).1
          rw [rightInv s hs _ hij, hf, rightInv s hs _ hj]

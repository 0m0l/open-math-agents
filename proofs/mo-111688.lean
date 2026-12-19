import OMAStatements.S_mo_111688
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_111688

theorem degc {M : Type} {HM : Int → M → Prop} {a c : Int} {x : M} (h : HM a x) (e : a = c) :
    HM c x := e ▸ h

theorem add_zero_of_hom {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (h : ∀ x y : M, f (x + y) = f x + f y) : f 0 = 0 := by
  have := h 0 0
  simp only [add_zero] at this
  exact left_eq_add.mp this

theorem part1 {M : Type} [AddCommGroup M] (HM : Int → M → Prop) (b B : M → M)
    (hMC : IsMixedComplex HM b B) :
    ((∀ n : Int, ∀ x : Nat → M,
        IsNegCyclicChain HM n x → IsNegCyclicChain HM (n - 1) (diffNeg b B x)) ∧
     (∀ x : Nat → M, ∀ k : Nat, diffNeg b B (diffNeg b B x) k = 0) ∧
     (∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM n x → IsPerCyclicChain HM (n - 1) (diffPer b B x)) ∧
     (∀ x : Int → M, ∀ k : Int, diffPer b B (diffPer b B x) k = 0) ∧
     (∀ n : Int, ∀ y : Nat → M,
        IsCyclicChain HM n y → IsCyclicChain HM (n - 1) (diffCyc b B y)) ∧
     (∀ y : Nat → M, ∀ j : Nat, diffCyc b B (diffCyc b B y) j = 0)) := by
  obtain ⟨⟨hz, hadd, hneg⟩, hb, hB, hbd, hBd, hbb, hBB, hbB⟩ := hMC
  have b0 := add_zero_of_hom b hb
  have B0 := add_zero_of_hom B hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx k
    cases k with
    | zero => exact degc (hbd _ _ (hx 0)) (by simp)
    | succ k =>
      exact hadd _ _ _ (degc (hbd _ _ (hx (k + 1))) (by simp; ring))
        (degc (hBd _ _ (hx k)) (by simp; ring))
  · intro x k
    cases k with
    | zero => exact hbb _
    | succ k =>
      cases k with
      | zero =>
        show b (b (x 1) + B (x 0)) + B (b (x 0)) = 0
        rw [hb, hbb, zero_add, hbB]
      | succ k =>
        show b (b (x (k + 2)) + B (x (k + 1))) + B (b (x (k + 1)) + B (x k)) = 0
        rw [hb, hB, hbb, hBB, zero_add, add_zero, hbB]
  · rintro n x ⟨hx, K, hK⟩
    refine ⟨fun k => hadd _ _ _ (degc (hbd _ _ (hx k)) (by ring))
      (degc (hBd _ _ (hx (k - 1))) (by ring)), K, fun k hk => ?_⟩
    show b (x k) + B (x (k - 1)) = 0
    rw [hK k hk, hK (k - 1) (by omega), b0, B0, add_zero]
  · intro x k
    show b (b (x k) + B (x (k - 1))) + B (b (x (k - 1)) + B (x (k - 1 - 1))) = 0
    rw [hb, hB, hbb, hBB, zero_add, add_zero, hbB]
  · rintro n y ⟨hy, J, hJ⟩
    refine ⟨fun j => hadd _ _ _ (degc (hbd _ _ (hy j)) (by ring))
      (degc (hBd _ _ (hy (j + 1))) (by simp only [Int.ofNat_eq_natCast]; push_cast; ring)), J, fun j hj => ?_⟩
    show b (y j) + B (y (j + 1)) = 0
    rw [hJ j hj, hJ (j + 1) (by omega), b0, B0, add_zero]
  · intro y j
    show b (b (y j) + B (y (j + 1))) + B (b (y (j + 1)) + B (y (j + 1 + 1))) = 0
    rw [hb, hB, hbb, hBB, zero_add, add_zero, hbB]

theorem part2 {M : Type} [AddCommGroup M] (HM : Int → M → Prop) (b B : M → M)
    (hMC : IsMixedComplex HM b B) :
    ((∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM n x → IsPerCyclicChain HM (n - 2) (shiftPer x)) ∧
     (∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM (n - 2) x → IsPerCyclicChain HM n (unshiftPer x)) ∧
     (∀ x : Int → M, ∀ k : Int,
        shiftPer (diffPer b B x) k = diffPer b B (shiftPer x) k) ∧
     (∀ x : Int → M, ∀ k : Int,
        unshiftPer (shiftPer x) k = x k ∧ shiftPer (unshiftPer x) k = x k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n x ⟨hx, K, hK⟩
    exact ⟨fun k => degc (hx (k - 1)) (by ring), K + 1, fun k hk => hK _ (by omega)⟩
  · rintro n x ⟨hx, K, hK⟩
    exact ⟨fun k => degc (hx (k + 1)) (by ring), K - 1, fun k hk => hK _ (by omega)⟩
  · intro x k
    rfl
  · intro x k
    simp [shiftPer, unshiftPer]

theorem part3 {M : Type} [AddCommGroup M] (HM : Int → M → Prop) (b B : M → M)
    (hMC : IsMixedComplex HM b B) :
    ((∀ n : Int, ∀ x : Nat → M,
        IsNegCyclicChain HM n x → IsPerCyclicChain HM n (inclNegToPer x)) ∧
     (∀ x : Nat → M, ∀ k : Int,
        inclNegToPer (diffNeg b B x) k = diffPer b B (inclNegToPer x) k) ∧
     (∀ x₁ x₂ : Nat → M,
        (∀ k : Int, inclNegToPer x₁ k = inclNegToPer x₂ k) → ∀ k : Nat, x₁ k = x₂ k) ∧
     (∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM n x → IsCyclicChain HM (n - 2) (projPerToCyc x)) ∧
     (∀ x : Int → M, ∀ j : Nat,
        projPerToCyc (diffPer b B x) j = diffCyc b B (projPerToCyc x) j) ∧
     (∀ n : Int, ∀ y : Nat → M, IsCyclicChain HM (n - 2) y →
        ∃ x : Int → M, IsPerCyclicChain HM n x ∧ ∀ j : Nat, projPerToCyc x j = y j) ∧
     (∀ n : Int, ∀ x : Int → M, IsPerCyclicChain HM n x →
        ((∀ j : Nat, projPerToCyc x j = 0) ↔
         ∃ z : Nat → M, IsNegCyclicChain HM n z ∧ ∀ k : Int, inclNegToPer z k = x k))) := by
  obtain ⟨⟨hz, hadd, hneg⟩, hb, hB, hbd, hBd, hbb, hBB, hbB⟩ := hMC
  have b0 := add_zero_of_hom b hb
  have B0 := add_zero_of_hom B hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    refine ⟨fun k => ?_, 0, fun k hk => ?_⟩
    · unfold inclNegToPer
      split_ifs with h
      · exact degc (hx k.toNat) (by simp; omega)
      · exact hz _
    · simp [inclNegToPer, not_le.mpr hk]
  · intro x k
    unfold inclNegToPer diffPer
    rcases lt_trichotomy k 0 with h | h | h
    · simp [not_le.mpr h, b0]
      rw [if_neg (by omega), B0]
    · subst h
      simp [diffNeg, B0]
    · obtain ⟨m, rfl⟩ : ∃ m : Nat, k = (m : Int) + 1 := ⟨(k - 1).toNat, by omega⟩
      have e1 : ((m : Int) + 1).toNat = m + 1 := by omega
      simp only [show (0 : Int) ≤ (m : Int) + 1 by omega, if_true, e1,
        show (0 : Int) ≤ (m : Int) + 1 - 1 by omega, show (m : Int) + 1 - 1 = m by ring,
        Int.toNat_natCast]
      rfl
  · intro x₁ x₂ h k
    have := h k
    simpa [inclNegToPer] using this
  · rintro n x ⟨hx, K, hK⟩
    refine ⟨fun j => degc (hx _) (by simp; ring), K.natAbs, fun j hj => hK _ ?_⟩
    simp only [Int.ofNat_eq_natCast]
    omega
  · intro x j
    show b (x (-1 - Int.ofNat j)) + B (x (-1 - Int.ofNat j - 1)) =
      b (x (-1 - Int.ofNat j)) + B (x (-1 - Int.ofNat (j + 1)))
    congr 3
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring
  · rintro n y ⟨hy, J, hJ⟩
    refine ⟨fun k => if k < 0 then y (-1 - k).toNat else 0, ⟨fun k => ?_, -(J : Int), fun k hk => ?_⟩,
      fun j => ?_⟩
    · dsimp only
      split_ifs with h
      · exact degc (hy _) (by simp; omega)
      · exact hz _
    · simp only [show k < 0 by omega, if_true]
      exact hJ _ (by omega)
    · simp only [projPerToCyc, Int.ofNat_eq_natCast, show -1 - (j : Int) < 0 by omega, if_true]
      congr 1
      omega
  · rintro n x ⟨hx, K, hK⟩
    constructor
    · intro h
      refine ⟨fun k => x k, fun k => degc (hx k) (by simp), fun k => ?_⟩
      unfold inclNegToPer
      split_ifs with hk
      · simp only
        congr 1
        omega
      · have := h (-1 - k).toNat
        simp only [projPerToCyc, Int.ofNat_eq_natCast] at this
        rw [show -1 - (((-1 - k).toNat : Nat) : Int) = k by omega] at this
        exact this.symm
    · rintro ⟨z, -, hz'⟩ j
      have := hz' (-1 - Int.ofNat j)
      simp only [inclNegToPer, Int.ofNat_eq_natCast, show ¬ (0 : Int) ≤ -1 - (j : Int) by omega,
        if_false] at this
      simp only [projPerToCyc, Int.ofNat_eq_natCast]
      exact this.symm

theorem part4 {M : Type} [AddCommGroup M] (HM : Int → M → Prop) (b B : M → M)
    (hMC : IsMixedComplex HM b B) :
    ((∀ n : Int, ∀ x : Nat → M,
        IsNegCyclicChain HM (n + 2) x → IsNegCyclicChain HM n (uShiftNeg x)) ∧
     (∀ x : Nat → M, ∀ k : Nat,
        uShiftNeg (diffNeg b B x) k = diffNeg b B (uShiftNeg x) k) ∧
     (∀ n : Int, ∀ x : Nat → M, IsNegCyclicChain HM n x →
        (x 0 = 0 ↔
         ∃ z : Nat → M, IsNegCyclicChain HM (n + 2) z ∧ ∀ k : Nat, uShiftNeg z k = x k)) ∧
     (∀ n : Int, ∀ m : M, HM n m →
        IsCyclicChain HM n (inclHochToCyc m) ∧
        ∀ j : Nat, inclHochToCyc (b m) j = diffCyc b B (inclHochToCyc m) j) ∧
     (∀ n : Int, ∀ y : Nat → M, IsCyclicChain HM n y →
        IsCyclicChain HM (n - 2) (shiftCyc y) ∧
        (∀ j : Nat, shiftCyc (diffCyc b B y) j = diffCyc b B (shiftCyc y) j) ∧
        ((∀ j : Nat, shiftCyc y j = 0) ↔
         ∃ m : M, HM n m ∧ ∀ j : Nat, inclHochToCyc m j = y j))) := by
  obtain ⟨⟨hz, hadd, hneg⟩, hb, hB, hbd, hBd, hbb, hBB, hbB⟩ := hMC
  have b0 := add_zero_of_hom b hb
  have B0 := add_zero_of_hom B hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx k
    cases k with
    | zero => exact hz _
    | succ k => exact degc (hx k) (by simp; ring)
  · intro x k
    cases k with
    | zero => exact b0.symm
    | succ k =>
      cases k with
      | zero => show b (x 0) = b (x 0) + B 0; rw [B0, add_zero]
      | succ k => rfl
  · intro n x hx
    constructor
    · intro h0
      refine ⟨fun k => x (k + 1), fun k => degc (hx (k + 1)) (by simp; ring), fun k => ?_⟩
      cases k with
      | zero => exact h0.symm
      | succ k => rfl
    · rintro ⟨z, -, hz'⟩
      exact (hz' 0).symm
  · intro n m hm
    refine ⟨⟨fun j => ?_, 1, fun j hj => ?_⟩, fun j => ?_⟩
    · cases j with
      | zero => exact degc hm (by simp)
      | succ j => exact hz _
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rfl
    · cases j with
      | zero => show b m = b m + B 0; rw [B0, add_zero]
      | succ j => show (0 : M) = b 0 + B 0; rw [b0, B0, add_zero]
  · rintro n y ⟨hy, J, hJ⟩
    refine ⟨⟨fun j => degc (hy (j + 1)) (by simp only [Int.ofNat_eq_natCast]; push_cast; ring),
      J, fun j hj => hJ _ (by omega)⟩, fun j => rfl, ?_⟩
    constructor
    · intro h
      refine ⟨y 0, degc (hy 0) (by simp), fun j => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact (h j).symm
    · rintro ⟨m, -, hm⟩ j
      exact (hm (j + 1)).symm

theorem part5 {M : Type} [AddCommGroup M] (HM : Int → M → Prop) (b B : M → M)
    (hMC : IsMixedComplex HM b B) :
    ((∀ {N : Type} [AddCommGroup N] (HN : Int → N → Prop) (bN BN : N → N) (f : M → N),
        IsMixedComplexHom HM HN b B bN BN f →
        (∀ n : Int, ∀ x : Nat → M,
          IsNegCyclicChain HM n x → IsNegCyclicChain HN n (fun k => f (x k))) ∧
        (∀ x : Nat → M, ∀ k : Nat,
          f (diffNeg b B x k) = diffNeg bN BN (fun j => f (x j)) k) ∧
        (∀ n : Int, ∀ x : Int → M,
          IsPerCyclicChain HM n x → IsPerCyclicChain HN n (fun k => f (x k))) ∧
        (∀ x : Int → M, ∀ k : Int,
          f (diffPer b B x k) = diffPer bN BN (fun j => f (x j)) k) ∧
        (∀ x : Int → M, ∀ j : Nat,
          f (projPerToCyc x j) = projPerToCyc (fun k => f (x k)) j)) ∧
     (∀ ι L : M → M, IsCartanHomotopy HM b B ι L →
        (∀ n : Int, ∀ x : Int → M,
          IsPerCyclicChain HM n x → IsPerCyclicChain HM (n + 1) (cartanPerHomotopy ι x)) ∧
        (∀ x : Int → M, ∀ k : Int,
          diffPer b B (cartanPerHomotopy ι x) k + cartanPerHomotopy ι (diffPer b B x) k =
            L (x k)))) := by
  obtain ⟨⟨hz, hadd, hneg⟩, hb, hB, hbd, hBd, hbb, hBB, hbB⟩ := hMC
  refine ⟨?_, ?_⟩
  · intro N _ HN bN BN f ⟨hf, hfd, hfb, hfB⟩
    have f0 := add_zero_of_hom f hf
    refine ⟨fun n x hx k => hfd _ _ (hx k), fun x k => ?_, ?_, fun x k => ?_, fun x j => rfl⟩
    · cases k with
      | zero => exact hfb _
      | succ k => show f (b (x (k + 1)) + B (x k)) = bN (f (x (k + 1))) + BN (f (x k))
                  rw [hf, hfb, hfB]
    · rintro n x ⟨hx, K, hK⟩
      exact ⟨fun k => hfd _ _ (hx k), K, fun k hk => by simp only [hK k hk, f0]⟩
    · show f (b (x k) + B (x (k - 1))) = bN (f (x k)) + BN (f (x (k - 1)))
      rw [hf, hfb, hfB]
  · rintro ι L ⟨hι, hιd, hιb, hιB⟩
    have i0 := add_zero_of_hom ι hι
    refine ⟨?_, fun x k => ?_⟩
    · rintro n x ⟨hx, K, hK⟩
      exact ⟨fun k => degc (hιd _ _ (hx (k + 1))) (by ring), K - 1,
        fun k hk => by simp only [cartanPerHomotopy, hK (k + 1) (by omega), i0]⟩
    · show b (ι (x (k + 1))) + B (ι (x (k - 1 + 1))) + ι (b (x (k + 1)) + B (x (k + 1 - 1))) =
        L (x k)
      rw [show k - 1 + 1 = k by ring, show k + 1 - 1 = k by ring, hι, ← hιB (x k)]
      have := hιb (x (k + 1))
      calc _ = (b (ι (x (k + 1))) + ι (b (x (k + 1)))) + (B (ι (x k)) + ι (B (x k))) := by abel
        _ = _ := by rw [this, zero_add]

end OMA.S_mo_111688

theorem OMA.solution : type_of% @OMA.S_mo_111688.main := fun HM b B h =>
  ⟨OMA.S_mo_111688.part1 HM b B h, OMA.S_mo_111688.part2 HM b B h, OMA.S_mo_111688.part3 HM b B h, OMA.S_mo_111688.part4 HM b B h, OMA.S_mo_111688.part5 HM b B h⟩

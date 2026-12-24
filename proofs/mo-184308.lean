import OMAStatements.S_mo_184308
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_184308

theorem zAbs_pred (k : ZIdx) : zAbs k ≤ zAbs (zPred k) + 1 := by
  cases k with
  | zero => simp [zAbs, zPred]
  | pos n => cases n <;> simp [zAbs, zPred]
  | neg n => simp [zAbs, zPred]

theorem zAbs_succ (k : ZIdx) : zAbs k ≤ zAbs (zSucc k) + 1 := by
  cases k with
  | zero => simp [zAbs, zSucc]
  | pos n => simp [zAbs, zSucc]
  | neg n => cases n <;> simp [zAbs, zSucc]

theorem bounded_thick (T : TriangHomModel) (G C X : T.Obj) (h : InThickGen T G C)
    (hb : IsHomBoundedAt T G X) : IsHomBoundedAt T C X := by
  induction h with
  | base => exact hb
  | shift_pos _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun k hk => ?_⟩
    rw [T.homZero_shift_pos, ← T.shift_pred]
    exact hN _ (by have := zAbs_pred k; omega)
  | shift_neg _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun k hk => ?_⟩
    rw [T.homZero_shift_neg, ← T.shift_succ]
    exact hN _ (by have := zAbs_succ k; omega)
  | ext htri _ _ ih1 ih2 =>
    obtain ⟨N1, h1⟩ := ih1
    obtain ⟨N2, h2⟩ := ih2
    refine ⟨max N1 N2, fun k hk => ?_⟩
    exact T.homZero_of_triangle htri (h1 k (by omega)) (h2 k (by omega))
  | summand hs _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, fun k hk => T.homZero_of_summand hs (hN k hk)⟩

theorem zAddPos_zero (n : Nat) : zAddPos (n + 1) .zero = .pos n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show zSucc (zAddPos (n + 1) .zero) = _
    rw [ih]; rfl

theorem zAddNeg_zero (n : Nat) : zAddNeg (n + 1) .zero = .neg n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show zPred (zAddNeg (n + 1) .zero) = _
    rw [ih]; rfl

theorem zero_add' (k : ZIdx) : zAdd .zero k = k := by
  cases k with
  | zero => rfl
  | pos n => exact zAddPos_zero n
  | neg n => exact zAddNeg_zero n

theorem zAddNeg_pred (n : Nat) (x : ZIdx) : zAddNeg n (zPred x) = zPred (zAddNeg n x) := by
  induction n with
  | zero => rfl
  | succ n ih => show zPred (zAddNeg n (zPred x)) = _; rw [ih]; rfl

theorem zAddNeg_pos (n : Nat) : zAddNeg (n + 1) (.pos n) = .zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : zAddNeg (n + 2) (.pos (n + 1)) = zAddNeg (n + 1) (zPred (.pos (n + 1))) := by
      rw [zAddNeg_pred]; rfl
    rw [this]
    exact ih

theorem hz (k : ZIdx) (X : GradedObj) :
    GradedF2Derived.HomZero deg0Obj (GradedF2Derived.shift k X) ↔ X k = false := by
  show (∀ i : ZIdx, (deg0Obj i && gradedShift k X i) = false) ↔ _
  constructor
  · intro h
    have := h .zero
    simp only [deg0Obj, gradedShift, zero_add'] at this
    simpa using this
  · intro h i
    by_cases hi : i = .zero
    · subst hi
      simp [deg0Obj, gradedShift, zero_add', h]
    · simp [deg0Obj, hi]

theorem deg0_ne (k : ZIdx) (hk : zAbs k > 0) : deg0Obj k = false := by
  cases k with
  | zero => simp [zAbs] at hk
  | pos n => rfl
  | neg n => rfl

theorem part5 : MutuallyGenerate GradedF2Derived deg0Obj deg1Obj ∧
     (∀ X : GradedObj, IsCohomBounded X ↔ IsHomBoundedAt GradedF2Derived deg0Obj X) ∧
     IsHomBoundedAt GradedF2Derived deg0Obj deg0Obj ∧
     ¬ IsHomBoundedAt GradedF2Derived deg0Obj unboundedObj ∧
     IsCohomBounded deg0Obj ∧
     ¬ IsHomBoundedAt DualNumbersDerived deg0Obj deg0Obj := by
  refine ⟨⟨InThickGen.shift_pos InThickGen.base, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h := @InThickGen.shift_neg GradedF2Derived deg1Obj _ InThickGen.base
    have e : GradedF2Derived.shift (.neg 0) deg1Obj = deg0Obj := by
      show GradedF2Derived.shift (.neg 0) (GradedF2Derived.shift (.pos 0) deg0Obj) = deg0Obj
      exact (GradedF2Derived.shift_pred (.pos 0) deg0Obj).symm.trans
        (GradedF2Derived.shift_zero _)
    rw [e] at h
    exact h
  · intro X
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N, fun k hk => (hz k X).2 (hN k hk)⟩
    · rintro ⟨N, hN⟩
      exact ⟨N, fun k hk => (hz k X).1 (hN k hk)⟩
  · exact ⟨0, fun k hk => (hz k deg0Obj).2 (deg0_ne k hk)⟩
  · rintro ⟨N, hN⟩
    have := (hz (.pos N) unboundedObj).1 (hN (.pos N) (by simp [zAbs]))
    simp [unboundedObj] at this
  · exact ⟨0, fun k hk => deg0_ne k hk⟩
  · rintro ⟨N, hN⟩
    have h := hN (.neg N) (by simp [zAbs])
    have h2 : (deg0Obj .zero && gradedShift (.neg N) deg0Obj (.pos N)) = false :=
      h .zero (.pos N) trivial
    simp only [gradedShift, zAdd] at h2
    rw [zAddNeg_pos] at h2
    simp [deg0Obj] at h2

end OMA.S_mo_184308

theorem OMA.solution : type_of% @OMA.S_mo_184308.main := by
  refine ⟨?_, OMA.S_mo_184308.bounded_thick, ?_, ?_, OMA.S_mo_184308.part5⟩
  · intro E k X Y
    rw [← E.embed_shift]
    exact ⟨E.isFullyFaithful_deg0 _ _⟩
  · intro T G1 G2 hm X
    exact ⟨fun h => OMA.S_mo_184308.bounded_thick T G1 G2 X hm.1 h,
      fun h => OMA.S_mo_184308.bounded_thick T G2 G1 X hm.2 h⟩
  · intro T G X
    exact ⟨fun h C hC => OMA.S_mo_184308.bounded_thick T G C X hC h,
      fun h => h G OMA.S_mo_184308.InThickGen.base⟩

import OMAStatements.S_mo_395289
import Mathlib

/-!
Clear negative exponents and use polynomial degrees to separate powers.
Each single coordinate has the shifted right weight. Testing on K
eliminates every other coordinate, and evaluation at one recovers its scalar.
-/

open OMA.S_mo_395289 in
theorem OMA.solution : type_of% @OMA.S_mo_395289.main := by
  intro p hp _ m
  let _ : Fact p.Prime := ⟨hp⟩
  let v := parameter p
  have inj : Function.Injective (power v) := by
    intro a b h
    let c := -(min a b)
    have e : v ^ a = v ^ b := Units.ext h
    have e' : v ^ (a + c).toNat = v ^ (b + c).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (show 0 ≤ a + c by
        unfold c; omega), Int.toNat_of_nonneg (show 0 ≤ b + c by unfold c; omega),
        zpow_add, zpow_add, e]
    have eq := congrArg (fun u : (Base p)ˣ => u.val) e'
    simp only [Units.val_pow_eq_pow_val] at eq
    change (algebraMap (Polynomial ℤ) (Base p) Polynomial.X) ^ (a+c).toNat =
      (algebraMap (Polynomial ℤ) (Base p) Polynomial.X) ^ (b+c).toNat at eq
    rw [← map_pow, ← map_pow] at eq
    have ee := IsLocalization.injective (Base p)
      (residueIdeal p).primeCompl_le_nonZeroDivisors eq
    have en := congrArg Polynomial.natDegree ee
    simp only [Polynomial.natDegree_X_pow] at en
    unfold c at en
    omega
  have right (f : PBWDual v) (hf : f ∈ coinduced v m) (i : ℕ) (t a : Torus v) :
      f i (a * shift v (2 * (i : ℤ)) t) = atWeight v (m + 2 * (i : ℤ)) t * f i a := by
    rw [mul_comm]
    exact hf i _ _
  have off (w : ℤ) (f : PBWDual v) (hf : f ∈ coinduced v m ⊓ rightWeight v w)
      (j : ℕ) (hj : w ≠ m + 2 * (j : ℤ)) (a : Torus v) : f j a = 0 := by
    have e : power v w * f j a = power v (m + 2 * (j : ℤ)) * f j a :=
      (hf.2 j (K v) a).symm.trans (right f hf.1 j (K v) a)
    exact Classical.byContradiction fun hn => hj (inj (mul_right_cancel₀ hn e))
  refine ⟨?_, ?_, ?_⟩
  · unfold leftWeight
    rw [neg_neg]
    apply le_antisymm _ inf_le_right
    refine le_inf ?_ le_rfl
    intro f hf
    have hs : f.sum Finsupp.single ∈ restrictedDual v := by
      unfold Finsupp.sum
      apply Submodule.sum_mem
      intro i _
      apply (le_iSup (rightWeight v) (m + 2 * (i : ℤ)) :
        rightWeight v _ ≤ restrictedDual v)
      intro j t a
      by_cases h : i = j
      · subst j
        rw [Finsupp.single_eq_same]
        exact right f hf i t a
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
        simp
    rw [Finsupp.sum_single] at hs
    exact hs
  · intro i
    let M := coinduced v m ⊓ rightWeight v (m + 2 * (i : ℤ))
    let L : M →ₗ[Base p] Base p := {
      toFun := fun f => f.val i 1
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
    refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩⟩
    · intro x y h
      change x.val i 1 = y.val i 1 at h
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      apply LinearMap.ext
      intro a
      by_cases hij : i = j
      · subst j
        have hx := x.property.1 i a 1
        have hy := y.property.1 i a 1
        rw [mul_one, h] at hx
        rw [mul_one] at hy
        exact hx.trans hy.symm
      · have ne : m + 2 * (i : ℤ) ≠ m + 2 * (j : ℤ) := by omega
        exact (off _ _ x.property j ne a).trans (off _ _ y.property j ne a).symm
    · intro r
      let g := Finsupp.single i (r • (atWeight v m).toLinearMap)
      have hg : g ∈ coinduced v m := by
        intro j t a
        by_cases hij : i = j
        · subst j
          simp [g, mul_left_comm]
        · simp [g, Finsupp.single_eq_of_ne (Ne.symm hij)]
      have hr : g ∈ rightWeight v (m + 2 * (i : ℤ)) := by
        intro j t a
        by_cases hij : i = j
        · subst j
          exact right g hg i t a
        · simp [g, Finsupp.single_eq_of_ne (Ne.symm hij)]
      refine ⟨⟨g,hg,hr⟩, ?_⟩
      change g i 1 = r
      simp [g]
  · intro w hw
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    apply Finsupp.ext
    intro i
    apply LinearMap.ext
    intro a
    exact off w f hf i (fun e => hw ⟨i,e⟩) a

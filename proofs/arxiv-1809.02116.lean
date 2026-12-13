import OMAStatements.S_arxiv_1809_02116
import Mathlib

namespace OMA.P_arxiv_1809_02116

open OMA.S_arxiv_1809_02116

lemma root_prim (k : ℕ) (hk : k ≠ 0) : IsPrimitiveRoot (root k) k := by
  unfold root
  exact Complex.isPrimitiveRoot_exp k hk

lemma unique_root (z : Values) (k : ℕ) (hk : 0 < k) (hz : k • z = 0) :
    ∃! r : ℕ, r < k ∧ asComplex z = root k ^ r := by
  have : NeZero k := ⟨hk.ne'⟩
  have hp := root_prim k hk.ne'
  have h1 : asComplex z ^ k = 1 := by
    unfold asComplex
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, hz]
    simp
  obtain ⟨r, hr, hr'⟩ := hp.eq_pow_of_pow_eq_one h1
  refine ⟨r, ⟨hr, hr'.symm⟩, ?_⟩
  rintro s ⟨hs, hs'⟩
  exact hp.pow_inj hs hr (hs'.symm.trans hr'.symm)

lemma gcd_smul (z : Values) (a b : ℕ) (ha : a • z = 0) (hb : b • z = 0) :
    Nat.gcd a b • z = 0 := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at *
  exact Nat.dvd_gcd ha hb

lemma gen_smul {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    ((m i : ℕ) : ℤ) • generator m i = 0 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [generator]
  · simp [generator, h]

lemma single_eq {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (x : ZMod (m i)) :
    (Pi.single i x : CyclicProduct m) = (ZMod.cast x : ℤ) • generator m i := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [generator]
  · simp [generator, h]

lemma add_eq {n : ℕ} {m : Fin n → ℕ} (P : QuadraticMap ℤ (CyclicProduct m) Values)
    (u v : CyclicProduct m) : P (u + v) = P u + P v + QuadraticMap.polar P u v := by
  rw [QuadraticMap.polar]
  abel

theorem solution_main : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply unique_root
    · exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ two_pos) (hm i)
    · rw [← Nat.gcd_mul_right]
      apply gcd_smul
      · have h := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) (generator m i) (generator m i)
        rw [gen_smul, QuadraticMap.polar_zero_left, QuadraticMap.polar_self, natCast_zsmul,
          smul_smul, mul_comm] at h
        exact h.symm
      · have h := Q.map_smul ((m i : ℕ) : ℤ) (generator m i)
        rw [gen_smul, QuadraticMap.map_zero, ← Int.natCast_mul, natCast_zsmul] at h
        exact h.symm
  · intro i j _
    apply unique_root
    · exact Nat.gcd_pos_of_pos_left _ (hm i)
    · apply gcd_smul
      · have h := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) (generator m i) (generator m j)
        rw [gen_smul, QuadraticMap.polar_zero_left, natCast_zsmul] at h
        exact h.symm
      · have h := QuadraticMap.polar_smul_right Q ((m j : ℕ) : ℤ) (generator m i) (generator m j)
        rw [gen_smul, QuadraticMap.polar_zero_right, natCast_zsmul] at h
        exact h.symm
  · intro Q' h1 h2
    have hpol : ∀ i j, QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · exact h2 i j h
      · subst h
        rw [QuadraticMap.polar_self, QuadraticMap.polar_self, h1]
      · rw [QuadraticMap.polar_comm (⇑Q), QuadraticMap.polar_comm (⇑Q'), h2 j i h]
    have hB : QuadraticMap.polarBilin Q = QuadraticMap.polarBilin Q' := by
      apply LinearMap.pi_ext
      intro i x
      apply LinearMap.pi_ext
      intro j y
      rw [single_eq m i x, single_eq m j y]
      simp only [map_smul, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, hpol]
    have hP : ∀ u v, QuadraticMap.polar Q u v = QuadraticMap.polar Q' u v := by
      intro u v
      have h := congrArg (fun B => B u v) hB
      simpa only [QuadraticMap.polarBilin_apply_apply] using h
    refine QuadraticMap.ext fun x => ?_
    have key : ∀ s : Finset (Fin n), Q (∑ i ∈ s, Pi.single i (x i)) =
        Q' (∑ i ∈ s, Pi.single i (x i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_eq Q, add_eq Q', ih, hP, single_eq m a (x a),
          Q.map_smul, Q'.map_smul, h1]
    have h := key Finset.univ
    rwa [Finset.univ_sum_single] at h

end OMA.P_arxiv_1809_02116

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main :=
  OMA.P_arxiv_1809_02116.solution_main

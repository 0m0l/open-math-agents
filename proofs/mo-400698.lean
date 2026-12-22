import OMAStatements.S_mo_400698
import Mathlib

namespace Mo400698

open Matrix

def cyc (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  fun i j => if j = i + 1 then 1 else 0

def lp (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  fun i j => if i = Fin.last (m + 1) ∧ j = Fin.last (m + 1) then 1 else 0

section
open scoped Fin.NatCast Fin.CommRing

lemma irred_of_succ {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (h0 : ∀ i j, 0 ≤ M i j)
    (h1 : ∀ i, 0 < M i (i + 1)) : M.IsIrreducible := by
  refine ⟨h0, ?_⟩
  let _ := toQuiver M
  have key : ∀ k : ℕ, ∀ i j : Fin (m + 2), j = i + 1 + (k : Fin (m + 2)) →
      ∃ p : Quiver.Path i j, 0 < p.length := by
    intro k
    induction k with
    | zero =>
      intro i j hj
      have : j = i + 1 := by simpa using hj
      subst this
      exact ⟨Quiver.Hom.toPath ⟨h1 i⟩, by simp⟩
    | succ k ih =>
      intro i j hj
      obtain ⟨p, hp⟩ := ih i (i + 1 + (k : Fin (m + 2))) rfl
      have : j = (i + 1 + (k : Fin (m + 2))) + 1 := by rw [hj]; push_cast; abel
      subst this
      exact ⟨p.cons ⟨h1 _⟩, by simp⟩
  intro i j
  exact key (j - i - 1).val i j (by rw [Fin.cast_val_eq_self]; abel)

end

lemma eig (m : ℕ) (x : ℝ) (hx : x ^ (m + 2) = x ^ (m + 1) + 1) :
    (cyc m + lp m) *ᵥ (fun i => x ^ i.val) = x • (fun i => x ^ i.val) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.add_apply, cyc, lp, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases hi : i = Fin.last (m + 1)
  · subst hi
    simp [Fin.last_add_one]
    rw [← pow_succ']; linarith
  · have : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last i) hi)
    simp [hi, this, pow_succ']

lemma spec_of_eig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (x : ℝ) (hv : v ≠ 0)
    (h : M *ᵥ v = x • v) : (x : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
  have h1 : x ∈ spectrum ℝ M := by
    rw [← Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨by simpa [Module.End.mem_eigenspace_iff] using h, hv⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at h1 ⊢
  have : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [← Matrix.charpoly_map]; rfl
  rw [this]
  exact h1.map

section
open scoped Matrix.Norms.Operator

lemma sr_le {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spectralRadius ℂ M ≤ (‖M‖₊ : ENNReal) := by
  have : CompleteSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := FiniteDimensional.complete ℂ _
  exact spectrum.spectralRadius_le_nnnorm M

lemma sr_ne_top {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spectralRadius ℂ M ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (sr_le M)

lemma sr_cyc_le (m : ℕ) : spectralRadius ℂ ((cyc m).map Complex.ofReal) ≤ 1 := by
  refine (sr_le _).trans ?_
  rw [Matrix.linfty_opNNNorm_def]
  have : (Finset.univ.sup fun i : Fin (m + 2) =>
      ∑ j : Fin (m + 2), ‖((cyc m).map Complex.ofReal) i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    simp [cyc, apply_ite]
  exact_mod_cast this

end

lemma radius_cyc_le (m : ℕ) : OMA.S_mo_400698.radius (cyc m) ≤ 1 := by
  unfold OMA.S_mo_400698.radius
  calc _ ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono (by simp) (sr_cyc_le m)
    _ = 1 := by simp

lemma le_radius (m : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : (x : ℂ) ∈ spectrum ℂ ((cyc m + lp m).map Complex.ofReal)) :
    x ≤ OMA.S_mo_400698.radius (cyc m + lp m) := by
  unfold OMA.S_mo_400698.radius
  have h1 : ((‖(x : ℂ)‖₊ : NNReal) : ENNReal) ≤
      spectralRadius ℂ ((cyc m + lp m).map Complex.ofReal) :=
    le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ ((cyc m + lp m).map Complex.ofReal)) =>
      ((‖k‖₊ : NNReal) : ENNReal)) (x : ℂ) hx
  have h2 := ENNReal.toReal_mono (sr_ne_top _) h1
  simpa [abs_of_nonneg hx0] using h2

lemma bin_cyc (m : ℕ) : OMA.S_mo_400698.binary (cyc m) := by
  intro i j; unfold cyc; split_ifs <;> simp

lemma bin_lp (m : ℕ) : OMA.S_mo_400698.binary (lp m) := by
  intro i j; unfold lp; split_ifs <;> simp

lemma irr_cyc (m : ℕ) : (cyc m).IsIrreducible :=
  irred_of_succ _ (fun i j => by unfold cyc; split_ifs <;> norm_num) (fun i => by simp [cyc])

lemma irr_sum (m : ℕ) : (cyc m + lp m).IsIrreducible :=
  irred_of_succ _ (fun i j => by simp only [Matrix.add_apply, cyc, lp]; split_ifs <;> norm_num)
    (fun i => by simp only [Matrix.add_apply, cyc, lp]; split_ifs <;> norm_num)

lemma disj (m : ℕ) : ∀ i j, lp m i j = 1 → cyc m i j = 0 := by
  intro i j h
  simp only [lp] at h
  split_ifs at h with h'
  · obtain ⟨rfl, rfl⟩ := h'
    simp [cyc]
  · simp at h

lemma card (m : ℕ) :
    Set.ncard {ij : Fin (m + 2) × Fin (m + 2) | lp m ij.1 ij.2 = 1} ≤ 1 := by
  have hsub : {ij : Fin (m + 2) × Fin (m + 2) | lp m ij.1 ij.2 = 1} ⊆
      {(Fin.last (m + 1), Fin.last (m + 1))} := by
    intro ij h
    simp only [Set.mem_ofPred_eq, lp] at h
    split_ifs at h with h'
    · simp [Prod.ext_iff, h']
    · simp at h
  calc _ ≤ Set.ncard {(Fin.last (m + 1), Fin.last (m + 1))} :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

lemma root_exists (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (h : C * Real.exp C < m + 2) :
    ∃ x : ℝ, 1 + C / (m + 2) < x ∧ x ^ (m + 2) = x ^ (m + 1) + 1 := by
  set a : ℝ := 1 + C / (m + 2) with ha
  have hn : (0 : ℝ) < m + 2 := by positivity
  have hq : 0 ≤ C / (m + 2) := by positivity
  have ha1 : 1 ≤ a := by linarith
  have hC' : C / (m + 2) ≤ 1 := by
    rw [div_le_one hn]; nlinarith [Real.add_one_le_exp C]
  have ha2 : a ≤ 2 := by linarith
  have hpow : a ^ (m + 1) ≤ Real.exp C := by
    calc a ^ (m + 1) ≤ a ^ (m + 2) := pow_le_pow_right₀ ha1 (by omega)
      _ ≤ (Real.exp (C / (m + 2))) ^ (m + 2) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (C / (m + 2))]) _
      _ = Real.exp C := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have hfa : a ^ (m + 2) - a ^ (m + 1) - 1 < 0 := by
    have e1 : a ^ (m + 2) - a ^ (m + 1) = a ^ (m + 1) * (C / (m + 2)) := by
      rw [pow_succ a (m + 1), ha]; ring
    rw [e1]
    have e2 : a ^ (m + 1) * (C / (m + 2)) ≤ Real.exp C * (C / (m + 2)) :=
      mul_le_mul_of_nonneg_right hpow hq
    have e3 : Real.exp C * (C / (m + 2)) < 1 := by
      rw [← mul_div_assoc, div_lt_one hn]; linarith
    linarith
  have hf2 : (0 : ℝ) ≤ 2 ^ (m + 2) - 2 ^ (m + 1) - 1 := by
    have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    rw [pow_succ (2 : ℝ) (m + 1)]; linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (m + 2) - x ^ (m + 1) - 1) (Set.Icc a 2) := by
    fun_prop
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc ha2 hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hfa.le, hf2⟩)
  simp only at hfx
  refine ⟨x, ?_, by linarith⟩
  rcases hx.1.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at hfx; linarith

end Mo400698

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro h
  obtain ⟨C, N, hC, hmain⟩ := h 1
  obtain ⟨m, hmN, hmC⟩ : ∃ m : ℕ, N ≤ m + 2 ∧ C * Real.exp C < m + 2 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C * Real.exp C)
    refine ⟨max N k, by omega, ?_⟩
    have : (k : ℝ) ≤ (max N k : ℕ) := by exact_mod_cast le_max_right N k
    linarith
  obtain ⟨x, hx1, hx⟩ := Mo400698.root_exists m C hC hmC
  have hx0 : 0 ≤ x := by
    have : 0 ≤ C / ((m : ℝ) + 2) := by positivity
    linarith
  have hA := hmain (m + 2) hmN (Mo400698.cyc m) (Mo400698.lp m) (Mo400698.bin_cyc m)
    (Mo400698.bin_lp m) (Mo400698.irr_cyc m) (Mo400698.irr_sum m) (Mo400698.disj m)
    (Mo400698.card m)
  have h1 := Mo400698.radius_cyc_le m
  have hv : (fun i : Fin (m + 2) => x ^ i.val) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have h2 := Mo400698.le_radius m x hx0
    (Mo400698.spec_of_eig _ _ x hv (Mo400698.eig m x hx))
  have h3 := (abs_le.mp hA).2
  push_cast at h3
  rw [mul_one] at h3
  linarith

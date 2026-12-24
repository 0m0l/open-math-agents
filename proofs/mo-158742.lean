import OMAStatements.S_mo_158742
import Mathlib

open OMA.S_mo_158742

namespace OMAMo158742Proof

/-! ### Part 1: Derived `sl_2` relations, parity commutation, and Casimir centrality -/

private lemma osp_sl2_rels {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {Γ e f h qp qm : Module.End K V} (hr : IsOsp12Rep Γ e f h qp qm) :
    (e * f - f * e = h ∧ h * e - e * h = (2 : K) • e ∧ h * f - f * h = -((2 : K) • f)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : e * (qm * qm) - (qm * qm) * e = (e * qm - qm * e) * qm + qm * (e * qm - qm * e) := by
      noncomm_ring
    rw [hr.qm_sq, hr.e_qm] at h1
    have h2 : -(e * f - f * e) = qp * qm + qm * qp := by
      calc -(e * f - f * e) = e * (-f) - (-f) * e := by noncomm_ring
        _ = qp * qm + qm * qp := h1
    rw [hr.anticomm_pm] at h2
    exact neg_injective h2
  · have h1 : h * (qp * qp) - (qp * qp) * h = (h * qp - qp * h) * qp + qp * (h * qp - qp * h) := by
      noncomm_ring
    rw [hr.qp_sq, hr.h_qp] at h1
    rw [h1, hr.qp_sq, two_smul]
  · have h1 : h * (qm * qm) - (qm * qm) * h = (h * qm - qm * h) * qm + qm * (h * qm - qm * h) := by
      noncomm_ring
    rw [hr.qm_sq, hr.h_qm] at h1
    have h2 : -(h * f - f * h) = (2 : K) • f := by
      calc -(h * f - f * h) = h * (-f) - (-f) * h := by noncomm_ring
        _ = (-qm) * qm + qm * (-qm) := h1
        _ = -(qm * qm) - qm * qm := by noncomm_ring
        _ = -(-f) - (-f) := by rw [hr.qm_sq]
        _ = (2 : K) • f := by rw [neg_neg, sub_neg_eq_add, two_smul]
    exact neg_injective (by rw [neg_neg]; exact h2)

private lemma osp_gamma_even {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {Γ e f h qp qm : Module.End K V} (hr : IsOsp12Rep Γ e f h qp qm) :
    Γ * e = e * Γ ∧ Γ * f = f * Γ ∧ Γ * h = h * Γ := by
  have hgqp : Γ * qp = -(qp * Γ) := by rw [hr.gamma_qp]; noncomm_ring
  have hgqm : Γ * qm = -(qm * Γ) := by rw [hr.gamma_qm]; noncomm_ring
  have he : Γ * e = e * Γ := by
    rw [← hr.qp_sq]
    calc Γ * (qp * qp) = (Γ * qp) * qp := by rw [mul_assoc]
      _ = -(qp * Γ) * qp := by rw [hgqp]
      _ = -qp * (Γ * qp) := by noncomm_ring
      _ = -qp * (-(qp * Γ)) := by rw [hgqp]
      _ = (qp * qp) * Γ := by noncomm_ring
  have hf : Γ * f = f * Γ := by
    have hneg : Γ * (-f) = (-f) * Γ := by
      rw [← hr.qm_sq]
      calc Γ * (qm * qm) = (Γ * qm) * qm := by rw [mul_assoc]
        _ = -(qm * Γ) * qm := by rw [hgqm]
        _ = -qm * (Γ * qm) := by noncomm_ring
        _ = -qm * (-(qm * Γ)) := by rw [hgqm]
        _ = (qm * qm) * Γ := by noncomm_ring
    exact neg_injective (by simpa [mul_neg, neg_mul] using hneg)
  have hh : Γ * h = h * Γ := by
    have hneg : Γ * (-h) = (-h) * Γ := by
      rw [← hr.anticomm_pm]
      calc Γ * (qp * qm + qm * qp) = (Γ * qp) * qm + (Γ * qm) * qp := by noncomm_ring
        _ = -(qp * Γ) * qm + -(qm * Γ) * qp := by rw [hgqp, hgqm]
        _ = -qp * (Γ * qm) - qm * (Γ * qp) := by noncomm_ring
        _ = -qp * (-(qm * Γ)) - qm * (-(qp * Γ)) := by rw [hgqp, hgqm]
        _ = (qp * qm + qm * qp) * Γ := by noncomm_ring
    exact neg_injective (by simpa [mul_neg, neg_mul] using hneg)
  exact ⟨he, hf, hh⟩

private lemma osp_casimir_comm {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {Γ e f h qp qm : Module.End K V} (hr : IsOsp12Rep Γ e f h qp qm) :
    let C := ospCasimir e f h qp qm
    C * Γ = Γ * C ∧ C * qp = qp * C ∧ C * qm = qm * C ∧
    C * e = e * C ∧ C * f = f * C ∧ C * h = h * C := by
  have ⟨hef, _, _⟩ := osp_sl2_rels hr
  have ⟨hge, hgf, hgh⟩ := osp_gamma_even hr
  have hgqp : Γ * qp = -(qp * Γ) := by rw [hr.gamma_qp]; noncomm_ring
  have hgqm : Γ * qm = -(qm * Γ) := by rw [hr.gamma_qm]; noncomm_ring
  have hC_alt1 : ospCasimir e f h qp qm = h * h + h + (4 : K) • (f * e) - (2 : K) • (qm * qp) := by
    unfold ospCasimir
    have hef' : e * f = f * e + h := eq_add_of_sub_eq' hef
    have hpm' : qp * qm = -h - qm * qp := eq_sub_of_add_eq hr.anticomm_pm
    rw [hef', hpm']
    simp only [show (4 : K) = 2 + 2 by norm_num, add_smul, smul_add, smul_sub, smul_neg, two_smul]
    abel
  have hC_alt2 : ospCasimir e f h qp qm = h * h - h + (4 : K) • (e * f) + (2 : K) • (qp * qm) := by
    unfold ospCasimir
    have hfe' : f * e = e * f - h := eq_sub_of_add_eq' (by rw [← hef]; abel)
    have hmp' : qm * qp = -h - qp * qm := eq_sub_of_add_eq (by rw [add_comm, hr.anticomm_pm])
    rw [hfe', hmp']
    simp only [show (4 : K) = 2 + 2 by norm_num, add_smul, smul_add, smul_sub, smul_neg, two_smul]
    abel
  have hCqp : ospCasimir e f h qp qm * qp = qp * ospCasimir e f h qp qm := by
    apply sub_eq_zero.mp
    rw [hC_alt1]
    have hhp : h * qp = qp * h + qp := eq_add_of_sub_eq' hr.h_qp
    have hep : e * qp = qp * e := sub_eq_zero.mp hr.e_qp
    have hfp : f * qp = qp * f + qm := eq_add_of_sub_eq' hr.f_qp
    have hpm : qp * qm = -h - qm * qp := eq_sub_of_add_eq hr.anticomm_pm
    have h1 : (h * h + h) * qp = qp * (h * h + h) + (2 : K) • (qp * h) + (2 : K) • qp := by
      calc (h * h + h) * qp = h * (h * qp) + h * qp := by noncomm_ring
        _ = h * (qp * h + qp) + (qp * h + qp) := by rw [hhp]
        _ = (h * qp) * h + h * qp + qp * h + qp := by noncomm_ring
        _ = (qp * h + qp) * h + (qp * h + qp) + qp * h + qp := by rw [hhp]
        _ = qp * (h * h + h) + (2 : K) • (qp * h) + (2 : K) • qp := by
          simp only [two_smul]; noncomm_ring
    have h2 : f * e * qp = qp * (f * e) + qm * e := by
      rw [mul_assoc, hep, ← mul_assoc, hfp]; noncomm_ring
    have h3 : qm * qp * qp - qp * (qm * qp) = (2 : K) • (qm * e) + qp * h + qp := by
      calc qm * qp * qp - qp * (qm * qp)
          = qm * (qp * qp) - (qp * qm) * qp := by noncomm_ring
        _ = qm * e - (-h - qm * qp) * qp := by rw [hr.qp_sq, hpm]
        _ = qm * e + h * qp + qm * (qp * qp) := by noncomm_ring
        _ = qm * e + (qp * h + qp) + qm * e := by rw [hhp, hr.qp_sq]
        _ = (2 : K) • (qm * e) + qp * h + qp := by simp only [two_smul]; abel
    calc (h * h + h + (4 : K) • (f * e) - (2 : K) • (qm * qp)) * qp -
         qp * (h * h + h + (4 : K) • (f * e) - (2 : K) • (qm * qp))
        = ((h * h + h) * qp - qp * (h * h + h)) +
          (4 : K) • (f * e * qp - qp * (f * e)) -
          (2 : K) • (qm * qp * qp - qp * (qm * qp)) := by
          simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
          abel
      _ = ((2 : K) • (qp * h) + (2 : K) • qp) +
          (4 : K) • (qm * e) -
          (2 : K) • ((2 : K) • (qm * e) + qp * h + qp) := by rw [h1, h2, h3]; abel
      _ = 0 := by simp only [show (4 : K) = 2 + 2 by norm_num, add_smul, smul_add, two_smul, neg_smul, one_smul]; abel
  have hCqm : ospCasimir e f h qp qm * qm = qm * ospCasimir e f h qp qm := by
    apply sub_eq_zero.mp
    rw [hC_alt2]
    have hhm : h * qm = qm * h - qm := eq_sub_of_add_eq' (by
      have hqm := hr.h_qm
      calc qm + h * qm = (h * qm - qm * h) + qm * h + qm := by abel
        _ = -qm + qm * h + qm := by rw [hqm]
        _ = qm * h := by abel)
    have hem : e * qm = qm * e + qp := eq_add_of_sub_eq' hr.e_qm
    have hfm : f * qm = qm * f := sub_eq_zero.mp hr.f_qm
    have hmp : qm * qp = -h - qp * qm := eq_sub_of_add_eq (by rw [add_comm, hr.anticomm_pm])
    have h1 : (h * h - h) * qm = qm * (h * h - h) - (2 : K) • (qm * h) + (2 : K) • qm := by
      calc (h * h - h) * qm = h * (h * qm) - h * qm := by noncomm_ring
        _ = h * (qm * h - qm) - (qm * h - qm) := by rw [hhm]
        _ = (h * qm) * h - h * qm - qm * h + qm := by noncomm_ring
        _ = (qm * h - qm) * h - (qm * h - qm) - qm * h + qm := by rw [hhm]
        _ = qm * (h * h - h) - (2 : K) • (qm * h) + (2 : K) • qm := by
          simp only [two_smul]; noncomm_ring
    have h2 : e * f * qm = qm * (e * f) + qp * f := by
      rw [mul_assoc, hfm, ← mul_assoc, hem]; noncomm_ring
    have h3 : qp * qm * qm - qm * (qp * qm) = -((2 : K) • (qp * f)) + qm * h - qm := by
      calc qp * qm * qm - qm * (qp * qm)
          = qp * (qm * qm) - (qm * qp) * qm := by noncomm_ring
        _ = qp * (-f) - (-h - qp * qm) * qm := by rw [hr.qm_sq, hmp]
        _ = -(qp * f) + h * qm + qp * (qm * qm) := by noncomm_ring
        _ = -(qp * f) + (qm * h - qm) + qp * (-f) := by rw [hhm, hr.qm_sq]
        _ = -((2 : K) • (qp * f)) + qm * h - qm := by simp only [two_smul]; noncomm_ring
    calc (h * h - h + (4 : K) • (e * f) + (2 : K) • (qp * qm)) * qm -
         qm * (h * h - h + (4 : K) • (e * f) + (2 : K) • (qp * qm))
        = ((h * h - h) * qm - qm * (h * h - h)) +
          (4 : K) • (e * f * qm - qm * (e * f)) +
          (2 : K) • (qp * qm * qm - qm * (qp * qm)) := by
          simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, neg_smul, one_smul]
          abel
      _ = (-(2 : K) • (qm * h) + (2 : K) • qm) +
          (4 : K) • (qp * f) +
          (2 : K) • (-((2 : K) • (qp * f)) + qm * h - qm) := by rw [h1, h2, h3]; simp only [neg_smul, one_smul]; abel
      _ = 0 := by simp only [show (4 : K) = 2 + 2 by norm_num, add_smul, smul_add, smul_sub, smul_neg, two_smul, neg_smul, one_smul]; abel
  have hCe : ospCasimir e f h qp qm * e = e * ospCasimir e f h qp qm := by
    let C := ospCasimir e f h qp qm
    change C * e = e * C
    have hCp : C * qp = qp * C := hCqp
    rw [← hr.qp_sq, ← mul_assoc, hCp, mul_assoc, hCp, ← mul_assoc]
  have hCf : ospCasimir e f h qp qm * f = f * ospCasimir e f h qp qm := by
    let C := ospCasimir e f h qp qm
    have hCm : C * qm = qm * C := hCqm
    have : C * (-f) = (-f) * C := by
      rw [← hr.qm_sq, ← mul_assoc, hCm, mul_assoc, hCm, ← mul_assoc]
    exact neg_injective (by simpa [mul_neg, neg_mul] using this)
  have hCh : ospCasimir e f h qp qm * h = h * ospCasimir e f h qp qm := by
    let C := ospCasimir e f h qp qm
    have hCp : C * qp = qp * C := hCqp
    have hCm : C * qm = qm * C := hCqm
    have : C * (-h) = (-h) * C := by
      rw [← hr.anticomm_pm, mul_add, add_mul, ← mul_assoc, hCp, mul_assoc, hCm,
        ← mul_assoc C qm qp, hCm, mul_assoc qm C qp, hCp, ← mul_assoc qm qp C, ← mul_assoc qp qm C]
    exact neg_injective (by simpa [mul_neg, neg_mul] using this)
  have hCΓ : ospCasimir e f h qp qm * Γ = Γ * ospCasimir e f h qp qm := by
    unfold ospCasimir
    have h1 : Γ * (qp * qm) = (qp * qm) * Γ := by
      calc Γ * (qp * qm) = (Γ * qp) * qm := by rw [mul_assoc]
        _ = -(qp * Γ) * qm := by rw [hgqp]
        _ = -qp * (Γ * qm) := by noncomm_ring
        _ = -qp * (-(qm * Γ)) := by rw [hgqm]
        _ = (qp * qm) * Γ := by noncomm_ring
    have h2 : Γ * (qm * qp) = (qm * qp) * Γ := by
      calc Γ * (qm * qp) = (Γ * qm) * qp := by rw [mul_assoc]
        _ = -(qm * Γ) * qp := by rw [hgqm]
        _ = -qm * (Γ * qp) := by noncomm_ring
        _ = -qm * (-(qp * Γ)) := by rw [hgqp]
        _ = (qm * qp) * Γ := by noncomm_ring
    simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [show h * h * Γ = Γ * (h * h) by rw [mul_assoc, ← hgh, ← mul_assoc, ← hgh, mul_assoc],
      show e * f * Γ = Γ * (e * f) by rw [mul_assoc, ← hgf, ← mul_assoc, ← hge, mul_assoc],
      show f * e * Γ = Γ * (f * e) by rw [mul_assoc, ← hge, ← mul_assoc, ← hgf, mul_assoc],
      h1, h2]
  exact ⟨hCΓ, hCqp, hCqm, hCe, hCf, hCh⟩

/-! ### `sl_2` weight chains and existence of a nonnegative integer highest weight over any `CharZero` field -/

private lemma sl2_h_epow {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {e h : Module.End K V} (hhe : h * e - e * h = (2 : K) • e)
    {v : V} {μ : K} (hv : h v = μ • v) (k : ℕ) :
    h ((e ^ k) v) = (μ + 2 * (k : K)) • (e ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hstep : h (e ((e ^ k) v)) = e (h ((e ^ k) v)) + (2 : K) • e ((e ^ k) v) := by
      have := congrArg (fun T : Module.End K V => T ((e ^ k) v)) hhe
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
      exact eq_add_of_sub_eq' this
    rw [hstep, ih, map_smul, ← add_smul]
    congr 1; push_cast; ring

private lemma sl2_h_fpow {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {f h : Module.End K V} (hhf : h * f - f * h = -((2 : K) • f))
    {v : V} {μ : K} (hv : h v = μ • v) (k : ℕ) :
    h ((f ^ k) v) = (μ - 2 * (k : K)) • (f ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hstep : h (f ((f ^ k) v)) = f (h ((f ^ k) v)) - (2 : K) • f ((f ^ k) v) := by
      have := congrArg (fun T : Module.End K V => T ((f ^ k) v)) hhf
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
        LinearMap.smul_apply] at this
      calc h (f ((f ^ k) v)) = (h (f ((f ^ k) v)) - f (h ((f ^ k) v))) + f (h ((f ^ k) v)) := by abel
        _ = -((2 : K) • f ((f ^ k) v)) + f (h ((f ^ k) v)) := by rw [this]
        _ = f (h ((f ^ k) v)) - (2 : K) • f ((f ^ k) v) := by abel
    rw [hstep, ih, map_smul, ← sub_smul]
    congr 1; push_cast; ring

private lemma sl2_e_fpow_succ {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {e f h : Module.End K V} (hef : e * f - f * e = h)
    (hhf : h * f - f * h = -((2 : K) • f))
    {v : V} {μ : K} (hv : h v = μ • v) (he0 : e v = 0) (k : ℕ) :
    e ((f ^ (k + 1)) v) = ((k + 1 : K) * (μ - (k : K))) • (f ^ k) v := by
  induction k with
  | zero =>
    have := congrArg (fun T : Module.End K V => T v) hef
    simp only [LinearMap.sub_apply, Module.End.mul_apply, he0, map_zero, sub_zero, hv] at this
    simpa using this
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hstep : e (f ((f ^ (k + 1)) v)) = f (e ((f ^ (k + 1)) v)) + h ((f ^ (k + 1)) v) := by
      have := congrArg (fun T : Module.End K V => T ((f ^ (k + 1)) v)) hef
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
      exact eq_add_of_sub_eq' this
    rw [hstep, ih, sl2_h_fpow hhf hv (k + 1), map_smul,
      show f ((f ^ k) v) = (f ^ (k + 1)) v by rw [pow_succ', Module.End.mul_apply], ← add_smul]
    congr 1; push_cast; ring

private lemma sl2_exists_nat_hwv {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {e f h : Module.End K V}
    (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : K) • e)
    (hhf : h * f - f * h = -((2 : K) • f)) (hne : Nontrivial V) :
    ∃ (n : ℕ) (v : V), v ≠ 0 ∧ h v = (n : K) • v ∧ e v = 0 := by
  -- First, for any field K', if h has an eigenvalue μ on a nontrivial fin-dim sl_2-module,
  -- then there is a highest weight n : ℕ that is an eigenvalue of h.
  have hnat_ev : ∀ {L W : Type} [Field L] [CharZero L] [IsAlgClosed L]
      [AddCommGroup W] [Module L W] [FiniteDimensional L W]
      {e' f' h' : Module.End L W},
      e' * f' - f' * e' = h' → h' * e' - e' * h' = (2 : L) • e' →
      h' * f' - f' * h' = -((2 : L) • f') → Nontrivial W →
      ∃ n : ℕ, ∃ w : W, w ≠ 0 ∧ h' w = (n : L) • w ∧ e' w = 0 := by
    intro L W _ _ _ _ _ _ e' f' h' hef' hhe' hhf' hnt
    classical
    have hspec := Module.End.exists_eigenvalue h'
    obtain ⟨μ, hμ⟩ := hspec
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hv0 : h' v0 = μ • v0 := (Module.End.mem_eigenspace_iff.mp hv0_mem)
    -- e'^k v0 cannot all be nonzero (distinct eigenvalues μ + 2k in finite-dim W)
    have hterm_e : ∃ k : ℕ, (e' ^ k) v0 ≠ 0 ∧ (e' ^ (k + 1)) v0 = 0 := by
      have hex0 : ∃ k : ℕ, (e' ^ k) v0 = 0 := by
        by_contra hall
        push Not at hall
        let d := Module.finrank L W
        let u : Fin (d + 1) → W := fun k => (e' ^ k.val) v0
        have hli : LinearIndependent L u :=
          Module.End.eigenvectors_linearIndependent' h' (fun k : Fin (d + 1) => μ + 2 * (k.val : L))
            (by intro a b hab; exact Fin.ext (by
                  have : (a.val : L) = (b.val : L) := by
                    have h2ne : (2 : L) ≠ 0 := by norm_num
                    exact mul_left_cancel₀ h2ne (add_left_cancel hab)
                  exact_mod_cast this))
            u
            (fun k => ⟨Module.End.mem_genEigenspace_one.mpr (sl2_h_epow hhe' hv0 k.val), hall k.val⟩)
        have := hli.fintype_card_le_finrank
        rw [Fintype.card_fin] at this
        omega
      let k0 := Nat.find hex0
      have hk0 : (e' ^ k0) v0 = 0 := Nat.find_spec hex0
      have hpos : 0 < k0 := Nat.pos_of_ne_zero fun h0 => by simp [h0, hv0_ne] at hk0
      refine ⟨k0 - 1, Nat.find_min hex0 (by omega), ?_⟩
      rwa [Nat.sub_add_cancel hpos]
    obtain ⟨k, hwk_ne, hwk_zero⟩ := hterm_e
    set w := (e' ^ k) v0
    set lam := μ + 2 * (k : L)
    have hw_h : h' w = lam • w := sl2_h_epow hhe' hv0 k
    have hw_e : e' w = 0 := by rwa [pow_succ', Module.End.mul_apply] at hwk_zero
    have hterm_f : ∃ m : ℕ, (f' ^ m) w ≠ 0 ∧ (f' ^ (m + 1)) w = 0 := by
      have hex0 : ∃ m : ℕ, (f' ^ m) w = 0 := by
        by_contra hall
        push Not at hall
        let d := Module.finrank L W
        have hli : LinearIndependent L (fun m : Fin (d + 1) => (f' ^ m.val) w) :=
          Module.End.eigenvectors_linearIndependent' h' (fun m : Fin (d + 1) => lam - 2 * (m.val : L))
            (by intro a b hab; exact Fin.ext (by
                  have : (a.val : L) = (b.val : L) := by
                    have h2ne : (2 : L) ≠ 0 := by norm_num
                    exact mul_left_cancel₀ h2ne (by linear_combination -hab)
                  exact_mod_cast this))
            (fun m : Fin (d + 1) => (f' ^ m.val) w)
            (fun m => ⟨Module.End.mem_genEigenspace_one.mpr (sl2_h_fpow hhf' hw_h m.val), hall m.val⟩)
        have := hli.fintype_card_le_finrank
        rw [Fintype.card_fin] at this
        omega
      let m0 := Nat.find hex0
      have hm0 : (f' ^ m0) w = 0 := Nat.find_spec hex0
      have hpos : 0 < m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0, hwk_ne] at hm0
      refine ⟨m0 - 1, Nat.find_min hex0 (by omega), ?_⟩
      rwa [Nat.sub_add_cancel hpos]
    obtain ⟨m, hfm_ne, hfm_zero⟩ := hterm_f
    have hcalc := sl2_e_fpow_succ hef' hhf' hw_h hw_e m
    rw [hfm_zero, map_zero] at hcalc
    have hcoeff : ((m + 1 : L) * (lam - (m : L))) = 0 := by
      by_contra hne0
      have := congrArg (fun x : W => ((m + 1 : L) * (lam - (m : L)))⁻¹ • x) hcalc.symm
      rw [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at this
      exact hfm_ne this
    have hm1_ne : (m + 1 : L) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hlam : lam = (m : L) := sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left hm1_ne)
    exact ⟨m, w, hwk_ne, by rwa [← hlam], hw_e⟩
  -- Pull back an integer eigenvalue from AlgebraicClosure K via baseChange and det!
  let Kbar := AlgebraicClosure K
  let b := Module.finBasis K V
  let d := Module.finrank K V
  let M : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix b b h
  let Me : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix b b e
  let Mf : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix b b f
  let ι : K →+* Kbar := algebraMap K Kbar
  let M' : Matrix (Fin d) (Fin d) Kbar := M.map ι
  let Me' : Matrix (Fin d) (Fin d) Kbar := Me.map ι
  let Mf' : Matrix (Fin d) (Fin d) Kbar := Mf.map ι
  have hnt' : Nontrivial (Fin d → Kbar) := by
    have hd : 0 < d := Module.finrank_pos
    exact ⟨0, Pi.single ⟨0, hd⟩ 1, fun h0 => by
      have := congrFun h0 ⟨0, hd⟩; simp at this⟩
  have hrel_ef : Me' * Mf' - Mf' * Me' = M' := by
    have h0 : Me * Mf - Mf * Me = M := by
      have := congrArg (LinearMap.toMatrix b b) hef
      simpa [map_sub, LinearMap.toMatrix_mul, Me, Mf, M] using this
    rw [show M' = M.map ι from rfl, ← h0]; ext i j; simp [Me', Mf', Matrix.mul_apply, map_sum, map_mul, map_sub]
  have hrel_he : M' * Me' - Me' * M' = (2 : Kbar) • Me' := by
    have h0 : M * Me - Me * M = (2 : K) • Me := by
      have := congrArg (LinearMap.toMatrix b b) hhe
      simpa [map_sub, map_smul, LinearMap.toMatrix_mul, Me, M] using this
    have hmap := congrArg (Matrix.map · ι) h0
    ext i j
    have hij := congrArg (fun A => A i j) hmap
    simpa [Me', M', Matrix.mul_apply, map_sum, map_mul, map_sub, map_ofNat] using hij
  have hrel_hf : M' * Mf' - Mf' * M' = -((2 : Kbar) • Mf') := by
    have h0 : M * Mf - Mf * M = -((2 : K) • Mf) := by
      have := congrArg (LinearMap.toMatrix b b) hhf
      simpa [map_sub, map_neg, map_smul, LinearMap.toMatrix_mul, Mf, M] using this
    have hmap := congrArg (Matrix.map · ι) h0
    ext i j
    have hij := congrArg (fun A => A i j) hmap
    simpa [Mf', M', Matrix.mul_apply, map_sum, map_mul, map_sub, map_neg, map_ofNat] using hij
  obtain ⟨m0, w0, hw0_ne, hw0_h, _⟩ := hnat_ev
    (e' := Matrix.toLin' Me') (f' := Matrix.toLin' Mf') (h' := Matrix.toLin' M')
    (by simp only [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← map_sub, hrel_ef])
    (by simp only [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← map_sub, hrel_he, map_smul])
    (by rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, hrel_hf]
        ext x i
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, two_smul])
    hnt'
  have hdet0 : (M - (m0 : K) • (1 : Matrix (Fin d) (Fin d) K)).det = 0 := by
    apply ι.injective
    rw [map_zero, ι.map_det]
    have hmeq : (M - (m0 : K) • 1).map ι = M' - (m0 : Kbar) • 1 := by
      ext i j; simp only [M', Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, map_sub, map_mul, map_natCast]
      split_ifs <;> simp
    change ((M - (m0 : K) • 1).map ι).det = 0
    rw [hmeq]
    by_contra hd_ne
    have hmul0 : (M' - (m0 : Kbar) • 1).mulVec w0 = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact sub_eq_zero.mpr hw0_h
    have : w0 = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd_ne hmul0
    exact hw0_ne this
  have hker_ne : ∃ v : V, v ≠ 0 ∧ h v = (m0 : K) • v := by
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : V := b.equivFun.symm u
    refine ⟨v, fun hv => hu_ne (by
      have := congrArg b.equivFun hv
      rw [LinearEquiv.apply_symm_apply, map_zero] at this; exact this), ?_⟩
    have h1 : (M - (m0 : K) • 1).mulVec u = 0 := hu0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    apply b.equivFun.injective
    rw [map_smul]
    change b.equivFun (h v) = (m0 : K) • b.equivFun v
    rw [show b.equivFun (h v) = M.mulVec (b.equivFun v) by
      simpa [M] using (LinearMap.toMatrix_mulVec_repr b b h v).symm]
    rw [show b.equivFun v = u from b.equivFun.apply_symm_apply u]
    exact h1
  -- Take the maximal integer eigenvalue of h on V
  classical
  have hfin : ∃ N : ℕ, ∀ n : ℕ, (∃ v : V, v ≠ 0 ∧ h v = (n : K) • v) → n ≤ N := by
    by_contra hnb
    push Not at hnb
    have hex_seq : ∀ r : ℕ, ∃ S : Finset ℕ, S.card = r ∧
        ∀ n ∈ S, ∃ v : V, v ≠ 0 ∧ h v = (n : K) • v := by
      intro r
      induction r with
      | zero => exact ⟨∅, rfl, by simp⟩
      | succ r ih =>
        obtain ⟨S, hScard, hS⟩ := ih
        obtain ⟨n, hn_ev, hn_gt⟩ := hnb (S.sup id)
        have hn_not : n ∉ S := fun hm => by
          have : n ≤ S.sup id := Finset.le_sup (f := id) hm; omega
        refine ⟨insert n S, by rw [Finset.card_insert_of_notMem hn_not, hScard], ?_⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hn_ev
        · exact hS a ha'
    obtain ⟨S, hScard, hS⟩ := hex_seq (d + 1)
    choose fv hfv_ne hfv_h using fun a : S => hS a.1 a.2
    have hli : LinearIndependent K fv :=
      Module.End.eigenvectors_linearIndependent' h (fun a : S => (a.1 : K))
        (fun a b hab => Subtype.ext (Nat.cast_injective hab))
        fv
        (fun a => ⟨Module.End.mem_genEigenspace_one.mpr (hfv_h a), hfv_ne a⟩)
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hScard] at this
    omega
  obtain ⟨N, hN⟩ := hfin
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun n => ∃ v : V, v ≠ 0 ∧ h v = (n : K) • v
  have hSne : S.Nonempty := ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hN m0 hker_ne; omega), hker_ne⟩⟩
  let nmax := S.max' hSne
  have hmax_ev : ∃ v : V, v ≠ 0 ∧ h v = (nmax : K) • v := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  obtain ⟨v, hv_ne, hv_h⟩ := hmax_ev
  have hv_e : e v = 0 := by
    by_contra he_ne
    have hhe_v : h (e v) = ((nmax + 2 : ℕ) : K) • e v := by
      have := sl2_h_epow hhe hv_h 1
      simpa [Nat.cast_add] using this
    have hle := hN (nmax + 2) ⟨e v, he_ne, hhe_v⟩
    have hmem : nmax + 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨e v, he_ne, hhe_v⟩⟩
    have := Finset.le_max' S (nmax + 2) hmem
    omega
  exact ⟨nmax, v, hv_ne, hv_h, hv_e⟩

/-! ### Part 3: Casimir eigenvalue on irreducible `osp(1|2)`-supermodules -/

private lemma osp_irred_casimir {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Γ e f h qp qm : Module.End K V}
    (hr : IsOsp12Rep Γ e f h qp qm) (hne : Nontrivial V)
    (hirr : ∀ U : Submodule K V, IsOsp12Sub Γ e f h qp qm U → U = ⊥ ∨ U = ⊤) :
    ∃ n : ℕ,
      ospCasimir e f h qp qm = ((n * (n + 1) : ℕ) : K) • (1 : Module.End K V) ∧
      (n = 0 ↔ Module.finrank K V = 1 ∧ e = 0 ∧ f = 0 ∧ h = 0 ∧ qp = 0 ∧ qm = 0) := by
  have ⟨hef, hhe, hhf⟩ := osp_sl2_rels hr
  have ⟨hCΓ, hCqp, hCqm, hCe, hCf, hCh⟩ := osp_casimir_comm hr
  obtain ⟨n, v, hv_ne, hv_h, hv_e⟩ := sl2_exists_nat_hwv hef hhe hhf hne
  -- Take a maximal natural-number weight vector so qp v = 0 as well!
  have hmax_osp : ∃ (m : ℕ) (w : V), w ≠ 0 ∧ h w = (m : K) • w ∧ e w = 0 ∧ qp w = 0 := by
    by_cases hqp0 : qp v = 0
    · exact ⟨n, v, hv_ne, hv_h, hv_e, hqp0⟩
    · refine ⟨n + 1, qp v, hqp0, ?_, ?_, ?_⟩
      · have := congrArg (fun T : Module.End K V => T v) hr.h_qp
        simp only [LinearMap.sub_apply, Module.End.mul_apply, hv_h, map_smul] at this
        have := eq_add_of_sub_eq this
        rw [this, show qp v + (n : K) • qp v = (1 : K) • qp v + (n : K) • qp v by simp, ← add_smul]
        congr 1; push_cast; ring
      · have := congrArg (fun T : Module.End K V => T v) hr.e_qp
        simp only [LinearMap.sub_apply, Module.End.mul_apply, hv_e, map_zero, sub_zero] at this
        exact this
      · rw [← Module.End.mul_apply, hr.qp_sq, hv_e]
  obtain ⟨m, w, hw_ne, hw_h, hw_e, hw_qp⟩ := hmax_osp
  have hC_alt : ospCasimir e f h qp qm = h * h + h + (4 : K) • (f * e) - (2 : K) • (qm * qp) := by
    unfold ospCasimir
    have hef' : e * f = f * e + h := eq_add_of_sub_eq' hef
    have hpm' : qp * qm = -h - qm * qp := eq_sub_of_add_eq hr.anticomm_pm
    rw [hef', hpm']
    simp only [show (4 : K) = 2 + 2 by norm_num, add_smul, smul_add, smul_sub, smul_neg, two_smul]
    abel
  have hCw : ospCasimir e f h qp qm w = ((m * (m + 1) : ℕ) : K) • w := by
    rw [hC_alt]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, hw_e, hw_qp, map_zero, smul_zero, add_zero, sub_zero, hw_h, map_smul,
      smul_smul, ← add_smul]
    congr 1; push_cast; ring
  let lam : K := ((m * (m + 1) : ℕ) : K)
  let Ksub : Submodule K V := LinearMap.ker (ospCasimir e f h qp qm - lam • (1 : Module.End K V))
  have hKsub_inv : IsOsp12Sub Γ e f h qp qm Ksub := by
    have hcomm : ∀ T : Module.End K V, ospCasimir e f h qp qm * T = T * ospCasimir e f h qp qm →
        ∀ u ∈ Ksub, T u ∈ Ksub := fun T hT u hu => by
      have hu0 : ospCasimir e f h qp qm u = lam • u := by
        simpa [Ksub, LinearMap.mem_ker, sub_eq_zero] using hu
      show (ospCasimir e f h qp qm - lam • 1) (T u) = 0
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        ← Module.End.mul_apply, hT, Module.End.mul_apply, hu0, map_smul, sub_self]
    exact ⟨hcomm Γ hCΓ, hcomm e hCe, hcomm f hCf, hcomm h hCh, hcomm qp hCqp, hcomm qm hCqm⟩
  have hKsub_ne : Ksub ≠ ⊥ := by
    intro hb
    have hw_mem : w ∈ Ksub := by
      show (ospCasimir e f h qp qm - lam • 1) w = 0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hCw, lam, sub_self]
    rw [hb] at hw_mem
    exact hw_ne hw_mem
  have hKsub_top : Ksub = ⊤ := (hirr Ksub hKsub_inv).resolve_left hKsub_ne
  have hCeq : ospCasimir e f h qp qm = lam • (1 : Module.End K V) := by
    ext u
    have hu : u ∈ Ksub := hKsub_top ▸ Submodule.mem_top
    simpa [Ksub, LinearMap.mem_ker, sub_eq_zero] using hu
  refine ⟨m, hCeq, ?_⟩
  constructor
  · intro hm0
    subst hm0
    classical
    have hw_h0 : h w = 0 := by simpa using hw_h
    have hw_f0 : f w = 0 := by
      by_contra hf_ne
      have hex_f : ∃ k : ℕ, (f ^ k) w ≠ 0 ∧ (f ^ (k + 1)) w = 0 := by
        have hex0 : ∃ k : ℕ, (f ^ k) w = 0 := by
          by_contra hall; push Not at hall
          let d := Module.finrank K V
          have hli : LinearIndependent K (fun k : Fin (d + 1) => (f ^ k.val) w) :=
            Module.End.eigenvectors_linearIndependent' h (fun k : Fin (d + 1) => -(2 * (k.val : K)))
              (fun a b hab => Fin.ext (by
                have h2 : (2 : K) ≠ 0 := by norm_num
                exact_mod_cast mul_left_cancel₀ h2 (neg_injective hab)))
              (fun k : Fin (d + 1) => (f ^ k.val) w)
              (fun k => ⟨by simpa using sl2_h_fpow hhf (show h w = (0 : K) • w by simpa using hw_h0) k.val, hall k.val⟩)
          have := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at this; omega
        let k0 := Nat.find hex0
        have hk0 : (f ^ k0) w = 0 := Nat.find_spec hex0
        have hpos : 0 < k0 := Nat.pos_of_ne_zero fun h0 => by simp [h0, hw_ne] at hk0
        exact ⟨k0 - 1, Nat.find_min hex0 (by omega), by rwa [Nat.sub_add_cancel hpos]⟩
      obtain ⟨k, hfk_ne, hfk_zero⟩ := hex_f
      have hcalc := sl2_e_fpow_succ hef hhf (show h w = (0 : K) • w by simpa using hw_h0) hw_e k
      rw [hfk_zero, map_zero] at hcalc
      have hcoeff : ((k + 1 : K) * (0 - (k : K))) = 0 := by
        by_contra hne0
        have := congrArg (fun x : V => ((k + 1 : K) * (0 - (k : K)))⁻¹ • x) hcalc.symm
        rw [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at this
        exact hfk_ne this
      have hk0 : k = 0 := by
        have hk1 : (k + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have : (k : K) = 0 := by
          have := (mul_eq_zero.mp hcoeff).resolve_left hk1; linear_combination -this
        exact_mod_cast this
      subst hk0; simp at hfk_zero; exact hf_ne hfk_zero
    have hw_qm0 : qm w = 0 := by
      by_contra hqm_ne
      have h1 : e (qm w) = 0 := by
        have := eq_add_of_sub_eq' (congrArg (fun T : Module.End K V => T w) hr.e_qm)
        simpa [hw_e, hw_qp] using this
      have h2 : h (qm w) = (-1 : K) • qm w := by
        have := congrArg (fun T : Module.End K V => T w) hr.h_qm
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, hw_h0, map_zero, sub_zero] at this
        simpa using this
      have hex_f : ∃ k : ℕ, (f ^ k) (qm w) ≠ 0 ∧ (f ^ (k + 1)) (qm w) = 0 := by
        have hex0 : ∃ k : ℕ, (f ^ k) (qm w) = 0 := by
          by_contra hall; push Not at hall
          let d := Module.finrank K V
          have hli : LinearIndependent K (fun k : Fin (d + 1) => (f ^ k.val) (qm w)) :=
            Module.End.eigenvectors_linearIndependent' h (fun k : Fin (d + 1) => -1 - 2 * (k.val : K))
              (fun a b hab => Fin.ext (by
                have h2 : (2 : K) ≠ 0 := by norm_num
                have : (a.val : K) = (b.val : K) := mul_left_cancel₀ h2 (by linear_combination -hab)
                exact Nat.cast_injective this))
              (fun k : Fin (d + 1) => (f ^ k.val) (qm w))
              (fun k => ⟨Module.End.mem_genEigenspace_one.mpr (sl2_h_fpow hhf h2 k.val), hall k.val⟩)
          have := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at this; omega
        let k0 := Nat.find hex0
        have hk0 : (f ^ k0) (qm w) = 0 := Nat.find_spec hex0
        have hpos : 0 < k0 := Nat.pos_of_ne_zero fun h0 => by simp [h0, hqm_ne] at hk0
        exact ⟨k0 - 1, Nat.find_min hex0 (by omega), by rwa [Nat.sub_add_cancel hpos]⟩
      obtain ⟨k, hfk_ne, hfk_zero⟩ := hex_f
      have hcalc := sl2_e_fpow_succ hef hhf h2 h1 k
      rw [hfk_zero, map_zero] at hcalc
      have hcoeff : ((k + 1 : K) * (-1 - (k : K))) ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · exact_mod_cast Nat.succ_ne_zero k
        · intro hz; have : ((k + 1 : ℕ) : K) = ((0 : ℕ) : K) := by push_cast; linear_combination -hz
          exact Nat.succ_ne_zero k (Nat.cast_injective this)
      have := congrArg (fun x : V => ((k + 1 : K) * (-1 - (k : K)))⁻¹ • x) hcalc.symm
      rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul, smul_zero] at this
      exact hfk_ne this
    -- Use Γ-homogeneous component of w to build a 1D Γ-invariant trivial osp(1|2)-submodule!
    let wp := w + Γ w
    let wm := w - Γ w
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hwp_ne_or : wp ≠ 0 ∨ wm ≠ 0 := by
      by_contra hboth; push Not at hboth
      have : (2 : K) • w = 0 := by
        calc (2 : K) • w = wp + wm := by simp only [wp, wm]; module
          _ = 0 := by rw [hboth.1, hboth.2, add_zero]
      exact hw_ne ((smul_eq_zero.mp this).resolve_left h2ne)
    have hΓ_kill : ∀ T : Module.End K V, (T * Γ = Γ * T ∨ T * Γ = -(Γ * T)) → T w = 0 →
        T wp = 0 ∧ T wm = 0 := fun T hT hTw => by
      have hTΓ : T (Γ w) = 0 := by
        rcases hT with hc | ha
        · rw [← Module.End.mul_apply, hc, Module.End.mul_apply, hTw, map_zero]
        · rw [← Module.End.mul_apply, ha, LinearMap.neg_apply, Module.End.mul_apply, hTw, map_zero, neg_zero]
      exact ⟨by simp [wp, map_add, hTw, hTΓ], by simp [wm, map_sub, hTw, hTΓ]⟩
    have ⟨hge, hgf, hgh⟩ := osp_gamma_even hr
    have hkill_all : ∃ u : V, u ≠ 0 ∧ (Γ u = u ∨ Γ u = -u) ∧
        e u = 0 ∧ f u = 0 ∧ h u = 0 ∧ qp u = 0 ∧ qm u = 0 := by
      rcases hwp_ne_or with hp | hm'
      · refine ⟨wp, hp, Or.inl ?_,
          (hΓ_kill e (Or.inl hge.symm) hw_e).1, (hΓ_kill f (Or.inl hgf.symm) hw_f0).1,
          (hΓ_kill h (Or.inl hgh.symm) hw_h0).1,
          (hΓ_kill qp (Or.inr (by rw [hr.gamma_qp]; noncomm_ring)) hw_qp).1,
          (hΓ_kill qm (Or.inr (by rw [hr.gamma_qm]; noncomm_ring)) hw_qm0).1⟩
        simp only [wp, map_add, ← Module.End.mul_apply, hr.gamma_sq, Module.End.one_apply, add_comm]
      · refine ⟨wm, hm', Or.inr ?_,
          (hΓ_kill e (Or.inl hge.symm) hw_e).2, (hΓ_kill f (Or.inl hgf.symm) hw_f0).2,
          (hΓ_kill h (Or.inl hgh.symm) hw_h0).2,
          (hΓ_kill qp (Or.inr (by rw [hr.gamma_qp]; noncomm_ring)) hw_qp).2,
          (hΓ_kill qm (Or.inr (by rw [hr.gamma_qm]; noncomm_ring)) hw_qm0).2⟩
        simp only [wm, map_sub, ← Module.End.mul_apply, hr.gamma_sq, Module.End.one_apply]; abel
    obtain ⟨u, hu_ne, huΓ, hue, huf, huh, huqp, huqm⟩ := hkill_all
    let L : Submodule K V := K ∙ u
    have hLinv : IsOsp12Sub Γ e f h qp qm L := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro x hx; rw [Submodule.mem_span_singleton] at hx; rcases hx with ⟨c, rfl⟩; rw [map_smul]
      · rcases huΓ with h1 | h1 <;> rw [h1]
        · exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u))
        · rw [smul_neg]; exact Submodule.neg_mem _ (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u)))
      · rw [hue, smul_zero]; exact Submodule.zero_mem _
      · rw [huf, smul_zero]; exact Submodule.zero_mem _
      · rw [huh, smul_zero]; exact Submodule.zero_mem _
      · rw [huqp, smul_zero]; exact Submodule.zero_mem _
      · rw [huqm, smul_zero]; exact Submodule.zero_mem _
    have hLtop : L = ⊤ := (hirr L hLinv).resolve_left (by
      intro hb; have : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
      rw [hb] at this; exact hu_ne this)
    have hfin1 : Module.finrank K V = 1 := by
      rw [← finrank_top K V, ← hLtop, finrank_span_singleton hu_ne]
    have hkill_op : ∀ T : Module.End K V, T u = 0 → T = 0 := fun T hTu => by
      ext x
      have hx : x ∈ L := hLtop ▸ Submodule.mem_top
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      simp [map_smul, hTu]
    exact ⟨hfin1, hkill_op e hue, hkill_op f huf, hkill_op h huh, hkill_op qp huqp, hkill_op qm huqm⟩
  · rintro ⟨_, he0, hf0, hh0, hqp0, hqm0⟩
    have : ospCasimir e f h qp qm = 0 := by simp [ospCasimir, he0, hf0, hh0, hqp0, hqm0]
    rw [this] at hCeq
    have hne1 : (1 : Module.End K V) ≠ 0 := by
      intro h1; obtain ⟨x, y, hxy⟩ := hne
      have hx := congrArg (fun T : Module.End K V => T x) h1
      have hy := congrArg (fun T : Module.End K V => T y) h1
      simp at hx hy; exact hxy (hx.trans hy.symm)
    have hlam0 : lam = 0 := by
      by_contra hnz
      have := congrArg (fun T : Module.End K V => lam⁻¹ • T) hCeq
      rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] at this
      exact hne1 this.symm
    have hmul0 : m * (m + 1) = 0 := Nat.cast_eq_zero.mp hlam0
    rcases mul_eq_zero.mp hmul0 with rfl | h1
    · rfl
    · omega

/-! ### Part 2: Complete reducibility of finite-dimensional `osp(1|2)`-supermodules -/

private lemma osp_codim1_step {K E : Type} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {Γ e f h qp qm : Module.End K E} (hr : IsOsp12Rep Γ e f h qp qm)
    (W : Submodule K E) (hW : IsOsp12Sub Γ e f h qp qm W)
    (hcodim : Module.finrank K E = Module.finrank K W + 1)
    (htriv : ∀ v : E, e v ∈ W ∧ f v ∈ W ∧ h v ∈ W ∧ qp v ∈ W ∧ qm v ∈ W) :
    ∃ U : Submodule K E, IsOsp12Sub Γ e f h qp qm U ∧ IsCompl W U := by
  suffices hmain : ∀ (d : ℕ) (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (Γ e f h qp qm : Module.End K E), IsOsp12Rep Γ e f h qp qm →
      ∀ (W : Submodule K E), Module.finrank K W = d → IsOsp12Sub Γ e f h qp qm W →
      Module.finrank K E = Module.finrank K W + 1 →
      (∀ v : E, e v ∈ W ∧ f v ∈ W ∧ h v ∈ W ∧ qp v ∈ W ∧ qm v ∈ W) →
      ∃ U : Submodule K E, IsOsp12Sub Γ e f h qp qm U ∧ IsCompl W U by
    exact hmain (Module.finrank K W) E Γ e f h qp qm hr W rfl hW hcodim htriv
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro E _ _ _ Γ e f h qp qm hr W hWd hW hcodim htriv
    by_cases hd0 : d = 0
    · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (hWd.trans hd0)
      subst hWbot
      exact ⟨⊤, ⟨fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top,
        fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top,
        fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top⟩, isCompl_bot_top⟩
    · by_cases hWirr : ∀ U : Submodule K E, IsOsp12Sub Γ e f h qp qm U → U ≤ W → U = ⊥ ∨ U = W
      · -- Restrict to W
        let rest := fun (T : Module.End K E) (hT : ∀ v ∈ W, T v ∈ W) => T.restrict hT
        have hrW : IsOsp12Rep (rest Γ hW.1) (rest e hW.2.1) (rest f hW.2.2.1)
            (rest h hW.2.2.2.1) (rest qp hW.2.2.2.2.1) (rest qm hW.2.2.2.2.2) := by
          constructor <;> (ext x; try simp only [rest, Module.End.mul_apply, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.neg_apply, Module.End.one_apply, LinearMap.zero_apply,
            LinearMap.restrict_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
            Submodule.coe_zero])
          · exact congrArg (fun T : Module.End K E => T x.1) hr.gamma_sq
          · exact congrArg (fun T : Module.End K E => T x.1) hr.gamma_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.gamma_qm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.qp_sq
          · exact congrArg (fun T : Module.End K E => T x.1) hr.qm_sq
          · exact congrArg (fun T : Module.End K E => T x.1) hr.anticomm_pm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.h_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.h_qm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.e_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.e_qm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.f_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.f_qm
        have hWnt : Nontrivial W := by
          have : 0 < Module.finrank K W := by omega
          exact Module.nontrivial_of_finrank_pos this
        have hWirr' : ∀ U' : Submodule K W,
            IsOsp12Sub (rest Γ hW.1) (rest e hW.2.1) (rest f hW.2.2.1)
              (rest h hW.2.2.2.1) (rest qp hW.2.2.2.2.1) (rest qm hW.2.2.2.2.2) U' →
            U' = ⊥ ∨ U' = ⊤ := fun U' hU' => by
          let U : Submodule K E := U'.map W.subtype
          have hUle : U ≤ W := by rintro _ ⟨x, _, rfl⟩; exact x.2
          have hUinv : IsOsp12Sub Γ e f h qp qm U := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'.1 x hx, rfl⟩
            · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'.2.1 x hx, rfl⟩
            · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'.2.2.1 x hx, rfl⟩
            · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'.2.2.2.1 x hx, rfl⟩
            · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'.2.2.2.2.1 x hx, rfl⟩
            · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'.2.2.2.2.2 x hx, rfl⟩
          rcases hWirr U hUinv hUle with hb | ht
          · left; ext x; constructor
            · intro hx; have : (x : E) ∈ U := ⟨x, hx, rfl⟩; rw [hb] at this; exact Subtype.ext this
            · rintro rfl; exact Submodule.zero_mem _
          · right; ext x; constructor
            · intro _; exact Submodule.mem_top
            · intro _; have : (x : E) ∈ U := by rw [ht]; exact x.2
              rcases this with ⟨y, hy, hyx⟩
              have heq : y = x := Subtype.ext hyx
              exact heq ▸ hy
        obtain ⟨n, hCW, htriv_iff⟩ := osp_irred_casimir hrW hWnt hWirr'
        by_cases hn0 : n = 0
        · obtain ⟨hW1, heW0, hfW0, hhW0, hqpW0, hqmW0⟩ := htriv_iff.mp hn0
          -- All operators vanish on W and map E into W, so pairwise products = 0!
          have hprod0 : ∀ (A B : Module.End K E), (∀ w ∈ W, A w = 0) → (∀ v, B v ∈ W) → A * B = 0 :=
            fun A B hA hB => by ext v; exact hA (B v) (hB v)
          have heW' : ∀ w ∈ W, e w = 0 := fun w hw => congrArg Subtype.val (congrArg (fun T => T ⟨w, hw⟩) heW0)
          have hfW' : ∀ w ∈ W, f w = 0 := fun w hw => congrArg Subtype.val (congrArg (fun T => T ⟨w, hw⟩) hfW0)
          have hhW' : ∀ w ∈ W, h w = 0 := fun w hw => congrArg Subtype.val (congrArg (fun T => T ⟨w, hw⟩) hhW0)
          have hqpW' : ∀ w ∈ W, qp w = 0 := fun w hw => congrArg Subtype.val (congrArg (fun T => T ⟨w, hw⟩) hqpW0)
          have hqmW' : ∀ w ∈ W, qm w = 0 := fun w hw => congrArg Subtype.val (congrArg (fun T => T ⟨w, hw⟩) hqmW0)
          have hh0 : h = 0 := by
            have := hr.anticomm_pm
            rw [hprod0 qp qm hqpW' (fun v => (htriv v).2.2.2.2),
                hprod0 qm qp hqmW' (fun v => (htriv v).2.2.2.1), add_zero] at this
            exact neg_eq_zero.mp this.symm
          have hqp0 : qp = 0 := by have := hr.h_qp; simp [hh0] at this; exact this.symm
          have hqm0 : qm = 0 := by have := hr.h_qm; simp [hh0] at this; exact this
          have he0 : e = 0 := by have := hr.qp_sq; simp [hqp0] at this; exact this.symm
          have hf0 : f = 0 := by have := hr.qm_sq; simp [hqm0] at this; exact this
          -- Pick a Γ-invariant 1D complement to W!
          obtain ⟨v0, hv0_not⟩ : ∃ v0 : E, v0 ∉ W := by
            by_contra hall; push Not at hall
            have htop : W = ⊤ := eq_top_iff.mpr fun x _ => hall x
            rw [htop, finrank_top] at hcodim; omega
          let vp := v0 + Γ v0; let vm := v0 - Γ v0
          have h2ne : (2 : K) ≠ 0 := by norm_num
          have hpick : ∃ u : E, u ∉ W ∧ (Γ u = u ∨ Γ u = -u) := by
            by_cases hp : vp ∉ W
            · exact ⟨vp, hp, Or.inl (by simp only [vp, map_add, ← Module.End.mul_apply, hr.gamma_sq, Module.End.one_apply, add_comm])⟩
            · push Not at hp
              have hm : vm ∉ W := fun hmW => by
                have hsum : vp + vm ∈ W := W.add_mem hp hmW
                have : vp + vm = (2 : K) • v0 := by simp only [vp, vm]; module
                rw [this] at hsum
                exact hv0_not (by simpa [smul_smul, inv_mul_cancel₀ h2ne] using W.smul_mem (2 : K)⁻¹ hsum)
              exact ⟨vm, hm, Or.inr (by simp only [vm, map_sub, ← Module.End.mul_apply, hr.gamma_sq, Module.End.one_apply]; abel)⟩
          obtain ⟨u, hu_not, huΓ⟩ := hpick
          let U : Submodule K E := K ∙ u
          have hU_inv : IsOsp12Sub Γ e f h qp qm U := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx; rw [Submodule.mem_span_singleton] at hx; rcases hx with ⟨c, rfl⟩
              rw [map_smul]; rcases huΓ with h1 | h1 <;> rw [h1]
              · exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u))
              · rw [smul_neg]; exact Submodule.neg_mem _ (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u)))
            · intro x _; simp [he0]
            · intro x _; simp [hf0]
            · intro x _; simp [hh0]
            · intro x _; simp [hqp0]
            · intro x _; simp [hqm0]
          have hdisj : Disjoint W U := by
            rw [Submodule.disjoint_def]
            intro x hxW hxU
            rw [Submodule.mem_span_singleton] at hxU
            rcases hxU with ⟨c, rfl⟩
            by_cases hc : c = 0
            · simp [hc]
            · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hxW) hu_not
          have hu_ne : u ≠ 0 := fun h0 => hu_not (h0 ▸ W.zero_mem)
          have hsup : W ⊔ U = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq W U
            rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hu_ne] at hadd
            omega
          exact ⟨U, hU_inv, ⟨hdisj, codisjoint_iff.mpr hsup⟩⟩
        · -- n ≥ 1: C = n(n+1) ≠ 0 on W, C(E) ⊆ W, so U := ker C is a 1D invariant complement!
          let C := ospCasimir e f h qp qm
          have ⟨hCΓ, hCqp, hCqm, hCe, hCf, hCh⟩ := osp_casimir_comm hr
          let lam : K := ((n * (n + 1) : ℕ) : K)
          have hlam_ne : lam ≠ 0 := by
            change ((n * (n + 1) : ℕ) : K) ≠ 0
            exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hn0 (Nat.succ_ne_zero n))
          have hConW : ∀ w ∈ W, C w = lam • w := fun w hw => by
            have := congrArg Subtype.val (congrArg (fun T => T ⟨w, hw⟩) hCW)
            have hval : (ospCasimir (rest e hW.2.1) (rest f hW.2.2.1) (rest h hW.2.2.2.1)
                (rest qp hW.2.2.2.2.1) (rest qm hW.2.2.2.2.2) ⟨w, hw⟩).1 = C w := by
              simp [C, ospCasimir, rest]
            rw [hval] at this; exact this
          have hCimg : ∀ v : E, C v ∈ W := fun v => by
            unfold C ospCasimir
            simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
              LinearMap.smul_apply]
            exact W.sub_mem (W.add_mem (W.add_mem (W.add_mem
              (hW.2.2.2.1 _ (htriv v).2.2.1)
              (W.smul_mem _ (hW.2.1 _ (htriv v).2.1)))
              (W.smul_mem _ (hW.2.2.1 _ (htriv v).1)))
              (hW.2.2.2.2.1 _ (htriv v).2.2.2.2))
              (hW.2.2.2.2.2 _ (htriv v).2.2.2.1)
          let U : Submodule K E := LinearMap.ker C
          have hU_inv : IsOsp12Sub Γ e f h qp qm U := by
            have hcm : ∀ T : Module.End K E, C * T = T * C → ∀ u ∈ U, T u ∈ U := fun T hT u hu => by
              show C (T u) = 0
              rw [← Module.End.mul_apply, hT, Module.End.mul_apply, LinearMap.mem_ker.mp hu, map_zero]
            exact ⟨hcm Γ hCΓ, hcm e hCe, hcm f hCf, hcm h hCh, hcm qp hCqp, hcm qm hCqm⟩
          have hcompl : IsCompl W U := by
            refine ⟨?_, ?_⟩
            · rw [Submodule.disjoint_def]
              intro x hxW hxU
              have h1 := hConW x hxW
              rw [LinearMap.mem_ker.mp hxU] at h1
              exact (smul_eq_zero.mp h1.symm).resolve_left hlam_ne
            · rw [codisjoint_iff, eq_top_iff]
              intro x _
              have hx1 : lam⁻¹ • C x ∈ W := W.smul_mem _ (hCimg x)
              have hx2 : x - lam⁻¹ • C x ∈ U := by
                show C (x - lam⁻¹ • C x) = 0
                rw [map_sub, map_smul, hConW (C x) (hCimg x), smul_smul, inv_mul_cancel₀ hlam_ne, one_smul, sub_self]
              have : x = lam⁻¹ • C x + (x - lam⁻¹ • C x) := by abel
              rw [this]; exact Submodule.add_mem_sup hx1 hx2
          exact ⟨U, hU_inv, hcompl⟩
      · -- W is reducible: pick proper nonzero invariant submodule W0 < W, induct on E/W0 and W0!
        push Not at hWirr
        obtain ⟨W0, hW0_inv, hW0_le, hW0_ne_bot, hW0_ne_W⟩ := hWirr
        have hW0_lt : Module.finrank K W0 < d := by
          rw [← hWd]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW0_le hW0_ne_W)
        have hW0_pos : 0 < Module.finrank K W0 := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW0_ne_bot)
        -- Quotient E' = E / W0
        let Q := E ⧸ W0
        let mkQ : E →ₗ[K] Q := W0.mkQ
        let liftQ (T : Module.End K E) (hT : ∀ v ∈ W0, T v ∈ W0) : Module.End K Q :=
          W0.liftQ (mkQ.comp T) (fun v hv => by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            exact hT v hv)
        have hlift_mk : ∀ (T : Module.End K E) (hT : ∀ v ∈ W0, T v ∈ W0) (x : E),
            liftQ T hT (mkQ x) = mkQ (T x) := fun _ _ _ => rfl
        have hrQ : IsOsp12Rep (liftQ Γ hW0_inv.1) (liftQ e hW0_inv.2.1) (liftQ f hW0_inv.2.2.1)
            (liftQ h hW0_inv.2.2.2.1) (liftQ qp hW0_inv.2.2.2.2.1) (liftQ qm hW0_inv.2.2.2.2.2) := by
          constructor
          all_goals
            refine LinearMap.ext fun x => ?_
            obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W0 x
          · exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.gamma_sq
          · change mkQ (Γ (qp v)) = -(mkQ (qp (Γ v)))
            rw [← map_neg mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.gamma_qp
          · change mkQ (Γ (qm v)) = -(mkQ (qm (Γ v)))
            rw [← map_neg mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.gamma_qm
          · exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.qp_sq
          · change mkQ (qm (qm v)) = -(mkQ (f v))
            rw [← map_neg mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.qm_sq
          · change mkQ (qp (qm v)) + mkQ (qm (qp v)) = -(mkQ (h v))
            rw [← map_add mkQ, ← map_neg mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.anticomm_pm
          · change mkQ (h (qp v)) - mkQ (qp (h v)) = mkQ (qp v)
            rw [← map_sub mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.h_qp
          · change mkQ (h (qm v)) - mkQ (qm (h v)) = -(mkQ (qm v))
            rw [← map_sub mkQ, ← map_neg mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.h_qm
          · change mkQ (e (qp v)) - mkQ (qp (e v)) = 0
            rw [← map_sub mkQ, ← map_zero mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.e_qp
          · change mkQ (e (qm v)) - mkQ (qm (e v)) = mkQ (qp v)
            rw [← map_sub mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.e_qm
          · change mkQ (f (qp v)) - mkQ (qp (f v)) = mkQ (qm v)
            rw [← map_sub mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.f_qp
          · change mkQ (f (qm v)) - mkQ (qm (f v)) = 0
            rw [← map_sub mkQ, ← map_zero mkQ]; exact congrArg (fun T : Module.End K E => mkQ (T v)) hr.f_qm
        let WQ : Submodule K Q := W.map mkQ
        have hWQ_inv : IsOsp12Sub (liftQ Γ hW0_inv.1) (liftQ e hW0_inv.2.1) (liftQ f hW0_inv.2.2.1)
            (liftQ h hW0_inv.2.2.2.1) (liftQ qp hW0_inv.2.2.2.2.1) (liftQ qm hW0_inv.2.2.2.2.2) WQ := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hW.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hW.2.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hW.2.2.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hW.2.2.2.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hW.2.2.2.2.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hW.2.2.2.2.2 v hv, rfl⟩
        have hWQ_rank : Module.finrank K WQ + Module.finrank K W0 = Module.finrank K W := by
          have hker_eq : LinearMap.ker (mkQ.comp W.subtype) = W0.comap W.subtype := by
            ext x
            dsimp only [mkQ]
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            rfl
          have hrange_eq : LinearMap.range (mkQ.comp W.subtype) = WQ := by
            ext y; simp [WQ, LinearMap.mem_range, Submodule.mem_map]
          have h1 := LinearMap.finrank_range_add_finrank_ker (mkQ.comp W.subtype)
          rw [hrange_eq, hker_eq] at h1
          have h2 : Module.finrank K (W0.comap W.subtype) = Module.finrank K W0 := by
            have heq : (W0.comap W.subtype).map W.subtype = W0 := by
              ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
              constructor
              · rintro ⟨y, hy, rfl⟩; exact hy
              · intro hx; exact ⟨⟨x, hW0_le hx⟩, hx, rfl⟩
            conv_rhs => rw [← heq]
            exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype (W0.comap W.subtype)).finrank_eq
          omega
        have hQ_rank : Module.finrank K Q = Module.finrank K WQ + 1 := by
          have : Module.finrank K Q + Module.finrank K W0 = Module.finrank K E :=
            Submodule.finrank_quotient_add_finrank W0
          omega
        have hWQ_lt : Module.finrank K WQ < d := by omega
        have hQ_triv : ∀ q : Q, liftQ e hW0_inv.2.1 q ∈ WQ ∧ liftQ f hW0_inv.2.2.1 q ∈ WQ ∧
            liftQ h hW0_inv.2.2.2.1 q ∈ WQ ∧ liftQ qp hW0_inv.2.2.2.2.1 q ∈ WQ ∧
            liftQ qm hW0_inv.2.2.2.2.2 q ∈ WQ := fun q => by
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W0 q
          exact ⟨⟨_, (htriv v).1, rfl⟩, ⟨_, (htriv v).2.1, rfl⟩, ⟨_, (htriv v).2.2.1, rfl⟩,
            ⟨_, (htriv v).2.2.2.1, rfl⟩, ⟨_, (htriv v).2.2.2.2, rfl⟩⟩
        obtain ⟨UQ, hUQ_inv, hUQ_compl⟩ := ih (Module.finrank K WQ) hWQ_lt Q
          _ _ _ _ _ _ hrQ WQ rfl hWQ_inv hQ_rank hQ_triv
        -- Pull back UQ to E' := UQ.comap mkQ, containing W0 of codim 1!
        let E' : Submodule K E := UQ.comap mkQ
        have hW0_le_E' : W0 ≤ E' := fun v hv => by
          show mkQ v ∈ UQ
          rw [show mkQ v = 0 from (Submodule.Quotient.mk_eq_zero W0).mpr hv]
          exact UQ.zero_mem
        have hE'_inv : IsOsp12Sub Γ e f h qp qm E' :=
          ⟨fun v hv => hUQ_inv.1 _ hv, fun v hv => hUQ_inv.2.1 _ hv,
           fun v hv => hUQ_inv.2.2.1 _ hv, fun v hv => hUQ_inv.2.2.2.1 _ hv,
           fun v hv => hUQ_inv.2.2.2.2.1 _ hv, fun v hv => hUQ_inv.2.2.2.2.2 _ hv⟩
        let rest' := fun (T : Module.End K E) (hT : ∀ v ∈ E', T v ∈ E') => T.restrict hT
        have hrE' : IsOsp12Rep (rest' Γ hE'_inv.1) (rest' e hE'_inv.2.1) (rest' f hE'_inv.2.2.1)
            (rest' h hE'_inv.2.2.2.1) (rest' qp hE'_inv.2.2.2.2.1) (rest' qm hE'_inv.2.2.2.2.2) := by
          constructor <;> (ext x; try simp only [rest', Module.End.mul_apply, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.neg_apply, Module.End.one_apply, LinearMap.zero_apply,
            LinearMap.restrict_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
            Submodule.coe_zero])
          · exact congrArg (fun T : Module.End K E => T x.1) hr.gamma_sq
          · exact congrArg (fun T : Module.End K E => T x.1) hr.gamma_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.gamma_qm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.qp_sq
          · exact congrArg (fun T : Module.End K E => T x.1) hr.qm_sq
          · exact congrArg (fun T : Module.End K E => T x.1) hr.anticomm_pm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.h_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.h_qm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.e_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.e_qm
          · exact congrArg (fun T : Module.End K E => T x.1) hr.f_qp
          · exact congrArg (fun T : Module.End K E => T x.1) hr.f_qm
        let W0' : Submodule K E' := W0.comap E'.subtype
        have hW0'_inv : IsOsp12Sub (rest' Γ hE'_inv.1) (rest' e hE'_inv.2.1) (rest' f hE'_inv.2.2.1)
            (rest' h hE'_inv.2.2.2.1) (rest' qp hE'_inv.2.2.2.2.1) (rest' qm hE'_inv.2.2.2.2.2) W0' :=
          ⟨fun x hx => hW0_inv.1 x.1 hx, fun x hx => hW0_inv.2.1 x.1 hx,
           fun x hx => hW0_inv.2.2.1 x.1 hx, fun x hx => hW0_inv.2.2.2.1 x.1 hx,
           fun x hx => hW0_inv.2.2.2.2.1 x.1 hx, fun x hx => hW0_inv.2.2.2.2.2 x.1 hx⟩
        have hW0'_rank : Module.finrank K W0' = Module.finrank K W0 := by
          have heq : W0'.map E'.subtype = W0 := by
            ext x; simp only [Submodule.mem_map, W0', Submodule.mem_comap, Submodule.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hW0_le_E' hx⟩, hx, rfl⟩⟩
          rw [← heq]; exact (Submodule.equivMapOfInjective E'.subtype E'.injective_subtype _).finrank_eq
        have hUQ_rank : Module.finrank K UQ = 1 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq WQ UQ
          rw [codisjoint_iff.mp hUQ_compl.codisjoint, disjoint_iff.mp hUQ_compl.disjoint,
            finrank_top, finrank_bot, add_zero] at this
          omega
        have hE'_rank : Module.finrank K E' = Module.finrank K W0' + 1 := by
          have h1 := LinearMap.finrank_range_add_finrank_ker (mkQ.comp E'.subtype)
          have hrange : LinearMap.range (mkQ.comp E'.subtype) = UQ := by
            ext q; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
            constructor
            · rintro ⟨x, rfl⟩; exact x.2
            · intro hq; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W0 q
              exact ⟨⟨v, hq⟩, rfl⟩
          have hker : LinearMap.ker (mkQ.comp E'.subtype) = W0' := by
            ext x
            dsimp only [mkQ, W0']
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            rfl
          rw [hrange, hker] at h1; omega
        have hE'_triv : ∀ x : E', rest' e hE'_inv.2.1 x ∈ W0' ∧ rest' f hE'_inv.2.2.1 x ∈ W0' ∧
            rest' h hE'_inv.2.2.2.1 x ∈ W0' ∧ rest' qp hE'_inv.2.2.2.2.1 x ∈ W0' ∧
            rest' qm hE'_inv.2.2.2.2.2 x ∈ W0' := fun x => by
          have hmemW : ∀ (y : E), y ∈ E' → y ∈ W → y ∈ W0 := fun y hyE hyW => by
            have h0 : mkQ y ∈ WQ ⊓ UQ := ⟨⟨y, hyW, rfl⟩, hyE⟩
            rw [disjoint_iff.mp hUQ_compl.disjoint] at h0
            exact (Submodule.Quotient.mk_eq_zero W0).mp h0
          exact ⟨hmemW _ (hE'_inv.2.1 x.1 x.2) (htriv x.1).1,
            hmemW _ (hE'_inv.2.2.1 x.1 x.2) (htriv x.1).2.1,
            hmemW _ (hE'_inv.2.2.2.1 x.1 x.2) (htriv x.1).2.2.1,
            hmemW _ (hE'_inv.2.2.2.2.1 x.1 x.2) (htriv x.1).2.2.2.1,
            hmemW _ (hE'_inv.2.2.2.2.2 x.1 x.2) (htriv x.1).2.2.2.2⟩
        obtain ⟨U', hU'_inv, hU'_compl⟩ := ih (Module.finrank K W0') (by omega) E'
          _ _ _ _ _ _ hrE' W0' rfl hW0'_inv hE'_rank hE'_triv
        let U : Submodule K E := U'.map E'.subtype
        have hU_inv : IsOsp12Sub Γ e f h qp qm U := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'_inv.1 x hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'_inv.2.1 x hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'_inv.2.2.1 x hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'_inv.2.2.2.1 x hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'_inv.2.2.2.2.1 x hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU'_inv.2.2.2.2.2 x hx, rfl⟩
        have hdisj : Disjoint W U := by
          rw [Submodule.disjoint_def]
          rintro v hvW ⟨x, hxU', rfl⟩
          have hvW0 : mkQ x.1 ∈ WQ ⊓ UQ := ⟨⟨x.1, hvW, rfl⟩, x.2⟩
          rw [disjoint_iff.mp hUQ_compl.disjoint] at hvW0
          have hxW0 : x ∈ W0' := (Submodule.Quotient.mk_eq_zero W0).mp hvW0
          have : x ∈ W0' ⊓ U' := ⟨hxW0, hxU'⟩
          rw [disjoint_iff.mp hU'_compl.disjoint] at this
          exact congrArg Subtype.val this
        have hU_rank : Module.finrank K U = 1 := by
          rw [(Submodule.equivMapOfInjective E'.subtype E'.injective_subtype U').finrank_eq.symm]
          have := Submodule.finrank_sup_add_finrank_inf_eq W0' U'
          rw [codisjoint_iff.mp hU'_compl.codisjoint, disjoint_iff.mp hU'_compl.disjoint,
            finrank_top, finrank_bot, add_zero] at this
          omega
        have hsup : W ⊔ U = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have := Submodule.finrank_sup_add_finrank_inf_eq W U
          rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hU_rank] at this
          omega
        exact ⟨U, hU_inv, ⟨hdisj, codisjoint_iff.mpr hsup⟩⟩

private lemma part2 (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Γ e f h qp qm : Module.End K V) (W : Submodule K V)
    (hr : IsOsp12Rep Γ e f h qp qm) (hW : IsOsp12Sub Γ e f h qp qm W) :
    ∃ U : Submodule K V, IsOsp12Sub Γ e f h qp qm U ∧ IsCompl W U := by
  by_cases hWbot : W = ⊥
  · subst hWbot
    exact ⟨⊤, ⟨fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top,
      fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top,
      fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top⟩, isCompl_bot_top⟩
  · have ⟨hef, hhe, hhf⟩ := osp_sl2_rels hr
    have ⟨hge, hgf, hgh⟩ := osp_gamma_even hr
    have hgqp : Γ * qp = -(qp * Γ) := by rw [hr.gamma_qp]; noncomm_ring
    have hgqm : Γ * qm = -(qm * Γ) := by rw [hr.gamma_qm]; noncomm_ring
    let rest := fun (T : Module.End K V) (hT : ∀ v ∈ W, T v ∈ W) => T.restrict hT
    let ΓW := rest Γ hW.1; let eW := rest e hW.2.1; let fW := rest f hW.2.2.1
    let hW' := rest h hW.2.2.2.1; let qpW := rest qp hW.2.2.2.2.1; let qmW := rest qm hW.2.2.2.2.2
    -- Super-action on E = V →ₗ[K] W
    let E := V →ₗ[K] W
    let actΓ : Module.End K E :=
      { toFun := fun φ => ΓW.comp (φ.comp Γ)
        map_add' := fun φ ψ => by ext v; change Γ (φ (Γ v) + ψ (Γ v)) = Γ (φ (Γ v)) + Γ (ψ (Γ v)); exact map_add Γ _ _
        map_smul' := fun c φ => by ext v; change Γ (c • (φ (Γ v)).1) = c • Γ (φ (Γ v)).1; exact map_smul Γ c _ }
    let mkEvenAct (TW : Module.End K W) (TV : Module.End K V) : Module.End K E :=
      { toFun := fun φ => TW.comp φ - φ.comp TV
        map_add' := fun φ ψ => LinearMap.ext fun v => Subtype.ext (by
          change (TW (φ v + ψ v)).1 - ((φ (TV v)).1 + (ψ (TV v)).1) =
            ((TW (φ v)).1 - (φ (TV v)).1) + ((TW (ψ v)).1 - (ψ (TV v)).1)
          rw [map_add, Submodule.coe_add]; abel)
        map_smul' := fun c φ => LinearMap.ext fun v => Subtype.ext (by
          change (TW (c • φ v)).1 - c • (φ (TV v)).1 = c • ((TW (φ v)).1 - (φ (TV v)).1)
          rw [map_smul, Submodule.coe_smul, smul_sub]) }
    let mkOddAct (TW : Module.End K W) (TV : Module.End K V) : Module.End K E :=
      { toFun := fun φ => TW.comp φ - (actΓ φ).comp TV
        map_add' := fun φ ψ => LinearMap.ext fun v => Subtype.ext (by
          change (TW (φ v + ψ v)).1 - (actΓ (φ + ψ) (TV v)).1 =
            ((TW (φ v)).1 - (actΓ φ (TV v)).1) + ((TW (ψ v)).1 - (actΓ ψ (TV v)).1)
          rw [map_add, map_add actΓ, LinearMap.add_apply, Submodule.coe_add, Submodule.coe_add]; abel)
        map_smul' := fun c φ => LinearMap.ext fun v => Subtype.ext (by
          change (TW (c • φ v)).1 - (actΓ (c • φ) (TV v)).1 = c • ((TW (φ v)).1 - (actΓ φ (TV v)).1)
          rw [map_smul, map_smul actΓ, LinearMap.smul_apply, Submodule.coe_smul, Submodule.coe_smul, smul_sub]) }
    let actE := mkEvenAct eW e
    let actF := mkEvenAct fW f
    let actH := mkEvenAct hW' h
    let actQp := mkOddAct qpW qp
    let actQm := mkOddAct qmW qm
    have hactΓ_app : ∀ (φ : E) (v : V), (actΓ φ v).1 = Γ (φ (Γ v)).1 := fun _ _ => rfl
    have hactE_app : ∀ (φ : E) (v : V), (actE φ v).1 = e (φ v).1 - (φ (e v)).1 := fun _ _ => rfl
    have hactF_app : ∀ (φ : E) (v : V), (actF φ v).1 = f (φ v).1 - (φ (f v)).1 := fun _ _ => rfl
    have hactH_app : ∀ (φ : E) (v : V), (actH φ v).1 = h (φ v).1 - (φ (h v)).1 := fun _ _ => rfl
    have hactQp_app : ∀ (φ : E) (v : V), (actQp φ v).1 = qp (φ v).1 - (actΓ φ (qp v)).1 := fun _ _ => rfl
    have hactQm_app : ∀ (φ : E) (v : V), (actQm φ v).1 = qm (φ v).1 - (actΓ φ (qm v)).1 := fun _ _ => rfl
    have hactΓ_sq : ∀ φ : E, actΓ (actΓ φ) = φ := fun φ => LinearMap.ext fun v => Subtype.ext (by
      rw [hactΓ_app, hactΓ_app]
      have h1 : Γ (Γ v) = v := congrArg (fun T : Module.End K V => T v) hr.gamma_sq
      rw [h1]; exact congrArg (fun T : Module.End K V => T (φ v).1) hr.gamma_sq)
    have hactΓ_e : ∀ φ : E, actΓ (actE φ) = actE (actΓ φ) := fun φ => LinearMap.ext fun v => Subtype.ext (by
      rw [hactΓ_app, hactE_app, hactE_app, hactΓ_app, hactΓ_app, map_sub]
      have h1 := congrArg (fun T : Module.End K V => T (φ (Γ v)).1) hge
      have h2 := congrArg (fun T : Module.End K V => T v) hge
      simp only [Module.End.mul_apply] at h1 h2
      rw [h1, h2])
    have hactΓ_f : ∀ φ : E, actΓ (actF φ) = actF (actΓ φ) := fun φ => LinearMap.ext fun v => Subtype.ext (by
      rw [hactΓ_app, hactF_app, hactF_app, hactΓ_app, hactΓ_app, map_sub]
      have h1 := congrArg (fun T : Module.End K V => T (φ (Γ v)).1) hgf
      have h2 := congrArg (fun T : Module.End K V => T v) hgf
      simp only [Module.End.mul_apply] at h1 h2
      rw [h1, h2])
    have hactΓ_h : ∀ φ : E, actΓ (actH φ) = actH (actΓ φ) := fun φ => LinearMap.ext fun v => Subtype.ext (by
      rw [hactΓ_app, hactH_app, hactH_app, hactΓ_app, hactΓ_app, map_sub]
      have h1 := congrArg (fun T : Module.End K V => T (φ (Γ v)).1) hgh
      have h2 := congrArg (fun T : Module.End K V => T v) hgh
      simp only [Module.End.mul_apply] at h1 h2
      rw [h1, h2])
    have hactΓ_qp : ∀ φ : E, actΓ (actQp φ) = -(actQp (actΓ φ)) := fun φ => LinearMap.ext fun v => Subtype.ext (by
      have h1 := congrArg (fun T : Module.End K V => T (φ (Γ v)).1) hgqp
      have h2 := congrArg (fun T : Module.End K V => T (Γ v)) hgqp
      have h3 := congrArg (fun T : Module.End K V => T v) hr.gamma_sq
      simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply] at h1 h2 h3
      rw [hactΓ_app, hactQp_app, map_sub, h1,
        LinearMap.neg_apply, Submodule.coe_neg, hactQp_app, hactΓ_sq φ,
        hactΓ_app, h2, h3, map_neg, Submodule.coe_neg, map_neg, map_neg]
      have h4 := congrArg (fun T : Module.End K V => T (φ (qp v)).1) hr.gamma_sq
      simp only [Module.End.mul_apply, Module.End.one_apply] at h4
      rw [h4, hactΓ_app φ v]; abel)
    have hactΓ_qm : ∀ φ : E, actΓ (actQm φ) = -(actQm (actΓ φ)) := fun φ => LinearMap.ext fun v => Subtype.ext (by
      have h1 := congrArg (fun T : Module.End K V => T (φ (Γ v)).1) hgqm
      have h2 := congrArg (fun T : Module.End K V => T (Γ v)) hgqm
      have h3 := congrArg (fun T : Module.End K V => T v) hr.gamma_sq
      simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply] at h1 h2 h3
      rw [hactΓ_app, hactQm_app, map_sub, h1,
        LinearMap.neg_apply, Submodule.coe_neg, hactQm_app, hactΓ_sq φ,
        hactΓ_app, h2, h3, map_neg, Submodule.coe_neg, map_neg, map_neg]
      have h4 := congrArg (fun T : Module.End K V => T (φ (qm v)).1) hr.gamma_sq
      simp only [Module.End.mul_apply, Module.End.one_apply] at h4
      rw [h4, hactΓ_app φ v]; abel)
    have hrE : IsOsp12Rep actΓ actE actF actH actQp actQm := by
      constructor
      all_goals refine LinearMap.ext fun φ => LinearMap.ext fun v => Subtype.ext ?_
      · exact congrArg (fun ψ : E => (ψ v).1) (hactΓ_sq φ)
      · exact congrArg (fun ψ : E => (ψ v).1) (hactΓ_qp φ)
      · exact congrArg (fun ψ : E => (ψ v).1) (hactΓ_qm φ)
      · -- qp^2 = e
        rw [Module.End.mul_apply, hactQp_app, hactΓ_qp φ, LinearMap.neg_apply, Submodule.coe_neg,
          hactQp_app, hactQp_app, hactΓ_sq φ, map_sub, hactE_app]
        have hq1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.qp_sq
        have hq2 := congrArg (fun T : Module.End K V => T v) hr.qp_sq
        simp only [Module.End.mul_apply] at hq1 hq2
        rw [hq1, hq2]; abel
      · -- qm^2 = -f
        rw [Module.End.mul_apply, hactQm_app, hactΓ_qm φ, LinearMap.neg_apply, Submodule.coe_neg,
          hactQm_app, hactQm_app, hactΓ_sq φ, map_sub,
          show ((-actF) φ v).1 = -(actF φ v).1 from rfl, hactF_app]
        have hq1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.qm_sq
        have hq2 := congrArg (fun T : Module.End K V => T v) hr.qm_sq
        simp only [Module.End.mul_apply, LinearMap.neg_apply] at hq1 hq2
        rw [hq1, hq2, map_neg, Submodule.coe_neg]; abel
      · -- qp qm + qm qp = -h
        rw [LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, Module.End.mul_apply, Module.End.mul_apply,
          hactQp_app, hactQm_app, hactQm_app, hactQp_app, hactΓ_qm φ, hactΓ_qp φ,
          LinearMap.neg_apply, LinearMap.neg_apply, Submodule.coe_neg, Submodule.coe_neg,
          hactQm_app, hactQp_app, hactΓ_sq φ,
          map_sub, map_sub, show ((-actH) φ v).1 = -(actH φ v).1 from rfl, hactH_app]
        have hpm1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.anticomm_pm
        have hpm2 := congrArg (fun T : Module.End K V => T v) hr.anticomm_pm
        simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply] at hpm1 hpm2
        have : qp (qm (φ v).1) + qm (qp (φ v).1) = -h (φ v).1 := hpm1
        have h2 : (φ (qp (qm v))).1 + (φ (qm (qp v))).1 = -(φ (h v)).1 := by
          rw [← Submodule.coe_add, ← map_add, hpm2, map_neg, Submodule.coe_neg]
        linear_combination (norm := abel) this - h2
      · -- [h, qp] = qp
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
          hactH_app, hactQp_app, hactQp_app, hactQp_app, hactΓ_h φ, hactH_app, hactH_app, map_sub, map_sub]
        have h1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.h_qp
        have h2 := congrArg (fun T : Module.End K V => T v) hr.h_qp
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1 h2
        have h3 : (actΓ φ (h (qp v))).1 - (actΓ φ (qp (h v))).1 = (actΓ φ (qp v)).1 := by
          rw [← Submodule.coe_sub, ← map_sub, h2]
        linear_combination (norm := abel) h1 - h3
      · -- [h, qm] = -qm
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
          hactH_app, hactQm_app, hactQm_app, hactQm_app, hactΓ_h φ, hactH_app, hactH_app, map_sub, map_sub,
          show ((-actQm) φ v).1 = -(actQm φ v).1 from rfl, hactQm_app]
        have h1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.h_qm
        have h2 := congrArg (fun T : Module.End K V => T v) hr.h_qm
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at h1 h2
        have h3 : (actΓ φ (h (qm v))).1 - (actΓ φ (qm (h v))).1 = -(actΓ φ (qm v)).1 := by
          rw [← Submodule.coe_sub, ← map_sub, h2, map_neg, Submodule.coe_neg]
        linear_combination (norm := abel) h1 - h3
      · -- [e, qp] = 0
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
          hactE_app, hactQp_app, hactQp_app, hactQp_app, hactΓ_e φ, hactE_app, hactE_app, map_sub, map_sub,
          show ((0 : Module.End K E) φ v).1 = 0 from rfl]
        have h1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.e_qp
        have h2 := congrArg (fun T : Module.End K V => T v) hr.e_qp
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply] at h1 h2
        have h3 : (actΓ φ (e (qp v))).1 - (actΓ φ (qp (e v))).1 = 0 := by
          rw [← Submodule.coe_sub, ← map_sub, h2, map_zero, Submodule.coe_zero]
        linear_combination (norm := abel) h1 - h3
      · -- [e, qm] = qp
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
          hactE_app, hactQm_app, hactQm_app, hactQm_app, hactΓ_e φ, hactE_app, hactE_app, map_sub, map_sub,
          hactQp_app]
        have h1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.e_qm
        have h2 := congrArg (fun T : Module.End K V => T v) hr.e_qm
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1 h2
        have h3 : (actΓ φ (e (qm v))).1 - (actΓ φ (qm (e v))).1 = (actΓ φ (qp v)).1 := by
          rw [← Submodule.coe_sub, ← map_sub, h2]
        linear_combination (norm := abel) h1 - h3
      · -- [f, qp] = qm
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
          hactF_app, hactQp_app, hactQp_app, hactQp_app, hactΓ_f φ, hactF_app, hactF_app, map_sub, map_sub,
          hactQm_app]
        have h1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.f_qp
        have h2 := congrArg (fun T : Module.End K V => T v) hr.f_qp
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1 h2
        have h3 : (actΓ φ (f (qp v))).1 - (actΓ φ (qp (f v))).1 = (actΓ φ (qm v)).1 := by
          rw [← Submodule.coe_sub, ← map_sub, h2]
        linear_combination (norm := abel) h1 - h3
      · -- [f, qm] = 0
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
          hactF_app, hactQm_app, hactQm_app, hactQm_app, hactΓ_f φ, hactF_app, hactF_app, map_sub, map_sub,
          show ((0 : Module.End K E) φ v).1 = 0 from rfl]
        have h1 := congrArg (fun T : Module.End K V => T (φ v).1) hr.f_qm
        have h2 := congrArg (fun T : Module.End K V => T v) hr.f_qm
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply] at h1 h2
        have h3 : (actΓ φ (f (qm v))).1 - (actΓ φ (qm (f v))).1 = 0 := by
          rw [← Submodule.coe_sub, ← map_sub, h2, map_zero, Submodule.coe_zero]
        linear_combination (norm := abel) h1 - h3
    -- Submodules E0 ⊂ E1 of E
    let E0 : Submodule K E :=
      { carrier := {φ | ∀ w : W, φ w.1 = 0}
        add_mem' := fun ha hb w => by rw [LinearMap.add_apply, ha w, hb w, add_zero]
        zero_mem' := fun _ => LinearMap.zero_apply _
        smul_mem' := fun c _ ha w => by rw [LinearMap.smul_apply, ha w, smul_zero] }
    let E1 : Submodule K E :=
      { carrier := {φ | ∃ c : K, ∀ w : W, φ w.1 = c • w}
        add_mem' := by rintro φ ψ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, fun w => by rw [LinearMap.add_apply, ha w, hb w, add_smul]⟩
        zero_mem' := ⟨0, fun _ => by rw [LinearMap.zero_apply, zero_smul]⟩
        smul_mem' := by rintro r φ ⟨a, ha⟩; exact ⟨r * a, fun w => by rw [LinearMap.smul_apply, ha w, mul_smul]⟩ }
    have hE0_le : E0 ≤ E1 := fun φ hφ => ⟨0, fun w => by simp [hφ w]⟩
    have hE1_inv : IsOsp12Sub actΓ actE actF actH actQp actQm E1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro φ ⟨c, hc⟩; refine ⟨c, fun w => Subtype.ext ?_⟩
        rw [hactΓ_app, hc ⟨Γ w.1, hW.1 w.1 w.2⟩, Submodule.coe_smul, map_smul,
          show Γ (Γ w.1) = w.1 from congrArg (fun T : Module.End K V => T w.1) hr.gamma_sq]
        rfl
      · rintro φ ⟨c, hc⟩; refine ⟨0, fun w => Subtype.ext ?_⟩
        rw [zero_smul, Submodule.coe_zero, hactE_app, hc w, hc ⟨e w.1, hW.2.1 w.1 w.2⟩,
          Submodule.coe_smul, Submodule.coe_smul, map_smul, sub_self]
      · rintro φ ⟨c, hc⟩; refine ⟨0, fun w => Subtype.ext ?_⟩
        rw [zero_smul, Submodule.coe_zero, hactF_app, hc w, hc ⟨f w.1, hW.2.2.1 w.1 w.2⟩,
          Submodule.coe_smul, Submodule.coe_smul, map_smul, sub_self]
      · rintro φ ⟨c, hc⟩; refine ⟨0, fun w => Subtype.ext ?_⟩
        rw [zero_smul, Submodule.coe_zero, hactH_app, hc w, hc ⟨h w.1, hW.2.2.2.1 w.1 w.2⟩,
          Submodule.coe_smul, Submodule.coe_smul, map_smul, sub_self]
      · rintro φ ⟨c, hc⟩; refine ⟨0, fun w => Subtype.ext ?_⟩
        rw [zero_smul, Submodule.coe_zero, hactQp_app, hactΓ_app, hc w,
          hc ⟨Γ (qp w.1), hW.1 _ (hW.2.2.2.2.1 w.1 w.2)⟩,
          Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul,
          show Γ (Γ (qp w.1)) = qp w.1 from congrArg (fun T : Module.End K V => T (qp w.1)) hr.gamma_sq,
          sub_self]
      · rintro φ ⟨c, hc⟩; refine ⟨0, fun w => Subtype.ext ?_⟩
        rw [zero_smul, Submodule.coe_zero, hactQm_app, hactΓ_app, hc w,
          hc ⟨Γ (qm w.1), hW.1 _ (hW.2.2.2.2.2 w.1 w.2)⟩,
          Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul,
          show Γ (Γ (qm w.1)) = qm w.1 from congrArg (fun T : Module.End K V => T (qm w.1)) hr.gamma_sq,
          sub_self]
    have hE0_inv : IsOsp12Sub actΓ actE actF actH actQp actQm E0 := by
      refine ⟨fun φ hφ w => Subtype.ext (by change Γ (φ (Γ w.1)) = 0; rw [hφ ⟨Γ w.1, hW.1 w.1 w.2⟩]; simp),
        fun φ hφ w => Subtype.ext (by change e (φ w.1) - φ (e w.1) = 0; rw [hφ w, hφ ⟨e w.1, hW.2.1 w.1 w.2⟩]; simp),
        fun φ hφ w => Subtype.ext (by change f (φ w.1) - φ (f w.1) = 0; rw [hφ w, hφ ⟨f w.1, hW.2.2.1 w.1 w.2⟩]; simp),
        fun φ hφ w => Subtype.ext (by change h (φ w.1) - φ (h w.1) = 0; rw [hφ w, hφ ⟨h w.1, hW.2.2.2.1 w.1 w.2⟩]; simp),
        fun φ hφ w => Subtype.ext (by change qp (φ w.1) - Γ (φ (Γ (qp w.1))) = 0; rw [hφ w, hφ ⟨Γ (qp w.1), hW.1 _ (hW.2.2.2.2.1 w.1 w.2)⟩]; simp),
        fun φ hφ w => Subtype.ext (by change qm (φ w.1) - Γ (φ (Γ (qm w.1))) = 0; rw [hφ w, hφ ⟨Γ (qm w.1), hW.1 _ (hW.2.2.2.2.2 w.1 w.2)⟩]; simp)⟩
    have hE1_triv : ∀ φ ∈ E1, actE φ ∈ E0 ∧ actF φ ∈ E0 ∧ actH φ ∈ E0 ∧ actQp φ ∈ E0 ∧ actQm φ ∈ E0 := by
      rintro φ ⟨c, hc⟩
      refine ⟨fun w => Subtype.ext ?_, fun w => Subtype.ext ?_, fun w => Subtype.ext ?_,
        fun w => Subtype.ext ?_, fun w => Subtype.ext ?_⟩
      · change e (φ w.1) - φ (e w.1) = 0
        rw [hc w, hc ⟨e w.1, hW.2.1 w.1 w.2⟩]; simp [map_smul]
      · change f (φ w.1) - φ (f w.1) = 0
        rw [hc w, hc ⟨f w.1, hW.2.2.1 w.1 w.2⟩]; simp [map_smul]
      · change h (φ w.1) - φ (h w.1) = 0
        rw [hc w, hc ⟨h w.1, hW.2.2.2.1 w.1 w.2⟩]; simp [map_smul]
      · change qp (φ w.1) - Γ (φ (Γ (qp w.1))) = 0
        rw [hc w, hc ⟨Γ (qp w.1), hW.1 _ (hW.2.2.2.2.1 w.1 w.2)⟩]
        simp [map_smul, show Γ (Γ (qp w.1)) = qp w.1 from congrArg (fun T : Module.End K V => T (qp w.1)) hr.gamma_sq]
      · change qm (φ w.1) - Γ (φ (Γ (qm w.1))) = 0
        rw [hc w, hc ⟨Γ (qm w.1), hW.1 _ (hW.2.2.2.2.2 w.1 w.2)⟩]
        simp [map_smul, show Γ (Γ (qm w.1)) = qm w.1 from congrArg (fun T : Module.End K V => T (qm w.1)) hr.gamma_sq]
    -- Restrict to E1 to avoid Submodule-of-LinearMap AddCommMonoid diamond
    let rest1 (T : Module.End K E) (hT : ∀ φ ∈ E1, T φ ∈ E1) :
        @Module.End K E1 _ (Submodule.addCommGroup E1).toAddCommMonoid (Submodule.module E1) :=
      { toFun := fun x => ⟨T x.1, hT x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
    have hr1 : @IsOsp12Rep K E1 _ (Submodule.addCommGroup E1) (Submodule.module E1)
        (rest1 actΓ hE1_inv.1) (rest1 actE hE1_inv.2.1) (rest1 actF hE1_inv.2.2.1)
        (rest1 actH hE1_inv.2.2.2.1) (rest1 actQp hE1_inv.2.2.2.2.1) (rest1 actQm hE1_inv.2.2.2.2.2) := by
      constructor
      all_goals refine LinearMap.ext fun x => Subtype.ext (LinearMap.ext fun v => Subtype.ext ?_)
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.gamma_sq
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.gamma_qp
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.gamma_qm
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.qp_sq
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.qm_sq
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.anticomm_pm
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.h_qp
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.h_qm
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.e_qp
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.e_qm
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.f_qp
      · exact congrArg (fun T : Module.End K E => (T x.1 v).1) hrE.f_qm
    let E0' : Submodule K E1 := E0.comap E1.subtype
    have hE0'_inv : @IsOsp12Sub K E1 _ (Submodule.addCommGroup E1) (Submodule.module E1)
        (rest1 actΓ hE1_inv.1) (rest1 actE hE1_inv.2.1) (rest1 actF hE1_inv.2.2.1)
        (rest1 actH hE1_inv.2.2.2.1) (rest1 actQp hE1_inv.2.2.2.2.1) (rest1 actQm hE1_inv.2.2.2.2.2) E0' :=
      ⟨fun x hx => hE0_inv.1 x.1 hx, fun x hx => hE0_inv.2.1 x.1 hx,
       fun x hx => hE0_inv.2.2.1 x.1 hx, fun x hx => hE0_inv.2.2.2.1 x.1 hx,
       fun x hx => hE0_inv.2.2.2.2.1 x.1 hx, fun x hx => hE0_inv.2.2.2.2.2 x.1 hx⟩
    obtain ⟨Tc, hTc⟩ := Submodule.exists_isCompl W
    let projW : E := Submodule.projectionOnto W Tc hTc
    have hprojW_mem : projW ∈ E1 := ⟨1, fun w => by rw [one_smul]; exact Submodule.projectionOnto_apply_left hTc w⟩
    have hprojW_not : (⟨projW, hprojW_mem⟩ : E1) ∉ E0' := fun h0 => by
      obtain ⟨w0, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      have h0w : projW w0 = 0 := h0 ⟨w0, hw0_mem⟩
      have h1 : projW w0 = ⟨w0, hw0_mem⟩ := Submodule.projectionOnto_apply_left hTc ⟨w0, hw0_mem⟩
      rw [h1] at h0w; exact hw0_ne (congrArg Subtype.val h0w)
    have hE1_eq : E0' ⊔ (K ∙ (⟨projW, hprojW_mem⟩ : E1)) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨φ, c, hc⟩ _
      have hdiff : (⟨φ, c, hc⟩ : E1) - c • ⟨projW, hprojW_mem⟩ ∈ E0' := fun w => by
        change φ w.1 - c • projW w.1 = 0
        rw [hc w, Submodule.projectionOnto_apply_left hTc w, sub_self]
      have : (⟨φ, c, hc⟩ : E1) = ((⟨φ, c, hc⟩ : E1) - c • ⟨projW, hprojW_mem⟩) + c • ⟨projW, hprojW_mem⟩ := by abel
      rw [this]
      exact Submodule.add_mem_sup hdiff (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))
    have hcodim1 : Module.finrank K E1 = Module.finrank K E0' + 1 := by
      have hdisj : Disjoint E0' (K ∙ (⟨projW, hprojW_mem⟩ : E1)) := by
        rw [Submodule.disjoint_def]; intro x hx0 hxS
        rw [Submodule.mem_span_singleton] at hxS; rcases hxS with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using E0'.smul_mem c⁻¹ hx0) hprojW_not
      have hne_p : (⟨projW, hprojW_mem⟩ : E1) ≠ 0 := fun h0 => hprojW_not (h0 ▸ E0'.zero_mem)
      have := @Submodule.finrank_sup_add_finrank_inf_eq K E1 _ (Submodule.addCommGroup E1) (Submodule.module E1)
        E0' (K ∙ (⟨projW, hprojW_mem⟩ : E1)) inferInstance inferInstance
      rw [hE1_eq, disjoint_iff.mp hdisj, finrank_top, finrank_bot, add_zero,
        @finrank_span_singleton K E1 _ (Submodule.addCommGroup E1) (Submodule.module E1)
          (⟨projW, hprojW_mem⟩ : E1) hne_p] at this
      exact this
    obtain ⟨U1, hU1_inv, hU1_compl⟩ := osp_codim1_step hr1 E0' hE0'_inv hcodim1
      (fun x => hE1_triv x.1 x.2)
    have hU1_rank : Module.finrank K U1 = 1 := by
      have := @Submodule.finrank_sup_add_finrank_inf_eq K E1 _ (Submodule.addCommGroup E1) (Submodule.module E1)
        E0' U1 inferInstance inferInstance
      rw [codisjoint_iff.mp hU1_compl.codisjoint, disjoint_iff.mp hU1_compl.disjoint,
        finrank_top, finrank_bot, add_zero] at this
      omega
    obtain ⟨⟨φ, hφ_E1⟩, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (by intro hb; rw [hb, finrank_bot] at hU1_rank; omega : U1 ≠ ⊥)
    have hφ_not0 : (⟨φ, hφ_E1⟩ : E1) ∉ E0' := fun h0 => by
      have : (⟨φ, hφ_E1⟩ : E1) ∈ E0' ⊓ U1 := ⟨h0, hφ_mem⟩
      rw [disjoint_iff.mp hU1_compl.disjoint] at this
      exact hφ_ne this
    rcases hφ_E1 with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun hc0 => hφ_not0 (fun w => by simp [hc w, hc0])
    let ψ : E := c⁻¹ • φ
    have hψ_id : ∀ w : W, ψ w.1 = w := fun w => by
      change (c⁻¹ • φ) w.1 = w
      rw [LinearMap.smul_apply, hc w, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    have hψ_mem : (⟨ψ, ⟨1, fun w => by simp [hψ_id w]⟩⟩ : E1) ∈ U1 := U1.smul_mem c⁻¹ hφ_mem
    obtain ⟨w0, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    have hfix : ∀ (T : Module.End K E) (hTE1 : ∀ x ∈ E1, T x ∈ E1),
        (∀ x ∈ U1, rest1 T hTE1 x ∈ U1) →
        ∃ μ : K, T ψ = μ • ψ := fun T hTE1 hTU1 => by
      have hTψ : rest1 T hTE1 ⟨ψ, ⟨1, fun w => by simp [hψ_id w]⟩⟩ ∈ U1 := hTU1 _ hψ_mem
      have hspan : U1 = K ∙ (⟨ψ, ⟨1, fun w => by simp [hψ_id w]⟩⟩ : E1) := by
        symm
        apply @Submodule.eq_of_le_of_finrank_eq K E1 _ (Submodule.addCommGroup E1) (Submodule.module E1)
          (K ∙ (⟨ψ, ⟨1, fun w => by simp [hψ_id w]⟩⟩ : E1)) U1 inferInstance
        · rw [Submodule.span_singleton_le_iff_mem]; exact hψ_mem
        · rw [hU1_rank]
          exact @finrank_span_singleton K E1 _ (Submodule.addCommGroup E1) (Submodule.module E1)
            (⟨ψ, ⟨1, fun w => by simp [hψ_id w]⟩⟩ : E1) (fun h0 => by
              have := congrArg (fun x : E1 => x.1 w0) h0
              rw [hψ_id ⟨w0, hw0_mem⟩] at this; exact hw0_ne (congrArg Subtype.val this))
      rw [hspan, Submodule.mem_span_singleton] at hTψ
      rcases hTψ with ⟨μ, hμ⟩
      exact ⟨μ, (congrArg Subtype.val hμ).symm⟩
    have hΓψ : actΓ ψ = ψ := by
      obtain ⟨μ, hμ⟩ := hfix actΓ hE1_inv.1 hU1_inv.1
      have hw := congrArg (fun θ : E => (θ w0).1) hμ
      change Γ (ψ (Γ w0)) = μ • (ψ w0).1 at hw
      rw [hψ_id ⟨Γ w0, hW.1 w0 hw0_mem⟩, hψ_id ⟨w0, hw0_mem⟩] at hw
      change Γ (Γ w0) = μ • w0 at hw
      rw [show Γ (Γ w0) = w0 from congrArg (fun T : Module.End K V => T w0) hr.gamma_sq] at hw
      have hμ1 : μ = 1 := by
        by_contra hne1
        have : (μ - 1) • w0 = 0 := by rw [sub_smul, one_smul, ← hw, sub_self]
        exact hw0_ne ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1))
      simpa [hμ1] using hμ
    have hkill_ψ : ∀ (T : Module.End K E) (hTE1 : ∀ x ∈ E1, T x ∈ E1)
        (hTU1 : ∀ x ∈ U1, rest1 T hTE1 x ∈ U1), (T ψ) w0 = 0 → T ψ = 0 := fun T hTE1 hTU1 h0 => by
      obtain ⟨μ, hμ⟩ := hfix T hTE1 hTU1
      have hw := congrArg (fun θ : E => (θ w0).1) hμ
      rw [h0, LinearMap.smul_apply, hψ_id ⟨w0, hw0_mem⟩] at hw
      have hμ0 : μ = 0 := (smul_eq_zero.mp hw.symm).resolve_right hw0_ne
      simpa [hμ0] using hμ
    have hEψ : actE ψ = 0 := hkill_ψ actE hE1_inv.2.1 hU1_inv.2.1 ((hE1_triv ψ ⟨1, fun w => by simp [hψ_id w]⟩).1 ⟨w0, hw0_mem⟩)
    have hFψ : actF ψ = 0 := hkill_ψ actF hE1_inv.2.2.1 hU1_inv.2.2.1 ((hE1_triv ψ ⟨1, fun w => by simp [hψ_id w]⟩).2.1 ⟨w0, hw0_mem⟩)
    have hHψ : actH ψ = 0 := hkill_ψ actH hE1_inv.2.2.2.1 hU1_inv.2.2.2.1 ((hE1_triv ψ ⟨1, fun w => by simp [hψ_id w]⟩).2.2.1 ⟨w0, hw0_mem⟩)
    have hQpψ : actQp ψ = 0 := hkill_ψ actQp hE1_inv.2.2.2.2.1 hU1_inv.2.2.2.2.1 ((hE1_triv ψ ⟨1, fun w => by simp [hψ_id w]⟩).2.2.2.1 ⟨w0, hw0_mem⟩)
    have hQmψ : actQm ψ = 0 := hkill_ψ actQm hE1_inv.2.2.2.2.2 hU1_inv.2.2.2.2.2 ((hE1_triv ψ ⟨1, fun w => by simp [hψ_id w]⟩).2.2.2.2 ⟨w0, hw0_mem⟩)
    let U : Submodule K V := LinearMap.ker ψ
    have hU_inv : IsOsp12Sub Γ e f h qp qm U := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; show ψ (Γ v) = 0
        have h := congrArg (fun θ : E => (θ v).1) hΓψ
        rw [hactΓ_app] at h
        have h1 := congrArg Γ h
        have h2 := congrArg (fun T : Module.End K V => T (ψ (Γ v)).1) hr.gamma_sq
        simp only [Module.End.mul_apply, Module.End.one_apply] at h2
        rw [h2] at h1
        exact Subtype.ext (by rw [h1, LinearMap.mem_ker.mp hv, Submodule.coe_zero, map_zero])
      · intro v hv; show ψ (e v) = 0
        have h := congrArg (fun θ : E => (θ v).1) hEψ
        rw [hactE_app, LinearMap.zero_apply, Submodule.coe_zero, sub_eq_zero] at h
        exact Subtype.ext (by rw [← h, LinearMap.mem_ker.mp hv, Submodule.coe_zero, map_zero])
      · intro v hv; show ψ (f v) = 0
        have h := congrArg (fun θ : E => (θ v).1) hFψ
        rw [hactF_app, LinearMap.zero_apply, Submodule.coe_zero, sub_eq_zero] at h
        exact Subtype.ext (by rw [← h, LinearMap.mem_ker.mp hv, Submodule.coe_zero, map_zero])
      · intro v hv; show ψ (h v) = 0
        have h0 := congrArg (fun θ : E => (θ v).1) hHψ
        rw [hactH_app, LinearMap.zero_apply, Submodule.coe_zero, sub_eq_zero] at h0
        exact Subtype.ext (by rw [← h0, LinearMap.mem_ker.mp hv, Submodule.coe_zero, map_zero])
      · intro v hv; show ψ (qp v) = 0
        have h0 := congrArg (fun θ : E => (θ v).1) hQpψ
        rw [hactQp_app, hΓψ, LinearMap.zero_apply, Submodule.coe_zero, sub_eq_zero] at h0
        exact Subtype.ext (by rw [← h0, LinearMap.mem_ker.mp hv, Submodule.coe_zero, map_zero])
      · intro v hv; show ψ (qm v) = 0
        have h0 := congrArg (fun θ : E => (θ v).1) hQmψ
        rw [hactQm_app, hΓψ, LinearMap.zero_apply, Submodule.coe_zero, sub_eq_zero] at h0
        exact Subtype.ext (by rw [← h0, LinearMap.mem_ker.mp hv, Submodule.coe_zero, map_zero])
    have hcompl : IsCompl W U := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro v hvW hvU
        have h1 := hψ_id ⟨v, hvW⟩
        rw [LinearMap.mem_ker.mp hvU] at h1
        exact congrArg Subtype.val h1.symm
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have h1 : (ψ v).1 ∈ W := (ψ v).2
        have h2 : v - (ψ v).1 ∈ U := by
          show ψ (v - (ψ v).1) = 0
          rw [map_sub, hψ_id (ψ v), sub_self]
        have : v = (ψ v).1 + (v - (ψ v).1) := by abel
        rw [this]; exact Submodule.add_mem_sup h1 h2
    exact ⟨U, hU_inv, hcompl⟩

/-! ### Part 4: Fundamental `(2|1)`-dimensional representation -/

private lemma part4 (K : Type) [Field K] [CharZero K] :
    IsOsp12Rep (fundΓ K) (fundE K) (fundF K) (fundH K) (fundQp K) (fundQm K) ∧
    ospCasimir (fundE K) (fundF K) (fundH K) (fundQp K) (fundQm K) =
      (2 : K) • (1 : Module.End K (Fin 3 → K)) := by
  have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      Matrix.toLin' A * Matrix.toLin' B = Matrix.toLin' (A * B) :=
    fun A B => (Matrix.toLin'_mul A B).symm
  have hzero : (0 : Module.End K (Fin 3 → K)) = Matrix.toLin' (0 : Matrix (Fin 3) (Fin 3) K) :=
    (map_zero Matrix.toLin').symm
  have hone : (1 : Module.End K (Fin 3 → K)) = Matrix.toLin' (1 : Matrix (Fin 3) (Fin 3) K) :=
    Matrix.toLin'_one.symm
  constructor
  · constructor <;> (
      simp only [fundΓ, fundE, fundF, fundH, fundQp, fundQm, hmul, hone, hzero,
        ← map_add, ← map_sub, ← map_neg]
      apply congrArg (fun M : Matrix (Fin 3) (Fin 3) K => Matrix.toLin' M)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.diagonal_apply] <;> norm_num)
  · simp only [ospCasimir, fundE, fundF, fundH, fundQp, fundQm, hmul, hone,
      ← map_add, ← map_sub, ← map_smul]
    apply congrArg (fun M : Matrix (Fin 3) (Fin 3) K => Matrix.toLin' M)
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false,
        Fin.reduceEq]
       norm_num)

end OMAMo158742Proof

theorem OMA.solution : type_of% @OMA.S_mo_158742.main :=
  ⟨fun K V _ _ _ _ Γ e f h qp qm hr =>
    ⟨OMAMo158742Proof.osp_sl2_rels hr,
     OMAMo158742Proof.osp_gamma_even hr,
     OMAMo158742Proof.osp_casimir_comm hr⟩,
   OMAMo158742Proof.part2,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ => OMAMo158742Proof.osp_irred_casimir,
   OMAMo158742Proof.part4⟩

import OMAStatements.S_mo_414530
import Mathlib

open OMA.S_mo_414530

theorem OMA.solution : type_of% @OMA.S_mo_414530.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exact L^2 mass conservation
    intro n a L V ψ hL
    dsimp only
    have hsplit : ∑ j : Fin n, 2 * (star (ψ j) * (Complex.I * ((a : ℂ) * (∑ k : Fin n, (L j k : ℂ) * ψ k) + (V j : ℂ) * ψ j))).re =
        2 * a * (∑ j : Fin n, ∑ k : Fin n, (Complex.I * (L j k : ℂ) * (star (ψ j) * ψ k)).re) +
        2 * (∑ j : Fin n, V j * (Complex.I * (star (ψ j) * ψ j)).re) := by
      have hterm : ∀ j : Fin n,
          2 * (star (ψ j) * (Complex.I * ((a : ℂ) * (∑ k : Fin n, (L j k : ℂ) * ψ k) + (V j : ℂ) * ψ j))).re =
          2 * a * (∑ k : Fin n, (Complex.I * (L j k : ℂ) * (star (ψ j) * ψ k)).re) +
          2 * (V j * (Complex.I * (star (ψ j) * ψ j)).re) := fun j => by
        have h1 : star (ψ j) * (Complex.I * ((a : ℂ) * (∑ k : Fin n, (L j k : ℂ) * ψ k) + (V j : ℂ) * ψ j)) =
            (a : ℂ) * (∑ k : Fin n, Complex.I * (L j k : ℂ) * (star (ψ j) * ψ k)) +
            (V j : ℂ) * (Complex.I * (star (ψ j) * ψ j)) := by
          rw [Finset.mul_sum]; simp only [mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => by ring
          · ring
        rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hL0 : ∑ j : Fin n, ∑ k : Fin n, (Complex.I * (L j k : ℂ) * (star (ψ j) * ψ k)).re = 0 := by
      have hskew : ∀ j k : Fin n,
          (Complex.I * (L j k : ℂ) * (star (ψ j) * ψ k)).re =
          -(Complex.I * (L k j : ℂ) * (star (ψ k) * ψ j)).re := fun j k => by
        have hsym : L k j = L j k := by
          have := congrFun (congrFun hL j) k; simpa [Matrix.transpose_apply] using this
        rw [hsym]
        simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have hself : ∑ j : Fin n, ∑ k : Fin n, (Complex.I * (L j k : ℂ) * (star (ψ j) * ψ k)).re =
          -(∑ j : Fin n, ∑ k : Fin n, (Complex.I * (L j k : ℂ) * (star (ψ j) * ψ k)).re) := by
        rw [← Finset.sum_neg_distrib]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => hskew k j
      linarith
    have hV0 : ∀ j : Fin n, (Complex.I * (star (ψ j) * ψ j)).re = 0 := fun j => by
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hL0]; simp only [hV0, mul_zero, Finset.sum_const_zero, add_zero]
  · -- (2) Exact Schrödinger-Newton Hamiltonian conservation
    intro n a L W ψ hL hW
    set V : Fin n → ℝ := fun j => ∑ k : Fin n, W j k * Complex.normSq (ψ k)
    set Hψ : Fin n → ℂ := fun j => (a : ℂ) * (∑ k : Fin n, (L j k : ℂ) * ψ k) + (V j : ℂ) * ψ j
    set dψ : Fin n → ℂ := fun j => Complex.I * Hψ j
    change -a * (∑ j : Fin n, ∑ k : Fin n, (star (dψ j) * (L j k : ℂ) * ψ k + star (ψ j) * (L j k : ℂ) * dψ k).re) -
        (1 / 2) * (∑ j : Fin n, ∑ k : Fin n, (2 * (star (ψ j) * dψ j).re * W j k * Complex.normSq (ψ k) +
          Complex.normSq (ψ j) * W j k * (2 * (star (ψ k) * dψ k).re))) = 0
    have h1 : -a * (∑ j : Fin n, ∑ k : Fin n, (star (dψ j) * (L j k : ℂ) * ψ k + star (ψ j) * (L j k : ℂ) * dψ k).re) =
        -2 * ∑ j : Fin n, (star (dψ j) * ((a : ℂ) * ∑ k : Fin n, (L j k : ℂ) * ψ k)).re := by
      have hsym_pair : ∑ j : Fin n, ∑ k : Fin n, (star (ψ j) * (L j k : ℂ) * dψ k).re =
          ∑ j : Fin n, ∑ k : Fin n, (star (dψ j) * (L j k : ℂ) * ψ k).re := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hsym : L k j = L j k := by
          have := congrFun (congrFun hL j) k; simpa [Matrix.transpose_apply] using this
        rw [hsym]
        have hc : star (star (ψ k) * (L j k : ℂ) * dψ j) = star (dψ j) * (L j k : ℂ) * ψ k := by
          simp [star_mul, Complex.conj_ofReal]; ring
        rw [← hc, Complex.star_def, Complex.conj_re]
      simp_rw [Complex.add_re, Finset.sum_add_distrib]
      rw [hsym_pair]
      have hpull : ∑ j : Fin n, (star (dψ j) * ((a : ℂ) * ∑ k : Fin n, (L j k : ℂ) * ψ k)).re =
          a * ∑ j : Fin n, ∑ k : Fin n, (star (dψ j) * (L j k : ℂ) * ψ k).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : star (dψ j) * ((a : ℂ) * ∑ k : Fin n, (L j k : ℂ) * ψ k) =
            (a : ℂ) * ∑ k : Fin n, star (dψ j) * (L j k : ℂ) * ψ k := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this, Complex.re_ofReal_mul, Complex.re_sum]
      linarith
    have h2 : -(1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n, (2 * (star (ψ j) * dψ j).re * W j k * Complex.normSq (ψ k) +
          Complex.normSq (ψ j) * W j k * (2 * (star (ψ k) * dψ k).re))) =
        -2 * ∑ j : Fin n, (star (dψ j) * ((V j : ℂ) * ψ j)).re := by
      have hswap : ∑ j : Fin n, ∑ k : Fin n, Complex.normSq (ψ j) * W j k * (2 * (star (ψ k) * dψ k).re) =
          ∑ j : Fin n, ∑ k : Fin n, 2 * (star (ψ j) * dψ j).re * W j k * Complex.normSq (ψ k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hsym : W k j = W j k := by
          have := congrFun (congrFun hW j) k; simpa [Matrix.transpose_apply] using this
        rw [hsym]; ring
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
      have hconj : ∀ j : Fin n, (star (ψ j) * dψ j).re = (star (dψ j) * ψ j).re := fun j => by
        have : star (star (ψ j) * dψ j) = star (dψ j) * ψ j := by simp [star_mul]
        rw [← this, Complex.star_def, Complex.conj_re]
      have hpull : ∑ j : Fin n, (star (dψ j) * ((V j : ℂ) * ψ j)).re =
          ∑ j : Fin n, ∑ k : Fin n, (star (ψ j) * dψ j).re * W j k * Complex.normSq (ψ k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have : star (dψ j) * ((V j : ℂ) * ψ j) = (V j : ℂ) * (star (dψ j) * ψ j) := by ring
        rw [this, Complex.re_ofReal_mul, ← hconj j]
        simp only [V, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    have hcomb : (∑ j : Fin n, (star (dψ j) * ((a : ℂ) * ∑ k : Fin n, (L j k : ℂ) * ψ k)).re) +
        (∑ j : Fin n, (star (dψ j) * ((V j : ℂ) * ψ j)).re) =
        ∑ j : Fin n, (star (Complex.I * Hψ j) * Hψ j).re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.add_re, ← mul_add]
    have hzero : ∀ j : Fin n, (star (Complex.I * Hψ j) * Hψ j).re = 0 := fun j => by
      simp [star_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    linarith [h1, h2, hcomb, Finset.sum_eq_zero (fun j (_ : j ∈ Finset.univ) => hzero j)]
  · -- (3) U(1) phase symmetry and zero Lyapunov mode
    intro n hn a θ L W ψ
    dsimp only
    have hnorm1 : Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    have hns_rot : ∀ j : Fin n, Complex.normSq (Complex.exp (Complex.I * (θ : ℂ)) * ψ j) =
        Complex.normSq (ψ j) := fun j => by rw [map_mul, hnorm1, one_mul]
    have hprod_rot : ∀ j k : Fin n,
        star (Complex.exp (Complex.I * (θ : ℂ)) * ψ j) * (L j k : ℂ) *
          (Complex.exp (Complex.I * (θ : ℂ)) * ψ k) =
        star (ψ j) * (L j k : ℂ) * ψ k := fun j k => by
      have hst : star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, hnorm1]; norm_num
      calc star (Complex.exp (Complex.I * (θ : ℂ)) * ψ j) * (L j k : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * ψ k)
          = (star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) *
              (star (ψ j) * (L j k : ℂ) * ψ k) := by rw [star_mul]; ring
        _ = star (ψ j) * (L j k : ℂ) * ψ k := by rw [hst, one_mul]
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) * ψ ⟨0, hn⟩) (Complex.I * ψ ⟨0, hn⟩) 0 := by
      have hc : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I 0 := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
        simpa using h
      have he := hc.cexp.mul_const (ψ ⟨0, hn⟩)
      simpa using he
    refine ⟨?_, ?_, hd⟩
    · unfold cMass; exact Finset.sum_congr rfl fun j _ => hns_rot j
    · unfold snHam; simp_rw [hprod_rot, hns_rot]
  · -- (4) Linearized unitary Schrödinger flow norm conservation
    intro n ω δ t
    unfold cMass
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

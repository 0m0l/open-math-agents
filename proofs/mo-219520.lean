import OMAStatements.S_mo_219520
import Mathlib

open OMA.S_mo_219520

private lemma sympR_dil (n : ℕ) (t : ℝ) (u v : Fin (2 * n) → ℝ) :
    sympR n (Real.exp (t / 2) • u) (Real.exp (t / 2) • v) = Real.exp t * sympR n u v := by
  have he : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  unfold sympR
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
    u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩) * he

private lemma sympR_nondeg (n : ℕ) (u : Fin (2 * n) → ℝ)
    (h : ∀ w, sympR n u w = 0) : u = 0 := by
  ext k
  have hk : k.val < 2 * n := k.isLt
  let i : Fin n := ⟨k.val / 2, by omega⟩
  by_cases hev : k.val % 2 = 0
  · let e1 : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
    let v1 : Fin (2 * n) → ℝ := Pi.single e1 1
    have hval := h v1
    unfold sympR at hval
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hsum : (∑ j : Fin n,
        (u ⟨2 * j.val, by omega⟩ * v1 ⟨2 * j.val + 1, by omega⟩ -
         u ⟨2 * j.val + 1, by omega⟩ * v1 ⟨2 * j.val, by omega⟩)) =
        u ⟨2 * i.val, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [v1, e1, Fin.ext_iff]
      · intro j _ hji
        have h1 : (2 * j.val + 1 : ℕ) ≠ 2 * i.val + 1 := by intro h; exact hji (by ext; omega)
        have h2 : (2 * j.val : ℕ) ≠ 2 * i.val + 1 := by omega
        simp [v1, e1, Pi.single_apply, Fin.ext_iff, h2, show j.val ≠ i.val from fun hj => hji (Fin.ext hj)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hval
    have hidx : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = k := by ext; dsimp [i]; omega
    rwa [hidx] at hval
  · let e0 : Fin (2 * n) := ⟨2 * i.val, by omega⟩
    let v0 : Fin (2 * n) → ℝ := Pi.single e0 1
    have hval := h v0
    unfold sympR at hval
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hsum : (∑ j : Fin n,
        (u ⟨2 * j.val, by omega⟩ * v0 ⟨2 * j.val + 1, by omega⟩ -
         u ⟨2 * j.val + 1, by omega⟩ * v0 ⟨2 * j.val, by omega⟩)) =
        -u ⟨2 * i.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [v0, e0, Fin.ext_iff]
      · intro j _ hji
        have h1 : (2 * j.val + 1 : ℕ) ≠ 2 * i.val := by omega
        have h2 : (2 * j.val : ℕ) ≠ 2 * i.val := by intro h; exact hji (by ext; omega)
        simp [v0, e0, Fin.ext_iff, h1, h2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hval
    have hidx : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = k := by ext; dsimp [i]; omega
    rw [hidx] at hval
    exact neg_eq_zero.mp hval

theorem OMA.solution : type_of% @OMA.S_mo_219520.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Standard Liouville structure on ℝ^{2n}
    intro n t u v z
    have hdot_split : ∀ f : Fin (2 * n) → ℝ,
        dotR n f f = ∑ i : Fin n, ((f ⟨2 * i.val, by omega⟩) ^ 2 + (f ⟨2 * i.val + 1, by omega⟩) ^ 2) :=
      fun f => by
        unfold dotR
        let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
          { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
            invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
            left_inv := fun ⟨i, b⟩ => by
              ext <;> simp only <;> omega
            right_inv := fun k => by ext; simp only; omega }
        rw [← Fintype.sum_equiv e (fun p => f (e p) * f (e p)) (fun k => f k * f k) (fun _ => rfl),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]; simp [e, sq]
    have hdot_z : dotR n ((1 / 2 : ℝ) • z) z = dotR n z z / 2 := by
      unfold dotR; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by simp; ring
    have hreeb : sympR n ((1 / 2 : ℝ) • z) (stdJ n z) = dotR n z z / 2 := by
      rw [hdot_split z, Finset.sum_div]
      unfold sympR stdJ
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev : (2 * i.val) % 2 = 0 := by omega
      have hodd : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
      simp only [dif_pos hev, dif_neg hodd, Nat.add_sub_cancel]
      ring
    have hpos_z : z ≠ 0 → 0 < dotR n ((1 / 2 : ℝ) • z) z ∧ 0 < sympR n ((1 / 2 : ℝ) • z) (stdJ n z) :=
      fun hne => by
        have hdot_pos : 0 < dotR n z z := by
          unfold dotR
          have hex : ∃ k : Fin (2 * n), z k ≠ 0 := by
            by_contra h; push Not at h; exact hne (funext h)
          obtain ⟨k₀, hk₀⟩ := hex
          exact Finset.sum_pos' (fun k _ => mul_self_nonneg _)
            ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
        exact ⟨by linarith, by linarith⟩
    have hd : HasDerivAt (fun s => sympR n (Real.exp (s / 2) • u) (Real.exp (s / 2) • v))
        (sympR n u v) 0 := by
      have hfn : (fun s => sympR n (Real.exp (s / 2) • u) (Real.exp (s / 2) • v)) =
          fun s => Real.exp s * sympR n u v := funext fun s => sympR_dil n s u v
      rw [hfn]
      simpa using (Real.hasDerivAt_exp 0).mul_const (sympR n u v)
    exact ⟨sympR_dil n t u v, hd, hdot_z, hreeb, hpos_z⟩
  · -- (2) Weinstein isotropic handle index bound k ≤ n
    intro n k I hn hk hiso hfr
    let m := n - 1
    let ψ : (Fin (2 * m) → ℝ) →ₗ[ℝ] Module.Dual ℝ I :=
      ((sympR m).comp I.subtype).flip
    have hφ_inj : Function.Injective (sympR m) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu; exact sympR_nondeg m u fun w => congr_arg (fun f => f w) hu
    have hφ_bij : Function.Bijective (sympR m) :=
      ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hφ_inj⟩
    have hψ_surj : Function.Surjective ψ := by
      intro g
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl I
      let eqT : (I × C) ≃ₗ[ℝ] (Fin (2 * m) → ℝ) := Submodule.prodEquivOfIsCompl I C hC
      let gext : Module.Dual ℝ (Fin (2 * m) → ℝ) := (g.coprod 0).comp eqT.symm.toLinearMap
      obtain ⟨w, hw⟩ := hφ_bij.2 gext
      refine ⟨-w, LinearMap.ext fun u => ?_⟩
      have hs : eqT.symm u.1 = (u, 0) := eqT.symm_apply_eq.mpr (by simp [eqT])
      have h2 : sympR m w u.1 = g u := by
        have := congr_arg (fun f => f u.1) hw
        simpa [gext, hs] using this
      change sympR m u.1 (-w) = g u
      unfold sympR at h2 ⊢
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply] at h2 ⊢
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hle : I ≤ LinearMap.ker ψ := fun u hu =>
      LinearMap.ext fun v => hiso v.1 v.2 u hu
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at hrn
    have hrn' : Module.finrank ℝ I + Module.finrank ℝ (LinearMap.ker ψ) = 2 * (n - 1) := hrn
    have hmono := Submodule.finrank_mono hle
    rw [hfr] at hrn' hmono
    have h2 : k - 1 + (k - 1) ≤ k - 1 + Module.finrank ℝ (LinearMap.ker ψ) :=
      Nat.add_le_add_left hmono (k - 1)
    rw [hrn'] at h2
    omega
  · -- (3) Product symplectic bundle fiberwise-dilation obstruction
    intro ub uf vb vf t
    dsimp only
    have hprod : sympR 1 ub vb + sympR 1 (Real.exp (t / 2) • uf) (Real.exp (t / 2) • vf) =
        sympR 1 ub vb + Real.exp t * sympR 1 uf vf := by
      rw [sympR_dil 1 t uf vf]
    have hd : HasDerivAt (fun s => sympR 1 ub vb + sympR 1 (Real.exp (s / 2) • uf) (Real.exp (s / 2) • vf))
        (sympR 1 uf vf) 0 := by
      have hfn : (fun s => sympR 1 ub vb + sympR 1 (Real.exp (s / 2) • uf) (Real.exp (s / 2) • vf)) =
          fun s => sympR 1 ub vb + Real.exp s * sympR 1 uf vf := funext fun s => by
        rw [sympR_dil 1 s uf vf]
      rw [hfn]
      simpa using ((Real.hasDerivAt_exp 0).mul_const (sympR 1 uf vf)).const_add (sympR 1 ub vb)
    exact ⟨hprod, hd, fun hb heq => hb (by linarith)⟩

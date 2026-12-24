import OMAStatements.S_mo_285943
import Mathlib

open OMA.S_mo_285943

private def Jmap (n : ℕ) : (Fin (2 * n) → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) where
  toFun u j :=
    if h : j.val < n then -u ⟨n + j.val, by omega⟩ else u ⟨j.val - n, by omega⟩
  map_add' u v := by
    ext j; by_cases h : j.val < n
    · simp [h]; ring
    · simp [h]
  map_smul' r u := by
    ext j; by_cases h : j.val < n <;> simp [h]

private lemma sum_two_n (n : ℕ) (f : Fin (2 * n) → ℝ) :
    ∑ j : Fin (2 * n), f j =
      ∑ i : Fin n, (f ⟨i.val, by omega⟩ + f ⟨n + i.val, by omega⟩) := by
  let he : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
    (finSumFinEquiv).trans (finCongr (by omega))
  rw [← Equiv.sum_comp he f, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : he (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [he, finSumFinEquiv_apply_left])
  have hr : he (Sum.inr i) = ⟨n + i.val, by omega⟩ := Fin.ext (by simp [he, finSumFinEquiv_apply_right, Nat.add_comm])
  rw [hl, hr]

private lemma dot_Jmap_eq_stdOmega (n : ℕ) (u v : Fin (2 * n) → ℝ) :
    ∑ j : Fin (2 * n), Jmap n u j * v j = stdOmega n u v := by
  rw [sum_two_n, stdOmega]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : i.val < n := i.isLt
  have h2 : ¬ (n + i.val < n) := by omega
  have hsub : n + i.val - n = i.val := by omega
  simp [Jmap, h1, h2, hsub]
  ring

private lemma Jmap_sq (n : ℕ) (u : Fin (2 * n) → ℝ) : Jmap n (Jmap n u) = -u := by
  ext j
  by_cases h : j.val < n
  · have h2 : ¬ (n + j.val < n) := by omega
    have hsub : n + j.val - n = j.val := by omega
    simp [Jmap, h, h2, hsub]
  · have h2 : j.val - n < n := by omega
    have hadd : n + (j.val - n) = j.val := by omega
    simp [Jmap, h, h2, hadd]

private lemma Jmap_inj (n : ℕ) : Function.Injective (Jmap n) := fun u v h => by
  have := congrArg (Jmap n) h
  rw [Jmap_sq, Jmap_sq] at this
  exact neg_injective this

private lemma hasDerivAt_pDeriv_comm {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin k) (q : Fin k → ℝ) :
    pDeriv k i (pDeriv k j f) q = pDeriv k j (pDeriv k i f) q := by
  let e : Fin k → (Fin k → ℝ) := fun a => Pi.single a (1 : ℝ)
  have hpd_eq : ∀ (a : Fin k) (p : Fin k → ℝ),
      pDeriv k a f p = fderiv ℝ f p (e a) := fun a p => by
    have hupd : (fun s : ℝ => Function.update p a s) = fun s => p + (s - p a) • e a := by
      ext s r
      by_cases hra : r = a
      · subst hra; simp [e, Function.update_self, Pi.single_eq_same]
      · simp [e, Function.update_of_ne hra, Pi.single_eq_of_ne hra]
    have hl : HasDerivAt (fun s : ℝ => p + (s - p a) • e a) (e a) (p a) := by
      have hs : HasDerivAt (fun s : ℝ => s - p a) 1 (p a) := (hasDerivAt_id' _).sub_const _
      simpa using (hs.smul_const (e a)).const_add p
    have hfd : HasFDerivAt f (fderiv ℝ f p) (p + (p a - p a) • e a) := by
      simpa using (hf.differentiable (by norm_num) p).hasFDerivAt
    have hd := hfd.comp_hasDerivAt (p a) hl
    rw [pDeriv, show (fun s : ℝ => f (Function.update p a s)) = f ∘ fun s => p + (s - p a) • e a from
      funext fun s => congrArg f (congrFun hupd s)]
    exact hd.deriv
  have hpd2 : ∀ (a b : Fin k),
      pDeriv k a (pDeriv k b f) q = (fderiv ℝ (fderiv ℝ f) q (e a)) (e b) := fun a b => by
    rw [show pDeriv k b f = fun p => fderiv ℝ f p (e b) from funext (hpd_eq b)]
    have hupd : (fun s : ℝ => Function.update q a s) = fun s => q + (s - q a) • e a := by
      ext s r
      by_cases hra : r = a
      · subst hra; simp [e, Function.update_self, Pi.single_eq_same]
      · simp [e, Function.update_of_ne hra, Pi.single_eq_of_ne hra]
    have hl : HasDerivAt (fun s : ℝ => q + (s - q a) • e a) (e a) (q a) := by
      have hs : HasDerivAt (fun s : ℝ => s - q a) 1 (q a) := (hasDerivAt_id' _).sub_const _
      simpa using (hs.smul_const (e a)).const_add q
    have hfd_diff : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)
    have hev : HasFDerivAt (fun p => fderiv ℝ f p (e b))
        ((fderiv ℝ (fderiv ℝ f) q).flip (e b))
        (q + (q a - q a) • e a) := by
      have hc := (hfd_diff q).hasFDerivAt.clm_apply (hasFDerivAt_const (e b) q)
      simpa using hc.congr_fderiv (by ext v; simp)
    have hd := hev.comp_hasDerivAt (q a) hl
    rw [pDeriv, show (fun s : ℝ => fderiv ℝ f (Function.update q a s) (e b)) =
        (fun p => fderiv ℝ f p (e b)) ∘ fun s => q + (s - q a) • e a from
      funext fun s => by dsimp only [Function.comp_def]; rw [congrFun hupd s]]
    simpa using hd.deriv
  rw [hpd2 i j, hpd2 j i]
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (n := 2) (x := q) (by simp)
  exact hsym.eq (e i) (e j)

private lemma hasDerivAt_coord_comp {k : ℕ} {g : (Fin k → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (a : Fin k) (q : Fin k → ℝ) :
    HasDerivAt (fun s : ℝ => g (Function.update q a s)) (pDeriv k a g q) (q a) := by
  let e : Fin k → ℝ := Pi.single a (1 : ℝ)
  have hupd : (fun s : ℝ => Function.update q a s) = fun s => q + (s - q a) • e := by
    ext s r
    by_cases hra : r = a
    · subst hra; simp [e, Function.update_self, Pi.single_eq_same]
    · simp [e, Function.update_of_ne hra, Pi.single_eq_of_ne hra]
  have hl : HasDerivAt (fun s : ℝ => q + (s - q a) • e) e (q a) := by
    have hs : HasDerivAt (fun s : ℝ => s - q a) 1 (q a) := (hasDerivAt_id' _).sub_const _
    simpa using (hs.smul_const e).const_add q
  have hgd : HasFDerivAt g (fderiv ℝ g q) (q + (q a - q a) • e) := by
    simpa using (hg q).hasFDerivAt
  have hd : HasDerivAt (fun s => g (Function.update q a s)) (fderiv ℝ g q e) (q a) := by
    rw [show (fun s : ℝ => g (Function.update q a s)) = fun s => g (q + (s - q a) • e) from
      funext fun s => congrArg g (congrFun hupd s)]
    exact hgd.comp_hasDerivAt (q a) hl
  rwa [show pDeriv k a g q = fderiv ℝ g q e from by rw [pDeriv, hd.deriv]]

theorem OMA.solution : type_of% @OMA.S_mo_285943.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Standard symplectic form, Liouville 1-form & vector field
    intro n x u v
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold stdOmega; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro h
      have h0 : stdOmega n u (Jmap n u) = 0 := h (Jmap n u)
      have hsq : stdOmega n u (Jmap n u) = ∑ j : Fin (2 * n), (Jmap n u j) ^ 2 := by
        have hskew : stdOmega n u (Jmap n u) = -stdOmega n (Jmap n u) u := by
          unfold stdOmega; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hskew, ← dot_Jmap_eq_stdOmega]
        have hdot : ∑ j : Fin (2 * n), Jmap n (Jmap n u) j * u j =
            -(∑ j : Fin (2 * n), (u j) ^ 2) := by
          rw [Jmap_sq, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp; ring
        have hnorm : ∑ j : Fin (2 * n), (Jmap n u j) ^ 2 = ∑ j : Fin (2 * n), (u j) ^ 2 := by
          rw [sum_two_n, sum_two_n]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : i.val < n := i.isLt
          have h2 : ¬ (n + i.val < n) := by omega
          have hsub : n + i.val - n = i.val := by omega
          simp [Jmap, h1, h2, hsub]; ring
        rw [hdot, hnorm, neg_neg]
      have hsum0 : ∑ j : Fin (2 * n), (Jmap n u j) ^ 2 = 0 := by linarith
      have hJ0 : Jmap n u = 0 := funext fun j => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (Jmap n u r))).mp hsum0 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp this
      exact Jmap_inj n (by simpa using hJ0)
    · unfold stdOmega liouvilleTheta
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : i.val < n := i.isLt
      have h2 : ¬ (n + i.val < n) := by omega
      simp [liouvilleZ, h1, h2]
    · have hd : ∀ a b : Fin (2 * n) → ℝ,
          deriv (fun s : ℝ => liouvilleTheta n (x + s • a) b) 0 = liouvilleTheta n a b := fun a b => by
        have hfn : (fun s : ℝ => liouvilleTheta n (x + s • a) b) =
            fun s => liouvilleTheta n x b + s * liouvilleTheta n a b := by
          ext s; unfold liouvilleTheta
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp; ring
        rw [hfn]
        exact (((hasDerivAt_id' (0 : ℝ)).mul_const (liouvilleTheta n a b)).const_add _).deriv.trans (by ring)
      rw [hd u v, hd v u]
      unfold liouvilleTheta stdOmega; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  · -- (2) Isotropic subspace has dimension <= n
    intro n L hL
    have hdisj : Disjoint L (Submodule.map (Jmap n) L) := by
      rw [Submodule.disjoint_def]
      intro w hw hJw
      rcases hJw with ⟨u, hu, rfl⟩
      have h0 : stdOmega n u (Jmap n u) = 0 := hL u hu (Jmap n u) hw
      have hskew : stdOmega n u (Jmap n u) = -stdOmega n (Jmap n u) u := by
        unfold stdOmega; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hdot : ∑ j : Fin (2 * n), Jmap n (Jmap n u) j * u j =
          -(∑ j : Fin (2 * n), (u j) ^ 2) := by
        rw [Jmap_sq, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp; ring
      have hsum0 : ∑ j : Fin (2 * n), (u j) ^ 2 = 0 := by
        rw [hskew, ← dot_Jmap_eq_stdOmega, hdot] at h0; linarith
      have hu0 : u = 0 := funext fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (u r))).mp
          hsum0 j (Finset.mem_univ j))
      simp [hu0]
    have hcard_map : Module.finrank ℝ (Submodule.map (Jmap n) L) = Module.finrank ℝ L :=
      (Submodule.equivMapOfInjective (Jmap n) (Jmap_inj n) L).symm.finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.map (Jmap n) L)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hcard_map] at hsup
    have hle : Module.finrank ℝ ↥(L ⊔ Submodule.map (Jmap n) L) ≤ 2 * n := by
      have := Submodule.finrank_le (L ⊔ Submodule.map (Jmap n) L)
      rwa [Module.finrank_fin_fun ℝ] at this
    omega
  · -- (3) Zero section is Lagrangian and Liouville vanishes on it
    intro n
    refine ⟨fun u hu v hv => by unfold stdOmega; exact Finset.sum_eq_zero fun i _ => by simp [hu i, hv i],
      ?_, fun x _ v hv => by unfold liouvilleTheta; exact Finset.sum_eq_zero fun i _ => by simp [hv i]⟩
    let e : (Fin n → ℝ) ≃ₗ[ℝ] zeroSec n :=
      { toFun := fun a => ⟨fun j => if h : j.val < n then a ⟨j.val, h⟩ else 0,
          fun i => by simp [show ¬ (n + i.val < n) by omega]⟩
        invFun := fun x i => x.1 ⟨i.val, by omega⟩
        left_inv := fun a => by ext i; simp [i.isLt]
        right_inv := fun x => by
          ext j; by_cases h : j.val < n
          · simp [h]
          · simp [h]
            have := x.2 ⟨j.val - n, by omega⟩
            simpa [show n + (j.val - n) = j.val by omega] using this.symm
        map_add' := fun a b => by ext j; by_cases h : j.val < n <;> simp [h]
        map_smul' := fun r a => by ext j; by_cases h : j.val < n <;> simp [h] }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  · -- (4) Pullback curvature identity along C^2 map
    intro k n ι q i j hι
    dsimp only
    have hcomp_c2 : ∀ r : Fin (2 * n), ContDiff ℝ 2 (fun y => ι y r) := fun r =>
      (contDiff_apply ℝ ℝ r).comp hι
    have hcomp_d : ∀ r : Fin (2 * n), Differentiable ℝ (fun y => ι y r) := fun r =>
      (hcomp_c2 r).differentiable (by norm_num)
    have hpd_d : ∀ (a : Fin k) (r : Fin (2 * n)),
        Differentiable ℝ (fun p => pDeriv k a (fun y => ι y r) p) := fun a r => by
      have heq : (fun p => pDeriv k a (fun y => ι y r) p) =
          fun p => fderiv ℝ (fun y => ι y r) p (Pi.single a 1) := funext fun p => by
        let e : Fin k → ℝ := Pi.single a (1 : ℝ)
        have hupd : (fun s : ℝ => Function.update p a s) = fun s => p + (s - p a) • e := by
          ext s t; by_cases hta : t = a
          · subst hta; simp [e, Function.update_self, Pi.single_eq_same]
          · simp [e, Function.update_of_ne hta, Pi.single_eq_of_ne hta]
        have hl : HasDerivAt (fun s : ℝ => p + (s - p a) • e) e (p a) := by
          simpa using (((hasDerivAt_id' (p a)).sub_const _).smul_const e).const_add p
        have hfd0 : HasFDerivAt (fun y => ι y r) (fderiv ℝ (fun y => ι y r) p)
            (p + (p a - p a) • e) := by simpa using (hcomp_d r p).hasFDerivAt
        have hd2 := hfd0.comp_hasDerivAt (p a) hl
        rw [pDeriv, show (fun s : ℝ => ι (Function.update p a s) r) =
            (fun y => ι y r) ∘ fun s => p + (s - p a) • e from
          funext fun s => by dsimp only [Function.comp_def]; rw [congrFun hupd s]]
        exact hd2.deriv
      rw [heq]
      have hfd : Differentiable ℝ (fderiv ℝ (fun y => ι y r)) :=
        ((hcomp_c2 r).fderiv_right (m := 1) le_rfl).differentiable (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).differentiable.comp hfd
    have hprod : ∀ (a b : Fin k),
        pDeriv k a (fun p => liouvilleTheta n (ι p) (fun r => pDeriv k b (fun y => ι y r) p)) q =
        ∑ m : Fin n,
          (pDeriv k a (fun y => ι y ⟨m.val, by omega⟩) q *
              pDeriv k b (fun y => ι y ⟨n + m.val, by omega⟩) q +
            ι q ⟨m.val, by omega⟩ *
              pDeriv k a (pDeriv k b (fun y => ι y ⟨n + m.val, by omega⟩)) q) := fun a b => by
      have hs : HasDerivAt
          (fun s => ∑ m : Fin n, ι (Function.update q a s) ⟨m.val, by omega⟩ *
            pDeriv k b (fun y => ι y ⟨n + m.val, by omega⟩) (Function.update q a s))
          (∑ m : Fin n,
            (pDeriv k a (fun y => ι y ⟨m.val, by omega⟩) q *
                pDeriv k b (fun y => ι y ⟨n + m.val, by omega⟩) q +
              ι q ⟨m.val, by omega⟩ *
                pDeriv k a (pDeriv k b (fun y => ι y ⟨n + m.val, by omega⟩)) q)) (q a) :=
        HasDerivAt.fun_sum fun (m : Fin n) _ => by
          have h1 := hasDerivAt_coord_comp (hcomp_d ⟨m.val, by omega⟩) a q
          have h2 := hasDerivAt_coord_comp (hpd_d b ⟨n + m.val, by omega⟩) a q
          simpa [Pi.mul_def, Function.update_eq_self] using h1.mul h2
      rw [pDeriv]; exact hs.deriv
    have hcurv : pDeriv k i (fun p => liouvilleTheta n (ι p) (fun r => pDeriv k j (fun y => ι y r) p)) q -
        pDeriv k j (fun p => liouvilleTheta n (ι p) (fun r => pDeriv k i (fun y => ι y r) p)) q =
        stdOmega n (fun r => pDeriv k i (fun y => ι y r) q) (fun r => pDeriv k j (fun y => ι y r) q) := by
      rw [hprod i j, hprod j i, ← Finset.sum_sub_distrib, stdOmega]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hasDerivAt_pDeriv_comm (hcomp_c2 ⟨n + m.val, by omega⟩) i j q]
      ring
    exact ⟨hcurv, fun h0 => by rw [hcurv, h0]⟩
  · -- (5) Torsion class annihilated in real cohomology
    intro m hm
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : (1 : ZMod m) = 0 := congrArg Prod.snd h
      have : Fact (1 < m) := ⟨by omega⟩
      exact one_ne_zero h1
    · ext
      · simp
      · simp
    · intro φ
      have h0 : (m : ℝ) * φ ((0 : ℤ), (1 : ZMod m)) = 0 := by
        calc (m : ℝ) * φ ((0 : ℤ), (1 : ZMod m))
            = (m • φ ((0 : ℤ), (1 : ZMod m))) := by rw [nsmul_eq_mul]
          _ = φ (m • ((0 : ℤ), (1 : ZMod m))) := (map_nsmul φ m _).symm
          _ = φ 0 := by congr 1; ext <;> simp
          _ = 0 := map_zero φ
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      exact (mul_eq_zero.mp h0).resolve_left hm_ne

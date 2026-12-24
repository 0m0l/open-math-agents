import OMAStatements.S_mo_328017
import Mathlib

open OMA.S_mo_328017

private lemma pDeriv_contDiff {d : ℕ} {m : ℕ} (j : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) : ContDiff ℝ (m : ℕ) (pDeriv d j f) := by
  have heq : pDeriv d j f = fun x => fderiv ℝ f x (Pi.single j 1) := by
    ext x
    have hupd : HasDerivAt (fun s : ℝ => Function.update x j s) (Pi.single j (1 : ℝ)) (x j) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = j
      · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (x k)
      · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (x j) (x k)
    have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
      rw [Function.update_eq_self]
      have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact ((hf.differentiable hne).differentiableAt (x := x)).hasFDerivAt
    exact (hfd.comp_hasDerivAt (x j) hupd).deriv
  rw [heq]
  have hdf : ContDiff ℝ (m : ℕ) (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp hdf

private lemma pDeriv_comm {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin d) (x : Fin d → ℝ) :
    pDeriv d i (pDeriv d j f) x = pDeriv d j (pDeriv d i f) x := by
  have h1 : ∀ a b : Fin d, pDeriv d a (pDeriv d b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hpd : pDeriv d b f = fun y => fderiv ℝ f y (Pi.single b 1) := by
      ext y
      have hupd : HasDerivAt (fun s : ℝ => Function.update y b s) (Pi.single b (1 : ℝ)) (y b) := by
        rw [hasDerivAt_pi]; intro k; by_cases hk : k = b
        · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (y k)
        · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (y b) (y k)
      have hfd : HasFDerivAt f (fderiv ℝ f y) (Function.update y b (y b)) := by
        rw [Function.update_eq_self]
        exact ((hf.differentiable (by norm_num)).differentiableAt (x := y)).hasFDerivAt
      exact (hfd.comp_hasDerivAt (y b) hupd).deriv
    rw [pDeriv, hpd]
    have hupd : HasDerivAt (fun s : ℝ => Function.update x a s) (Pi.single a (1 : ℝ)) (x a) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = a
      · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (x k)
      · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (x a) (x k)
    have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (Function.update x a (x a)) := by
      rw [Function.update_eq_self]
      have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
      exact ((hd1.differentiable (by norm_num)).differentiableAt (x := x)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (x a)
      (hdf.comp_hasDerivAt (x a) hupd)).deriv
  rw [h1 i j, h1 j i]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq (Pi.single i 1) (Pi.single j 1)

private lemma pDeriv_coord_diff {d : ℕ} (j : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => f (Function.update x j s)) (x j) := by
  have hupd : DifferentiableAt ℝ (fun s : ℝ => Function.update x j s) (x j) := by
    rw [differentiableAt_pi]; intro k; by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  exact ((hf.differentiable (by norm_num)).differentiableAt (x := Function.update x j (x j))).comp (x j) hupd

private lemma pDeriv_add {d : ℕ} (j : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Fin d → ℝ) :
    pDeriv d j (fun y => f y + g y) x = pDeriv d j f x + pDeriv d j g x :=
  deriv_add (pDeriv_coord_diff j hf x) (pDeriv_coord_diff j hg x)

private lemma pDeriv_sub {d : ℕ} (j : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Fin d → ℝ) :
    pDeriv d j (fun y => f y - g y) x = pDeriv d j f x - pDeriv d j g x :=
  deriv_sub (pDeriv_coord_diff j hf x) (pDeriv_coord_diff j hg x)

private lemma pDeriv_neg {d : ℕ} (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    pDeriv d j (fun y => -f y) x = -pDeriv d j f x := by
  let ψ : ℝ → ℝ := fun s => f (Function.update x j s)
  change deriv (-ψ) (x j) = -deriv ψ (x j)
  exact deriv.neg

private lemma pDeriv_const_mul {d : ℕ} (j : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    pDeriv d j (fun y => c * f y) x = c * pDeriv d j f x :=
  deriv_const_mul_field c

private lemma pDeriv_aff_const {d : ℕ} (j : Fin d) (a : ℝ) (b : Fin d → ℝ) :
    pDeriv d j (fun y => a + ∑ k : Fin d, b k * y k) = fun _ => b j := by
  ext x; rw [pDeriv]
  have hfn : (fun s : ℝ => a + ∑ k : Fin d, b k * Function.update x j s k) =
      fun s => (a + ∑ k ∈ Finset.univ.erase j, b k * x k) + b j * s := by
    ext s; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hs : ∑ k ∈ Finset.univ.erase j, b k * Function.update x j s k =
        ∑ k ∈ Finset.univ.erase j, b k * x k :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hs]; ring
  rw [hfn]; exact (((hasDerivAt_id' (x j)).const_mul (b j)).const_add _).deriv.trans (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_328017.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 2D Airy stress tensor
    intro φ x ν a b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h2; ext i j
      fin_cases i <;> fin_cases j <;> simp [airyMat, pDeriv_comm h2 0 1 x]
    · intro h3 i
      have h1_0 : ContDiff ℝ 2 (pDeriv 2 0 φ) := pDeriv_contDiff (m := 2) 0 h3
      have h1_1 : ContDiff ℝ 2 (pDeriv 2 1 φ) := pDeriv_contDiff (m := 2) 1 h3
      rw [Fin.sum_univ_two]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, airyMat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, pDeriv_neg]
      · have hc := pDeriv_comm h1_1 0 1 x; linarith
      · have hc := pDeriv_comm h1_0 1 0 x; linarith
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, airyMat, lap]; ring
    · intro h2; simp [Matrix.det_fin_two, airyMat, pDeriv_comm h2 1 0 x]; ring
    · intro h1
      have haff_d1 : ∀ j : Fin 2, pDeriv 2 j (fun y => φ y + (a + ∑ k : Fin 2, b k * y k)) =
          fun y => pDeriv 2 j φ y + b j := by
        intro j; ext y
        rw [pDeriv_add j h1 (contDiff_const.add (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_apply ℝ ℝ k))) y,
          congrFun (pDeriv_aff_const j a b) y]
      have hpd_const : ∀ (i j : Fin 2) (c : ℝ),
          pDeriv 2 i (fun y => pDeriv 2 j φ y + c) x = pDeriv 2 i (pDeriv 2 j φ) x := by
        intro i j c
        change deriv (fun s => pDeriv 2 j φ (Function.update x i s) + c) (x i) = _
        exact deriv_add_const c
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, airyMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, haff_d1, hpd_const]
    · intro h4
      have h0 : ContDiff ℝ 3 (pDeriv 2 0 φ) := pDeriv_contDiff (m := 3) 0 h4
      have h1 : ContDiff ℝ 3 (pDeriv 2 1 φ) := pDeriv_contDiff (m := 3) 1 h4
      have h00 : ContDiff ℝ 2 (pDeriv 2 0 (pDeriv 2 0 φ)) := pDeriv_contDiff (m := 2) 0 h0
      have h11 : ContDiff ℝ 2 (pDeriv 2 1 (pDeriv 2 1 φ)) := pDeriv_contDiff (m := 2) 1 h1
      have h01 : ContDiff ℝ 2 (pDeriv 2 0 (pDeriv 2 1 φ)) := pDeriv_contDiff (m := 2) 0 h1
      have he00 : (fun y => hookeStrain ν (airyMat φ y) 0 0) =
          fun y => pDeriv 2 1 (pDeriv 2 1 φ) y - ν * pDeriv 2 0 (pDeriv 2 0 φ) y := by
        ext y; simp [hookeStrain, airyMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
      have he11 : (fun y => hookeStrain ν (airyMat φ y) 1 1) =
          fun y => pDeriv 2 0 (pDeriv 2 0 φ) y - ν * pDeriv 2 1 (pDeriv 2 1 φ) y := by
        ext y; simp [hookeStrain, airyMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
      have he01 : (fun y => hookeStrain ν (airyMat φ y) 0 1) =
          fun y => -(1 + ν) * pDeriv 2 0 (pDeriv 2 1 φ) y := by
        ext y; simp [hookeStrain, airyMat]; ring
      have hd00 : pDeriv 2 1 (pDeriv 2 1 (fun y => hookeStrain ν (airyMat φ y) 0 0)) x =
          pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 1 φ))) x -
          ν * pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 0 φ))) x := by
        rw [he00, show pDeriv 2 1 (fun y => pDeriv 2 1 (pDeriv 2 1 φ) y - ν * pDeriv 2 0 (pDeriv 2 0 φ) y) =
            fun y => pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 1 φ)) y - ν * pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 0 φ)) y by
          ext y; rw [pDeriv_sub 1 (h11.of_le (by norm_num)) (contDiff_const.mul (h00.of_le (by norm_num))), pDeriv_const_mul]]
        rw [pDeriv_sub 1 (pDeriv_contDiff (m := 1) 1 h11) (contDiff_const.mul (pDeriv_contDiff (m := 1) 1 h00)), pDeriv_const_mul]
      have hd11 : pDeriv 2 0 (pDeriv 2 0 (fun y => hookeStrain ν (airyMat φ y) 1 1)) x =
          pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 0 φ))) x -
          ν * pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 1 φ))) x := by
        rw [he11, show pDeriv 2 0 (fun y => pDeriv 2 0 (pDeriv 2 0 φ) y - ν * pDeriv 2 1 (pDeriv 2 1 φ) y) =
            fun y => pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 0 φ)) y - ν * pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 1 φ)) y by
          ext y; rw [pDeriv_sub 0 (h00.of_le (by norm_num)) (contDiff_const.mul (h11.of_le (by norm_num))), pDeriv_const_mul]]
        rw [pDeriv_sub 0 (pDeriv_contDiff (m := 1) 0 h00) (contDiff_const.mul (pDeriv_contDiff (m := 1) 0 h11)), pDeriv_const_mul]
      have hd01 : pDeriv 2 0 (pDeriv 2 1 (fun y => hookeStrain ν (airyMat φ y) 0 1)) x =
          -(1 + ν) * pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 1 φ))) x := by
        rw [he01, show pDeriv 2 1 (fun y => -(1 + ν) * pDeriv 2 0 (pDeriv 2 1 φ) y) =
            fun y => -(1 + ν) * pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 1 φ)) y by
          ext y; exact pDeriv_const_mul 1 _ _ y, pDeriv_const_mul]
      have hlap_eq : lap 2 (lap 2 φ) x =
          pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 0 φ))) x +
          pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 1 φ))) x +
          pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 0 φ))) x +
          pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 1 φ))) x := by
        have hl : lap 2 φ = fun y => pDeriv 2 0 (pDeriv 2 0 φ) y + pDeriv 2 1 (pDeriv 2 1 φ) y := by
          ext y; rw [lap, Fin.sum_univ_two]
        rw [lap, Fin.sum_univ_two, hl]
        rw [show pDeriv 2 0 (fun y => pDeriv 2 0 (pDeriv 2 0 φ) y + pDeriv 2 1 (pDeriv 2 1 φ) y) =
            fun y => pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 0 φ)) y + pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 1 φ)) y by
          ext y; exact pDeriv_add 0 (h00.of_le (by norm_num)) (h11.of_le (by norm_num)) y]
        rw [show pDeriv 2 1 (fun y => pDeriv 2 0 (pDeriv 2 0 φ) y + pDeriv 2 1 (pDeriv 2 1 φ) y) =
            fun y => pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 0 φ)) y + pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 1 φ)) y by
          ext y; exact pDeriv_add 1 (h00.of_le (by norm_num)) (h11.of_le (by norm_num)) y]
        rw [pDeriv_add 0 (pDeriv_contDiff (m := 1) 0 h00) (pDeriv_contDiff (m := 1) 0 h11),
          pDeriv_add 1 (pDeriv_contDiff (m := 1) 1 h00) (pDeriv_contDiff (m := 1) 1 h11)]
        ring
      have hc1 : pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 1 φ))) x =
          pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 1 φ))) x := by
        have h_sw : pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 1 φ)) = pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 1 φ)) :=
          funext fun y => pDeriv_comm (h1.of_le (by norm_num)) 1 0 y
        rw [h_sw]
      have hc2 : pDeriv 2 1 (pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 0 φ))) x =
          pDeriv 2 0 (pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 1 φ))) x := by
        have h_a : pDeriv 2 1 (pDeriv 2 0 (pDeriv 2 0 φ)) = pDeriv 2 0 (pDeriv 2 1 (pDeriv 2 0 φ)) :=
          funext fun y => pDeriv_comm (h0.of_le (by norm_num)) 1 0 y
        have h_b : pDeriv 2 1 (pDeriv 2 0 φ) = pDeriv 2 0 (pDeriv 2 1 φ) :=
          funext fun y => pDeriv_comm (h4.of_le (by norm_num)) 1 0 y
        rw [h_a, h_b]
        rw [pDeriv_comm h01 1 0 x, hc1]
      rw [hd00, hd11, hd01, hlap_eq, hc1, hc2]; ring
    · have hlap_eq : lap 2 (fun y => y 0 * (y 0 ^ 2 + y 1 ^ 2)) = fun y => 8 * y 0 := by
        ext y
        have hd0 : pDeriv 2 0 (fun z : Fin 2 → ℝ => z 0 * (z 0 ^ 2 + z 1 ^ 2)) =
            fun z => 3 * z 0 ^ 2 + z 1 ^ 2 := by
          ext z; rw [pDeriv]
          have hfn : (fun s : ℝ => Function.update z 0 s 0 * (Function.update z 0 s 0 ^ 2 + Function.update z 0 s 1 ^ 2)) =
              fun s => s ^ 3 + z 1 ^ 2 * s := by ext s; simp [Function.update_self]; ring
          rw [hfn]
          exact (((hasDerivAt_id' (z 0)).pow 3).add ((hasDerivAt_id' (z 0)).const_mul (z 1 ^ 2))).deriv.trans (by ring)
        have hd1 : pDeriv 2 1 (fun z : Fin 2 → ℝ => z 0 * (z 0 ^ 2 + z 1 ^ 2)) =
            fun z => 2 * z 0 * z 1 := by
          ext z; rw [pDeriv]
          have hfn : (fun s : ℝ => Function.update z 1 s 0 * (Function.update z 1 s 0 ^ 2 + Function.update z 1 s 1 ^ 2)) =
              fun s => z 0 ^ 3 + z 0 * s ^ 2 := by ext s; simp [Function.update_self]; ring
          rw [hfn]
          exact ((hasDerivAt_const (z 1) (z 0 ^ 3)).add (((hasDerivAt_id' (z 1)).pow 2).const_mul (z 0))).deriv.trans (by ring)
        rw [lap, Fin.sum_univ_two, hd0, hd1, pDeriv, pDeriv]
        have h00 : deriv (fun s : ℝ => 3 * Function.update y 0 s 0 ^ 2 + Function.update y 0 s 1 ^ 2) (y 0) = 6 * y 0 := by
          have hfn : (fun s : ℝ => 3 * Function.update y 0 s 0 ^ 2 + Function.update y 0 s 1 ^ 2) =
              fun s => 3 * s ^ 2 + y 1 ^ 2 := by ext s; simp [Function.update_self]
          rw [hfn]
          exact ((((hasDerivAt_id' (y 0)).pow 2).const_mul 3).add_const (y 1 ^ 2)).deriv.trans (by ring)
        have h11 : deriv (fun s : ℝ => 2 * Function.update y 1 s 0 * Function.update y 1 s 1) (y 1) = 2 * y 0 := by
          have hfn : (fun s : ℝ => 2 * Function.update y 1 s 0 * Function.update y 1 s 1) =
              fun s => 2 * y 0 * s := by ext s; simp [Function.update_self]
          rw [hfn]
          exact ((hasDerivAt_id' (y 1)).const_mul (2 * y 0)).deriv.trans (by ring)
        rw [h00, h11]; ring
      refine ⟨congrFun hlap_eq x, ?_⟩
      rw [hlap_eq, lap, Fin.sum_univ_two]
      have hd0 : pDeriv 2 0 (fun y : Fin 2 → ℝ => 8 * y 0) = fun _ => 8 := by
        ext y; rw [pDeriv]
        have hfn : (fun s : ℝ => 8 * Function.update y 0 s 0) = fun s => 8 * s := by ext s; simp
        rw [hfn]; exact ((hasDerivAt_id' (y 0)).const_mul 8).deriv.trans (by ring)
      have hd1 : pDeriv 2 1 (fun y : Fin 2 → ℝ => 8 * y 0) = fun _ => 0 := by
        ext y; rw [pDeriv]
        have hfn : (fun s : ℝ => 8 * Function.update y 1 s 0) = fun _ => 8 * y 0 := by ext s; simp
        rw [hfn, deriv_const]
      rw [hd0, hd1]; simp [pDeriv, deriv_const]
  · -- (2) Piola-Kirchhoff stress tensor
    intro d F Q
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hQ; simp only [pkStress, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q.transpose Q F, hQ, Matrix.one_mul]
    · intro hQ1 hQ2; simp only [pkStress, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q.transpose, hQ2, Matrix.one_mul]
    · intro hF; simp [pkStress, hF]
    · simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.mul_assoc]
  · -- (3) 3D div(curl) = 0 and Beltrami stress tensor
    intro w a x
    refine ⟨?_, ?_, ?_⟩
    · intro hw
      rw [Fin.sum_univ_three]
      have hcw0 : curl3 w 0 = fun y => pDeriv 3 1 (w 2) y - pDeriv 3 2 (w 1) y := rfl
      have hcw1 : curl3 w 1 = fun y => pDeriv 3 2 (w 0) y - pDeriv 3 0 (w 2) y := rfl
      have hcw2 : curl3 w 2 = fun y => pDeriv 3 0 (w 1) y - pDeriv 3 1 (w 0) y := rfl
      rw [hcw0, hcw1, hcw2]
      rw [pDeriv_sub 0 (pDeriv_contDiff (m := 1) 1 (hw 2)) (pDeriv_contDiff (m := 1) 2 (hw 1)),
        pDeriv_sub 1 (pDeriv_contDiff (m := 1) 2 (hw 0)) (pDeriv_contDiff (m := 1) 0 (hw 2)),
        pDeriv_sub 2 (pDeriv_contDiff (m := 1) 0 (hw 1)) (pDeriv_contDiff (m := 1) 1 (hw 0))]
      have hc0 := pDeriv_comm (hw 0) 1 2 x
      have hc1 := pDeriv_comm (hw 1) 2 0 x
      have hc2 := pDeriv_comm (hw 2) 0 1 x
      linarith
    · intro ha; ext i j
      fin_cases i <;> fin_cases j <;> simp [beltramiDiag, pDeriv_comm (ha 0) 1 2 x,
        pDeriv_comm (ha 1) 0 2 x, pDeriv_comm (ha 2) 0 1 x]
    · intro ha i
      have h0_1 : ContDiff ℝ 2 (pDeriv 3 1 (a 0)) := pDeriv_contDiff (m := 2) 1 (ha 0)
      have h0_2 : ContDiff ℝ 2 (pDeriv 3 2 (a 0)) := pDeriv_contDiff (m := 2) 2 (ha 0)
      have h1_0 : ContDiff ℝ 2 (pDeriv 3 0 (a 1)) := pDeriv_contDiff (m := 2) 0 (ha 1)
      have h1_2 : ContDiff ℝ 2 (pDeriv 3 2 (a 1)) := pDeriv_contDiff (m := 2) 2 (ha 1)
      have h2_0 : ContDiff ℝ 2 (pDeriv 3 0 (a 2)) := pDeriv_contDiff (m := 2) 0 (ha 2)
      have h2_1 : ContDiff ℝ 2 (pDeriv 3 1 (a 2)) := pDeriv_contDiff (m := 2) 1 (ha 2)
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, beltramiDiag,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, pDeriv_neg]
      · rw [pDeriv_add 0 (pDeriv_contDiff (m := 1) 2 h1_2) (pDeriv_contDiff (m := 1) 1 h2_1)]
        linarith [pDeriv_comm h1_2 0 2 x, pDeriv_comm h2_1 0 1 x]
      · rw [pDeriv_add 1 (pDeriv_contDiff (m := 1) 0 h2_0) (pDeriv_contDiff (m := 1) 2 h0_2)]
        linarith [pDeriv_comm h2_0 1 0 x, pDeriv_comm h0_2 1 2 x]
      · rw [pDeriv_add 2 (pDeriv_contDiff (m := 1) 1 h0_1) (pDeriv_contDiff (m := 1) 0 h1_0)]
        linarith [pDeriv_comm h0_1 2 1 x, pDeriv_comm h1_0 2 0 x]

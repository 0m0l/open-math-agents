import OMAStatements.S_mo_468336

open MvPolynomial
open scoped BigOperators MatrixOrder Matrix Polynomial
namespace OMA.S_mo_468336.Harm468
variable {n k : ℕ}

noncomputable def D (n : ℕ) : Poly n →ₗ[ℝ] Poly n :=
  ∑ i : Fin n, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap
lemma D_apply (p : Poly n) : D n p = laplacian n p := by simp [D, laplacian, LinearMap.sum_apply]
noncomputable abbrev R (n : ℕ) : Poly n := psum (Fin n) ℝ 2
lemma Dh {p : Poly n} {m : ℕ} (h : p.IsHomogeneous m) : (D n p).IsHomogeneous (m - 2) := by
  rw [D_apply, laplacian]
  apply IsHomogeneous.sum
  intro i hi
  have hh := (h.pderiv (i := i)).pderiv (i := i)
  convert hh using 1 <;> omega
lemma Rh : (R n).IsHomogeneous 2 := by
  unfold R psum
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 2)
lemma Rne (hn : 0 < n) : R n ≠ 0 := by
  intro h
  have h' : (n : ℝ) = 0 := by
    simpa [R, psum] using congrArg (eval (fun _ : Fin n => (1 : ℝ))) h
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) h'
lemma dR (i : Fin n) : pderiv i (R n) = 2 * X i := by
  classical
  simp only [R, psum, map_sum, pderiv_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [pderiv_X_of_ne hji]
  · simp
lemma Drmul {p : Poly n} {m : ℕ} (hp : p.IsHomogeneous m) :
    D n (R n * p) = R n * D n p + (2 * (n : ℝ) + 4 * (m : ℝ)) • p := by
  have h (i : Fin n) : pderiv i (2 * X i : Poly n) = 2 := by
    rw [two_mul, map_add, pderiv_X_self, one_add_one_eq_two]
  have he (i : Fin n) : pderiv i (pderiv i (R n * p)) = 2*p + 4*(X i * pderiv i p) + R n * pderiv i (pderiv i p) := by
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, dR, h]
    ring
  simp only [D_apply, laplacian, he, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_X_mul_pderiv]
  simp [Algebra.smul_def, map_add, map_mul, map_ofNat] <;> ring
lemma Drpow {p : Poly n} {m : ℕ} (hp : p.IsHomogeneous m) (j : ℕ) :
    D n (R n ^ (j + 1) * p) = R n ^ (j + 1) * D n p +
      (2 * ((j : ℝ) + 1) * (2 * (m : ℝ) + (n : ℝ) + 2 * (j : ℝ))) • (R n ^ j * p) := by
  induction j with
  | zero =>
    simp only [zero_add, pow_one, Nat.cast_zero, pow_zero, one_mul, mul_zero, add_zero]
    rw [Drmul hp]
    congr 1
    congr 1
    ring
  | succ j ih =>
    have h := ((Rh (n := n)).pow (j+1)).mul hp
    calc
      _ = R n * D n (R n ^ (j+1) * p) +
        (2 * (n : ℝ) + 4 * ((2 * (j+1) + m : ℕ) : ℝ)) • (R n ^ (j+1) * p) := by
        rw [pow_succ', mul_assoc, Drmul h]
      _ = _ := by
        rw [ih, mul_add, mul_smul_comm, ← mul_assoc (R n) (R n ^ (j+1)), ← pow_succ', ← mul_assoc (R n) (R n ^ j), ← pow_succ', add_assoc, ← add_smul]
        congr 1
        push_cast
        ring
lemma dh0 {p : Poly n} (hp : p.IsHomogeneous 0) (i : Fin n) : pderiv i p = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp (le_antisymm hp.totalDegree_le (Nat.zero_le _)), pderiv_C]
lemma Dsmall {p : Poly n} {m : ℕ} (hp : p.IsHomogeneous m) (hm : m < 2) : D n p = 0 := by
  rw [D_apply, laplacian]
  exact Finset.sum_eq_zero fun i _ => dh0 (by simpa [show m-1 = 0 by omega] using hp.pderiv) i
lemma dit (p : Poly n) (j : ℕ) : (D n)^[j+1] p = D n ((D n)^[j] p) := Function.iterate_succ_apply' _ _ _
lemma dith {p : Poly n} (hp : p.IsHomogeneous k) (j : ℕ) : ((D n)^[j] p).IsHomogeneous (k - 2*j) := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [dit]
    convert Dh ih using 1 <;> omega
lemma Dcomm (i : Fin n) (p : Poly n) : D n (pderiv i p) = pderiv i (D n p) := by
  simp only [D_apply, laplacian, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ext a
  simp only [coeff_pderiv]
  rw [show a + Finsupp.single j 1 + Finsupp.single j 1 + Finsupp.single i 1 =
      a + Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single j 1 by abel]
  by_cases h : j = i
  · subst j; rfl
  · simp [Finsupp.single_eq_of_ne, h, Ne.symm h]
    ring
lemma Drename (e : Equiv.Perm (Fin n)) (p : Poly n) : D n (rename e p) = rename e (D n p) := by
  simp only [D_apply, laplacian, map_sum]
  rw [← Equiv.sum_comp e (fun i => pderiv i (pderiv i (rename e p)))]
  exact Finset.sum_congr rfl fun i _ => by rw [pderiv_rename e.injective, pderiv_rename e.injective]
lemma Dcomponent (p : Poly n) (k : ℕ) : D n (homogeneousComponent (k+2) p) = homogeneousComponent k (D n p) := by
  ext a
  rw [coeff_homogeneousComponent]
  simp only [D_apply, laplacian, coeff_sum, coeff_pderiv, coeff_homogeneousComponent]
  by_cases h : a.degree = k
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (by simp [h])]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by simp; omega)]
    ring

noncomputable def Cj (n k j : ℕ) : ℝ := (-1 : ℝ)^j /
    ∏ t ∈ Finset.range j, (2 * ((t : ℝ) + 1)) * (2 * (k : ℝ) + (n : ℝ) - 2 * (t : ℝ) - 4)
noncomputable def P (n k s : ℕ) : Poly n →ₗ[ℝ] Poly n :=
  ∑ j ∈ Finset.range (s+1), Cj n k j • ((LinearMap.mul ℝ (Poly n) (R n ^ j)).comp ((D n)^j))
lemma P_apply (k s : ℕ) (p : Poly n) : P n k s p =
    ∑ j ∈ Finset.range (s+1), Cj n k j • (R n ^ j * (D n)^[j] p) := by
  simp [P, LinearMap.sum_apply, Module.End.pow_apply]
lemma Pproj (k : ℕ) (p : Poly n) : P n k (k/2) p = harmonicProjection n k p := by
  rw [P_apply, harmonicProjection]
  simp [Cj, show (D n : Poly n → Poly n) = laplacian n from funext D_apply]
lemma Cj0 (n k : ℕ) : Cj n k 0 = 1 := by simp [Cj]
lemma Cjnext {j : ℕ} (hn : 0 < n) (hj : j < k/2) :
    Cj n k (j+1) * ((2 * ((j : ℝ) + 1)) * (2 * (k : ℝ) + (n : ℝ) - 2 * (j : ℝ) - 4)) = - Cj n k j := by
  have h : (2 * ((j : ℝ) + 1)) * (2 * (k : ℝ) + (n : ℝ) - 2 * (j : ℝ) - 4) ≠ 0 := by
    have h₁ : (0 : ℝ) < n := by exact_mod_cast hn
    have h₂ : (2 : ℝ) * (j : ℝ) + 2 ≤ k := by exact_mod_cast (show 2*j+2 ≤ k by omega)
    have h₃ : (0 : ℝ) ≤ j := by positivity
    exact ne_of_gt (mul_pos (by positivity) (by linarith))
  rw [Cj, Cj, Finset.prod_range_succ, pow_succ]
  rw [← div_div, div_mul_cancel₀ _ h, mul_neg_one, neg_div]
lemma Pcancel {p : Poly n} (hp : p.IsHomogeneous k) (hn : 0 < n) (s : ℕ) (hs : s ≤ k/2) :
    D n (P n k s p) = Cj n k s • (R n ^ s * D n ((D n)^[s] p)) := by
  induction s with
  | zero => simp [P_apply, Cj0]
  | succ j ih =>
    have hj : j < k/2 := by omega
    have he : P n k (j+1) p = P n k j p + Cj n k (j+1) • (R n ^ (j+1) * (D n)^[j+1] p) := by
      rw [P_apply, P_apply, Finset.sum_range_succ]
    have hcast : ((k-2*(j+1) : ℕ) : ℝ) = (k : ℝ) - 2*(j : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [he, map_add, ih (by omega), map_smul, Drpow (dith hp (j+1)), hcast, smul_add, smul_smul,
       show 2 * ((j : ℝ) + 1) * (2 * ((k : ℝ) - 2 * (j : ℝ) - 2) + (n : ℝ) + 2 * (j : ℝ)) =
         2 * ((j : ℝ) + 1) * (2 * (k : ℝ) + n - 2 * (j : ℝ) - 4) by ring,
       Cjnext hn hj, dit p j, neg_smul]
    abel
lemma Pker {p : Poly n} (hp : p.IsHomogeneous k) (hn : 0 < n) : D n (P n k (k/2) p) = 0 := by
  rw [Pcancel hp hn _ le_rfl, Dsmall (dith hp _) (by omega), mul_zero, smul_zero]
lemma Pmod (k : ℕ) (p : Poly n) : R n ∣ P n k (k/2) p - p := by
  have he : P n k (k/2) p - p = ∑ j ∈ Finset.range (k/2), Cj n k (j+1) • (R n ^ (j+1) * (D n)^[j+1] p) := by
    rw [P_apply, Finset.sum_range_succ', Cj0]
    simp
  rw [he]
  apply Finset.dvd_sum
  intro j hj
  rw [pow_succ', mul_assoc, ← mul_smul_comm]
  exact dvd_mul_right _ _
lemma Ph {p : Poly n} (hp : p.IsHomogeneous k) : (P n k (k/2) p).IsHomogeneous k := by
  rw [P_apply]
  apply IsHomogeneous.sum
  intro j hj
  have h := (Rh.pow j).mul (dith hp j)
  have he : 2*j + (k - 2*j) = k := by simp only [Finset.mem_range] at hj; omega
  rw [he] at h
  simpa only [smul_eq_C_mul] using h.C_mul (Cj n k j)
lemma Ps {p : Poly n} (hp : p.IsSymmetric) : (P n k (k/2) p).IsSymmetric := by
  intro e
  have h (j : ℕ) : rename e ((D n)^[j] p) = (D n)^[j] p := by
    induction j with
    | zero => exact hp e
    | succ j ih => rw [dit, ← Drename, ih]
  rw [P_apply, map_sum]
  simp only [map_smul, map_mul, map_pow, h, R, rename_psum]
lemma Pself {p : Poly n} (hp : D n p = 0) : P n k (k/2) p = p := by
  have hh (j : ℕ) : (D n)^[j+1] p = 0 := by
    induction j with
    | zero => simpa [dit] using hp
    | succ j ih => rw [dit, ih, map_zero]
  simp [P_apply, Finset.sum_range_succ', Cj0, hh]

noncomputable def mom (w : (Fin n →₀ ℕ) → ℝ) : Poly n →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ w).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
lemma mom_apply (w : (Fin n →₀ ℕ) → ℝ) (p : Poly n) : mom w p = ∑ a ∈ p.support, coeff a p * w a := by
  simp only [mom, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.linearCombination_apply]
  rfl
@[simp] lemma mom_mono (w : (Fin n →₀ ℕ) → ℝ) (a : Fin n →₀ ℕ) (r : ℝ) : mom w (monomial a r) = r * w a := by
  change Finsupp.linearCombination ℝ w (Finsupp.single a r) = _
  simp [smul_eq_mul]
noncomputable def WG (m : ℕ) : ℝ := if m % 2 = 0 then Real.Gamma (((m : ℝ) + 1) / 2) else 0
lemma WG_step (m : ℕ) : WG (m + 1) = (m : ℝ) / 2 * WG (m - 1) := by
  unfold WG
  by_cases h : (m + 1) % 2 = 0
  · have hm : 1 ≤ m := by omega
    rw [if_pos h, if_pos (show (m-1) % 2 = 0 by omega), Nat.cast_sub hm]
    push_cast
    rw [show ((m : ℝ) + 1 + 1) / 2 = (m : ℝ) / 2 + 1 by ring,
        Real.Gamma_add_one (by positivity : (m : ℝ) / 2 ≠ 0)]
    ring_nf
  · rw [if_neg h]
    by_cases h0 : m = 0
    · simp [h0]
    · rw [if_neg (show (m-1) % 2 ≠ 0 by omega), mul_zero]
noncomputable def W (a : Fin n →₀ ℕ) : ℝ := ∏ i : Fin n, WG (a i)
lemma W_unif (a : Fin n →₀ ℕ) : W a =
    if ∀ i : Fin n, a i % 2 = 0 then ∏ i : Fin n, Real.Gamma (((a i : ℝ) + 1) / 2) else 0 := by
  classical
  unfold W
  split_ifs with h
  · simp [WG, h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [WG, hi])
lemma W_step (a : Fin n →₀ ℕ) (i : Fin n) :
    W (a + Finsupp.single i 1) = (a i : ℝ) / 2 * W (a - Finsupp.single i 1) := by
  classical
  have h (b : Fin n →₀ ℕ) : W b = WG (b i) * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, WG (b j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [h (a + Finsupp.single i 1), h (a - Finsupp.single i 1)]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, WG_step, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [Finsupp.single_eq_of_ne hji]
lemma Gadj (i : Fin n) (p : Poly n) : mom W (X i * p) = mom W (pderiv i p) / 2 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq, add_div]
  | monomial a r =>
    rw [X, monomial_mul, one_mul, add_comm, pderiv_monomial, mom_mono, mom_mono, W_step]
    ring
noncomputable def B (p q : Poly n) : ℝ := mom sphereMoment (p*q)
lemma Bdef (p q : Poly n) : B p q = sphereInner p q := mom_apply _ _
lemma Bsymm (p q : Poly n) : B p q = B q p := by simp [B, mul_comm]
@[simp] lemma Bsum {ι : Type*} (s : Finset ι) (p : ι → Poly n) (q : Poly n) : B (∑ i ∈ s, p i) q = ∑ i ∈ s, B (p i) q := by simp [B, Finset.sum_mul]
@[simp] lemma Bsum' {ι : Type*} (s : Finset ι) (p : ι → Poly n) (q : Poly n) : B q (∑ i ∈ s, p i) = ∑ i ∈ s, B q (p i) := by simp [B, Finset.mul_sum]
@[simp] lemma Bsmul (p q : Poly n) (c : ℝ) : B (c • p) q = c * B p q := by simp [B]
@[simp] lemma Bsmul' (p q : Poly n) (c : ℝ) : B p (c • q) = c * B p q := by simp [B]
@[simp] lemma Bzero (p : Poly n) : B 0 p = 0 := by simp [B]
lemma scale_sphere {p q : Poly n} {l : ℕ} (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous l) :
    B p q = (2 / Real.Gamma (((n : ℝ) + (k + l : ℕ)) / 2)) * mom W (p*q) := by
  rw [Bdef, sphereInner, mom_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hd := (hp.mul hq) (mem_support_iff.mp ha)
  change Finsupp.weight (fun _ : Fin n => (1 : ℕ)) a = _ at hd
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at hd
  have hcast : ∑ i : Fin n, (a i : ℝ) = ((k + l : ℕ) : ℝ) := by exact_mod_cast hd
  rw [sphereMoment, hcast, W_unif]
  split_ifs <;> ring
lemma Grec {p q : Poly n} (hp : p.IsHomogeneous k) (hD : D n p = 0) :
    (k : ℝ) * mom W (p*q) = (∑ i : Fin n, mom W (pderiv i p * pderiv i q)) / 2 := by
  calc
    _ = mom W ((k • p) * q) := by rw [smul_mul_assoc, map_nsmul]; simp [nsmul_eq_mul]
    _ = _ := by
      rw [← hp.sum_X_mul_pderiv, Finset.sum_mul, map_sum]
      simp_rw [mul_assoc, Gadj, pderiv_mul, map_add]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul]
      change (mom W (laplacian n p * q) + _) / 2 = _
      simp [← D_apply, hD]
lemma Gorth {l : ℕ} {p q : Poly n} (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous l)
    (hD : D n p = 0) (hlt : l < k) : mom W (p*q) = 0 := by
  induction l generalizing k p q with
  | zero =>
    have h := Grec hp (q := q) hD
    simp [dh0 hq] at h
    exact h.resolve_left (Nat.ne_of_gt hlt)
  | succ l ih =>
    have h := Grec hp (q := q) hD
    have hz (i : Fin n) : mom W (pderiv i p * pderiv i q) = 0 :=
      ih hp.pderiv (by simpa using hq.pderiv (i := i)) (by rw [Dcomm, hD, map_zero]) (by omega)
    simp [hz] at h
    exact h.resolve_left (by omega)
lemma Gpos {p : Poly n} (hp : p.IsHomogeneous k) (hD : D n p = 0) (hp0 : p ≠ 0) : 0 < mom W (p*p) := by
  induction k generalizing p with
  | zero =>
    have h := totalDegree_eq_zero_iff_eq_C.mp (le_antisymm hp.totalDegree_le (Nat.zero_le _))
    have hc : coeff 0 p ≠ 0 := fun hc => hp0 (by rw [h, hc, map_zero])
    have he (r : ℝ) : mom W (C r : Poly n) = r * W (0 : Fin n →₀ ℕ) := mom_mono W 0 r
    have hW : 0 < W (0 : Fin n →₀ ℕ) := by
      unfold W
      apply Finset.prod_pos
      intro i hi
      simpa [WG] using (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1/2))
    have hp' : p*p = C (coeff 0 p * coeff 0 p) := by
      conv_lhs => rw [h]
      exact (map_mul C _ _).symm
    rw [hp', he]
    exact mul_pos (mul_self_pos.mpr hc) hW
  | succ k ih =>
    have h := Grec hp (q := p) hD
    have hz (i : Fin n) : D n (pderiv i p) = 0 := by rw [Dcomm, hD, map_zero]
    have hi (i : Fin n) (hnz : pderiv i p ≠ 0) : 0 < mom W (pderiv i p * pderiv i p) :=
      ih (by simpa using hp.pderiv (i := i)) (hz i) hnz
    have hnz : ∃ i : Fin n, pderiv i p ≠ 0 := by
      by_contra! hz'
      have he := hp.sum_X_mul_pderiv
      simp only [hz', mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at he
      exact hp0 ((mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
    obtain ⟨i, hi'⟩ := hnz
    have hsum : 0 < ∑ i : Fin n, mom W (pderiv i p * pderiv i p) := by
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, hi i hi'⟩
      by_cases h0 : pderiv j p = 0
      · simp [h0]
      · exact (hi j h0).le
    have hp' : 0 < ((k+1 : ℕ) : ℝ) * mom W (p*p) := h.symm ▸ div_pos hsum (by norm_num)
    exact pos_of_mul_pos_right hp' (by positivity)
lemma Gradial {p : Poly n} (hp : p.IsHomogeneous k) : mom W (R n * p) = ((n : ℝ) + k) * mom W p / 2 := by
  have he (i : Fin n) : mom W (X i ^ 2 * p) = (mom W p + mom W (X i * pderiv i p)) / 2 := by
    rw [pow_two, mul_assoc, Gadj, pderiv_mul, pderiv_X_self, one_mul, map_add]
  simp only [R, psum, Finset.sum_mul, map_sum, he, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← map_sum, hp.sum_X_mul_pderiv, map_nsmul]
  simp [nsmul_eq_mul, add_mul]
lemma Hrad (p : Poly n) (k : ℕ) : homogeneousComponent k (R n * p) =
    if 2 ≤ k then R n * homogeneousComponent (k-2) p else 0 := by
  let s := Finset.range (p.totalDegree + 1)
  have hp : (∑ j ∈ s, homogeneousComponent j p) = p := sum_homogeneousComponent p
  calc
    _ = ∑ j ∈ s, homogeneousComponent k (R n * homogeneousComponent j p) := by
      rw [← map_sum, ← Finset.mul_sum, hp]
    _ = _ := by
      by_cases hk : 2 ≤ k
      · rw [if_pos hk]
        calc
          _ = ∑ j ∈ s, R n * homogeneousComponent (k-2) (homogeneousComponent j p) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [homogeneousComponent_of_mem (Rh.mul (homogeneousComponent_isHomogeneous j p)),
                homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous j p)]
            by_cases h : k = 2+j
            · simp [h]
            · simp [h, show k-2 ≠ j by omega]
          _ = _ := by rw [← Finset.mul_sum, ← map_sum, hp]
      · rw [if_neg hk]
        apply Finset.sum_eq_zero
        intro j hj
        rw [homogeneousComponent_of_mem (Rh.mul (homogeneousComponent_isHomogeneous j p)), if_neg (by omega)]
lemma radialKer {p : Poly n} (hp : p.IsHomogeneous k) (hD : D n p = 0) (hd : R n ∣ p) : p = 0 := by
  obtain ⟨q, hq⟩ := hd
  have hh := congrArg (homogeneousComponent k) hq
  rw [homogeneousComponent_eq_self hp, Hrad] at hh
  split_ifs at hh with hk
  · let t := homogeneousComponent (k-2) q
    have ht : t.IsHomogeneous (k-2) := homogeneousComponent_isHomogeneous _ _
    change p = R n * t at hh
    have hz := Gorth hp ht hD (by omega)
    have he : p*p = R n * (p*t) := by nth_rw 2 [hh]; ring
    by_contra hp0
    have hpos := Gpos hp hD hp0
    rw [he, Gradial (hp.mul ht), hz, mul_zero, zero_div] at hpos
    exact lt_irrefl _ hpos
  · exact hh
lemma Prad (hn : 0 < n) {p : Poly n} (hp : p.IsHomogeneous k) (hd : R n ∣ p) : P n k (k/2) p = 0 := by
  apply radialKer (Ph hp) (Pker hp hn)
  simpa using dvd_add (Pmod k p) hd

noncomputable def E (n : ℕ) : Poly n →ₐ[ℝ] Poly n := aeval (fun i : Fin n => esymm (Fin n) ℝ (i.val+1))
lemma E_eq (p : Poly n) : E n p = (esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n) p).val := by
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply]; rfl
lemma Einj : Function.Injective (E n) := by
  intro p q h
  apply (esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).injective
  apply Subtype.ext
  simpa only [← E_eq] using h
lemma Esurj {p : Poly n} (hp : p.IsSymmetric) : ∃ q : Poly n, E n q = p := by
  obtain ⟨q, h⟩ := (esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).surjective ⟨p, hp⟩
  exact ⟨q, (E_eq q).trans (congrArg Subtype.val h)⟩
lemma esh (k : ℕ) : (esymm (Fin n) ℝ k).IsHomogeneous k := by
  rw [esymm]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hc := (Finset.mem_powersetCard.mp hs).2
  simpa [hc] using IsHomogeneous.prod s (X (R := ℝ)) (fun _ => 1) (fun i _ => isHomogeneous_X _ i)
lemma e2 (n : ℕ) : R n = esymm (Fin n) ℝ 1 ^ 2 - 2 * esymm (Fin n) ℝ 2 := by
  unfold R
  rw [psum_eq_mul_esymm_sub_sum _ _ 2 (by decide)]
  have ht : (Finset.HasAntidiagonal.antidiagonal (2 : ℕ)).filter (fun a => a.1 ∈ Set.Ioo 0 2) = {(1,1)} := by decide
  rw [ht]
  simp [esymm_one, pow_two]
  ring
noncomputable def T (m : ℕ) : Poly (m+1) := X 0 ^ 2 - 2 * (if h : 0 < m then X (Fin.succ ⟨0,h⟩) else 0)
lemma ET (m : ℕ) : E (m+1) (T m) = R (m+1) := by
  rw [e2]
  unfold T E
  rw [map_sub, map_pow, map_mul, map_ofNat, aeval_X]
  congr 2
  split_ifs with h
  · rw [aeval_X]; rfl
  · have hm : m = 0 := by omega
    subst m
    rw [map_zero, esymm]
    have hd : Finset.powersetCard 2 (Finset.univ : Finset (Fin 1)) = ∅ := by decide
    rw [hd, Finset.sum_empty]
lemma Tmonic (m : ℕ) : ((finSuccEquiv ℝ m) (T m)).Monic := by
  unfold T
  simp only [map_sub, map_pow, map_mul, map_ofNat, finSuccEquiv_X_zero]
  split_ifs with h
  · rw [finSuccEquiv_X_succ, ← Polynomial.C_ofNat, ← map_mul]
    exact Polynomial.monic_X_pow_sub_C _ (by decide)
  · simp
lemma Tdeg (m : ℕ) : ((finSuccEquiv ℝ m) (T m)).natDegree = 2 := by
  unfold T
  simp only [map_sub, map_pow, map_mul, map_ofNat, finSuccEquiv_X_zero]
  split_ifs with h
  · rw [finSuccEquiv_X_succ, ← Polynomial.C_ofNat, ← map_mul]
    exact Polynomial.natDegree_X_pow_sub_C
  · simp
lemma lowDecomp (m : ℕ) (p : Poly (m+1)) : ∃ b c : Poly (m+1),
    p = b + T m * c ∧ degreeOf 0 b ≤ 1 := by
  let F := finSuccEquiv ℝ m
  let a := F p
  let t := F (T m)
  refine ⟨F.symm (a %ₘ t), F.symm (a /ₘ t), ?_, ?_⟩
  · apply F.injective
    simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]
    exact (Polynomial.modByMonic_add_div a t).symm
  · have h₁ : t ≠ 1 := fun h => by have := Tdeg m; change t.natDegree = 2 at this; simp [h] at this
    have h := Polynomial.natDegree_modByMonic_lt a (Tmonic m) h₁
    change (a %ₘ t).natDegree < t.natDegree at h
    have ht : t.natDegree = 2 := Tdeg m
    rw [ht] at h
    have hb := natDegree_finSuccEquiv (F.symm (a %ₘ t))
    change (F (F.symm (a %ₘ t))).natDegree = _ at hb
    rw [F.apply_symm_apply] at hb
    rw [← hb]
    exact Nat.le_of_lt_succ h
lemma Tlow {m : ℕ} {p : Poly (m+1)} (hb : degreeOf (0 : Fin (m+1)) p ≤ 1) (hp : T m ∣ p) : p = 0 := by
  let F := finSuccEquiv ℝ m
  by_contra h0
  have hn : F p ≠ 0 := fun h => h0 (F.injective (h.trans (map_zero F).symm))
  have hh : (F p).natDegree < (F (T m)).natDegree := by
    rw [Tdeg]
    exact Nat.lt_succ_of_le ((natDegree_finSuccEquiv p).trans_le hb)
  exact (Tmonic m).not_dvd_of_natDegree_lt hn hh (map_dvd F hp)

noncomputable def wt (a : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, (i.val+1) * a i
noncomputable def idx (a : SeedIndex n k) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a.val i).val)
lemma idx_apply (a : SeedIndex n k) (i : Fin n) : idx a i = (a.val i).val := by simp [idx]
lemma idx_inj : Function.Injective (idx (n := n) (k := k)) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact Fin.ext (by simpa [idx_apply] using congrArg (fun f : Fin n →₀ ℕ => f i) h)
lemma wtidx (a : SeedIndex n k) : wt (idx a) = k := by simpa only [wt, idx_apply] using a.property.2
lemma mkidx (a : Fin (n+1) →₀ ℕ) (ha : a 0 ≤ 1) : ∃ b : SeedIndex (n+1) (wt a), idx b = a := by
  have hb (i : Fin (n+1)) : a i < wt a + 1 := by
    have h₁ := Finset.single_le_sum (f := fun i : Fin (n+1) => (i.val + 1) * a i) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₂ : a i ≤ (i.val + 1) * a i := by simpa only [one_mul] using Nat.mul_le_mul_right (a i) (show 1 ≤ i.val + 1 by omega)
    exact Nat.lt_succ_of_le (h₂.trans h₁)
  refine ⟨⟨fun i => ⟨a i, hb i⟩, ?_, rfl⟩, ?_⟩
  · intro i hi
    have he : i = 0 := Fin.ext hi
    simpa [he] using ha
  · ext i
    rw [idx_apply]
lemma Emono (a : Fin n →₀ ℕ) (c : ℝ) : E n (monomial a c) = c • ∏ i : Fin n, (esymm (Fin n) ℝ (i.val+1)) ^ a i := by
  have h : monomial a c = c • (monomial a 1 : Poly n) := by simp [smul_monomial]
  rw [h, map_smul, ← prod_X_pow_eq_monomial, map_prod]
  simp only [E, map_pow, aeval_X]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
lemma Emonoh (a : Fin n →₀ ℕ) (c : ℝ) : (E n (monomial a c)).IsHomogeneous (wt a) := by
  rw [Emono, smul_eq_C_mul]
  exact (IsHomogeneous.prod _ _ _ fun i _ => (esh _).pow (a i)).C_mul c
lemma Emons (p : Poly n) : (E n p).IsSymmetric := E_eq p ▸ (esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n) p).property
lemma SeedP (a : SeedIndex n k) : P n k (k/2) (E n (monomial (idx a) 1)) = projectedSeed n k a := by
  rw [Pproj, Emono]
  simp only [one_smul, projectedSeed, idx_apply]
lemma SeedH (a : SeedIndex n k) : (projectedSeed n k a).IsHomogeneous k := by
  rw [← SeedP]
  apply Ph
  simpa only [wtidx] using Emonoh (idx a) 1
lemma SeedK (hn : 0 < n) (a : SeedIndex n k) : D n (projectedSeed n k a) = 0 := by
  rw [← SeedP]
  exact Pker (by simpa only [wtidx] using Emonoh (idx a) 1) hn
lemma SeedS (a : SeedIndex n k) : (projectedSeed n k a).IsSymmetric := by
  rw [← SeedP]
  exact Ps (Emons _)
lemma sourceSum (b : Poly (n+1)) (hb : degreeOf 0 b ≤ 1) (k : ℕ) :
    P (n+1) k (k/2) (homogeneousComponent k (E (n+1) b)) ∈ Submodule.span ℝ (Set.range (projectedSeed (n+1) k)) := by
  have hE : E (n+1) b = ∑ a ∈ b.support, E (n+1) (monomial a (coeff a b)) := by
    rw [← map_sum]
    exact congrArg (E (n+1)) (as_sum b)
  rw [hE, map_sum, map_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [homogeneousComponent_of_mem (Emonoh a (coeff a b))]
  split_ifs with h
  · have hs := (le_degreeOf_of_mem_support 0 ha).trans hb
    obtain ⟨i, hi⟩ := mkidx a hs
    subst k
    have he : monomial a (coeff a b) = coeff a b • (monomial (idx i) 1 : Poly (n+1)) := by simp [hi, smul_monomial]
    rw [he, map_smul, map_smul, SeedP]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · simp
noncomputable def M (x : SeedIndex n k → ℝ) : Poly n := ∑ a, x a • monomial (idx a) 1
lemma seedCoeff (x : SeedIndex n k → ℝ) (i : SeedIndex n k) : coeff (idx i) (M x) = x i := by
  classical
  simp [M, coeff_sum, coeff_smul, coeff_monomial, idx_inj.eq_iff, mul_ite]
lemma seeddeg (x : SeedIndex (n+1) k → ℝ) : degreeOf 0 (M x) ≤ 1 := by
  unfold M
  apply (degreeOf_sum_le 0 _ _).trans
  apply Finset.sup_le
  intro a ha
  rw [smul_monomial, smul_eq_mul, mul_one]
  by_cases h : x a = 0
  · simp [h]
  · rw [degreeOf_eq_sup, support_monomial, if_neg h, Finset.sup_singleton, idx_apply]
    exact a.property.1 0 rfl
lemma pcombo (x : SeedIndex n k → ℝ) : P n k (k/2) (E n (M x)) = ∑ i, x i • projectedSeed n k i := by
  simp only [M, map_sum, map_smul, SeedP]
lemma comboNonzero (hn : 0 < n) (x : SeedIndex n k → ℝ) (hx : x ≠ 0) : (∑ i, x i • projectedSeed n k i) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  intro h
  have hh := Pmod k (E (m+1) (M x))
  rw [pcombo, h, zero_sub, dvd_neg] at hh
  obtain ⟨q, hq⟩ := hh
  have hqs : q.IsSymmetric := by
    intro e
    have he := congrArg (rename e) hq
    rw [Emons _ e, map_mul, R, rename_psum] at he
    exact mul_left_cancel₀ (Rne hn) (he.symm.trans hq)
  obtain ⟨t, ht⟩ := Esurj hqs
  have hL : M x = T m * t := Einj (by rw [map_mul, ET, ht]; exact hq)
  have hZero := Tlow (seeddeg x) (Dvd.intro t hL.symm)
  apply hx
  funext i
  simpa [hZero] using (seedCoeff x i).symm
lemma perSpan (hn : 0 < n) {p : Poly n} (hp : p.IsHomogeneous k) (hD : D n p = 0) (hs : p.IsSymmetric) :
    p ∈ Submodule.span ℝ (Set.range (projectedSeed n k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨p', hp'⟩ := Esurj hs
  obtain ⟨b, c, he, hb⟩ := lowDecomp m p'
  have heq : p = E (m+1) b + R (m+1) * E (m+1) c := by rw [← hp', he, map_add, map_mul, ET]
  have hc := congrArg (homogeneousComponent k) heq
  rw [homogeneousComponent_eq_self hp, map_add] at hc
  have hr : R (m+1) ∣ homogeneousComponent k (R (m+1) * E (m+1) c) := by
    rw [Hrad]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  have hev := congrArg (P (m+1) k (k/2)) hc
  rw [Pself hD, map_add, Prad hn (homogeneousComponent_isHomogeneous _ _) hr, add_zero] at hev
  rw [hev]
  exact sourceSum b hb k

noncomputable abbrev S (n k : ℕ) := CFC.sqrt (gram n k)
noncomputable abbrev A (n k : ℕ) := (S n k)⁻¹
lemma whiten (h : (gram n k).PosDef) : A n k * gram n k * A n k = 1 := by
  have hh := h.posSemidef.nonneg
  have hu : IsUnit (S n k) := (CFC.isUnit_sqrt_iff _ hh).mpr h.isUnit
  have hd : IsUnit (S n k).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hp : S n k * S n k = gram n k := CFC.sqrt_mul_sqrt_self _ hh
  rw [← hp, ← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul, Matrix.mul_nonsing_inv _ hd]
lemma AScomm (i j : SeedIndex n k) : A n k i j = A n k j i := by
  have ha : (S n k).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (gram n k))).isHermitian
  have he : (S n k)ᵀ = S n k := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ha.eq
  have hA : (A n k)ᵀ = A n k := by rw [Matrix.transpose_nonsing_inv, he]
  exact congrFun (congrFun hA j) i
lemma Bcomb (x y : SeedIndex n k → ℝ) :
    B (∑ i, x i • projectedSeed n k i) (∑ i, y i • projectedSeed n k i) = dotProduct x ((gram n k).mulVec y) := by
  rw [Bsum]
  simp only [Bsum', Bsmul, Bsmul', Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Bdef]
    change y j * (x i * sphereInner (projectedSeed n k i) (projectedSeed n k j)) = x i * (sphereInner (projectedSeed n k i) (projectedSeed n k j) * y j)
    ring
lemma Bbasis (h : (gram n k).PosDef) (i j : SeedIndex n k) :
    B (orthonormalPoly n k i) (orthonormalPoly n k j) = (1 : Matrix (SeedIndex n k) (SeedIndex n k) ℝ) i j := by
  change B (∑ r, A n k r i • projectedSeed n k r) (∑ r, A n k r j • projectedSeed n k r) = _
  rw [Bcomb, ← whiten h, mul_assoc]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r hr
  rw [AScomm r i]
lemma gramPos (hn : 0 < n) : (gram n k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    change star (gram n k j i) = gram n k i j
    rw [star_trivial]
    exact (Bdef _ _).symm.trans ((Bsymm (projectedSeed n k j) (projectedSeed n k i)).trans (Bdef _ _))
  · intro x hx
    rw [star_trivial, ← Bcomb]
    let p : Poly n := ∑ i, x i • projectedSeed n k i
    change 0 < B p p
    have hp : p.IsHomogeneous k := IsHomogeneous.sum _ _ _ fun i _ => by
      simpa only [smul_eq_C_mul] using (SeedH i).C_mul (x i)
    have hD : D n p = 0 := by simp [p, SeedK hn]
    rw [scale_sphere hp hp]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos (div_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))) (Gpos hp hD (comboNonzero hn x hx))
lemma span_reverse (h : (gram n k).PosDef) (i : SeedIndex n k) :
    projectedSeed n k i = ∑ j, S n k j i • orthonormalPoly n k j := by
  have hu : IsUnit (S n k) := (CFC.isUnit_sqrt_iff _ h.posSemidef.nonneg).mpr h.isUnit
  have hd : IsUnit (S n k).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hA : A n k * S n k = 1 := Matrix.nonsing_inv_mul _ hd
  symm
  change (∑ j, S n k j i • (∑ r, A n k r j • projectedSeed n k r)) = _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, mul_comm (S n k _ _)]
  change (∑ r, (A n k * S n k) r i • projectedSeed n k r) = _
  rw [hA, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply_ne hji]
  · simp
lemma orthoH (i : SeedIndex n k) : (orthonormalPoly n k i).IsHomogeneous k := by
  unfold orthonormalPoly
  dsimp only
  exact IsHomogeneous.sum _ _ _ fun j _ => by
    simpa only [smul_eq_C_mul] using (SeedH j).C_mul (A n k j i)
lemma orthoK (hn : 0 < n) (i : SeedIndex n k) : D n (orthonormalPoly n k i) = 0 := by
  simp [orthonormalPoly, SeedK hn]
lemma orthoS (i : SeedIndex n k) : (orthonormalPoly n k i).IsSymmetric := by
  intro e
  unfold orthonormalPoly
  dsimp only
  simp only [map_sum, map_smul, SeedS _ e]
noncomputable abbrev b (n : ℕ) (i : Σ k : ℕ, SeedIndex n k) : Poly n := orthonormalPoly n i.1 i.2
lemma all_orth (hn : 0 < n) (i j : Σ k : ℕ, SeedIndex n k) : B (b n i) (b n j) = if i = j then 1 else 0 := by
  classical
  rcases i with ⟨k,i⟩
  rcases j with ⟨l,j⟩
  by_cases h : k = l
  · subst l
    simp [b, Bbasis (gramPos hn), Matrix.one_apply]
  · rw [if_neg (fun he => h (congrArg Sigma.fst he))]
    change B (orthonormalPoly n k i) (orthonormalPoly n l j) = 0
    rcases lt_or_gt_of_ne h with hh | hh
    · rw [Bsymm, scale_sphere (orthoH j) (orthoH i), Gorth (orthoH j) (orthoH i) (orthoK hn j) hh, mul_zero]
    · rw [scale_sphere (orthoH i) (orthoH j), Gorth (orthoH i) (orthoH j) (orthoK hn i) hh, mul_zero]
lemma all_indep (hn : 0 < n) : LinearIndependent ℝ (b n) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have he := congrArg (fun p => B p (b n i)) hg
  simp only [Bsum, Bsmul, Bzero, all_orth hn, mul_ite, mul_one, mul_zero] at he
  simpa [hi] using he
noncomputable def HS (n : ℕ) : Submodule ℝ (Poly n) := (D n).ker ⊓ (symmetricSubalgebra (Fin n) ℝ).toSubmodule
lemma HSdef (p : Poly n) : p ∈ HS n ↔ D n p = 0 ∧ p.IsSymmetric := Iff.rfl
lemma spans (hn : 0 < n) (p : Poly n) : p ∈ Submodule.span ℝ (Set.range (b n)) ↔ D n p = 0 ∧ p.IsSymmetric := by
  constructor
  · intro hp
    apply (HSdef p).mp
    refine (Submodule.span_le.mpr ?_) hp
    rintro _ ⟨⟨k,i⟩, rfl⟩
    exact (HSdef _).mpr ⟨orthoK hn i, orthoS i⟩
  · rintro ⟨hD, hs⟩
    rw [← sum_homogeneousComponent p]
    apply Submodule.sum_mem
    intro k hk
    have hH := homogeneousComponent_isHomogeneous k p
    have hS : (homogeneousComponent k p).IsSymmetric := fun e => by rw [rename_homogeneousComponent, hs e]
    have hK : D n (homogeneousComponent k p) = 0 := by
      by_cases h : k < 2
      · exact Dsmall hH h
      · obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
        rw [Dcomponent, hD, map_zero]
    refine (Submodule.span_le.mpr ?_) (perSpan hn hH hK hS)
    rintro _ ⟨i, rfl⟩
    rw [span_reverse (gramPos hn) i]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k,j⟩, rfl⟩)
end OMA.S_mo_468336.Harm468

open OMA.S_mo_468336.Harm468

theorem OMA.solution : type_of% @OMA.S_mo_468336.main := by
  classical
  intro n hn
  change (∀ i : Σ k : ℕ, OMA.S_mo_468336.SeedIndex n k, (b n i).IsHomogeneous i.1) ∧ _
  refine ⟨fun i => orthoH i.2, ?_, ?_, all_indep hn, ?_⟩
  · intro i
    simpa [Bdef] using all_orth hn i i
  · intro i j hij
    simpa only [Bdef, if_neg hij] using all_orth hn i j
  · intro p
    simpa only [D_apply] using spans hn p

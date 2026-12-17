import OMAStatements.S_mo_99910

namespace IrreducibilityCommutantProof

open OMA.S_mo_99910

private lemma mulVec_add_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    Matrix.mulVec M (v + w) = Matrix.mulVec M v + Matrix.mulVec M w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma add_mulVec_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Matrix.mulVec (M + N) v = Matrix.mulVec M v + Matrix.mulVec N v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

private lemma sub_mulVec_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Matrix.mulVec (M - N) v = Matrix.mulVec M v - Matrix.mulVec N v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

private lemma zero_mulVec_eq {n : ℕ} (v : Fin n → ℂ) :
    Matrix.mulVec (0 : Matrix (Fin n) (Fin n) ℂ) v = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.zero_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero]

private lemma mulVec_zero_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.mulVec M 0 = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma mulVec_smul_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (v : Fin n → ℂ) :
    Matrix.mulVec M (c • v) = c • Matrix.mulVec M v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma smul_mulVec_eq {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Matrix.mulVec (c • M) v = c • Matrix.mulVec M v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma one_mulVec_eq {n : ℕ} (v : Fin n → ℂ) :
    Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℂ) v = v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, one_mul]
  · intro j _ hji
    rw [if_neg (Ne.symm hji), zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma mulVec_mul_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Matrix.mulVec (M * N) v = Matrix.mulVec M (Matrix.mulVec N v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma sum_mulVec_eq {ι : Type} {n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Matrix.mulVec (∑ g ∈ s, f g) v = ∑ g ∈ s, Matrix.mulVec (f g) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_mulVec_eq v
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [add_mulVec_eq, ih]

private lemma mulVec_basis {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Matrix.mulVec M (fun k => if k = j then (1 : ℂ) else 0) i = M i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
  · intro k _ hkj
    rw [if_neg hkj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma eq_of_mulVec_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ v : Fin n → ℂ, Matrix.mulVec M v = Matrix.mulVec N v) : M = N := by
  apply Matrix.ext
  intro i j
  have hij := congrFun (h (fun k => if k = j then (1 : ℂ) else 0)) i
  rw [mulVec_basis, mulVec_basis] at hij
  exact hij

private lemma submodule_sum_mem {ι : Type} {n : ℕ} (W : Submodule ℂ (Fin n → ℂ))
    (s : Finset ι) (f : ι → Fin n → ℂ) (hf : ∀ g ∈ s, f g ∈ W) :
    (∑ g ∈ s, f g) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact W.zero_mem
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact W.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun g hg => hf g (Finset.mem_insert_of_mem hg))

private lemma poly_sum_coeff {ι : Type} (s : Finset ι) (f : ι → Polynomial ℂ) (m : ℕ) :
    (∑ b ∈ s, f b).coeff m = ∑ b ∈ s, (f b).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma finrank_fin_complex (k : ℕ) : Module.finrank ℂ (Fin k → ℂ) = k := by
  simp

private lemma finrank_complex_self : Module.finrank ℂ ℂ = 1 := by
  simp

private lemma finrank_le_of_injective {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : V →ₗ[ℂ] W) (hf : Function.Injective f) :
    Module.finrank ℂ V ≤ Module.finrank ℂ W := by
  have h1 : Module.finrank ℂ V = Module.finrank ℂ (LinearMap.range f) :=
    (LinearEquiv.ofInjective f hf).finrank_eq
  have h2 : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ W :=
    Submodule.finrank_le (LinearMap.range f)
  omega

private lemma commutant_all {G : Type} [Group G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G)
    (hS : Subgroup.closure S = ⊤) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ commutantOf rho S) (g : G) :
    M * rho g = rho g * M := by
  let H : Subgroup G :=
    { carrier := {x : G | M * rho x = rho x * M}
      one_mem' := by
        show M * rho 1 = rho 1 * M
        rw [map_one, mul_one, one_mul]
      mul_mem' := by
        intro a b ha hb
        have ha' : M * rho a = rho a * M := ha
        have hb' : M * rho b = rho b * M := hb
        show M * rho (a * b) = rho (a * b) * M
        calc M * rho (a * b)
            = (M * rho a) * rho b := by rw [map_mul, mul_assoc]
          _ = (rho a * M) * rho b := by rw [ha']
          _ = rho a * (M * rho b) := by rw [mul_assoc]
          _ = rho a * (rho b * M) := by rw [hb']
          _ = rho (a * b) * M := by rw [map_mul, mul_assoc]
      inv_mem' := by
        intro a ha
        have ha' : M * rho a = rho a * M := ha
        show M * rho a⁻¹ = rho a⁻¹ * M
        have hinv1 : rho a⁻¹ * rho a = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        have hinv2 : rho a * rho a⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        calc M * rho a⁻¹
            = (rho a⁻¹ * rho a) * (M * rho a⁻¹) := by rw [hinv1, one_mul]
          _ = rho a⁻¹ * ((rho a * M) * rho a⁻¹) := by simp only [mul_assoc]
          _ = rho a⁻¹ * ((M * rho a) * rho a⁻¹) := by rw [← ha']
          _ = rho a⁻¹ * (M * (rho a * rho a⁻¹)) := by simp only [mul_assoc]
          _ = rho a⁻¹ * M := by rw [hinv2, mul_one] }
  have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr (fun s hs => hM s hs)
  rw [hS] at hle
  exact hle (Subgroup.mem_top g)

private lemma exists_poly_annihilating_vec {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∃ v : Fin n → ℂ, v ≠ 0 ∧
      Matrix.mulVec (Polynomial.aeval M p) v = 0 := by
  let v0 : Fin n → ℂ := fun k => if k = ⟨0, hn⟩ then 1 else 0
  have hv0 : v0 ≠ 0 := by
    intro h
    have h0 : v0 ⟨0, hn⟩ = 0 := congrFun h ⟨0, hn⟩
    change (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then (1 : ℂ) else 0) = 0 at h0
    rw [if_pos rfl] at h0
    exact one_ne_zero h0
  let T : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c => ∑ k : Fin (n + 1), c k • Matrix.mulVec (M ^ (k : ℕ)) v0
      map_add' := fun c d => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hc_ex : ∃ c : Fin (n + 1) → ℂ, c ≠ 0 ∧ T c = 0 := by
    by_contra h
    simp only [not_exists, not_and] at h
    have hzero : ∀ c : Fin (n + 1) → ℂ, T c = 0 → c = 0 := by
      intro c hc
      by_contra hc_ne
      exact h c hc_ne hc
    have hinj : Function.Injective T := by
      intro a b hab
      have hsub : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
      exact sub_eq_zero.mp (hzero (a - b) hsub)
    have hle : Module.finrank ℂ (Fin (n + 1) → ℂ) ≤ Module.finrank ℂ (Fin n → ℂ) :=
      finrank_le_of_injective T hinj
    rw [finrank_fin_complex (n + 1), finrank_fin_complex n] at hle
    omega
  rcases hc_ex with ⟨c, hc_ne, hTc⟩
  have hk0 : ∃ k : Fin (n + 1), c k ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hc_ne (funext h)
  rcases hk0 with ⟨k0, hk0⟩
  let p : Polynomial ℂ := ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hcoeff : p.coeff (k0 : ℕ) = c k0 := by
      change (∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).coeff (k0 : ℕ) = c k0
      rw [poly_sum_coeff]
      rw [Finset.sum_eq_single k0]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hkk
        have hne : (k : ℕ) ≠ (k0 : ℕ) := fun h => hkk (Fin.ext h)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h
        · omega
        · rw [mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k0) hk
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact hk0 hcoeff.symm
  have haeval : Polynomial.aeval M p = ∑ k : Fin (n + 1), c k • M ^ (k : ℕ) := by
    simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
  refine ⟨p, hp_ne, v0, hv0, ?_⟩
  rw [haeval, sum_mulVec_eq]
  simp only [smul_mulVec_eq]
  exact hTc

private lemma exists_eigenvalue_of_poly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∀ d : ℕ, ∀ p : Polynomial ℂ, p ≠ 0 → p.natDegree ≤ d →
      ∀ v : Fin n → ℂ, v ≠ 0 → Matrix.mulVec (Polynomial.aeval M p) v = 0 →
      ∃ c : ℂ, ∃ w : Fin n → ℂ, w ≠ 0 ∧ Matrix.mulVec M w = c • w := by
  intro d
  induction d with
  | zero =>
    intro p hp hp_deg v hv_ne hv
    have hdeg0 : p.natDegree = 0 := by omega
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h0
      apply hp
      rw [hpC, h0, map_zero]
    rw [hpC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec_eq,
      one_mulVec_eq] at hv
    have hv0 : v = 0 := by
      calc v = (p.coeff 0)⁻¹ • (p.coeff 0 • v) := by
            rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = (p.coeff 0)⁻¹ • 0 := by rw [hv]
        _ = 0 := by rw [smul_zero]
    exact absurd hv0 hv_ne
  | succ d ih =>
    intro p hp hp_deg v hv_ne hv
    by_cases hle : p.natDegree ≤ d
    · exact ih p hp hle v hv_ne hv
    · have hdeg_ne : p.degree ≠ 0 := by
        intro h0
        have hnd : p.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      rcases IsAlgClosed.exists_root p hdeg_ne with ⟨z, hz⟩
      rcases Polynomial.dvd_iff_isRoot.mpr hz with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro h0
        apply hp
        rw [hq, h0, mul_zero]
      have hlin_deg : (Polynomial.X - Polynomial.C z).natDegree = 1 := by
        simp only [Polynomial.natDegree_X_sub_C]
      have hlin_ne : Polynomial.X - Polynomial.C z ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hlin_deg
        omega
      have hmul_deg : p.natDegree = 1 + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul hlin_ne hq_ne, hlin_deg]
      have hq_deg : q.natDegree ≤ d := by omega
      let w : Fin n → ℂ := Matrix.mulVec (Polynomial.aeval M q) v
      have haeval_lin : Polynomial.aeval M (Polynomial.X - Polynomial.C z) =
          M - z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have hw_zero : Matrix.mulVec (M - z • (1 : Matrix (Fin n) (Fin n) ℂ)) w = 0 := by
        calc Matrix.mulVec (M - z • (1 : Matrix (Fin n) (Fin n) ℂ)) w
            = Matrix.mulVec (Polynomial.aeval M (Polynomial.X - Polynomial.C z) *
                Polynomial.aeval M q) v := by
              rw [haeval_lin, mulVec_mul_eq]
          _ = Matrix.mulVec (Polynomial.aeval M ((Polynomial.X - Polynomial.C z) * q)) v := by
              rw [map_mul]
          _ = Matrix.mulVec (Polynomial.aeval M p) v := by
              rw [← hq]
          _ = 0 := hv
      by_cases hw : w = 0
      · exact ih q hq_ne hq_deg v hv_ne hw
      · refine ⟨z, w, hw, ?_⟩
        rw [sub_mulVec_eq, smul_mulVec_eq, one_mulVec_eq] at hw_zero
        exact sub_eq_zero.mp hw_zero

private lemma exists_eigenvalue_of_pos {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ c : ℂ, ∃ v : Fin n → ℂ, v ≠ 0 ∧ Matrix.mulVec M v = c • v := by
  rcases exists_poly_annihilating_vec hn M with ⟨p, hp, v, hv_ne, hv⟩
  exact exists_eigenvalue_of_poly M p.natDegree p hp le_rfl v hv_ne hv

private lemma commutant_scalar_of_irred {G : Type} [Group G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G) (hS : Subgroup.closure S = ⊤)
    (hn : 0 < n)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) → W = ⊥ ∨ W = ⊤)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ commutantOf rho S) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rcases exists_eigenvalue_of_pos hn M with ⟨c, v, hv_ne, hv_eig⟩
  let W : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {w : Fin n → ℂ | Matrix.mulVec M w = c • w}
      add_mem' := by
        intro a b ha hb
        have ha' : Matrix.mulVec M a = c • a := ha
        have hb' : Matrix.mulVec M b = c • b := hb
        show Matrix.mulVec M (a + b) = c • (a + b)
        rw [mulVec_add_eq, ha', hb', smul_add]
      zero_mem' := by
        show Matrix.mulVec M 0 = c • (0 : Fin n → ℂ)
        rw [mulVec_zero_eq, smul_zero]
      smul_mem' := by
        intro r a ha
        have ha' : Matrix.mulVec M a = c • a := ha
        show Matrix.mulVec M (r • a) = c • (r • a)
        rw [mulVec_smul_eq, ha', smul_smul, smul_smul, mul_comm] }
  have hW_inv : ∀ g : G, ∀ w ∈ W, Matrix.mulVec (rho g) w ∈ W := by
    intro g w hw
    have hw' : Matrix.mulVec M w = c • w := hw
    show Matrix.mulVec M (Matrix.mulVec (rho g) w) = c • Matrix.mulVec (rho g) w
    have hcomm : M * rho g = rho g * M := commutant_all rho S hS hM g
    calc Matrix.mulVec M (Matrix.mulVec (rho g) w)
        = Matrix.mulVec (M * rho g) w := (mulVec_mul_eq M (rho g) w).symm
      _ = Matrix.mulVec (rho g * M) w := by rw [hcomm]
      _ = Matrix.mulVec (rho g) (Matrix.mulVec M w) := mulVec_mul_eq (rho g) M w
      _ = Matrix.mulVec (rho g) (c • w) := by rw [hw']
      _ = c • Matrix.mulVec (rho g) w := mulVec_smul_eq (rho g) c w
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hv_mem : v ∈ W := hv_eig
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  have hW_top : W = ⊤ := by
    rcases hirr W hW_inv with hbot | htop
    · exact absurd hbot hW_ne_bot
    · exact htop
  refine ⟨c, eq_of_mulVec_eq fun w => ?_⟩
  have hw_mem : w ∈ W := by
    rw [hW_top]
    exact Submodule.mem_top
  have hw_eig : Matrix.mulVec M w = c • w := hw_mem
  rw [hw_eig, smul_mulVec_eq, one_mulVec_eq]

private lemma finrank_commutant_eq_one_of_irred {G : Type} [Group G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G) (hS : Subgroup.closure S = ⊤)
    (hn : 0 < n)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank ℂ (commutantOf rho S) = 1 := by
  have h1_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ commutantOf rho S := by
    intro s _
    rw [one_mul, mul_one]
  let e : ℂ ≃ₗ[ℂ] commutantOf rho S :=
    { toFun := fun c => ⟨c • (1 : Matrix (Fin n) (Fin n) ℂ), (commutantOf rho S).smul_mem c h1_mem⟩
      invFun := fun M => M.1 ⟨0, hn⟩ ⟨0, hn⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change (a + b) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • (1 : Matrix (Fin n) (Fin n) ℂ)
        rw [add_smul]
      map_smul' := fun a b => by
        apply Subtype.ext
        change (a • b) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          a • (b • (1 : Matrix (Fin n) (Fin n) ℂ))
        rw [smul_eq_mul, mul_smul]
      left_inv := fun c => by
        change (c • (1 : Matrix (Fin n) (Fin n) ℂ)) ⟨0, hn⟩ ⟨0, hn⟩ = c
        rw [Matrix.smul_apply, Matrix.one_apply, if_pos rfl, smul_eq_mul, mul_one]
      right_inv := fun M => by
        apply Subtype.ext
        rcases commutant_scalar_of_irred rho S hS hn hirr M.2 with ⟨c, hc⟩
        have hdiag : M.1 ⟨0, hn⟩ ⟨0, hn⟩ = c := by
          rw [hc, Matrix.smul_apply, Matrix.one_apply, if_pos rfl, smul_eq_mul, mul_one]
        change M.1 ⟨0, hn⟩ ⟨0, hn⟩ • (1 : Matrix (Fin n) (Fin n) ℂ) = M.1
        rw [hdiag, ← hc] }
  rw [← e.finrank_eq]
  exact finrank_complex_self

private lemma pos_of_finrank_commutant_eq_one {G : Type} [Group G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G)
    (hdim : Module.finrank ℂ (commutantOf rho S) = 1) :
    0 < n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  let e : (Fin 0 → ℂ) ≃ₗ[ℂ] commutantOf rho S :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      map_add' := fun _ _ => by rw [add_zero]
      map_smul' := fun _ _ => by rw [smul_zero]
      left_inv := fun v => funext fun i => Fin.elim0 i
      right_inv := fun M => Subtype.ext (Matrix.ext fun i _ => Fin.elim0 i) }
  have h0 : Module.finrank ℂ (commutantOf rho S) = 0 := by
    rw [← e.finrank_eq]
    exact finrank_fin_complex 0
  omega

private lemma exists_proj_matrix {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ,
      (∀ v : Fin n → ℂ, Matrix.mulVec P v ∈ W) ∧
      (∀ w ∈ W, Matrix.mulVec P w = w) := by
  rcases exists_isCompl W with ⟨W', hcompl⟩
  have hdecomp : ∀ v : Fin n → ℂ, ∃ w : Fin n → ℂ, w ∈ W ∧ v - w ∈ W' := by
    intro v
    have hv : v ∈ W ⊔ W' := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with ⟨w, hw, w', hw', hsum⟩
    refine ⟨w, hw, ?_⟩
    have heq : v - w = w' := by
      rw [← hsum]
      abel
    rw [heq]
    exact hw'
  let proj : (Fin n → ℂ) → (Fin n → ℂ) := fun v => Classical.choose (hdecomp v)
  have hproj_mem : ∀ v, proj v ∈ W := fun v => (Classical.choose_spec (hdecomp v)).1
  have hproj_sub : ∀ v, v - proj v ∈ W' := fun v => (Classical.choose_spec (hdecomp v)).2
  have hproj_uniq : ∀ v w, w ∈ W → v - w ∈ W' → proj v = w := by
    intro v w hw hvw
    have hmemW : proj v - w ∈ W := W.sub_mem (hproj_mem v) hw
    have hmemW' : proj v - w ∈ W' := by
      have heq : proj v - w = (v - w) - (v - proj v) := by abel
      rw [heq]
      exact W'.sub_mem hvw (hproj_sub v)
    have hinf : proj v - w ∈ W ⊓ W' := Submodule.mem_inf.mpr ⟨hmemW, hmemW'⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hinf
    exact sub_eq_zero.mp hinf
  have hproj_self : ∀ w ∈ W, proj w = w := by
    intro w hw
    apply hproj_uniq w w hw
    rw [sub_self]
    exact W'.zero_mem
  have hproj_add : ∀ u v, proj (u + v) = proj u + proj v := by
    intro u v
    apply hproj_uniq (u + v) (proj u + proj v) (W.add_mem (hproj_mem u) (hproj_mem v))
    have heq : (u + v) - (proj u + proj v) = (u - proj u) + (v - proj v) := by abel
    rw [heq]
    exact W'.add_mem (hproj_sub u) (hproj_sub v)
  have hproj_smul : ∀ (c : ℂ) v, proj (c • v) = c • proj v := by
    intro c v
    apply hproj_uniq (c • v) (c • proj v) (W.smul_mem c (hproj_mem v))
    have heq : c • v - c • proj v = c • (v - proj v) := by rw [smul_sub]
    rw [heq]
    exact W'.smul_mem c (hproj_sub v)
  have hproj_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin n → ℂ),
      proj (∑ k ∈ s, f k) = ∑ k ∈ s, proj (f k) := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hproj_self 0 W.zero_mem
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [hproj_add, ih]
  let e : Fin n → (Fin n → ℂ) := fun j k => if k = j then (1 : ℂ) else 0
  let P : Matrix (Fin n) (Fin n) ℂ := fun i j => proj (e j) i
  have hP_mulVec : ∀ v : Fin n → ℂ, Matrix.mulVec P v = proj v := by
    intro v
    have hv_decomp : v = ∑ j : Fin n, v j • e j := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · change v k = v k * (if k = k then (1 : ℂ) else 0)
        rw [if_pos rfl, mul_one]
      · intro j _ hjk
        change v j * (if k = j then (1 : ℂ) else 0) = 0
        rw [if_neg (Ne.symm hjk), mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    funext i
    calc Matrix.mulVec P v i
        = ∑ j : Fin n, proj (e j) i * v j := by
          simp only [Matrix.mulVec, dotProduct, P]
      _ = ∑ j : Fin n, v j * proj (e j) i := by
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = (∑ j : Fin n, v j • proj (e j)) i := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = proj (∑ j : Fin n, v j • e j) i := by
          rw [hproj_sum]
          simp only [hproj_smul]
      _ = proj v i := by
          rw [← hv_decomp]
  refine ⟨P, ?_, ?_⟩
  · intro v
    rw [hP_mulVec]
    exact hproj_mem v
  · intro w hw
    rw [hP_mulVec]
    exact hproj_self w hw

private lemma exists_invariant_proj_matrix {G : Type} [Group G] [Fintype G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ))
    (hW_inv : ∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) :
    ∃ P' : Matrix (Fin n) (Fin n) ℂ,
      (∀ h : G, P' * rho h = rho h * P') ∧
      (∀ v : Fin n → ℂ, Matrix.mulVec P' v ∈ W) ∧
      (∀ w ∈ W, Matrix.mulVec P' w = w) := by
  rcases exists_proj_matrix W with ⟨P, hP_im, hP_fix⟩
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  let N : ℂ := (Fintype.card G : ℂ)
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P' : Matrix (Fin n) (Fin n) ℂ := N⁻¹ • ∑ g : G, rho g * P * rho g⁻¹
  refine ⟨P', ?_, ?_, ?_⟩
  · intro h
    simp only [P', Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
    apply congrArg (N⁻¹ • ·)
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    show (rho g * P * rho g⁻¹) * rho h = rho h * (rho (h⁻¹ * g) * P * rho (h⁻¹ * g)⁻¹)
    have h1 : rho h * rho (h⁻¹ * g) = rho g := by
      rw [← map_mul, mul_inv_cancel_left]
    have h2 : rho (h⁻¹ * g)⁻¹ = rho g⁻¹ * rho h := by
      rw [mul_inv_rev, inv_inv, map_mul]
    calc (rho g * P * rho g⁻¹) * rho h
        = rho g * P * (rho g⁻¹ * rho h) := by simp only [mul_assoc]
      _ = (rho h * rho (h⁻¹ * g)) * P * rho (h⁻¹ * g)⁻¹ := by rw [h1, h2]
      _ = rho h * (rho (h⁻¹ * g) * P * rho (h⁻¹ * g)⁻¹) := by simp only [mul_assoc]
  · intro v
    simp only [P', smul_mulVec_eq, sum_mulVec_eq]
    apply W.smul_mem
    refine submodule_sum_mem W Finset.univ _ fun g _ => ?_
    rw [mulVec_mul_eq, mulVec_mul_eq]
    exact hW_inv g _ (hP_im _)
  · intro w hw
    simp only [P', smul_mulVec_eq, sum_mulVec_eq]
    have hterm : ∀ g : G, Matrix.mulVec (rho g * P * rho g⁻¹) w = w := by
      intro g
      rw [mulVec_mul_eq, mulVec_mul_eq]
      rw [hP_fix (Matrix.mulVec (rho g⁻¹) w) (hW_inv g⁻¹ w hw)]
      rw [← mulVec_mul_eq, ← map_mul, mul_inv_cancel, map_one, one_mulVec_eq]
    have hsum_const : (∑ _g : G, w) = N • w := by
      funext i
      simp only [N, Finset.sum_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Pi.smul_apply, smul_eq_mul]
    have hsum_eq : (∑ g : G, Matrix.mulVec (rho g * P * rho g⁻¹) w) = N • w := by
      rw [Finset.sum_congr rfl fun g _ => hterm g]
      exact hsum_const
    rw [hsum_eq, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]

private lemma irred_of_finrank_commutant_eq_one {G : Type} [Group G] [Fintype G] {n : ℕ}
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G)
    (hdim : Module.finrank ℂ (commutantOf rho S) = 1)
    (W : Submodule ℂ (Fin n → ℂ))
    (hW_inv : ∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · by_cases htop : W = ⊤
    · exact Or.inr htop
    · exfalso
      rcases exists_invariant_proj_matrix rho W hW_inv with ⟨P', hP'_comm, hP'_im, hP'_fix⟩
      have hw0 : ∃ w : Fin n → ℂ, w ∈ W ∧ w ≠ 0 := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        apply hbot
        apply Submodule.ext
        intro x
        simp only [Submodule.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact W.zero_mem⟩
      rcases hw0 with ⟨w0, hw0_mem, hw0_ne⟩
      have hu0 : ∃ u : Fin n → ℂ, u ∉ W := by
        by_contra h
        simp only [not_exists, not_not] at h
        apply htop
        apply Submodule.ext
        intro x
        exact ⟨fun _ => Submodule.mem_top, fun _ => h x⟩
      rcases hu0 with ⟨u0, hu0_notmem⟩
      have h1_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ commutantOf rho S := by
        intro s _
        rw [one_mul, mul_one]
      have hP'_mem : P' ∈ commutantOf rho S := fun s _ => hP'_comm s
      let e1 : commutantOf rho S := ⟨1, h1_mem⟩
      let e2 : commutantOf rho S := ⟨P', hP'_mem⟩
      let φ : (Fin 2 → ℂ) →ₗ[ℂ] commutantOf rho S :=
        { toFun := fun c => c 0 • e1 + c 1 • e2
          map_add' := fun a b => by
            simp only [Pi.add_apply, add_smul]
            abel
          map_smul' := fun r c => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        have hsub : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hmat : (a 0 - b 0) • (1 : Matrix (Fin n) (Fin n) ℂ) + (a 1 - b 1) • P' = 0 :=
          congrArg Subtype.val hsub
        have hu_eq : (a 0 - b 0) • u0 + (a 1 - b 1) • Matrix.mulVec P' u0 = 0 := by
          have h : Matrix.mulVec
              ((a 0 - b 0) • (1 : Matrix (Fin n) (Fin n) ℂ) + (a 1 - b 1) • P') u0 = 0 := by
            rw [hmat, zero_mulVec_eq]
          rw [add_mulVec_eq, smul_mulVec_eq, one_mulVec_eq, smul_mulVec_eq] at h
          exact h
        have hα : a 0 - b 0 = 0 := by
          by_contra hne
          have hmem : (a 0 - b 0) • u0 ∈ W := by
            have heq : (a 0 - b 0) • u0 = -((a 1 - b 1) • Matrix.mulVec P' u0) := by
              calc (a 0 - b 0) • u0
                  = ((a 0 - b 0) • u0 + (a 1 - b 1) • Matrix.mulVec P' u0) -
                      (a 1 - b 1) • Matrix.mulVec P' u0 := by abel
                _ = 0 - (a 1 - b 1) • Matrix.mulVec P' u0 := by rw [hu_eq]
                _ = -((a 1 - b 1) • Matrix.mulVec P' u0) := by abel
            rw [heq]
            exact W.neg_mem (W.smul_mem _ (hP'_im u0))
          have hu_mem : u0 ∈ W := by
            have heq : u0 = (a 0 - b 0)⁻¹ • ((a 0 - b 0) • u0) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [heq]
            exact W.smul_mem _ hmem
          exact hu0_notmem hu_mem
        have hw_eq : (a 1 - b 1) • w0 = 0 := by
          have h : Matrix.mulVec
              ((a 0 - b 0) • (1 : Matrix (Fin n) (Fin n) ℂ) + (a 1 - b 1) • P') w0 = 0 := by
            rw [hmat, zero_mulVec_eq]
          rw [hα, zero_smul, zero_add, smul_mulVec_eq, hP'_fix w0 hw0_mem] at h
          exact h
        have hβ : a 1 - b 1 = 0 := by
          by_contra hne
          have hw_zero : w0 = 0 := by
            calc w0 = (a 1 - b 1)⁻¹ • ((a 1 - b 1) • w0) := by
                  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
              _ = (a 1 - b 1)⁻¹ • 0 := by rw [hw_eq]
              _ = 0 := by rw [smul_zero]
          exact hw0_ne hw_zero
        funext i
        have hi : i = 0 ∨ i = 1 := by
          rcases i with ⟨k, hk⟩
          have hk' : k = 0 ∨ k = 1 := by omega
          rcases hk' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hi with rfl | rfl
        · exact sub_eq_zero.mp hα
        · exact sub_eq_zero.mp hβ
      have hle : Module.finrank ℂ (Fin 2 → ℂ) ≤ Module.finrank ℂ (commutantOf rho S) :=
        finrank_le_of_injective φ hφ_inj
      rw [finrank_fin_complex 2, hdim] at hle
      omega

theorem main_proof : ∀ (G : Type) [Group G] [Fintype G] (n : ℕ)
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G), Subgroup.closure S = ⊤ →
    ((0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) →
        W = ⊥ ∨ W = ⊤) ↔
      Module.finrank ℂ (commutantOf rho S) = 1) := by
  intro G _ _ n rho S hS
  constructor
  · rintro ⟨hn, hirr⟩
    exact finrank_commutant_eq_one_of_irred rho S hS hn hirr
  · intro hdim
    refine ⟨pos_of_finrank_commutant_eq_one rho S hdim, ?_⟩
    intro W hW_inv
    exact irred_of_finrank_commutant_eq_one rho S hdim W hW_inv

end IrreducibilityCommutantProof

theorem OMA.solution : type_of% @OMA.S_mo_99910.main := IrreducibilityCommutantProof.main_proof

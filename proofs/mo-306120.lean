import OMAStatements.S_mo_306120
import Mathlib

namespace OMA.Proof_mo_306120

open Polynomial MvPolynomial

abbrev F2 := ZMod 2
abbrev R1 := Polynomial F2
abbrev R2 := Polynomial R1

private lemma char2_two_eq_zero (A : Type*) [Ring A] [CharP A 2] : (2 : A) = 0 := by
  simpa using CharP.cast_eq_zero A 2

private lemma char2_add_self {A : Type*} [Ring A] [CharP A 2] (x : A) : x + x = 0 := by
  have h : (2 : A) * x = 0 := by
    rw [char2_two_eq_zero, zero_mul]
  rw [two_mul] at h
  exact h

private lemma char2_neg_eq {A : Type*} [Ring A] [CharP A 2] (x : A) : -x = x := by
  have h := char2_add_self x
  exact neg_eq_of_add_eq_zero_left h

private lemma char2_sub_eq_add {A : Type*} [Ring A] [CharP A 2] (x y : A) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

private lemma char2_add_pow_two_pow {A : Type*} [CommRing A] [CharP A 2] (x y : A) :
    ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_mul, char2_add_pow_two_pow x y m]
    have h2 : ∀ a b : A, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      ring_nf
      simp [char2_two_eq_zero A]
    rw [h2, ← pow_mul, ← pow_mul]

/-- The element Y in R2 = (F2[Y])[X]. -/
private noncomputable def Y2 : R2 := Polynomial.C Polynomial.X

/-- The element X in R2 = (F2[Y])[X]. -/
private noncomputable def X2 : R2 := Polynomial.X

private lemma finrank_R1_quot_X_pow (n : ℕ) :
    Module.finrank F2 (R1 ⧸ Ideal.span ({Polynomial.X ^ n} : Set R1)) = n := by
  have hm : (Polynomial.X ^ n : R1).Monic := Polynomial.monic_X_pow n
  by_cases hn : n = 0
  · subst hn
    have htop : Ideal.span ({(Polynomial.X : R1) ^ 0} : Set R1) = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    rw [htop]
    have : Subsingleton (R1 ⧸ (⊤ : Ideal R1)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  · have hdeg : (Polynomial.X ^ n : R1).natDegree = n := Polynomial.natDegree_X_pow n
    let pb := AdjoinRoot.powerBasis' hm
    have hfr : Module.finrank F2 (AdjoinRoot (Polynomial.X ^ n : R1)) = n := by
      rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hdeg]
    exact hfr

private lemma finrank_R2_quot_Y_pow_monic (n : ℕ) (p : R2) (hp : p.Monic) :
    Module.finrank F2 (R2 ⧸ Ideal.span ({Y2 ^ n, p} : Set R2)) = p.natDegree * n := by
  by_cases hn : n = 0
  · subst hn
    have h1 : (1 : R2) ∈ Ideal.span ({Y2 ^ 0, p} : Set R2) := by
      rw [pow_zero]
      exact Ideal.subset_span (Set.mem_insert 1 _)
    have htop : Ideal.span ({Y2 ^ 0, p} : Set R2) = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
    rw [htop, mul_zero]
    have : Subsingleton (R2 ⧸ (⊤ : Ideal R2)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  · let J1 : Ideal R1 := Ideal.span ({Polynomial.X ^ n} : Set R1)
    let B := R1 ⧸ J1
    let π : R1 →ₐ[F2] B := Ideal.Quotient.mkₐ F2 J1
    let φ : R2 →ₐ[F2] Polynomial B := Polynomial.mapAlgHom π
    have hφ_surj : Function.Surjective φ :=
      Polynomial.map_surjective π.toRingHom Ideal.Quotient.mk_surjective
    let pB : Polynomial B := φ p
    have hpB_monic : pB.Monic := hp.map π.toRingHom
    have hnt_B : Nontrivial B := by
      rw [Ideal.Quotient.nontrivial_iff]
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      rcases htop with ⟨q, hq⟩
      have hdeg := congr_arg Polynomial.natDegree hq
      simp only [Polynomial.natDegree_one] at hdeg
      by_cases hq0 : q = 0
      · subst hq0; simp at hq
      · rw [Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hq0,
          Polynomial.natDegree_X_pow] at hdeg
        omega
    have hpB_deg : pB.natDegree = p.natDegree := by
      have := hnt_B
      exact hp.natDegree_map π.toRingHom
    let ψ : R2 →ₐ[F2] AdjoinRoot pB := (AdjoinRoot.mkₐ pB).restrictScalars F2 |>.comp φ
    have hψ_surj : Function.Surjective ψ :=
      (Ideal.Quotient.mk_surjective).comp hφ_surj
    have hker : RingHom.ker ψ.toRingHom = Ideal.span ({Y2 ^ n, p} : Set R2) := by
      ext f
      simp only [RingHom.mem_ker, AlgHom.coe_toRingHom]
      constructor
      · intro hf
        have hf' : pB ∣ φ f := AdjoinRoot.mk_eq_zero.mp hf
        rcases hf' with ⟨gB, hgB⟩
        rcases hφ_surj gB with ⟨g, rfl⟩
        have hdiff : φ (f - p * g) = 0 := by
          rw [map_sub, map_mul, hgB, sub_self]
        have hmem_Y : f - p * g ∈ Ideal.span ({Y2 ^ n} : Set R2) := by
          have hcoeff : ∀ i, (f - p * g).coeff i ∈ J1 := by
            intro i
            have hi := congr_arg (fun r => r.coeff i) hdiff
            simp only [φ, Polynomial.coe_mapAlgHom, Polynomial.coeff_map, Polynomial.coeff_zero] at hi
            exact Ideal.Quotient.eq_zero_iff_mem.mp hi
          rw [Ideal.mem_span_singleton]
          have hdiv : ∀ i, Polynomial.X ^ n ∣ (f - p * g).coeff i := fun i =>
            Ideal.mem_span_singleton.mp (hcoeff i)
          choose c hc using hdiv
          let s : R2 := ∑ i ∈ (f - p * g).support, Polynomial.monomial i (c i)
          refine ⟨s, ?_⟩
          apply Polynomial.ext
          intro i
          rw [show Y2 ^ n = Polynomial.C (Polynomial.X ^ n) by simp [Y2, map_pow]]
          rw [Polynomial.coeff_C_mul]
          simp only [s, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          rw [Finset.sum_ite_eq']
          split_ifs with hi
          · exact hc i
          · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
        have h1 : f - p * g ∈ Ideal.span ({Y2 ^ n, p} : Set R2) :=
          Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem_Y
        have h2 : p * g ∈ Ideal.span ({Y2 ^ n, p} : Set R2) :=
          Ideal.mul_mem_right g _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        have h3 := Ideal.add_mem _ h1 h2
        rwa [sub_add_cancel] at h3
      · intro hf
        show f ∈ RingHom.ker ψ.toRingHom
        refine Ideal.span_le.mpr ?_ hf
        intro x hx
        rcases hx with rfl | hx
        · change ψ (Y2 ^ n) = 0
          have hφY : φ (Y2 ^ n) = 0 := by
            rw [show Y2 ^ n = Polynomial.C (Polynomial.X ^ n) by simp [Y2, map_pow]]
            simp only [φ, Polynomial.coe_mapAlgHom, Polynomial.map_C]
            have h0 : (π : R1 →+* B) (Polynomial.X ^ n) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [h0, map_zero]
          simp [ψ, hφY]
        · rw [Set.mem_singleton_iff.mp hx]
          change AdjoinRoot.mk pB pB = 0
          exact AdjoinRoot.mk_self
    let e := Ideal.quotientKerAlgEquivOfSurjective hψ_surj
    have hfr1 : Module.finrank F2 (R2 ⧸ Ideal.span ({Y2 ^ n, p} : Set R2)) =
        Module.finrank F2 (AdjoinRoot pB) := by
      rw [← hker]
      exact e.toLinearEquiv.finrank_eq
    rw [hfr1]
    have : Module.Free F2 B := Module.Free.of_divisionRing F2 B
    have : Module.Finite F2 B := by
      let pb1 := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow n : (Polynomial.X ^ n : R1).Monic)
      exact Module.Finite.of_basis pb1.basis
    let pb2 := AdjoinRoot.powerBasis' hpB_monic
    have : Module.Free B (AdjoinRoot pB) := Module.Free.of_basis pb2.basis
    have : Module.Finite B (AdjoinRoot pB) := Module.Finite.of_basis pb2.basis
    have : IsScalarTower F2 B (AdjoinRoot pB) :=
      ⟨fun c b x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        change Ideal.Quotient.mk _ ((c • b) • a) = Ideal.Quotient.mk _ (c • (b • a))
        rw [smul_assoc]⟩
    have hmul := Module.finrank_mul_finrank F2 B (AdjoinRoot pB)
    rw [← hmul, finrank_R1_quot_X_pow n]
    have hfr2 : Module.finrank B (AdjoinRoot pB) = p.natDegree := by
      have := hnt_B
      rw [pb2.finrank, AdjoinRoot.powerBasis'_dim, hpB_deg]
    rw [hfr2, mul_comm]

/-- Coprimality of X^q and Y^q in R2. -/
private lemma R2_X_Y_coprime (q : ℕ) (u v : R2) (h : u * X2 ^ q + v * Y2 ^ q = 0) :
    ∃ w : R2, u = w * Y2 ^ q ∧ v = w * X2 ^ q := by
  have hY : Y2 ^ q = Polynomial.C (Polynomial.X ^ q) := by simp [Y2, map_pow]
  have hXdiv : X2 ^ q ∣ v := by
    rw [X2, Polynomial.X_pow_dvd_iff]
    intro d hd
    have hc := congr_arg (fun r => r.coeff d) h
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, X2, Polynomial.coeff_mul_X_pow',
      if_neg (not_le.mpr hd), zero_add, hY, Polynomial.coeff_mul_C] at hc
    exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero q Polynomial.X_ne_zero)
  rcases hXdiv with ⟨w, hw⟩
  refine ⟨w, ?_, by rw [hw, mul_comm]⟩
  have h' : (u + w * Y2 ^ q) * X2 ^ q = 0 := by
    calc (u + w * Y2 ^ q) * X2 ^ q
        = u * X2 ^ q + (X2 ^ q * w) * Y2 ^ q := by ring
      _ = u * X2 ^ q + v * Y2 ^ q := by rw [← hw]
      _ = 0 := h
  have h0 : u + w * Y2 ^ q = 0 :=
    (mul_eq_zero.mp h').resolve_right (pow_ne_zero q Polynomial.X_ne_zero)
  have := eq_neg_of_add_eq_zero_left h0
  rw [char2_neg_eq] at this
  exact this

private noncomputable def σBase : R1 →ₐ[F2] R2 :=
  Polynomial.aeval (X2 + Y2)

private noncomputable def σ : R2 →ₐ[F2] R2 :=
  Polynomial.eval₂AlgHom σBase X2 (fun _ => Commute.all _ _)

private lemma σ_X2 : σ X2 = X2 := by
  simp [σ, X2]

private lemma σ_Y2 : σ Y2 = X2 + Y2 := by
  simp [σ, Y2, σBase]

private lemma σ_X2_add_Y2 : σ (X2 + Y2) = Y2 := by
  rw [map_add, σ_X2, σ_Y2, ← add_assoc, char2_add_self, zero_add]

private lemma σ_comp_σ : σ.comp σ = AlgHom.id F2 R2 := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    change σ (σ Y2) = Y2
    rw [σ_Y2, σ_X2_add_Y2]
  · change σ (σ X2) = X2
    rw [σ_X2, σ_X2]

private noncomputable def liftIdealQ {W : Type*} [AddCommGroup W] [Module F2 W] (K : Ideal R2)
    (f : R2 →ₗ[F2] W) (hf : ∀ x ∈ K, f x = 0) : (R2 ⧸ K) →ₗ[F2] W :=
  { toFun := fun x => Quotient.liftOn' x f (fun a b h => by
      have hEq : Ideal.Quotient.mk K a = Ideal.Quotient.mk K b := Quotient.sound h
      have hab : a - b ∈ K := Ideal.Quotient.eq.mp hEq
      have h0 := hf (a - b) hab
      rw [map_sub, sub_eq_zero] at h0
      exact h0)
    map_add' := fun x y => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
      exact map_add f a b
    map_smul' := fun c x => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      exact map_smul f c a }

private lemma σ_invol (f : R2) : σ (σ f) = f := by
  have := AlgHom.congr_fun σ_comp_σ f
  simpa using this

private noncomputable def σEquiv : R2 ≃ₐ[F2] R2 :=
  AlgEquiv.ofAlgHom σ σ σ_comp_σ σ_comp_σ

private lemma R2_X_XY_coprime (k : ℕ) (a c : R2) (h : a * X2 ^ k + c * (X2 + Y2) ^ k = 0) :
    ∃ d : R2, c = d * X2 ^ k := by
  have hσ := congr_arg σ h
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_zero, σ_X2, σ_X2_add_Y2] at hσ
  rcases R2_X_Y_coprime k (σ a) (σ c) hσ with ⟨w, _, hw⟩
  refine ⟨σ w, ?_⟩
  have := congr_arg σ hw
  rw [σ_invol, map_mul, map_pow, σ_X2] at this
  exact this

/-- Key dimension formula: for q = 2^m and 0 ≤ k ≤ q,
    dim_{F2} R2 / (X^n, Y^n, (X+Y)^n) = q^2 + 3*k^2 where n = q + k. -/
private lemma finrank_R2_quot_main (m k : ℕ) (hk : k ≤ 2 ^ m) :
    Module.finrank F2 (R2 ⧸ Ideal.span ({X2 ^ (2 ^ m + k), Y2 ^ (2 ^ m + k),
      (X2 + Y2) ^ (2 ^ m + k)} : Set R2)) = (2 ^ m) ^ 2 + 3 * k ^ 2 := by
  set q := 2 ^ m
  set I : Ideal R2 := Ideal.span ({X2 ^ (q + k), Y2 ^ (q + k), (X2 + Y2) ^ (q + k)} : Set R2)
  set J : Ideal R2 := Ideal.span ({X2 ^ q, Y2 ^ q} : Set R2)
  have hXYq : (X2 + Y2) ^ q = X2 ^ q + Y2 ^ q := char2_add_pow_two_pow X2 Y2 m
  have hIJ : I ≤ J := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl)
    · rw [pow_add]
      exact Ideal.mul_mem_right _ J (Ideal.subset_span (Set.mem_insert _ _))
    · rw [pow_add]
      exact Ideal.mul_mem_right _ J (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · rw [pow_add, hXYq]
      exact Ideal.mul_mem_right _ J (Ideal.add_mem J
        (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  -- First compute finrank (R2 ⧸ J) = q^2
  have hfr_J : Module.finrank F2 (R2 ⧸ J) = q ^ 2 := by
    have hJeq : J = Ideal.span ({Y2 ^ q, X2 ^ q} : Set R2) := by
      simp only [J, Set.pair_comm]
    rw [hJeq, finrank_R2_quot_Y_pow_monic q (X2 ^ q) (Polynomial.monic_X_pow q)]
    simp only [X2, Polynomial.natDegree_X_pow, sq]
  -- Define the submodule Mk ⊆ R2 × R2
  let M : Submodule R2 (R2 × R2) :=
    Submodule.span R2 {(X2 ^ k, 0), (0, Y2 ^ k), ((X2 + Y2) ^ k, (X2 + Y2) ^ k)}
  -- Surjection φ : R2 × R2 →ₗ[R2] J, (u, v) ↦ u * X^q + v * Y^q
  let φ : (R2 × R2) →ₗ[R2] R2 :=
    LinearMap.smulRight (LinearMap.fst R2 R2 R2) (X2 ^ q) +
    LinearMap.smulRight (LinearMap.snd R2 R2 R2) (Y2 ^ q)
  have hφ_apply : ∀ p : R2 × R2, φ p = p.1 * X2 ^ q + p.2 * Y2 ^ q := fun p => by
    simp [φ, smul_eq_mul]
  have hφ_range : LinearMap.range φ = J := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      rw [hφ_apply]
      exact Ideal.add_mem J
        (Ideal.mul_mem_left J _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left J _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact ⟨(1, 0), by simp [hφ_apply]⟩
      · exact ⟨(0, 1), by simp [hφ_apply]⟩
  -- Show ker φ ≤ M
  have hker_le : LinearMap.ker φ ≤ M := by
    rintro ⟨u, v⟩ huv
    rw [LinearMap.mem_ker, hφ_apply] at huv
    rcases R2_X_Y_coprime q u v huv with ⟨w, rfl, rfl⟩
    have hmem : (Y2 ^ q, X2 ^ q) ∈ M := by
      have h1 : (X2 ^ (q - k)) • (X2 ^ k, (0 : R2)) ∈ M :=
        Submodule.smul_mem M _ (Submodule.subset_span (Set.mem_insert _ _))
      have h2 : (Y2 ^ (q - k)) • ((0 : R2), Y2 ^ k) ∈ M :=
        Submodule.smul_mem M _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      have h3 : ((X2 + Y2) ^ (q - k)) • ((X2 + Y2) ^ k, (X2 + Y2) ^ k) ∈ M :=
        Submodule.smul_mem M _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      have hsum := Submodule.add_mem M (Submodule.add_mem M h1 h2) h3
      convert hsum using 1
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, ← pow_add,
          Nat.sub_add_cancel hk, hXYq]
        rw [← add_assoc, char2_add_self, zero_add]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, ← pow_add,
          Nat.sub_add_cancel hk, hXYq]
        rw [add_comm (X2 ^ q), ← add_assoc, char2_add_self, zero_add]
    have hw := Submodule.smul_mem M w hmem
    simpa [Prod.smul_mk, smul_eq_mul, mul_comm] using hw
  -- Show M.map φ = I
  have hM_map : Submodule.map φ M = I := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro p (rfl | rfl | rfl)
      · change φ (X2 ^ k, 0) ∈ I
        rw [hφ_apply, zero_mul, add_zero, ← pow_add, add_comm]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · change φ (0, Y2 ^ k) ∈ I
        rw [hφ_apply, zero_mul, zero_add, ← pow_add, add_comm]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · change φ ((X2 + Y2) ^ k, (X2 + Y2) ^ k) ∈ I
        rw [hφ_apply, ← mul_add, ← hXYq, ← pow_add, add_comm k q]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    · rw [Ideal.span_le]
      rintro x (rfl | rfl | rfl)
      · refine ⟨(X2 ^ k, 0), Submodule.subset_span (Set.mem_insert _ _), ?_⟩
        rw [hφ_apply, zero_mul, add_zero, ← pow_add, add_comm k q]
      · refine ⟨(0, Y2 ^ k), Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), ?_⟩
        rw [hφ_apply, zero_mul, zero_add, ← pow_add, add_comm k q]
      · refine ⟨((X2 + Y2) ^ k, (X2 + Y2) ^ k),
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)), ?_⟩
        rw [hφ_apply, ← mul_add, ← hXYq, ← pow_add, add_comm k q]
  -- Now prove finrank F2 ((R2 × R2) ⧸ M) = 3 * k^2 via projection to first coordinate!
  let M_F2 : Submodule F2 (R2 × R2) := M.restrictScalars F2
  let I1 : Ideal R2 := Ideal.span ({X2 ^ k, (X2 + Y2) ^ k} : Set R2)
  let I2 : Ideal R2 := Ideal.span ({Y2 ^ k, X2 ^ k * (X2 + Y2) ^ k} : Set R2)
  -- Linear map π1 : ((R2 × R2) ⧸ M_F2) →ₗ[F2] (R2 ⧸ I1)
  let π1_raw : (R2 × R2) →ₗ[F2] (R2 ⧸ I1) :=
    (Ideal.Quotient.mkₐ F2 I1).toLinearMap.comp (LinearMap.fst F2 R2 R2)
  have hM_le_ker_π1 : M_F2 ≤ LinearMap.ker π1_raw := by
    intro p hp
    change p ∈ M at hp
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk I1 p.1 = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hfst : Submodule.map (LinearMap.fst R2 R2 R2) M ≤ I1 := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro q (rfl | rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.zero_mem I1
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    exact hfst ⟨p, hp, rfl⟩
  let π1 : ((R2 × R2) ⧸ M_F2) →ₗ[F2] (R2 ⧸ I1) := Submodule.liftQ M_F2 π1_raw hM_le_ker_π1
  have hπ1_surj : Function.Surjective π1 := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
    exact ⟨Submodule.Quotient.mk (a, 0), rfl⟩
  -- Linear map ι2 : (R2 ⧸ I2) →ₗ[F2] ((R2 × R2) ⧸ M_F2)
  let ι2_raw : R2 →ₗ[F2] ((R2 × R2) ⧸ M_F2) :=
    (Submodule.mkQ M_F2).comp (LinearMap.inr F2 R2 R2)
  have hI2_le_ker_ι2 : ∀ v ∈ I2, ι2_raw v = 0 := by
    intro v hv
    change Submodule.Quotient.mk ((0 : R2), v) = (0 : (R2 × R2) ⧸ M_F2)
    rw [Submodule.Quotient.mk_eq_zero]
    change ((0 : R2), v) ∈ M
    have hle : I2 ≤ Submodule.comap (LinearMap.inr R2 R2 R2) M := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · change ((0 : R2), X2 ^ k * (X2 + Y2) ^ k) ∈ M
        have h1 : ((X2 + Y2) ^ k) • (X2 ^ k, (0 : R2)) ∈ M :=
          Submodule.smul_mem M _ (Submodule.subset_span (Set.mem_insert _ _))
        have h2 : (X2 ^ k) • ((X2 + Y2) ^ k, (X2 + Y2) ^ k) ∈ M :=
          Submodule.smul_mem M _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        have hsum := Submodule.add_mem M h1 h2
        convert hsum using 1
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          rw [mul_comm ((X2 + Y2) ^ k), char2_add_self]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
    exact hle hv
  let ι2 : (R2 ⧸ I2) →ₗ[F2] ((R2 × R2) ⧸ M_F2) :=
    liftIdealQ I2 ι2_raw hI2_le_ker_ι2
  have hι2_inj : Function.Injective ι2 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rcases Ideal.Quotient.mk_surjective y with ⟨v, rfl⟩
    rw [LinearMap.mem_ker] at hy
    change Submodule.Quotient.mk ((0 : R2), v) = (0 : (R2 × R2) ⧸ M_F2) at hy
    rw [Submodule.Quotient.mk_eq_zero] at hy
    change ((0 : R2), v) ∈ M at hy
    -- Express ((0, v)) as linear combination of the 3 generators of M
    rw [Submodule.mem_span_insert] at hy
    rcases hy with ⟨a, z1, hz1, h1⟩
    rw [Submodule.mem_span_insert] at hz1
    rcases hz1 with ⟨b, z2, hz2, h2⟩
    rw [Submodule.mem_span_singleton] at hz2
    rcases hz2 with ⟨c, rfl⟩
    subst h2
    have hfst : a * X2 ^ k + c * (X2 + Y2) ^ k = 0 := by
      have := congr_arg Prod.fst h1
      simpa [smul_eq_mul] using this.symm
    have hsnd : b * Y2 ^ k + c * (X2 + Y2) ^ k = v := by
      have := congr_arg Prod.snd h1
      simpa [smul_eq_mul] using this.symm
    rcases R2_X_XY_coprime k a c hfst with ⟨d, rfl⟩
    have hvI2 : v ∈ I2 := by
      rw [← hsnd]
      have hterm2 : d * X2 ^ k * (X2 + Y2) ^ k ∈ I2 := by
        rw [mul_assoc]
        exact Ideal.mul_mem_left I2 d (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      exact Ideal.add_mem I2
        (Ideal.mul_mem_left I2 b (Ideal.subset_span (Set.mem_insert _ _))) hterm2
    exact (Submodule.mem_bot F2).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hvI2)
  have hι2_range : LinearMap.range ι2 = LinearMap.ker π1 := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk I1 (0 : R2) = 0
      simp
    · intro x hx
      rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨u, v⟩, rfl⟩
      rw [LinearMap.mem_ker] at hx
      change Ideal.Quotient.mk I1 u = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx
      rw [Ideal.mem_span_pair] at hx
      rcases hx with ⟨a, c, hac⟩
      refine ⟨Ideal.Quotient.mk I2 (v + c * (X2 + Y2) ^ k), ?_⟩
      change Submodule.Quotient.mk ((0 : R2), v + c * (X2 + Y2) ^ k) =
        Submodule.Quotient.mk (u, v)
      rw [Submodule.Quotient.eq]
      change ((0 : R2), v + c * (X2 + Y2) ^ k) - (u, v) ∈ M
      have h1 : a • (X2 ^ k, (0 : R2)) ∈ M :=
        Submodule.smul_mem M a (Submodule.subset_span (Set.mem_insert _ _))
      have h2 : c • ((X2 + Y2) ^ k, (X2 + Y2) ^ k) ∈ M :=
        Submodule.smul_mem M c (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      have hsum := Submodule.add_mem M h1 h2
      convert hsum using 1
      apply Prod.ext
      · simp only [Prod.fst_sub, zero_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          char2_neg_eq]
        exact hac.symm
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
        rw [char2_sub_eq_add, add_comm v, add_assoc, char2_add_self, add_zero]
  -- Compute finrank F2 (R2 ⧸ I1) = k^2 using σEquiv
  have hfr_I1 : Module.finrank F2 (R2 ⧸ I1) = k ^ 2 := by
    have hmap : Ideal.map σEquiv.toRingHom I1 = Ideal.span ({Y2 ^ k, X2 ^ k} : Set R2) := by
      rw [Ideal.map_span]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left]
      change (σ (X2 ^ k) = x ∨ σ ((X2 + Y2) ^ k) = x) ↔ (x = Y2 ^ k ∨ x = X2 ^ k)
      rw [map_pow, map_pow, σ_X2, σ_X2_add_Y2]
      tauto
    let eI1 := Ideal.quotientEquiv I1 (Ideal.span ({Y2 ^ k, X2 ^ k} : Set R2)) σEquiv.toRingEquiv hmap.symm
    let eI1_lin : (R2 ⧸ I1) ≃ₗ[F2] (R2 ⧸ Ideal.span ({Y2 ^ k, X2 ^ k} : Set R2)) :=
      { eI1.toAddEquiv with
        map_smul' := fun c x => by
          rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
          change Ideal.Quotient.mk _ (σ (c • a)) = c • Ideal.Quotient.mk _ (σ a)
          rw [map_smul]
          rfl }
    rw [eI1_lin.finrank_eq, finrank_R2_quot_Y_pow_monic k (X2 ^ k) (Polynomial.monic_X_pow k)]
    simp only [X2, Polynomial.natDegree_X_pow, sq]
  -- Compute finrank F2 (R2 ⧸ I2) = 2 * k^2
  have hfr_I2 : Module.finrank F2 (R2 ⧸ I2) = 2 * k ^ 2 := by
    have hmonic_XY : (X2 + Y2).Monic := by
      have : X2 + Y2 = Polynomial.X + Polynomial.C Polynomial.X := rfl
      rw [this]
      exact Polynomial.monic_X_add_C Polynomial.X
    have hmonic_prod : (X2 ^ k * (X2 + Y2) ^ k).Monic :=
      (Polynomial.monic_X_pow k).mul (hmonic_XY.pow k)
    have hdeg_XY : (X2 + Y2).natDegree = 1 := by
      have : X2 + Y2 = Polynomial.X + Polynomial.C Polynomial.X := rfl
      rw [this]
      exact Polynomial.natDegree_X_add_C Polynomial.X
    have hdeg_Xk : (X2 ^ k).natDegree = k := Polynomial.natDegree_X_pow k
    have hXk_ne : (X2 ^ k : R2) ≠ 0 := (Polynomial.monic_X_pow k).ne_zero
    have hdeg_prod : (X2 ^ k * (X2 + Y2) ^ k).natDegree = 2 * k := by
      rw [Polynomial.natDegree_mul hXk_ne (hmonic_XY.pow k).ne_zero,
        hdeg_Xk, hmonic_XY.natDegree_pow, hdeg_XY, mul_one, two_mul]
    rw [finrank_R2_quot_Y_pow_monic k (X2 ^ k * (X2 + Y2) ^ k) hmonic_prod, hdeg_prod]
    ring
  -- Combine via exact sequence for (R2 × R2) ⧸ M_F2
  have hfin_I1 : Module.Finite F2 (R2 ⧸ I1) := by
    have hmap : Ideal.map σEquiv.toRingHom I1 = Ideal.span ({Y2 ^ k, X2 ^ k} : Set R2) := by
      rw [Ideal.map_span]; congr 1; ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left]
      change (σ (X2 ^ k) = x ∨ σ ((X2 + Y2) ^ k) = x) ↔ (x = Y2 ^ k ∨ x = X2 ^ k)
      rw [map_pow, map_pow, σ_X2, σ_X2_add_Y2]; tauto
    have : Module.Finite F2 (R2 ⧸ Ideal.span ({Y2 ^ k, X2 ^ k} : Set R2)) := by
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : (1 : R2) ∈ Ideal.span ({Y2 ^ 0, X2 ^ 0} : Set R2) := by
          rw [pow_zero]; exact Ideal.subset_span (Set.mem_insert _ _)
        have htop : Ideal.span ({Y2 ^ 0, X2 ^ 0} : Set R2) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
        rw [htop]; infer_instance
      · exact Module.finite_of_finrank_pos (by
          rw [finrank_R2_quot_Y_pow_monic k (X2 ^ k) (Polynomial.monic_X_pow k),
            show (X2 ^ k).natDegree = k from Polynomial.natDegree_X_pow k]; positivity)
    let eI1 := Ideal.quotientEquiv I1 (Ideal.span ({Y2 ^ k, X2 ^ k} : Set R2)) σEquiv.toRingEquiv hmap.symm
    let eI1_lin : (R2 ⧸ I1) ≃ₗ[F2] (R2 ⧸ Ideal.span ({Y2 ^ k, X2 ^ k} : Set R2)) :=
      { eI1.toAddEquiv with
        map_smul' := fun c x => by
          rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
          change Ideal.Quotient.mk _ (σ (c • a)) = c • Ideal.Quotient.mk _ (σ a)
          rw [map_smul]; rfl }
    exact Module.Finite.equiv eI1_lin.symm
  have hfin_I2 : Module.Finite F2 (R2 ⧸ I2) := by
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (1 : R2) ∈ I2 := by
        change (1 : R2) ∈ Ideal.span ({Y2 ^ 0, X2 ^ 0 * (X2 + Y2) ^ 0} : Set R2)
        rw [pow_zero]; exact Ideal.subset_span (Set.mem_insert _ _)
      have htop : I2 = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
      rw [htop]; infer_instance
    · exact Module.finite_of_finrank_pos (by rw [hfr_I2]; positivity)
  have hfin_ker : Module.Finite F2 (LinearMap.ker π1) := by
    rw [← hι2_range]
    exact Module.Finite.range ι2
  have hfin_M : Module.Finite F2 ((R2 × R2) ⧸ M_F2) := by
    have e := π1.quotKerEquivOfSurjective hπ1_surj
    have : Module.Finite F2 (((R2 × R2) ⧸ M_F2) ⧸ LinearMap.ker π1) :=
      Module.Finite.equiv e.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker π1)
  have hfr_M : Module.finrank F2 ((R2 × R2) ⧸ M_F2) = 3 * k ^ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π1
    rw [LinearMap.range_eq_top.mpr hπ1_surj, Submodule.topEquiv.finrank_eq, hfr_I1, ← hι2_range,
      LinearMap.finrank_range_of_inj hι2_inj, hfr_I2] at hrn
    omega
  -- Now relate J ⧸ I to (R2 × R2) ⧸ M_F2 via φ!
  let Φ_raw : (R2 × R2) →ₗ[F2] (R2 ⧸ I) :=
    (Ideal.Quotient.mkₐ F2 I).toLinearMap.comp (φ.restrictScalars F2)
  have hM_le_ker_Φ : M_F2 ≤ LinearMap.ker Φ_raw := by
    intro p hp
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk I (φ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hM_map]
    exact ⟨p, hp, rfl⟩
  let Φ : ((R2 × R2) ⧸ M_F2) →ₗ[F2] (R2 ⧸ I) := Submodule.liftQ M_F2 Φ_raw hM_le_ker_Φ
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rcases Submodule.Quotient.mk_surjective _ x with ⟨p, rfl⟩
    rw [LinearMap.mem_ker] at hx
    change Ideal.Quotient.mk I (φ p) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hM_map] at hx
    rcases hx with ⟨p', hp', hpp'⟩
    have hdiff : p - p' ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, hpp', sub_self]
    have hpM : p ∈ M := by
      have := Submodule.add_mem M (hker_le hdiff) hp'
      rwa [sub_add_cancel] at this
    exact (Submodule.mem_bot F2).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hpM)
  -- Projection projJ : (R2 ⧸ I) →ₗ[F2] (R2 ⧸ J)
  let projJ : (R2 ⧸ I) →ₗ[F2] (R2 ⧸ J) :=
    liftIdealQ I (Ideal.Quotient.mkₐ F2 J).toLinearMap
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx))
  have hprojJ_surj : Function.Surjective projJ := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
    exact ⟨Ideal.Quotient.mk I a, rfl⟩
  have hΦ_range : LinearMap.range Φ = LinearMap.ker projJ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨p, rfl⟩
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk J (φ p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hφ_range]
      exact ⟨p, rfl⟩
    · intro y hy
      rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
      rw [LinearMap.mem_ker] at hy
      change Ideal.Quotient.mk J a = 0 at hy
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hφ_range] at hy
      rcases hy with ⟨p, rfl⟩
      exact ⟨Submodule.Quotient.mk p, rfl⟩
  have hfin_J : Module.Finite F2 (R2 ⧸ J) :=
    Module.finite_of_finrank_pos (by rw [hfr_J]; positivity)
  have hfin_kerProjJ : Module.Finite F2 (LinearMap.ker projJ) := by
    rw [← hΦ_range]
    exact Module.Finite.range Φ
  have hfin_I : Module.Finite F2 (R2 ⧸ I) := by
    have e := projJ.quotKerEquivOfSurjective hprojJ_surj
    have : Module.Finite F2 ((R2 ⧸ I) ⧸ LinearMap.ker projJ) := Module.Finite.equiv e.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker projJ)
  have hrn := LinearMap.finrank_range_add_finrank_ker projJ
  rw [LinearMap.range_eq_top.mpr hprojJ_surj, Submodule.topEquiv.finrank_eq, hfr_J, ← hΦ_range,
    LinearMap.finrank_range_of_inj hΦ_inj, hfr_M] at hrn
  exact hrn.symm

/-- Bridge from MvPolynomial (Fin 3) F2 to R2. -/
private noncomputable def g3 : MvPolynomial (Fin 3) F2 :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2

private noncomputable def eval3 : MvPolynomial (Fin 3) F2 →ₐ[F2] R2 :=
  MvPolynomial.aeval ![X2, Y2, X2 + Y2]

private lemma eval3_surj : Function.Surjective eval3 := by
  let s : R2 →ₐ[F2] MvPolynomial (Fin 3) F2 :=
    Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X 1)) (MvPolynomial.X 0)
      (fun _ => Commute.all _ _)
  have hs : eval3.comp s = AlgHom.id F2 R2 := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change eval3 (s Y2) = Y2
      simp [s, eval3, Y2]
    · change eval3 (s X2) = X2
      simp [s, eval3, X2]
  intro y
  refine ⟨s y, ?_⟩
  have := AlgHom.congr_fun hs y
  simpa using this

private lemma eval3_ker : RingHom.ker eval3.toRingHom = Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2)) := by
  apply le_antisymm
  · intro f hf
    change eval3 f = 0 at hf
    let s : R2 →ₐ[F2] MvPolynomial (Fin 3) F2 :=
      Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X 1)) (MvPolynomial.X 0)
        (fun _ => Commute.all _ _)
    have hsf : f - s (eval3 f) ∈ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2)) := by
      let q : MvPolynomial (Fin 3) F2 →ₐ[F2]
          (MvPolynomial (Fin 3) F2 ⧸ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2))) :=
        Ideal.Quotient.mkₐ F2 _
      have hq_eq : q.comp (s.comp eval3) = q := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp [q, s, eval3, X2]
        · simp [q, s, eval3, Y2]
        · have hsX : s X2 = MvPolynomial.X 0 := by simp [s, X2]
          have hsY : s Y2 = MvPolynomial.X 1 := by simp [s, Y2]
          have he2 : eval3 (MvPolynomial.X 2) = X2 + Y2 := by simp [eval3]
          change q (s (eval3 (MvPolynomial.X 2))) = q (MvPolynomial.X 2)
          rw [he2, map_add, hsX, hsY]
          change Ideal.Quotient.mk _ (MvPolynomial.X 0 + MvPolynomial.X 1) =
            Ideal.Quotient.mk _ (MvPolynomial.X 2)
          rw [Ideal.Quotient.eq]
          rw [char2_sub_eq_add]
          exact Ideal.subset_span rfl
      have hfeq := AlgHom.congr_fun hq_eq f
      simp only [AlgHom.comp_apply, q, Ideal.Quotient.mkₐ_eq_mk] at hfeq
      exact Ideal.Quotient.eq.mp hfeq.symm
    rw [hf, map_zero, sub_zero] at hsf
    exact hsf
  · rw [Ideal.span_le]
    rintro _ rfl
    change eval3 g3 = 0
    simp only [g3, eval3, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    exact char2_add_self (X2 + Y2)

private lemma finite_mvpoly_quot (n : ℕ) :
    Module.Finite F2 (MvPolynomial (Fin 3) F2 ⧸
      Ideal.span (Set.range fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ n)) := by
  classical
  set I : Ideal (MvPolynomial (Fin 3) F2) :=
    Ideal.span (Set.range fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ n)
  let π : MvPolynomial (Fin 3) F2 →ₗ[F2] (MvPolynomial (Fin 3) F2 ⧸ I) :=
    (Ideal.Quotient.mkₐ F2 I).toLinearMap
  let S : Finset (MvPolynomial (Fin 3) F2 ⧸ I) :=
    Finset.univ.image (fun d : Fin 3 → Fin n =>
      π (∏ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ (d i : ℕ)))
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨↑S, Finset.finite_toSet S, ?_⟩
  rw [eq_top_iff]
  intro x _
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  change π p ∈ Submodule.span F2 (↑S : Set _)
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hlt : ∀ i : Fin 3, d i < n
  · apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun i => ⟨d i, hlt i⟩, Finset.mem_univ _, ?_⟩
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    intro i _; exact pow_zero _
  · push_neg at hlt
    rcases hlt with ⟨i₀, hi₀⟩
    have hmem : (d.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ e) ∈ I := by
      have hd : (MvPolynomial.X i₀ : MvPolynomial (Fin 3) F2) ^ n ∣
          d.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ e := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
        · exact (pow_dvd_pow (MvPolynomial.X i₀ : MvPolynomial (Fin 3) F2) hi₀).trans
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
        · intro i _; exact pow_zero _
      rcases hd with ⟨q, hq⟩
      rw [hq]
      exact Ideal.mul_mem_right q I (Ideal.subset_span ⟨i₀, rfl⟩)
    have h0 : π (d.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [h0]
    exact Submodule.zero_mem _

private lemma kernelSeries_g3_coeff (m k : ℕ) (hk : k ≤ 2 ^ m) :
    PowerSeries.coeff (2 ^ m + k) (OMA.S_mo_306120.kernelSeries F2 MvPolynomial.X g3) =
      ((2 ^ m) ^ 2 + 3 * k ^ 2 : ℚ) := by
  set n := 2 ^ m + k
  set I : Ideal (MvPolynomial (Fin 3) F2) :=
    Ideal.span (Set.range fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ n)
  set V := MvPolynomial (Fin 3) F2 ⧸ I
  set mulg : V →ₗ[F2] V := Algebra.lmul F2 V (Ideal.Quotient.mk I g3)
  rw [OMA.S_mo_306120.kernelSeries, PowerSeries.coeff_mk]
  have : Module.Finite F2 V := finite_mvpoly_quot n
  have hrn := LinearMap.finrank_range_add_finrank_ker mulg
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range mulg)
  have hker_eq_coker : Module.finrank F2 (LinearMap.ker mulg) =
      Module.finrank F2 (V ⧸ LinearMap.range mulg) := by omega
  -- Show V ⧸ range mulg ≃ₗ[F2] R2 ⧸ J_n where J_n = (X^n, Y^n, (X+Y)^n)
  set Jn : Ideal R2 := Ideal.span ({X2 ^ n, Y2 ^ n, (X2 + Y2) ^ n} : Set R2)
  let ψ : MvPolynomial (Fin 3) F2 →ₐ[F2] (R2 ⧸ Jn) :=
    (Ideal.Quotient.mkₐ F2 Jn).comp eval3
  have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp eval3_surj
  have hψ_ker : RingHom.ker ψ.toRingHom = I ⊔ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2)) := by
    apply le_antisymm
    · intro f hf
      change ψ f = 0 at hf
      have hf' : eval3 f ∈ Jn := Ideal.Quotient.eq_zero_iff_mem.mp hf
      rw [Ideal.mem_span_insert] at hf'
      rcases hf' with ⟨a, r1, hr1, h1⟩
      rw [Ideal.mem_span_insert] at hr1
      rcases hr1 with ⟨b, r2, hr2, h2⟩
      rw [Ideal.mem_span_singleton] at hr2
      rcases hr2 with ⟨c, rfl⟩
      subst h2
      rcases eval3_surj a with ⟨a', rfl⟩
      rcases eval3_surj b with ⟨b', rfl⟩
      rcases eval3_surj c with ⟨c', rfl⟩
      let hI : MvPolynomial (Fin 3) F2 :=
        a' * MvPolynomial.X 0 ^ n + b' * MvPolynomial.X 1 ^ n + c' * MvPolynomial.X 2 ^ n
      have hmemI : hI ∈ I := by
        refine Ideal.add_mem I (Ideal.add_mem I ?_ ?_) ?_
        · exact Ideal.mul_mem_left I a' (Ideal.subset_span ⟨0, rfl⟩)
        · exact Ideal.mul_mem_left I b' (Ideal.subset_span ⟨1, rfl⟩)
        · exact Ideal.mul_mem_left I c' (Ideal.subset_span ⟨2, rfl⟩)
      have he0 : eval3 (MvPolynomial.X 0) = X2 := by simp [eval3]
      have he1 : eval3 (MvPolynomial.X 1) = Y2 := by simp [eval3]
      have he2 : eval3 (MvPolynomial.X 2) = X2 + Y2 := by simp [eval3]
      have heval : eval3 (f - hI) = 0 := by
        rw [map_sub, h1]
        simp only [hI, map_add, map_mul, map_pow, he0, he1, he2, smul_eq_mul]
        ring
      have hmemg : f - hI ∈ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2)) := by
        rw [← eval3_ker]
        exact heval
      have := Ideal.add_mem _ (Ideal.mem_sup_right hmemg) (Ideal.mem_sup_left hmemI)
      rwa [sub_add_cancel] at this
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change Ideal.Quotient.mk Jn (eval3 ((MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ n)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
        fin_cases i
        · change (eval3 (MvPolynomial.X 0)) ^ n ∈ Jn
          rw [show eval3 (MvPolynomial.X 0) = X2 by simp [eval3]]
          exact Ideal.subset_span (Set.mem_insert _ _)
        · change (eval3 (MvPolynomial.X 1)) ^ n ∈ Jn
          rw [show eval3 (MvPolynomial.X 1) = Y2 by simp [eval3]]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · change (eval3 (MvPolynomial.X 2)) ^ n ∈ Jn
          rw [show eval3 (MvPolynomial.X 2) = X2 + Y2 by simp [eval3]]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      · rw [← eval3_ker]
        intro f hf
        change eval3 f = 0 at hf
        change ψ f = 0
        simp [ψ, hf]
  -- Also V ⧸ range mulg ≃ₗ[F2] MvPolynomial (Fin 3) F2 ⧸ (I ⊔ span {g3})
  let πV : MvPolynomial (Fin 3) F2 →ₗ[F2] (V ⧸ LinearMap.range mulg) :=
    (Submodule.mkQ (LinearMap.range mulg)).comp (Ideal.Quotient.mkₐ F2 I).toLinearMap
  have hπV_surj : Function.Surjective πV :=
    (Submodule.Quotient.mk_surjective _).comp Ideal.Quotient.mk_surjective
  have hπV_ker : LinearMap.ker πV = (I ⊔ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2))).restrictScalars F2 := by
    ext f
    simp only [LinearMap.mem_ker, πV, LinearMap.comp_apply, Submodule.mkQ_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, mulg, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨x, hx⟩
      rcases Ideal.Quotient.mk_surjective x with ⟨h, rfl⟩
      change Ideal.Quotient.mk I g3 * Ideal.Quotient.mk I h = Ideal.Quotient.mk I f at hx
      rw [← map_mul, Ideal.Quotient.eq] at hx
      have h1 : g3 * h - f ∈ I := hx
      have h2 : g3 * h ∈ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2)) :=
        Ideal.mul_mem_right h _ (Ideal.subset_span rfl)
      have h3 : g3 * h - (g3 * h - f) ∈ I ⊔ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2)) :=
        Ideal.sub_mem _ (Ideal.mem_sup_right h2) (Ideal.mem_sup_left h1)
      rwa [sub_sub_cancel] at h3
    · intro hf
      rw [Submodule.mem_sup] at hf
      rcases hf with ⟨a, ha, b, hb, rfl⟩
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨h, rfl⟩
      refine ⟨Ideal.Quotient.mk I h, ?_⟩
      change Ideal.Quotient.mk I g3 * Ideal.Quotient.mk I h = Ideal.Quotient.mk I (a + g3 * h)
      rw [← map_mul, Ideal.Quotient.eq]
      have : g3 * h - (a + g3 * h) = -a := by ring
      rw [this]
      exact I.neg_mem ha
  let e1 : (MvPolynomial (Fin 3) F2 ⧸ LinearMap.ker πV) ≃ₗ[F2] (V ⧸ LinearMap.range mulg) :=
    πV.quotKerEquivOfSurjective hπV_surj
  let e2 : (MvPolynomial (Fin 3) F2 ⧸ LinearMap.ker ψ.toLinearMap) ≃ₗ[F2] (R2 ⧸ Jn) :=
    ψ.toLinearMap.quotKerEquivOfSurjective hψ_surj
  have hker_eq : LinearMap.ker πV = LinearMap.ker ψ.toLinearMap := by
    rw [hπV_ker]
    ext f
    change f ∈ I ⊔ Ideal.span ({g3} : Set (MvPolynomial (Fin 3) F2)) ↔ ψ f = 0
    rw [← hψ_ker]
    rfl
  have hfr_eq : Module.finrank F2 (V ⧸ LinearMap.range mulg) = Module.finrank F2 (R2 ⧸ Jn) := by
    rw [← e1.finrank_eq, ← e2.finrank_eq, hker_eq]
  change (Module.finrank F2 (LinearMap.ker mulg) : ℚ) = ((2 ^ m) ^ 2 + 3 * k ^ 2 : ℚ)
  rw [hker_eq_coker, hfr_eq, finrank_R2_quot_main m k hk]
  push_cast
  ring

private lemma pow_two_ge_add_two : ∀ d : ℕ, d + 2 ≤ 2 ^ (d + 1)
  | 0 => by norm_num
  | d + 1 => by
    have ih := pow_two_ge_add_two d
    rw [pow_succ]
    omega

private lemma not_isRational_g3 :
    ¬ OMA.S_mo_306120.isRational (OMA.S_mo_306120.kernelSeries F2 MvPolynomial.X g3) := by
  rintro ⟨p, q, hq0, hqp⟩
  set f := OMA.S_mo_306120.kernelSeries F2 MvPolynomial.X g3
  set D := max q.natDegree p.natDegree + 1
  have hD_pos : 1 ≤ D := Nat.le_add_left 1 _
  have hrec : ∀ n : ℕ, D ≤ n →
      ∑ i ∈ Finset.range D, q.coeff i * PowerSeries.coeff (n - i) f = 0 := by
    intro n hn
    have hcoeff := congr_arg (PowerSeries.coeff n) hqp
    rw [PowerSeries.coeff_mul] at hcoeff
    have hps_coeff : ∀ (r : Polynomial ℚ) (k : ℕ), PowerSeries.coeff k r.toPowerSeries = r.coeff k :=
      fun r k => by simp [Polynomial.toPowerSeries]
    rw [hps_coeff] at hcoeff
    have hp0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0] at hcoeff
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a q.toPowerSeries * PowerSeries.coeff b f)] at hcoeff
    simp only [hps_coeff] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  set S0 : ℚ := ∑ i ∈ Finset.range D, q.coeff i
  set S1 : ℚ := ∑ i ∈ Finset.range D, q.coeff i * (i : ℚ)
  set S2 : ℚ := ∑ i ∈ Finset.range D, q.coeff i * (i : ℚ) ^ 2
  have heval_right : ∀ r k : ℕ, D ≤ k → k ≤ 2 ^ r →
      ((4 : ℚ) ^ r + 3 * (k : ℚ) ^ 2) * S0 - 6 * (k : ℚ) * S1 + 3 * S2 = 0 := by
    intro r k hkD hkr
    have hr := hrec (2 ^ r + k) (by omega)
    have hterm : ∀ i ∈ Finset.range D,
        q.coeff i * PowerSeries.coeff (2 ^ r + k - i) f =
        q.coeff i * ((4 : ℚ) ^ r + 3 * (k : ℚ) ^ 2) -
        (6 * (k : ℚ)) * (q.coeff i * (i : ℚ)) +
        3 * (q.coeff i * (i : ℚ) ^ 2) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : 2 ^ r + k - i = 2 ^ r + (k - i) := by omega
      rw [hsub, kernelSeries_g3_coeff r (k - i) (by omega)]
      have hki : ((k - i : ℕ) : ℚ) = (k : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
      rw [hki]
      have h4 : ((2 : ℚ) ^ r) ^ 2 = (4 : ℚ) ^ r := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4]
      ring
    rw [Finset.sum_congr rfl hterm] at hr
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum] at hr
    linarith [hr]
  set m := D + 2
  have hm1 : D + 2 ≤ 2 ^ (D + 1) := pow_two_ge_add_two D
  have hm2 : D + 2 ≤ 2 ^ m := le_trans hm1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm3 : D + 2 ≤ 2 ^ (m + 1) := le_trans hm2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hA := heval_right m D le_rfl (by omega)
  have hB := heval_right (m + 1) D le_rfl (by omega)
  have hC := heval_right m (D + 1) (by omega) (by omega)
  have hS0 : S0 = 0 := by
    have hdiff : ((4 : ℚ) ^ (m + 1) - (4 : ℚ) ^ m) * S0 = 0 := by linarith
    have hne : (4 : ℚ) ^ (m + 1) - (4 : ℚ) ^ m ≠ 0 := by
      rw [pow_succ]
      have hpos : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hS1 : S1 = 0 := by
    rw [hS0, mul_zero, zero_sub] at hA hC
    push_cast at hC
    linarith
  have hS2 : S2 = 0 := by
    rw [hS0, hS1] at hA
    linarith
  -- Evaluate the recurrence at n = 2^m + 1
  have hkink := hrec (2 ^ m + 1) (by omega)
  have hsplit : ∑ i ∈ Finset.range D, q.coeff i * PowerSeries.coeff (2 ^ m + 1 - i) f =
      (∑ i ∈ Finset.range D, q.coeff i *
        ((4 : ℚ) ^ m - 3 * (2 : ℚ) ^ m * ((i : ℚ) - 1) + 3 * ((i : ℚ) - 1) ^ 2)) -
      q.coeff 0 * (3 * (2 : ℚ) ^ m) := by
    have hD_eq : Finset.range D = insert 0 ((Finset.range D).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
    rw [hD_eq, Finset.sum_insert (Finset.notMem_erase 0 _),
      Finset.sum_insert (Finset.notMem_erase 0 _)]
    have h0 : PowerSeries.coeff (2 ^ m + 1 - 0) f = (4 : ℚ) ^ m + 3 := by
      rw [Nat.sub_zero, kernelSeries_g3_coeff m 1 (by omega)]
      have h4 : ((2 : ℚ) ^ m) ^ 2 = (4 : ℚ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4]; ring
    have hrest : ∑ i ∈ (Finset.range D).erase 0, q.coeff i * PowerSeries.coeff (2 ^ m + 1 - i) f =
        ∑ i ∈ (Finset.range D).erase 0, q.coeff i *
          ((4 : ℚ) ^ m - 3 * (2 : ℚ) ^ m * ((i : ℚ) - 1) + 3 * ((i : ℚ) - 1) ^ 2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : 0 < i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
      have hiD : i < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      have hm_eq : m = (D + 1) + 1 := rfl
      have hsub : 2 ^ m + 1 - i = 2 ^ (D + 1) + (2 ^ (D + 1) + 1 - i) := by
        rw [hm_eq, pow_succ]; omega
      rw [hsub, kernelSeries_g3_coeff (D + 1) (2 ^ (D + 1) + 1 - i) (by omega)]
      have hcast : ((2 ^ (D + 1) + 1 - i : ℕ) : ℚ) = (2 : ℚ) ^ (D + 1) - ((i : ℚ) - 1) := by
        have h1 : 2 ^ (D + 1) + 1 - i = 2 ^ (D + 1) - (i - 1) := by omega
        rw [h1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hcast]
      have h2m : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (D + 1) := by rw [hm_eq, pow_succ]; ring
      have h4m : (4 : ℚ) ^ m = 4 * ((2 : ℚ) ^ (D + 1)) ^ 2 := by
        rw [hm_eq, pow_succ, show ((2 : ℚ) ^ (D + 1)) ^ 2 = (4 : ℚ) ^ (D + 1) by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
      rw [h2m, h4m]; ring
    rw [h0, hrest]
    simp only [Nat.cast_zero]
    ring
  rw [hsplit] at hkink
  have hpoly_zero : ∑ i ∈ Finset.range D, q.coeff i *
      ((4 : ℚ) ^ m - 3 * (2 : ℚ) ^ m * ((i : ℚ) - 1) + 3 * ((i : ℚ) - 1) ^ 2) = 0 := by
    have hrew : ∀ i ∈ Finset.range D,
        q.coeff i * ((4 : ℚ) ^ m - 3 * (2 : ℚ) ^ m * ((i : ℚ) - 1) + 3 * ((i : ℚ) - 1) ^ 2) =
        q.coeff i * ((4 : ℚ) ^ m + 3 * (2 : ℚ) ^ m + 3) -
        (3 * (2 : ℚ) ^ m + 6) * (q.coeff i * (i : ℚ)) +
        3 * (q.coeff i * (i : ℚ) ^ 2) := fun i _ => by ring
    rw [Finset.sum_congr rfl hrew]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    change S0 * ((4 : ℚ) ^ m + 3 * (2 : ℚ) ^ m + 3) - (3 * (2 : ℚ) ^ m + 6) * S1 + 3 * S2 = 0
    rw [hS0, hS1, hS2]
    ring
  rw [hpoly_zero, zero_sub, neg_eq_zero] at hkink
  have hpos : (3 * (2 : ℚ) ^ m) ≠ 0 := by positivity
  exact hq0 ((mul_eq_zero.mp hkink).resolve_right hpos)

private lemma kernelSeries_ulift_eq.{u} :
    OMA.S_mo_306120.kernelSeries (ULift.{u} F2) MvPolynomial.X
      ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ULift.{u} F2)) +
        MvPolynomial.X 1 + MvPolynomial.X 2) =
    OMA.S_mo_306120.kernelSeries F2 MvPolynomial.X g3 := by
  let σU : ULift.{u} F2 ≃+* F2 := ULift.ringEquiv
  let fU : MvPolynomial (Fin 3) (ULift.{u} F2) →+* MvPolynomial (Fin 3) F2 :=
    MvPolynomial.map σU.toRingHom
  let f2 : MvPolynomial (Fin 3) F2 →+* MvPolynomial (Fin 3) (ULift.{u} F2) :=
    MvPolynomial.map σU.symm.toRingHom
  have hf2U : ∀ p, f2 (fU p) = p := fun p => by
    have h : f2.comp fU = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [fU, f2, σU]
      · intro i; simp [fU, f2]
    exact RingHom.congr_fun h p
  have hfU2 : ∀ p, fU (f2 p) = p := fun p => by
    have h : fU.comp f2 = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [fU, f2, σU]
      · intro i; simp [fU, f2]
    exact RingHom.congr_fun h p
  let ePoly : MvPolynomial (Fin 3) (ULift.{u} F2) ≃+* MvPolynomial (Fin 3) F2 :=
    { toFun := fU
      invFun := f2
      left_inv := hf2U
      right_inv := hfU2
      map_mul' := map_mul fU
      map_add' := map_add fU }
  set gU : MvPolynomial (Fin 3) (ULift.{u} F2) :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  have hgU : ePoly gU = g3 := by
    simp [ePoly, fU, gU, g3]
  ext n
  rw [OMA.S_mo_306120.kernelSeries, OMA.S_mo_306120.kernelSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  dsimp only
  congr 1
  set IU : Ideal (MvPolynomial (Fin 3) (ULift.{u} F2)) :=
    Ideal.span (Set.range fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) (ULift.{u} F2)) ^ n)
  set I2 : Ideal (MvPolynomial (Fin 3) F2) :=
    Ideal.span (Set.range fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) F2) ^ n)
  have hmap : Ideal.map ePoly.toRingHom IU = I2 := by
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [ePoly, fU]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [ePoly, fU]⟩
  let eQuot : (MvPolynomial (Fin 3) (ULift.{u} F2) ⧸ IU) ≃+* (MvPolynomial (Fin 3) F2 ⧸ I2) :=
    Ideal.quotientEquiv IU I2 ePoly hmap.symm
  have heQuot_mk : ∀ p, eQuot (Ideal.Quotient.mk IU p) = Ideal.Quotient.mk I2 (ePoly p) := fun _ => rfl
  have heQuot_smul : ∀ (c : ULift.{u} F2) (x : MvPolynomial (Fin 3) (ULift.{u} F2) ⧸ IU),
      eQuot (c • x) = σU c • eQuot x := by
    intro c x
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    have h1 : c • Ideal.Quotient.mk IU p = Ideal.Quotient.mk IU (MvPolynomial.C c * p) := by
      rw [← MvPolynomial.smul_eq_C_mul]; rfl
    have h2 : σU c • Ideal.Quotient.mk I2 (ePoly p) =
        Ideal.Quotient.mk I2 (MvPolynomial.C (σU c) * ePoly p) := by
      rw [← MvPolynomial.smul_eq_C_mul]; rfl
    rw [h1, heQuot_mk, heQuot_mk, h2, map_mul]
    simp [ePoly, fU]
  set mulU : (MvPolynomial (Fin 3) (ULift.{u} F2) ⧸ IU) →ₗ[ULift.{u} F2]
      (MvPolynomial (Fin 3) (ULift.{u} F2) ⧸ IU) :=
    Algebra.lmul (ULift.{u} F2) _ (Ideal.Quotient.mk IU gU)
  set mul2 : (MvPolynomial (Fin 3) F2 ⧸ I2) →ₗ[F2] (MvPolynomial (Fin 3) F2 ⧸ I2) :=
    Algebra.lmul F2 _ (Ideal.Quotient.mk I2 g3)
  have heQuot_mul : ∀ x, eQuot (mulU x) = mul2 (eQuot x) := by
    intro x
    change eQuot (Ideal.Quotient.mk IU gU * x) = Ideal.Quotient.mk I2 g3 * eQuot x
    rw [map_mul, heQuot_mk, hgU]
  let eKer : LinearMap.ker mulU ≃ LinearMap.ker mul2 :=
    { toFun := fun x => ⟨eQuot x.1, by
        rw [LinearMap.mem_ker, ← heQuot_mul, LinearMap.mem_ker.mp x.2, map_zero]⟩
      invFun := fun y => ⟨eQuot.symm y.1, by
        rw [LinearMap.mem_ker]
        apply eQuot.injective
        rw [heQuot_mul, eQuot.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (eQuot.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eQuot.apply_symm_apply y.1) }
  have : Module.Finite F2 (MvPolynomial (Fin 3) F2 ⧸ I2) := finite_mvpoly_quot n
  have : Module.Finite F2 (LinearMap.ker mul2) := inferInstance
  have : Finite (LinearMap.ker mul2) := Module.finite_of_finite F2
  have : Finite (LinearMap.ker mulU) := Finite.of_equiv _ eKer.symm
  have : Module.Finite (ULift.{u} F2) (LinearMap.ker mulU) := Module.Finite.of_finite
  letI : Fintype (LinearMap.ker mul2) := Fintype.ofFinite _
  letI : Fintype (LinearMap.ker mulU) := Fintype.ofFinite _
  have hcard1 : Fintype.card (LinearMap.ker mulU) =
      (Fintype.card (ULift.{u} F2)) ^ Module.finrank (ULift.{u} F2) (LinearMap.ker mulU) :=
    Module.card_eq_pow_finrank (K := ULift.{u} F2) (V := LinearMap.ker mulU)
  have hcard2 : Fintype.card (LinearMap.ker mul2) =
      (Fintype.card F2) ^ Module.finrank F2 (LinearMap.ker mul2) :=
    Module.card_eq_pow_finrank (K := F2) (V := LinearMap.ker mul2)
  have hcard_eq : Fintype.card (LinearMap.ker mulU) = Fintype.card (LinearMap.ker mul2) :=
    Fintype.card_congr eKer
  have h2U : Fintype.card (ULift.{u} F2) = 2 := by simp [F2]
  have h2F : Fintype.card F2 = 2 := by simp [F2]
  rw [hcard1, hcard2, h2U, h2F] at hcard_eq
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hcard_eq

end OMA.Proof_mo_306120

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306120.main) := by
  intro h
  have hrat := (h (ULift (ZMod 2)) 3).1
    ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ULift (ZMod 2))) +
      MvPolynomial.X 1 + MvPolynomial.X 2)
  rw [OMA.Proof_mo_306120.kernelSeries_ulift_eq] at hrat
  exact OMA.Proof_mo_306120.not_isRational_g3 hrat

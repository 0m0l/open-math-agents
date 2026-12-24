import OMAStatements.S_arxiv_1803_05743
import Mathlib

open scoped TensorProduct

private lemma zpowers_pow_eq_one {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (φ_n : G) (φ : B ≃ₐ[A] B) (hφ : φ ^ orderOf φ_n = 1) {k : ℤ}
    (hk : φ_n ^ k = 1) : φ ^ k = 1 := by
  have hdvd : (orderOf φ_n : ℤ) ∣ k := orderOf_dvd_iff_zpow_eq_one.mpr hk
  rcases hdvd with ⟨q, rfl⟩
  rw [zpow_mul, zpow_natCast, hφ, one_zpow]

private lemma coeff_mul_single {R G : Type} [Semiring R] [Group G]
    (y : MonoidAlgebra R G) (g h : G) (r : R) :
    (y * MonoidAlgebra.single h r).coeff g = y.coeff (g * h⁻¹) * r := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have hsup : (MonoidAlgebra.single h r : MonoidAlgebra R G).coeff.support ⊆ {h} := by
    intro a ha
    rw [Finset.mem_singleton]
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ha) (by simp [hne])
  trans (y.coeff.support.sum fun a₁ => if a₁ * h = g then y.coeff a₁ * r else 0)
  · apply Finset.sum_congr rfl
    intro a₁ _
    rw [Finset.sum_subset hsup]
    · simp
    · intro a₂ _ ha₂
      have h0 : (MonoidAlgebra.single h r : MonoidAlgebra R G).coeff a₂ = 0 :=
        Finsupp.notMem_support_iff.mp ha₂
      rw [MonoidAlgebra.coeff_single] at h0
      simp [h0]
  · by_cases hmem : g * h⁻¹ ∈ y.coeff.support
    · rw [Finset.sum_eq_single (g * h⁻¹)]
      · simp
      · intro a₁ _ ha₁
        split_ifs with heq
        · exfalso; exact ha₁ (eq_mul_inv_of_mul_eq heq)
        · rfl
      · intro hnot; exact (hnot hmem).elim
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
      apply Finset.sum_eq_zero
      intro a₁ _
      split_ifs with heq
      · exfalso; exact hmem (by rwa [← eq_mul_inv_of_mul_eq heq])
      · rfl

private lemma coeff_single_mul {R G : Type} [Semiring R] [Group G]
    (g h : G) (r : R) (y : MonoidAlgebra R G) :
    (MonoidAlgebra.single h r * y).coeff g = r * y.coeff (h⁻¹ * g) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have hsup : (MonoidAlgebra.single h r : MonoidAlgebra R G).coeff.support ⊆ {h} := by
    intro a ha
    rw [Finset.mem_singleton]
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ha) (by simp [hne])
  rw [Finset.sum_subset hsup]
  · simp only [Finset.sum_singleton, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    by_cases hmem : h⁻¹ * g ∈ y.coeff.support
    · rw [Finset.sum_eq_single (h⁻¹ * g)]
      · simp
      · intro a₂ _ ha₂
        split_ifs with heq
        · exfalso; exact ha₂ (eq_inv_mul_of_mul_eq heq)
        · rfl
      · intro hnot; exact (hnot hmem).elim
    · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
      apply Finset.sum_eq_zero
      intro a₂ _
      split_ifs with heq
      · exfalso; exact hmem (by rwa [← eq_inv_mul_of_mul_eq heq])
      · rfl
  · intro a₁ _ ha₁
    apply Finset.sum_eq_zero
    intro a₂ _
    have h0 : (MonoidAlgebra.single h r : MonoidAlgebra R G).coeff a₁ = 0 :=
      Finsupp.notMem_support_iff.mp ha₁
    rw [MonoidAlgebra.coeff_single] at h0
    simp [h0]

private lemma coeff_mapRingHom {R S G : Type} [Semiring R] [Semiring S] [Group G]
    (f : R →+* S) (y : MonoidAlgebra R G) (g : G) :
    (MonoidAlgebra.mapRingHom G f y).coeff g = f (y.coeff g) := by
  simp [MonoidAlgebra.mapRingHom]

private lemma inv_pow_eq_one {α : Type} [Group α] {a : α} {m : ℕ} (h : a ^ m = 1) :
    a⁻¹ ^ m = 1 := by
  rw [inv_pow, h, inv_one]

private lemma pow_mod_of_pow_eq_one {α : Type} [Group α] {a : α} {m : ℕ}
    (h : a ^ m = 1) (n : ℕ) : a ^ (n % m) = a ^ n := by
  have h1 := Nat.div_add_mod n m
  conv_rhs => rw [← h1, pow_add, pow_mul, h, one_pow, one_mul]

private lemma inv_pow_apply_succ_mod {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (φ : B ≃ₐ[A] B) {m : ℕ} (hφ : φ ^ m = 1) (i : ℕ) (b : B) :
    ((φ⁻¹ ^ ((i + 1) % m)) : B ≃ₐ[A] B) (φ b) = ((φ⁻¹ ^ i) : B ≃ₐ[A] B) b := by
  rw [pow_mod_of_pow_eq_one (inv_pow_eq_one hφ) (i + 1), pow_succ]
  change (φ⁻¹ ^ i) (φ⁻¹ (φ b)) = (φ⁻¹ ^ i) b
  simp

private lemma apply_inv_pow_eq_succ_mod {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (φ : B ≃ₐ[A] B) {m : ℕ} (hm : 0 < m) (hφ : φ ^ m = 1) (i : ℕ) (b : B) :
    φ (((φ⁻¹ ^ i) : B ≃ₐ[A] B) b) =
      ((φ⁻¹ ^ ((i + m - 1) % m)) : B ≃ₐ[A] B) b := by
  have hadd : ((i + m - 1) % m + 1) % m = i % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i + m - 1 + 1 = i + m from by omega, Nat.add_mod_right]
  have hkey : ((φ⁻¹ ^ ((i + m - 1) % m)) : B ≃ₐ[A] B) b =
      ((φ⁻¹ ^ (((i + m - 1) % m + 1) % m)) : B ≃ₐ[A] B) (φ b) :=
    (inv_pow_apply_succ_mod φ hφ ((i + m - 1) % m) b).symm
  rw [hkey, hadd, pow_mod_of_pow_eq_one (inv_pow_eq_one hφ) i]
  change φ ((φ⁻¹ ^ i) b) = (φ⁻¹ ^ i) (φ b)
  have hc : φ * φ⁻¹ ^ i = φ⁻¹ ^ i * φ := (Commute.refl φ).inv_right.pow_right i
  exact congrArg (fun e : B ≃ₐ[A] B => e b) hc

private lemma phi_iter_coeff {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (φ_n : G) (φ : B ≃ₐ[A] B)
    {y : MonoidAlgebra B G}
    (hy : MonoidAlgebra.mapRingHom G φ.toRingHom y = y * MonoidAlgebra.single φ_n 1) :
    ∀ (i : ℕ) (g : G), y.coeff (g * φ_n ^ i) = ((φ⁻¹ ^ i) : B ≃ₐ[A] B) (y.coeff g) := by
  have hstep : ∀ g : G, φ (y.coeff g) = y.coeff (g * φ_n⁻¹) := by
    intro g
    have := congrArg (fun p : MonoidAlgebra B G => p.coeff g) hy
    rw [coeff_mapRingHom, coeff_mul_single, mul_one] at this
    exact this
  intro i
  induction i with
  | zero => intro g; simp
  | succ i ih =>
    intro g
    have h1 := hstep (g * φ_n ^ (i + 1))
    have h2 : g * φ_n ^ (i + 1) * φ_n⁻¹ = g * φ_n ^ i := by
      rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    rw [h2, ih g] at h1
    have h3 := congrArg (fun b : B => φ⁻¹ b) h1
    change φ⁻¹ (φ (y.coeff (g * φ_n ^ (i + 1)))) = φ⁻¹ ((φ⁻¹ ^ i) (y.coeff g)) at h3
    rw [show φ⁻¹ (φ (y.coeff (g * φ_n ^ (i + 1)))) = y.coeff (g * φ_n ^ (i + 1)) from
      φ.symm_apply_apply _] at h3
    rw [h3, pow_succ']
    rfl

private lemma mem_zpowers_eq_pow {G : Type} [Group G] [Fintype G] (φ_n : G) {h : G}
    (hh : h ∈ Subgroup.zpowers φ_n) : ∃ i : Fin (orderOf φ_n), φ_n ^ i.val = h := by
  have hm : 0 < orderOf φ_n := orderOf_pos φ_n
  rcases Subgroup.mem_zpowers_iff.mp hh with ⟨k, rfl⟩
  let r : ℕ := (k % (orderOf φ_n : ℤ)).toNat
  have hmod_nonneg : 0 ≤ k % (orderOf φ_n : ℤ) := Int.emod_nonneg k (by positivity)
  have hmod_lt : k % (orderOf φ_n : ℤ) < (orderOf φ_n : ℤ) := Int.emod_lt_of_pos k (by positivity)
  refine ⟨⟨r, by omega⟩, ?_⟩
  have hcast : (r : ℤ) = k % (orderOf φ_n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have h1 : φ_n ^ (r : ℤ) = φ_n ^ k := by
    rw [hcast]
    have hdiv := Int.mul_ediv_add_emod k (orderOf φ_n : ℤ)
    conv_rhs => rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  simpa [zpow_natCast] using h1

private lemma pow_inj_fin {G : Type} [Group G] [Fintype G] (φ_n : G)
    {i j : Fin (orderOf φ_n)} (h : φ_n ^ i.val = φ_n ^ j.val) : i = j := by
  have hmod : i.val ≡ j.val [MOD orderOf φ_n] := pow_eq_pow_iff_modEq.mp h
  ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hmod

private lemma sum_monoidAlgebra_eq {R G : Type} [Semiring R] [Group G] [Fintype G]
    (y : MonoidAlgebra R G) :
    y = ∑ g : G, MonoidAlgebra.single g (y.coeff g) := by
  classical
  ext g
  simp

private lemma coeff_finset_sum {R G ι : Type} [Semiring R] [Group G]
    (s : Finset ι) (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma mod_pred_succ {m i : ℕ} (hi : i < m) : ((i + m - 1) % m + 1) % m = i := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i + m - 1 + 1 = i + m from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma mod_succ_pred {m j : ℕ} (hj : j < m) : ((j + 1) % m + m - 1) % m = j := by
  by_cases h : j + 1 < m
  · rw [Nat.mod_eq_of_lt h, show j + 1 + m - 1 = j + m from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hjm : j + 1 = m := by omega
    rw [hjm, Nat.mod_self, Nat.zero_add, show m - 1 = j from by omega, Nat.mod_eq_of_lt hj]

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_05743.main := by
  intro A B G _ _ _ _ _ φ_n φ hφ
  classical
  dsimp only []
  let H := Subgroup.zpowers φ_n
  let m := orderOf φ_n
  have hm : 0 < m := orderOf_pos φ_n
  let _ : CommGroup H := OMA.S_arxiv_1803_05743.zpowersCommGroup φ_n
  let _ : Module (MonoidAlgebra A H) (MonoidAlgebra A G) :=
    OMA.S_arxiv_1803_05743.rightGroupAlgebraModule φ_n
  let _ : Module (MonoidAlgebra A H) B :=
    OMA.S_arxiv_1803_05743.coeffGroupModule φ_n φ hφ
  let _ : SMulCommClass (MonoidAlgebra A H) (MonoidAlgebra A G) (MonoidAlgebra A G) :=
    ⟨fun h g x => by
      change (g * x) * MonoidAlgebra.mapDomainAlgHom A A H.subtype h =
        g * (x * MonoidAlgebra.mapDomainAlgHom A A H.subtype h)
      rw [mul_assoc]⟩
  let _ : Module (MonoidAlgebra A G) (MonoidAlgebra B G) :=
    OMA.S_arxiv_1803_05743.coeffExtModule
  have hzact : ∀ (k : ℤ) (hk : φ_n ^ k ∈ H) (b : B),
      OMA.S_arxiv_1803_05743.zpowersAction φ_n φ hφ ⟨φ_n ^ k, hk⟩ b = (φ ^ k) b := by
    intro k hk b
    change (φ ^ Classical.choose (Subgroup.mem_zpowers_iff.mp hk)) b = (φ ^ k) b
    set j := Classical.choose (Subgroup.mem_zpowers_iff.mp hk)
    have hj : φ_n ^ j = φ_n ^ k := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp hk)
    have hdiff : φ_n ^ (j - k) = 1 := by rw [zpow_sub, hj, mul_inv_cancel]
    have h1 : φ ^ (j - k) = 1 := zpowers_pow_eq_one φ_n φ hφ hdiff
    rw [zpow_sub, mul_eq_one_iff_eq_inv, inv_inv] at h1
    rw [h1]
  have hzact_nat : ∀ (k : ℕ) (hk : φ_n ^ k ∈ H) (b : B),
      OMA.S_arxiv_1803_05743.zpowersAction φ_n φ hφ ⟨φ_n ^ k, hk⟩ b = (φ ^ k) b := by
    intro k hk b
    have hk' : φ_n ^ (k : ℤ) ∈ H := by simpa [zpow_natCast] using hk
    have := hzact (k : ℤ) hk' b
    simpa [zpow_natCast] using this
  have hsingle_smul_B : ∀ (h : H) (a : A) (b : B),
      (MonoidAlgebra.single h a : MonoidAlgebra A H) • b =
        a • (OMA.S_arxiv_1803_05743.zpowersAction φ_n φ hφ h b) := by
    intro h a b
    change (MonoidAlgebra.lift A (Module.End A B) H _ (MonoidAlgebra.single h a)) b = _
    simp [MonoidAlgebra.lift_single]
  have hsingle_smul_AG : ∀ (h : H) (a : A) (x : MonoidAlgebra A G),
      (MonoidAlgebra.single h a : MonoidAlgebra A H) • x =
        x * MonoidAlgebra.single h.1 a := by
    intro h a x
    change x * MonoidAlgebra.mapDomainAlgHom A A H.subtype (MonoidAlgebra.single h a) = _
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  have hmap_single : ∀ (g : G) (a : A),
      MonoidAlgebra.mapRingHom G (algebraMap A B) (MonoidAlgebra.single g a) =
        MonoidAlgebra.single g (algebraMap A B a) := by
    intro g a
    ext x
    rw [coeff_mapRingHom]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  have hsingle_center : ∀ (a : A) (x : MonoidAlgebra A G),
      x * MonoidAlgebra.single (1 : G) a = MonoidAlgebra.single (1 : G) a * x := by
    intro a x
    ext g
    rw [coeff_mul_single, coeff_single_mul]
    simp [mul_comm]
  -- Define raw map ψRaw : A[G] → B → B[G]
  let ψRaw : MonoidAlgebra A G → B → MonoidAlgebra B G := fun x b =>
    ∑ i : Fin m, MonoidAlgebra.mapRingHom G (algebraMap A B) x *
      MonoidAlgebra.single (φ_n ^ i.val) (((φ⁻¹ ^ i.val) : B ≃ₐ[A] B) b)
  have hψ_mem : ∀ x b, ψRaw x b ∈ OMA.S_arxiv_1803_05743.phiInvariant φ_n φ := by
    intro x b
    change MonoidAlgebra.mapRingHom G φ.toRingHom (ψRaw x b) =
      ψRaw x b * MonoidAlgebra.single φ_n 1
    simp only [ψRaw, map_sum, Finset.sum_mul, map_mul]
    have hfix : MonoidAlgebra.mapRingHom G φ.toRingHom
        (MonoidAlgebra.mapRingHom G (algebraMap A B) x) =
        MonoidAlgebra.mapRingHom G (algebraMap A B) x := by
      ext g
      rw [coeff_mapRingHom, coeff_mapRingHom]
      exact φ.commutes (x.coeff g)
    rw [hfix]
    have hterm : ∀ i : Fin m,
        MonoidAlgebra.mapRingHom G (algebraMap A B) x *
          MonoidAlgebra.mapRingHom G φ.toRingHom
            (MonoidAlgebra.single (φ_n ^ i.val) (((φ⁻¹ ^ i.val) : B ≃ₐ[A] B) b)) =
        MonoidAlgebra.mapRingHom G (algebraMap A B) x *
          MonoidAlgebra.single (φ_n ^ ((i.val + m - 1) % m))
            (((φ⁻¹ ^ ((i.val + m - 1) % m)) : B ≃ₐ[A] B) b) *
          MonoidAlgebra.single φ_n 1 := by
      intro i
      rw [mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      have hpow_eq : φ_n ^ ((i.val + m - 1) % m) * φ_n = φ_n ^ i.val := by
        rw [← pow_succ, ← pow_mod_of_pow_eq_one (pow_orderOf_eq_one φ_n) ((i.val + m - 1) % m + 1),
            mod_pred_succ i.isLt]
      rw [hpow_eq]
      congr 1
      ext g
      rw [coeff_mapRingHom]
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact apply_inv_pow_eq_succ_mod φ hm hφ i.val b
      · exact φ.map_zero
    simp_rw [hterm]
    let e : Fin m ≃ Fin m :=
      { toFun := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
        invFun := fun j => ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
        left_inv := fun i => Fin.ext (mod_pred_succ i.isLt)
        right_inv := fun j => Fin.ext (mod_succ_pred j.isLt) }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hψ_bal_gen : ∀ x b, ψRaw (x * MonoidAlgebra.single φ_n 1) b = ψRaw x (φ b) := by
    intro x b
    simp only [ψRaw, map_mul, mul_assoc, hmap_single]
    have hterm : ∀ i : Fin m,
        MonoidAlgebra.mapRingHom G (algebraMap A B) x *
          (MonoidAlgebra.single φ_n (algebraMap A B 1) *
            MonoidAlgebra.single (φ_n ^ i.val) (((φ⁻¹ ^ i.val) : B ≃ₐ[A] B) b)) =
        MonoidAlgebra.mapRingHom G (algebraMap A B) x *
          MonoidAlgebra.single (φ_n ^ ((i.val + 1) % m))
            (((φ⁻¹ ^ ((i.val + 1) % m)) : B ≃ₐ[A] B) (φ b)) := by
      intro i
      rw [map_one, MonoidAlgebra.single_mul_single, one_mul, ← pow_succ',
          pow_mod_of_pow_eq_one (pow_orderOf_eq_one φ_n) (i.val + 1),
          inv_pow_apply_succ_mod φ hφ i.val b]
    simp_rw [hterm]
    let e : Fin m ≃ Fin m :=
      { toFun := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
        invFun := fun j => ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩
        left_inv := fun i => Fin.ext (mod_succ_pred i.isLt)
        right_inv := fun j => Fin.ext (mod_pred_succ j.isLt) }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hψ_bal_pow : ∀ (k : ℕ) x b,
      ψRaw (x * MonoidAlgebra.single (φ_n ^ k) 1) b = ψRaw x ((φ ^ k) b) := by
    intro k
    induction k with
    | zero =>
      intro x b
      rw [pow_zero, show (MonoidAlgebra.single (1 : G) (1 : A)) = 1 from rfl, mul_one]
      rfl
    | succ k ih =>
      intro x b
      have hs : MonoidAlgebra.single (φ_n ^ (k + 1)) (1 : A) =
          MonoidAlgebra.single φ_n (1 : A) * MonoidAlgebra.single (φ_n ^ k) (1 : A) := by
        rw [MonoidAlgebra.single_mul_single, one_mul, pow_succ']
      rw [hs, ← mul_assoc, ih, hψ_bal_gen]
      congr 1
      change φ ((φ ^ k) b) = (φ ^ (k + 1)) b
      rw [pow_succ']
      rfl
  have hψ_add_left : ∀ x₁ x₂ b, ψRaw (x₁ + x₂) b = ψRaw x₁ b + ψRaw x₂ b := by
    intro x₁ x₂ b
    simp only [ψRaw, map_add, add_mul, Finset.sum_add_distrib]
  have hψ_add_right : ∀ x b₁ b₂, ψRaw x (b₁ + b₂) = ψRaw x b₁ + ψRaw x b₂ := by
    intro x b₁ b₂
    simp only [ψRaw, map_add, MonoidAlgebra.single_add, mul_add, Finset.sum_add_distrib]
  have hψ_zero_left : ∀ b, ψRaw 0 b = 0 := by intro b; simp [ψRaw]
  have hψ_zero_right : ∀ x, ψRaw x 0 = 0 := by intro x; simp [ψRaw]
  have hψ_smul_A : ∀ (a : A) x b,
      ψRaw (x * MonoidAlgebra.single 1 a) b = ψRaw x (a • b) := by
    intro a x b
    simp only [ψRaw, map_mul, hmap_single]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    congr 1
    rw [MonoidAlgebra.single_mul_single, one_mul, map_smul, Algebra.smul_def]
  have hψ_bal : ∀ (r : MonoidAlgebra A H) x b, ψRaw (r • x) b = ψRaw x (r • b) := by
    intro r
    exact MonoidAlgebra.induction_on (motive := fun r₀ => ∀ x b, ψRaw (r₀ • x) b = ψRaw x (r₀ • b))
      r
      (fun h x b => by
        rw [MonoidAlgebra.of_apply, hsingle_smul_AG, hsingle_smul_B, one_smul]
        rcases mem_zpowers_eq_pow φ_n h.2 with ⟨k, hk⟩
        have hh_eq : h = ⟨φ_n ^ k.val, by rw [hk]; exact h.2⟩ := by ext; exact hk.symm
        rw [hh_eq, hzact_nat]
        exact hψ_bal_pow k.val x b)
      (fun r₁ r₂ h₁ h₂ x b => by
        rw [add_smul, hψ_add_left, h₁, h₂, add_smul, hψ_add_right])
      (fun a r₁ hr x b => by
        have hsm : a • r₁ = MonoidAlgebra.single (1 : H) a * r₁ := by
          ext h
          rw [coeff_single_mul]
          simp [Algebra.smul_def]
        have hsm2 : a • r₁ = r₁ * MonoidAlgebra.single (1 : H) a := by
          ext h
          rw [coeff_mul_single]
          simp [Algebra.smul_def, mul_comm]
        rw [hsm, mul_smul, hsingle_smul_AG, OneMemClass.coe_one, hψ_smul_A, hr,
            ← hsm, hsm2, mul_smul, hsingle_smul_B]
        simp)
  -- Lift via TensorProduct.liftAddHom
  let ψBilinAdd : MonoidAlgebra A G →+ B →+ OMA.S_arxiv_1803_05743.phiInvariant φ_n φ :=
    { toFun := fun x =>
        { toFun := fun b => ⟨ψRaw x b, hψ_mem x b⟩
          map_zero' := Subtype.ext (hψ_zero_right x)
          map_add' := fun b₁ b₂ => Subtype.ext (hψ_add_right x b₁ b₂) }
      map_zero' := by
        ext b : 1
        exact Subtype.ext (hψ_zero_left b)
      map_add' := fun x₁ x₂ => by
        ext b : 1
        exact Subtype.ext (hψ_add_left x₁ x₂ b) }
  let ψAdd : TensorProduct (MonoidAlgebra A H) (MonoidAlgebra A G) B →+
      OMA.S_arxiv_1803_05743.phiInvariant φ_n φ :=
    TensorProduct.liftAddHom ψBilinAdd (fun r x b => Subtype.ext (hψ_bal r x b))
  have hψ_tmul : ∀ x b, (ψAdd (x ⊗ₜ[MonoidAlgebra A H] b)).1 = ψRaw x b := by
    intro x b
    rfl
  let ψ : TensorProduct (MonoidAlgebra A H) (MonoidAlgebra A G) B →ₗ[MonoidAlgebra A G]
      OMA.S_arxiv_1803_05743.phiInvariant φ_n φ :=
    { toFun := ψAdd
      map_add' := ψAdd.map_add
      map_smul' := fun g t => by
        dsimp only [RingHom.id_apply]
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x b =>
          apply Subtype.ext
          change (ψAdd ((g * x) ⊗ₜ[MonoidAlgebra A H] b)).1 =
            MonoidAlgebra.mapRingHom G (algebraMap A B) g * (ψAdd (x ⊗ₜ[MonoidAlgebra A H] b)).1
          simp only [hψ_tmul, ψRaw, map_mul, Finset.mul_sum, mul_assoc]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [smul_add, ψAdd.map_add, ψAdd.map_add, smul_add, ih₁, ih₂] }
  -- Helper: transversal properties
  have htrans_unique : ∀ (C : Finset G),
      (∀ g : G, ∃! c : C, (c : G)⁻¹ * g ∈ H) →
      ∀ g : G, ∃! p : C × Fin m, (p.1 : G) * φ_n ^ p.2.val = g := by
    intro C hC g
    rcases hC g with ⟨c₀, hc₀, huniq⟩
    rcases mem_zpowers_eq_pow φ_n hc₀ with ⟨i₀, hi₀⟩
    refine ⟨(c₀, i₀), ?_, ?_⟩
    · dsimp; rw [hi₀, mul_inv_cancel_left]
    · rintro ⟨c₁, i₁⟩ heq
      dsimp at heq
      have hmem : (c₁ : G)⁻¹ * g ∈ H := by
        rw [← heq, inv_mul_cancel_left]
        exact pow_mem (Subgroup.mem_zpowers φ_n) _
      have hc_eq : c₁ = c₀ := huniq c₁ hmem
      subst hc_eq
      have hpow_eq : φ_n ^ i₁.val = φ_n ^ i₀.val := by
        apply mul_left_cancel (a := (c₁ : G))
        rw [heq, hi₀, mul_inv_cancel_left]
      have hi_eq : i₁ = i₀ := pow_inj_fin φ_n hpow_eq
      exact Prod.ext rfl hi_eq
  -- Helper: define δRaw(C, y) = ∑ c ∈ C, single c 1 ⊗ₜ y.coeff c
  let δRaw : Finset G → OMA.S_arxiv_1803_05743.phiInvariant φ_n φ →
      TensorProduct (MonoidAlgebra A H) (MonoidAlgebra A G) B := fun C y =>
    ∑ c ∈ C, (MonoidAlgebra.single c (1 : A)) ⊗ₜ[MonoidAlgebra A H] (y.1.coeff c)
  have hψ_δ : ∀ (C : Finset G),
      (∀ g : G, ∃! c : C, (c : G)⁻¹ * g ∈ H) →
      ∀ y : OMA.S_arxiv_1803_05743.phiInvariant φ_n φ, ψ (δRaw C y) = y := by
    intro C hC y
    apply Subtype.ext
    change (ψAdd (∑ c ∈ C, (MonoidAlgebra.single c (1 : A)) ⊗ₜ[MonoidAlgebra A H] (y.1.coeff c))).1 = y.1
    rw [map_sum]
    have hsum_val : (∑ c ∈ C, ψAdd ((MonoidAlgebra.single c (1 : A)) ⊗ₜ[MonoidAlgebra A H] (y.1.coeff c))).1 =
        ∑ c ∈ C, ψRaw (MonoidAlgebra.single c (1 : A)) (y.1.coeff c) := by
      simp [AddSubmonoidClass.coe_finsetSum, hψ_tmul]
    rw [hsum_val]
    have hterm : ∀ c : G, ψRaw (MonoidAlgebra.single c (1 : A)) (y.1.coeff c) =
        ∑ i : Fin m, MonoidAlgebra.single (c * φ_n ^ i.val) (y.1.coeff (c * φ_n ^ i.val)) := by
      intro c
      simp only [ψRaw, hmap_single, map_one]
      apply Finset.sum_congr rfl
      intro i _
      rw [MonoidAlgebra.single_mul_single, one_mul, phi_iter_coeff φ_n φ y.2 i.val c]
    simp_rw [hterm]
    rw [← Finset.sum_coe_sort C, ← Fintype.sum_prod_type']
    ext g
    rw [coeff_finset_sum]
    rcases htrans_unique C hC g with ⟨p₀, hp₀, hpuniq⟩
    rw [Finset.sum_eq_single p₀]
    · simp [hp₀]
    · intro p _ hp
      have hne : (p.1 : G) * φ_n ^ p.2.val ≠ g := fun heq => hp (hpuniq p heq)
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ p₀)).elim
  have hδ_ψ : ∀ (C : Finset G),
      (∀ g : G, ∃! c : C, (c : G)⁻¹ * g ∈ H) →
      ∀ t : TensorProduct (MonoidAlgebra A H) (MonoidAlgebra A G) B,
        δRaw C (ψ t) = t := by
    intro C hC t
    have hδ_add : ∀ y₁ y₂, δRaw C (y₁ + y₂) = δRaw C y₁ + δRaw C y₂ := by
      intro y₁ y₂
      simp only [δRaw, Submodule.coe_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        TensorProduct.tmul_add, Finset.sum_add_distrib]
    have hδ_zero : δRaw C 0 = 0 := by simp [δRaw]
    have hδ_sum : ∀ (s : Finset G) (f : G → OMA.S_arxiv_1803_05743.phiInvariant φ_n φ),
        δRaw C (∑ g ∈ s, f g) = ∑ g ∈ s, δRaw C (f g) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simpa using hδ_zero
      | insert a s ha ih => simp [Finset.sum_insert ha, hδ_add, ih]
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, hδ_zero]
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, hδ_add, ih₁, ih₂]
    | tmul x b =>
      have hsingle : ∀ (g : G) (a : A),
          δRaw C (ψ ((MonoidAlgebra.single g a) ⊗ₜ[MonoidAlgebra A H] b)) =
          (MonoidAlgebra.single g a) ⊗ₜ[MonoidAlgebra A H] b := by
        intro g a
        rcases htrans_unique C hC g with ⟨⟨c₀, k₀⟩, hck₀, huniq⟩
        dsimp at hck₀
        have hψ_val : (ψ ((MonoidAlgebra.single g a) ⊗ₜ[MonoidAlgebra A H] b)).1 =
            ∑ i : Fin m, MonoidAlgebra.single (g * φ_n ^ i.val)
              (a • (((φ⁻¹ ^ i.val) : B ≃ₐ[A] B) b)) := by
          change ψRaw (MonoidAlgebra.single g a) b = _
          simp only [ψRaw, hmap_single]
          apply Finset.sum_congr rfl
          intro i _
          rw [MonoidAlgebra.single_mul_single, Algebra.smul_def]
        simp only [δRaw, hψ_val, coeff_finset_sum]
        rw [Finset.sum_eq_single (c₀ : G)]
        · let i₀ : Fin m := ⟨(m - k₀.val) % m, Nat.mod_lt _ hm⟩
          have hki₀ : (k₀.val + i₀.val) % m = 0 := by
            have hklt : k₀.val < m := k₀.isLt
            change (k₀.val + (m - k₀.val) % m) % m = 0
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show k₀.val + (m - k₀.val) = m from by omega, Nat.mod_self]
          have hg_i₀ : g * φ_n ^ i₀.val = (c₀ : G) := by
            rw [← hck₀, mul_assoc, ← pow_add,
                ← pow_mod_of_pow_eq_one (pow_orderOf_eq_one φ_n) (k₀.val + i₀.val),
                hki₀, pow_zero, mul_one]
          rw [Finset.sum_eq_single i₀]
          · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, hg_i₀, if_true]
            have hact_eq : (((φ⁻¹ ^ i₀.val) : B ≃ₐ[A] B) b) = ((φ ^ k₀.val) : B ≃ₐ[A] B) b := by
              have hinv_eq : (φ⁻¹ ^ i₀.val : B ≃ₐ[A] B) = φ ^ k₀.val := by
                have h1 : (φ⁻¹ ^ i₀.val : B ≃ₐ[A] B) * (φ⁻¹ ^ k₀.val : B ≃ₐ[A] B) = 1 := by
                  rw [← pow_add, ← pow_mod_of_pow_eq_one (inv_pow_eq_one hφ) (i₀.val + k₀.val),
                      add_comm, hki₀, pow_zero]
                rw [show (φ⁻¹ ^ k₀.val : B ≃ₐ[A] B) = (φ ^ k₀.val)⁻¹ from inv_pow φ k₀.val] at h1
                exact eq_of_mul_inv_eq_one h1
              rw [hinv_eq]
            rw [hact_eq]
            have htmul_bal :
                (MonoidAlgebra.single (c₀ : G) (1 : A)) ⊗ₜ[MonoidAlgebra A H]
                  (a • ((φ ^ k₀.val) : B ≃ₐ[A] B) b) =
                (MonoidAlgebra.single (c₀ : G) (1 : A)) ⊗ₜ[MonoidAlgebra A H]
                  ((MonoidAlgebra.single (⟨φ_n ^ k₀.val, pow_mem (Subgroup.mem_zpowers φ_n) _⟩ : H) a :
                    MonoidAlgebra A H) • b) := by
              rw [hsingle_smul_B, hzact_nat]
            rw [htmul_bal, ← TensorProduct.smul_tmul, hsingle_smul_AG]
            simp only [MonoidAlgebra.single_mul_single, one_mul, hck₀]
          · intro i _ hi
            have hne : g * φ_n ^ i.val ≠ (c₀ : G) := by
              intro heq
              apply hi
              have h1 : φ_n ^ ((k₀.val + i.val) % m) = 1 := by
                rw [pow_mod_of_pow_eq_one (pow_orderOf_eq_one φ_n), pow_add]
                apply mul_left_cancel (a := (c₀ : G))
                rw [← mul_assoc, hck₀, heq, mul_one]
              have h2 : (k₀.val + i.val) % m = 0 := by
                have := pow_inj_fin φ_n (i := ⟨(k₀.val + i.val) % m, Nat.mod_lt _ hm⟩)
                  (j := ⟨0, hm⟩) (by simpa using h1)
                exact congrArg Fin.val this
              have hklt : k₀.val < m := k₀.isLt
              have hilt : i.val < m := i.isLt
              have hiv : i.val = (m - k₀.val) % m := by
                by_cases hk0 : k₀.val = 0
                · rw [hk0] at h2 ⊢
                  simp [Nat.mod_eq_of_lt hilt] at h2 ⊢
                  exact h2
                · have hsum_eq : k₀.val + i.val = m := by
                    by_cases hlt : k₀.val + i.val < m
                    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
                  rw [show m - k₀.val = i.val from by omega, Nat.mod_eq_of_lt hilt]
              exact Fin.ext hiv
            simp [hne]
          · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
        · intro c hc hne
          have hzero : (∑ i : Fin m,
              (MonoidAlgebra.single (g * φ_n ^ i.val) (a • (((φ⁻¹ ^ i.val) : B ≃ₐ[A] B) b))).coeff c) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            have hne' : g * φ_n ^ i.val ≠ c := by
              intro heq
              have hmem : c⁻¹ * g ∈ H := by
                have : c = g * φ_n ^ i.val := heq.symm
                rw [this, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
                exact inv_mem (pow_mem (Subgroup.mem_zpowers φ_n) _)
              have hc_eq : (⟨c, hc⟩ : C) = c₀ := (hC g).unique hmem (by
                rw [← hck₀, inv_mul_cancel_left]; exact pow_mem (Subgroup.mem_zpowers φ_n) _)
              exact hne (congrArg Subtype.val hc_eq)
            simp [hne']
          rw [hzero, TensorProduct.tmul_zero]
        · intro hnot; exact (hnot c₀.2).elim
      have hx : x = ∑ g : G, MonoidAlgebra.single g (x.coeff g) := sum_monoidAlgebra_eq x
      rw [hx, TensorProduct.sum_tmul, map_sum, hδ_sum]
      apply Finset.sum_congr rfl
      intro g _
      exact hsingle g (x.coeff g)
  -- Construct one canonical transversal C₀ using QuotientGroup.out
  let C₀ : Finset G := Finset.univ.image (fun q : G ⧸ H => q.out)
  have hC₀ : ∀ g : G, ∃! c : C₀, (c : G)⁻¹ * g ∈ H := by
    intro g
    let q : G ⧸ H := QuotientGroup.mk g
    have hmemC : q.out ∈ C₀ := Finset.mem_image_of_mem _ (Finset.mem_univ q)
    refine ⟨⟨q.out, hmemC⟩, ?_, ?_⟩
    · exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    · rintro ⟨c, hc⟩ hrel
      rcases Finset.mem_image.mp hc with ⟨q', _, rfl⟩
      have hqq : q' = q := by
        rw [← QuotientGroup.out_eq' q']
        exact QuotientGroup.eq.mpr hrel
      subst hqq
      rfl
  let ψEquiv : TensorProduct (MonoidAlgebra A H) (MonoidAlgebra A G) B ≃ₗ[MonoidAlgebra A G]
      OMA.S_arxiv_1803_05743.phiInvariant φ_n φ :=
    LinearEquiv.ofBijective ψ
      ⟨Function.LeftInverse.injective (hδ_ψ C₀ hC₀),
       Function.RightInverse.surjective (hψ_δ C₀ hC₀)⟩
  refine ⟨ψEquiv.symm, ?_⟩
  intro C hC y
  apply ψEquiv.injective
  simp only [LinearEquiv.apply_symm_apply]
  exact (hψ_δ C hC y).symm

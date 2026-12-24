import OMAStatements.S_mo_277473

open OMA.S_mo_277473
open LaurentPolynomial

private theorem chart0single {R : Type} [CommRing R] (n : ℕ) (a : R) :
    iota0 R (Polynomial.monomial n a) = AddMonoidAlgebra.single (n : ℤ) a := by
  rw [iota0, Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T]

private theorem chart1single {R : Type} [CommRing R] (d : ℤ) (n : ℕ) (a : R) :
    T d * iota1 R (Polynomial.monomial n a) = AddMonoidAlgebra.single (d - n) a := by
  rw [iota1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, T_pow,
    ← mul_assoc, mul_comm (T d), mul_T_assoc, ← single_eq_C_mul_T]
  congr 2
  simp [sub_eq_add_neg]

private theorem chart0 {R : Type} [CommRing R] (p : Polynomial R) (z : ℤ) :
    (iota0 R p).coeff z = if 0 ≤ z then p.coeff z.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [chart0single, AddMonoidAlgebra.coeff_single]
    simp only [Finsupp.single_apply, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega | contradiction

private theorem chart1 {R : Type} [CommRing R] (d : ℤ) (p : Polynomial R) (z : ℤ) :
    (T d * iota1 R p).coeff z = if z ≤ d then p.coeff (d-z).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [chart1single, AddMonoidAlgebra.coeff_single]
    simp only [Finsupp.single_apply, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega | contradiction

private theorem diffCoeff {R : Type} [CommRing R] (d : ℤ)
    (p : Polynomial R × Polynomial R) (z : ℤ) :
    (cechDiff R d p).coeff z =
      (if 0 ≤ z then p.1.coeff z.toNat else 0) -
      (if z ≤ d then p.2.coeff (d-z).toNat else 0) := by
  change (iota0 R p.1 - T d * iota1 R p.2).coeff z = _
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, chart0, chart1]

private theorem rangeDiff {R : Type} [CommRing R] (d : ℤ) (f : LaurentPolynomial R) :
    f ∈ LinearMap.range (cechDiff R d) ↔ ∀ z : ℤ, d < z → z < 0 → f.coeff z = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ z hz hn
    simp [diffCoeff, show ¬0 ≤ z by omega, show ¬z ≤ d by omega]
  · intro hf
    classical
    have hsum := AddMonoidAlgebra.sum_coeff_single f
    rw [← hsum]
    change (∑ z ∈ f.coeff.support, AddMonoidAlgebra.single z (f.coeff z)) ∈ _
    apply Submodule.sum_mem
    intro z hz
    by_cases hn : 0 ≤ z
    · refine ⟨(Polynomial.monomial z.toNat (f.coeff z), 0), ?_⟩
      change iota0 R (Polynomial.monomial z.toNat (f.coeff z)) - T d * iota1 R 0 = _
      rw [chart0single, map_zero, mul_zero, sub_zero, Int.toNat_of_nonneg hn]
    · by_cases hd : z ≤ d
      · refine ⟨(0, Polynomial.monomial (d-z).toNat (-f.coeff z)), ?_⟩
        change iota0 R 0 - T d * iota1 R (Polynomial.monomial (d-z).toNat (-f.coeff z)) = _
        rw [chart1single]
        rw [map_zero, zero_sub, Int.toNat_of_nonneg (show 0 ≤ d-z by omega)]
        have hz' : d - (d-z) = z := by omega
        rw [hz']
        simp only [← AddMonoidAlgebra.single_neg, neg_neg]
      · rw [hf z (by omega) (by omega), AddMonoidAlgebra.single_zero]
        exact Submodule.zero_mem _

private noncomputable def h1Equiv (R : Type) [CommRing R] (e : ℕ) :
    H1Twist R (-(e : ℤ)) ≃ₗ[R] (Fin (e-1) → R) := by
  let L : LaurentPolynomial R →ₗ[R] (Fin (e-1) → R) :=
    { toFun := fun f i => f.coeff (-((i : ℕ) : ℤ)-1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hl : LinearMap.ker L = LinearMap.range (cechDiff R (-(e : ℤ))) := by
    ext f
    rw [rangeDiff, LinearMap.mem_ker]
    constructor
    · intro h z hz hn
      let i : Fin (e-1) := ⟨(-z-1).toNat, by omega⟩
      have hi : -((i : ℕ) : ℤ)-1 = z := by dsimp [i]; omega
      have hh := congrFun h i
      change f.coeff (-((i : ℕ) : ℤ)-1) = 0 at hh
      rwa [hi] at hh
    · intro h
      funext i
      exact h _ (by have := i.isLt; omega) (by omega)
  have hs : Function.Surjective L := by
    classical
    intro v
    refine ⟨∑ i : Fin (e-1), AddMonoidAlgebra.single (-((i : ℕ) : ℤ)-1) (v i), ?_⟩
    funext i
    change (∑ j : Fin (e-1), AddMonoidAlgebra.single (-((j : ℕ) : ℤ)-1) (v j)).coeff _ = v i
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true]
    · intro j hj hji
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (show -((j : ℕ) : ℤ)-1 ≠ -((i : ℕ) : ℤ)-1 by
        intro h; apply hji; apply Fin.ext; omega)]
    · simp
  exact (Submodule.quotEquivOfEq _ _ hl.symm).trans (L.quotKerEquivOfSurjective hs)

private theorem kernelCoeff {R : Type} [CommRing R] (d : ℤ) (p : H0Twist R d) (z : ℤ) :
    (if 0 ≤ z then p.val.1.coeff z.toNat else 0) =
    (if z ≤ d then p.val.2.coeff (d-z).toNat else 0) := by
  have h : cechDiff R d p.val = 0 := p.property
  have hz := congrArg (fun f : LaurentPolynomial R => f.coeff z) h
  change (cechDiff R d p.val).coeff z = 0 at hz
  rw [diffCoeff] at hz
  exact sub_eq_zero.mp hz

private noncomputable def h0Equiv (R : Type) [CommRing R] : H0Twist R 0 ≃ₗ[R] R := by
  let Cdiag : R →ₗ[R] H0Twist R 0 :=
    { toFun := fun a => ⟨(Polynomial.C a, Polynomial.C a), by
        change iota0 R (Polynomial.C a) - T 0 * iota1 R (Polynomial.C a) = 0
        simp [iota0, iota1]⟩
      map_add' := by intro a b; apply Subtype.ext; simp
      map_smul' := by intro a b; apply Subtype.ext; simp [Polynomial.smul_C] }
  refine (LinearEquiv.ofBijective Cdiag ⟨?_, ?_⟩).symm
  · intro a b h
    simpa [Cdiag] using congrArg (fun p : H0Twist R 0 => p.val.1.coeff 0) h
  · intro p
    refine ⟨p.val.1.coeff 0, Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply Polynomial.ext
      intro n
      cases n with
      | zero => simp [Cdiag]
      | succ n =>
        have h := kernelCoeff 0 p (n.succ : ℤ)
        rw [if_pos (by omega), if_neg (by omega), Int.toNat_natCast] at h
        simpa [Cdiag, Polynomial.coeff_C] using h.symm
    · apply Polynomial.ext
      intro n
      cases n with
      | zero => simpa [Cdiag] using kernelCoeff 0 p 0
      | succ n =>
        have h := kernelCoeff 0 p (-(n.succ : ℤ))
        rw [if_neg (by omega), if_pos (by omega)] at h
        simpa [Cdiag, Polynomial.coeff_C] using h

private theorem h0neg (R : Type) [CommRing R] (e : ℕ) (he : 1 ≤ e) :
    Subsingleton (H0Twist R (-(e : ℤ))) := by
  suffices h : ∀ p : H0Twist R (-(e : ℤ)), p = 0 from ⟨fun p q => (h p).trans (h q).symm⟩
  intro p
  apply Subtype.ext
  refine Prod.ext (Polynomial.ext fun n => ?_) (Polynomial.ext fun n => ?_)
  · have h := kernelCoeff (-(e : ℤ)) p (n : ℤ)
    simpa [show ¬(n : ℤ) ≤ -(e : ℤ) by omega] using h
  · have h := kernelCoeff (-(e : ℤ)) p (-(e : ℤ) - n)
    rw [if_neg (by omega), if_pos (by omega)] at h
    simpa using h.symm

private theorem splitTail {R A Q : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup Q] [Module R Q] {n : ℕ} (E : A ≃ₗ[R] (Fin (n+1) → R))
    (H : Q ≃ₗ[R] (Fin n → R)) (ι : R →ₗ[R] A)
    (hE : ∀ r i, E (ι r) i = if i = 0 then r else 0) :
    ∃ π : A →ₗ[R] Q, Function.Surjective π ∧ Function.Exact ι π ∧ Function.Injective ι ∧
      ∃ σ : Q →ₗ[R] A, π.comp σ = LinearMap.id := by
  let tail : (Fin (n+1) → R) →ₗ[R] (Fin n → R) :=
    { toFun := Fin.tail, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let ins : (Fin n → R) →ₗ[R] (Fin (n+1) → R) :=
    { toFun := fun v => Fin.cons (α := fun _ => R) 0 v
      map_add' := by intro a b; funext i; cases i using Fin.cases <;> simp
      map_smul' := by intro a b; funext i; cases i using Fin.cases <;> simp }
  have htail (v : Fin n → R) : tail (ins v) = v := Fin.tail_cons (α := fun _ => R) 0 v
  let π := H.symm.toLinearMap.comp (tail.comp E.toLinearMap)
  let σ := E.symm.toLinearMap.comp (ins.comp H.toLinearMap)
  refine ⟨π, ?_, ?_, ?_, σ, ?_⟩
  · intro y
    refine ⟨σ y, ?_⟩
    change H.symm (tail (E (E.symm (ins (H y))))) = y
    rw [E.apply_symm_apply, htail, H.symm_apply_apply]
  · intro x
    change H.symm (tail (E x)) = 0 ↔ x ∈ Set.range _
    have hzero : H.symm (tail (E x)) = 0 ↔ tail (E x) = 0 := by
      rw [← H.symm.map_zero, H.symm.injective.eq_iff]
    rw [hzero]
    constructor
    · intro hx
      refine ⟨E x 0, E.injective ?_⟩
      funext i
      rw [hE]
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        have hi := congrFun hx i
        change E x i.succ = 0 at hi
        simpa using hi.symm
    · rintro ⟨r, rfl⟩
      funext i
      change E (ι r) i.succ = 0
      simp [hE]
  · intro a b hab
    simpa [hE] using congrArg (fun x => E x 0) hab
  · apply LinearMap.ext
    intro y
    change H.symm (tail (E (E.symm (ins (H y))))) = y
    rw [E.apply_symm_apply, htail, H.symm_apply_apply]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_277473.main := by
  intro k _ e he
  let R := CoeffRing k e
  have hdeg : (∑ j : Fin e, Polynomial.monomial j.1 (MvPolynomial.X j.castSucc : R)).degree <
      (e : WithBot ℕ) := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      (Polynomial.degree_sum_fin_lt (fun j : Fin e => (MvPolynomial.X j.castSucc : R)))
  have hm : (univMonic k e).Monic := Polynomial.monic_X_pow_add hdeg
  have hd : (univMonic k e).natDegree = e := by
    unfold univMonic
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  let P := AdjoinRoot.powerBasis' hm
  let B : Module.Basis (Fin e) R (UnivAlg k e) := P.basis.reindex (finCongr hd)
  refine ⟨?_, ⟨h0Equiv R⟩, ?_, h0neg R e he, ⟨h1Equiv R e⟩, ⟨B.equivFun⟩, ?_⟩
  · rw [univPoly0, univPoly1, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [chart1single, chart0single]
    have h : (e : ℤ) - ((e-j.1 : ℕ) : ℤ) = (j.1 : ℤ) := by have := j.isLt; omega
    rw [h]
  · have hr : LinearMap.range (cechDiff R 0) = ⊤ := by
      ext f
      simp only [rangeDiff, Submodule.mem_top, iff_true]
      intro z hz hn
      omega
    exact Submodule.Quotient.subsingleton_iff.mpr hr
  · cases e with
    | zero => omega
    | succ n =>
      let E := B.equivFun
      let H := h1Equiv R (n+1)
      have hB : B 0 = 1 := by
        change P.basis.reindex (finCongr hd) (0 : Fin (n+1)) = (1 : AdjoinRoot (univMonic k (n+1)))
        rw [Module.Basis.reindex_apply, P.basis_eq_pow]
        exact pow_zero _
      have hE (r : R) (i : Fin (n+1)) :
          E (Algebra.linearMap R (UnivAlg k (n+1)) r) i = if i = 0 then r else 0 := by
        have hr : Algebra.linearMap R (UnivAlg k (n+1)) r = r • B 0 := by
          rw [hB]
          exact Algebra.algebraMap_eq_smul_one (R := CoeffRing k (n+1))
            (A := UnivAlg k (n+1)) r
        rw [hr, map_smul]
        change r * B.equivFun (B 0) i = _
        rw [Module.Basis.equivFun_self]
        by_cases hi : i = 0 <;> simp [hi, eq_comm]
      exact splitTail E H (Algebra.linearMap R (UnivAlg k (n+1))) hE

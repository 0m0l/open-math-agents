import OMAReductions.R_arxiv_2605_12793_R1

/-! For a finite group the walk series form a finite system over the polynomial ring.
Its matrix specializes to the identity at zero. The adjugate gives a common denominator. -/

open OMA.S_arxiv_2605_12793
open PowerSeries

variable {G : Type} [Group G] [DecidableEq G] {a : ℕ}

private noncomputable def walks (p : FreeGroup (Fin a) →* G) (g : G) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ w : Fin n → Fin a × Bool,
      if (List.ofFn fun i => letterValue p (w i)).prod = g then 1 else 0

private lemma walks_identity (p : FreeGroup (Fin a) →* G) :
    walks p 1 = cogrowthSeries p := by
  apply PowerSeries.ext
  intro n
  simp only [walks, cogrowthSeries, coeff_mk, Finset.sum_boole]
  congr 2
  ext w
  simp only [Finset.mem_filter]

private lemma walks_rec (p : FreeGroup (Fin a) →* G) (g : G) :
    walks p g = (if 1 = g then 1 else 0) +
      X * ∑ l : Fin a × Bool, walks p ((letterValue p l)⁻¹ * g) := by
  apply PowerSeries.ext
  intro n
  rw [map_add]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, add_zero, walks, coeff_mk, Fintype.sum_unique]
    by_cases h : 1 = g <;> simp [h]
  | succ n =>
    have hz : coeff (n+1) (if 1 = g then 1 else (0 : PowerSeries ℚ)) = 0 := by
      split <;> simp [PowerSeries.coeff_one]
    rw [hz, zero_add, coeff_succ_X_mul, map_sum]
    simp only [walks, coeff_mk]
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (Fin.consEquiv (n := n) (fun _ => Fin a × Bool)) _ _ ?_
    rintro ⟨l,w⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, List.prod_cons, eq_inv_mul_iff_mul_eq]

open Matrix

private noncomputable def systemMatrix (p : FreeGroup (Fin a) →* G) :
    Matrix G G (Polynomial ℚ) :=
  Matrix.of fun g h => (if g = h then 1 else 0) -
    Polynomial.X * ∑ l : Fin a × Bool, if (letterValue p l)⁻¹ * g = h then 1 else 0

private lemma system_zero [Fintype G] (p : FreeGroup (Fin a) →* G) :
    (systemMatrix p).det.coeff 0 = 1 := by
  have he : (Polynomial.constantCoeff (R := ℚ)).mapMatrix (systemMatrix p) = 1 := by
    ext g h
    by_cases e : g = h <;> simp [systemMatrix, RingHom.mapMatrix_apply, Matrix.one_apply, e]
  change Polynomial.constantCoeff (systemMatrix p).det = 1
  rw [RingHom.map_det, he, Matrix.det_one]

private lemma system_eq [Fintype G] (p : FreeGroup (Fin a) →* G) :
    (algebraMap (Polynomial ℚ) (PowerSeries ℚ)).mapMatrix (systemMatrix p) *ᵥ walks p =
      fun g => if 1 = g then 1 else 0 := by
  let φ := algebraMap (Polynomial ℚ) (PowerSeries ℚ)
  have hx : φ Polynomial.X = X := by simp [φ, PowerSeries.algebraMap_apply']
  funext g
  have row (b : G) : (∑ h : G, φ (if b = h then 1 else 0) * walks p h) = walks p b := by
    simp [apply_ite, ite_mul]
  change (∑ h : G, φ (systemMatrix p g h) * walks p h) = _
  simp only [systemMatrix, Matrix.of_apply, map_sub, map_mul, hx, map_sum, sub_mul,
    Finset.sum_sub_distrib, row]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [row]
  exact sub_eq_of_eq_add (walks_rec p g)

theorem OMA.solution : OMA.R_arxiv_2605_12793_R1.H1 := by
  classical
  intro G inst finite a p
  let : Fintype G := Fintype.ofFinite G
  let M := systemMatrix p
  let φ := algebraMap (Polynomial ℚ) (PowerSeries ℚ)
  refine ⟨M.det, M.adjugate 1 1, system_zero p, ?_⟩
  have h := congrArg (fun v => (φ.mapMatrix M).adjugate *ᵥ v) (system_eq p)
  change (φ.mapMatrix M).adjugate *ᵥ (φ.mapMatrix M) *ᵥ walks p = _ at h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← RingHom.map_det, ← RingHom.map_adjugate] at h
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, smul_eq_mul, walks_identity, Matrix.mulVec, dotProduct,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    RingHom.mapMatrix_apply, Matrix.map_apply] at h1
  simpa [φ, PowerSeries.algebraMap_apply'] using h1

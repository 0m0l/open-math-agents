import OMAReductions.R_arxiv_2605_12793_R1

/-! On the infinite cyclic group the two half-lines satisfy the same walk recurrence.
The quadratic expression for consecutive return series is constant along each ray
and divisible by arbitrarily high powers of X, hence zero. -/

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

private lemma in_powers (w : FreeGroup (Fin 1)) :
    ∃ k : ℤ, w = FreeGroup.of (0 : Fin 1) ^ k := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp⟩
  | of i => exact ⟨1, by rw [Subsingleton.elim i 0, zpow_one]⟩
  | inv_of i ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨-k, by rw [zpow_neg, ← hk]⟩
  | mul u v hu hv =>
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    exact ⟨i+j, by rw [zpow_add, hi, hj]⟩

omit [DecidableEq G] in
private lemma powers_injective [Infinite G] (p : FreeGroup (Fin 1) →* G)
    (hp : Function.Surjective p) :
    Function.Injective (fun n : ℤ => p (FreeGroup.of 0) ^ n) := by
  apply injective_zpow_iff_not_isOfFinOrder.mpr
  intro h
  apply Set.infinite_univ (α := G)
  refine h.finite_zpowers.subset ?_
  rintro g -
  obtain ⟨w, rfl⟩ := hp g
  obtain ⟨k, rfl⟩ := in_powers w
  rw [map_zpow]
  exact Subgroup.zpow_mem_zpowers _ _

omit [DecidableEq G] in
private lemma isFree [Infinite G] (p : FreeGroup (Fin 1) →* G)
    (hp : Function.Surjective p) : VirtuallyFree G := by
  have inj : Function.Injective p := by
    intro w v eq
    obtain ⟨i, rfl⟩ := in_powers w
    obtain ⟨j, rfl⟩ := in_powers v
    rw [map_zpow, map_zpow] at eq
    rw [powers_injective p hp eq]
  exact ⟨⊤, inferInstance, Fin 1,
    ⟨Subgroup.topEquiv.trans (MulEquiv.ofBijective p ⟨inj, hp⟩).symm⟩⟩

private lemma invariant (F : ℕ → PowerSeries ℚ)
    (h : ∀ i, F (i+1) = X * (F i + F (i+2))) :
    F 0 * F 1 = X * (F 0 ^ 2 + F 1 ^ 2) := by
  let Q (n : ℕ) := F n * F (n+1) - X * (F n ^ 2 + F (n+1) ^ 2)
  have hc (n : ℕ) : Q n = Q 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      refine Eq.trans ?_ ih
      dsimp [Q]
      linear_combination (F (n+2) - F n) * h n
  have van (n : ℕ) : ∀ i, n ≤ i → X ^ n ∣ F i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro (_|i) hi
      · omega
      rw [h i, pow_succ']
      exact mul_dvd_mul dvd_rfl (dvd_add (ih _ (by omega)) (ih _ (by omega)))
  apply sub_eq_zero.mp
  change Q 0 = 0
  apply PowerSeries.ext
  intro n
  have a := van (n+1) (n+1) le_rfl
  have b := van (n+1) (n+1+1) (by omega)
  have d : X ^ (n + 1) ∣ Q 0 := by
    rw [← hc (n+1)]
    dsimp [Q]
    rw [sq, sq]
    exact dvd_sub (dvd_mul_of_dvd_left a _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)) _)
  rw [map_zero]
  exact (PowerSeries.X_pow_dvd_iff.mp d) n (by omega)

private lemma line (p : FreeGroup (Fin 1) →* G) (v : G) :
    walks p v = (if 1 = v then 1 else 0) +
      X * (walks p ((p (FreeGroup.of 0))⁻¹ * v) + walks p (p (FreeGroup.of 0) * v)) := by
  conv => lhs; rw [walks_rec]
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]
  simp [letterValue]

private lemma square_identity (A B C : PowerSeries ℚ)
    (h : A = 1 + X * (B + C))
    (hb : A * B = X * (A ^ 2 + B ^ 2))
    (hc : A * C = X * (A ^ 2 + C ^ 2)) :
    (1 - 4 * X ^ 2) * A ^ 2 = 1 := by
  have eq : B = C := by
    linear_combination hb - hc + (C - B) * h
  have ht : A - 2 * X * B = 1 := by
    rw [← eq] at h
    linear_combination h
  calc
    _ = (A - 2 * X * B) ^ 2 := by linear_combination 4 * X * hb
    _ = 1 := by rw [ht, one_pow]

theorem OMA.solution : OMA.R_arxiv_2605_12793_R1.H2 := by
  classical
  intro G inst inf p hp
  refine ⟨isFree p hp, ?_⟩
  let g := p (FreeGroup.of 0)
  have no (n : ℕ) : 1 ≠ g ^ (n + 1) := by
    intro he
    have e : g ^ (0 : ℤ) = g ^ ((n + 1 : ℕ) : ℤ) := by
      rw [zpow_zero, zpow_natCast, he]
    have := powers_injective p hp e
    omega
  have no' (n : ℕ) : 1 ≠ g⁻¹ ^ (n + 1) := by
    rw [inv_pow]
    intro h
    apply no n
    simpa using congrArg Inv.inv h
  have plus := invariant (fun i => walks p (g ^ i)) (by
    intro i
    conv => lhs; rw [line p]
    change (if 1 = g ^ (i+1) then 1 else 0) +
      X * (walks p (g⁻¹ * g ^ (i+1)) + walks p (g * g ^ (i+1))) = _
    rw [if_neg (no i), zero_add, ← pow_succ' g (i+1), pow_succ' g i, inv_mul_cancel_left])
  have minus := invariant (fun i => walks p (g⁻¹ ^ i)) (by
    intro i
    conv => lhs; rw [line p]
    change (if 1 = g⁻¹ ^ (i+1) then 1 else 0) +
      X * (walks p (g⁻¹ * g⁻¹ ^ (i+1)) + walks p (g * g⁻¹ ^ (i+1))) = _
    rw [if_neg (no' i), zero_add, ← pow_succ' g⁻¹ (i+1), pow_succ' g⁻¹ i,
      mul_inv_cancel_left, add_comm (walks p (g⁻¹ ^ (i+1+1)))])
  simp only [pow_zero, pow_one] at plus minus
  rw [← walks_identity]
  refine square_identity _ _ _ ?_ minus plus
  simpa [g] using line p 1

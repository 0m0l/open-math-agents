import OMAStatements.S_mo_321687

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_321687_R1

open OMA.S_mo_321687 Filter Topology MvPolynomial
open scoped Classical

/-- The complex curve case, in stalk form. -/
def H1 : Prop :=
  ∀ (x : Coord 1) (r m : ℕ) (P : Fin r → Free x m),
    (overRelations P).IsWF → Holonomic P

/-- The higher-dimensional case with coordinate-wise scalar relations at each stalk. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Coord n)), 2 ≤ n → IsOpen U →
    ∀ (r m : ℕ) (A : Fin r → Fin m → MvPolynomial (Fin n) (Hol U)),
      (∀ x : U, (overRelations (stalkRows A x)).IsWF) →
      (∀ (x : U) (j : Fin m), ∃ p : Symbols x.val, p ≠ 0 ∧
        Pi.single j p ∈ sInf (overRelations (stalkRows A x))) →
      ∀ x : U, Holonomic (stalkRows A x)

theorem diffCoeff_congr {n : ℕ} {x : Coord n} (i : Fin n)
    {a : LocalHol x} {f : Coord n → ℂ} (ha : Germ.ofFun f = a.val) :
    (diffCoeff i a).val = Germ.ofFun (fun y => fderiv ℂ f y (Pi.single i 1)) := by
  change Germ.ofFun (fun y => fderiv ℂ (Classical.choose a.property) y
    (Pi.single i 1)) = _
  apply Germ.coe_eq.mpr
  have he : Classical.choose a.property =ᶠ[𝓝 x] f :=
    Germ.coe_eq.mp ((Classical.choose_spec a.property).2.trans ha.symm)
  filter_upwards [he.fderiv (𝕜 := ℂ)] with y hy
  rw [hy]

private theorem diffCoeff_zero' {n : ℕ} {x : Coord n} (i : Fin n) :
    diffCoeff i (0 : LocalHol x) = 0 := by
  apply Subtype.ext
  rw [diffCoeff_congr i (f := fun _ : Coord n => 0) rfl]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun y => by simp

private theorem diffCoeff_add' {n : ℕ} {x : Coord n} (i : Fin n) (a b : LocalHol x) :
    diffCoeff i (a + b) = diffCoeff i a + diffCoeff i b := by
  obtain ⟨f, hf, hfa⟩ := a.property
  obtain ⟨g, hg, hgb⟩ := b.property
  have hfg : Germ.ofFun (f + g) = (a + b).val := by
    change Germ.ofFun f + Germ.ofFun g = _
    rw [hfa, hgb]
    rfl
  apply Subtype.ext
  change (diffCoeff i (a + b)).val = (diffCoeff i a).val + (diffCoeff i b).val
  rw [diffCoeff_congr i hfg, diffCoeff_congr i hfa, diffCoeff_congr i hgb]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hy hz
  rw [fderiv_add hy.differentiableAt hz.differentiableAt]
  rfl

private theorem coeff_leftPartial' {n : ℕ} {x : Coord n}
    (i : Fin n) (p : Symbols x) (d : Fin n →₀ ℕ) :
    coeff d (leftPartial i p) = coeff d (X i * p) + diffCoeff i (coeff d p) := by
  rw [leftPartial, coeff_add, coeff_sum]
  congr 1
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, diffCoeff_zero']

private theorem leftPartial_add' {n : ℕ} {x : Coord n}
    (i : Fin n) (p q : Symbols x) : leftPartial i (p + q) = leftPartial i p + leftPartial i q := by
  ext d
  simp only [coeff_add, coeff_leftPartial', mul_add, diffCoeff_add']
  abel

private theorem tail_stable {n : ℕ} {x : Coord n} (a i : Fin n) (t : ℕ) (p : Symbols x)
    (hp : ∀ d : Fin n →₀ ℕ, d a < t → coeff d p = 0) :
    ∀ d : Fin n →₀ ℕ, d a < t → coeff d (leftPartial i p) = 0 := by
  intro d hd
  rw [coeff_leftPartial', hp d hd, diffCoeff_zero', add_zero, coeff_X_mul']
  split_ifs
  · apply hp
    exact lt_of_le_of_lt ((tsub_le_self : d - Finsupp.single i 1 ≤ d) a) hd
  · rfl

private theorem scalar_relation {n r m : ℕ} {x : Coord n} (P : Fin r → Free x m)
    (a : Fin n) (hw : (overRelations P).IsWF) (j : Fin m) :
    ∃ p : Symbols x, p ≠ 0 ∧ Pi.single j p ∈ sInf (overRelations P) := by
  classical
  let R := sInf (overRelations P)
  have hR : R ∈ overRelations P := by
    constructor
    · intro l
      exact Submodule.mem_sInf.mpr fun N hN => hN.1 l
    · intro v hv i
      exact Submodule.mem_sInf.mpr fun N hN => hN.2 v (Submodule.mem_sInf.mp hv N hN) i
  by_contra! hfree
  let T (t : ℕ) : Submodule (LocalHol x) (Free x m) :=
    { carrier := {v | (∀ k, k ≠ j → v k = 0) ∧
                      ∀ d : Fin n →₀ ℕ, d a < t → coeff d (v j) = 0}
      zero_mem' := by simp
      add_mem' := by
        rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
        exact ⟨fun k hk => by simp [hv k hk, hw k hk],
          fun d hd => by simp [coeff_add, hv' d hd, hw' d hd]⟩
      smul_mem' := by
        rintro c v ⟨hv, hv'⟩
        exact ⟨fun k hk => by simp [hv k hk],
          fun d hd => by simp [coeff_smul, hv' d hd]⟩ }
  have hT (t : ℕ) {v : Free x m} (hv : v ∈ T t) (i : Fin n) :
      (fun k => leftPartial i (v k)) ∈ T t := by
    obtain ⟨hv, hv'⟩ := hv
    refine ⟨fun k hk => ?_, tail_stable a i t (v j) hv'⟩
    simp [hv k hk, leftPartial]
  let N (t : ℕ) := R ⊔ T t
  have hN (t : ℕ) : N t ∈ overRelations P := by
    refine ⟨fun l => (show R ≤ N t from le_sup_left) (hR.1 l), ?_⟩
    intro v hv i
    obtain ⟨u, hu, w, hwt, rfl⟩ := Submodule.mem_sup.mp hv
    apply Submodule.mem_sup.mpr
    exact ⟨_, hR.2 u hu i, _, hT t hwt i, funext fun k => (leftPartial_add' i (u k) (w k)).symm⟩
  refine Set.isWF_iff_no_descending_seq.mp hw N ?_ hN
  intro t s ht
  refine lt_of_le_not_ge (sup_le_sup_left (fun v hv => ⟨hv.1, fun d hd => hv.2 d (hd.trans ht)⟩) _) ?_
  intro hts
  let d : Fin n →₀ ℕ := Finsupp.single a t
  let v : Free x m := Pi.single j (monomial d 1)
  have hvt : v ∈ T t := by
    refine ⟨fun k hk => Pi.single_eq_of_ne hk _, fun e he => ?_⟩
    have hne : d ≠ e := by
      intro h
      subst e
      simp [d] at he
    simp [v, coeff_monomial, hne]
  obtain ⟨u, hu, w, hws, heq⟩ := Submodule.mem_sup.mp
    (hts ((show T t ≤ N t from le_sup_right) hvt))
  have huv : u = Pi.single j (u j) := by
    funext k
    by_cases hk : k = j
    · subst k; simp
    · have hh := congrFun heq k
      simpa [v, Pi.single_eq_of_ne hk, hws.1 k hk] using hh
  have huz : u j = 0 := by
    by_contra hne
    exact hfree _ hne (huv ▸ hu)
  have hh := congrArg (fun b : Free x m => coeff d (b j)) heq
  have hds : d a < s := by simpa [d] using ht
  have hone : (1 : LocalHol x) ≠ 0 := by
    intro h
    have hh := congrArg (fun b : LocalHol x => Germ.valueRingHom b.val) h
    exact one_ne_zero hh
  change coeff d (u j + w j) = coeff d (v j) at hh
  exact hone (by simpa only [huz, coeff_add, coeff_zero, hws.2 d hds, add_zero, v,
    Pi.single_eq_same, coeff_monomial, if_pos rfl, ite_true] using hh.symm)

private theorem zero_dim {x : Coord 0} {r m : ℕ} (P : Fin r → Free x m) : Holonomic P := by
  let f : ℂ →+* LocalHol x :=
    { toFun := fun c => ⟨Germ.ofFun (fun _ => c), _, analyticAt_const, rfl⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨g, _, hg⟩ := b.property
    refine ⟨g x, Subtype.ext ?_⟩
    rw [← hg]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun y => congrArg g (Subsingleton.elim x y))
  have hdim : ringKrullDim (LocalHol x) ≤ 0 :=
    (ringKrullDim_le_of_surjective f hf).trans_eq (ringKrullDim_eq_zero_of_field ℂ)
  unfold Holonomic
  refine (ringKrullDim_le_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective).trans ?_
  rw [ringKrullDim_mvPolynomial_of_isEmpty]
  simpa using hdim

theorem main : H1 → H2 → type_of% @OMA.S_mo_321687.main := by
  intro hcurve hhigher n U hU r m A hw
  cases n with
  | zero => exact fun x => zero_dim (stalkRows A x)
  | succ n =>
    cases n with
    | zero => exact fun x => hcurve x.val r m (stalkRows A x) (hw x)
    | succ n =>
      exact hhigher _ U (by omega) hU r m A hw
        (fun x j => scalar_relation (stalkRows A x) 0 (hw x) j)

end OMA.R_mo_321687_R1

import OMAStatements.S_mo_424147

/-!
# Counterexample to extension closure of quasi-free Laurent polynomial modules over ZMod 4 (MO 424147)

Refutes question (b) at `n = 4`, `D = 1` (`R = AddMonoidAlgebra (ZMod 4) (Fin 1 → ℤ)`):
take `M₀ = (Unit → ZMod 4) ⧸ span {const 2}`, let `A = C = R ⊗[ZMod 4] M₀`, and let
`B = (R × R) ⧸ span {(2, t + 1), (0, 2)}` where `t` is the variable `x₁¹`.
Both `A` and `C` are finitely generated and quasi-free, and `0 → A → B → C → 0` is short exact
via `r ⊗ₜ [const 1] ↦ [(0, r)]` and `[(a, b)] ↦ a ⊗ₜ [const 1]`. Yet `B` is not quasi-free: the
generator `e₂ = [(0, 1)]` satisfies `(t + 1) • e₂ ∈ 2 • B`, which in any base change
`R ⊗[ZMod 4] M₀'` forces every Laurent coefficient of `e₂` to lie in `2 • M₀'` (by downward
vanishing and upward induction along the coefficients), hence `e₂ ∈ 2 • B`; evaluating second
coordinates at `x₁ = 1` mod `2` contradicts `1 - 2v = a(t + 1) + 2b`.
-/

open TensorProduct

namespace MO424147

abbrev R := OMA.S_mo_424147.LaurentRing 4 1

abbrev vec (k : ℤ) : Fin 1 → ℤ := fun _ => k

noncomputable def t : R := AddMonoidAlgebra.single (vec 1) 1

noncomputable def p : R := t + 1

abbrev twoSub : Submodule (ZMod 4) (Unit → ZMod 4) :=
  Submodule.span (ZMod 4) {fun _ => (2 : ZMod 4)}

abbrev M₀ := (Unit → ZMod 4) ⧸ twoSub

def mk₀ : (Unit → ZMod 4) →ₗ[ZMod 4] M₀ := twoSub.mkQ

def e₀ : M₀ := mk₀ (fun _ => 1)

lemma two_smul_e₀ : (2 : ZMod 4) • e₀ = 0 := by
  change (2 : ZMod 4) • twoSub.mkQ (fun _ => 1) = 0
  rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (by ext; simp)

lemma eq_smul_e₀ (m : M₀) : ∃ c : ZMod 4, m = c • e₀ := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine ⟨v (), ?_⟩
  have hv : v = v () • (fun _ : Unit => (1 : ZMod 4)) := by
    ext
    simp [smul_eq_mul]
  change mk₀ v = v () • mk₀ (fun _ => 1)
  rw [← LinearMap.map_smul, ← hv]

lemma two_smul_eq_zero_of_mem {v : Unit → ZMod 4} (hv : v ∈ twoSub) :
    (2 : ZMod 4) * v () = 0 := by
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨c, hc⟩ := hv
  have hc0 := congrArg (fun fn => fn ()) hc
  dsimp at hc0
  rw [← hc0]
  fin_cases c <;> decide

lemma zmod4_two_mul_zero_eq_two_mul {a : ZMod 4} (ha : (2 : ZMod 4) * a = 0) :
    ∃ c : ZMod 4, a = (2 : ZMod 4) * c := by
  fin_cases a
  · exact ⟨0, rfl⟩
  · exfalso; revert ha; decide
  · exact ⟨1, rfl⟩
  · exfalso; revert ha; decide

lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R) (v : Fin 1 → ℤ) :
    (∑ i ∈ s, f i).coeff v = ∑ i ∈ s, (f i).coeff v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

noncomputable def half (a : R) : R :=
  ∑ v ∈ a.coeff.support, AddMonoidAlgebra.single v (((a.coeff v).val / 2 : ℕ) : ZMod 4)

lemma half_coeff (a : R) (u : Fin 1 → ℤ) :
    (half a).coeff u = (((a.coeff u).val / 2 : ℕ) : ZMod 4) := by
  dsimp [half]
  rw [coeff_finset_sum]
  have hterm : ∀ v ∈ a.coeff.support,
      (AddMonoidAlgebra.single v (((a.coeff v).val / 2 : ℕ) : ZMod 4)).coeff u =
        if v = u then (((a.coeff v).val / 2 : ℕ) : ZMod 4) else 0 := by
    intro v _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h]
    decide

lemma two_mul_half_of_two_mul_eq_zero {a : R} (ha : (2 : R) * a = 0) : (2 : R) * half a = a := by
  rw [two_mul] at ha ⊢
  ext v
  have hv : a.coeff v + a.coeff v = 0 := by
    have h0 := congrArg (fun f : R => f.coeff v) ha
    simpa [AddMonoidAlgebra.coeff_add] using h0
  have hv' : (2 : ZMod 4) * a.coeff v = 0 := by rw [two_mul]; exact hv
  obtain ⟨c, hc⟩ := zmod4_two_mul_zero_eq_two_mul hv'
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, half_coeff, hc]
  fin_cases c <;> decide

lemma vec_surj (v : Fin 1 → ℤ) : vec (v 0) = v := by
  ext i
  fin_cases i
  rfl

lemma vec_add (j k : ℤ) : vec j + vec k = vec (j + k) := by
  ext i
  rfl

noncomputable def BRel : Submodule R (R × R) :=
  Submodule.span R {((2 : R), p), ((0 : R), (2 : R))}

abbrev BMod := (R × R) ⧸ BRel

lemma smul_BRel_mkQ (c : ZMod 4) (x : R × R) : c • BRel.mkQ x = BRel.mkQ (c • x) :=
  ((BRel.mkQ.restrictScalars (ZMod 4)).map_smul c x).symm

lemma two_smul_mkQ_snd (r : R) : (2 : ZMod 4) • Submodule.Quotient.mk (p := BRel) (0, r) = 0 := by
  rw [two_smul]
  change BRel.mkQ (0, r) + BRel.mkQ (0, r) = 0
  rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h1 : ((0 : R), r) + ((0 : R), r) = r • ((0 : R), (2 : R)) := by
    refine Prod.ext (by simp) ?_
    change r + r = r * 2
    rw [mul_two]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

noncomputable def fPair (r : R) : M₀ →ₗ[ZMod 4] BMod :=
  twoSub.liftQ
    { toFun := fun v : Unit → ZMod 4 => v () • Submodule.Quotient.mk (p := BRel) (0, r)
      map_add' := fun v₁ v₂ => add_smul _ _ _
      map_smul' := fun c v => mul_smul _ _ _ }
    (fun v hv => by
      rw [LinearMap.mem_ker]
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨k, hk⟩ := hv
      have hk0 := congrArg (fun fn => fn ()) hk
      dsimp at hk0 ⊢
      change v () • Submodule.Quotient.mk (p := BRel) (0, r) = 0
      rw [show v () = k * 2 from hk0.symm, mul_smul, two_smul_mkQ_snd, smul_zero])

noncomputable def fZMod4 : (R ⊗[ZMod 4] M₀) →ₗ[ZMod 4] BMod :=
  TensorProduct.lift
    { toFun := fPair
      map_add' := fun r₁ r₂ => by
        refine LinearMap.ext fun m => ?_
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        change v () • BRel.mkQ (0, r₁ + r₂) = v () • BRel.mkQ (0, r₁) + v () • BRel.mkQ (0, r₂)
        have hadd : BRel.mkQ (0, r₁ + r₂) = BRel.mkQ (0, r₁) + BRel.mkQ (0, r₂) := by
          rw [← map_add]; rfl
        rw [hadd, smul_add]
      map_smul' := fun c r => by
        refine LinearMap.ext fun m => ?_
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        change v () • BRel.mkQ (0, c • r) = c • (v () • BRel.mkQ (0, r))
        have hsm : BRel.mkQ (0, c • r) = c • BRel.mkQ (0, r) := by
          rw [smul_BRel_mkQ]
          exact congrArg BRel.mkQ (Prod.ext (by simp) rfl)
        rw [hsm, smul_comm] }

noncomputable def f : (R ⊗[ZMod 4] M₀) →ₗ[R] BMod :=
  { toFun := fZMod4
    map_add' := fZMod4.map_add'
    map_smul' := fun s x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        change v () • BRel.mkQ (0, s * r) = s • (v () • BRel.mkQ (0, r))
        have h1 : BRel.mkQ (0, s * r) = s • BRel.mkQ (0, r) := by
          rw [← BRel.mkQ.map_smul]
          exact congrArg BRel.mkQ (Prod.ext (by simp) rfl)
        rw [h1, smul_comm]
      | add x y hx hy => simp [map_add, hx, hy, smul_add] }

lemma f_tmul_e₀ (r : R) : f (r ⊗ₜ[ZMod 4] e₀) = Submodule.Quotient.mk (p := BRel) (0, r) := by
  change (1 : ZMod 4) • Submodule.Quotient.mk (p := BRel) (0, r) =
    Submodule.Quotient.mk (p := BRel) (0, r)
  exact one_smul _ _

noncomputable def g : BMod →ₗ[R] (R ⊗[ZMod 4] M₀) :=
  BRel.liftQ
    { toFun := fun ab : R × R => ab.1 ⊗ₜ[ZMod 4] e₀
      map_add' := fun x y => by simp [TensorProduct.add_tmul]
      map_smul' := fun s x => by simp [TensorProduct.smul_tmul'] }
    (fun v hv => by
      rw [LinearMap.mem_ker]
      change v ∈ BRel at hv
      rw [BRel, Submodule.mem_span_pair] at hv
      obtain ⟨a, b, rfl⟩ := hv
      change (a * 2 + b * 0) ⊗ₜ[ZMod 4] e₀ = 0
      rw [mul_zero, add_zero]
      have h2 : (2 : R) ⊗ₜ[ZMod 4] e₀ = 0 := by
        have hsum : (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        rw [hsum, TensorProduct.add_tmul]
        have he2 : e₀ + e₀ = 0 := by rw [← two_smul (ZMod 4) e₀]; exact two_smul_e₀
        rw [← TensorProduct.tmul_add, he2, TensorProduct.tmul_zero]
      have ha2 : (a * 2) ⊗ₜ[ZMod 4] e₀ = a • ((2 : R) ⊗ₜ[ZMod 4] e₀) :=
        (TensorProduct.smul_tmul' a (2 : R) e₀).symm
      rw [ha2, h2, smul_zero])

lemma g_mkQ (a b : R) : g (Submodule.Quotient.mk (p := BRel) (a, b)) = a ⊗ₜ[ZMod 4] e₀ := rfl

lemma span_e₀_eq_top :
    Submodule.span R ({((1 : R) ⊗ₜ[ZMod 4] e₀)} : Set (R ⊗[ZMod 4] M₀)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul r m =>
    obtain ⟨c, rfl⟩ := eq_smul_e₀ m
    rw [← TensorProduct.smul_tmul, Submodule.mem_span_singleton]
    exact ⟨c • r, (TensorProduct.smul_tmul' (c • r) (1 : R) e₀).trans (by simp)⟩
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)

lemma finite_A : Module.Finite R (R ⊗[ZMod 4] M₀) :=
  ⟨⟨{((1 : R) ⊗ₜ[ZMod 4] e₀)}, by simpa using span_e₀_eq_top⟩⟩

lemma eq_tmul_e₀ (x : R ⊗[ZMod 4] M₀) : ∃ r : R, x = r ⊗ₜ[ZMod 4] e₀ := by
  have hx : x ∈ Submodule.span R ({((1 : R) ⊗ₜ[ZMod 4] e₀)} : Set (R ⊗[ZMod 4] M₀)) := by
    rw [span_e₀_eq_top]; trivial
  rw [Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  exact ⟨r, (TensorProduct.smul_tmul' r (1 : R) e₀).trans (by simp)⟩

noncomputable def coeffM₀ (v : Fin 1 → ℤ) : (R ⊗[ZMod 4] M₀) →ₗ[ZMod 4] M₀ :=
  TensorProduct.lift
    { toFun := fun r : R =>
        { toFun := fun m => r.coeff v • m
          map_add' := fun m₁ m₂ => smul_add _ _ _
          map_smul' := fun c m => smul_comm _ _ _ }
      map_add' := fun r₁ r₂ => LinearMap.ext fun m => by
        change (r₁ + r₂).coeff v • m = r₁.coeff v • m + r₂.coeff v • m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
      map_smul' := fun c r => LinearMap.ext fun m => by
        change (c • r).coeff v • m = c • (r.coeff v • m)
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }

lemma exists_two_mul_of_tmul_e₀_eq_zero {r : R} (hr : r ⊗ₜ[ZMod 4] e₀ = 0) :
    ∃ u : R, r = 2 * u := by
  refine ⟨half r, (two_mul_half_of_two_mul_eq_zero ?_).symm⟩
  ext v
  have hv := congrArg (coeffM₀ v) hr
  have hv' : twoSub.mkQ (r.coeff v • (fun _ : Unit => (1 : ZMod 4))) = 0 := by
    rw [LinearMap.map_smul]
    exact hv
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv'
  have h2 := two_smul_eq_zero_of_mem hv'
  change (2 * r).coeff v = (0 : R).coeff v
  rw [two_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← two_mul,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  simpa using h2

lemma f_inj : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨r, rfl⟩ := eq_tmul_e₀ x
  rw [f_tmul_e₀, Submodule.Quotient.mk_eq_zero, BRel, Submodule.mem_span_pair] at hx
  obtain ⟨a, b, hab⟩ := hx
  have ha2 : a * 2 = 0 := by
    have := congrArg Prod.fst hab
    simpa [smul_eq_mul] using this
  have har : a * p + b * 2 = r := by
    have := congrArg Prod.snd hab
    simpa [smul_eq_mul] using this
  have h2a : (2 : R) * a = 0 := by rw [mul_comm]; exact ha2
  have ha' := two_mul_half_of_two_mul_eq_zero h2a
  have hr : r = 2 * (half a * p + b) := by
    calc r = a * p + b * 2 := har.symm
      _ = (2 * half a) * p + 2 * b := by rw [ha', mul_comm b 2]
      _ = 2 * (half a * p + b) := by ring
  rw [hr, two_mul, TensorProduct.add_tmul, ← TensorProduct.tmul_add]
  have he2 : e₀ + e₀ = 0 := by rw [← two_smul (ZMod 4) e₀]; exact two_smul_e₀
  rw [he2, TensorProduct.tmul_zero]

lemma g_surj : Function.Surjective g := by
  intro y
  obtain ⟨r, rfl⟩ := eq_tmul_e₀ y
  exact ⟨Submodule.Quotient.mk (p := BRel) (r, 0), g_mkQ r 0⟩

lemma range_f_eq_ker_g : LinearMap.range f = LinearMap.ker g := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := eq_tmul_e₀ x
    rw [f_tmul_e₀, g_mkQ, TensorProduct.zero_tmul]
  · intro hy
    obtain ⟨⟨a, b⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [g_mkQ] at hy
    obtain ⟨u, rfl⟩ := exists_two_mul_of_tmul_e₀_eq_zero hy
    refine ⟨(b - u * p) ⊗ₜ[ZMod 4] e₀, ?_⟩
    rw [f_tmul_e₀, Submodule.Quotient.eq]
    have hdiff : ((0 : R), b - u * p) - (2 * u, b) = (-u) • ((2 : R), p) :=
      Prod.ext (by change (0 : R) - 2 * u = -u * 2; ring)
        (by change (b - u * p) - b = -u * p; ring)
    rw [hdiff]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

noncomputable def pi {M₀' : Type} [AddCommGroup M₀'] [Module (ZMod 4) M₀'] (k : ℤ) :
    (R ⊗[ZMod 4] M₀') →ₗ[ZMod 4] M₀' :=
  TensorProduct.lift
    { toFun := fun r : R =>
        { toFun := fun m => r.coeff (vec k) • m
          map_add' := fun m₁ m₂ => smul_add _ _ _
          map_smul' := fun c m => smul_comm _ _ _ }
      map_add' := fun r₁ r₂ => LinearMap.ext fun m => by
        change (r₁ + r₂).coeff (vec k) • m = r₁.coeff (vec k) • m + r₂.coeff (vec k) • m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
      map_smul' := fun c r => LinearMap.ext fun m => by
        change (c • r).coeff (vec k) • m = c • (r.coeff (vec k) • m)
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }

lemma t_mul_apply (r : R) (k : ℤ) : (t * r).coeff (vec (k + 1)) = r.coeff (vec k) := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single v c =>
    dsimp [t]
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hvk : v = vec k
    · subst hvk
      simp [vec_add, add_comm]
    · have h1 : vec 1 + v ≠ vec (k + 1) := by
        intro heq
        apply hvk
        have h0 := congrArg (fun fn => fn 0) heq
        dsimp [vec] at h0
        ext i; fin_cases i
        dsimp [vec]; omega
      simp [h1, hvk]

lemma pi_t_smul {M₀' : Type} [AddCommGroup M₀'] [Module (ZMod 4) M₀']
    (x : R ⊗[ZMod 4] M₀') (k : ℤ) : pi (k + 1) (t • x) = pi k x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m =>
    change (t * r).coeff (vec (k + 1)) • m = r.coeff (vec k) • m
    rw [t_mul_apply]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

lemma pi_p_smul {M₀' : Type} [AddCommGroup M₀'] [Module (ZMod 4) M₀']
    (x : R ⊗[ZMod 4] M₀') (k : ℤ) : pi (k + 1) (p • x) = pi k x + pi (k + 1) x := by
  have hp : p • x = t • x + x := by rw [p, add_smul, one_smul]
  rw [hp, map_add, pi_t_smul]

lemma pi_vanish_below {M₀' : Type} [AddCommGroup M₀'] [Module (ZMod 4) M₀']
    (x : R ⊗[ZMod 4] M₀') : ∃ K : ℤ, ∀ k : ℤ, k ≤ K → pi k x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ => map_zero _⟩
  | tmul r m =>
    let S : Finset ℤ := r.coeff.support.image (fun v => v 0)
    by_cases hS : S.Nonempty
    · refine ⟨S.min' hS - 1, fun k hk => ?_⟩
      change r.coeff (vec k) • m = 0
      have hkS : k ∉ S := by
        intro hmem
        have := Finset.min'_le S k hmem
        omega
      have hnsupp : vec k ∉ r.coeff.support := by
        intro hmem
        apply hkS
        exact Finset.mem_image.mpr ⟨vec k, hmem, rfl⟩
      rw [Finsupp.notMem_support_iff.mp hnsupp, zero_smul]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, fun k _ => ?_⟩
      change r.coeff (vec k) • m = 0
      have hnsupp : vec k ∉ r.coeff.support := by
        intro hmem
        have hmemS : k ∈ S := Finset.mem_image.mpr ⟨vec k, hmem, rfl⟩
        rw [hS] at hmemS
        exact Finset.notMem_empty _ hmemS
      rw [Finsupp.notMem_support_iff.mp hnsupp, zero_smul]
  | add x y hx hy =>
    obtain ⟨Kx, hKx⟩ := hx
    obtain ⟨Ky, hKy⟩ := hy
    exact ⟨min Kx Ky, fun k hk => by
      rw [map_add, hKx k (le_trans hk (min_le_left _ _)),
        hKy k (le_trans hk (min_le_right _ _)), add_zero]⟩

lemma addMonoidAlgebra_sum_single (r : R) :
    ∑ v ∈ r.coeff.support, AddMonoidAlgebra.single v (r.coeff v) = r := by
  ext u
  rw [coeff_finset_sum]
  have hterm : ∀ v ∈ r.coeff.support,
      (AddMonoidAlgebra.single v (r.coeff v)).coeff u = if v = u then r.coeff v else 0 := by
    intro v _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

lemma exists_finset_reconstruct {M₀' : Type} [AddCommGroup M₀'] [Module (ZMod 4) M₀']
    (x : R ⊗[ZMod 4] M₀') :
    ∃ S : Finset ℤ, (∀ k ∉ S, pi k x = 0) ∧
      x = ∑ k ∈ S, AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] pi k x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ => map_zero _, by simp⟩
  | tmul r m =>
    let S : Finset ℤ := r.coeff.support.image (fun v => v 0)
    refine ⟨S, fun k hk => ?_, ?_⟩
    · change r.coeff (vec k) • m = 0
      have hnsupp : vec k ∉ r.coeff.support := by
        intro hmem
        exact hk (Finset.mem_image.mpr ⟨vec k, hmem, rfl⟩)
      rw [Finsupp.notMem_support_iff.mp hnsupp, zero_smul]
    · have hsum : ∑ k ∈ S, AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4]
          (r.coeff (vec k) • m) =
          (∑ k ∈ S, AddMonoidAlgebra.single (vec k) (r.coeff (vec k))) ⊗ₜ[ZMod 4] m := by
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      change r ⊗ₜ[ZMod 4] m = ∑ k ∈ S,
        AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] (r.coeff (vec k) • m)
      rw [hsum]
      congr 1
      have hbij : ∑ k ∈ S, AddMonoidAlgebra.single (vec k) (r.coeff (vec k)) =
          ∑ v ∈ r.coeff.support, AddMonoidAlgebra.single v (r.coeff v) := by
        refine (Finset.sum_image (fun v₁ _ v₂ _ h => ?_)).trans ?_
        · have hv := congrArg vec h
          simpa [vec_surj] using hv
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [vec_surj]
      rw [hbij, addMonoidAlgebra_sum_single]
  | add x y hx hy =>
    obtain ⟨Sx, hSx0, hSx⟩ := hx
    obtain ⟨Sy, hSy0, hSy⟩ := hy
    refine ⟨Sx ∪ Sy, fun k hk => ?_, ?_⟩
    · rw [map_add, hSx0 k (fun h => hk (Finset.mem_union_left _ h)),
        hSy0 k (fun h => hk (Finset.mem_union_right _ h)), add_zero]
    · have hadd : ∑ k ∈ Sx ∪ Sy,
          AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] pi k (x + y) =
          (∑ k ∈ Sx ∪ Sy, AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] pi k x) +
          (∑ k ∈ Sx ∪ Sy, AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] pi k y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_add, TensorProduct.tmul_add]
      rw [hadd]
      have hx' : ∑ k ∈ Sx ∪ Sy, AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] pi k x = x := by
        rw [← Finset.sum_subset Finset.subset_union_left fun k _ hk => by
          rw [hSx0 k hk, TensorProduct.tmul_zero]]
        exact hSx.symm
      have hy' : ∑ k ∈ Sx ∪ Sy, AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] pi k y = y := by
        rw [← Finset.sum_subset Finset.subset_union_right fun k _ hk => by
          rw [hSy0 k hk, TensorProduct.tmul_zero]]
        exact hSy.symm
      rw [hx', hy']

noncomputable def aug (r : R) : ZMod 2 :=
  ∑ v ∈ r.coeff.support, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (r.coeff v)

lemma aug_eq_sum_subset (r : R) {S : Finset (Fin 1 → ℤ)} (hS : r.coeff.support ⊆ S) :
    aug r = ∑ v ∈ S, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (r.coeff v) := by
  dsimp [aug]
  refine Finset.sum_subset hS fun v _ hv => ?_
  rw [Finsupp.notMem_support_iff.mp hv]; rfl

lemma aug_add (r₁ r₂ : R) : aug (r₁ + r₂) = aug r₁ + aug r₂ := by
  let S := r₁.coeff.support ∪ r₂.coeff.support ∪ (r₁ + r₂).coeff.support
  have h12 : aug (r₁ + r₂) = ∑ v ∈ S, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ((r₁ + r₂).coeff v) :=
    aug_eq_sum_subset _ Finset.subset_union_right
  have h1 : aug r₁ = ∑ v ∈ S, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (r₁.coeff v) :=
    aug_eq_sum_subset _ (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have h2 : aug r₂ = ∑ v ∈ S, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (r₂.coeff v) :=
    aug_eq_sum_subset _ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  rw [h12, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

lemma aug_two_mul (r : R) : aug ((2 : R) * r) = 0 := by
  rw [two_mul, aug_add]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

lemma aug_mul_two (r : R) : aug (r * (2 : R)) = 0 := by
  rw [mul_comm]; exact aug_two_mul r

lemma aug_t_mul (r : R) : aug (r * t) = aug r := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp [aug]
  | add x y hx hy => rw [add_mul, aug_add, aug_add, hx, hy]
  | single v c =>
    dsimp [t]
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have hL : aug (AddMonoidAlgebra.single (v + vec 1) c) =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c := by
      have hsub : (AddMonoidAlgebra.single (v + vec 1) c).coeff.support ⊆ {v + vec 1} := by
        rw [AddMonoidAlgebra.coeff_single]
        exact Finsupp.support_single_subset
      rw [aug_eq_sum_subset _ hsub, Finset.sum_singleton, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
    have hR : aug (AddMonoidAlgebra.single v c) =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c := by
      have hsub : (AddMonoidAlgebra.single v c).coeff.support ⊆ {v} := by
        rw [AddMonoidAlgebra.coeff_single]
        exact Finsupp.support_single_subset
      rw [aug_eq_sum_subset _ hsub, Finset.sum_singleton, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
    rw [hL, hR]

lemma aug_mul_p (r : R) : aug (r * p) = 0 := by
  rw [p, mul_add, mul_one, aug_add, aug_t_mul]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

lemma aug_one : aug (1 : R) = 1 := by
  have h1 : (1 : R) = AddMonoidAlgebra.single 0 1 := rfl
  have hsub : (1 : R).coeff.support ⊆ {0} := by
    rw [h1, AddMonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset
  rw [aug_eq_sum_subset _ hsub, Finset.sum_singleton, h1, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]
  decide

lemma not_quasiFree_B : ¬ OMA.S_mo_424147.QuasiFree 4 1 BMod := by
  rintro ⟨M₀', _, _, ⟨φ⟩⟩
  let e₂ : BMod := Submodule.Quotient.mk (p := BRel) (0, 1)
  have hp_mem : p • e₂ = Submodule.Quotient.mk (p := BRel) (-1, 0) +
      Submodule.Quotient.mk (p := BRel) (-1, 0) := by
    dsimp [e₂]
    change BRel.mkQ (p • (0, 1)) = BRel.mkQ (-1, 0) + BRel.mkQ (-1, 0)
    rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : p • ((0 : R), (1 : R)) - ((-1, 0) + (-1, 0)) = (1 : R) • ((2 : R), p) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_add, smul_eq_mul, one_mul]
        rw [← two_mul]
        ring
      · simp [smul_eq_mul]
    rw [hdiff]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  let z : R ⊗[ZMod 4] M₀' := φ e₂
  let w : R ⊗[ZMod 4] M₀' := φ (Submodule.Quotient.mk (p := BRel) (-1, 0))
  have hpz : p • z = w + w := by
    dsimp [z, w]
    rw [← φ.map_smul, hp_mem, map_add]
  obtain ⟨K, hK⟩ := pi_vanish_below z
  have hpi_step : ∀ k : ℤ, pi k z + pi (k + 1) z = pi (k + 1) w + pi (k + 1) w := by
    intro k
    rw [← pi_p_smul, hpz, map_add]
  have hnat : ∀ n : ℕ, ∃ y : M₀', pi (K + n) z = y + y := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [Nat.cast_zero, add_zero]
      exact hK K (le_refl K)
    | succ n ih =>
      obtain ⟨y₁, hy₁⟩ := ih
      have hstep := hpi_step (K + n)
      rw [show (K + ↑n + 1 : ℤ) = K + ↑(n + 1) by push_cast; ring, hy₁] at hstep
      refine ⟨pi (K + ↑(n + 1)) w - y₁, ?_⟩
      have hsub : (pi (K + ↑(n + 1)) w - y₁) + (pi (K + ↑(n + 1)) w - y₁) =
          (pi (K + ↑(n + 1)) w + pi (K + ↑(n + 1)) w) - (y₁ + y₁) := by abel
      rw [hsub, eq_sub_iff_add_eq, add_comm]
      exact hstep
  have hall : ∀ k : ℤ, ∃ y : M₀', pi k z = y + y := by
    intro k
    by_cases hk : k ≤ K
    · exact ⟨0, by rw [hK k hk, add_zero]⟩
    · have hpos : K + ↑(k - K).toNat = k := by omega
      rw [← hpos]
      exact hnat (k - K).toNat
  obtain ⟨S, _, hS⟩ := exists_finset_reconstruct z
  choose ys hys using hall
  let s₀ : R ⊗[ZMod 4] M₀' :=
    ∑ k ∈ S, AddMonoidAlgebra.single (vec k) (1 : ZMod 4) ⊗ₜ[ZMod 4] ys k
  have hz2 : z = s₀ + s₀ := by
    rw [hS]
    dsimp [s₀]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← TensorProduct.tmul_add, hys k]
  let u₀ : BMod := φ.symm s₀
  have he2_2 : e₂ = u₀ + u₀ := by
    have h1 := congrArg φ.symm hz2
    dsimp [z, u₀] at h1 ⊢
    rw [φ.symm_apply_apply, map_add] at h1
    exact h1
  obtain ⟨⟨u, v⟩, huv⟩ := Submodule.Quotient.mk_surjective _ u₀
  rw [← huv] at he2_2
  dsimp [e₂] at he2_2
  change BRel.mkQ (0, 1) = BRel.mkQ (u, v) + BRel.mkQ (u, v) at he2_2
  rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, BRel, Submodule.mem_span_pair] at he2_2
  obtain ⟨a, b, hab⟩ := he2_2
  have hsnd := congrArg Prod.snd hab
  dsimp at hsnd
  have heq : (1 : R) = a * p + b * 2 + (v + v) := by
    calc (1 : R) = (1 - (v + v)) + (v + v) := by ring
      _ = (a * p + b * 2) + (v + v) := by rw [← hsnd]
  have haug := congrArg aug heq
  have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [aug_one, aug_add, aug_add, aug_add, aug_mul_p, aug_mul_two, h2z (aug v),
    zero_add, zero_add] at haug
  exact one_ne_zero haug

end MO424147

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424147.main) := by
  intro hmain
  have hqA : OMA.S_mo_424147.QuasiFree 4 1 (MO424147.R ⊗[ZMod 4] MO424147.M₀) :=
    ⟨MO424147.M₀, inferInstance, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  have : Module.Finite MO424147.R (MO424147.R ⊗[ZMod 4] MO424147.M₀) := MO424147.finite_A
  have hiff := hmain 4 1 (by decide)
    (MO424147.R ⊗[ZMod 4] MO424147.M₀) MO424147.BMod (MO424147.R ⊗[ZMod 4] MO424147.M₀)
    MO424147.f MO424147.g MO424147.f_inj MO424147.g_surj MO424147.range_f_eq_ker_g hqA
  exact MO424147.not_quasiFree_B (hiff.mp hqA)

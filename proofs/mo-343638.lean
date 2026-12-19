import OMAStatements.S_mo_343638

-- Problem: Regular rings and finite flat modules (MathOverflow 343638)
-- Upstream: statements/mo-343638.lean (declaration OMA.S_mo_343638.main)
-- Proof: Matsumura Theorem 23.7(i) via elementary finite free resolutions (Serre/Kaplansky).

open IsLocalRing
open scoped TensorProduct

namespace MO343638Proof

/-- `M` admits a finite free resolution of length at most `d` over `R`. -/
def HasFFR (R : Type) [CommRing R] : ∀ (M : Type) [AddCommGroup M] [Module R M], ℕ → Prop
  | M, _, _, 0 => ∃ n : ℕ, Nonempty ((Fin n → R) ≃ₗ[R] M)
  | M, _, _, d + 1 =>
      ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M),
        Function.Surjective f ∧ HasFFR R (LinearMap.ker f) d

lemma hasFFR_zero_of_subsingleton {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [Subsingleton M] : HasFFR R M 0 := by
  refine ⟨0, ⟨?_⟩⟩
  exact
    { toFun := fun _ => 0
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      invFun := fun _ => Fin.elim0
      left_inv := fun x => by ext i; exact i.elim0
      right_inv := fun y => Subsingleton.elim _ _ }

lemma HasFFR.of_equiv {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : ∀ {d : ℕ}, HasFFR R M d → HasFFR R N d
  | 0, ⟨n, ⟨φ⟩⟩ => ⟨n, ⟨φ.trans e⟩⟩
  | d + 1, ⟨n, f, hf, hker⟩ => by
      refine ⟨n, e.toLinearMap.comp f, e.surjective.comp hf, ?_⟩
      have hkeq : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
        ext x; simp
      exact hker.of_equiv (LinearEquiv.ofEq _ _ hkeq.symm)

lemma HasFFR.mono {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ {d : ℕ}, HasFFR R M d → HasFFR R M (d + 1)
  | 0, ⟨n, ⟨e⟩⟩ => by
      refine ⟨n, e.toLinearMap, e.surjective, ?_⟩
      have : Subsingleton (LinearMap.ker e.toLinearMap) := by
        constructor
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        apply Subtype.ext
        change x = y
        have h1 : x = 0 := e.injective (by simpa using hx)
        have h2 : y = 0 := e.injective (by simpa using hy)
        rw [h1, h2]
      exact hasFFR_zero_of_subsingleton
  | _ + 1, ⟨n, f, hf, hk⟩ => ⟨n, f, hf, hk.mono⟩

lemma HasFFR.mono_le {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : HasFFR R M d₁) : HasFFR R M d₂ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.mono

lemma HasFFR.finite {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ {d : ℕ}, HasFFR R M d → Module.Finite R M
  | 0, ⟨_, ⟨e⟩⟩ => Module.Finite.equiv e
  | _ + 1, ⟨_, f, hf, _⟩ => Module.Finite.of_surjective f hf

noncomputable def finAddEquiv (R : Type) [CommRing R] (m n : ℕ) :
    (Fin (m + n) → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) :=
  (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R)

lemma HasFFR.prod {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    ∀ {d : ℕ}, HasFFR R M d → HasFFR R N d → HasFFR R (M × N) d
  | 0, ⟨m, ⟨em⟩⟩, ⟨n, ⟨en⟩⟩ =>
      ⟨m + n, ⟨(finAddEquiv R m n).trans (em.prodCongr en)⟩⟩
  | d + 1, ⟨m, fm, hfm, hkm⟩, ⟨n, fn, hfn, hkn⟩ => by
      let f : (Fin (m + n) → R) →ₗ[R] M × N :=
        (fm.prodMap fn).comp (finAddEquiv R m n).toLinearMap
      have hf : Function.Surjective f :=
        (hfm.prodMap hfn).comp (finAddEquiv R m n).surjective
      refine ⟨m + n, f, hf, ?_⟩
      let eker : (LinearMap.ker fm × LinearMap.ker fn) ≃ₗ[R] LinearMap.ker f :=
        { toFun := fun p =>
            ⟨(finAddEquiv R m n).symm (p.1.1, p.2.1), by
              simp [f, LinearMap.mem_ker, p.1.2, p.2.2]⟩
          map_add' := fun p q => by
            apply Subtype.ext
            exact (finAddEquiv R m n).symm.map_add (p.1.1, p.2.1) (q.1.1, q.2.1)
          map_smul' := fun r p => by
            apply Subtype.ext
            exact (finAddEquiv R m n).symm.map_smul r (p.1.1, p.2.1)
          invFun := fun q =>
            let xy := finAddEquiv R m n q.1
            have hq : fm xy.1 = 0 ∧ fn xy.2 = 0 := by
              have h0 : (fm.prodMap fn) xy = 0 := q.2
              exact Prod.ext_iff.mp h0
            (⟨xy.1, hq.1⟩, ⟨xy.2, hq.2⟩)
          left_inv := fun p => by ext <;> simp
          right_inv := fun q => by apply Subtype.ext; simp }
      exact (hkm.prod hkn).of_equiv eker

/-- Every finitely generated module over a ring has a surjection from `Fin n → R`. -/
lemma exists_surj_fin {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, Fintype.linearCombination R (fun i : Fin s.card => (e i : M)), ?_⟩
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  rw [← hs]
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact (e i).2)
  · apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span ⟨e.symm ⟨x, hx⟩, by simp⟩

lemma linearCombination_single_one {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {k : ℕ} (g : Fin k → M) (j : Fin k) :
    Fintype.linearCombination R g (Pi.single j (1 : R)) = g j := by
  rw [Fintype.linearCombination_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Over a local ring, a finitely generated module admits a minimal generating surjection
whose kernel lies in `maximalIdeal R` coordinatewise. -/
lemma exists_minimal_surj {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M),
      Function.Surjective f ∧
      ∀ x ∈ LinearMap.ker f, ∀ i : Fin n, x i ∈ maximalIdeal R := by
  classical
  have hex : ∃ n : ℕ, ∃ f : (Fin n → R) →ₗ[R] M, Function.Surjective f := by
    obtain ⟨n, f, hf⟩ := exists_surj_fin (R := R) (M := M)
    exact ⟨n, f, hf⟩
  let n := Nat.find hex
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  refine ⟨n, f, hf, ?_⟩
  intro x hx i
  by_contra hnot
  have hu : IsUnit (x i) := (notMem_maximalIdeal.mp hnot)
  obtain ⟨u, hu_eq⟩ := hu
  -- n must be ≥ 1 since i : Fin n exists
  cases hn : n with
  | zero => exact Fin.elim0 (hn ▸ i)
  | succ m =>
      let eqFin : Fin (m + 1) ≃ Fin n := finCongr hn.symm
      let i' : Fin (m + 1) := eqFin.symm i
      let x' : Fin (m + 1) → R := fun j => x (eqFin j)
      let f' : (Fin (m + 1) → R) →ₗ[R] M :=
        f.comp (LinearEquiv.funCongrLeft R R eqFin.symm).toLinearMap
      have hf' : Function.Surjective f' :=
        hf.comp (LinearEquiv.funCongrLeft R R eqFin.symm).surjective
      have hx' : f' x' = 0 := by
        have h1 : (LinearEquiv.funCongrLeft R R eqFin.symm) x' = x := by
          ext j; simp [x']
        simpa [f', h1] using hx
      have hxi' : x' i' = (u : R) := by
        change x (eqFin (eqFin.symm i)) = (u : R)
        rw [Equiv.apply_symm_apply]
        exact hu_eq.symm
      let g : (Fin m → R) →ₗ[R] M :=
        Fintype.linearCombination R (fun k : Fin m => f' (Pi.single (i'.succAbove k) 1))
      have hdecomp_fn : ∀ w : Fin (m + 1) → R,
          w = w i' • Pi.single i' 1 +
            ∑ k : Fin m, w (i'.succAbove k) • Pi.single (i'.succAbove k) 1 := by
        intro w
        ext j
        rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
        by_cases hj : j = i'
        · subst hj
          have hsum0 : (∑ k : Fin m, (w (i'.succAbove k) • Pi.single (i'.succAbove k) (1 : R)) i') = 0 := by
            refine Finset.sum_eq_zero (fun k _ => ?_)
            have hne : i' ≠ i'.succAbove k := (Fin.succAbove_ne i' k).symm
            rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
          rw [hsum0, add_zero, Pi.single_eq_same, smul_eq_mul, mul_one]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [Pi.single_eq_of_ne hj, smul_zero, zero_add]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk
            have hne : i'.succAbove k ≠ i'.succAbove b :=
              fun h => hbk (Fin.succAbove_right_injective h).symm
            simp [Pi.single_eq_of_ne hne]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hspan_i : ∃ v : Fin m → R, g v = f' (Pi.single i' 1) := by
        refine ⟨fun k => - ((u⁻¹ : Rˣ) : R) * x' (i'.succAbove k), ?_⟩
        have hsum0 : x' i' • f' (Pi.single i' 1) +
            ∑ k : Fin m, x' (i'.succAbove k) • f' (Pi.single (i'.succAbove k) 1) = 0 := by
          have := congrArg f' (hdecomp_fn x')
          rw [hx', map_add, map_smul, map_sum] at this
          simpa [map_smul] using this.symm
        rw [Fintype.linearCombination_apply]
        have h1 : f' (Pi.single i' 1) =
            ((u⁻¹ : Rˣ) : R) • (x' i' • f' (Pi.single i' 1)) := by
          rw [hxi', smul_smul, Units.inv_mul, one_smul]
        rw [h1]
        have h2 : x' i' • f' (Pi.single i' 1) =
            - ∑ k : Fin m, x' (i'.succAbove k) • f' (Pi.single (i'.succAbove k) 1) :=
          eq_neg_of_add_eq_zero_left hsum0
        rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        congr 1; ext k
        rw [neg_mul, neg_smul, smul_smul]
      have hg_surj : Function.Surjective g := by
        intro y
        obtain ⟨w, rfl⟩ := hf' y
        obtain ⟨v0, hv0⟩ := hspan_i
        refine ⟨fun k => w (i'.succAbove k) + w i' * v0 k, ?_⟩
        have hsplit : (fun k : Fin m => w (i'.succAbove k) + w i' * v0 k) =
            (fun k => w (i'.succAbove k)) + w i' • v0 := rfl
        rw [hsplit, map_add, map_smul, hv0]
        conv_rhs => rw [hdecomp_fn w]
        rw [map_add, map_smul, map_sum, add_comm]
        congr 1
        rw [Fintype.linearCombination_apply]
        refine Finset.sum_congr rfl (fun k _ => by rw [map_smul])
      have hlt : m < n := by omega
      exact Nat.find_min hex hlt ⟨g, hg_surj⟩

/-- Over a local ring, a finitely generated module with a split surjection from `Fin n → R`
is finite free. -/
lemma free_of_retract_free {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {k : ℕ} (p : (Fin k → R) →ₗ[R] M) (s : M →ₗ[R] (Fin k → R))
    (hps : p.comp s = LinearMap.id) : HasFFR R M 0 := by
  obtain ⟨n, f, hf, hmin⟩ := exists_minimal_surj (R := R) (M := M)
  -- Lift p along f using free basis of Fin k → R
  have hlift : ∃ q : (Fin k → R) →ₗ[R] (Fin n → R), f.comp q = p := by
    choose g hg using fun j : Fin k => hf (p (Pi.single j 1))
    refine ⟨Fintype.linearCombination R g, ?_⟩
    ext j
    simp [linearCombination_single_one, hg j]
  obtain ⟨q, hq⟩ := hlift
  let sec : M →ₗ[R] (Fin n → R) := q.comp s
  have hsec : f.comp sec = LinearMap.id := by
    change f.comp (q.comp s) = LinearMap.id
    rw [← LinearMap.comp_assoc, hq, hps]
  -- Projection onto ker f: x ↦ x - sec (f x)
  let proj : (Fin n → R) →ₗ[R] LinearMap.ker f :=
    { toFun := fun x => ⟨x - sec (f x), by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : f (sec (f x)) = f x := LinearMap.congr_fun hsec (f x)
        rw [h1, sub_self]⟩
      map_add' := fun x y => by apply Subtype.ext; simp [map_add]; abel
      map_smul' := fun r x => by apply Subtype.ext; simp [map_smul, smul_sub] }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    simp [proj, LinearMap.mem_ker.mp hx]
  haveI : Module.Finite R (LinearMap.ker f) := Module.Finite.of_surjective proj hproj_surj
  have hle : (⊤ : Submodule R (LinearMap.ker f)) ≤
      (maximalIdeal R) • (⊤ : Submodule R (LinearMap.ker f)) := by
    rintro ⟨x, hx⟩ _
    have hx_eq : x = ∑ i : Fin n, x i • Pi.single i (1 : R) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hpx : (⟨x, hx⟩ : LinearMap.ker f) = ∑ i : Fin n, x i • proj (Pi.single i 1) := by
      have h1 : proj x = ⟨x, hx⟩ := by
        apply Subtype.ext
        change x - sec (f x) = x
        rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
      conv_lhs => rw [← h1, hx_eq, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]
    rw [hpx]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    exact Submodule.smul_mem_smul (hmin x hx i) Submodule.mem_top
  have hjac : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hbot : (⊤ : Submodule R (LinearMap.ker f)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤
      (Module.Finite.fg_top (R := R) (M := LinearMap.ker f)) hle hjac
  have hker_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hmem : (⟨x, hx⟩ : LinearMap.ker f) ∈ (⊥ : Submodule R (LinearMap.ker f)) := by
        rw [← hbot]; trivial
      exact congrArg Subtype.val ((Submodule.mem_bot R).mp hmem)
    · rintro rfl; exact map_zero f
  exact ⟨n, ⟨LinearEquiv.ofBijective f ⟨hker_inj, hf⟩⟩⟩

/-- One-step Schanuel lemma for two surjections from finite free modules. -/
noncomputable def schanuelEquiv {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {m n : ℕ} (f : (Fin m → R) →ₗ[R] M) (g : (Fin n → R) →ₗ[R] M)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (LinearMap.ker f × (Fin n → R)) ≃ₗ[R] (LinearMap.ker g × (Fin m → R)) := by
  -- Pullback P = {(x, y) | f x = g y}
  let P : Submodule R ((Fin m → R) × (Fin n → R)) :=
    LinearMap.ker (f.comp (LinearMap.fst R (Fin m → R) (Fin n → R)) -
      g.comp (LinearMap.snd R (Fin m → R) (Fin n → R)))
  -- Lift g along f
  have hlift1 : ∃ s₁ : (Fin n → R) →ₗ[R] (Fin m → R), f.comp s₁ = g := by
    choose v hv using fun j : Fin n => hf (g (Pi.single j 1))
    refine ⟨Fintype.linearCombination R v, ?_⟩
    ext j; simp [linearCombination_single_one, hv j]
  have hlift2 : ∃ s₂ : (Fin m → R) →ₗ[R] (Fin n → R), g.comp s₂ = f := by
    choose v hv using fun i : Fin m => hg (f (Pi.single i 1))
    refine ⟨Fintype.linearCombination R v, ?_⟩
    ext i; simp [linearCombination_single_one, hv i]
  let s₁ := Classical.choose hlift1
  have hs₁ : f.comp s₁ = g := Classical.choose_spec hlift1
  let s₂ := Classical.choose hlift2
  have hs₂ : g.comp s₂ = f := Classical.choose_spec hlift2
  let e1 : (LinearMap.ker f × (Fin n → R)) ≃ₗ[R] P :=
    { toFun := fun p =>
        ⟨(p.1.1 + s₁ p.2, p.2), by
          simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.snd_apply, map_add]
          have h1 : f p.1.1 = 0 := p.1.2
          have h2 : f (s₁ p.2) = g p.2 := LinearMap.congr_fun hs₁ p.2
          rw [h1, zero_add, h2, sub_self]⟩
      map_add' := fun p q => by ext <;> simp [map_add]; abel
      map_smul' := fun r p => by ext <;> simp [map_smul]
      invFun := fun q =>
        (⟨q.1.1 - s₁ q.1.2, by
          simp only [LinearMap.mem_ker, map_sub]
          have hq : f q.1.1 = g q.1.2 := sub_eq_zero.mp q.2
          have h2 : f (s₁ q.1.2) = g q.1.2 := LinearMap.congr_fun hs₁ q.1.2
          rw [hq, h2, sub_self]⟩, q.1.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  let e2 : (LinearMap.ker g × (Fin m → R)) ≃ₗ[R] P :=
    { toFun := fun p =>
        ⟨(p.2, p.1.1 + s₂ p.2), by
          simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.snd_apply, map_add]
          have h1 : g p.1.1 = 0 := p.1.2
          have h2 : g (s₂ p.2) = f p.2 := LinearMap.congr_fun hs₂ p.2
          rw [h1, zero_add, h2, sub_self]⟩
      map_add' := fun p q => by ext <;> simp [map_add]; abel
      map_smul' := fun r p => by ext <;> simp [map_smul]
      invFun := fun q =>
        (⟨q.1.2 - s₂ q.1.1, by
          simp only [LinearMap.mem_ker, map_sub]
          have hq : f q.1.1 = g q.1.2 := sub_eq_zero.mp q.2
          have h2 : g (s₂ q.1.1) = f q.1.1 := LinearMap.congr_fun hs₂ q.1.1
          rw [← hq, h2, sub_self]⟩, q.1.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  exact e1.trans e2.symm

/-- Over a Noetherian local ring, `HasFFR` passes to direct summands (retracts). -/
lemma HasFFR.of_retract {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∀ {d : ℕ} {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      (p : N →ₗ[R] M) → (s : M →ₗ[R] N) → p.comp s = LinearMap.id →
      HasFFR R N d → HasFFR R M d
  | 0, M, N, _, _, _, _, p, s, hps, ⟨k, ⟨e⟩⟩ => by
      haveI : Module.Finite R N := Module.Finite.equiv e
      haveI : Module.Finite R M := Module.Finite.of_surjective p (Function.RightInverse.surjective
        (fun x => LinearMap.congr_fun hps x))
      exact free_of_retract_free (p.comp e.toLinearMap) (e.symm.toLinearMap.comp s) (by
        ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          LinearMap.id_apply]; exact LinearMap.congr_fun hps x)
  | d + 1, M, N, _, _, _, _, p, s, hps, ⟨n, g, hg, hkg⟩ => by
      haveI : Module.Finite R N := Module.Finite.of_surjective g hg
      have hp_surj : Function.Surjective p :=
        Function.RightInverse.surjective (fun x => LinearMap.congr_fun hps x)
      haveI : Module.Finite R M := Module.Finite.of_surjective p hp_surj
      -- Decompose N ≃ M × ker p
      let eN : (M × LinearMap.ker p) ≃ₗ[R] N :=
        { toFun := fun q => s q.1 + q.2.1
          map_add' := fun a b => by simp [map_add]; abel
          map_smul' := fun r a => by simp [map_smul]
          invFun := fun y =>
            (p y, ⟨y - s (p y), by
              rw [LinearMap.mem_ker, map_sub]
              have h1 : p (s (p y)) = p y := LinearMap.congr_fun hps (p y)
              rw [h1, sub_self]⟩)
          left_inv := fun q => by
            have hpsq : p (s q.1) = q.1 := LinearMap.congr_fun hps q.1
            apply Prod.ext
            · change p (s q.1 + q.2.1) = q.1
              rw [map_add, hpsq, LinearMap.mem_ker.mp q.2.2, add_zero]
            · apply Subtype.ext
              change (s q.1 + q.2.1) - s (p (s q.1 + q.2.1)) = q.2.1
              rw [map_add, hpsq, LinearMap.mem_ker.mp q.2.2, add_zero,
                add_sub_cancel_left]
          right_inv := fun y => by simp }
      haveI : Module.Finite R (LinearMap.ker p) :=
        Module.Finite.of_surjective (LinearMap.snd R M (LinearMap.ker p) |>.comp eN.symm.toLinearMap)
          (Prod.snd_surjective.comp eN.symm.surjective)
      obtain ⟨m₁, f₁, hf₁⟩ := exists_surj_fin (R := R) (M := M)
      obtain ⟨m₂, f₂, hf₂⟩ := exists_surj_fin (R := R) (M := LinearMap.ker p)
      let f : (Fin (m₁ + m₂) → R) →ₗ[R] N :=
        eN.toLinearMap.comp ((f₁.prodMap f₂).comp (finAddEquiv R m₁ m₂).toLinearMap)
      have hf : Function.Surjective f :=
        eN.surjective.comp ((hf₁.prodMap hf₂).comp (finAddEquiv R m₁ m₂).surjective)
      let eker : (LinearMap.ker f₁ × LinearMap.ker f₂) ≃ₗ[R] LinearMap.ker f :=
        { toFun := fun q =>
            ⟨(finAddEquiv R m₁ m₂).symm (q.1.1, q.2.1), by
              simp [f, LinearMap.mem_ker, q.1.2, q.2.2]⟩
          map_add' := fun a b => by
            apply Subtype.ext
            exact (finAddEquiv R m₁ m₂).symm.map_add (a.1.1, a.2.1) (b.1.1, b.2.1)
          map_smul' := fun r a => by
            apply Subtype.ext
            exact (finAddEquiv R m₁ m₂).symm.map_smul r (a.1.1, a.2.1)
          invFun := fun q =>
            let xy := finAddEquiv R m₁ m₂ q.1
            have h0 : (f₁ xy.1, f₂ xy.2) = (0, 0) := eN.injective (by simpa [f, xy] using q.2)
            (⟨xy.1, (Prod.ext_iff.mp h0).1⟩, ⟨xy.2, (Prod.ext_iff.mp h0).2⟩)
          left_inv := fun q => by ext <;> simp
          right_inv := fun q => by apply Subtype.ext; simp }
      have hsch := (eker.prodCongr (LinearEquiv.refl R (Fin n → R))).trans (schanuelEquiv f g hf hg)
      have hfree : HasFFR R (Fin (m₁ + m₂) → R) d :=
        HasFFR.mono_le (Nat.zero_le d) ⟨m₁ + m₂, ⟨LinearEquiv.refl R _⟩⟩
      have hprod : HasFFR R ((LinearMap.ker f₁ × LinearMap.ker f₂) × (Fin n → R)) d :=
        (hkg.prod hfree).of_equiv hsch.symm
      -- Project to ker f₁
      let p1 : ((LinearMap.ker f₁ × LinearMap.ker f₂) × (Fin n → R)) →ₗ[R] LinearMap.ker f₁ :=
        (LinearMap.fst R (LinearMap.ker f₁) (LinearMap.ker f₂)).comp
          (LinearMap.fst R (LinearMap.ker f₁ × LinearMap.ker f₂) (Fin n → R))
      let s1 : LinearMap.ker f₁ →ₗ[R] ((LinearMap.ker f₁ × LinearMap.ker f₂) × (Fin n → R)) :=
        (LinearMap.inl R (LinearMap.ker f₁ × LinearMap.ker f₂) (Fin n → R)).comp
          (LinearMap.inl R (LinearMap.ker f₁) (LinearMap.ker f₂))
      have hps1 : p1.comp s1 = LinearMap.id := by ext x; rfl
      exact ⟨m₁, f₁, hf₁, HasFFR.of_retract p1 s1 hps1 hprod⟩

/-- Over a Noetherian local ring, `HasFFR R M (d + 1)` implies the kernel of ANY
surjection `(Fin m → R) →ₗ[R] M` satisfies `HasFFR R (ker f) d`. -/
lemma HasFFR.ker_of_surj {R M : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] {d m : ℕ}
    (f : (Fin m → R) →ₗ[R] M) (hf : Function.Surjective f)
    (hM : HasFFR R M (d + 1)) : HasFFR R (LinearMap.ker f) d := by
  obtain ⟨n, g, hg, hkg⟩ := hM
  have hfree : HasFFR R (Fin m → R) d :=
    HasFFR.mono_le (Nat.zero_le d) ⟨m, ⟨LinearEquiv.refl R _⟩⟩
  have hprod : HasFFR R (LinearMap.ker f × (Fin n → R)) d :=
    (hkg.prod hfree).of_equiv (schanuelEquiv f g hf hg).symm
  exact HasFFR.of_retract (LinearMap.fst R _ _) (LinearMap.inl R _ _) (by ext x; rfl) hprod


-- ============================================================================
-- Part 3: Quotient by a non-zerodivisor x in maximalIdeal R (forward & lift)
-- ============================================================================

section ModNZD

/-- Quotient of an `R`-module `M` by `x • M`. -/
abbrev ModBy {R : Type} [CommRing R] (x : R) (M : Type) [AddCommGroup M] [Module R M] : Type :=
  M ⧸ (Ideal.span ({x} : Set R) • (⊤ : Submodule R M))

lemma mem_span_singleton_smul_top {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) (m : M) :
    m ∈ (Ideal.span ({x} : Set R) • (⊤ : Submodule R M)) ↔ ∃ y : M, m = x • y := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm (fun r hr y _ => ?_) (fun a b iha ihb => ?_)
    · rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨c, rfl⟩
      exact ⟨c • y, by rw [mul_smul]⟩
    · rcases iha with ⟨ya, rfl⟩
      rcases ihb with ⟨yb, rfl⟩
      exact ⟨ya + yb, by rw [smul_add]⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

/-- `R ⧸ Ideal.span {x}` is a local ring when `x ∈ maximalIdeal R`. -/
lemma isLocalRing_quotient_span_singleton {R : Type} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := by
  have hne : Ideal.span ({x} : Set R) ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Ideal.span ({x} : Set R) := htop ▸ Submodule.mem_top
    have hle : Ideal.span ({x} : Set R) ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one)
  haveI : Nontrivial (R ⧸ Ideal.span ({x} : Set R)) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span ({x} : Set R)))
    Ideal.Quotient.mk_surjective

/-- The induced map `(Fin n → R ⧸ (x)) →ₗ[R ⧸ (x)] ModBy x M` from `f : (Fin n → R) →ₗ[R] M`. -/
noncomputable def inducedModMap {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M) :
    (Fin n → R ⧸ Ideal.span ({x} : Set R)) →ₗ[R ⧸ Ideal.span ({x} : Set R)] ModBy x M :=
  Fintype.linearCombination (R ⧸ Ideal.span ({x} : Set R))
    (fun i => Submodule.Quotient.mk (f (Pi.single i 1)))

lemma inducedModMap_comp_mk {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (w : Fin n → R) :
    inducedModMap x f (fun i => Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (w i)) =
      Submodule.Quotient.mk (f w) := by
  have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : R) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  let q := Submodule.mkQ (Ideal.span ({x} : Set R) • (⊤ : Submodule R M))
  change inducedModMap x f _ = q (f w)
  conv_rhs => rw [hw, map_sum, map_sum]
  rw [inducedModMap, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, map_smul]
  rfl

lemma inducedModMap_surjective {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) {n : ℕ} {f : (Fin n → R) →ₗ[R] M} (hf : Function.Surjective f) :
    Function.Surjective (inducedModMap x f) := by
  intro q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨w, rfl⟩ := hf m
  exact ⟨fun i => Ideal.Quotient.mk _ (w i), inducedModMap_comp_mk x f w⟩

/-- If `f` is surjective and `x` is `M`-regular, then `ModBy x (ker f) ≃ₗ[R ⧸ (x)] ker (inducedModMap x f)`. -/
noncomputable def kerModEquiv {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M)
    (hf : Function.Surjective f) (hxM : IsSMulRegular M x) :
    ModBy x (LinearMap.ker f) ≃ₗ[R ⧸ Ideal.span ({x} : Set R)] LinearMap.ker (inducedModMap x f) := by
  let I : Ideal R := Ideal.span ({x} : Set R)
  let R' := R ⧸ I
  let toKer : LinearMap.ker f →ₗ[R] LinearMap.ker (inducedModMap x f) :=
    { toFun := fun w =>
        ⟨fun i => Ideal.Quotient.mk I (w.1 i), by
          rw [LinearMap.mem_ker, inducedModMap_comp_mk, LinearMap.mem_ker.mp w.2]
          exact Submodule.Quotient.mk_zero _⟩
      map_add' := fun a b => by apply Subtype.ext; ext i; simp [map_add]
      map_smul' := fun r a => by apply Subtype.ext; ext i; simp [map_mul]; rfl }
  have hker_le : I • (⊤ : Submodule R (LinearMap.ker f)) ≤ LinearMap.ker toKer := by
    intro w hw
    rw [mem_span_singleton_smul_top] at hw
    rcases hw with ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change Ideal.Quotient.mk I (x * u.1 i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  let descR : ModBy x (LinearMap.ker f) →ₗ[R] LinearMap.ker (inducedModMap x f) :=
    Submodule.liftQ _ toKer hker_le
  let desc : ModBy x (LinearMap.ker f) →ₗ[R'] LinearMap.ker (inducedModMap x f) :=
    { toFun := descR
      map_add' := descR.map_add
      map_smul' := fun r' y => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
        exact descR.map_smul r y }
  have hinj : Function.Injective desc := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : ∀ i : Fin n, Ideal.Quotient.mk I (w.1 i) = 0 := by
      intro i
      have := congrArg (fun p : LinearMap.ker (inducedModMap x f) => p.1 i) hq
      simpa [desc, descR, toKer] using this
    have hex : ∀ i : Fin n, ∃ u : R, w.1 i = x * u := by
      intro i
      have hmem := Ideal.Quotient.eq_zero_iff_mem.mp (h0 i)
      exact Ideal.mem_span_singleton.mp hmem
    choose u hu using hex
    have hwu : w.1 = x • u := by ext i; exact hu i
    have hfu : f u = 0 := by
      apply hxM
      change x • f u = x • (0 : M)
      rw [smul_zero, ← map_smul, ← hwu]
      exact w.2
    have hw_mem : w ∈ I • (⊤ : Submodule R (LinearMap.ker f)) := by
      rw [mem_span_singleton_smul_top]
      exact ⟨⟨u, hfu⟩, by ext i; exact hu i⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr hw_mem
  have hsurj : Function.Surjective desc := by
    rintro ⟨v, hv⟩
    choose w hw using fun i : Fin n => Ideal.Quotient.mk_surjective (v i)
    have hv_eq : v = fun i => Ideal.Quotient.mk I (w i) := by ext i; exact (hw i).symm
    have hfw0 : Submodule.Quotient.mk (p := I • (⊤ : Submodule R M)) (f w) = 0 := by
      rw [← inducedModMap_comp_mk, ← hv_eq]
      exact hv
    have hfw_mem : f w ∈ I • (⊤ : Submodule R M) := (Submodule.Quotient.mk_eq_zero _).mp hfw0
    rw [mem_span_singleton_smul_top] at hfw_mem
    obtain ⟨y, hy⟩ := hfw_mem
    obtain ⟨z, rfl⟩ := hf y
    let w' : Fin n → R := w - x • z
    have hfw' : f w' = 0 := by
      simp [w', map_sub, map_smul, hy]
    refine ⟨Submodule.Quotient.mk ⟨w', hfw'⟩, ?_⟩
    apply Subtype.ext
    ext i
    change Ideal.Quotient.mk I (w i - x * z i) = v i
    have hx0 : Ideal.Quotient.mk I x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_mul, hx0, zero_mul, sub_zero, hw i]
  exact LinearEquiv.ofBijective desc ⟨hinj, hsurj⟩

/-- Forward descent of `HasFFR` modulo a non-zerodivisor `x` on both `R` and `M`. -/
lemma HasFFR.mod_nzd {R : Type} [CommRing R] {x : R} (hxR : IsSMulRegular R x) :
    ∀ {d : ℕ} {M : Type} [AddCommGroup M] [Module R M],
      IsSMulRegular M x → HasFFR R M d →
      HasFFR (R ⧸ Ideal.span ({x} : Set R)) (ModBy x M) d
  | 0, M, _, _, hxM, ⟨n, ⟨e⟩⟩ => by
      let f' := inducedModMap x e.toLinearMap
      have hf'_surj : Function.Surjective f' := inducedModMap_surjective x e.surjective
      have hkeq := kerModEquiv x e.toLinearMap e.surjective hxM
      have hsub1 : Subsingleton (LinearMap.ker e.toLinearMap) := by
        constructor; rintro ⟨a, ha⟩ ⟨b, hb⟩; apply Subtype.ext; change a = b
        have ha0 : a = 0 := e.injective (by simpa using ha)
        have hb0 : b = 0 := e.injective (by simpa using hb)
        rw [ha0, hb0]
      have hsub2 : Subsingleton (ModBy x (LinearMap.ker e.toLinearMap)) := by
        constructor; intro a b
        obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [@Subsingleton.elim _ hsub1 a' b']
      have hsub3 : Subsingleton (LinearMap.ker f') := @Equiv.subsingleton _ _ hkeq.symm.toEquiv hsub2
      have hf'_inj : Function.Injective f' := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub3 (⟨v, hv⟩ : LinearMap.ker f') 0)
      exact ⟨n, ⟨LinearEquiv.ofBijective f' ⟨hf'_inj, hf'_surj⟩⟩⟩
  | d + 1, M, _, _, hxM, ⟨n, f, hf, hkf⟩ => by
      have hxK : IsSMulRegular (LinearMap.ker f) x := by
        intro a b hab
        apply Subtype.ext; ext i
        apply hxR
        exact congrArg (fun p : LinearMap.ker f => p.1 i) hab
      refine ⟨n, inducedModMap x f, inducedModMap_surjective x hf, ?_⟩
      exact (HasFFR.mod_nzd hxR hxK hkf).of_equiv (kerModEquiv x f hf hxM)

/-- Nakayama surjectivity lifting modulo `x ∈ maximalIdeal R`. -/
lemma surj_of_inducedModMap_surj {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M)
    (hf' : Function.Surjective (inducedModMap x f)) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  let N := M ⧸ LinearMap.range f
  let qN := Submodule.mkQ (LinearMap.range f)
  let qM := Submodule.mkQ (Ideal.span ({x} : Set R) • (⊤ : Submodule R M))
  haveI : Module.Finite R N := Module.Finite.of_surjective qN (Submodule.mkQ_surjective _)
  have hle : (⊤ : Submodule R N) ≤ (maximalIdeal R) • (⊤ : Submodule R N) := by
    intro q _
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, hv⟩ := hf' (qM m)
    choose w hw using fun i : Fin n => Ideal.Quotient.mk_surjective (v i)
    have hv_eq : v = fun i => Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (w i) := by
      ext i; exact (hw i).symm
    rw [hv_eq, inducedModMap_comp_mk] at hv
    have hdiff : m - f w ∈ Ideal.span ({x} : Set R) • (⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change qM (m - f w) = 0
      rw [map_sub]
      have hv' : qM (f w) = qM m := hv
      rw [hv', sub_self]
    rw [mem_span_singleton_smul_top] at hdiff
    obtain ⟨y, hy⟩ := hdiff
    have hmk : qN m = x • qN y := by
      rw [← map_smul, ← hy, map_sub]
      have hfw : qN (f w) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f w)
      rw [hfw, sub_zero]
    change qN m ∈ _
    rw [hmk]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  have hjac : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hbot : (⊤ : Submodule R N) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤
      (Module.Finite.fg_top (R := R) (M := N)) hle hjac
  rw [eq_top_iff]
  intro m _
  have hmem : (Submodule.Quotient.mk m : N) ∈ (⊥ : Submodule R N) := by rw [← hbot]; trivial
  exact (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot R).mp hmem)

/-- Helper: lifting a map `(Fin n → R ⧸ (x)) →ₗ ModBy x M` to `(Fin n → R) →ₗ M`. -/
lemma exists_lift_inducedModMap {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) {n : ℕ} (f' : (Fin n → R ⧸ Ideal.span ({x} : Set R)) →ₗ[R ⧸ Ideal.span ({x} : Set R)] ModBy x M) :
    ∃ f : (Fin n → R) →ₗ[R] M, inducedModMap x f = f' := by
  let R' := R ⧸ Ideal.span ({x} : Set R)
  choose g hg using fun i : Fin n =>
    Submodule.Quotient.mk_surjective (p := Ideal.span ({x} : Set R) • (⊤ : Submodule R M))
      (f' (Pi.single i 1))
  refine ⟨Fintype.linearCombination R g, ?_⟩
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R') := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  conv_rhs => rw [hv, map_sum]
  rw [inducedModMap, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, linearCombination_single_one, hg i]

/-- Backward Nakayama lifting of `HasFFR` from `R ⧸ (x)` to `R` for a non-zerodivisor `x ∈ m`. -/
lemma HasFFR.lift_nzd {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hxR : IsSMulRegular R x) :
    ∀ {d : ℕ} {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M],
      IsSMulRegular M x →
      HasFFR (R ⧸ Ideal.span ({x} : Set R)) (ModBy x M) d → HasFFR R M d
  | 0, M, _, _, _, hxM, ⟨n, ⟨e'⟩⟩ => by
      obtain ⟨f, hfeq⟩ := exists_lift_inducedModMap x e'.toLinearMap
      have hf_surj : Function.Surjective f :=
        surj_of_inducedModMap_surj hx f (hfeq.symm ▸ e'.surjective)
      have hkeq := kerModEquiv x f hf_surj hxM
      have hsub1 : Subsingleton (LinearMap.ker (inducedModMap x f)) := by
        rw [hfeq]
        constructor; rintro ⟨a, ha⟩ ⟨b, hb⟩; apply Subtype.ext; change a = b
        have ha0 : a = 0 := e'.injective (by simpa using ha)
        have hb0 : b = 0 := e'.injective (by simpa using hb)
        rw [ha0, hb0]
      have hsub2 : Subsingleton (ModBy x (LinearMap.ker f)) :=
        @Equiv.subsingleton _ _ hkeq.toEquiv hsub1
      haveI : Module.Finite R (LinearMap.ker f) := inferInstance
      have hle : (⊤ : Submodule R (LinearMap.ker f)) ≤
          (maximalIdeal R) • (⊤ : Submodule R (LinearMap.ker f)) := by
        intro w _
        have h0 : (Submodule.Quotient.mk w : ModBy x (LinearMap.ker f)) = 0 :=
          @Subsingleton.elim _ hsub2 _ _
        have hw := (Submodule.Quotient.mk_eq_zero _).mp h0
        rw [mem_span_singleton_smul_top] at hw
        rcases hw with ⟨u, rfl⟩
        exact Submodule.smul_mem_smul hx Submodule.mem_top
      have hjac : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      have hbot : (⊤ : Submodule R (LinearMap.ker f)) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤
          (Module.Finite.fg_top (R := R) (M := LinearMap.ker f)) hle hjac
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        have hmem : (⟨v, hv⟩ : LinearMap.ker f) ∈ (⊥ : Submodule R (LinearMap.ker f)) := by
          rw [← hbot]; trivial
        exact congrArg Subtype.val ((Submodule.mem_bot R).mp hmem)
      exact ⟨n, ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩⟩
  | d + 1, M, _, _, _, hxM, ⟨n, f', hf', hkf'⟩ => by
      obtain ⟨f, hfeq⟩ := exists_lift_inducedModMap x f'
      have hf_surj : Function.Surjective f :=
        surj_of_inducedModMap_surj hx f (hfeq.symm ▸ hf')
      have hxK : IsSMulRegular (LinearMap.ker f) x := by
        intro a b hab
        apply Subtype.ext; ext i
        apply hxR
        exact congrArg (fun p : LinearMap.ker f => p.1 i) hab
      haveI : Module.Finite R (LinearMap.ker f) := inferInstance
      have hkf_mod : HasFFR (R ⧸ Ideal.span ({x} : Set R)) (ModBy x (LinearMap.ker f)) d := by
        have h1 : HasFFR (R ⧸ Ideal.span ({x} : Set R)) (LinearMap.ker (inducedModMap x f)) d := by
          rw [hfeq]; exact hkf'
        exact h1.of_equiv (kerModEquiv x f hf_surj hxM).symm
      exact ⟨n, f, hf_surj, HasFFR.lift_nzd hx hxR hxK hkf_mod⟩

end ModNZD


-- ============================================================================
-- Part 4: Regular Local Ring -> IsDomain + HasFFR S M d for all f.g. M
-- ============================================================================

section RegularLocal

/-- Maximal ideal of `R ⧸ Ideal.span {x}` equals the image of `maximalIdeal R` when `x ∈ maximalIdeal R`. -/
lemma maximalIdeal_quotient_span_singleton {R : Type} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) :
    letI : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := isLocalRing_quotient_span_singleton hx
    maximalIdeal (R ⧸ Ideal.span ({x} : Set R)) =
      (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span ({x} : Set R))) := by
  letI : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := isLocalRing_quotient_span_singleton hx
  let I : Ideal R := Ideal.span ({x} : Set R)
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  apply Ideal.IsMaximal.eq_of_le (IsLocalRing.maximalIdeal.isMaximal _)
  · intro htop
    have h1 : (1 : R ⧸ I) ∈ (maximalIdeal R).map (Ideal.Quotient.mk I) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    rcases h1 with ⟨r, hr, hr1⟩
    have hdiff : r - 1 ∈ I := Ideal.Quotient.eq.mp hr1
    have h1m : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).sub_mem hr (hI_le hdiff)
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  · intro q hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : r ∈ maximalIdeal R := by
      by_contra hnot
      have hu : IsUnit r := notMem_maximalIdeal.mp hnot
      have hu' : IsUnit (Ideal.Quotient.mk I r) := hu.map (Ideal.Quotient.mk I)
      exact (IsLocalRing.maximalIdeal.isMaximal (R ⧸ I)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hq hu')
    exact Ideal.mem_map_of_mem _ hr

/-- If `x ∈ maximalIdeal R` and `x ∉ maximalIdeal R ^ 2`, then
`spanFinrank (maximalIdeal (R ⧸ span {x})) + 1 ≤ spanFinrank (maximalIdeal R)`. -/
lemma spanFinrank_quotient_le_pred {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    letI : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := isLocalRing_quotient_span_singleton hx
    (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).spanFinrank + 1 ≤
      (maximalIdeal R).spanFinrank := by
  classical
  letI : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) := isLocalRing_quotient_span_singleton hx
  let I : Ideal R := Ideal.span ({x} : Set R)
  let m := maximalIdeal R
  let k := R ⧸ m
  let V := m ⧸ (m • (⊤ : Submodule R m))
  haveI : Module.Finite R (maximalIdeal R) :=
    Module.Finite.iff_fg.mpr (maximalIdeal R).fg_of_isNoetherianRing
  haveI : Module.Finite R (CotangentSpace R) :=
    Module.Finite.of_surjective (Ideal.toCotangent (maximalIdeal R))
      (Ideal.toCotangent_surjective (maximalIdeal R))
  have hfin : (maximalIdeal R).spanFinrank = Module.finrank (ResidueField R) (CotangentSpace R) :=
    spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R
  let v0 : CotangentSpace R := Ideal.toCotangent (maximalIdeal R) ⟨x, hx⟩
  have hv0 : v0 ≠ 0 := by
    intro h0
    have hmem : (⟨x, hx⟩ : maximalIdeal R) ∈
        (maximalIdeal R) • (⊤ : Submodule R (maximalIdeal R)) :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    have hsub : ∀ z : maximalIdeal R, z ∈ (maximalIdeal R) • (⊤ : Submodule R (maximalIdeal R)) →
        (z : R) ∈ maximalIdeal R ^ 2 := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun a ha b _ => ?_) (fun a b iha ihb => ?_)
      · rw [sq]; exact Ideal.mul_mem_mul ha b.2
      · exact (maximalIdeal R ^ 2).add_mem iha ihb
    exact hx2 (hsub ⟨x, hx⟩ hmem)
  -- Quotient of CotangentSpace R by k ∙ v0 has dimension finrank - 1
  let L : Submodule (ResidueField R) (CotangentSpace R) :=
    Submodule.span (ResidueField R) ({v0} : Set (CotangentSpace R))
  have hL_dim : Module.finrank (ResidueField R) L = 1 := finrank_span_singleton hv0
  haveI : FiniteDimensional (ResidueField R) (CotangentSpace R) :=
    Module.Finite.of_restrictScalars_finite R (ResidueField R) (CotangentSpace R)
  have hadd := Submodule.finrank_quotient_add_finrank L
  let d := Module.finrank (ResidueField R) (CotangentSpace R ⧸ L)
  have hd : d + 1 = (maximalIdeal R).spanFinrank := by rw [hfin, ← hL_dim]; exact hadd
  -- Pick a k-basis of CotangentSpace R ⧸ L of size d and lift to elements of maximalIdeal R
  let b := Module.finBasisOfFinrankEq (ResidueField R) (CotangentSpace R ⧸ L)
    (rfl : Module.finrank (ResidueField R) (CotangentSpace R ⧸ L) = d)
  have hlift : ∀ i : Fin d, ∃ y : maximalIdeal R,
      Submodule.Quotient.mk (p := L) (Ideal.toCotangent (maximalIdeal R) y) = b i := by
    intro i
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective L (b i)
    obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective (maximalIdeal R) v
    exact ⟨y, by rw [hy, hv]⟩
  choose y hy using hlift
  -- Show {x, y i} spans maximalIdeal R via Nakayama
  let S : Submodule R (maximalIdeal R) := Submodule.span R ({⟨x, hx⟩} ∪ Set.range y)
  have hS_top : S = ⊤ := by
    let Q := maximalIdeal R ⧸ S
    let qS := Submodule.mkQ S
    haveI : Module.Finite R Q := Module.Finite.of_surjective qS (Submodule.mkQ_surjective S)
    have hle : (⊤ : Submodule R Q) ≤ (maximalIdeal R) • (⊤ : Submodule R Q) := by
      intro q _
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective S q
      let qz : CotangentSpace R ⧸ L := Submodule.Quotient.mk (Ideal.toCotangent (maximalIdeal R) z)
      have hspan_b : qz = ∑ i : Fin d, (b.repr qz i) • b i := (b.sum_repr qz).symm
      choose c hc using fun i : Fin d => Ideal.Quotient.mk_surjective (I := maximalIdeal R) (b.repr qz i)
      have hdiff_L : Ideal.toCotangent (maximalIdeal R) (z - ∑ i : Fin d, c i • y i) ∈ L := by
        rw [← Submodule.Quotient.mk_eq_zero]
        let qL := Submodule.mkQ L
        change qL (Ideal.toCotangent (maximalIdeal R) (z - ∑ i : Fin d, c i • y i)) = 0
        rw [map_sub, map_sum, map_sub, map_sum]
        have hsum : (∑ i : Fin d, qL (Ideal.toCotangent (maximalIdeal R) (c i • y i))) =
            ∑ i : Fin d, (b.repr qz i) • b i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_smul]
          have hsm : qL (c i • Ideal.toCotangent (maximalIdeal R) (y i)) =
              (residue R (c i)) • qL (Ideal.toCotangent (maximalIdeal R) (y i)) := by
            rw [← map_smul]; rfl
          rw [hsm]
          have hci : residue R (c i) = b.repr qz i := hc i
          rw [hci]
          exact congrArg (b.repr qz i • ·) (hy i)
        change qz - _ = 0
        rw [hsum, ← hspan_b, sub_self]
      rw [Submodule.mem_span_singleton] at hdiff_L
      obtain ⟨r', hr'⟩ := hdiff_L
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r'
      have hmem_m2 : (z - ∑ i : Fin d, c i • y i) - r • ⟨x, hx⟩ ∈
          (maximalIdeal R) • (⊤ : Submodule R (maximalIdeal R)) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Ideal.toCotangent (maximalIdeal R) ((z - ∑ i : Fin d, c i • y i) - r • ⟨x, hx⟩) = 0
        rw [map_sub, map_smul]
        have hrx : r • v0 = (residue R r) • v0 := rfl
        change Ideal.toCotangent (maximalIdeal R) (z - ∑ i : Fin d, c i • y i) - r • v0 = 0
        rw [hrx, hr', sub_self]
      have hS_elem : (∑ i : Fin d, c i • y i) + r • ⟨x, hx⟩ ∈ S := by
        refine S.add_mem ?_ ?_
        · refine S.sum_mem (fun i _ => S.smul_mem (c i) (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))
        · exact S.smul_mem r (Submodule.subset_span (Or.inl rfl))
      have hz_eq : z = ((z - ∑ i : Fin d, c i • y i) - r • ⟨x, hx⟩) +
          ((∑ i : Fin d, c i • y i) + r • ⟨x, hx⟩) := by abel
      have hq_eq : qS z = qS ((z - ∑ i : Fin d, c i • y i) - r • ⟨x, hx⟩) := by
        conv_lhs => rw [hz_eq]
        rw [map_add]
        have hzero : qS ((∑ i : Fin d, c i • y i) + r • ⟨x, hx⟩) = 0 :=
          (Submodule.Quotient.mk_eq_zero S).mpr hS_elem
        rw [hzero, add_zero]
      change qS z ∈ _
      rw [hq_eq]
      have hmap_smul : Submodule.map qS
          ((maximalIdeal R) • (⊤ : Submodule R (maximalIdeal R))) =
          (maximalIdeal R) • (⊤ : Submodule R Q) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [← hmap_smul]
      exact Submodule.mem_map_of_mem hmem_m2
    have hjac : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hbot : (⊤ : Submodule R Q) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤
        (Module.Finite.fg_top (R := R) (M := Q)) hle hjac
    rw [eq_top_iff]
    intro z _
    have hmem : (Submodule.Quotient.mk z : Q) ∈ (⊥ : Submodule R Q) := by rw [← hbot]; trivial
    exact (Submodule.Quotient.mk_eq_zero S).mp ((Submodule.mem_bot R).mp hmem)
  -- Therefore maximalIdeal (R ⧸ I) is spanned by {mk I (y i).1 | i : Fin d}
  have hm'_eq : maximalIdeal (R ⧸ I) =
      Ideal.span (Set.range (fun i : Fin d => Ideal.Quotient.mk I (y i).1)) := by
    rw [maximalIdeal_quotient_span_singleton hx]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      have hzS : (⟨z, hz⟩ : m) ∈ S := hS_top ▸ Submodule.mem_top
      have hsub : ∀ w : m, w ∈ S → Ideal.Quotient.mk I w.1 ∈
          Ideal.span (Set.range (fun i : Fin d => Ideal.Quotient.mk I (y i).1)) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem u hu =>
            rcases hu with rfl | ⟨i, rfl⟩
            · simp [I, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
            · exact Ideal.subset_span ⟨i, rfl⟩
        | zero => simp
        | add u v _ _ ihu ihv =>
            change Ideal.Quotient.mk I (u.1 + v.1) ∈ _
            rw [map_add]; exact Ideal.add_mem _ ihu ihv
        | smul r u _ ihu =>
            change Ideal.Quotient.mk I (r * u.1) ∈ _
            rw [map_mul]; exact Ideal.mul_mem_left _ _ ihu
      exact hsub ⟨z, hz⟩ hzS
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (y i).2
  have hcard_le : (maximalIdeal (R ⧸ I)).spanFinrank ≤ d := by
    rw [hm'_eq]
    have hrange : Set.range (fun i : Fin d => Ideal.Quotient.mk I (y i).1) =
        ((Finset.univ.image (fun i : Fin d => Ideal.Quotient.mk I (y i).1) : Finset (R ⧸ I)) : Set (R ⧸ I)) := by
      ext u; simp
    rw [hrange]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ I)
      (Finset.finite_toSet (Finset.univ.image (fun i : Fin d => Ideal.Quotient.mk I (y i).1)))
    have h2 : ((Finset.univ.image (fun i : Fin d => Ideal.Quotient.mk I (y i).1) : Finset (R ⧸ I)) : Set (R ⧸ I)).ncard ≤ d := by
      rw [Set.ncard_coe_finset]
      exact (Finset.card_image_le).trans (by simp)
    exact h1.trans h2
  exact (Nat.add_le_add_right hcard_le 1).trans hd.le

/-- If `x ∈ maximalIdeal R` lies outside every minimal prime of `R`, then
`ringKrullDim (R ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim R`. -/
lemma ringKrullDim_quotient_succ_le_of_notMem_minimalPrimes {R : Type} [CommRing R]
    [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) + 1 ≤ ringKrullDim R := by
  let I : Ideal R := Ideal.span ({x} : Set R)
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    have hle : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one)
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  -- Every strictly increasing chain in PrimeSpectrum (R ⧸ I) lifts to a strictly longer chain in PrimeSpectrum R
  have hstep : ∀ s : LTSeries (PrimeSpectrum (R ⧸ I)),
      ((s.length : ℕ∞) : WithBot ℕ∞) + 1 ≤ ringKrullDim R := by
    intro s
    let q0 : PrimeSpectrum R :=
      ⟨(s 0).asIdeal.comap (Ideal.Quotient.mk I), Ideal.IsPrime.comap _⟩
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := q0.asIdeal) bot_le
    have hp_prime : p.IsPrime := hp_min.1.1
    have hxp : x ∉ p := hmin p hp_min
    have hxq0 : x ∈ q0.asIdeal := by
      change Ideal.Quotient.mk I x ∈ (s 0).asIdeal
      have hx0 : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hx0]
      exact (s 0).asIdeal.zero_mem
    have hp_lt : (⟨p, hp_prime⟩ : PrimeSpectrum R) < q0 :=
      lt_of_le_of_ne hp_le (fun h => by
        have hpq : p = q0.asIdeal := congrArg PrimeSpectrum.asIdeal h
        exact hxp (hpq ▸ hxq0))
    let s' : LTSeries (PrimeSpectrum R) :=
      { length := s.length + 1
        toFun := Fin.cases ⟨p, hp_prime⟩
          (fun i => ⟨(s i).asIdeal.comap (Ideal.Quotient.mk I), Ideal.IsPrime.comap _⟩)
        step := fun i => by
          refine Fin.cases ?_ ?_ i
          · exact hp_lt
          · intro j
            have hlt : (s j.castSucc).asIdeal < (s j.succ).asIdeal := s.step j
            change (s j.castSucc).asIdeal.comap (Ideal.Quotient.mk I) <
              (s j.succ).asIdeal.comap (Ideal.Quotient.mk I)
            refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) (fun heq => hlt.ne ?_)
            have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I)) heq
            rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
              Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap }
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    have hle_sup : (s'.length : ℕ∞) ≤ ⨆ t : LTSeries (PrimeSpectrum R), (t.length : ℕ∞) :=
      le_iSup (fun t : LTSeries (PrimeSpectrum R) => (t.length : ℕ∞)) s'
    exact WithBot.coe_le_coe.mpr (by simpa [s'] using hle_sup)
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  cases hR : ringKrullDim R with
  | bot =>
      have ⟨s0⟩ : Nonempty (LTSeries (PrimeSpectrum (R ⧸ I))) := inferInstance
      have := hstep s0
      rw [hR] at this
      exact (not_le_of_gt (WithBot.bot_lt_coe ((s0.length : ℕ∞) + 1)) this).elim
  | coe a =>
      have hsup : (⨆ s : LTSeries (PrimeSpectrum (R ⧸ I)), (s.length : ℕ∞)) + 1 ≤ a := by
        rw [ENat.iSup_add]
        refine iSup_le (fun s => ?_)
        have := hstep s
        rw [hR] at this
        exact WithBot.coe_le_coe.mp this
      exact WithBot.coe_le_coe.mpr hsup

/-- Every regular local ring `S` of dimension `d = (maximalIdeal S).spanFinrank` is an integral
domain and every finitely generated `S`-module satisfies `HasFFR S M d`. -/
lemma regular_local_domain_and_hasFFR :
    ∀ (d : ℕ) (S : Type) [CommRing S] [IsRegularLocalRing S],
      (maximalIdeal S).spanFinrank = d →
      IsDomain S ∧ ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M],
        HasFFR S M d
  | 0, S, _, _, hd0 => by
      have hm_bot : maximalIdeal S = ⊥ :=
        (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal S).fg_of_isNoetherianRing).mp hd0
      have hfield : IsField S := (IsLocalRing.isField_iff_maximalIdeal_eq (R := S)).mpr hm_bot
      letI : Field S := hfield.toField
      refine ⟨inferInstance, fun M _ _ _ => ?_⟩
      let b := Module.finBasis S M
      exact ⟨Module.finrank S M, ⟨(b.equivFun).symm⟩⟩
  | d + 1, S, _, _, hd => by
      have hm_ne_bot : maximalIdeal S ≠ ⊥ := by
        intro hbot
        have hfin : (maximalIdeal S).spanFinrank = 0 :=
          (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal S).fg_of_isNoetherianRing).mpr hbot
        omega
      have hm_not_le_sq : ¬ maximalIdeal S ≤ maximalIdeal S ^ 2 := by
        intro hle
        have hle' : maximalIdeal S ≤ maximalIdeal S • maximalIdeal S := by
          simpa [sq, smul_eq_mul] using hle
        have hjac : maximalIdeal S ≤ Ideal.jacobson ⊥ := by
          rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact hm_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S)
          (maximalIdeal S) (maximalIdeal S).fg_of_isNoetherianRing hle' hjac)
      have hm_not_le_min : ∀ p ∈ minimalPrimes S, ¬ maximalIdeal S ≤ p := by
        intro p hp hle
        have hp_prime : p.IsPrime := hp.1.1
        have hp_eq : p = maximalIdeal S :=
          le_antisymm (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hle
        -- Then every prime equals maximalIdeal S, so ringKrullDim S = 0
        haveI : Subsingleton (PrimeSpectrum S) := by
          constructor; intro q₁ q₂
          have h1 : q₁.asIdeal = maximalIdeal S := by
            have hle1 : q₁.asIdeal ≤ maximalIdeal S := IsLocalRing.le_maximalIdeal q₁.isPrime.ne_top
            have hge1 : p ≤ q₁.asIdeal := by
              obtain ⟨r, hr_min, hr_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S)) (J := q₁.asIdeal) bot_le
              have hr_le_m : r ≤ maximalIdeal S := IsLocalRing.le_maximalIdeal hr_min.1.1.ne_top
              have hr_eq : p = r := by
                have hpr : p ≤ r := hp.2 ⟨hr_min.1.1, bot_le⟩ (hp_eq ▸ hr_le_m)
                exact le_antisymm hpr (hp_eq ▸ hr_le_m)
              exact hr_eq ▸ hr_le
            exact le_antisymm hle1 (hp_eq ▸ hge1)
          have h2 : q₂.asIdeal = maximalIdeal S := by
            have hle2 : q₂.asIdeal ≤ maximalIdeal S := IsLocalRing.le_maximalIdeal q₂.isPrime.ne_top
            have hge2 : p ≤ q₂.asIdeal := by
              obtain ⟨r, hr_min, hr_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S)) (J := q₂.asIdeal) bot_le
              have hr_le_m : r ≤ maximalIdeal S := IsLocalRing.le_maximalIdeal hr_min.1.1.ne_top
              have hr_eq : p = r := by
                have hpr : p ≤ r := hp.2 ⟨hr_min.1.1, bot_le⟩ (hp_eq ▸ hr_le_m)
                exact le_antisymm hpr (hp_eq ▸ hr_le_m)
              exact hr_eq ▸ hr_le
            exact le_antisymm hle2 (hp_eq ▸ hge2)
          exact PrimeSpectrum.ext (h1.trans h2.symm)
        have hdim0 : ringKrullDim S ≤ 0 := by
          rw [ringKrullDim]
          exact Order.krullDim_nonpos_of_subsingleton
        have hdim : ringKrullDim S = ((d + 1 : ℕ) : WithBot ℕ∞) := by
          rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
        rw [hdim] at hdim0
        have : (d + 1 : ℕ) ≤ 0 := by exact_mod_cast hdim0
        omega
      -- Prime avoidance: pick x ∈ maximalIdeal S outside m^2 and all minimal primes
      have hfin_min : (minimalPrimes S).Finite := minimalPrimes.finite_of_isNoetherianRing S
      let T : Set (Ideal S) := insert (maximalIdeal S ^ 2) (minimalPrimes S)
      have hT_fin : T.Finite := hfin_min.insert _
      have hnot_sub : ¬ ((maximalIdeal S : Set S) ⊆ ⋃ p ∈ T, (p : Set S)) := by
        intro hsub
        rw [Ideal.subset_union_prime_finite hT_fin (maximalIdeal S ^ 2) (maximalIdeal S ^ 2)
          (fun p hp hne _ => by
            rcases Set.mem_insert_iff.mp hp with rfl | hp'
            · exact (hne rfl).elim
            · exact hp'.1.1)] at hsub
        rcases hsub with ⟨p, hp, hle⟩
        rcases Set.mem_insert_iff.mp hp with rfl | hp'
        · exact hm_not_le_sq hle
        · exact hm_not_le_min p hp' hle
      rw [Set.not_subset] at hnot_sub
      obtain ⟨x, hx, hx_not⟩ := hnot_sub
      simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at hx_not
      have hx2 : x ∉ maximalIdeal S ^ 2 := hx_not (maximalIdeal S ^ 2) (Set.mem_insert _ _)
      have hxmin : ∀ p ∈ minimalPrimes S, x ∉ p :=
        fun p hp => hx_not p (Set.mem_insert_of_mem _ hp)
      let I : Ideal S := Ideal.span ({x} : Set S)
      let S' := S ⧸ I
      letI : IsLocalRing S' := isLocalRing_quotient_span_singleton hx
      have hI_ne_top : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : S) ∈ I := htop ▸ Submodule.mem_top
        have hle : I ≤ maximalIdeal S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
        exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one)
      have hkrull_le : ringKrullDim S' + 1 ≤ ringKrullDim S :=
        ringKrullDim_quotient_succ_le_of_notMem_minimalPrimes hx hxmin
      have hkrull_ge : ringKrullDim S ≤ ringKrullDim S' + 1 := by
        have h1 := ringKrullDim_le_ringKrullDim_add_spanFinrank hI_ne_top
        have h2 : (I.spanFinrank : WithBot ℕ∞) ≤ 1 := by
          have h2' : I.spanFinrank ≤ 1 := by
            simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
          exact_mod_cast h2'
        exact h1.trans (add_le_add le_rfl h2)
      have hdimS : ringKrullDim S = ((d + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
      have hdimS' : ringKrullDim S' = (d : WithBot ℕ∞) := by
        have heq : ringKrullDim S' + 1 = ((d + 1 : ℕ) : WithBot ℕ∞) :=
          le_antisymm (hdimS ▸ hkrull_le) (hdimS ▸ hkrull_ge)
        cases h : ringKrullDim S' with
        | bot =>
            exfalso
            rw [h] at heq
            have hbot1 : (⊥ : WithBot ℕ∞) + 1 = ⊥ := rfl
            rw [hbot1] at heq
            exact WithBot.bot_ne_coe heq
        | coe a =>
            cases a with
            | top =>
                exfalso
                have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
                  change (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) = _
                  simp
                rw [h, htop] at heq
                have h1 : (⊤ : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp heq
                exact ENat.top_ne_coe (d + 1) h1
            | coe k =>
                have hk : k + 1 = d + 1 := by
                  have : ((k + 1 : ℕ) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
                    simpa [h] using heq
                  exact_mod_cast this
                have : k = d := by omega
                simp [this]
      have hsf_le : (maximalIdeal S').spanFinrank ≤ d := by
        have h1 : (maximalIdeal S').spanFinrank + 1 ≤ (maximalIdeal S).spanFinrank :=
          spanFinrank_quotient_le_pred hx hx2
        rw [hd] at h1
        exact Nat.le_of_succ_le_succ h1
      haveI hregS' : IsRegularLocalRing S' :=
        IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S' (by rw [hdimS']; exact_mod_cast hsf_le)
      have hsf_eq : (maximalIdeal S').spanFinrank = d := by
        have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S')
        rw [hdimS'] at this
        exact_mod_cast this
      obtain ⟨hdomS', hffrS'⟩ := regular_local_domain_and_hasFFR d S' hsf_eq
      -- Since S' = S ⧸ I is a domain, I is prime; a minimal prime p ≤ I satisfies p = ⊥ by Nakayama
      have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdomS'
      obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S)) (J := I) bot_le
      have hp_prime : p.IsPrime := hp_min.1.1
      have hxp : x ∉ p := hxmin p hp_min
      have hp_le_mul : p ≤ maximalIdeal S • p := by
        intro a ha
        have haI : a ∈ I := hp_le ha
        rw [Ideal.mem_span_singleton] at haI
        rcases haI with ⟨b, rfl⟩
        have hb : b ∈ p := (hp_prime.mem_or_mem ha).resolve_left hxp
        exact Submodule.smul_mem_smul hx hb
      have hp_bot : p = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) p
          p.fg_of_isNoetherianRing hp_le_mul (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
      haveI hdomS : IsDomain S := by
        have hbot_prime : (⊥ : Ideal S).IsPrime := hp_bot ▸ hp_prime
        haveI : Nontrivial S := by
          refine ⟨0, 1, fun h01 => hbot_prime.ne_top ?_⟩
          rw [Ideal.eq_top_iff_one, ← h01]; exact Submodule.zero_mem _
        haveI : NoZeroDivisors S :=
          { eq_zero_or_eq_zero_of_mul_eq_zero := fun {a b} hab => by
              have hmem : a * b ∈ (⊥ : Ideal S) := by rw [Submodule.mem_bot]; exact hab
              rcases hbot_prime.mem_or_mem hmem with ha | hb
              · exact Or.inl ((Submodule.mem_bot S).mp ha)
              · exact Or.inr ((Submodule.mem_bot S).mp hb) }
        exact NoZeroDivisors.to_isDomain S
      have hx_ne : x ≠ 0 := by
        intro h0; subst h0; exact hx2 (Ideal.zero_mem _)
      have hxR : IsSMulRegular S x := fun a b hab => mul_left_cancel₀ hx_ne hab
      refine ⟨hdomS, fun M _ _ _ => ?_⟩
      obtain ⟨n, f, hf⟩ := exists_surj_fin (R := S) (M := M)
      have hxK : IsSMulRegular (LinearMap.ker f) x := by
        intro a b hab; ext i; apply hxR
        exact congrArg (fun q : LinearMap.ker f => q.1 i) hab
      haveI : Module.Finite S (LinearMap.ker f) := inferInstance
      haveI : Module.Finite S' (ModBy x (LinearMap.ker f)) := by
        haveI : Module.Finite S (ModBy x (LinearMap.ker f)) :=
          Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
        exact Module.Finite.of_restrictScalars_finite S S' (ModBy x (LinearMap.ker f))
      have hK_mod : HasFFR S' (ModBy x (LinearMap.ker f)) d := hffrS' (ModBy x (LinearMap.ker f))
      have hK : HasFFR S (LinearMap.ker f) d := HasFFR.lift_nzd hx hxR hxK hK_mod
      exact ⟨n, f, hf, hK⟩

end RegularLocal

-- ============================================================================
-- Part 5: Flat Local Transfer: HasFFR S (S ⊗[R] M) d -> HasFFR R M d
-- ============================================================================

section FlatTransfer

/-- If `R → S` is a local homomorphism of local rings and `M` is finitely generated over `R`
with `Subsingleton (S ⊗[R] M)`, then `Subsingleton M`. -/
lemma subsingleton_of_tensor_subsingleton {R S M : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hsub : Subsingleton (S ⊗[R] M)) : Subsingleton M := by
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  let V := M ⧸ (maximalIdeal R • (⊤ : Submodule R M))
  haveI : Module.Finite R V := Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  haveI : FiniteDimensional (R ⧸ maximalIdeal R) V :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) V
  have hV_sub : Subsingleton V := by
    by_contra hnot
    have hpos : 0 < Module.finrank (R ⧸ maximalIdeal R) V := by
      haveI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hnot
      exact Module.finrank_pos
    let b := Module.finBasis (R ⧸ maximalIdeal R) V
    let i0 : Fin (Module.finrank (R ⧸ maximalIdeal R) V) := ⟨0, hpos⟩
    let φ : V →ₗ[R ⧸ maximalIdeal R] (R ⧸ maximalIdeal R) := b.coord i0
    have hφ_surj : Function.Surjective φ := by
      intro c
      exact ⟨c • b i0, by simp [φ]⟩
    -- Compose M ↠ V ↠ R ⧸ maximalIdeal R and map into S ⧸ maximalIdeal S
    let ψ : M →ₗ[R] (R ⧸ maximalIdeal R) :=
      { toFun := fun x => φ (Submodule.Quotient.mk x)
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun r x => by
          rw [Submodule.Quotient.mk_smul, RingHom.id_apply]
          have hsm : r • (Submodule.Quotient.mk x : V) =
              (Ideal.Quotient.mk (maximalIdeal R) r) • (Submodule.Quotient.mk x : V) := rfl
          rw [hsm, map_smul]; rfl }
    have hψ_surj : Function.Surjective ψ := fun c => by
      obtain ⟨v, hv⟩ := hφ_surj c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact ⟨x, hv⟩
    let kS := S ⧸ maximalIdeal S
    have hmap_m : ∀ r ∈ maximalIdeal R, algebraMap R S r ∈ maximalIdeal S := by
      intro r hr
      by_contra hnot_m
      have hu : IsUnit (algebraMap R S r) := notMem_maximalIdeal.mp hnot_m
      have hr_u : IsUnit r := isUnit_of_map_unit (algebraMap R S) r hu
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hr hr_u)
    let fRS : (R ⧸ maximalIdeal R) →+* kS :=
      Ideal.Quotient.lift (maximalIdeal R)
        ((Ideal.Quotient.mk (maximalIdeal S)).comp (algebraMap R S))
        (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hmap_m r hr))
    let bil : S →ₗ[R] M →ₗ[R] kS :=
      { toFun := fun s =>
          { toFun := fun x => Ideal.Quotient.mk (maximalIdeal S) s * fRS (ψ x)
            map_add' := fun x y => by simp [map_add, mul_add]
            map_smul' := fun r x => by
              rw [RingHom.id_apply, ψ.map_smul]
              have hψr : r • ψ x = Ideal.Quotient.mk (maximalIdeal R) r * ψ x := rfl
              rw [hψr, map_mul]
              have hfr : fRS (Ideal.Quotient.mk (maximalIdeal R) r) =
                  Ideal.Quotient.mk (maximalIdeal S) (algebraMap R S r) := rfl
              rw [hfr]
              have hsm_kS : r • (Ideal.Quotient.mk (maximalIdeal S) s * fRS (ψ x)) =
                  Ideal.Quotient.mk (maximalIdeal S) (algebraMap R S r) *
                    (Ideal.Quotient.mk (maximalIdeal S) s * fRS (ψ x)) :=
                Algebra.smul_def r _
              rw [hsm_kS]
              ring }
        map_add' := fun s₁ s₂ => by
          apply LinearMap.ext; intro x; simp [map_add, add_mul]
        map_smul' := fun r s => by
          apply LinearMap.ext; intro x
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            Algebra.smul_def, map_mul, mul_assoc]
          rfl }
    let Tmap : (S ⊗[R] M) →ₗ[R] kS := TensorProduct.lift bil
    obtain ⟨x0, hx0⟩ := hψ_surj 1
    have h1 : Tmap (1 ⊗ₜ[R] x0) = (1 : kS) := by
      simp [Tmap, bil, hx0]
    have h0 : Tmap (1 ⊗ₜ[R] x0) = 0 := by
      rw [Subsingleton.elim (1 ⊗ₜ[R] x0) 0, map_zero]
    have h10 : (1 : kS) = 0 := h1.symm.trans h0
    exact zero_ne_one h10.symm
  have hle : (⊤ : Submodule R M) ≤ (maximalIdeal R) • (⊤ : Submodule R M) := by
    intro x _
    have h0 : (Submodule.Quotient.mk x : V) = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hjac : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hbot : (⊤ : Submodule R M) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤
      (Module.Finite.fg_top (R := R) (M := M)) hle hjac
  constructor; intro a b
  have ha : a ∈ (⊥ : Submodule R M) := by rw [← hbot]; trivial
  have hb : b ∈ (⊥ : Submodule R M) := by rw [← hbot]; trivial
  rw [(Submodule.mem_bot R).mp ha, (Submodule.mem_bot R).mp hb]

/-- For a flat `R`-algebra `S` and a surjection `f : (Fin n → R) →ₗ[R] M`,
the base-changed map `fS : (Fin n → S) →ₗ[S] (S ⊗[R] M)` is surjective with
`S ⊗[R] (LinearMap.ker f) ≃ₗ[S] LinearMap.ker fS`. -/
noncomputable def baseChangeFinMap {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {n : ℕ} (f : (Fin n → R) →ₗ[R] M) :
    (Fin n → S) →ₗ[S] (S ⊗[R] M) :=
  Fintype.linearCombination S (fun i => (1 : S) ⊗ₜ[R] f (Pi.single i 1))

noncomputable def finTensorEquiv (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    (S ⊗[R] (Fin n → R)) ≃ₗ[S] (Fin n → S) := by
  let bil : S →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → S) :=
    { toFun := fun s =>
        { toFun := fun v i => s * algebraMap R S (v i)
          map_add' := fun u v => by ext i; simp [map_add, mul_add]
          map_smul' := fun r v => by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul]
            ring }
      map_add' := fun s₁ s₂ => by
        apply LinearMap.ext; intro v; funext i
        change (s₁ + s₂) * algebraMap R S (v i) = s₁ * algebraMap R S (v i) + s₂ * algebraMap R S (v i)
        ring
      map_smul' := fun r s => by
        apply LinearMap.ext; intro v; funext i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          RingHom.id_apply, Algebra.smul_def, mul_assoc] }
  let toF : (S ⊗[R] (Fin n → R)) →ₗ[S] (Fin n → S) :=
    { toFun := TensorProduct.lift bil
      map_add' := (TensorProduct.lift bil).map_add
      map_smul' := fun c t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul s v =>
            ext i
            change (c * s) * algebraMap R S (v i) = c * (s * algebraMap R S (v i))
            ring
        | add t₁ t₂ ih₁ ih₂ =>
            rw [smul_add, map_add, map_add, ih₁, ih₂, smul_add] }
  let invF : (Fin n → S) →ₗ[S] (S ⊗[R] (Fin n → R)) :=
    Fintype.linearCombination S (fun i : Fin n => (1 : S) ⊗ₜ[R] Pi.single i (1 : R))
  refine LinearEquiv.ofLinear toF invF ?_ ?_
  · apply LinearMap.ext; intro v; ext j
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    simp only [invF, Fintype.linearCombination_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · change v j * ((1 : S) * algebraMap R S (Pi.single (M := fun _ => R) j (1 : R) j)) = v j
      simp
    · intro i _ hij
      change v i * ((1 : S) * algebraMap R S (Pi.single (M := fun _ => R) i (1 : R) j)) = 0
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · apply LinearMap.ext; intro t
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
          ext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        change invF (fun i => s * algebraMap R S (v i)) = s ⊗ₜ[R] v
        dsimp only [invF]
        rw [Fintype.linearCombination_apply]
        conv_rhs => rw [hv, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        congr 1
        simp [Algebra.smul_def, mul_comm]
    | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, map_add, ih₁, ih₂]

lemma finTensorEquiv_tmul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (s : S) (v : Fin n → R) (i : Fin n) :
    finTensorEquiv R S n (s ⊗ₜ[R] v) i = s * algebraMap R S (v i) := rfl

lemma baseChangeFinMap_comp_equiv {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {n : ℕ} (f : (Fin n → R) →ₗ[R] M) :
    (baseChangeFinMap (S := S) f).comp (finTensorEquiv R S n).toLinearMap =
      LinearMap.baseChange S f := by
  apply LinearMap.ext; intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
      have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [baseChangeFinMap, Fintype.linearCombination_apply]
      conv_rhs => rw [hv, map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [finTensorEquiv_tmul, map_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
      simp [Algebra.smul_def, mul_comm]
  | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]

lemma baseChangeFinMap_surjective {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {n : ℕ} {f : (Fin n → R) →ₗ[R] M}
    (hf : Function.Surjective f) : Function.Surjective (baseChangeFinMap (S := S) f) := by
  have h1 : Function.Surjective (LinearMap.baseChange S f) := LinearMap.lTensor_surjective S hf
  rw [← baseChangeFinMap_comp_equiv] at h1
  exact Function.Surjective.of_comp h1

noncomputable def kerBaseChangeEquiv {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [AddCommGroup M] [Module R M] {n : ℕ} (f : (Fin n → R) →ₗ[R] M) :
    (S ⊗[R] LinearMap.ker f) ≃ₗ[S] LinearMap.ker (baseChangeFinMap (S := S) f) := by
  let inc : LinearMap.ker f →ₗ[R] (Fin n → R) := (LinearMap.ker f).subtype
  have hinj_inc : Function.Injective inc := Subtype.val_injective
  have hex_R : Function.Exact inc f := LinearMap.exact_subtype_ker_map f
  have hinj_S : Function.Injective (LinearMap.baseChange S inc) :=
    Module.Flat.lTensor_preserves_injective_linearMap inc hinj_inc
  have hex_S : Function.Exact (LinearMap.baseChange S inc) (LinearMap.baseChange S f) :=
    Module.Flat.lTensor_exact S hex_R
  let g : (S ⊗[R] LinearMap.ker f) →ₗ[S] (Fin n → S) :=
    (finTensorEquiv R S n).toLinearMap.comp (LinearMap.baseChange S inc)
  have hg_inj : Function.Injective g := (finTensorEquiv R S n).injective.comp hinj_S
  have hg_range : LinearMap.range g = LinearMap.ker (baseChangeFinMap (S := S) f) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, g, LinearMap.comp_apply]
    constructor
    · rintro ⟨t, rfl⟩
      have h0 : LinearMap.baseChange S f (LinearMap.baseChange S inc t) = 0 :=
        hex_S.apply_apply_eq_zero t
      have hcomp := LinearMap.congr_fun (baseChangeFinMap_comp_equiv (S := S) f) (LinearMap.baseChange S inc t)
      simpa [h0] using hcomp
    · intro hv
      let u := (finTensorEquiv R S n).symm v
      have hu : LinearMap.baseChange S f u = 0 := by
        have hcomp := LinearMap.congr_fun (baseChangeFinMap_comp_equiv (S := S) f) u
        simpa [u, hv] using hcomp.symm
      obtain ⟨t, ht⟩ := (hex_S u).mp hu
      exact ⟨t, by simp [ht, u]⟩
  exact (LinearEquiv.ofInjective g hg_inj).trans (LinearEquiv.ofEq _ _ hg_range)

/-- Flat local descent of `HasFFR`: if `R → S` is flat local (both Noetherian local) and
`M` is f.g. over `R` with `HasFFR S (S ⊗[R] M) d`, then `HasFFR R M d`. -/
lemma HasFFR.of_flat_local {R S : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S] [IsLocalHom (algebraMap R S)] :
    ∀ {d : ℕ} {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasFFR S (S ⊗[R] M) d → HasFFR R M d
  | 0, M, _, _, _, ⟨m, ⟨eS⟩⟩ => by
      obtain ⟨n, f, hf, hmin⟩ := exists_minimal_surj (R := R) (M := M)
      let fS := baseChangeFinMap (S := S) f
      have hfS : Function.Surjective fS := baseChangeFinMap_surjective hf
      -- Since S ⊗ M ≃ Fin m → S is free, fS splits
      have hlift : ∃ s : (S ⊗[R] M) →ₗ[S] (Fin n → S), fS.comp s = LinearMap.id := by
        choose g hg using fun j : Fin m => hfS (eS (Pi.single j 1))
        let q : (Fin m → S) →ₗ[S] (Fin n → S) := Fintype.linearCombination S g
        refine ⟨q.comp eS.symm.toLinearMap, ?_⟩
        apply LinearMap.ext; intro t
        have hcomp : fS.comp q = eS.toLinearMap := by
          apply LinearMap.ext; intro v
          have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : S) := by
            ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
          rw [hv, map_sum, map_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_smul, map_smul, LinearMap.comp_apply]
          simp only [q, linearCombination_single_one, hg j]
          rfl
        have := LinearMap.congr_fun hcomp (eS.symm t)
        simpa using this
      obtain ⟨s, hs⟩ := hlift
      let proj : (Fin n → S) →ₗ[S] LinearMap.ker fS :=
        { toFun := fun v => ⟨v - s (fS v), by
            rw [LinearMap.mem_ker, map_sub]
            have h1 : fS (s (fS v)) = fS v := LinearMap.congr_fun hs (fS v)
            rw [h1, sub_self]⟩
          map_add' := fun a b => by apply Subtype.ext; simp [map_add]; abel
          map_smul' := fun r a => by apply Subtype.ext; simp [map_smul, smul_sub] }
      have hproj_ker : ∀ w : LinearMap.ker fS, proj w.1 = w := fun w => by
        apply Subtype.ext
        change w.1 - s (fS w.1) = w.1
        rw [LinearMap.mem_ker.mp w.2, map_zero, sub_zero]
      haveI : Module.Finite S (LinearMap.ker fS) := inferInstance
      -- Every element of ker fS has all coordinates in maximalIdeal S (image of ker f ⊆ m • ⊤)
      have hmap_m : ∀ r ∈ maximalIdeal R, algebraMap R S r ∈ maximalIdeal S := by
        intro r hr
        by_contra hnot_m
        have hu : IsUnit (algebraMap R S r) := notMem_maximalIdeal.mp hnot_m
        have hr_u : IsUnit r := isUnit_of_map_unit (algebraMap R S) r hu
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hr hr_u)
      have hcoord : ∀ w : LinearMap.ker fS, ∀ i : Fin n, w.1 i ∈ maximalIdeal S := by
        intro w i
        obtain ⟨t, rfl⟩ := (kerBaseChangeEquiv (S := S) f).surjective w
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul c x =>
            change finTensorEquiv R S n (c ⊗ₜ[R] x.1) i ∈ maximalIdeal S
            rw [finTensorEquiv_tmul]
            exact Ideal.mul_mem_left _ c (hmap_m (x.1 i) (hmin x.1 x.2 i))
        | add t₁ t₂ ih₁ ih₂ =>
            rw [map_add]
            exact Ideal.add_mem _ ih₁ ih₂
      have hle : (⊤ : Submodule S (LinearMap.ker fS)) ≤
          (maximalIdeal S) • (⊤ : Submodule S (LinearMap.ker fS)) := by
        intro w _
        have hw_eq : w.1 = ∑ i : Fin n, w.1 i • Pi.single i (1 : S) := by
          ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        have hpw : w = ∑ i : Fin n, w.1 i • proj (Pi.single i 1) := by
          conv_lhs => rw [← hproj_ker w, hw_eq, map_sum]
          refine Finset.sum_congr rfl (fun i _ => by rw [map_smul])
        rw [hpw]
        exact Submodule.sum_mem _ (fun i _ =>
          Submodule.smul_mem_smul (hcoord w i) Submodule.mem_top)
      have hbot : (⊤ : Submodule S (LinearMap.ker fS)) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) ⊤
          (Module.Finite.fg_top (R := S) (M := LinearMap.ker fS)) hle
          (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
      haveI hsub_kerS : Subsingleton (LinearMap.ker fS) := by
        constructor; intro a b
        have ha : a ∈ (⊥ : Submodule S (LinearMap.ker fS)) := by rw [← hbot]; trivial
        have hb : b ∈ (⊥ : Submodule S (LinearMap.ker fS)) := by rw [← hbot]; trivial
        rw [(Submodule.mem_bot S).mp ha, (Submodule.mem_bot S).mp hb]
      haveI hsub_ten : Subsingleton (S ⊗[R] LinearMap.ker f) :=
        (kerBaseChangeEquiv (S := S) f).toEquiv.subsingleton
      haveI : Module.Finite R (LinearMap.ker f) := inferInstance
      haveI hsub_ker : Subsingleton (LinearMap.ker f) :=
        subsingleton_of_tensor_subsingleton (S := S) hsub_ten
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)
      exact ⟨n, ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf⟩⟩⟩
  | d + 1, M, _, _, _, hSM => by
      obtain ⟨n, f, hf⟩ := exists_surj_fin (R := R) (M := M)
      let fS := baseChangeFinMap (S := S) f
      have hfS : Function.Surjective fS := baseChangeFinMap_surjective hf
      have hkerS : HasFFR S (LinearMap.ker fS) d := HasFFR.ker_of_surj fS hfS hSM
      have hten : HasFFR S (S ⊗[R] LinearMap.ker f) d :=
        hkerS.of_equiv (kerBaseChangeEquiv (S := S) f).symm
      haveI : Module.Finite R (LinearMap.ker f) := inferInstance
      exact ⟨n, f, hf, HasFFR.of_flat_local hten⟩

end FlatTransfer

-- ============================================================================
-- Part 6: Serre's Theorem: HasFFR R (R ⧸ maximalIdeal R) d -> IsRegularLocalRing R
-- ============================================================================

section SerreTheorem

/-- If `M` has `HasFFR R M d` and is NOT finite free (`¬ HasFFR R M 0`), then no nonzero
element `u ∈ R` can annihilate `maximalIdeal R`. -/
lemma eq_zero_of_mul_maximalIdeal_eq_zero {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ {d : ℕ} {M : Type} [AddCommGroup M] [Module R M],
      HasFFR R M d → ¬ HasFFR R M 0 →
      ∀ u : R, (∀ a ∈ maximalIdeal R, a * u = 0) → u = 0
  | 0, _, _, _, h0, hnot, _, _ => (hnot h0).elim
  | d + 1, M, _, _, hM, hnot, u, hu => by
      haveI : Module.Finite R M := hM.finite
      obtain ⟨n, f, hf, hmin⟩ := exists_minimal_surj (R := R) (M := M)
      have hker : HasFFR R (LinearMap.ker f) d := HasFFR.ker_of_surj f hf hM
      by_cases hker0 : HasFFR R (LinearMap.ker f) 0
      · rcases hker0 with ⟨r, ⟨e⟩⟩
        cases hr : r with
        | zero =>
            -- ker f = 0, so f is an iso, contradicting hnot
            haveI : Subsingleton (LinearMap.ker f) := by
              haveI : Subsingleton (Fin r → R) := by rw [hr]; infer_instance
              exact e.symm.toEquiv.subsingleton
            have hf_inj : Function.Injective f := by
              rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
              intro x hx
              exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)
            exact (hnot ⟨n, ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf⟩⟩⟩).elim
        | succ r' =>
            let i0 : Fin r := hr ▸ (0 : Fin (r' + 1))
            let w : LinearMap.ker f := e (Pi.single i0 1)
            have huw : u • w = 0 := by
              ext j
              change u * w.1 j = 0
              rw [mul_comm]
              exact hu (w.1 j) (hmin w.1 w.2 j)
            have he_zero : u • Pi.single i0 (1 : R) = 0 := by
              apply e.injective
              rw [map_smul, map_zero]
              exact huw
            have hcoord := congrFun he_zero i0
            simpa using hcoord
      · exact eq_zero_of_mul_maximalIdeal_eq_zero hker hker0 u hu

/-- Kaplansky's direct summand lemma: if `x ∈ maximalIdeal R \ maximalIdeal R ^ 2`, then
`R ⧸ maximalIdeal R` is a direct summand of `ModBy x (maximalIdeal R)` as an `R ⧸ (x)`-module. -/
lemma exists_retract_residueField_modBy {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    let I : Ideal R := Ideal.span ({x} : Set R)
    let R' := R ⧸ I
    let m := maximalIdeal R
    letI : IsLocalRing R' := isLocalRing_quotient_span_singleton hx
    ∃ (p : ModBy x m →ₗ[R'] (R' ⧸ maximalIdeal R'))
      (s : (R' ⧸ maximalIdeal R') →ₗ[R'] ModBy x m),
      p.comp s = LinearMap.id := by
  let I : Ideal R := Ideal.span ({x} : Set R)
  let R' := R ⧸ I
  let m := maximalIdeal R
  letI : IsLocalRing R' := isLocalRing_quotient_span_singleton hx
  let k := R ⧸ m
  let V := m ⧸ (m • (⊤ : Submodule R m))
  haveI : Module.Finite R (maximalIdeal R) :=
    Module.Finite.iff_fg.mpr (maximalIdeal R).fg_of_isNoetherianRing
  haveI : Module.Finite R (CotangentSpace R) :=
    Module.Finite.of_surjective (Ideal.toCotangent (maximalIdeal R))
      (Ideal.toCotangent_surjective (maximalIdeal R))
  haveI : FiniteDimensional (ResidueField R) (CotangentSpace R) :=
    Module.Finite.of_restrictScalars_finite R (ResidueField R) (CotangentSpace R)
  let v0 : CotangentSpace R := Ideal.toCotangent (maximalIdeal R) ⟨x, hx⟩
  have hv0 : v0 ≠ 0 := by
    intro h0
    have hmem : (⟨x, hx⟩ : maximalIdeal R) ∈
        (maximalIdeal R) • (⊤ : Submodule R (maximalIdeal R)) :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    have hsub : ∀ z : maximalIdeal R, z ∈ (maximalIdeal R) • (⊤ : Submodule R (maximalIdeal R)) →
        (z : R) ∈ maximalIdeal R ^ 2 := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun a ha b _ => ?_) (fun a b iha ihb => ?_)
      · rw [sq]; exact Ideal.mul_mem_mul ha b.2
      · exact (maximalIdeal R ^ 2).add_mem iha ihb
    exact hx2 (hsub ⟨x, hx⟩ hmem)
  -- Pick a ResidueField R-linear functional φ : CotangentSpace R →ₗ[ResidueField R] ResidueField R with φ v0 = 1
  obtain ⟨φ, hφ⟩ : ∃ φ : CotangentSpace R →ₗ[ResidueField R] ResidueField R, φ v0 = 1 := by
    let L : Submodule (ResidueField R) (CotangentSpace R) :=
      Submodule.span (ResidueField R) ({v0} : Set (CotangentSpace R))
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
    let projL : CotangentSpace R →ₗ[ResidueField R] L := L.linearProjOfIsCompl W hW
    let eL : L ≃ₗ[ResidueField R] ResidueField R :=
      (LinearEquiv.toSpanNonzeroSingleton (ResidueField R) (CotangentSpace R) v0 hv0).symm
    refine ⟨eL.toLinearMap.comp projL, ?_⟩
    have hv0L : (⟨v0, Submodule.subset_span rfl⟩ : L) =
        LinearEquiv.toSpanNonzeroSingleton (ResidueField R) (CotangentSpace R) v0 hv0 1 := by
      ext; simp
    change eL (projL v0) = 1
    have hproj_v0 : projL v0 = ⟨v0, Submodule.subset_span rfl⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW ⟨v0, Submodule.subset_span rfl⟩
    rw [hproj_v0, hv0L]
    exact eL.apply_symm_apply 1
  -- Equivalence between ResidueField R and k' = R' ⧸ maximalIdeal R'
  let k' := R' ⧸ maximalIdeal R'
  have hm' : maximalIdeal R' = (maximalIdeal R).map (Ideal.Quotient.mk I) :=
    maximalIdeal_quotient_span_singleton hx
  let toK' : ResidueField R →+* k' :=
    Ideal.Quotient.lift (maximalIdeal R)
      ((Ideal.Quotient.mk (maximalIdeal R')).comp (Ideal.Quotient.mk I))
      (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hm' ▸ Ideal.mem_map_of_mem _ hr))
  -- Build R-linear map maximalIdeal R →ₗ[R] k' vanishing on x • maximalIdeal R
  let pR : maximalIdeal R →ₗ[R] k' :=
    { toFun := fun z => toK' (φ (Ideal.toCotangent (maximalIdeal R) z))
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r a => by
        change toK' (φ (Ideal.toCotangent (maximalIdeal R) (r • a))) =
          Ideal.Quotient.mk (maximalIdeal R') (Ideal.Quotient.mk I r) *
            toK' (φ (Ideal.toCotangent (maximalIdeal R) a))
        rw [map_smul]
        have hsm : r • Ideal.toCotangent (maximalIdeal R) a =
            (residue R r) • Ideal.toCotangent (maximalIdeal R) a := rfl
        rw [hsm, map_smul, smul_eq_mul, map_mul]
        rfl }
  have hpR_ker : I • (⊤ : Submodule R m) ≤ LinearMap.ker pR := by
    intro z hz
    rw [mem_span_singleton_smul_top] at hz
    rcases hz with ⟨y, rfl⟩
    rw [LinearMap.mem_ker, map_smul]
    change Ideal.Quotient.mk (maximalIdeal R') (Ideal.Quotient.mk I x) * pR y = 0
    have hx0 : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hx0, map_zero, zero_mul]
  let pDescR : ModBy x m →ₗ[R] k' := Submodule.liftQ _ pR hpR_ker
  let p : ModBy x m →ₗ[R'] k' :=
    { toFun := pDescR
      map_add' := pDescR.map_add
      map_smul' := fun r' q => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
        exact pDescR.map_smul r q }
  -- Build section s : k' →ₗ[R'] ModBy x m sending mk (mk r) ↦ mk (r • ⟨x, hx⟩)
  let sR : R' →ₗ[R'] ModBy x m :=
    { toFun := fun r' => r' • (Submodule.Quotient.mk ⟨x, hx⟩ : ModBy x m)
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
  have hsR_ker : maximalIdeal R' ≤ LinearMap.ker sR := by
    intro r' hr'
    rw [hm', Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hr'
    rcases hr' with ⟨r, hr, rfl⟩
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (r • (⟨x, hx⟩ : m)) : ModBy x m) = 0
    rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top]
    refine ⟨⟨r, hr⟩, ?_⟩
    ext; change r * x = x * r; ring
  let s : k' →ₗ[R'] ModBy x m := Submodule.liftQ (maximalIdeal R') sR hsR_ker
  refine ⟨p, s, ?_⟩
  apply LinearMap.ext
  intro q
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
  change p (Ideal.Quotient.mk I r • (Submodule.Quotient.mk ⟨x, hx⟩ : ModBy x m)) =
    Ideal.Quotient.mk (maximalIdeal R') (Ideal.Quotient.mk I r)
  rw [map_smul]
  have hp1 : p (Submodule.Quotient.mk ⟨x, hx⟩ : ModBy x m) = 1 := by
    change toK' (φ v0) = 1
    rw [hφ, map_one]
  rw [hp1]
  change Ideal.Quotient.mk (maximalIdeal R') (Ideal.Quotient.mk I r) * 1 = _
  rw [mul_one]

/-- Serre's theorem (finite free resolution of the residue field implies regularity). -/
lemma isRegularLocalRing_of_hasFFR_residueField :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      HasFFR R (R ⧸ maximalIdeal R) d → IsRegularLocalRing R
  | 0, R, _, _, _, ⟨n, ⟨e⟩⟩ => by
      have hm_bot : maximalIdeal R = ⊥ := by
        cases hn : n with
        | zero =>
            haveI : Subsingleton (Fin n → R) := by rw [hn]; infer_instance
            haveI : Subsingleton (R ⧸ maximalIdeal R) := e.symm.toEquiv.subsingleton
            have h10 : (1 : R ⧸ maximalIdeal R) = 0 := Subsingleton.elim _ _
            exact (zero_ne_one h10.symm).elim
        | succ m =>
            ext a
            simp only [Submodule.mem_bot]
            constructor
            · intro ha
              let i0 : Fin n := hn ▸ (0 : Fin (m + 1))
              have h0 : a • e (Pi.single i0 1) = 0 := by
                have hq : Ideal.Quotient.mk (maximalIdeal R) a = 0 :=
                  Ideal.Quotient.eq_zero_iff_mem.mpr ha
                change Ideal.Quotient.mk (maximalIdeal R) a * e (Pi.single i0 1) = 0
                rw [hq, zero_mul]
              have he0 : a • Pi.single i0 (1 : R) = 0 := e.injective (by rw [map_smul, h0, map_zero])
              simpa using congrFun he0 i0
            · rintro rfl; exact Ideal.zero_mem _
      have hfield : IsField R := (IsLocalRing.isField_iff_maximalIdeal_eq (R := R)).mpr hm_bot
      letI : Field R := hfield.toField
      exact inferInstance
  | d + 1, R, _, _, _, hR => by
      by_cases hm_bot : maximalIdeal R = ⊥
      · have hfield : IsField R := (IsLocalRing.isField_iff_maximalIdeal_eq (R := R)).mpr hm_bot
        letI : Field R := hfield.toField
        exact inferInstance
      · by_cases h0 : HasFFR R (R ⧸ maximalIdeal R) 0
        · exact isRegularLocalRing_of_hasFFR_residueField 0 R h0
        · -- maximalIdeal R is not contained in m^2 or any associated prime of R
          have hm_not_le_sq : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
            intro hle
            have hle' : maximalIdeal R ≤ maximalIdeal R • maximalIdeal R := by
              simpa [sq, smul_eq_mul] using hle
            exact hm_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R)
              (maximalIdeal R) (maximalIdeal R).fg_of_isNoetherianRing hle'
              (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]))
          have hm_not_le_ass : ∀ p ∈ associatedPrimes R R, ¬ maximalIdeal R ≤ p := by
            intro p hp hle
            have hp_prime : p.IsPrime := hp.1
            have hp_eq : p = maximalIdeal R :=
              le_antisymm (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hle
            obtain ⟨u, hu⟩ := hp.2
            have hu_ne : u ≠ 0 := by
              intro h0u; subst h0u
              have htop : p = ⊤ := by
                rw [hu, Ideal.eq_top_iff_one]
                refine ⟨1, ?_⟩
                simp [Submodule.mem_colon_singleton]
              exact hp_prime.ne_top htop
            -- Since maximalIdeal R = (⊥.colon {u}).radical is f.g., (maximalIdeal R)^N * u = 0 for some N
            have hexN : ∃ N : ℕ, ∀ a ∈ maximalIdeal R ^ N, a * u = 0 := by
              have hle_rad : maximalIdeal R ≤ ((⊥ : Ideal R).colon ({u} : Set R)).radical := by
                rw [← hu, hp_eq]
              obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle_rad
                (maximalIdeal R).fg_of_isNoetherianRing
              refine ⟨N, fun a ha => ?_⟩
              have hmem : a • u ∈ (⊥ : Ideal R) := (Submodule.mem_colon_singleton).mp (hN ha)
              exact (Submodule.mem_bot R).mp hmem
            classical
            let N := Nat.find hexN
            have hN : ∀ a ∈ maximalIdeal R ^ N, a * u = 0 := Nat.find_spec hexN
            cases hN0 : N with
            | zero =>
                have h1 : (1 : R) * u = 0 := hN 1 (by rw [hN0, pow_zero, Ideal.one_eq_top]; trivial)
                exact hu_ne (by simpa using h1)
            | succ k =>
                have hk_not : ¬ ∀ a ∈ maximalIdeal R ^ k, a * u = 0 :=
                  Nat.find_min hexN (by omega)
                push_neg at hk_not
                obtain ⟨b, hb, hbu⟩ := hk_not
                have hv_ann : ∀ a ∈ maximalIdeal R, a * (b * u) = 0 := by
                  intro a ha
                  have hab : a * b ∈ maximalIdeal R ^ N := by
                    rw [hN0, pow_succ']
                    exact Ideal.mul_mem_mul ha hb
                  rw [← mul_assoc]
                  exact hN (a * b) hab
                exact hbu (eq_zero_of_mul_maximalIdeal_eq_zero hR h0 (b * u) hv_ann)
          have hfin_ass : (associatedPrimes R R).Finite := associatedPrimes.finite R R
          let T : Set (Ideal R) := insert (maximalIdeal R ^ 2) (associatedPrimes R R)
          have hT_fin : T.Finite := hfin_ass.insert _
          have hnot_sub : ¬ ((maximalIdeal R : Set R) ⊆ ⋃ p ∈ T, (p : Set R)) := by
            intro hsub
            rw [Ideal.subset_union_prime_finite hT_fin (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
              (fun p hp hne _ => by
                rcases Set.mem_insert_iff.mp hp with rfl | hp'
                · exact (hne rfl).elim
                · exact hp'.1)] at hsub
            rcases hsub with ⟨p, hp, hle⟩
            rcases Set.mem_insert_iff.mp hp with rfl | hp'
            · exact hm_not_le_sq hle
            · exact hm_not_le_ass p hp' hle
          rw [Set.not_subset] at hnot_sub
          obtain ⟨x, hx, hx_not⟩ := hnot_sub
          simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at hx_not
          have hx2 : x ∉ maximalIdeal R ^ 2 := hx_not (maximalIdeal R ^ 2) (Set.mem_insert _ _)
          have hx_nzd : x ∈ nonZeroDivisors R := by
            by_contra hnot_nzd
            have hmem : x ∈ (nonZeroDivisors R : Set R)ᶜ := hnot_nzd
            rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at hmem
            simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem
            rcases hmem with ⟨p, hp, hxp⟩
            exact hx_not p (Set.mem_insert_of_mem _ hp) hxp
          have hxR : IsSMulRegular R x := by
            intro a b hab
            have h0 : (a - b) * x = 0 := by rw [sub_mul, sub_eq_zero, mul_comm a x, mul_comm b x]; exact hab
            have hba : a - b = 0 := (mem_nonZeroDivisors_iff.mp hx_nzd).2 (a - b) h0
            exact sub_eq_zero.mp hba
          -- From HasFFR R (R ⧸ m) (d + 1), get HasFFR R m d via surjection (Fin 1 → R) ↠ R ⧸ m
          let qMap : (Fin 1 → R) →ₗ[R] (R ⧸ maximalIdeal R) :=
            { toFun := fun v => Ideal.Quotient.mk (maximalIdeal R) (v 0)
              map_add' := fun a b => by simp [map_add]
              map_smul' := fun r a => by simp [map_mul]; rfl }
          have hq_surj : Function.Surjective qMap := fun y => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨fun _ => r, rfl⟩
          have hker_m : HasFFR R (LinearMap.ker qMap) d := HasFFR.ker_of_surj qMap hq_surj hR
          let em : LinearMap.ker qMap ≃ₗ[R] maximalIdeal R :=
            { toFun := fun v => ⟨v.1 0, Ideal.Quotient.eq_zero_iff_mem.mp v.2⟩
              map_add' := fun a b => by ext; rfl
              map_smul' := fun r a => by ext; rfl
              invFun := fun a => ⟨fun _ => a.1, Ideal.Quotient.eq_zero_iff_mem.mpr a.2⟩
              left_inv := fun v => by ext i; fin_cases i; rfl
              right_inv := fun a => by ext; rfl }
          have hm_ffr : HasFFR R (maximalIdeal R) d := hker_m.of_equiv em
          have hxm : IsSMulRegular (maximalIdeal R) x := by
            intro a b hab; ext; apply hxR
            exact congrArg Subtype.val hab
          let I : Ideal R := Ideal.span ({x} : Set R)
          let R' := R ⧸ I
          letI : IsLocalRing R' := isLocalRing_quotient_span_singleton hx
          have hmod_ffr : HasFFR R' (ModBy x (maximalIdeal R)) d := HasFFR.mod_nzd hxR hxm hm_ffr
          obtain ⟨p, s, hps⟩ := exists_retract_residueField_modBy hx hx2
          have hk'_ffr : HasFFR R' (R' ⧸ maximalIdeal R') d :=
            HasFFR.of_retract p s hps hmod_ffr
          haveI hregR' : IsRegularLocalRing R' :=
            isRegularLocalRing_of_hasFFR_residueField d R' hk'_ffr
          -- Lift regularity from R' = R ⧸ (x) back to R
          have hdim_eq : ringKrullDim R' + 1 = ringKrullDim R :=
            ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxR hx
          have hsf_le : (maximalIdeal R).spanFinrank ≤ (maximalIdeal R').spanFinrank + 1 := by
            -- Lift a minimal generating set of maximalIdeal R' plus x
            obtain ⟨t, ht_card, ht_span⟩ : ∃ t : Finset R', t.card = (maximalIdeal R').spanFinrank ∧
                Ideal.span (t : Set R') = maximalIdeal R' := by
              have hfg := (maximalIdeal R').fg_of_isNoetherianRing
              obtain ⟨t, ht_card, ht_span⟩ :=
                Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
              exact ⟨t, ht_card, ht_span⟩
            classical
            choose lift hlift using fun u : R' => Ideal.Quotient.mk_surjective (I := I) u
            let gens : Finset R := insert x (t.image lift)
            have hspan_eq : Ideal.span (gens : Set R) = maximalIdeal R := by
              apply le_antisymm
              · rw [Ideal.span_le]
                intro y hy
                simp only [gens, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
                  Set.mem_image, Finset.mem_coe] at hy
                rcases hy with rfl | ⟨u, hu, rfl⟩
                · exact hx
                · have hu' : u ∈ maximalIdeal R' := ht_span ▸ Ideal.subset_span hu
                  rw [maximalIdeal_quotient_span_singleton hx,
                    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hu'
                  rcases hu' with ⟨r, hr, hr_eq⟩
                  have hdiff : lift u - r ∈ I := Ideal.Quotient.eq.mp (by rw [hlift u, hr_eq])
                  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
                  have := (maximalIdeal R).add_mem hr (hI_le hdiff)
                  simpa using this
              · intro y hy
                have hy' : Ideal.Quotient.mk I y ∈ Ideal.span (t : Set R') := by
                  rw [ht_span, maximalIdeal_quotient_span_singleton hx]
                  exact Ideal.mem_map_of_mem _ hy
                have hsub : ∀ u : R', u ∈ Ideal.span (t : Set R') →
                    ∃ z ∈ Ideal.span (gens : Set R), Ideal.Quotient.mk I z = u := by
                  intro u hu
                  induction hu using Submodule.span_induction with
                  | mem v hv =>
                      refine ⟨lift v, Ideal.subset_span ?_, hlift v⟩
                      simp only [gens, Finset.coe_insert, Finset.coe_image]
                      exact Or.inr ⟨v, hv, rfl⟩
                  | zero => exact ⟨0, Ideal.zero_mem _, map_zero _⟩
                  | add a b _ _ iha ihb =>
                      rcases iha with ⟨za, hza, rfl⟩
                      rcases ihb with ⟨zb, hzb, rfl⟩
                      exact ⟨za + zb, Ideal.add_mem _ hza hzb, map_add _ _ _⟩
                  | smul c a _ iha =>
                      rcases iha with ⟨za, hza, rfl⟩
                      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
                      exact ⟨r * za, Ideal.mul_mem_left _ r hza, map_mul _ _ _⟩
                obtain ⟨z, hz, hzy⟩ := hsub _ hy'
                have hdiff : y - z ∈ I := Ideal.Quotient.eq.mp hzy.symm
                have hx_mem : x ∈ Ideal.span (gens : Set R) :=
                  Ideal.subset_span (by simp [gens])
                have hI_sub : I ≤ Ideal.span (gens : Set R) :=
                  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)
                have := (Ideal.span (gens : Set R)).add_mem hz (hI_sub hdiff)
                simpa using this
            rw [← hspan_eq]
            have h1 : (Ideal.span (gens : Set R)).spanFinrank ≤ (gens : Set R).ncard :=
              Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (gens.finite_toSet)
            have h2 : (gens : Set R).ncard ≤ t.card + 1 := by
              rw [Set.ncard_coe_finset]
              exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
            exact (h1.trans h2).trans (by omega)
          apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R
          rw [← hdim_eq, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R')]
          exact_mod_cast hsf_le

end SerreTheorem

-- ============================================================================
-- Part 7: Global-to-Local Reduction (OMA.solution)
-- ============================================================================

/-- If `A → B` is flat and `q` is a prime of `B` lying over `p` of `A`, then
`Localization.AtPrime q` is flat over `Localization.AtPrime p`. -/
lemma flat_localization_atPrime {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap A B) = p) :
    letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
      (Localization.localRingHom p q (algebraMap A B) hq.symm).toAlgebra
    Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) := by
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Localization.localRingHom p q (algebraMap A B) hq.symm).toAlgebra
  haveI : IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime q) := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    change algebraMap B (Localization.AtPrime q) (algebraMap A B a) =
      Localization.localRingHom p q (algebraMap A B) hq.symm (algebraMap A (Localization.AtPrime p) a)
    exact (Localization.localRingHom_to_map p q (algebraMap A B) hq.symm a).symm
  haveI : Module.Flat B (Localization.AtPrime q) := IsLocalization.flat (Localization.AtPrime q) q.primeCompl
  haveI : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A B (Localization.AtPrime q)
  exact (Module.flat_iff_of_isLocalization (R := A) (S := Localization.AtPrime p)
    (M := Localization.AtPrime q) p.primeCompl).mpr inferInstance

end MO343638Proof

theorem OMA.solution : type_of% @OMA.S_mo_343638.main := by
  intro A B _ _ _ _ _ hinj hfin hflat hregB
  rw [isRegularRing_iff]
  intro p hp
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hker : (⊥ : Ideal B).comap (algebraMap A B) ≤ p := by
    intro a ha
    rw [Ideal.mem_comap, Submodule.mem_bot] at ha
    have ha0 : a = 0 := hinj (by simpa using ha)
    rw [ha0]; exact p.zero_mem
  obtain ⟨q, _, hq_prime, hq_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B) hker
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q
  letI : Algebra R S := (Localization.localRingHom p q (algebraMap A B) hq_comap.symm).toAlgebra
  haveI : IsLocalHom (algebraMap R S) := by
    change IsLocalHom (Localization.localRingHom p q (algebraMap A B) hq_comap.symm)
    infer_instance
  haveI : Module.Flat R S := MO343638Proof.flat_localization_atPrime p q hq_comap
  haveI : IsRegularLocalRing S := hregB.isRegularLocalRing_localization q
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  set d := (IsLocalRing.maximalIdeal S).spanFinrank
  have hffrS : ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M],
      MO343638Proof.HasFFR S M d :=
    (MO343638Proof.regular_local_domain_and_hasFFR d S rfl).2
  haveI : Module.Finite R (R ⧸ IsLocalRing.maximalIdeal R) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  haveI : Module.Finite S (S ⊗[R] (R ⧸ IsLocalRing.maximalIdeal R)) := inferInstance
  have hten : MO343638Proof.HasFFR S (S ⊗[R] (R ⧸ IsLocalRing.maximalIdeal R)) d :=
    hffrS (S ⊗[R] (R ⧸ IsLocalRing.maximalIdeal R))
  have hR : MO343638Proof.HasFFR R (R ⧸ IsLocalRing.maximalIdeal R) d :=
    MO343638Proof.HasFFR.of_flat_local hten
  exact MO343638Proof.isRegularLocalRing_of_hasFFR_residueField d R hR

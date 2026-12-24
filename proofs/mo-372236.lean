import OMAStatements.S_mo_372236

open OMA.S_mo_372236 CategoryTheory AlgebraicGeometry MvPolynomial

namespace OMA.P_mo_372236

universe u

variable {R B : CommRingCat.{u}}

noncomputable def ins (e : R ≃+* B) : (n : ℕ) → P R B n →+* P R B (n+1)
  | 0 => C.comp e.symm.toRingHom
  | n+1 => (rename (ins e n)).toRingHom

lemma ins_base (e : R ≃+* B) (n : ℕ) (r : R) :
    ins e n (base e.toRingHom n r) = base e.toRingHom (n+1) r := by
  cases n with
  | zero => exact congrArg C (e.symm_apply_apply r)
  | succ n => exact rename_C _ _

lemma ins_aug (e : R ≃+* B) (n : ℕ) (x : P R B n) :
    augment e.toRingHom (n+1) (ins e n x) = augment e.toRingHom n x := by
  induction n with
  | zero =>
    change B at x
    change eval₂Hom e.toRingHom (id : B → B) (C (e.symm x)) = x
    rw [eval₂Hom_C]
    exact e.apply_symm_apply x
  | succ n ih =>
    have h : (augment e.toRingHom (n+2)).comp (ins e (n+1)) =
        augment e.toRingHom (n+1) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change eval₂Hom _ _ (rename (ins e n) (C r)) = eval₂Hom _ _ (C r)
        simp
      · intro a
        change eval₂Hom _ _ (rename (ins e n) (X a)) = eval₂Hom _ _ (X a)
        simpa only [rename_X, eval₂Hom_X'] using ih a
    exact RingHom.congr_fun h x

lemma ins_last (e : R ≃+* B) (n : ℕ) (x : P R B n) :
    face e.toRingHom n n (ins e n x) = x := by
  induction n with
  | zero =>
    change B at x
    change eval₂Hom e.toRingHom (id : B → B) (C (e.symm x)) = x
    rw [eval₂Hom_C]
    exact e.apply_symm_apply x
  | succ n ih =>
    change MvPolynomial (P R B n) R at x
    change rename (face e.toRingHom n n) (rename (ins e n) x) = x
    rw [rename_rename, show (face e.toRingHom n n : P R B (n+1) → P R B n) ∘
      ins e n = id from funext ih, rename_id_apply]

lemma ins_face (e : R ≃+* B) (n i : ℕ) (hi : i ≤ n) (x : P R B (n+1)) :
    face e.toRingHom (n+1) i (ins e (n+1) x) =
      ins e n (face e.toRingHom n i x) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    have h : (face e.toRingHom 1 0).comp (ins e 1) =
        (ins e 0).comp (face e.toRingHom 0 0) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change eval₂Hom (base e.toRingHom 1) id (rename (ins e 0) (C r)) =
          ins e 0 (eval₂Hom e.toRingHom (id : B → B) (C r))
        rw [rename_C, eval₂Hom_C, eval₂Hom_C]
        exact (ins_base e 0 r).symm
      · intro a
        change B at a
        let s : B → P R B 1 := ins e 0
        change eval₂Hom (base e.toRingHom 1) id (rename s (X (a : B))) =
          s (eval₂Hom e.toRingHom (id : B → B) (X (a : B)))
        simp only [rename_X, eval₂Hom_X', id_eq]
    exact RingHom.congr_fun h x
  | succ n ih =>
    cases i with
    | zero =>
      have h : (face e.toRingHom (n+2) 0).comp (ins e (n+2)) =
          (ins e (n+1)).comp (face e.toRingHom (n+1) 0) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          change eval₂Hom _ _ (rename (ins e (n+1)) (C r)) =
            ins e (n+1) (eval₂Hom _ _ (C r))
          simpa only [rename_C, eval₂Hom_C] using (ins_base e (n+1) r).symm
        · intro a
          change eval₂Hom _ id (rename (ins e (n+1)) (X a)) =
            ins e (n+1) (eval₂Hom _ id (X a))
          simp
      exact RingHom.congr_fun h x
    | succ i =>
      change MvPolynomial (P R B (n+1)) R at x
      change rename (face e.toRingHom (n+1) i) (rename (ins e (n+1)) x) =
        rename (ins e n) (rename (face e.toRingHom n i) x)
      have he : (face e.toRingHom (n+1) i : P R B (n+2) → P R B (n+1)) ∘ ins e (n+1) =
          (ins e n : P R B n → P R B (n+1)) ∘ face e.toRingHom n i :=
        _root_.funext (ih i (by omega))
      rw [rename_rename, rename_rename, he]

noncomputable def liftL (e : R ≃+* B) (n : ℕ) : L R B n →ₗ[B] L R B (n+1) :=
  Finsupp.lmapDomain B B (ins e n)

lemma jet_ins (e : R ≃+* B) (n : ℕ) (x : P R B (n+1)) :
    (jet e.toRingHom (augment e.toRingHom (n+1)) (ins e (n+1) x)).snd =
      liftL e n (jet e.toRingHom (augment e.toRingHom n) x).snd := by
  have h : (jet e.toRingHom (augment e.toRingHom (n+1))).comp (ins e (n+1)) =
      (TrivSqZeroExt.map (liftL e n)).toRingHom.comp (jet e.toRingHom (augment e.toRingHom n)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change jet e.toRingHom (augment e.toRingHom (n+1)) (rename (ins e n) (C r)) =
        TrivSqZeroExt.map (liftL e n) (jet e.toRingHom (augment e.toRingHom n) (C r))
      rw [rename_C]
      simp only [jet, eval₂Hom_C, RingHom.comp_apply]
      exact (TrivSqZeroExt.map_inl _ _).symm
    · intro a
      change jet e.toRingHom (augment e.toRingHom (n+1)) (rename (ins e n) (X a)) =
        TrivSqZeroExt.map (liftL e n) (jet e.toRingHom (augment e.toRingHom n) (X a))
      rw [rename_X]
      simp only [jet, eval₂Hom_X', map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr]
      rw [ins_aug]
      simp [liftL, Finsupp.mapDomain_single]
  have hx := RingHom.congr_fun h x
  change jet e.toRingHom (augment e.toRingHom (n+1)) (ins e (n+1) x) =
    TrivSqZeroExt.map (liftL e n) (jet e.toRingHom (augment e.toRingHom n) x) at hx
  rw [hx, TrivSqZeroExt.snd_map]

lemma acyclic_equiv (e : R ≃+* B) : Acyclic e.toRingHom := by
  have last (n : ℕ) : (d e.toRingHom n (n+1)).comp (liftL e n) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a b
    simp only [LinearMap.comp_apply, d, liftL, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, LinearMap.id_apply]
    rw [ins_last e n]
  have zero : (d e.toRingHom 0 0).comp (liftL e 0) = 0 := by
    apply Finsupp.lhom_ext
    intro a b
    simp only [LinearMap.comp_apply, liftL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      d, Finsupp.linearCombination_single, LinearMap.zero_apply]
    change b • (jet e.toRingHom (augment e.toRingHom 0) (C (e.symm a))).snd = 0
    rw [jet, eval₂Hom_C]
    exact smul_zero _
  have comm (n i : ℕ) (hi : i ≤ n+1) :
      (d e.toRingHom (n+1) i).comp (liftL e (n+1)) =
        (liftL e n).comp (d e.toRingHom n i) := by
    apply Finsupp.lhom_ext
    intro a b
    cases i with
    | zero =>
      simp only [LinearMap.comp_apply, liftL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        d, Finsupp.linearCombination_single]
      change b • (jet e.toRingHom (augment e.toRingHom (n+1)) (ins e (n+1) a)).snd =
        liftL e n (b • (jet e.toRingHom (augment e.toRingHom n) a).snd)
      rw [jet_ins, map_smul]
    | succ i =>
      simp only [LinearMap.comp_apply, liftL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, d]
      rw [ins_face e n i (by omega)]
  constructor
  · intro z
    exact ⟨liftL e 0 z, LinearMap.congr_fun zero z, LinearMap.congr_fun (last 0) z⟩
  · intro n z hz
    refine ⟨liftL e (n+1) z, fun i hi => ?_, LinearMap.congr_fun (last (n+1)) z⟩
    rw [← LinearMap.comp_apply, comm n i hi, LinearMap.comp_apply, hz i hi, map_zero]

theorem flat_closed_acyclic {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsClosedImmersion g] [Flat g] : Vanishing g := by
  intro x
  have hinj : Function.Injective (g.stalkMap x).hom := by
    algebraize [(g.stalkMap x).hom]
    have : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap g x) (g.toLRSHom.prop x)
    exact ‹RingHom.FaithfullyFlat _›.injective
  exact acyclic_equiv (RingEquiv.ofBijective _ ⟨hinj, g.stalkMap_surjective x⟩)


abbrev Seq := ℕ → ZMod 2

def evZero : Ideal Seq where
  carrier := {x | ∃ N : ℕ, ∀ k ≥ N, x k = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, fun k hk => by
      change a k + b k = 0
      rw [hm k (by omega), hn k (by omega), add_zero]⟩
  smul_mem' := by
    rintro a b ⟨n, hn⟩
    exact ⟨n, fun k hk => by change a k * b k = 0; rw [hn k hk, mul_zero]⟩

lemma evZero_not_fg : ¬ evZero.FG := by
  classical
  rintro ⟨s, hs⟩
  have h : ∀ x ∈ s, ∃ N : ℕ, ∀ k ≥ N, x k = 0 := by
    intro x hx
    have hmem : x ∈ evZero := hs ▸ Submodule.subset_span hx
    exact hmem
  choose N hN using h
  let n := s.attach.sup fun x => N x.1 x.2
  let ev : Seq →+* ZMod 2 :=
    { toFun := fun x => x n
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hle : evZero ≤ RingHom.ker ev := by
    rw [← hs]
    change Ideal.span _ ≤ _
    rw [Ideal.span_le]
    intro x hx
    exact hN x hx n (Finset.le_sup (f := fun y : s => N y.1 y.2) (Finset.mem_attach s ⟨x, hx⟩))
  let z : Seq := fun k => if k = n then 1 else 0
  have hz : z ∈ evZero := ⟨n+1, fun k hk => if_neg (by omega)⟩
  have hzero : z n = 0 := RingHom.mem_ker.mp (hle hz)
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [z] using hzero)

lemma seq_idem (x : Seq) : x * x = x := by
  have h : ∀ a : ZMod 2, a * a = a := by decide
  exact funext fun k => h (x k)

lemma evZero_pure : evZero.Pure := by
  apply Ideal.Pure.of_inf_eq_mul
  intro J _
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro x hx
  rw [← seq_idem x]
  exact Ideal.mul_mem_mul hx.1 hx.2

theorem example_exists :
    ∃ (X Y : Scheme.{0}) (g : X ⟶ Y), IsClosedImmersion g ∧ IsProper g ∧ Flat g ∧
      Vanishing g ∧ ¬ LocallyOfFinitePresentation g := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk evZero)
  let g := Spec.map q
  have hsur : Function.Surjective q := Ideal.Quotient.mk_surjective
  letI : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective q hsur
  letI : Flat g := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    change (algebraMap Seq (Seq ⧸ evZero)).Flat
    exact RingHom.flat_algebraMap_iff.mpr evZero_pure
  refine ⟨_, _, g, inferInstance, inferInstance, inferInstance, flat_closed_acyclic g, ?_⟩
  intro hf
  have hfp : q.hom.FinitePresentation := (LocallyOfFinitePresentation.SpecMap_iff q).mp hf
  letI : Algebra.FinitePresentation Seq (Seq ⧸ evZero) := hfp
  have hk := Algebra.FinitePresentation.ker_fG_of_surjective
    (Ideal.Quotient.mkₐ Seq evZero) Ideal.Quotient.mk_surjective
  rw [Ideal.Quotient.mkₐ_toRingHom, Ideal.mk_ker] at hk
  exact evZero_not_fg hk

end OMA.P_mo_372236

theorem OMA.solution : type_of% @OMA.S_mo_372236.main := by
  constructor
  · intro X Y g hc hf
    exact OMA.P_mo_372236.flat_closed_acyclic g
  · exact OMA.P_mo_372236.example_exists

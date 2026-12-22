import OMAStatements.S_mo_385603
import Mathlib.LinearAlgebra.Quotient.Basic

open OMA.S_mo_385603

private lemma shift_of {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : ∀ n, F n ≤ F (n + 1)) (m : ℕ) (x : F m) :
    shift F hF (DirectSum.of (fun k => F k) m x) =
      DirectSum.of (fun k => F k) (m + 1) (Submodule.inclusion (hF m) x) := by
  change DirectSum.toModule R ℕ (Rees F)
      (fun n => (DirectSum.lof R ℕ (fun k => F k) (n + 1)).comp (Submodule.inclusion (hF n)))
      (DirectSum.lof R ℕ (fun k => F k) m x) = _
  rw [DirectSum.toModule_lof]
  rfl

private lemma shift_apply_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : ∀ n, F n ≤ F (n + 1)) (v : Rees F) :
    shift F hF v 0 = 0 := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of m x =>
    rw [shift_of]
    exact DirectSum.of_eq_of_ne (m + 1) 0 _ (Nat.succ_ne_zero m).symm
  | add v₁ v₂ ih₁ ih₂ =>
    simp [map_add, DirectSum.add_apply, ih₁, ih₂]

private lemma shift_apply_succ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : ∀ n, F n ≤ F (n + 1)) (v : Rees F) (n : ℕ) :
    (shift F hF v (n + 1) : M) = (v n : M) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of m x =>
    rw [shift_of]
    by_cases h : m = n
    · subst h
      simp [DirectSum.of_eq_same]
    · have h' : n + 1 ≠ m + 1 := by omega
      rw [DirectSum.of_eq_of_ne (m + 1) (n + 1) _ h', DirectSum.of_eq_of_ne m n _ (Ne.symm h)]
      simp
  | add v₁ v₂ ih₁ ih₂ =>
    simp [map_add, DirectSum.add_apply, ih₁, ih₂]

private noncomputable def proj {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) :
    Rees F →ₗ[R] (F 0 × DirectSum ℕ (fun n => F (n + 1) ⧸ (F n).submoduleOf (F (n + 1)))) :=
  DirectSum.toModule R ℕ _ fun k =>
    match k with
    | 0 => LinearMap.inl R (F 0) _
    | n + 1 =>
      (LinearMap.inr R (F 0) _).comp
        ((DirectSum.lof R ℕ (fun i => F (i + 1) ⧸ (F i).submoduleOf (F (i + 1))) n).comp
          ((F n).submoduleOf (F (n + 1))).mkQ)

private lemma proj_of_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (x : F 0) :
    proj F (DirectSum.of (fun k => F k) 0 x) = (x, 0) := by
  change proj F (DirectSum.lof R ℕ (fun k => F k) 0 x) = _
  simp [proj, DirectSum.toModule_lof]

private lemma proj_of_succ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (n : ℕ) (x : F (n + 1)) :
    proj F (DirectSum.of (fun k => F k) (n + 1) x) =
      (0, DirectSum.of (fun i => F (i + 1) ⧸ (F i).submoduleOf (F (i + 1))) n
        (Submodule.Quotient.mk x)) := by
  change DirectSum.toModule R ℕ _
      (fun k => match k with
        | 0 => LinearMap.inl R (F 0) _
        | n + 1 =>
          (LinearMap.inr R (F 0) _).comp
            ((DirectSum.lof R ℕ (fun i => F (i + 1) ⧸ (F i).submoduleOf (F (i + 1))) n).comp
              ((F n).submoduleOf (F (n + 1))).mkQ))
      (DirectSum.lof R ℕ (fun k => F k) (n + 1) x) = _
  rw [DirectSum.toModule_lof]
  rfl

private lemma proj_fst {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (v : Rees F) :
    (proj F v).1 = v 0 := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    cases k with
    | zero =>
      rw [proj_of_zero, DirectSum.of_eq_same]
    | succ n =>
      rw [proj_of_succ, DirectSum.of_eq_of_ne (n + 1) 0 _ (Nat.succ_ne_zero n).symm]
  | add v₁ v₂ ih₁ ih₂ =>
    simp [map_add, DirectSum.add_apply, ih₁, ih₂]

private lemma proj_snd {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (v : Rees F) (n : ℕ) :
    (proj F v).2 n = Submodule.Quotient.mk (v (n + 1)) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    cases k with
    | zero =>
      rw [proj_of_zero, DirectSum.of_eq_of_ne 0 (n + 1) _ (Nat.succ_ne_zero n)]
      simp
    | succ m =>
      rw [proj_of_succ]
      by_cases h : m = n
      · subst h
        simp [DirectSum.of_eq_same]
      · have h' : n + 1 ≠ m + 1 := by omega
        rw [DirectSum.of_eq_of_ne m n _ (Ne.symm h), DirectSum.of_eq_of_ne (m + 1) (n + 1) _ h']
        simp
  | add v₁ v₂ ih₁ ih₂ =>
    simp [map_add, DirectSum.add_apply, ih₁, ih₂]

private lemma proj_surjective {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) : Function.Surjective (proj F) := by
  rintro ⟨x₀, g⟩
  suffices h : ∃ w : Rees F, proj F w = (0, g) by
    obtain ⟨w, hw⟩ := h
    refine ⟨DirectSum.of (fun k => F k) 0 x₀ + w, ?_⟩
    rw [map_add, proj_of_zero, hw]
    simp
  induction g using DirectSum.induction_on with
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | of n q =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨DirectSum.of (fun k => F k) (n + 1) y, proj_of_succ F n y⟩
  | add g₁ g₂ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]; simp⟩

private lemma ker_proj_eq_range_shift {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : ∀ n, F n ≤ F (n + 1)) :
    LinearMap.ker (proj F) = LinearMap.range (shift F hF) := by
  ext w
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hw
    have hw0 : w 0 = 0 := by
      have := congrArg Prod.fst hw
      simpa [proj_fst] using this
    have hwn : ∀ n, (w (n + 1) : M) ∈ F n := by
      intro n
      have h1 : (proj F w).2 n = 0 := by
        have := congrArg (fun p => p.2 n) hw
        simpa using this
      rw [proj_snd, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    classical
    let v : Rees F :=
      ∑ n ∈ w.support.image Nat.pred, DirectSum.of (fun k => F k) n ⟨(w (n + 1) : M), hwn n⟩
    refine ⟨v, ?_⟩
    ext k
    cases k with
    | zero =>
      rw [shift_apply_zero, hw0]
    | succ n =>
      rw [shift_apply_succ]
      have hv : v n =
          ∑ m ∈ w.support.image Nat.pred,
            (DirectSum.of (fun k => F k) m ⟨(w (m + 1) : M), hwn m⟩) n :=
        DFinsupp.finsetSum_apply _ _ n
      rw [hv]
      by_cases hn : n ∈ w.support.image Nat.pred
      · rw [Finset.sum_eq_single n]
        · simp [DirectSum.of_eq_same]
        · intro b _ hbn
          exact DirectSum.of_eq_of_ne b n _ (Ne.symm hbn)
        · intro h
          exact absurd hn h
      · have hnot : n + 1 ∉ w.support := fun hmem =>
          hn (Finset.mem_image.mpr ⟨n + 1, hmem, rfl⟩)
        have hzero : w (n + 1) = 0 := by
          simpa [DFinsupp.mem_support_toFun] using hnot
        have hsum : ∑ m ∈ w.support.image Nat.pred,
            (DirectSum.of (fun k => F k) m ⟨(w (m + 1) : M), hwn m⟩) n = 0 :=
          Finset.sum_eq_zero fun m hm =>
            DirectSum.of_eq_of_ne m n _ (fun hmn => hn (hmn ▸ hm))
        rw [hsum, hzero]
        simp
  · rintro ⟨v, rfl⟩
    ext
    · rw [proj_fst, shift_apply_zero]; rfl
    · rename_i n
      rw [proj_snd, Prod.snd_zero, DirectSum.zero_apply, Submodule.Quotient.mk_eq_zero]
      change (shift F hF v (n + 1) : M) ∈ F n
      rw [shift_apply_succ]
      exact (v n).2

theorem OMA.solution : type_of% @OMA.S_mo_385603.main := by
  intro R M _ _ _ F hF
  refine ⟨?_, ?_, ?_⟩
  · let : Module (Polynomial R) (Rees F) :=
      Module.compHom (Rees F) (Polynomial.aeval (shift F hF)).toRingHom
    refine ⟨inferInstance, ?_, ?_⟩
    · intro r v
      change (Polynomial.aeval (shift F hF) (Polynomial.C r)) v = r • v
      simp
    · intro v
      change (Polynomial.aeval (shift F hF) Polynomial.X) v = shift F hF v
      simp
  · intro v₁ v₂ h
    ext n
    have h1 := congrArg (fun u : Rees F => (u (n + 1) : M)) h
    simpa [shift_apply_succ] using h1
  · let f : (Rees F ⧸ LinearMap.range (shift F hF)) →ₗ[R]
        (F 0 × DirectSum ℕ (fun n => F (n + 1) ⧸ (F n).submoduleOf (F (n + 1)))) :=
      Submodule.liftQ (M₂ := F 0 × DirectSum ℕ (fun n => F (n + 1) ⧸ (F n).submoduleOf (F (n + 1))))
        (LinearMap.range (shift F hF)) (proj F)
        (le_of_eq (ker_proj_eq_range_shift F hF).symm)
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [Submodule.Quotient.eq]
        have hxy : proj F (x - y) = 0 := by
          rw [map_sub, show proj F x = proj F y from hab]
          exact sub_self (proj F y)
        rw [← ker_proj_eq_range_shift F hF]
        exact hxy
      · intro y
        obtain ⟨x, rfl⟩ := proj_surjective F y
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    exact ⟨LinearEquiv.ofBijective f hf⟩

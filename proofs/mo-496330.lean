import OMAStatements.S_mo_496330
import Mathlib

open OMA.S_mo_496330

private lemma locSubmodule_equiv {R : Type*} [CommRing R] (f : R)
    {M : Type*} [AddCommGroup M] [Module (Localization.Away f) M] [Module R M]
    [IsScalarTower R (Localization.Away f) M]
    (N : Submodule R M)
    (hspan : Submodule.span (Localization.Away f) (N : Set M) = ⊤) :
    ∃ φ : LocalizedModule (Submonoid.powers f) N ≃ₗ[Localization.Away f] M,
      ∀ (n : N) (s : Submonoid.powers f), s.1 • φ (LocalizedModule.mk n s) = n.1 := by
  have hs_unit : ∀ s : Submonoid.powers f,
      IsUnit (algebraMap R (Localization.Away f) s.1) :=
    fun s => IsLocalization.map_units (Localization.Away f) s
  have hcancel_unit : ∀ (w : Submonoid.powers f) (x y : M),
      algebraMap R (Localization.Away f) w.1 • x = algebraMap R (Localization.Away f) w.1 • y →
      x = y := fun w x y h => by
    have h1 := congrArg (fun m => ((((hs_unit w).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • m)) h
    rw [smul_smul, (hs_unit w).val_inv_mul, one_smul,
        smul_smul, (hs_unit w).val_inv_mul, one_smul] at h1
    exact h1
  let fFun : LocalizedModule (Submonoid.powers f) N → M :=
    fun x => LocalizedModule.liftOn x
      (fun p => (((hs_unit p.2).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • p.1.1)
      (by
        intro ⟨n1, s1⟩ ⟨n2, s2⟩ h
        obtain ⟨u, hu⟩ := h
        have hu_eq : u.1 • (s2.1 • n1.1) = u.1 • (s1.1 • n2.1) := by
          have := congrArg Subtype.val hu
          exact this
        have hmul : algebraMap R (Localization.Away f) (u.1 * s2.1 * s1.1) •
            ((((hs_unit s1).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n1.1) =
            algebraMap R (Localization.Away f) (u.1 * s2.1 * s1.1) •
            ((((hs_unit s2).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n2.1) := by
          rw [smul_smul, smul_smul]
          have hL : algebraMap R (Localization.Away f) (u.1 * s2.1 * s1.1) *
              (((hs_unit s1).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) =
              algebraMap R (Localization.Away f) (u.1 * s2.1) := by
            rw [map_mul, mul_assoc, IsUnit.mul_val_inv (hs_unit s1), mul_one]
          have hR : algebraMap R (Localization.Away f) (u.1 * s2.1 * s1.1) *
              (((hs_unit s2).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) =
              algebraMap R (Localization.Away f) (u.1 * s1.1) := by
            rw [show u.1 * s2.1 * s1.1 = u.1 * s1.1 * s2.1 by ring, map_mul, mul_assoc,
              IsUnit.mul_val_inv (hs_unit s2), mul_one]
          rw [hL, hR, algebraMap_smul, algebraMap_smul, mul_smul, mul_smul]
          exact hu_eq
        have hmul' : algebraMap R (Localization.Away f) (u * s2 * s1).1 •
            ((((hs_unit s1).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n1.1) =
            algebraMap R (Localization.Away f) (u * s2 * s1).1 •
            ((((hs_unit s2).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n2.1) := hmul
        exact hcancel_unit (u * s2 * s1) _ _ hmul')
  have hf_mk : ∀ (n : N) (s : Submonoid.powers f),
      fFun (LocalizedModule.mk n s) =
        (((hs_unit s).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n.1 :=
    fun _ _ => rfl
  have hf_spec : ∀ (n : N) (s : Submonoid.powers f), s.1 • fFun (LocalizedModule.mk n s) = n.1 := by
    intro n s
    rw [hf_mk, ← algebraMap_smul (Localization.Away f), smul_smul,
      IsUnit.mul_val_inv (hs_unit s), one_smul]
  have hf_add : ∀ x y, fFun (x + y) = fFun x + fFun y := by
    intro x y
    induction x using LocalizedModule.induction_on with
    | h n1 s1 =>
      induction y using LocalizedModule.induction_on with
      | h n2 s2 =>
        rw [LocalizedModule.mk_add_mk, hf_mk, hf_mk, hf_mk]
        have hu12 : IsUnit (algebraMap R (Localization.Away f) (s1.1 * s2.1)) :=
          hs_unit (s1 * s2)
        exact hcancel_unit (s1 * s2) _ _ (by
          change algebraMap R (Localization.Away f) (s1.1 * s2.1) •
              ((((hu12).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) •
                (s2.1 • n1.1 + s1.1 • n2.1)) =
              algebraMap R (Localization.Away f) (s1.1 * s2.1) •
              ((((hs_unit s1).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n1.1 +
               (((hs_unit s2).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n2.1)
          rw [smul_smul, IsUnit.mul_val_inv hu12, one_smul, smul_add, smul_smul, smul_smul]
          have h1 : algebraMap R (Localization.Away f) (s1.1 * s2.1) *
              (((hs_unit s1).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) =
              algebraMap R (Localization.Away f) s2.1 := by
            rw [mul_comm s1.1 s2.1, map_mul, mul_assoc, IsUnit.mul_val_inv (hs_unit s1), mul_one]
          have h2 : algebraMap R (Localization.Away f) (s1.1 * s2.1) *
              (((hs_unit s2).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) =
              algebraMap R (Localization.Away f) s1.1 := by
            rw [map_mul, mul_assoc, IsUnit.mul_val_inv (hs_unit s2), mul_one]
          rw [h1, h2, algebraMap_smul, algebraMap_smul])
  have hf_smul : ∀ (r : Localization.Away f) (x : LocalizedModule (Submonoid.powers f) N),
      fFun (r • x) = r • fFun x := by
    intro r x
    induction r using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, s⟩
      induction x using LocalizedModule.induction_on with
      | h n t =>
        rw [LocalizedModule.mk_smul_mk, hf_mk, hf_mk]
        have hst := hs_unit (s * t)
        have hL : algebraMap R (Localization.Away f) (s * t).1 *
            (Localization.mk a s *
              (((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f)) =
            algebraMap R (Localization.Away f) a := by
          calc algebraMap R (Localization.Away f) (s * t).1 *
                (Localization.mk a s *
                  (((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f))
              = (algebraMap R (Localization.Away f) s.1 * Localization.mk a s) *
                (algebraMap R (Localization.Away f) t.1 *
                  (((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f)) := by
                  change algebraMap R _ (s.1 * t.1) * _ = _
                  rw [map_mul]; ring
            _ = algebraMap R (Localization.Away f) a * 1 := by
                  rw [IsUnit.mul_val_inv (hs_unit t)]
                  congr 1
                  rw [Localization.mk_eq_mk']
                  exact IsLocalization.mk'_spec' (Localization.Away f) a s
            _ = algebraMap R (Localization.Away f) a := mul_one _
        have hinv_eq : (((hst).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
            algebraMap R (Localization.Away f) a =
            Localization.mk a s *
              (((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) := by
          calc (((hst).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
                algebraMap R (Localization.Away f) a
              = (((hst).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
                (algebraMap R (Localization.Away f) (s * t).1 *
                  (Localization.mk a s *
                    (((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f))) := by
                  rw [hL]
            _ = ((((hst).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
                  algebraMap R (Localization.Away f) (s * t).1) *
                (Localization.mk a s *
                  (((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f)) := by ring
            _ = Localization.mk a s *
                  (((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) := by
                  rw [IsUnit.val_inv_mul hst, one_mul]
        change (((hst).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • (a • n.1) =
          Localization.mk a s • ((((hs_unit t).unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • n.1)
        rw [← algebraMap_smul (Localization.Away f) a n.1, smul_smul, hinv_eq, smul_smul]
  let φlin : LocalizedModule (Submonoid.powers f) N →ₗ[Localization.Away f] M :=
    { toFun := fFun
      map_add' := hf_add
      map_smul' := hf_smul }
  have hbij : Function.Bijective φlin := by
    constructor
    · intro x y hxy
      have hz : φlin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      suffices h0 : x - y = 0 from sub_eq_zero.mp h0
      generalize hsub : x - y = w at hz ⊢
      induction w using LocalizedModule.induction_on with
      | h n s =>
        have hn0 : n.1 = 0 := by
          have := hf_spec n s
          change s.1 • φlin (LocalizedModule.mk n s) = n.1 at this
          rw [hz, smul_zero] at this
          exact this.symm
        have hn : n = 0 := Subtype.ext hn0
        rw [hn, LocalizedModule.zero_mk]
    · intro m
      have hm : m ∈ Submodule.span (Localization.Away f) (N : Set M) := by
        rw [hspan]; trivial
      induction hm using Submodule.span_induction with
      | mem x hx =>
        refine ⟨LocalizedModule.mk ⟨x, hx⟩ 1, ?_⟩
        have := hf_spec ⟨x, hx⟩ 1
        change fFun (LocalizedModule.mk ⟨x, hx⟩ 1) = x
        simpa using this
      | zero => exact ⟨0, map_zero φlin⟩
      | add x y _ _ hx hy =>
        obtain ⟨ux, hux⟩ := hx
        obtain ⟨uy, huy⟩ := hy
        exact ⟨ux + uy, by rw [map_add, hux, huy]⟩
      | smul r x _ hx =>
        obtain ⟨ux, hux⟩ := hx
        exact ⟨r • ux, by rw [map_smul, hux]⟩
  exact ⟨LinearEquiv.ofBijective φlin hbij, hf_spec⟩

theorem OMA.solution : type_of% @OMA.S_mo_496330.main := by
  refine ⟨?_, ?_, ?_⟩
  -- 1. Filtered-union stabilization and extension over D(f)
  · intro R _ f M _ _ _ _ _
    have hdir : Directed (· ≤ ·)
        (fun N : {N : Submodule R M // N.FG} => Submodule.span (Localization.Away f) (N.1 : Set M)) := by
      intro N1 N2
      refine ⟨⟨N1.1 ⊔ N2.1, N1.2.sup N2.2⟩, ?_, ?_⟩
      · exact Submodule.span_mono (fun x hx => Submodule.mem_sup_left hx)
      · exact Submodule.span_mono (fun x hx => Submodule.mem_sup_right hx)
    have hsup : (⨆ N : {N : Submodule R M // N.FG},
        Submodule.span (Localization.Away f) (N.1 : Set M)) = ⊤ := by
      rw [eq_top_iff]
      intro m _
      have hmem : m ∈ Submodule.span (Localization.Away f)
          ((Submodule.span R ({m} : Set M)) : Set M) :=
        Submodule.subset_span (Submodule.subset_span (Set.mem_singleton m))
      exact Submodule.mem_iSup_of_mem ⟨Submodule.span R {m}, Submodule.fg_span_singleton m⟩ hmem
    obtain ⟨s, hs⟩ := (inferInstance : Module.Finite (Localization.Away f) M).fg_top
    let N0 : Submodule R M := Submodule.span R (s : Set M)
    have hN0_fg : N0.FG := ⟨s, rfl⟩
    have hN0_span : Submodule.span (Localization.Away f) (N0 : Set M) = ⊤ := by
      rw [eq_top_iff, ← hs]
      exact Submodule.span_mono fun x hx => Submodule.subset_span hx
    exact ⟨hdir, hsup, N0, hN0_fg, hN0_span, locSubmodule_equiv f N0 hN0_span⟩
  -- 2. Finite-group equivariant extension
  · intro R _ f M _ _ _ _ _ G _ _ ρ σ hσ1 hσmul _ hsemi
    classical
    obtain ⟨s, hs⟩ := (inferInstance : Module.Finite (Localization.Away f) M).fg_top
    let N0 : Submodule R M := Submodule.span R (s : Set M)
    have hN0_fg : N0.FG := ⟨s, rfl⟩
    let actSub : G → Submodule R M := fun g =>
      { carrier := (σ g) '' (N0 : Set M)
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, N0.add_mem ha hb, map_add (σ g) a b⟩
        zero_mem' := ⟨0, N0.zero_mem, map_zero (σ g)⟩
        smul_mem' := by
          rintro r _ ⟨a, ha, rfl⟩
          refine ⟨(ρ g).symm r • a, N0.smul_mem _ ha, ?_⟩
          rw [hsemi g ((ρ g).symm r) a, RingEquiv.apply_symm_apply] }
    have hact_fg : ∀ g : G, (actSub g).FG := fun g => by
      refine ⟨s.image (σ g), ?_⟩
      ext m
      constructor
      · intro hm
        have hsub : Submodule.span R ((s.image (σ g) : Finset M) : Set M) ≤ actSub g := by
          rw [Submodule.span_le]
          intro x hx
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
          obtain ⟨a, ha, rfl⟩ := hx
          exact ⟨a, Submodule.subset_span ha, rfl⟩
        exact hsub hm
      · rintro ⟨a, ha, rfl⟩
        induction ha using Submodule.span_induction with
        | mem x hx =>
          exact Submodule.subset_span (by
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
            exact ⟨x, hx, rfl⟩)
        | zero => simp [map_zero]
        | add x y _ _ hx hy =>
          rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          rw [hsemi g r x]; exact Submodule.smul_mem _ (ρ g r) hx
    let N : Submodule R M := ⨆ g : G, actSub g
    have hN_fg : N.FG := by
      have hfin : ∀ s : Finset G, (⨆ g ∈ s, actSub g).FG := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using Submodule.fg_bot
        | insert g s _ ih =>
          rw [Finset.iSup_insert]
          exact (hact_fg g).sup ih
      simpa [N] using hfin Finset.univ
    have hN_inv : ∀ g m, m ∈ N → σ g m ∈ N := by
      intro g m hm
      have hmap : ∀ h : G, ∀ x ∈ actSub h, σ g x ∈ actSub (g * h) := by
        rintro h _ ⟨a, ha, rfl⟩
        exact ⟨a, ha, hσmul g h a⟩
      have hinv_sub : ∀ x ∈ N, σ g x ∈ N := by
        intro x hx
        induction hx using Submodule.iSup_induction' with
        | mem h y hy =>
          exact Submodule.mem_iSup_of_mem (g * h) (hmap h y hy)
        | zero => simp [map_zero]
        | add y z _ _ hy hz =>
          rw [map_add]; exact N.add_mem hy hz
      exact hinv_sub m hm
    have hN_span : Submodule.span (Localization.Away f) (N : Set M) = ⊤ := by
      rw [eq_top_iff, ← hs]
      refine Submodule.span_mono fun x hx => ?_
      have hx1 : x ∈ actSub 1 := ⟨x, Submodule.subset_span hx, hσ1 x⟩
      exact Submodule.mem_iSup_of_mem (1 : G) hx1
    exact ⟨N, hN_fg, hN_inv, locSubmodule_equiv f N hN_span⟩
  -- 3. F.g. submodule extension from D(f) to E
  · intro R _ f E _ _ F ⟨s, hs⟩
    classical
    have hex : ∀ z : s, ∃ (e : E) (t : Submonoid.powers f),
        z.1 = LocalizedModule.mk e t := fun z => by
      induction z.1 using LocalizedModule.induction_on with
      | h e t => exact ⟨e, t, rfl⟩
    choose ev tv htv using hex
    let t : Finset E := Finset.univ.image ev
    let H : Submodule R E := Submodule.span R (t : Set E)
    refine ⟨H, ⟨t, rfl⟩, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      induction he using Submodule.span_induction with
      | mem x hx =>
        simp only [t, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
        obtain ⟨z, rfl⟩ := hx
        have hzF : z.1 ∈ F := by rw [← hs]; exact Submodule.subset_span z.2
        have hmul : (algebraMap R (Localization.Away f) (tv z).1) • z.1 =
            LocalizedModule.mkLinearMap (Submonoid.powers f) E (ev z) := by
          rw [htv z, algebraMap_smul]
          change (tv z).1 • LocalizedModule.mk (ev z) (tv z) = LocalizedModule.mk (ev z) 1
          rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
          exact ⟨1, by simp; rfl⟩
        rw [← hmul]
        exact F.smul_mem _ hzF
      | zero => simp [map_zero]
      | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ← algebraMap_smul (Localization.Away f)]
        exact F.smul_mem _ hx
    · rw [← hs, Submodule.span_le]
      intro z hz
      have hzt := htv ⟨z, hz⟩
      have heH : ev ⟨z, hz⟩ ∈ H := Submodule.subset_span (by
        simp only [t, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
        exact ⟨⟨z, hz⟩, rfl⟩)
      have hmem_mk : LocalizedModule.mk (ev ⟨z, hz⟩) 1 ∈
          Submodule.span (Localization.Away f)
            ((LocalizedModule.mkLinearMap (Submonoid.powers f) E) '' (H : Set E)) :=
        Submodule.subset_span ⟨ev ⟨z, hz⟩, heH, rfl⟩
      have hinv_all : ∀ w : s,
          (((IsLocalization.map_units (Localization.Away f) (tv w)).unit⁻¹ :
            (Localization.Away f)ˣ) : Localization.Away f) •
            LocalizedModule.mk (ev w) 1 = w.1 := by
        intro w
        have hspec : algebraMap R (Localization.Away f) (tv w).1 •
            LocalizedModule.mk (ev w) (tv w) =
            LocalizedModule.mk (ev w) 1 := by
          rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
          exact ⟨1, by simp; rfl⟩
        have hcancel := congrArg
          (fun u => (((IsLocalization.map_units (Localization.Away f) (tv w)).unit⁻¹ :
            (Localization.Away f)ˣ) : Localization.Away f) • u) hspec
        rw [htv w]
        rw [smul_smul, (IsLocalization.map_units (Localization.Away f) (tv w)).val_inv_mul,
            one_smul] at hcancel
        exact hcancel.symm
      have hz_eq := hinv_all ⟨z, hz⟩
      dsimp only at hz_eq
      rw [← hz_eq]
      exact Submodule.smul_mem _ _ hmem_mk

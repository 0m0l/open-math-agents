import OMAStatements.S_mo_154289

open OMA.S_mo_154289 ValuativeRel

open scoped BigOperators

section

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

private lemma act_mul (ρ : Representation ℂ G V) (g h : G) (v : V) :
    ρ (g * h) v = ρ g (ρ h v) := by simp [Module.End.mul_apply]

private def stabilizer (ρ : Representation ℂ G V) (v : V) : Subgroup G where
  carrier := { g | ρ g v = v }
  one_mem' := by simp
  mul_mem' := by
    change ∀ {a b : G}, ρ a v = v → ρ b v = v → ρ (a * b) v = v
    intro a b ha hb
    rw [act_mul, hb, ha]
  inv_mem' := by
    change ∀ {a : G}, ρ a v = v → ρ a⁻¹ v = v
    exact fun ha => (ρ.inv_apply_eq_iff).mpr ha.symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma average_pair (ρ : Representation ℂ G V)
    (hsmooth : ∀ v, IsOpen (stabilizer ρ v : Set G))
    (A B : Subrepresentation ρ) {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (hxy : x + y ∈ ρ.invariants) :
    ∃ a ∈ A, ∃ b ∈ B, a ∈ ρ.invariants ∧ b ∈ ρ.invariants ∧ a + b = x + y := by
  classical
  let J := stabilizer ρ x ⊓ stabilizer ρ y
  have hopen : IsOpen (J : Set G) := (hsmooth x).inter (hsmooth y)
  let : Finite (G ⧸ J) := J.quotient_finite_of_isOpen hopen
  let : Fintype (G ⧸ J) := Fintype.ofFinite _
  let c : ℂ := (Fintype.card (G ⧸ J) : ℂ)⁻¹
  have hcount : c * (Fintype.card (G ⧸ J) : ℂ) = 1 := by
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let avg : V → V := fun v => c • ∑ q : G ⧸ J, ρ q.out v
  have hfixed : ∀ v, (∀ j ∈ J, ρ j v = v) → avg v ∈ ρ.invariants := by
    intro v hv g
    have hterm (q : G ⧸ J) : ρ (g * q.out) v = ρ (g • q).out v := by
      have hq : (QuotientGroup.mk (g * q.out) : G ⧸ J) =
          QuotientGroup.mk (g • q).out := by
        rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
      have hmem : (g • q).out⁻¹ * (g * q.out) ∈ J :=
        QuotientGroup.eq.mp hq.symm
      simpa only [act_mul, ρ.self_inv_apply] using
        congrArg (ρ (g • q).out) (hv _ hmem)
    change ρ g (c • ∑ q : G ⧸ J, ρ q.out v) = _
    rw [map_smul, map_sum]
    simp_rw [← act_mul, hterm]
    let e : (G ⧸ J) ≃ (G ⧸ J) :=
      ⟨(g • ·), (g⁻¹ • ·), fun q => inv_smul_smul g q, fun q => smul_inv_smul g q⟩
    exact congrArg (c • ·) (e.sum_comp (fun q => ρ q.out v))
  refine ⟨avg x, A.toSubmodule.smul_mem _ ?_, avg y, B.toSubmodule.smul_mem _ ?_,
    hfixed x (fun j hj => hj.1), hfixed y (fun j hj => hj.2), ?_⟩
  · exact A.toSubmodule.sum_mem (fun q _ => A.apply_mem_toSubmodule q.out hx)
  · exact B.toSubmodule.sum_mem (fun q _ => B.apply_mem_toSubmodule q.out hy)
  · change c • (∑ q : G ⧸ J, ρ q.out x) + c • (∑ q : G ⧸ J, ρ q.out y) = _
    rw [← smul_add, ← Finset.sum_add_distrib]
    simp_rw [← map_add, (ρ.mem_invariants _).mp hxy]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcount, one_smul]

end

section

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

private lemma orbit_span_top (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    {v : V} (hv : v ≠ 0) : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤ := by
  let S : Subrepresentation ρ :=
    ⟨Submodule.span ℂ (Set.range fun g => ρ g v), fun g x hx => by
      rw [← Submodule.mem_comap]
      refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range fun h => ρ h v) ≤
        Submodule.comap (ρ g) (Submodule.span ℂ (Set.range fun h => ρ h v))) hx
      rintro _ ⟨h, rfl⟩
      change ρ g (ρ h v) ∈ Submodule.span ℂ (Set.range fun k => ρ k v)
      apply Submodule.subset_span
      exact ⟨g * h, act_mul ρ g h v⟩⟩
  have hm : v ∈ S := by
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  rcases eq_bot_or_eq_top S with h | h
  · rw [h] at hm
    exact (hv ((Submodule.mem_bot ℂ).mp hm)).elim
  · exact congrArg Subrepresentation.toSubmodule h

private lemma restrict_simple (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (hsmooth : ∀ v, IsOpen {g : G | ρ g v = v})
    (H I : Subgroup G) [H.Normal] (hIH : I ≤ H) [CompactSpace I]
    (t : G) (ht : t ∈ Subgroup.normalizer (I : Set G))
    (hgen : ∀ g : G, ∃ (h : H) (j : ℤ), g = h.val * t ^ j)
    (hline : Module.finrank ℂ (Representation.invariants (ρ.comp I.subtype)) = 1) :
    Representation.IsIrreducible (ρ.comp H.subtype) := by
  classical
  let L := Representation.invariants (ρ.comp I.subtype)
  have hnt : Nontrivial L := Module.nontrivial_of_finrank_pos (hline ▸ Nat.zero_lt_one)
  obtain ⟨u, hu⟩ := exists_ne (0 : L)
  have hu' : (u : V) ≠ 0 := fun h => hu (Subtype.ext h)
  have hnontriv : (⊥ : Subrepresentation (ρ.comp H.subtype)) ≠ ⊤ := by
    intro h
    have hm : (u : V) ∈ (⊥ : Subrepresentation (ρ.comp H.subtype)) := by rw [h]; trivial
    exact hu' ((Submodule.mem_bot ℂ).mp hm)
  let : Nontrivial (Subrepresentation (ρ.comp H.subtype)) := ⟨⊥, ⊤, hnontriv⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have hnotfixed (A : Subrepresentation (ρ.comp H.subtype)) (hA : A ≠ ⊤)
      (x : V) (hx : x ∈ A) (hfix : x ∈ L) : x = 0 := by
    by_contra hn
    have hsub : ∀ y ∈ L, y ∈ A := by
      intro y hy
      let a : L := ⟨x, hfix⟩
      have hna : a ≠ 0 := fun hh => hn (congrArg Subtype.val hh)
      obtain ⟨c, hc⟩ :=
        (finrank_eq_one_iff_of_nonzero' a hna).mp hline (⟨y, hy⟩ : L)
      have hc' : c • x = y := congrArg Subtype.val hc
      exact hc' ▸ A.toSubmodule.smul_mem c hx
    have hspan : Submodule.span ℂ (Set.range fun g : G => ρ g x) ≤ A.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      obtain ⟨h, j, rfl⟩ := hgen g
      change ρ (h.val * t ^ j) x ∈ A.toSubmodule
      rw [act_mul]
      apply A.apply_mem_toSubmodule h
      apply hsub
      intro i
      change ρ i.val (ρ (t ^ j) x) = ρ (t ^ j) x
      have hj := Subgroup.zpow_mem _ ht j
      let i' : I := ⟨(t ^ j)⁻¹ * i.val * t ^ j,
        (Subgroup.mem_normalizer_iff''.mp hj i.val).mp i.property⟩
      have he : ρ i'.val x = x := hfix i'
      simpa only [i', act_mul, ρ.self_inv_apply] using congrArg (ρ (t ^ j)) he
    rw [orbit_span_top ρ hn, top_le_iff] at hspan
    exact hA (Subrepresentation.toSubmodule_injective hspan)
  by_contra hproper
  have hnzero : ∃ v ∈ W, v ≠ (0 : V) := by
    by_contra hh
    push Not at hh
    apply hW
    apply bot_unique
    intro x hx
    rw [hh x hx]
    exact (⊥ : Submodule ℂ V).zero_mem
  obtain ⟨w, hw, hne⟩ := hnzero
  let tr (g : G) : Subrepresentation (ρ.comp H.subtype) :=
    ⟨W.toSubmodule.map (ρ g), fun h v hv => by
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
      have hc : g⁻¹ * h.val * g ∈ H := by
        simpa using (inferInstance : H.Normal).conj_mem h.val h.property g⁻¹
      refine Submodule.mem_map.mpr
        ⟨ρ (g⁻¹ * h.val * g) x, W.apply_mem_toSubmodule ⟨_, hc⟩ hx, ?_⟩
      change ρ g (ρ (g⁻¹ * h.val * g) x) = ρ h.val (ρ g x)
      simp only [act_mul, ρ.self_inv_apply]⟩
  have htr (g : G) : tr g ≠ ⊤ := by
    intro h
    apply hproper
    apply top_unique
    intro x _
    have hm : ρ g x ∈ tr g := by rw [h]; trivial
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (show ρ g x ∈ W.toSubmodule.map (ρ g) from hm)
    rwa [(ρ.apply_bijective g).injective he] at hy
  let rest (A : Subrepresentation (ρ.comp H.subtype)) : Subrepresentation (ρ.comp I.subtype) :=
    ⟨A.toSubmodule, fun i _ hx => A.apply_mem_toSubmodule ⟨i, hIH i.property⟩ hx⟩
  have hOpen : ∀ v, IsOpen (stabilizer (ρ.comp I.subtype) v : Set I) := by
    intro v
    exact (hsmooth v).preimage continuous_subtype_val
  have hsum (A B : Subrepresentation (ρ.comp H.subtype)) (ha : A ≠ ⊤) (hb : B ≠ ⊤) :
      A ⊔ B ≠ ⊤ := by
    intro h
    have huAB : (u : V) ∈ A ⊔ B := by rw [h]; trivial
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp huAB
    obtain ⟨a, ha', b, hb', hf, hf', hab⟩ :=
      average_pair (ρ.comp I.subtype) hOpen (rest A) (rest B) hx hy (he ▸ u.property)
    exact hu' (by simpa [hnotfixed A ha a ha' hf, hnotfixed B hb b hb' hf', he] using hab.symm)
  let U : Submodule ℂ V := {
    carrier := {x | ∃ A : Subrepresentation (ρ.comp H.subtype), A ≠ ⊤ ∧ x ∈ A}
    zero_mem' := ⟨⊥, hnontriv, (⊥ : Submodule ℂ V).zero_mem⟩
    add_mem' := by
      rintro x y ⟨A, ha, hx⟩ ⟨B, hb, hy⟩
      exact ⟨A ⊔ B, hsum A B ha hb, Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩⟩
    smul_mem' := by
      rintro c x ⟨A, ha, hx⟩
      exact ⟨A, ha, A.toSubmodule.smul_mem c hx⟩ }
  have hU : Submodule.span ℂ (Set.range fun g : G => ρ g w) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact ⟨tr g, htr g, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩
  rw [orbit_span_top ρ hne, top_le_iff] at hU
  have hm : (u : V) ∈ U := by rw [hU]; trivial
  obtain ⟨A, ha, hx⟩ := hm
  exact hu' (hnotfixed A ha u hx u.property)

end

section

open Matrix

variable {F : Type*} [Field F] [ValuativeRel F]

private noncomputable def detValue (n : ℕ) : GL (Fin n) F →* (ValueGroupWithZero F)ˣ :=
  (Units.map (valuation F).toMonoidHom).comp Matrix.GeneralLinearGroup.det

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [IsNonarchimedeanLocalField F] in
private lemma integral_continuous (n : ℕ) :
    Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) (valuation F).integer.subtype) := by
  apply Continuous.units_map
  apply continuous_matrix
  intro i j
  exact continuous_subtype_val.comp (continuous_id.matrix_elem i j)

private lemma local_field_t2 : T2Space F := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
  infer_instance

private lemma integral_compact (n : ℕ) : IsCompact (integralGL (F := F) n : Set (GL (Fin n) F)) := by
  let : T2Space F := local_field_t2
  let : CompactSpace ((valuation F).integer) :=
    isCompact_iff_compactSpace.mp (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  let : CompactSpace (Matrix (Fin n) (Fin n) (valuation F).integer) :=
    ⟨by simpa [Set.matrix] using
      (isCompact_univ : IsCompact (Set.univ : Set ((valuation F).integer))).matrix⟩
  exact isCompact_range (integral_continuous (F := F) n)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma iwahori_le_integral (n : ℕ) (pi : Fˣ) :
    iwahori n pi ≤ integralGL (n + 1) := by
  intro g hg
  simpa using (Subgroup.mem_iInf.mp hg) (0 : ℤ)

private lemma iwahori_compact (n : ℕ) (pi : Fˣ) :
    IsCompact (iwahori n pi : Set (GL (Fin (n + 1)) F)) := by
  let : T2Space F := local_field_t2
  apply (integral_compact (F := F) (n + 1)).of_isClosed_subset _ (iwahori_le_integral n pi)
  rw [show (iwahori n pi : Set (GL (Fin (n + 1)) F)) =
      ⋂ j : ℤ, (fun g => rotation n pi ^ j * g * (rotation n pi ^ j)⁻¹) ⁻¹'
      (integralGL (F := F) (n + 1) : Set (GL (Fin (n + 1)) F)) by
    ext g
    simp only [SetLike.mem_coe, iwahori, Subgroup.mem_iInf, Subgroup.mem_comap,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_iInter, Set.mem_preimage]]
  exact isClosed_iInter fun j => (integral_compact (F := F) (n + 1)).isClosed.preimage (by fun_prop)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma integral_le_unitDet (n : ℕ) : integralGL (F := F) n ≤ unitDet n := by
  intro g hg
  obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hg
  refine ⟨Matrix.GeneralLinearGroup.det g, ?_⟩
  exact (Matrix.GeneralLinearGroup.map_det (valuation F).integer.subtype g).symm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma unitDet_eq_ker (n : ℕ) : unitDet (F := F) n = (detValue n).ker := by
  ext g
  constructor
  · intro hg
    obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp (Subgroup.mem_comap.mp hg)
    have heq : (u.val : F) = (Matrix.GeneralLinearGroup.det g : F) := congrArg Units.val hu
    apply Units.ext
    change valuation F (Matrix.GeneralLinearGroup.det g : F) = 1
    rw [← heq]
    exact (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp u.isUnit
  · intro hg
    have hv : valuation F (Matrix.GeneralLinearGroup.det g : F) = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hg)
    let u : (valuation F).integer := ⟨Matrix.GeneralLinearGroup.det g, hv.le⟩
    have hu : IsUnit u :=
      (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mpr hv
    refine ⟨hu.unit, ?_⟩
    exact Units.ext (congrArg Subtype.val hu.unit_spec)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma rotation_normalizes (n : ℕ) (pi : Fˣ) :
    rotation n pi ∈ Subgroup.normalizer (iwahori n pi : Set _) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  simp only [iwahori, Subgroup.mem_iInf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro h j
    simpa only [_root_.zpow_add_one, _root_.mul_inv_rev, mul_assoc] using h (j + 1)
  · intro h j
    simpa only [_root_.zpow_sub_one, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      inv_inv, mul_inv_cancel_right] using h (j - 1)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma rotation_detValue (n : ℕ) (pi : Fˣ) :
    detValue (n + 1) (rotation n pi) = Units.map (valuation F).toMonoidHom pi := by
  apply Units.ext
  change valuation F
      (Matrix.det ((finRotate (n + 1))⁻¹.permMatrix F *
        Matrix.diagonal (fun i : Fin (n + 1) => (if i = Fin.last n then pi else 1 : Fˣ).val))) =
    valuation F (pi : F)
  rw [Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal, map_mul]
  have hprod : (∏ i : Fin (n + 1), (if i = Fin.last n then pi else 1 : Fˣ).val) = (pi : F) := by
    simpa only [apply_ite Units.val, Units.val_one] using
      (Fintype.prod_ite_eq' (Fin.last n) (fun _ => (pi : F)))
  rw [hprod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (n + 1))⁻¹) with hs | hs <;>
    simp [hs, Valuation.map_neg]

private lemma detValue_zpowers (pi : Fˣ) (hpi : (valuation F).IsUniformizer (pi : F))
    (u : (ValueGroupWithZero F)ˣ) :
    ∃ j : ℤ, u = (Units.map (valuation F).toMonoidHom pi) ^ j := by
  have hu : u ∈ MonoidWithZeroHom.valueGroup (valuation F).toMonoidWithZeroHom := by
    exact MonoidWithZeroHom.mem_valueGroup _ (valuation_surjective (u : ValueGroupWithZero F))
  change u ∈ MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass (valuation F)) at hu
  rw [hpi.zpowers_eq_valueGroup] at hu
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hu
  have heq : Units.mk0 (valuation F (pi : F)) hpi.val_ne_zero =
      Units.map (valuation F).toMonoidHom pi := Units.ext rfl
  exact ⟨j, hj.symm.trans (congrArg (fun v => v ^ j) heq)⟩

private lemma rotation_generates (n : ℕ) (pi : Fˣ) (hpi : (valuation F).IsUniformizer (pi : F))
    (g : GL (Fin (n + 1)) F) :
    ∃ (h : unitDet (n + 1)) (j : ℤ), g = h.val * rotation n pi ^ j := by
  obtain ⟨j, hj⟩ := detValue_zpowers pi hpi (detValue (n + 1) g)
  refine ⟨⟨g * (rotation n pi ^ j)⁻¹, ?_⟩, j, (inv_mul_cancel_right _ _).symm⟩
  rw [unitDet_eq_ker]
  change detValue (n + 1) (g * (rotation n pi ^ j)⁻¹) = 1
  simp [rotation_detValue, hj]

end

theorem OMA.solution : type_of% @OMA.S_mo_154289.main := by
  intro F _ _ _ _ n V _ _ ρ hρ
  let pi := uniformizer (F := F)
  let I := iwahori n pi.val
  let H := unitDet (F := F) (n + 1)
  obtain ⟨hsmooth, hirr, hline, _, _⟩ := hρ
  let : ρ.IsIrreducible := hirr
  let : H.Normal := by
    unfold H
    rw [unitDet_eq_ker]
    infer_instance
  let : CompactSpace I := isCompact_iff_compactSpace.mp (iwahori_compact n pi.val)
  exact restrict_simple ρ hsmooth H I
    ((iwahori_le_integral n pi.val).trans (integral_le_unitDet (n + 1)))
    (rotation n pi.val) (rotation_normalizes n pi.val)
    (rotation_generates n pi.val pi.property) hline

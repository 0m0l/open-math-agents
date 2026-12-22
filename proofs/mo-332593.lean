import OMAStatements.S_mo_332593
open OMA.S_mo_332593

lemma omaDerBracket {K A : Type} [Field K] [LieRing A] [LieAlgebra K A]
    (D : LieDerivation K A A) (x y : A) :
    D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := by
  have h : D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ := D.leibniz' x y
  rw [h, sub_eq_add_neg, lie_skew, add_comm]

lemma omaAdValue {K A : Type} [Field K] [LieRing A] [LieAlgebra K A] (a b : A) :
    LieDerivation.ad K A a b = ⁅a, b⁆ :=
  LieDerivation.ad_apply_apply K A a b

theorem OMA.solution : type_of% @OMA.S_mo_332593.main := by
  intro K L g _ _ _ _ _ π hπ hc hs hp hi D
  have cz : LieAlgebra.center K g = ⊥ := LieAlgebra.center_eq_bot K g
  have memc (a : L) (ha : a ∈ LieAlgebra.center K L) (b : L) : ⁅b, a⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule K L L a).mp ha b
  have memg (a : g) (ha : ∀ b : g, ⁅b, a⁆ = 0) : a ∈ LieAlgebra.center K g :=
    (LieModule.mem_maxTrivSubmodule K g g a).mpr ha
  have hker (a : L) (ha : π a = 0) : π (D a) = 0 := by
    have hca : a ∈ LieAlgebra.center K L := hc (by simpa using ha)
    have hda : ∀ b : L, ⁅b, D a⁆ = 0 := by
      intro b
      simpa [memc a hca] using (omaDerBracket D b a).symm
    have hcg : π (D a) ∈ LieAlgebra.center K g := memg _ (by
      intro b
      obtain ⟨z, rfl⟩ := hπ b
      rw [← π.map_lie, hda, map_zero])
    simpa [cz] using hcg
  classical
  let s : g → L := fun a => Classical.choose (hπ a)
  have ps (a : g) : π (s a) = a := Classical.choose_spec (hπ a)
  have compat (a b : L) (hab : π a = π b) : π (D a) = π (D b) := by
    have h := hker (a - b) (by rwa [map_sub, sub_eq_zero])
    rwa [map_sub, map_sub, sub_eq_zero] at h
  let d : LieDerivation K g g :=
    { toFun := fun a => π (D (s a))
      map_add' := by
        intro a b
        change π (D (s (a + b))) = π (D (s a)) + π (D (s b))
        rw [← map_add, ← map_add]
        apply compat
        rw [ps, map_add, ps, ps]
      map_smul' := by
        intro r a
        change π (D (s (r • a))) = r • π (D (s a))
        rw [← map_smul, ← map_smul]
        apply compat
        rw [ps, map_smul, ps]
      leibniz' := by
        intro a b
        change π (D (s ⁅a, b⁆)) = _
        rw [compat (s ⁅a, b⁆) ⁅s a, s b⁆ (by rw [ps, π.map_lie, ps, ps])]
        change _ = ⁅a, π (D (s b))⁆ - ⁅b, π (D (s a))⁆
        rw [omaDerBracket, map_add, π.map_lie, π.map_lie, ps, ps,
          sub_eq_add_neg, lie_skew, add_comm] }
  have hd (a : L) : d (π a) = π (D a) := compat _ _ (ps _)
  obtain ⟨x, hx⟩ := hi d
  obtain ⟨z, rfl⟩ := hπ x
  let E := D - LieDerivation.ad K L z
  have hE (a : L) : E a ∈ LieAlgebra.center K L := by
    apply hc
    change π (E a) = 0
    change π (D a - LieDerivation.ad K L z a) = 0
    rw [omaAdValue, map_sub, sub_eq_zero, ← hd, ← hx, omaAdValue, π.map_lie]
  have hbr (a b : L) : E ⁅a, b⁆ = 0 := by
    have h : E ⁅a, b⁆ = ⁅a, E b⁆ - ⁅b, E a⁆ := E.leibniz' a b
    rw [h, memc _ (hE b), memc _ (hE a), sub_self]
  let I : LieIdeal K L :=
    { (E : L →ₗ[K] L).ker with
      lie_mem := fun {a b} _ => hbr a b }
  have hI : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ I :=
    (LieSubmodule.top_lie_le_iff_le_normalizer ⊤ I).mpr fun ⦃x⦄ _ y => hbr y x
  rw [hp] at hI
  refine ⟨z, ?_⟩
  ext a
  have ha : a ∈ I := hI (by simp)
  change E a = 0 at ha
  change D a - LieDerivation.ad K L z a = 0 at ha
  exact (sub_eq_zero.mp ha).symm

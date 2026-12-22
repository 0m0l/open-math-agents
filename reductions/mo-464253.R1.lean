import OMAStatements.S_mo_464253

/-!
# The adjoint representation and primitive finite overgroups of the Monster

The ordinary Monster character table gives two constituents in the exterior square of
the degree-196883 representation. Their dimensions exclude every compact simple Lie
type and exceed the rank of the ambient orthogonal group. A small action on the simple
ideals of the identity component lets one apply this test to disconnected overgroups.

For a finite overgroup, minimize its order subject to properly containing the Monster.
The resulting coset action is faithful and primitive. Its point stabilizer fixes the
base coset and has a nontrivial orbit disjoint from it.

Ian Gershon Teixeira posed the original question.
https://mathoverflow.net/questions/464253

The ordinary character data are from the GAP Character Table Library. Breuer,
Magaard and Wilson independently verified the ordinary Monster table.
https://doi.org/10.1016/j.jalgebra.2025.09.034

Timothy C. Burness records the minimum permutation degree. The dimensions of the
simple Lie algebras appear in Samelson, Notes on Lie Algebras, section 2.14.
https://seis.bristol.ac.uk/~tb13602/docs/sporadic_sol_final.pdf
https://www.math.uci.edu/~brusso/Samelson-LieAlg.pdf
-/

namespace OMA.R_mo_464253_R1

open OMA.S_mo_464253

/-- The Monster embedding with its normalizer, minimum subgroup index and two
irreducible adjoint summands, given by characters 3 and 6 in the ordinary table. -/
def H1 : Prop :=
  ∃ M : Subgroup SO, IsSimpleGroup M ∧ Nat.card M = monsterOrder ∧ M ≠ ⊤ ∧
    Subgroup.normalizer (M : Set SO) = M ∧
    (∀ U : Subgroup M, U ≠ ⊤ → 97239461142009186000 ≤ U.index) ∧
    let V := Matrix (Fin 196883) (Fin 196883) ℝ
    letI : LieRing V := LieRing.ofAssociativeRing
    let stable (W : Submodule ℝ V) : Prop := ∀ g : M, ∀ X ∈ W, g.val.val * X * (g.val⁻¹).val ∈ W
    let irreducible (W : Submodule ℝ V) := stable W ∧
      ∀ U : Submodule ℝ V, U ≤ W → stable U → U = ⊥ ∨ U = W
    ∃ A B : Submodule ℝ V, Disjoint A B ∧
      A ⊔ B = (LieAlgebra.Orthogonal.so (Fin 196883) ℝ).toSubmodule ∧
      irreducible A ∧ irreducible B ∧
      Module.finrank ℝ A = 21296876 ∧ Module.finrank ℝ B = 19360062527

/-- Exclude finite primitive extensions with a Monster point stabilizer and
permutation degree greater than the Monster's own minimum. -/
def H2 : Prop :=
  ∀ M P : Subgroup SO, IsSimpleGroup M → Nat.card M = monsterOrder →
    Finite P → M ⋖ P → (M.subgroupOf P).normalCore = ⊥ →
    97239461142009186000 < M.relIndex P → False

/-- For a proper infinite closed subgroup, take the center of its identity
component's Lie algebra if nonzero, and otherwise a simple ideal. The
stabilizer of an ideal has index at most the dimension of the ambient Lie
algebra, since the simple ideals are permuted. -/
def H3 : Prop :=
  let V := Matrix (Fin 196883) (Fin 196883) ℝ
  letI : LieRing V := LieRing.ofAssociativeRing
  ∀ H : Subgroup SO, IsClosed (H : Set SO) → Infinite H → H ≠ ⊤ →
    ∃ (K : Subgroup H) (L : LieSubalgebra ℝ V),
      0 < K.index ∧ K.index ≤ 196883 * (196883 - 1) / 2 ∧
      L.toSubmodule ≠ ⊥ ∧ L.toSubmodule < (LieAlgebra.Orthogonal.so (Fin 196883) ℝ).toSubmodule ∧
      (∀ g : H, g ∈ K → ∀ X ∈ L.toSubmodule, g.val.val * X * (g.val⁻¹).val ∈ L.toSubmodule) ∧
      (IsLieAbelian L ∨ LieAlgebra.IsSimple ℝ L)

/-- The rank bound for abelian skew-matrix algebras and the dimensions of
compact simple Lie algebras. Triangular dimensions cover types B, C and D. -/
def H4 : Prop :=
  let V := Matrix (Fin 196883) (Fin 196883) ℝ
  letI : LieRing V := LieRing.ofAssociativeRing
  ∀ L : LieSubalgebra ℝ V, L ≤ LieAlgebra.Orthogonal.so (Fin 196883) ℝ →
    (IsLieAbelian L → Module.finrank ℝ L ≤ 196883 / 2) ∧
    (LieAlgebra.IsSimple ℝ L →
      Module.finrank ℝ L ≤ 248 ∨ IsSquare (Module.finrank ℝ L + 1) ∨
        ∃ k : ℕ, 2 * Module.finrank ℝ L = k * (k + 1))

/-- In a direct sum of two irreducibles, every nonzero proper invariant
subspace has the dimension of one of the summands. -/
lemma adjoint_dimensions {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {A B S W : Submodule ℝ V} (stable : Submodule ℝ V → Prop)
    (hinf : ∀ {X Y}, stable X → stable Y → stable (X ⊓ Y))
    (hsup : ∀ {X Y}, stable X → stable Y → stable (X ⊔ Y))
    (hab : Disjoint A B) (hsum : A ⊔ B = S) (ha : stable A) (hb : stable B)
    (hirrA : ∀ U, U ≤ A → stable U → U = ⊥ ∨ U = A)
    (hirrB : ∀ U, U ≤ B → stable U → U = ⊥ ∨ U = B)
    (hne : W ≠ ⊥) (hlt : W < S) (hw : stable W) :
    Module.finrank ℝ W = Module.finrank ℝ A ∨ Module.finrank ℝ W = Module.finrank ℝ B := by
  have interval (U : Submodule ℝ V) (hAU : A ≤ U) (hU : U ≤ S)
      (hu : stable U) : U = A ∨ U = S := by
    have heq : U = A ⊔ B ⊓ U := calc
      U = (A ⊔ B) ⊓ U := by rw [hsum, inf_eq_right.mpr hU]
      _ = A ⊔ B ⊓ U := sup_inf_assoc_of_le B hAU
    rcases hirrB (B ⊓ U) inf_le_left (hinf hb hu) with hzero | hall
    · left
      simpa [hzero] using heq
    · right
      rwa [hall, hsum] at heq
  rcases hirrA (A ⊓ W) inf_le_left (hinf ha hw) with hdis | hcontains
  · have hs : A ⊔ W = S := by
      apply (interval _ le_sup_left (sup_le (hsum ▸ le_sup_left) hlt.le) (hsup ha hw)).resolve_left
      intro heq
      have hwA : W ≤ A := sup_eq_left.mp heq
      exact hne ((inf_eq_right.mpr hwA).symm.trans hdis)
    have dimW := Submodule.finrank_sup_add_finrank_inf_eq A W
    have dimB := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hs, hdis, finrank_bot, add_zero] at dimW
    rw [hsum, hab.eq_bot, finrank_bot, add_zero] at dimB
    exact .inr (by omega)
  · have heq := (interval W (inf_eq_left.mp hcontains) hlt.le hw).resolve_right hlt.ne
    exact .inl (congrArg (fun U : Submodule ℝ V => Module.finrank ℝ U) heq)

lemma nonsquare_between {n k : ℕ} (lo : k * k < n) (hi : n < (k + 1) * (k + 1)) :
    ¬ IsSquare n := by
  rintro ⟨m, rfl⟩
  by_cases h : m ≤ k
  · exact lo.not_ge (Nat.mul_le_mul h h)
  · exact hi.not_ge (Nat.mul_le_mul (by omega) (by omega))

lemma exclude_dimension (d : ℕ) (hd : d = 21296876 ∨ d = 19360062527) :
    ¬ (d ≤ 196883 / 2 ∨ d ≤ 248 ∨ IsSquare (d + 1) ∨ ∃ k : ℕ, 2 * d = k * (k + 1)) := by
  have tri (n : ℕ) (h : ∃ k : ℕ, 2 * n = k * (k + 1)) : IsSquare (8 * n + 1) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨2 * k + 1, by nlinarith⟩
  have noSquare : ¬ (d ≤ 196883 / 2 ∨ d ≤ 248 ∨ IsSquare (d + 1) ∨ IsSquare (8 * d + 1)) := by
    simp only [not_or]
    rcases hd with rfl | rfl
    · exact ⟨by decide, by decide, nonsquare_between (k := 4614) (by decide) (by decide),
        nonsquare_between (k := 13052) (by decide) (by decide)⟩
    · exact ⟨by decide, by decide, nonsquare_between (k := 139140) (by decide) (by decide),
        nonsquare_between (k := 393548) (by decide) (by decide)⟩
  rintro (h | h | h | h)
  · exact noSquare (.inl h)
  · exact noSquare (.inr (.inl h))
  · exact noSquare (.inr (.inr (.inl h)))
  · exact noSquare (.inr (.inr (.inr (tri d h))))

lemma comap_index_le {G J : Type*} [Group G] [Group J]
    (K : Subgroup J) (f : G →* J) (h : K.index ≠ 0) : (K.comap f).index ≤ K.index := by
  rw [K.index_comap]
  simpa using K.relIndex_le_of_le_right (le_top : f.range ≤ ⊤) (by simpa using h)

lemma finite_cover {G : Type*} [Group G] {M H : Subgroup G} [Finite H] (h : M < H) :
    ∃ P : Subgroup G, M ⋖ P ∧ P ≤ H := by
  classical
  let candidate (n : ℕ) := ∃ P : Subgroup G, M < P ∧ P ≤ H ∧ Nat.card P = n
  have hex : ∃ n, candidate n := ⟨_, H, h, le_rfl, rfl⟩
  obtain ⟨P, hMP, hPH, hcard⟩ := Nat.find_spec hex
  have : Finite P := Finite.of_injective _ (Subgroup.inclusion_injective hPH)
  refine ⟨P, ⟨hMP, ?_⟩, hPH⟩
  intro J hMJ hJP
  have hlt : Nat.card J < Nat.card P := Set.ncard_lt_ncard
    (show (J : Set G) ⊂ (P : Set G) from hJP) (Set.toFinite _)
  have hmin := Nat.find_min' hex (show candidate (Nat.card J) from ⟨J, hMJ, hJP.le.trans hPH, rfl⟩)
  omega

lemma core_free {G : Type*} [Group G] {M H : Subgroup G} [IsSimpleGroup M]
    (hnorm : Subgroup.normalizer (M : Set G) = M) (h : M < H) :
    (M.subgroupOf H).normalCore = ⊥ := by
  let P := M.subgroupOf H
  have : IsSimpleGroup P := (Subgroup.subgroupOfEquivOfLe h.le).isSimpleGroup
  have hnormal : (P.normalCore.subgroupOf P).Normal := inferInstance
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · apply le_antisymm _ bot_le
    intro x hx
    have hmem : (⟨x, P.normalCore_le hx⟩ : P) ∈ P.normalCore.subgroupOf P := hx
    rw [hbot, Subgroup.mem_bot] at hmem
    exact congr_arg Subtype.val hmem
  · have heq : P.normalCore = P := le_antisymm P.normalCore_le (Subgroup.subgroupOf_eq_top.mp htop)
    have hP : P.Normal := heq ▸ P.normalCore_normal
    have hHM := (Subgroup.normal_subgroupOf_iff_le_normalizer h.le).mp hP
    exact False.elim (h.not_ge (hnorm ▸ hHM))

lemma index_gt_degree {G : Type*} [Group G] {M H : Subgroup G}
    [Nontrivial M] [Finite H] {degree : ℕ} (hMH : M ≤ H) (hcore : (M.subgroupOf H).normalCore = ⊥)
    (hindex : ∀ U : Subgroup M, U ≠ ⊤ → degree ≤ U.index) :
    degree < M.relIndex H := by
  let P := M.subgroupOf H
  let X := H ⧸ P
  let inc := Subgroup.inclusion hMH
  let : MulAction M X := MulAction.compHom X inc
  let base : X := QuotientGroup.mk (1 : H)
  have hbase (g : M) : g • base = base := by
    change inc g • (QuotientGroup.mk (1 : H) : H ⧸ P) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
    simpa using (show inc g ∈ P from g.property)
  obtain ⟨g, hg⟩ := exists_ne (1 : M)
  have hmoves : ∃ x : X, g • x ≠ x := by
    by_contra! h
    have hker : inc g ∈ P.normalCore := by
      rw [P.normalCore_eq_ker]
      exact Equiv.ext h
    have hg1 : inc g = 1 := by simpa [P, hcore] using hker
    exact hg (Subgroup.inclusion_injective hMH (by simpa using hg1))
  obtain ⟨x, hx⟩ := hmoves
  have hstab : MulAction.stabilizer M x ≠ ⊤ := by
    intro heq
    exact hx (show g ∈ MulAction.stabilizer M x from heq ▸ Subgroup.mem_top g)
  have hsmall : MulAction.orbit M x ≠ Set.univ := by
    intro heq
    have hmem : base ∈ MulAction.orbit M x := heq ▸ Set.mem_univ base
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hmem
    have he : x = base := calc
      x = a⁻¹ • (a • x) := (inv_smul_smul a x).symm
      _ = base := by rw [ha, hbase]
    exact hx (he ▸ hbase g)
  have hgap := hindex _ hstab
  rw [MulAction.index_stabilizer] at hgap
  exact hgap.trans_lt (Set.ncard_lt_card hsmall)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_464253.main := by
  rintro ⟨M, hsimple, hcard, hproper, hnorm, hindex, hdecomp⟩ h2 h3 h4
  have : IsSimpleGroup M := hsimple
  have : Finite M := Nat.finite_of_card_ne_zero (hcard.trans_ne (by decide : monsterOrder ≠ 0))
  refine ⟨M, hsimple, hcard, (Set.toFinite (M : Set SO)).isClosed, hproper, ?_⟩
  intro H hMH hclosed
  by_cases hfin : Finite H
  · left
    by_contra hne
    obtain ⟨P, hcover, hPH⟩ := finite_cover (lt_of_le_of_ne hMH (Ne.symm hne))
    have : Finite P := Finite.of_injective _ (Subgroup.inclusion_injective hPH)
    have hcore := core_free hnorm hcover.lt
    exact h2 M P hsimple hcard inferInstance hcover hcore (index_gt_degree hcover.le hcore hindex)
  · right
    by_contra hne
    let V := Matrix (Fin 196883) (Fin 196883) ℝ
    let : LieRing V := LieRing.ofAssociativeRing
    let stable (W : Submodule ℝ V) : Prop := ∀ g : M, ∀ X ∈ W, g.val.val * X * (g.val⁻¹).val ∈ W
    obtain ⟨K, L, hpos, hsize, hnonzero, hskew, hpres, htype⟩ :=
      h3 H hclosed (not_finite_iff_infinite.mp hfin) hne
    let inc := Subgroup.inclusion hMH
    have hsmall : (K.comap inc).index < 97239461142009186000 :=
      (comap_index_le K inc hpos.ne').trans_lt (hsize.trans_lt (by decide))
    have htop : K.comap inc = ⊤ := by
      by_contra h
      exact hsmall.not_ge (hindex _ h)
    have hpresM : stable L.toSubmodule := by
      intro g X hX
      have hg : inc g ∈ K := show g ∈ K.comap inc from htop ▸ Subgroup.mem_top g
      exact hpres (inc g) hg X hX
    have hinf {A B : Submodule ℝ V} (ha : stable A) (hb : stable B) : stable (A ⊓ B) :=
      fun g X hX => ⟨ha g X hX.1, hb g X hX.2⟩
    have hsup {A B : Submodule ℝ V} (ha : stable A) (hb : stable B) : stable (A ⊔ B) := by
      intro g X hX
      obtain ⟨a, ha', b, hb', rfl⟩ := Submodule.mem_sup.mp hX
      rw [mul_add, add_mul]
      exact (A ⊔ B).add_mem (Submodule.mem_sup_left (ha g a ha')) (Submodule.mem_sup_right (hb g b hb'))
    obtain ⟨A, B, hab, hsum, ⟨ha, hirrA⟩, ⟨hb, hirrB⟩, hdimA, hdimB⟩ := hdecomp
    have hd := adjoint_dimensions stable hinf hsup hab hsum ha hb hirrA hirrB hnonzero hskew hpresM
    rw [hdimA, hdimB] at hd
    apply exclude_dimension (Module.finrank ℝ L) hd
    have hlaws := h4 L hskew.le
    rcases htype with ha | hs
    · exact .inl (hlaws.1 ha)
    · exact .inr (hlaws.2 hs)

end OMA.R_mo_464253_R1

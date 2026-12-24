import OMAReductions.R_arxiv_2605_18116_R1

-- Reduction arxiv-2605.18116.R1.H2.R1 of step arxiv-2605.18116.R1.H2
-- Credit: @emirhanbakir
-- Structural trichotomy for non-solvable just-infinite Lie algebras over characteristic zero,
-- following Amayo-Stewart (1974) and Olivier Mathieu (arXiv:2605.18116, Section 3):
-- Every infinite-dimensional non-solvable just-infinite Lie algebra L is centerless (by Lie-algebra
-- Schur lemma: finite-codimension center forces finite-dimensional derived ideal) and uniform
-- (any two nonzero ideals intersect nontrivially). Moreover, L has a nonzero solvable ideal iff
-- it has a nonzero abelian ideal. Thus L falls into three disjoint structural regimes:
--   H1: L has a nonzero abelian ideal A with finite-dimensional non-solvable quotient L / A;
--   H2: L is centerless, prime (no nonzero abelian/solvable ideal, [I, J] != 0 for nonzero ideals),
--       and residually finite-dimensional (intersection of nonzero ideals is 0);
--   H3: L is centerless, prime, and monolithic: it has a unique minimal nonzero ideal M which is
--       perfect ([M, M] = M), faithful (C_L(M) = 0, so L embeds in Der(M)), and of finite codimension.

namespace OMA.R_arxiv_2605_18116_R1_H2_R1

/-- Case 1 (Abelian-by-finite-dimensional): a centerless just-infinite Lie algebra with a nonzero
abelian ideal whose quotient is finite-dimensional and non-solvable. -/
def H1 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    LieAlgebra.center K L = ⊥ →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I)) →
    (∃ (A : LieIdeal K L), A ≠ ⊥ ∧ IsLieAbelian A ∧
      Module.Finite K (L ⧸ A) ∧ ¬ LieAlgebra.IsSolvable (L ⧸ A)) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

/-- Case 2 (Residually finite-dimensional prime just-infinite): no nonzero solvable ideal,
every pair of nonzero ideals has nonzero bracket, and every nonzero element misses some
finite-codimension ideal. -/
def H2 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    ¬ LieAlgebra.IsSolvable L →
    LieAlgebra.center K L = ⊥ →
    (∀ (I J : LieIdeal K L), I ≠ ⊥ → J ≠ ⊥ → ⁅I, J⁆ ≠ ⊥) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → ¬ LieAlgebra.IsSolvable I) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I)) →
    (∀ x : L, x ≠ 0 → ∃ (I : LieIdeal K L), x ∉ I ∧ Module.Finite K (L ⧸ I)) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

/-- Case 3 (Monolithic prime just-infinite): centerless, prime, with a unique minimal nonzero
ideal M that is perfect ([M, M] = M), faithful (C_L(M) = 0), and of finite codimension. -/
def H3 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    ¬ LieAlgebra.IsSolvable L →
    LieAlgebra.center K L = ⊥ →
    (∀ (I J : LieIdeal K L), I ≠ ⊥ → J ≠ ⊥ → ⁅I, J⁆ ≠ ⊥) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → ¬ LieAlgebra.IsSolvable I) →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I)) →
    (∃ (M : LieIdeal K L), M ≠ ⊥ ∧
      (∀ (I : LieIdeal K L), I ≠ ⊥ → M ≤ I) ∧
      ⁅M, M⁆ = M ∧
      (∀ x : L, (∀ m ∈ M, ⁅x, m⁆ = 0) → x = 0) ∧
      Module.Finite K (L ⧸ M)) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

lemma finite_of_ideal_finite_of_justInfinite
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (hJI : ∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I))
    {I : LieIdeal K L} (hIne : I ≠ ⊥) (hIfin : Module.Finite K I) :
    Module.Finite K L := by
  have : Module.Finite K I.toSubmodule := hIfin
  have : Module.Finite K (L ⧸ I.toSubmodule) := hJI I hIne
  exact Module.Finite.of_submodule_quotient I.toSubmodule

lemma derivedSeries_int_subset_field
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] :
    ∀ n : ℕ, ∀ x : L, x ∈ LieAlgebra.derivedSeries ℤ L n → x ∈ LieAlgebra.derivedSeries K L n := by
  intro n
  induction n with
  | zero =>
    intro x _
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
    trivial
  | succ n ih =>
    intro x hx
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def] at hx ⊢
    have hmem : x ∈ (⁅LieAlgebra.derivedSeries ℤ L n, LieAlgebra.derivedSeries ℤ L n⁆ : LieIdeal ℤ L).toSubmodule := hx
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hmem
    refine Submodule.span_induction
      (p := fun z _ => z ∈ ⁅LieAlgebra.derivedSeries K L n, LieAlgebra.derivedSeries K L n⁆)
      ?_ ?_ ?_ ?_ hmem
    · rintro z ⟨a, b, rfl⟩
      exact LieSubmodule.lie_mem_lie (ih a.1 a.2) (ih b.1 b.2)
    · exact LieSubmodule.zero_mem _
    · intro u v _ _ hu hv
      exact add_mem hu hv
    · intro c u _ hu
      exact zsmul_mem hu c

lemma isSolvable_of_derivedSeries_eq_bot
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    {k : ℕ} (hk : LieAlgebra.derivedSeries K L k = ⊥) :
    LieAlgebra.IsSolvable L := by
  refine ⟨⟨k, ?_⟩⟩
  rw [eq_bot_iff]
  intro x hx
  have hxK := derivedSeries_int_subset_field (K := K) k x hx
  rw [hk, LieSubmodule.mem_bot] at hxK
  rw [LieSubmodule.mem_bot]
  exact hxK

lemma derivedSeries_one_ne_bot_of_not_solvable
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (hNS : ¬ LieAlgebra.IsSolvable L) :
    LieAlgebra.derivedSeries K L 1 ≠ ⊥ := by
  intro hbot
  exact hNS (isSolvable_of_derivedSeries_eq_bot hbot)

lemma finite_derivedSeries_one_of_finite_quot_center
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (hZfin : Module.Finite K (L ⧸ LieAlgebra.center K L)) :
    Module.Finite K (LieAlgebra.derivedSeries K L 1) := by
  classical
  set Z : LieIdeal K L := LieAlgebra.center K L
  obtain ⟨π, hsurj, hker⟩ := OMA.R_arxiv_2605_18116_R1.quot_lieHom Z
  have hfg : (⊤ : Submodule K (L ⧸ Z)).FG := Module.Finite.fg_top
  obtain ⟨s, hs⟩ := hfg
  let lift : (L ⧸ Z) → L := fun q => Classical.choose (hsurj q)
  have hlift : ∀ q : L ⧸ Z, π (lift q) = q :=
    fun q => Classical.choose_spec (hsurj q)
  let T : Finset L := s.image lift
  have hdecomp : ∀ x : L, ∃ u ∈ Submodule.span K (T : Set L), x - u ∈ Z := by
    intro x
    have hx : π x ∈ Submodule.span K (s : Set (L ⧸ Z)) := by
      rw [hs]; trivial
    refine Submodule.span_induction (p := fun q _ =>
        ∀ x : L, π x = q →
          ∃ u ∈ Submodule.span K (T : Set L), x - u ∈ Z)
      ?_ ?_ ?_ ?_ hx x rfl
    · intro q hq x hxq
      refine ⟨lift q, Submodule.subset_span (Finset.mem_image_of_mem lift hq), ?_⟩
      rw [← hker, map_sub, hxq, hlift q, sub_self]
    · intro x hx0
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [sub_zero, ← hker]
      exact hx0
    · intro q₁ q₂ _ _ ih₁ ih₂ x hxq
      obtain ⟨x₁, hx₁⟩ := hsurj q₁
      obtain ⟨x₂, hx₂⟩ := hsurj q₂
      obtain ⟨u₁, hu₁, hz₁⟩ := ih₁ x₁ hx₁
      obtain ⟨u₂, hu₂, hz₂⟩ := ih₂ x₂ hx₂
      refine ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂, ?_⟩
      have hdiff : x - (x₁ + x₂) ∈ Z := by
        rw [← hker, map_sub, map_add, hxq, hx₁, hx₂, sub_self]
      have heq : x - (u₁ + u₂) = (x - (x₁ + x₂)) + (x₁ - u₁) + (x₂ - u₂) := by abel
      rw [heq]
      exact Z.add_mem (Z.add_mem hdiff hz₁) hz₂
    · intro c q _ ih x hxq
      obtain ⟨x₁, hx₁⟩ := hsurj q
      obtain ⟨u₁, hu₁, hz₁⟩ := ih x₁ hx₁
      refine ⟨c • u₁, Submodule.smul_mem _ c hu₁, ?_⟩
      have hdiff : x - c • x₁ ∈ Z := by
        rw [← hker, map_sub, map_smul, hxq, hx₁, sub_self]
      have heq : x - c • u₁ = (x - c • x₁) + c • (x₁ - u₁) := by
        rw [smul_sub]; abel
      rw [heq]
      exact Z.add_mem hdiff (Z.smul_mem c hz₁)
  let B : Finset L := (T ×ˢ T).image (fun p => ⁅p.1, p.2⁆)
  have hlie_span : ∀ x y : L, ⁅x, y⁆ ∈ Submodule.span K (B : Set L) := by
    intro x y
    obtain ⟨u, hu, hzu⟩ := hdecomp x
    obtain ⟨v, hv, hzv⟩ := hdecomp y
    have hxy : ⁅x, y⁆ = ⁅u, v⁆ := by
      have hx_eq : x = u + (x - u) := by abel
      have hy_eq : y = v + (y - v) := by abel
      rw [hx_eq, hy_eq, add_lie, lie_add, lie_add]
      have h1 : ⁅x - u, v⁆ = 0 := by
        rw [← lie_skew, hzu v, neg_zero]
      have h2 : ⁅u, y - v⁆ = 0 := hzv u
      have h3 : ⁅x - u, y - v⁆ = 0 := hzv (x - u)
      rw [h1, h2, h3, add_zero, add_zero, add_zero]
    rw [hxy]
    refine Submodule.span_induction (p := fun a _ => ⁅a, v⁆ ∈ Submodule.span K (B : Set L))
      ?_ ?_ ?_ ?_ hu
    · intro a ha
      refine Submodule.span_induction (p := fun b _ => ⁅a, b⁆ ∈ Submodule.span K (B : Set L))
        ?_ ?_ ?_ ?_ hv
      · intro b hb
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro b₁ b₂ _ _ h₁ h₂; rw [lie_add]; exact Submodule.add_mem _ h₁ h₂
      · intro c b _ hb; rw [lie_smul]; exact Submodule.smul_mem _ c hb
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro a₁ a₂ _ _ h₁ h₂; rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
    · intro c a _ ha; rw [smul_lie]; exact Submodule.smul_mem _ c ha
  have hle : (LieAlgebra.derivedSeries K L 1).toSubmodule ≤ Submodule.span K (B : Set L) := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span]
    rw [Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    exact hlie_span x.1 y.1
  have : Module.Finite K (Submodule.span K (B : Set L)) :=
    Module.Finite.iff_fg.mpr ⟨B, rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma center_eq_bot_of_justInfinite_not_finite
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (hNS : ¬ LieAlgebra.IsSolvable L)
    (hJI : ∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I))
    (hInf : ¬ Module.Finite K L) :
    LieAlgebra.center K L = ⊥ := by
  by_contra hZ
  have hZfin : Module.Finite K (L ⧸ LieAlgebra.center K L) := hJI _ hZ
  have hDfin : Module.Finite K (LieAlgebra.derivedSeries K L 1) :=
    finite_derivedSeries_one_of_finite_quot_center hZfin
  have hDne : LieAlgebra.derivedSeries K L 1 ≠ ⊥ :=
    derivedSeries_one_ne_bot_of_not_solvable hNS
  exact hInf (finite_of_ideal_finite_of_justInfinite hJI hDne hDfin)

lemma inf_ne_bot_of_justInfinite_not_finite
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (hJI : ∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I))
    (hInf : ¬ Module.Finite K L)
    {I J : LieIdeal K L} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ⊓ J ≠ ⊥ := by
  intro hbot
  have : Module.Finite K (L ⧸ J) := hJI J hJ
  obtain ⟨π, _, hker⟩ := OMA.R_arxiv_2605_18116_R1.quot_lieHom J
  let f : I →ₗ[K] (L ⧸ J) := π.toLinearMap.comp I.toSubmodule.subtype
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hx0 : π (x : L) = 0 := hx
    have hxJ : (x : L) ∈ J := (hker (x : L)).mp hx0
    have hmem : (x : L) ∈ I ⊓ J := ⟨x.2, hxJ⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hIfin : Module.Finite K I := Module.Finite.of_injective f hfinj
  exact hInf (finite_of_ideal_finite_of_justInfinite hJI hI hIfin)

lemma not_solvable_quot_of_abelian_ideal
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (hNS : ¬ LieAlgebra.IsSolvable L)
    {A : LieIdeal K L} (hAb : IsLieAbelian A) :
    ¬ LieAlgebra.IsSolvable (L ⧸ A) := by
  intro hQ
  obtain ⟨π, _, hker⟩ := OMA.R_arxiv_2605_18116_R1.quot_lieHom A
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K (L ⧸ A)
  have hmap : ∀ n : ℕ, ∀ x : L,
      x ∈ LieAlgebra.derivedSeries K L n → π x ∈ LieAlgebra.derivedSeries K (L ⧸ A) n := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
      trivial
    | succ n ih =>
      intro x hx
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def] at hx ⊢
      have hmem : x ∈ (⁅LieAlgebra.derivedSeries K L n, LieAlgebra.derivedSeries K L n⁆ : LieIdeal K L).toSubmodule := hx
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hmem
      refine Submodule.span_induction
        (p := fun z _ => π z ∈ ⁅LieAlgebra.derivedSeries K (L ⧸ A) n, LieAlgebra.derivedSeries K (L ⧸ A) n⁆)
        ?_ ?_ ?_ ?_ hmem
      · rintro z ⟨a, b, rfl⟩
        rw [π.map_lie]
        exact LieSubmodule.lie_mem_lie (ih a.1 a.2) (ih b.1 b.2)
      · rw [map_zero]; exact LieSubmodule.zero_mem _
      · intro u v _ _ hu hv
        rw [map_add]; exact add_mem hu hv
      · intro c u _ hu
        rw [map_smul]; exact SMulMemClass.smul_mem c hu
  have hleA : LieAlgebra.derivedSeries K L k ≤ A := by
    intro x hx
    have h1 := hmap k x hx
    rw [hk, LieSubmodule.mem_bot] at h1
    exact (hker x).mp h1
  have hbot : LieAlgebra.derivedSeries K L (k + 1) = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, eq_bot_iff,
      ← LieSubmodule.toSubmodule_le_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
    rintro z ⟨a, b, rfl⟩
    have hxy : ⁅(⟨a.1, hleA a.2⟩ : A), (⟨b.1, hleA b.2⟩ : A)⁆ = 0 := hAb.trivial _ _
    have hxy' : ⁅a.1, b.1⁆ = 0 := congrArg Subtype.val hxy
    simp [hxy']
  exact hNS (isSolvable_of_derivedSeries_eq_bot hbot)

lemma exists_abelian_ideal_of_solvable_ideal
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    {I : LieIdeal K L} (hIne : I ≠ ⊥) (hSolv : LieAlgebra.IsSolvable I) :
    ∃ (A : LieIdeal K L), A ≠ ⊥ ∧ IsLieAbelian A := by
  classical
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable K I
  have hn' : LieAlgebra.derivedSeriesOfIdeal K L n I = ⊥ :=
    (LieIdeal.derivedSeries_eq_bot_iff I n).mp hn
  have hex : ∃ m : ℕ, LieAlgebra.derivedSeriesOfIdeal K L m I = ⊥ := ⟨n, hn'⟩
  let m := Nat.find hex
  have hm : LieAlgebra.derivedSeriesOfIdeal K L m I = ⊥ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, LieAlgebra.derivedSeriesOfIdeal_zero] at hm
    exact hIne hm
  set k := m - 1
  have hkm : k + 1 = m := by omega
  set A : LieIdeal K L := LieAlgebra.derivedSeriesOfIdeal K L k I
  have hAne : A ≠ ⊥ := Nat.find_min hex (by omega : k < m)
  have hAab : IsLieAbelian A := by
    refine ⟨fun x y => ?_⟩
    apply Subtype.ext
    change ⁅(x : L), (y : L)⁆ = 0
    have hmem : ⁅(x : L), (y : L)⁆ ∈ LieAlgebra.derivedSeriesOfIdeal K L (k + 1) I := by
      rw [LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie x.2 y.2
    rw [hkm, hm, LieSubmodule.mem_bot] at hmem
    exact hmem
  exact ⟨A, hAne, hAab⟩

lemma prime_of_no_abelian_ideal
    {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (hJI : ∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I))
    (hInf : ¬ Module.Finite K L)
    (hNoAb : ∀ (A : LieIdeal K L), A ≠ ⊥ → ¬ IsLieAbelian A)
    {I J : LieIdeal K L} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ⁅I, J⁆ ≠ ⊥ := by
  intro hbot
  have hK : I ⊓ J ≠ ⊥ := inf_ne_bot_of_justInfinite_not_finite hJI hInf hI hJ
  apply hNoAb (I ⊓ J) hK
  refine ⟨fun x y => ?_⟩
  apply Subtype.ext
  change ⁅(x : L), (y : L)⁆ = 0
  have hmem : ⁅(x : L), (y : L)⁆ ∈ ⁅I, J⁆ := LieSubmodule.lie_mem_lie x.2.1 y.2.2
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact hmem

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2605_18116_R1.H2 := by
  intro h1 h2 h3 K L _ _ _ _ hNS hJI hNoeth
  by_contra hInf
  have hZ : LieAlgebra.center K L = ⊥ :=
    center_eq_bot_of_justInfinite_not_finite hNS hJI hInf
  by_cases hHasAb : ∃ (A : LieIdeal K L), A ≠ ⊥ ∧ IsLieAbelian A
  · obtain ⟨A, hAne, hAab⟩ := hHasAb
    have hAquotFin : Module.Finite K (L ⧸ A) := hJI A hAne
    have hAquotNS : ¬ LieAlgebra.IsSolvable (L ⧸ A) :=
      not_solvable_quot_of_abelian_ideal hNS hAab
    exact hInf (h1 K L hZ hJI ⟨A, hAne, hAab, hAquotFin, hAquotNS⟩ hNoeth)
  · push Not at hHasAb
    have hPrime : ∀ (I J : LieIdeal K L), I ≠ ⊥ → J ≠ ⊥ → ⁅I, J⁆ ≠ ⊥ :=
      fun I J hI hJ => prime_of_no_abelian_ideal hJI hInf hHasAb hI hJ
    have hNoSolv : ∀ (I : LieIdeal K L), I ≠ ⊥ → ¬ LieAlgebra.IsSolvable I := by
      intro I hIne hSolv
      obtain ⟨A, hAne, hAab⟩ := exists_abelian_ideal_of_solvable_ideal hIne hSolv
      exact hHasAb A hAne hAab
    set M : LieIdeal K L := sInf {I : LieIdeal K L | I ≠ ⊥}
    by_cases hM : M = ⊥
    · have hResFin : ∀ x : L, x ≠ 0 → ∃ (I : LieIdeal K L), x ∉ I ∧ Module.Finite K (L ⧸ I) := by
        intro x hx0
        have hxAll : ¬ ∀ I : LieIdeal K L, I ≠ ⊥ → x ∈ I := by
          intro hall
          have hspan : LieSubmodule.lieSpan K L ({x} : Set L) ≤ M := by
            refine le_sInf fun I hI => ?_
            rw [LieSubmodule.lieSpan_le]
            intro y hy
            rw [Set.mem_singleton_iff.mp hy]
            exact hall I hI
          rw [hM, le_bot_iff] at hspan
          have hxmem : x ∈ (⊥ : LieIdeal K L) := by
            rw [← hspan]
            exact LieSubmodule.subset_lieSpan (Set.mem_singleton x)
          rw [LieSubmodule.mem_bot] at hxmem
          exact hx0 hxmem
        push Not at hxAll
        obtain ⟨I, hIne, hxI⟩ := hxAll
        exact ⟨I, hxI, hJI I hIne⟩
      exact hInf (h2 K L hNS hZ hPrime hNoSolv hJI hResFin hNoeth)
    · have hMmin : ∀ (I : LieIdeal K L), I ≠ ⊥ → M ≤ I :=
        fun I hIne => sInf_le hIne
      have hMperf : ⁅M, M⁆ = M := by
        apply le_antisymm
        · exact LieSubmodule.lie_le_right M M
        · exact hMmin ⁅M, M⁆ (hPrime M M hM hM)
      have hMfaith : ∀ x : L, (∀ m ∈ M, ⁅x, m⁆ = 0) → x = 0 := by
        let C : LieIdeal K L :=
          { carrier := {x : L | ∀ m ∈ M, ⁅x, m⁆ = 0}
            add_mem' := fun hx hy m hm => by rw [add_lie, hx m hm, hy m hm, add_zero]
            zero_mem' := fun m _ => zero_lie m
            smul_mem' := fun c x hx m hm => by rw [smul_lie, hx m hm, smul_zero]
            lie_mem := fun {x y} hy m hm => by
              have h1 := hy ⁅x, m⁆ (M.lie_mem hm)
              have h2 := hy m hm
              rw [lie_lie, h2, lie_zero, zero_sub, neg_eq_zero]
              exact h1 }
        have hCbot : C = ⊥ := by
          by_contra hCne
          have hMC : M ≤ C := hMmin C hCne
          have hMM : ⁅M, M⁆ = ⊥ := by
            rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule,
              LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
            rintro z ⟨a, b, rfl⟩
            have hab : ⁅a.1, b.1⁆ = 0 := hMC a.2 b.1 b.2
            simp [hab]
          exact hPrime M M hM hM hMM
        intro x hx
        have hxC : x ∈ C := hx
        rw [hCbot, LieSubmodule.mem_bot] at hxC
        exact hxC
      exact hInf (h3 K L hNS hZ hPrime hNoSolv hJI ⟨M, hM, hMmin, hMperf, hMfaith, hJI M hM⟩ hNoeth)

end OMA.R_arxiv_2605_18116_R1_H2_R1

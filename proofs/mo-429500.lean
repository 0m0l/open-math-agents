import OMAStatements.S_mo_429500

namespace OMA.Mo429500Proof

open OMA.S_mo_429500
open scoped commutatorElement

/-! ### Section 1: Basic properties of `wordBall` and `HasPolynomialGrowth` -/

private lemma wordBall_finite {G : Type*} [Group G] (S : Finset G) :
    ∀ r : ℕ, (wordBall S r).Finite
  | 0 => Set.finite_singleton 1
  | r + 1 => by
      have hT : {s : G | s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S}.Finite := by
        have h1 : ({1} : Set G).Finite := Set.finite_singleton 1
        have h2 : (S : Set G).Finite := S.finite_toSet
        have h3 : (Inv.inv '' (S : Set G)).Finite := h2.image Inv.inv
        refine ((h1.union h2).union h3).subset ?_
        rintro s (rfl | hs | hs)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hs)
        · exact Or.inr ⟨s⁻¹, hs, inv_inv s⟩
      have hprod := (wordBall_finite S r).prod hT
      refine (hprod.image fun p : G × G => p.1 * p.2).subset ?_
      rintro g ⟨x, hx, s, hs, rfl⟩
      exact ⟨(x, s), ⟨hx, hs⟩, rfl⟩

private lemma one_mem_wordBall {G : Type*} [Group G] (S : Finset G) :
    ∀ r : ℕ, (1 : G) ∈ wordBall S r
  | 0 => Set.mem_singleton 1
  | r + 1 => ⟨1, one_mem_wordBall S r, 1, Or.inl rfl, (mul_one 1).symm⟩

private lemma wordBall_succ_subset {G : Type*} [Group G] (S : Finset G) (r : ℕ) :
    wordBall S r ⊆ wordBall S (r + 1) :=
  fun x hx => ⟨x, hx, 1, Or.inl rfl, (mul_one x).symm⟩

private lemma wordBall_mono {G : Type*} [Group G] (S : Finset G) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    wordBall S r₁ ⊆ wordBall S r₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (wordBall_succ_subset S _)

private lemma wordBall_mul {G : Type*} [Group G] (S : Finset G) {r₁ r₂ : ℕ} {x y : G}
    (hx : x ∈ wordBall S r₁) (hy : y ∈ wordBall S r₂) :
    x * y ∈ wordBall S (r₁ + r₂) := by
  induction r₂ generalizing y with
  | zero =>
      simp only [wordBall, Set.mem_singleton_iff] at hy
      subst hy
      simpa using hx
  | succ r₂ ih =>
      rcases hy with ⟨z, hz, s, hs, rfl⟩
      refine ⟨x * z, ih hz, s, hs, ?_⟩
      rw [mul_assoc]

private lemma wordBall_inv {G : Type*} [Group G] (S : Finset G) {r : ℕ} {x : G}
    (hx : x ∈ wordBall S r) : x⁻¹ ∈ wordBall S r := by
  induction r generalizing x with
  | zero =>
      simp only [wordBall, Set.mem_singleton_iff] at hx
      subst hx
      simp [wordBall]
  | succ r ih =>
      rcases hx with ⟨y, hy, s, hs, rfl⟩
      have hs' : s⁻¹ = 1 ∨ s⁻¹ ∈ S ∨ (s⁻¹)⁻¹ ∈ S := by
        rcases hs with rfl | hs | hs
        · exact Or.inl inv_one
        · exact Or.inr (Or.inr (by simpa using hs))
        · exact Or.inr (Or.inl hs)
      have h1 : s⁻¹ ∈ wordBall S 1 := ⟨1, one_mem_wordBall S 0, s⁻¹, hs', (one_mul _).symm⟩
      have := wordBall_mul S h1 (ih hy)
      rwa [Nat.one_add, ← mul_inv_rev] at this

private lemma mem_wordBall_one {G : Type*} [Group G] (S : Finset G) {s : G} (hs : s ∈ S) :
    s ∈ wordBall S 1 :=
  ⟨1, one_mem_wordBall S 0, s, Or.inr (Or.inl hs), (one_mul s).symm⟩

private lemma exists_mem_wordBall_of_closure {G : Type*} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ r : ℕ, g ∈ wordBall S r := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  refine Subgroup.closure_induction (p := fun x _ => ∃ r : ℕ, x ∈ wordBall S r) ?_ ?_ ?_ ?_ hg
  · intro x hx
    exact ⟨1, mem_wordBall_one S hx⟩
  · exact ⟨0, one_mem_wordBall S 0⟩
  · rintro x y _ _ ⟨r₁, hx⟩ ⟨r₂, hy⟩
    exact ⟨r₁ + r₂, wordBall_mul S hx hy⟩
  · rintro x _ ⟨r, hx⟩
    exact ⟨r, wordBall_inv S hx⟩

private lemma wordBall_image_hom {G H : Type*} [Group G] [Group H] [DecidableEq H]
    (f : G →* H) (S : Finset G) :
    ∀ r : ℕ, f '' wordBall S r = wordBall (S.image f) r
  | 0 => by simp [wordBall]
  | r + 1 => by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, rfl⟩
        refine ⟨f x, ?_, f s, ?_, map_mul f x s⟩
        · rw [← wordBall_image_hom f S r]; exact ⟨x, hx, rfl⟩
        · rcases hs with rfl | hs | hs
          · exact Or.inl (map_one f)
          · exact Or.inr (Or.inl (Finset.mem_image_of_mem f hs))
          · exact Or.inr (Or.inr (by rw [← map_inv]; exact Finset.mem_image_of_mem f hs))
      · rintro ⟨y₁, hy₁, t, ht, rfl⟩
        rw [← wordBall_image_hom f S r] at hy₁
        rcases hy₁ with ⟨x, hx, rfl⟩
        rcases ht with rfl | ht | ht
        · exact ⟨x * 1, ⟨x, hx, 1, Or.inl rfl, rfl⟩, by simp⟩
        · rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
          exact ⟨x * s, ⟨x, hx, s, Or.inr (Or.inl hs), rfl⟩, map_mul f x s⟩
        · rcases Finset.mem_image.mp ht with ⟨s, hs, hs_eq⟩
          have ht_eq : t = f s⁻¹ := by rw [map_inv, hs_eq, inv_inv]
          exact ⟨x * s⁻¹, ⟨x, hx, s⁻¹, Or.inr (Or.inr (by simpa using hs)), rfl⟩,
            by rw [map_mul, ← ht_eq]⟩

private lemma wordBall_subset_of_generators_in_ball {G : Type*} [Group G]
    (S₁ S₂ : Finset G) (L : ℕ) (hL : ∀ s ∈ S₁, s ∈ wordBall S₂ L) :
    ∀ r : ℕ, wordBall S₁ r ⊆ wordBall S₂ (L * r)
  | 0 => by simp [wordBall]
  | r + 1 => by
      rintro g ⟨x, hx, s, hs, rfl⟩
      have hx' : x ∈ wordBall S₂ (L * r) := wordBall_subset_of_generators_in_ball S₁ S₂ L hL r hx
      have hs' : s ∈ wordBall S₂ L := by
        rcases hs with rfl | hs | hs
        · exact one_mem_wordBall S₂ L
        · exact hL s hs
        · simpa using wordBall_inv S₂ (hL s⁻¹ hs)
      have := wordBall_mul S₂ hx' hs'
      rwa [Nat.mul_succ]

private lemma hasPolynomialGrowth_of_gens {G : Type*} [Group G]
    (hG : HasPolynomialGrowth G) (S' : Finset G) :
    ∃ C d : ℕ, ∀ r : ℕ, (wordBall S' r).ncard ≤ C * (r + 1) ^ d := by
  classical
  rcases hG with ⟨S, hS, C, d, hbound⟩
  have hL : ∀ s ∈ S', ∃ k : ℕ, s ∈ wordBall S k :=
    fun s _ => exists_mem_wordBall_of_closure S hS s
  choose k hk using hL
  let L : ℕ := S'.attach.sup (fun s => k s.1 s.2) + 1
  have hgen : ∀ s ∈ S', s ∈ wordBall S L := by
    intro s hs
    have hle : k s hs ≤ L := le_trans (Finset.le_sup (f := fun t : {x // x ∈ S'} => k t.1 t.2)
      (Finset.mem_attach S' ⟨s, hs⟩)) (Nat.le_succ _)
    exact wordBall_mono S hle (hk s hs)
  refine ⟨C * L ^ d, d, fun r => ?_⟩
  have hsub := wordBall_subset_of_generators_in_ball S' S L hgen r
  have h1 : (wordBall S' r).ncard ≤ (wordBall S (L * r)).ncard :=
    Set.ncard_le_ncard hsub (wordBall_finite S (L * r))
  have h2 := (hbound (L * r)).2
  have h3 : L * r + 1 ≤ L * (r + 1) := by
    rw [Nat.mul_succ]
    have : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    omega
  calc
    (wordBall S' r).ncard ≤ C * (L * r + 1) ^ d := h1.trans h2
    _ ≤ C * (L * (r + 1)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h3 d)
    _ = C * L ^ d * (r + 1) ^ d := by rw [mul_pow, mul_assoc]

private lemma hasPolynomialGrowth_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth H := by
  classical
  rcases hG with ⟨S, hS, C, d, hbound⟩
  refine ⟨S.image f, ?_, C, d, fun r => ⟨wordBall_finite _ r, ?_⟩⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]
  · rw [← wordBall_image_hom f S r]
    exact (Set.ncard_image_le (wordBall_finite S r)).trans (hbound r).2

private lemma hasPolynomialGrowth_iff_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : HasPolynomialGrowth G ↔ HasPolynomialGrowth H :=
  ⟨hasPolynomialGrowth_of_surjective e.toMonoidHom e.surjective,
   hasPolynomialGrowth_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

private lemma hasPolynomialGrowth_of_fg_subgroup {G : Type*} [Group G]
    (H : Subgroup G) [Group.FG H] (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth H := by
  classical
  obtain ⟨S_H, hSH⟩ := (Group.fg_iff.mp (inferInstance : Group.FG H))
  let S : Finset H := hSH.2.toFinset
  have hS_clos : Subgroup.closure (S : Set H) = ⊤ := by
    simpa [S] using hSH.1
  obtain ⟨C, d, hbound⟩ := hasPolynomialGrowth_of_gens hG (S.image H.subtype)
  refine ⟨S, hS_clos, C, d, fun r => ⟨wordBall_finite S r, ?_⟩⟩
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  rw [← Set.ncard_image_of_injective (wordBall S r) hinj, wordBall_image_hom H.subtype S r]
  exact hbound r

/-- Schreier rewriting: if a finite-index subgroup `H ≤ G` has polynomial growth and `G` is f.g.,
then `G` has polynomial growth. -/
private lemma hasPolynomialGrowth_of_finiteIndex {G : Type*} [Group G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] (hH : HasPolynomialGrowth H) :
    HasPolynomialGrowth G := by
  classical
  obtain ⟨SG_set, hSG_clos, hSG_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let S : Finset G := hSG_fin.toFinset
  have hS_clos : Subgroup.closure (S : Set G) = ⊤ := by simpa [S] using hSG_clos
  -- Right coset transversal T for H in G (via G ⧸ H with quotient on the left: H * t)
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  -- Pick representative for each left coset of H: using g⁻¹ so g ∈ H * rep(g)
  let rep_coset : (G ⧸ H) → G := fun q =>
    if q = (QuotientGroup.mk 1 : G ⧸ H) then 1 else (Quotient.out q)⁻¹
  have hrep_mem : ∀ g : G, g * (rep_coset (QuotientGroup.mk g⁻¹))⁻¹ ∈ H := by
    intro g
    by_cases h1 : (QuotientGroup.mk g⁻¹ : G ⧸ H) = QuotientGroup.mk 1
    · simp only [rep_coset, h1, ↓reduceIte, inv_one, mul_one]
      have hmem : (g⁻¹)⁻¹ * 1 ∈ H := QuotientGroup.eq.mp h1
      simpa using hmem
    · simp only [rep_coset, h1, ↓reduceIte, inv_inv]
      have hout : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H)) : G ⧸ H) =
          QuotientGroup.mk g⁻¹ := Quotient.out_eq _
      rw [QuotientGroup.eq] at hout
      simpa [mul_assoc] using H.inv_mem hout
  let T : Finset G := Finset.univ.image rep_coset
  have h1T : (1 : G) ∈ T :=
    Finset.mem_image.mpr ⟨QuotientGroup.mk 1, Finset.mem_univ _, by simp [rep_coset]⟩
  let S1 : Finset G := insert 1 (S ∪ S.image Inv.inv)
  let stepH : G → G → H := fun t s =>
    ⟨t * s * (rep_coset (QuotientGroup.mk (t * s)⁻¹))⁻¹, hrep_mem (t * s)⟩
  let U : Finset H := (T ×ˢ S1).image fun p => stepH p.1 p.2
  -- Every element of wordBall S r equals (h : G) * t for some h ∈ wordBall U r and t ∈ T
  have hdecomp : ∀ r : ℕ, ∀ g ∈ wordBall S r,
      ∃ h ∈ wordBall U r, ∃ t ∈ T, g = (h : G) * t := by
    intro r
    induction r with
    | zero =>
        intro g hg
        simp only [wordBall, Set.mem_singleton_iff] at hg
        subst hg
        exact ⟨1, one_mem_wordBall U 0, 1, h1T, by simp⟩
    | succ r ih =>
        rintro g ⟨x, hx, s, hs, rfl⟩
        obtain ⟨h, hh, t, ht, rfl⟩ := ih x hx
        have hs1 : s ∈ S1 := by
          simp only [S1, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          rcases hs with rfl | hs | hs
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hs)
          · exact Or.inr (Or.inr ⟨s⁻¹, hs, inv_inv s⟩)
        let u : H := stepH t s
        have huU : u ∈ U := Finset.mem_image.mpr ⟨(t, s), Finset.mem_product.mpr ⟨ht, hs1⟩, rfl⟩
        let t' : G := rep_coset (QuotientGroup.mk (t * s)⁻¹)
        have ht'T : t' ∈ T := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        refine ⟨h * u, ⟨h, hh, u, Or.inr (Or.inl huU), rfl⟩, t', ht'T, ?_⟩
        simp only [Subgroup.coe_mul, u, stepH, t', mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨C, d, hU_bound⟩ := hasPolynomialGrowth_of_gens hH U
  refine ⟨S, hS_clos, T.card * C, d, fun r => ⟨wordBall_finite S r, ?_⟩⟩
  have hsub : wordBall S r ⊆ (fun p : H × G => (p.1 : G) * p.2) '' (wordBall U r ×ˢ (T : Set G)) := by
    intro g hg
    obtain ⟨h, hh, t, ht, rfl⟩ := hdecomp r g hg
    exact ⟨(h, t), ⟨hh, ht⟩, rfl⟩
  have hfin_prod : (wordBall U r ×ˢ (T : Set G)).Finite := (wordBall_finite U r).prod T.finite_toSet
  calc
    (wordBall S r).ncard
        ≤ ((fun p : H × G => (p.1 : G) * p.2) '' (wordBall U r ×ˢ (T : Set G))).ncard :=
          Set.ncard_le_ncard hsub (hfin_prod.image _)
    _ ≤ (wordBall U r ×ˢ (T : Set G)).ncard := Set.ncard_image_le hfin_prod
    _ = (wordBall U r).ncard * (T : Set G).ncard := Set.ncard_prod
    _ = T.card * (wordBall U r).ncard := by rw [Set.ncard_coe_finset, mul_comm]
    _ ≤ T.card * (C * (r + 1) ^ d) := Nat.mul_le_mul_left T.card (hU_bound r)
    _ = T.card * C * (r + 1) ^ d := by rw [mul_assoc]

private lemma hasPolynomialGrowth_z : HasPolynomialGrowth (Multiplicative ℤ) := by
  let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  refine ⟨S, ?_, 3, 1, fun r => ⟨wordBall_finite S r, ?_⟩⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) := by
      simp [← ofAdd_zsmul]
    rw [hx]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) _
  · have hsub : wordBall S r ⊆ Multiplicative.ofAdd '' (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ) := by
      induction r with
      | zero =>
          intro x hx
          simp only [wordBall, Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨0, by simp, rfl⟩
      | succ r ih =>
          rintro x ⟨y, hy, s, hs, rfl⟩
          obtain ⟨k, hk, rfl⟩ := ih hy
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          have hs_cases : s = 1 ∨ s = Multiplicative.ofAdd (1 : ℤ) ∨ s = Multiplicative.ofAdd (-1 : ℤ) := by
            rcases hs with rfl | hs | hs
            · exact Or.inl rfl
            · simp only [S, Finset.mem_singleton] at hs; exact Or.inr (Or.inl hs)
            · simp only [S, Finset.mem_singleton] at hs
              exact Or.inr (Or.inr (by rw [← inv_inv s, hs]; rfl))
          rcases hs_cases with rfl | rfl | rfl
          · exact ⟨k, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by simp⟩
          · exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, rfl⟩
          · exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by
              rw [← ofAdd_add, sub_eq_add_neg]⟩
    have hfin : (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ).Finite := Finset.finite_toSet _
    calc
      (wordBall S r).ncard
          ≤ (Multiplicative.ofAdd '' (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ)).ncard :=
            Set.ncard_le_ncard hsub (hfin.image _)
      _ ≤ (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ).ncard := Set.ncard_image_le hfin
      _ = (Finset.Icc (-(r : ℤ)) (r : ℤ)).card := Set.ncard_coe_finset _
      _ = 2 * r + 1 := by simp [Int.card_Icc]; omega
      _ ≤ 3 * (r + 1) ^ 1 := by simp; omega

/-! ### Section 2: All subgroups of poly-ℤ groups are f.g.; Central cyclic series → polynomial growth -/

private lemma subgroup_fg_of_semidirect_z {N : Type*} [Group N] (φ : MulAut N)
    (hN : ∀ K : Subgroup N, Group.FG K) :
    ∀ K : Subgroup (N ⋊[zAction φ] Multiplicative ℤ), Group.FG K := by
  classical
  intro K
  let π : (N ⋊[zAction φ] Multiplicative ℤ) →* Multiplicative ℤ := SemidirectProduct.rightHom
  let K_N : Subgroup N := K.comap SemidirectProduct.inl
  haveI : Group.FG K_N := hN K_N
  obtain ⟨S_N, hSN_clos, hSN_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG K_N)
  let Q : Subgroup (Multiplicative ℤ) := K.map π
  haveI : IsCyclic Q := inferInstance
  obtain ⟨q0, hq0⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨g0, hg0K, hg0_eq⟩ : ∃ g0 ∈ K, π g0 = q0.1 := by
    rcases q0.2 with ⟨g, hg, hge⟩
    exact ⟨g, hg, hge⟩
  let S : Set K :=
    insert ⟨g0, hg0K⟩ ((fun x : K_N => (⟨SemidirectProduct.inl x.1, x.2⟩ : K)) '' S_N)
  refine Group.fg_iff.mpr ⟨S, ?_, (hSN_fin.image _).insert _⟩
  rw [eq_top_iff]
  rintro ⟨g, hgK⟩ _
  have hmemQ : (⟨π g, ⟨g, hgK, rfl⟩⟩ : Q) ∈ Subgroup.zpowers q0 := hq0 ⟨π g, ⟨g, hgK, rfl⟩⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmemQ
  have hπ_eq : π (g * g0⁻¹ ^ m) = 1 := by
    rw [map_mul, map_zpow, map_inv, hg0_eq]
    have hm' : q0.1 ^ m = π g := congrArg Subtype.val hm
    rw [← hm', inv_zpow, mul_inv_cancel]
  have hker : g * g0⁻¹ ^ m ∈ MonoidHom.ker π := hπ_eq
  have hval : ∃ n : N, SemidirectProduct.inl n = g * g0⁻¹ ^ m := by
    refine ⟨(g * g0⁻¹ ^ m).left, ?_⟩
    ext
    · rfl
    · exact hπ_eq.symm
  obtain ⟨n, hn⟩ := hval
  have hn_mem : n ∈ K_N := by
    show SemidirectProduct.inl n ∈ K
    rw [hn]
    exact K.mul_mem hgK (K.zpow_mem (K.inv_mem hg0K) m)
  have h1 : (⟨SemidirectProduct.inl n, hn_mem⟩ : K) ∈ Subgroup.closure S := by
    have hcl : (⟨n, hn_mem⟩ : K_N) ∈ Subgroup.closure S_N := by rw [hSN_clos]; trivial
    let ι : K_N →* K :=
      { toFun := fun x => ⟨SemidirectProduct.inl x.1, x.2⟩
        map_one' := by ext <;> simp
        map_mul' := fun x y => by ext <;> simp }
    have hmap : ι ⟨n, hn_mem⟩ ∈ (Subgroup.closure S_N).map ι := ⟨⟨n, hn_mem⟩, hcl, rfl⟩
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono (Set.subset_insert _ _) hmap
  have h2 : (⟨g0, hg0K⟩ : K) ^ m ∈ Subgroup.closure S :=
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) m
  have hprod := Subgroup.mul_mem _ h1 h2
  convert hprod using 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow]
  rw [hn, mul_assoc, inv_zpow, inv_mul_cancel, mul_one]

/-- A finite central cyclic series `⊥ = sub 0 ≤ sub 1 ≤ ... ≤ sub m = ⊤` of `H`. -/
private structure CentralCyclicSeries (H : Type*) [Group H] (m : ℕ) where
  sub : Fin (m + 1) → Subgroup H
  bot_eq : sub 0 = ⊥
  top_eq : sub (Fin.last m) = ⊤
  mono : ∀ i : Fin m, sub i.castSucc ≤ sub i.succ
  central : ∀ (i : Fin m) (g : H) (x : H), x ∈ sub i.succ → g * x * g⁻¹ * x⁻¹ ∈ sub i.castSucc
  gen : Fin m → H
  gen_mem : ∀ i : Fin m, gen i ∈ sub i.succ
  step_gen : ∀ (i : Fin m) (x : H), x ∈ sub i.succ →
    ∃ y ∈ sub i.castSucc, ∃ e : ℤ, x = y * (gen i) ^ e

private lemma central_normal {H : Type*} [Group H] {m : ℕ} (cs : CentralCyclicSeries H m)
    (i : Fin (m + 1)) : (cs.sub i).Normal := by
  constructor
  intro x hx g
  induction i using Fin.inductionOn with
  | zero =>
      rw [cs.bot_eq] at hx ⊢
      simp only [Subgroup.mem_bot] at hx ⊢
      subst hx
      simp
  | succ j ih =>
      have hcomm : g * x * g⁻¹ * x⁻¹ ∈ cs.sub j.castSucc := cs.central j g x hx
      have hle : cs.sub j.castSucc ≤ cs.sub j.succ := cs.mono j
      have hmul := (cs.sub j.succ).mul_mem (hle hcomm) hx
      simpa [mul_assoc] using hmul

/-- Any group with a `CentralCyclicSeries` has polynomial growth! -/
private lemma hasPolynomialGrowth_of_centralCyclicSeries {H : Type*} [Group H]
    {m : ℕ} (cs : CentralCyclicSeries H m) : HasPolynomialGrowth H := by
  classical
  induction m generalizing H with
  | zero =>
      refine ⟨∅, ?_, 1, 0, fun r => ⟨wordBall_finite _ r, ?_⟩⟩
      · rw [eq_top_iff]
        intro x _
        have hx : x ∈ cs.sub 0 := by change x ∈ cs.sub (Fin.last 0); rw [cs.top_eq]; trivial
        rw [cs.bot_eq, Subgroup.mem_bot] at hx
        subst hx; exact Subgroup.one_mem _
      · have hsub : wordBall (∅ : Finset H) r ⊆ {1} := by
          intro x hx
          have hx0 : x ∈ cs.sub 0 := by change x ∈ cs.sub (Fin.last 0); rw [cs.top_eq]; trivial
          rw [cs.bot_eq, Subgroup.mem_bot] at hx0
          exact hx0
        calc
          (wordBall (∅ : Finset H) r).ncard ≤ ({1} : Set H).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton 1)
          _ = 1 := Set.ncard_singleton 1
          _ = 1 * (r + 1) ^ 0 := by simp
  | succ m ih =>
      let K : Subgroup H := cs.sub (Fin.last m).castSucc
      haveI hK_norm : K.Normal := central_normal cs (Fin.last m).castSucc
      -- Restrict the central cyclic series to K
      let csK : CentralCyclicSeries K m :=
        { sub := fun i => (cs.sub i.castSucc).subgroupOf K
          bot_eq := by
            ext ⟨x, hx⟩
            simp [Subgroup.mem_subgroupOf, cs.bot_eq]
          top_eq := by
            ext ⟨x, hx⟩
            simp [Subgroup.mem_subgroupOf, K, hx]
          mono := fun i ⟨x, hx⟩ hx' => cs.mono i.castSucc hx'
          central := fun i ⟨g, _⟩ ⟨x, _⟩ hx => cs.central i.castSucc g x hx
          gen := fun i => ⟨cs.gen i.castSucc, by
            have hle : ∀ (a b : Fin (m + 2)), a ≤ b → cs.sub a ≤ cs.sub b := by
              intro a b hab
              induction b using Fin.inductionOn with
              | zero =>
                  have : a = 0 := Fin.le_zero_iff.mp hab
                  subst this; exact le_rfl
              | succ j ihb =>
                  rcases eq_or_lt_of_le hab with rfl | hlt
                  · exact le_rfl
                  · exact (ihb (Fin.le_castSucc_iff.mpr hlt)).trans (cs.mono j)
            exact hle i.castSucc.succ (Fin.last m).castSucc (by
              simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
              omega) (cs.gen_mem i.castSucc)⟩
          gen_mem := fun i => cs.gen_mem i.castSucc
          step_gen := fun i ⟨x, hx⟩ hx' => by
            obtain ⟨y, hy, e, heq⟩ := cs.step_gen i.castSucc x hx'
            have hyK : y ∈ K := by
              have hle : ∀ (a b : Fin (m + 2)), a ≤ b → cs.sub a ≤ cs.sub b := by
                intro a b hab
                induction b using Fin.inductionOn with
                | zero =>
                    have : a = 0 := Fin.le_zero_iff.mp hab
                    subst this; exact le_rfl
                | succ j ihb =>
                    rcases eq_or_lt_of_le hab with rfl | hlt
                    · exact le_rfl
                    · exact (ihb (Fin.le_castSucc_iff.mpr hlt)).trans (cs.mono j)
              exact hle i.castSucc.castSucc (Fin.last m).castSucc (by
                simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega) hy
            exact ⟨⟨y, hyK⟩, hy, e, Subtype.ext heq⟩ }
      have hK_poly : HasPolynomialGrowth K := ih csK
      -- Generators of K and top generator z
      let SK : Finset K := Finset.univ.image csK.gen
      have hSK_clos : Subgroup.closure (SK : Set K) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hrec : ∀ j : Fin (m + 1), ∀ y ∈ csK.sub j, y ∈ Subgroup.closure (SK : Set K) := by
          intro j
          induction j using Fin.inductionOn with
          | zero =>
              intro y hy
              rw [csK.bot_eq, Subgroup.mem_bot] at hy
              subst hy; exact Subgroup.one_mem _
          | succ i ihi =>
              intro y hy
              obtain ⟨y0, hy0, e, rfl⟩ := csK.step_gen i y hy
              exact Subgroup.mul_mem _ (ihi y0 hy0)
                (Subgroup.zpow_mem _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i))) e)
        exact hrec (Fin.last m) x (by rw [csK.top_eq]; trivial)
      let z : H := cs.gen (Fin.last m)
      let S : Finset H := insert z (SK.image K.subtype)
      have hS_clos : Subgroup.closure (S : Set H) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ cs.sub (Fin.last (m + 1)) := by rw [cs.top_eq]; trivial
        obtain ⟨y, hy, e, rfl⟩ := cs.step_gen (Fin.last m) x hx
        have hy_clos : y ∈ Subgroup.closure (S : Set H) := by
          have hyK : (⟨y, hy⟩ : K) ∈ Subgroup.closure (SK : Set K) := by rw [hSK_clos]; trivial
          have hmap : K.subtype ⟨y, hy⟩ ∈ (Subgroup.closure (SK : Set K)).map K.subtype :=
            ⟨⟨y, hy⟩, hyK, rfl⟩
          rw [MonoidHom.map_closure, ← Finset.coe_image] at hmap
          exact Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert z _)) hmap
        exact Subgroup.mul_mem _ hy_clos
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (Finset.mem_insert_self z _)) e)
      -- Conjugation by z^k on K via a clean helper conjK
      let conjK : ℤ → K → K := fun k y => ⟨z ^ k * (y : H) * (z ^ k)⁻¹, hK_norm.conj_mem y.1 y.2 (z ^ k)⟩
      have hconj_gen : ∀ u : Fin m, ∃ Cu : ℕ, ∀ k : ℤ,
          conjK k (csK.gen u) ∈ wordBall SK (Cu * (k.natAbs + 1) ^ m) := by
        intro u
        have hstep_K : ∀ (j : Fin (m + 1)), ∀ y ∈ csK.sub j, ∃ Cy : ℕ, ∀ k : ℤ,
            conjK k y ∈ wordBall SK (Cy * (k.natAbs + 1) ^ j.val) := by
          intro j
          induction j using Fin.inductionOn with
          | zero =>
              intro y hy
              rw [csK.bot_eq, Subgroup.mem_bot] at hy
              subst hy
              refine ⟨0, fun k => ?_⟩
              have heq : conjK k 1 = 1 := by ext; simp [conjK]
              rw [heq]; exact one_mem_wordBall SK _
          | succ i ihi =>
              have hgen_i : ∃ Ci : ℕ, ∀ k : ℤ,
                  conjK k (csK.gen i) ∈ wordBall SK (Ci * (k.natAbs + 1) ^ (i.val + 1)) := by
                set w : K := csK.gen i
                have hc1_mem : z * (w : H) * z⁻¹ * (w : H)⁻¹ ∈ cs.sub i.castSucc.castSucc :=
                  cs.central i.castSucc z (w : H) (csK.gen_mem i)
                have hc2_mem : z⁻¹ * (w : H) * z * (w : H)⁻¹ ∈ cs.sub i.castSucc.castSucc := by
                  simpa using cs.central i.castSucc z⁻¹ (w : H) (csK.gen_mem i)
                have hc1_K : z * (w : H) * z⁻¹ * (w : H)⁻¹ ∈ K :=
                  K.mul_mem (hK_norm.conj_mem w.1 w.2 z) (K.inv_mem w.2)
                have hc2_K : z⁻¹ * (w : H) * z * (w : H)⁻¹ ∈ K :=
                  K.mul_mem (by simpa using hK_norm.conj_mem w.1 w.2 z⁻¹) (K.inv_mem w.2)
                let c1 : K := ⟨z * (w : H) * z⁻¹ * (w : H)⁻¹, hc1_K⟩
                let c2 : K := ⟨z⁻¹ * (w : H) * z * (w : H)⁻¹, hc2_K⟩
                obtain ⟨C1, hC1⟩ := ihi c1 hc1_mem
                obtain ⟨C2, hC2⟩ := ihi c2 hc2_mem
                let Ci := max C1 C2 + 1
                refine ⟨Ci, fun k => ?_⟩
                have hpos : ∀ n : ℕ, conjK (n : ℤ) w ∈ wordBall SK (Ci * (n + 1) ^ (i.val + 1)) := by
                  intro n
                  induction n with
                  | zero =>
                      have h1 : w ∈ wordBall SK 1 :=
                        mem_wordBall_one SK (Finset.mem_image_of_mem _ (Finset.mem_univ i))
                      have hle : 1 ≤ Ci * (0 + 1) ^ (i.val + 1) := by
                        simp only [Nat.zero_add, one_pow, mul_one, Ci]; omega
                      have heq : conjK ((0 : ℕ) : ℤ) w = w := by ext; simp [conjK]
                      rw [heq]; exact wordBall_mono SK hle h1
                  | succ n ihn =>
                      have heq : conjK ((n + 1 : ℕ) : ℤ) w = conjK (n : ℤ) c1 * conjK (n : ℤ) w := by
                        ext; simp only [Subgroup.coe_mul, conjK, c1]; push_cast
                        rw [zpow_add, zpow_one]; group
                      rw [heq]
                      have h1 : conjK (n : ℤ) c1 ∈ wordBall SK (C1 * (n + 1) ^ i.val) := by
                        simpa using hC1 (n : ℤ)
                      have hmul := wordBall_mul SK h1 ihn
                      refine wordBall_mono SK ?_ hmul
                      have hle1 : C1 ≤ Ci := le_trans (le_max_left _ _) (Nat.le_succ _)
                      have hpow_le : (n + 1) ^ i.val ≤ (n + 1 + 1) ^ i.val :=
                        Nat.pow_le_pow_left (Nat.le_succ _) _
                      calc
                        C1 * (n + 1) ^ i.val + Ci * (n + 1) ^ (i.val + 1)
                            ≤ Ci * (n + 1) ^ i.val + Ci * (n + 1) ^ (i.val + 1) :=
                              Nat.add_le_add_right (Nat.mul_le_mul_right _ hle1) _
                        _ = Ci * ((n + 1) ^ i.val * (n + 2)) := by rw [pow_succ]; ring
                        _ ≤ Ci * ((n + 2) ^ i.val * (n + 2)) :=
                              Nat.mul_le_mul_left Ci (Nat.mul_le_mul_right _ hpow_le)
                        _ = Ci * (n + 1 + 1) ^ (i.val + 1) := by rw [pow_succ]
                have hneg : ∀ n : ℕ, conjK (-(n : ℤ)) w ∈ wordBall SK (Ci * (n + 1) ^ (i.val + 1)) := by
                  intro n
                  induction n with
                  | zero =>
                      have h1 : w ∈ wordBall SK 1 :=
                        mem_wordBall_one SK (Finset.mem_image_of_mem _ (Finset.mem_univ i))
                      have hle : 1 ≤ Ci * (0 + 1) ^ (i.val + 1) := by
                        simp only [Nat.zero_add, one_pow, mul_one, Ci]; omega
                      have heq : conjK (-((0 : ℕ) : ℤ)) w = w := by ext; simp [conjK]
                      rw [heq]; exact wordBall_mono SK hle h1
                  | succ n ihn =>
                      have heq : conjK (-((n + 1 : ℕ) : ℤ)) w = conjK (-(n : ℤ)) c2 * conjK (-(n : ℤ)) w := by
                        ext; simp only [Subgroup.coe_mul, conjK, c2]; push_cast
                        rw [neg_add, zpow_add, zpow_neg_one]; group
                      rw [heq]
                      have h1 : conjK (-(n : ℤ)) c2 ∈ wordBall SK (C2 * (n + 1) ^ i.val) := by
                        simpa using hC2 (-(n : ℤ))
                      have hmul := wordBall_mul SK h1 ihn
                      refine wordBall_mono SK ?_ hmul
                      have hle2 : C2 ≤ Ci := le_trans (le_max_right _ _) (Nat.le_succ _)
                      have hpow_le : (n + 1) ^ i.val ≤ (n + 1 + 1) ^ i.val :=
                        Nat.pow_le_pow_left (Nat.le_succ _) _
                      calc
                        C2 * (n + 1) ^ i.val + Ci * (n + 1) ^ (i.val + 1)
                            ≤ Ci * (n + 1) ^ i.val + Ci * (n + 1) ^ (i.val + 1) :=
                              Nat.add_le_add_right (Nat.mul_le_mul_right _ hle2) _
                        _ = Ci * ((n + 1) ^ i.val * (n + 2)) := by rw [pow_succ]; ring
                        _ ≤ Ci * ((n + 2) ^ i.val * (n + 2)) :=
                              Nat.mul_le_mul_left Ci (Nat.mul_le_mul_right _ hpow_le)
                        _ = Ci * (n + 1 + 1) ^ (i.val + 1) := by rw [pow_succ]
                cases k with
                | ofNat n => simpa using hpos n
                | negSucc n =>
                    have hne : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
                    rw [hne, Int.natAbs_neg, Int.natAbs_natCast]
                    exact hneg (n + 1)
              intro y hy
              obtain ⟨y0, hy0, e, rfl⟩ := csK.step_gen i y hy
              obtain ⟨Cy0, hCy0⟩ := ihi y0 hy0
              obtain ⟨Ci, hCi⟩ := hgen_i
              refine ⟨Cy0 + e.natAbs * Ci, fun k => ?_⟩
              have heq : conjK k (y0 * csK.gen i ^ e) = conjK k y0 * (conjK k (csK.gen i)) ^ e := by
                ext
                simp only [Subgroup.coe_mul, Subgroup.coe_zpow, conjK]
                rw [conj_zpow]
                group
              rw [heq]
              have hzpow : ∀ (a : K) (L : ℕ), a ∈ wordBall SK L → a ^ e ∈ wordBall SK (e.natAbs * L) := by
                intro a L ha
                have hnat : ∀ n : ℕ, a ^ n ∈ wordBall SK (n * L) := by
                  intro n; induction n with
                  | zero => simp [one_mem_wordBall]
                  | succ n ihn => rw [pow_succ, Nat.succ_mul]; exact wordBall_mul SK ihn ha
                cases e with
                | ofNat n => simpa using hnat n
                | negSucc n => rw [zpow_negSucc]; simpa using wordBall_inv SK (hnat (n + 1))
              have hmul := wordBall_mul SK (hCy0 k) (hzpow _ _ (hCi k))
              refine wordBall_mono SK ?_ hmul
              have hpow_le : (k.natAbs + 1) ^ i.val ≤ (k.natAbs + 1) ^ (i.val + 1) :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
              calc
                Cy0 * (k.natAbs + 1) ^ i.val + e.natAbs * (Ci * (k.natAbs + 1) ^ (i.val + 1))
                    ≤ Cy0 * (k.natAbs + 1) ^ (i.val + 1) + e.natAbs * Ci * (k.natAbs + 1) ^ (i.val + 1) := by
                      rw [mul_assoc]
                      exact Nat.add_le_add_right (Nat.mul_le_mul_left Cy0 hpow_le) _
                _ = (Cy0 + e.natAbs * Ci) * (k.natAbs + 1) ^ (i.val + 1) := by ring
        have hmem : csK.gen u ∈ csK.sub (Fin.last m) := by rw [csK.top_eq]; trivial
        simpa using hstep_K (Fin.last m) (csK.gen u) hmem
      choose Cu hCu using hconj_gen
      let C0 : ℕ := (Finset.univ : Finset (Fin m)).sup Cu + 1
      -- Every element of wordBall S r can be written as (k : H) * z^e with |e| ≤ r
      -- and k ∈ wordBall SK (r * C0 * (r + 1)^m)
      have hdecomp : ∀ r : ℕ, ∀ x ∈ wordBall S r,
          ∃ k ∈ wordBall SK (r * (C0 * (r + 1) ^ m)), ∃ e : ℤ, e.natAbs ≤ r ∧ x = (k : H) * z ^ e := by
        intro r
        induction r with
        | zero =>
            intro x hx
            simp only [wordBall, Set.mem_singleton_iff] at hx
            subst hx
            exact ⟨1, by simpa using one_mem_wordBall SK 0, 0, le_rfl, by simp⟩
        | succ r ihr =>
            rintro x ⟨y, hy, s, hs, rfl⟩
            obtain ⟨k, hk, e, he, rfl⟩ := ihr y hy
            have hmono_k : k ∈ wordBall SK (r * (C0 * (r + 1 + 1) ^ m)) := by
              refine wordBall_mono SK ?_ hk
              exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left C0 (Nat.pow_le_pow_left (Nat.le_succ _) m))
            have hcases : s = 1 ∨ s = z ∨ s = z⁻¹ ∨
                (∃ u : Fin m, s = (csK.gen u : H) ∨ s = ((csK.gen u : H))⁻¹) := by
              rcases hs with rfl | hs | hs
              · exact Or.inl rfl
              · simp only [S, Finset.mem_insert, Finset.mem_image, SK] at hs
                rcases hs with rfl | ⟨a, ⟨u, _, rfl⟩, rfl⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr ⟨u, Or.inl rfl⟩))
              · simp only [S, Finset.mem_insert, Finset.mem_image, SK] at hs
                rcases hs with hs_eq | ⟨a, ⟨u, _, rfl⟩, hs_eq⟩
                · exact Or.inr (Or.inr (Or.inl (by rw [← inv_inv s, hs_eq])))
                · exact Or.inr (Or.inr (Or.inr ⟨u, Or.inr (by rw [← inv_inv s, ← hs_eq]; rfl)⟩))
            rcases hcases with rfl | rfl | rfl | ⟨u, hu⟩
            · refine ⟨k, wordBall_mono SK ?_ hmono_k, e, by omega, by simp⟩
              exact Nat.mul_le_mul_right _ (Nat.le_succ r)
            · refine ⟨k, wordBall_mono SK ?_ hmono_k, e + 1, by omega, by rw [mul_assoc, zpow_add_one]⟩
              exact Nat.mul_le_mul_right _ (Nat.le_succ r)
            · refine ⟨k, wordBall_mono SK ?_ hmono_k, e - 1, by omega, by rw [mul_assoc, zpow_sub_one]⟩
              exact Nat.mul_le_mul_right _ (Nat.le_succ r)
            · let c : K := conjK e (csK.gen u)
              have hc_mem : c ∈ wordBall SK (C0 * (r + 1 + 1) ^ m) := by
                have h1 := hCu u e
                refine wordBall_mono SK ?_ h1
                have hleC : Cu u ≤ C0 := le_trans (Finset.le_sup (Finset.mem_univ u)) (Nat.le_succ _)
                have hleE : e.natAbs + 1 ≤ r + 1 + 1 := by omega
                exact Nat.mul_le_mul hleC (Nat.pow_le_pow_left hleE m)
              rcases hu with rfl | rfl
              · refine ⟨k * c, ?_, e, by omega, ?_⟩
                · have hmul := wordBall_mul SK hmono_k hc_mem
                  rwa [Nat.succ_mul]
                · simp only [Subgroup.coe_mul, c, conjK]; group
              · refine ⟨k * c⁻¹, ?_, e, by omega, ?_⟩
                · have hmul := wordBall_mul SK hmono_k (wordBall_inv SK hc_mem)
                  rwa [Nat.succ_mul]
                · simp only [Subgroup.coe_mul, Subgroup.coe_inv, c, conjK]; group
      obtain ⟨CK, dK, hK_bound⟩ := hasPolynomialGrowth_of_gens hK_poly SK
      refine ⟨S, hS_clos, 3 * CK * (C0 + 1) ^ dK, (m + 1) * dK + 1, fun r => ⟨wordBall_finite S r, ?_⟩⟩
      let R : ℕ := r * (C0 * (r + 1) ^ m)
      have hsub : wordBall S r ⊆ (fun p : K × ℤ => (p.1 : H) * z ^ p.2) ''
          (wordBall SK R ×ˢ (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ)) := by
        intro x hx
        obtain ⟨k, hk, e, he, rfl⟩ := hdecomp r x hx
        refine ⟨(k, e), ⟨hk, ?_⟩, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      have hfin_prod : (wordBall SK R ×ˢ (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ)).Finite :=
        (wordBall_finite SK R).prod (Finset.finite_toSet _)
      have hR_bound : R + 1 ≤ (C0 + 1) * (r + 1) ^ (m + 1) := by
        have h1 : r ≤ r + 1 := Nat.le_succ r
        have h2 : R ≤ C0 * (r + 1) ^ (m + 1) := by
          calc R = r * (C0 * (r + 1) ^ m) := rfl
            _ ≤ (r + 1) * (C0 * (r + 1) ^ m) := Nat.mul_le_mul_right _ h1
            _ = C0 * (r + 1) ^ (m + 1) := by rw [pow_succ]; ring
        have h3 : 1 ≤ (r + 1) ^ (m + 1) := Nat.one_le_pow _ _ (Nat.succ_pos r)
        calc R + 1 ≤ C0 * (r + 1) ^ (m + 1) + (r + 1) ^ (m + 1) := Nat.add_le_add h2 h3
          _ = (C0 + 1) * (r + 1) ^ (m + 1) := by ring
      calc
        (wordBall S r).ncard
            ≤ ((fun p : K × ℤ => (p.1 : H) * z ^ p.2) ''
                (wordBall SK R ×ˢ (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ))).ncard :=
              Set.ncard_le_ncard hsub (hfin_prod.image _)
        _ ≤ (wordBall SK R ×ˢ (Finset.Icc (-(r : ℤ)) (r : ℤ) : Set ℤ)).ncard :=
              Set.ncard_image_le hfin_prod
        _ = (wordBall SK R).ncard * (Finset.Icc (-(r : ℤ)) (r : ℤ)).card := by
              rw [Set.ncard_prod, Set.ncard_coe_finset]
        _ ≤ (CK * (R + 1) ^ dK) * (3 * (r + 1)) := by
              apply Nat.mul_le_mul (hK_bound R)
              simp [Int.card_Icc]; omega
        _ ≤ (CK * ((C0 + 1) * (r + 1) ^ (m + 1)) ^ dK) * (3 * (r + 1)) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left CK (Nat.pow_le_pow_left hR_bound dK))
        _ = 3 * CK * (C0 + 1) ^ dK * (r + 1) ^ ((m + 1) * dK + 1) := by
              rw [mul_pow, ← pow_mul, pow_succ]
              ring

/-- Refining a finite central series with finitely generated abelian factors to a
`CentralCyclicSeries`. -/
private lemma exists_centralCyclicSeries_of_isNilpotent {H : Type*} [Group H]
    [Group.IsNilpotent H] (hfg : ∀ K : Subgroup H, Group.FG K) :
    ∃ m : ℕ, Nonempty (CentralCyclicSeries H m) := by
  classical
  obtain ⟨c, hc⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := H)).mp inferInstance
  -- Actually prove: for any normal series `⊥ = L 0 ≤ ... ≤ L c = ⊤` with `[H, L (i+1)] ≤ L i`,
  -- we can refine it to a `CentralCyclicSeries`!
  have refine_step : ∀ (A B : Subgroup H), A ≤ B →
      (∀ g : H, ∀ x ∈ B, g * x * g⁻¹ * x⁻¹ ∈ A) →
      ∃ k : ℕ, ∃ (sub : Fin (k + 1) → Subgroup H) (gen : Fin k → H),
        sub 0 = A ∧ sub (Fin.last k) = B ∧
        (∀ i : Fin k, sub i.castSucc ≤ sub i.succ) ∧
        (∀ i : Fin k, gen i ∈ sub i.succ) ∧
        (∀ (i : Fin k) (x : H), x ∈ sub i.succ → ∃ y ∈ sub i.castSucc, ∃ e : ℤ, x = y * (gen i) ^ e) := by
    intro A B hAB hcent
    haveI : Group.FG B := hfg B
    obtain ⟨SB_set, hSB_clos, hSB_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG B)
    let L : List H := (hSB_fin.toFinset.image B.subtype).toList
    have hL_mem : ∀ x ∈ L, x ∈ B := by
      intro x hx
      rw [Finset.mem_toList, Finset.mem_image] at hx
      rcases hx with ⟨b, _, rfl⟩
      exact b.2
    have hL_span : A ⊔ Subgroup.closure {x : H | x ∈ L} = B := by
      apply le_antisymm
      · refine sup_le hAB (by rw [Subgroup.closure_le]; exact hL_mem)
      · intro x hxB
        have hx1 : (⟨x, hxB⟩ : B) ∈ Subgroup.closure SB_set := by rw [hSB_clos]; trivial
        have hmap : B.subtype ⟨x, hxB⟩ ∈ (Subgroup.closure SB_set).map B.subtype :=
          ⟨⟨x, hxB⟩, hx1, rfl⟩
        rw [MonoidHom.map_closure] at hmap
        have hsub : B.subtype '' SB_set ⊆ {y : H | y ∈ L} := by
          rintro y ⟨b, hb, rfl⟩
          simp only [Set.mem_setOf_eq, L, Finset.mem_toList, Finset.mem_image]
          exact ⟨b, hSB_fin.mem_toFinset.mpr hb, rfl⟩
        exact Subgroup.mem_sup_right (Subgroup.closure_mono hsub hmap)
    -- Every element of A ⊔ ⟨gen⟩ has the form y * gen^e because `[H, B] ≤ A`!
    have hA_norm_B : ∀ (g : H) (a : H), a ∈ A → g * a * g⁻¹ ∈ A := by
      intro g a ha
      have h1 := hcent g a (hAB ha)
      simpa [mul_assoc] using A.mul_mem h1 ha
    have hcomm_B : ∀ (x y : H), x ∈ B → y ∈ B → x * y * x⁻¹ * y⁻¹ ∈ A :=
      fun x y _ hy => hcent x y hy
    -- Induct on the list L!
    have hlist : ∀ (l : List H), (∀ x ∈ l, x ∈ B) →
        ∃ (sub : Fin (l.length + 1) → Subgroup H) (gen : Fin l.length → H),
          sub 0 = A ∧ sub (Fin.last l.length) = A ⊔ Subgroup.closure {x | x ∈ l} ∧
          (∀ i : Fin l.length, sub i.castSucc ≤ sub i.succ) ∧
          (∀ i : Fin l.length, gen i ∈ sub i.succ) ∧
          (∀ (i : Fin l.length) (x : H), x ∈ sub i.succ →
            ∃ y ∈ sub i.castSucc, ∃ e : ℤ, x = y * (gen i) ^ e) := by
      intro l
      induction l with
      | nil =>
          intro _
          refine ⟨fun _ => A, Fin.elim0, rfl, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i⟩
          simp
      | cons g gs ih =>
          intro hl
          have hgB : g ∈ B := hl g List.mem_cons_self
          have hgsB : ∀ x ∈ gs, x ∈ B := fun x hx => hl x (List.mem_cons_of_mem _ hx)
          obtain ⟨sub', gen', h0', hlast', hmono', hgen', hstep'⟩ := ih hgsB
          let K : Subgroup H := A ⊔ Subgroup.closure {x | x ∈ gs}
          let K' : Subgroup H := K ⊔ Subgroup.zpowers g
          have hK_le_B : K ≤ B := sup_le hAB (by rw [Subgroup.closure_le]; exact hgsB)
          have hAK : A ≤ K := le_sup_left
          -- K is normalized by g and every element of K' is y * g^e with y ∈ K
          have hK_conj : ∀ y ∈ K, g * y * g⁻¹ ∈ K := by
            intro y hy
            have hc := hcent g y (hK_le_B hy)
            simpa [mul_assoc] using K.mul_mem (hAK hc) hy
          have hK_conj_inv : ∀ y ∈ K, g⁻¹ * y * g ∈ K := by
            intro y hy
            have hc := hcent g⁻¹ y (hK_le_B hy)
            simpa [mul_assoc] using K.mul_mem (hAK hc) hy
          have hK_conj_zpow : ∀ (e : ℤ) (y : H), y ∈ K → g ^ e * y * g ^ (-e) ∈ K := by
            intro e
            have hnat : ∀ n : ℕ, ∀ y ∈ K, g ^ n * y * g ^ (- (n : ℤ)) ∈ K := by
              intro n; induction n with
              | zero => intro y hy; simpa using hy
              | succ n ihn =>
                  intro y hy
                  have : g ^ (n + 1) * y * g ^ (-(↑(n + 1) : ℤ)) =
                      g ^ n * (g * y * g⁻¹) * g ^ (-(n : ℤ)) := by
                    push_cast; rw [pow_succ, neg_add, zpow_add, zpow_neg_one]; group
                  rw [this]; exact ihn _ (hK_conj y hy)
            have hneg : ∀ n : ℕ, ∀ y ∈ K, g ^ (-(n : ℤ)) * y * g ^ n ∈ K := by
              intro n; induction n with
              | zero => intro y hy; simpa using hy
              | succ n ihn =>
                  intro y hy
                  have : g ^ (-(↑(n + 1) : ℤ)) * y * g ^ (n + 1) =
                      g ^ (-(n : ℤ)) * (g⁻¹ * y * g) * g ^ n := by
                    push_cast; rw [pow_succ, neg_add, zpow_add, zpow_neg_one]; group
                  rw [this]; exact ihn _ (hK_conj_inv y hy)
            cases e with
            | ofNat n => intro y hy; rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n y hy
            | negSucc n =>
                intro y hy
                have hne : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
                rw [hne, neg_neg, zpow_natCast]
                exact hneg (n + 1) y hy
          have hK'_decomp : ∀ x ∈ K', ∃ y ∈ K, ∃ e : ℤ, x = y * g ^ e := by
            intro x hx
            have hcl : K' = Subgroup.closure ((K : Set H) ∪ (Subgroup.zpowers g : Set H)) :=
              Subgroup.sup_eq_closure K (Subgroup.zpowers g)
            rw [hcl] at hx
            refine Subgroup.closure_induction
              (p := fun w _ => ∃ y ∈ K, ∃ e : ℤ, w = y * g ^ e) ?_ ?_ ?_ ?_ hx
            · rintro w (hw | hw)
              · exact ⟨w, hw, 0, by simp⟩
              · obtain ⟨e, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
                exact ⟨1, K.one_mem, e, by simp⟩
            · exact ⟨1, K.one_mem, 0, by simp⟩
            · rintro w₁ w₂ _ _ ⟨y₁, hy₁, e₁, rfl⟩ ⟨y₂, hy₂, e₂, rfl⟩
              refine ⟨y₁ * (g ^ e₁ * y₂ * g ^ (-e₁)),
                K.mul_mem hy₁ (hK_conj_zpow e₁ y₂ hy₂), e₁ + e₂, ?_⟩
              rw [zpow_add]; group
            · rintro w _ ⟨y, hy, e, rfl⟩
              refine ⟨g ^ (-e) * y⁻¹ * g ^ (-(-e)),
                hK_conj_zpow (-e) y⁻¹ (K.inv_mem hy), -e, ?_⟩
              rw [neg_neg]; group
          let sub : Fin (gs.length + 1 + 1) → Subgroup H := fun idx =>
            if h : idx.val ≤ gs.length then sub' ⟨idx.val, Nat.lt_succ_of_le h⟩ else K'
          let gen : Fin (gs.length + 1) → H := fun idx =>
            if h : idx.val < gs.length then gen' ⟨idx.val, h⟩ else g
          refine ⟨sub, gen, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [sub, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact h0'
          · simp only [sub, Fin.val_last, List.length_cons,
              show ¬ (gs.length + 1 ≤ gs.length) by omega, ↓reduceDIte, K', K]
            rw [sup_assoc]
            congr 1
            have hset : {x : H | x ∈ g :: gs} = {x : H | x ∈ gs} ∪ {g} := by
              ext x; simp [or_comm]
            rw [hset, Subgroup.closure_union, Subgroup.zpowers_eq_closure]
          · intro i
            have hi_lt : i.val < gs.length + 1 := by simpa [List.length_cons] using i.isLt
            by_cases h : i.val < gs.length
            · simp only [sub, Fin.val_castSucc, Fin.val_succ, h.le, ↓reduceDIte,
                show i.val + 1 ≤ gs.length by omega]
              exact hmono' ⟨i.val, h⟩
            · have heq : i.val = gs.length := by omega
              simp only [sub, Fin.val_castSucc, Fin.val_succ, heq, le_refl, ↓reduceDIte,
                show ¬ (gs.length + 1 ≤ gs.length) by omega]
              have hlast_eq : sub' ⟨gs.length, Nat.lt_succ_self _⟩ = K := hlast'
              rw [hlast_eq]; exact le_sup_left
          · intro i
            have hi_lt : i.val < gs.length + 1 := by simpa [List.length_cons] using i.isLt
            by_cases h : i.val < gs.length
            · simp only [sub, gen, Fin.val_succ, h, ↓reduceDIte,
                show i.val + 1 ≤ gs.length by omega]
              exact hgen' ⟨i.val, h⟩
            · have heq : i.val = gs.length := by omega
              simp only [sub, gen, Fin.val_succ, heq, lt_irrefl, ↓reduceDIte,
                show ¬ (gs.length + 1 ≤ gs.length) by omega, K']
              exact Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
          · intro i x hx
            have hi_lt : i.val < gs.length + 1 := by simpa [List.length_cons] using i.isLt
            by_cases h : i.val < gs.length
            · simp only [sub, gen, Fin.val_castSucc, Fin.val_succ, h, h.le, ↓reduceDIte,
                show i.val + 1 ≤ gs.length by omega] at hx ⊢
              exact hstep' ⟨i.val, h⟩ x hx
            · have heq : i.val = gs.length := by omega
              simp only [sub, gen, Fin.val_castSucc, Fin.val_succ, heq, lt_irrefl, le_refl, ↓reduceDIte,
                show ¬ (gs.length + 1 ≤ gs.length) by omega] at hx ⊢
              have hlast_eq : sub' ⟨gs.length, Nat.lt_succ_self _⟩ = K := hlast'
              rw [hlast_eq]
              exact hK'_decomp x hx
    obtain ⟨sub, gen, h0, hlast, hmono, hgen, hstep⟩ := hlist L hL_mem
    exact ⟨L.length, sub, gen, h0, hlast.trans hL_span, hmono, hgen, hstep⟩
  -- Now chain refine_step down the lower central series!
  have hchain : ∀ k : ℕ, ∀ (L : Subgroup H),
      L = (⊤ : Subgroup H).lowerCentralSeries k →
      ∃ m : ℕ, ∃ (sub : Fin (m + 1) → Subgroup H) (gen : Fin m → H),
        sub 0 = L ∧ sub (Fin.last m) = ⊤ ∧
        (∀ i : Fin m, sub i.castSucc ≤ sub i.succ) ∧
        (∀ (i : Fin m) (g x : H), x ∈ sub i.succ → g * x * g⁻¹ * x⁻¹ ∈ sub i.castSucc) ∧
        (∀ i : Fin m, gen i ∈ sub i.succ) ∧
        (∀ (i : Fin m) (x : H), x ∈ sub i.succ → ∃ y ∈ sub i.castSucc, ∃ e : ℤ, x = y * (gen i) ^ e) := by
    intro k
    induction k with
    | zero =>
        intro L hL
        refine ⟨0, fun _ => ⊤, Fin.elim0, ?_, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        rw [hL]; exact Subgroup.lowerCentralSeries_zero ⊤
    | succ k ihk =>
        intro L hL
        obtain ⟨m1, sub1, gen1, h01, hlast1, hmono1, hcent1, hgen1, hstep1⟩ :=
          ihk ((⊤ : Subgroup H).lowerCentralSeries k) rfl
        have hle : (⊤ : Subgroup H).lowerCentralSeries (k + 1) ≤ (⊤ : Subgroup H).lowerCentralSeries k :=
          (⊤ : Subgroup H).lowerCentralSeries_antitone (Nat.le_succ k)
        have hcent_step : ∀ (g : H), ∀ x ∈ (⊤ : Subgroup H).lowerCentralSeries k,
            g * x * g⁻¹ * x⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := by
          intro g x hx
          have hmem : ⁅x, g⁆ ∈ ⁅(⊤ : Subgroup H).lowerCentralSeries k, (⊤ : Subgroup H)⁆ :=
            Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)
          have hmem' : ⁅g, x⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := by
            rw [Subgroup.lowerCentralSeries_succ]
            have : ⁅g, x⁆ = ⁅x, g⁆⁻¹ := by simp [commutatorElement_def]; group
            rw [this]
            exact Subgroup.inv_mem _ hmem
          simpa [commutatorElement_def, mul_assoc] using hmem'
        obtain ⟨m2, sub2, gen2, h02, hlast2, hmono2, hgen2, hstep2⟩ :=
          refine_step ((⊤ : Subgroup H).lowerCentralSeries (k + 1)) ((⊤ : Subgroup H).lowerCentralSeries k) hle hcent_step
        -- Glue sub2 (from L_{k+1} to L_k) followed by sub1 (from L_k to ⊤)
        let sub : Fin (m2 + m1 + 1) → Subgroup H := fun idx =>
          if h : idx.val ≤ m2 then sub2 ⟨idx.val, Nat.lt_succ_of_le h⟩
          else sub1 ⟨idx.val - m2, by have := idx.isLt; omega⟩
        let gen : Fin (m2 + m1) → H := fun idx =>
          if h : idx.val < m2 then gen2 ⟨idx.val, h⟩
          else gen1 ⟨idx.val - m2, by have := idx.isLt; omega⟩
        have hsub_at_m2 : sub ⟨m2, by omega⟩ = (⊤ : Subgroup H).lowerCentralSeries k := by
          simp only [sub, le_refl, ↓reduceDIte]
          exact hlast2
        have hsub_le_m2 : ∀ (i : Fin (m2 + m1)) (hi : i.val < m2),
            sub i.castSucc = sub2 ⟨i.val, by omega⟩ ∧ sub i.succ = sub2 ⟨i.val + 1, by omega⟩ := by
          intro i hi
          constructor
          · simp [sub, hi.le]
          · simp [sub, hi]
        have hsub_ge_m2 : ∀ (i : Fin (m2 + m1)) (hi : ¬ (i.val < m2)),
            sub i.castSucc = sub1 ⟨i.val - m2, by have := i.isLt; omega⟩ ∧
            sub i.succ = sub1 ⟨i.val - m2 + 1, by have := i.isLt; omega⟩ := by
          intro i hi
          have hlt_i := i.isLt
          have hge : m2 ≤ i.val := Nat.le_of_not_lt hi
          constructor
          · by_cases heq : i.val = m2
            · simp only [sub, Fin.val_castSucc, heq, le_refl, ↓reduceDIte, Nat.sub_self]
              exact hlast2.trans h01.symm
            · have hgt : ¬ (i.val ≤ m2) := by omega
              simp [sub, hgt]
          · have hgt : ¬ (i.val + 1 ≤ m2) := by omega
            have hsub_eq : i.val + 1 - m2 = i.val - m2 + 1 := by omega
            simp only [sub, Fin.val_succ, hgt, ↓reduceDIte, hsub_eq]
        have hsub2_mono : ∀ (a b : Fin (m2 + 1)), a ≤ b → sub2 a ≤ sub2 b := by
          intro a b hab
          induction b using Fin.inductionOn with
          | zero => rw [Fin.le_zero_iff.mp hab]
          | succ j ihj =>
              rcases eq_or_lt_of_le hab with rfl | hlt
              · exact le_rfl
              · exact (ihj (Fin.le_castSucc_iff.mpr hlt)).trans (hmono2 j)
        refine ⟨m2 + m1, sub, gen, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [sub, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact h02.trans hL.symm
        · by_cases hm1 : m1 = 0
          · subst hm1
            simp only [sub, Fin.val_last, Nat.add_zero, le_refl, ↓reduceDIte]
            exact hlast2.trans (h01.symm.trans (by simpa using hlast1))
          · have hgt : ¬ (m2 + m1 ≤ m2) := by omega
            simp only [sub, Fin.val_last, hgt, ↓reduceDIte, Nat.add_sub_cancel_left]
            exact hlast1
        · intro i
          by_cases hi : i.val < m2
          · obtain ⟨h1, h2⟩ := hsub_le_m2 i hi
            rw [h1, h2]; exact hmono2 ⟨i.val, hi⟩
          · obtain ⟨h1, h2⟩ := hsub_ge_m2 i hi
            rw [h1, h2]; exact hmono1 ⟨i.val - m2, by omega⟩
        · intro i g x hx
          by_cases hi : i.val < m2
          · obtain ⟨h1, h2⟩ := hsub_le_m2 i hi
            rw [h2] at hx; rw [h1]
            have hx_Lk : x ∈ (⊤ : Subgroup H).lowerCentralSeries k := by
              rw [← hlast2]; exact hsub2_mono ⟨i.val + 1, by omega⟩ (Fin.last m2) (by simp [Fin.le_def]; omega) hx
            have hmem_Lk1 : g * x * g⁻¹ * x⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := hcent_step g x hx_Lk
            rw [← h02] at hmem_Lk1
            exact hsub2_mono 0 ⟨i.val, by omega⟩ (Fin.zero_le _) hmem_Lk1
          · obtain ⟨h1, h2⟩ := hsub_ge_m2 i hi
            rw [h2] at hx; rw [h1]
            exact hcent1 ⟨i.val - m2, by omega⟩ g x hx
        · intro i
          by_cases hi : i.val < m2
          · obtain ⟨_, h2⟩ := hsub_le_m2 i hi
            simp only [gen, hi, ↓reduceDIte, h2]; exact hgen2 ⟨i.val, hi⟩
          · obtain ⟨_, h2⟩ := hsub_ge_m2 i hi
            simp only [gen, hi, ↓reduceDIte, h2]; exact hgen1 ⟨i.val - m2, by omega⟩
        · intro i x hx
          by_cases hi : i.val < m2
          · obtain ⟨h1, h2⟩ := hsub_le_m2 i hi
            rw [h2] at hx; simp only [gen, hi, ↓reduceDIte, h1]
            exact hstep2 ⟨i.val, hi⟩ x hx
          · obtain ⟨h1, h2⟩ := hsub_ge_m2 i hi
            rw [h2] at hx; simp only [gen, hi, ↓reduceDIte, h1]
            exact hstep1 ⟨i.val - m2, by omega⟩ x hx
  obtain ⟨m, sub, gen, h0, hlast, hmono, hcent, hgen, hstep⟩ := hchain c ⊥ hc.symm
  exact ⟨m, ⟨⟨sub, h0, hlast, hmono, hcent, gen, hgen, hstep⟩⟩⟩

private lemma hasPolynomialGrowth_of_virtuallyNilpotent {G : Type*} [Group G]
    (hfg : ∀ K : Subgroup G, Group.FG K)
    (H : Subgroup G) [H.FiniteIndex] [Group.IsNilpotent H] :
    HasPolynomialGrowth G := by
  have : Group.FG G := by
    have : Group.FG (⊤ : Subgroup G) := hfg ⊤
    exact Group.fg_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
      (Subgroup.topEquiv (G := G)).surjective
  have hfgH : ∀ K : Subgroup H, Group.FG K := by
    intro K
    have : Group.FG (K.map H.subtype) := hfg (K.map H.subtype)
    let e : K ≃* K.map H.subtype := K.equivMapOfInjective H.subtype Subtype.val_injective
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨m, ⟨cs⟩⟩ := exists_centralCyclicSeries_of_isNilpotent hfgH
  have hH_poly := hasPolynomialGrowth_of_centralCyclicSeries cs
  exact hasPolynomialGrowth_of_finiteIndex H hH_poly

/-! ### Section 3: Characteristic finite-index subgroup of a finitely generated group -/

private lemma exists_characteristic_finiteIndex_le {G : Type*} [Group G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ K : Subgroup G, K ≤ H ∧ K.FiniteIndex ∧ K.Characteristic := by
  classical
  obtain ⟨S_set, hS_clos, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let S : Finset G := hS_fin.toFinset
  have hS_eq : Subgroup.closure (S : Set G) = ⊤ := by simpa [S] using hS_clos
  let n : ℕ := H.index
  have hn_ne : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero (H := H)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
  -- The set of all subgroups of G of index = n is finite
  let 𝒜 : Set (Subgroup G) := {L : Subgroup G | L.index = n}
  have h𝒜_fin : 𝒜.Finite := by
    -- Each L ∈ 𝒜 gives a homomorphism G →* Equiv.Perm (Fin n) with stabilizer of 0 equal to L
    have hmap : ∀ L ∈ 𝒜, ∃ f : S → Equiv.Perm (Fin n),
        ∃ ρ : G →* Equiv.Perm (Fin n), (∀ s : S, ρ s.1 = f s) ∧
          (∀ g : G, ρ g ⟨0, hn_pos⟩ = ⟨0, hn_pos⟩ ↔ g ∈ L) := by
      intro L hL
      have : L.FiniteIndex := ⟨by rw [hL]; exact hn_ne⟩
      have hcard : Nat.card (G ⧸ L) = n := hL
      have : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
      let e0 : (G ⧸ L) ≃ Fin n := Finite.equivFinOfCardEq hcard
      -- Swap e0 so that e0 (mk 1) = 0
      let q1 : G ⧸ L := QuotientGroup.mk 1
      let e : (G ⧸ L) ≃ Fin n := e0.trans (Equiv.swap (e0 q1) ⟨0, hn_pos⟩)
      have he1 : e q1 = ⟨0, hn_pos⟩ := by simp [e]
      let ρ : G →* Equiv.Perm (Fin n) :=
        { toFun := fun g =>
            { toFun := fun i => e (g • e.symm i)
              invFun := fun i => e (g⁻¹ • e.symm i)
              left_inv := fun i => by simp
              right_inv := fun i => by simp }
          map_one' := by ext i; simp
          map_mul' := fun g₁ g₂ => by ext i; simp [mul_smul] }
      refine ⟨fun s => ρ s.1, ρ, fun _ => rfl, fun g => ?_⟩
      change e (g • e.symm ⟨0, hn_pos⟩) = ⟨0, hn_pos⟩ ↔ g ∈ L
      rw [← he1, Equiv.symm_apply_apply, e.apply_eq_iff_eq]
      have hsmul : g • q1 = (QuotientGroup.mk g : G ⧸ L) := by
        change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
        rw [mul_one]
      rw [hsmul, QuotientGroup.eq]
      simp [L.inv_mem_iff]
    choose f ρ hf hstab using hmap
    let Φ : 𝒜 → (S → Equiv.Perm (Fin n)) := fun L => f L.1 L.2
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ heq
      have hρ_eq : ρ L₁ hL₁ = ρ L₂ hL₂ := by
        apply MonoidHom.ext
        intro g
        have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS_eq]; trivial
        refine Subgroup.closure_induction
          (p := fun x _ => ρ L₁ hL₁ x = ρ L₂ hL₂ x) ?_ ?_ ?_ ?_ hg
        · intro s hs
          have := congrFun heq ⟨s, hs⟩
          simp only [Φ] at this
          rw [hf L₁ hL₁ ⟨s, hs⟩, hf L₂ hL₂ ⟨s, hs⟩, this]
        · simp
        · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]
        · intro x _ hx; rw [map_inv, map_inv, hx]
      apply Subtype.ext
      ext g
      rw [← hstab L₁ hL₁ g, ← hstab L₂ hL₂ g, hρ_eq]
    exact Set.finite_coe_iff.mp (Finite.of_injective Φ hΦ_inj)
  -- Take K = ⨅ L ∈ 𝒜, L
  let 𝒜_fin : Finset (Subgroup G) := h𝒜_fin.toFinset
  let K : Subgroup G := 𝒜_fin.inf id
  have hK_le : K ≤ H := Finset.inf_le (h𝒜_fin.mem_toFinset.mpr rfl)
  have hK_fi : K.FiniteIndex := by
    have hinf_fi : ∀ (L M : Subgroup G), L.FiniteIndex → M.FiniteIndex → (L ⊓ M).FiniteIndex := by
      intro L M _ _
      have : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite (G ⧸ M) := Subgroup.finite_quotient_of_finiteIndex
      let ι : (G ⧸ (L ⊓ M)) → (G ⧸ L) × (G ⧸ M) := fun q =>
        (QuotientGroup.mk (Quotient.out q), QuotientGroup.mk (Quotient.out q))
      have hι_inj : Function.Injective ι := by
        intro a b hab
        have h1 : (QuotientGroup.mk (Quotient.out a) : G ⧸ L) = QuotientGroup.mk (Quotient.out b) :=
          congrArg Prod.fst hab
        have h2 : (QuotientGroup.mk (Quotient.out a) : G ⧸ M) = QuotientGroup.mk (Quotient.out b) :=
          congrArg Prod.snd hab
        rw [QuotientGroup.eq] at h1 h2
        have h12 : (Quotient.out a)⁻¹ * Quotient.out b ∈ L ⊓ M := ⟨h1, h2⟩
        have hq : (QuotientGroup.mk (Quotient.out a) : G ⧸ (L ⊓ M)) = QuotientGroup.mk (Quotient.out b) :=
          QuotientGroup.eq.mpr h12
        simpa [Quotient.out_eq] using hq
      have : Finite (G ⧸ (L ⊓ M)) := Finite.of_injective ι hι_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    have hrec : ∀ F : Finset (Subgroup G), (∀ L ∈ F, L.FiniteIndex) → (F.inf id).FiniteIndex := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp; infer_instance
      | insert L F hLF ih =>
          intro hF
          rw [Finset.inf_insert]
          exact hinf_fi L (F.inf id) (hF L (Finset.mem_insert_self L F))
            (ih fun M hM => hF M (Finset.mem_insert_of_mem hM))
    exact hrec 𝒜_fin fun L hL => ⟨by rw [h𝒜_fin.mem_toFinset.mp hL]; exact hn_ne⟩
  have hK_char : K.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_le]
    intro φ
    refine Finset.le_inf fun L hL => ?_
    have hL_idx : L.index = n := h𝒜_fin.mem_toFinset.mp hL
    have hmap_idx : (L.map φ.toMonoidHom).index = n := by
      rw [Subgroup.index_map_of_bijective φ.bijective L, hL_idx]
    have hmap_mem : L.map φ.toMonoidHom ∈ 𝒜_fin := h𝒜_fin.mem_toFinset.mpr hmap_idx
    have hle : K ≤ L.map φ.toMonoidHom := Finset.inf_le hmap_mem
    intro x hx
    have hx' : φ x ∈ L.map φ.toMonoidHom := hle hx
    rcases hx' with ⟨y, hy, hyx⟩
    have := φ.injective hyx
    rwa [← this]
  exact ⟨K, hK_le, hK_fi, hK_char⟩

/-! ### Section 4: Eigenvalue Ping-Pong + Kronecker + Cayley-Hamilton for `A ∈ GL(d, ℤ)` -/

/-- Exponential `2 ^ N` eventually beats any polynomial `C * (K * N + 1) ^ D`. -/
private lemma exists_pol_lt_two_pow (C K D : ℕ) :
    ∃ N : ℕ, C * (K * N + 1) ^ D < 2 ^ N := by
  have hlim : Filter.Tendsto (fun N : ℕ => ((C : ℝ) * ((K : ℝ) * N + 1) ^ D) / (2 : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hbound : ∀ N : ℕ, (C : ℝ) * ((K : ℝ) * N + 1) ^ D ≤
        (C : ℝ) * ((K + 1 : ℝ) ^ D) * ((N + 1 : ℝ) ^ D) := by
      intro N
      have h1 : (K : ℝ) * N + 1 ≤ (K + 1 : ℝ) * (N + 1 : ℝ) := by
        have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      calc
        (C : ℝ) * ((K : ℝ) * N + 1) ^ D
            ≤ (C : ℝ) * ((K + 1 : ℝ) * (N + 1 : ℝ)) ^ D :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 D) (Nat.cast_nonneg C)
        _ = (C : ℝ) * ((K + 1 : ℝ) ^ D) * ((N + 1 : ℝ) ^ D) := by rw [mul_pow, mul_assoc]
    have h0 : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℝ) ^ D) / (2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
      have hbase := tendsto_pow_const_div_const_pow_of_one_lt D h2
      have hshift := hbase.comp (Filter.tendsto_add_atTop_nat 1)
      have hmul := hshift.const_mul (2 : ℝ)
      simp only [mul_zero] at hmul
      refine hmul.congr fun N => ?_
      simp [pow_succ]; ring
    have htop := h0.const_mul ((C : ℝ) * (K + 1 : ℝ) ^ D)
    simp only [mul_zero] at htop
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) htop
    calc
      (C : ℝ) * ((K : ℝ) * N + 1) ^ D / (2 : ℝ) ^ N
          ≤ (C : ℝ) * (K + 1 : ℝ) ^ D * (N + 1 : ℝ) ^ D / (2 : ℝ) ^ N :=
            div_le_div_of_nonneg_right (hbound N) (by positivity)
      _ = (C : ℝ) * (K + 1 : ℝ) ^ D * ((N + 1 : ℝ) ^ D / (2 : ℝ) ^ N) := by ring
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨N, ?_⟩
  have hlt : ((C * (K * N + 1) ^ D : ℕ) : ℝ) < ((2 ^ N : ℕ) : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hlt' : (C : ℝ) * ((K : ℝ) * N + 1) ^ D < (2 : ℝ) ^ N := by
      rwa [div_lt_one h2pos] at hN
    exact_mod_cast hlt'
  exact_mod_cast hlt

/-- If `ℤ^d ⋊_φ ℤ` has polynomial growth, then `φ` is quasi-unipotent with nilpotency index `d`. -/
private lemma matrix_quasiUnipotent_of_polynomialGrowth {d : ℕ}
    (φ : MulAut (Multiplicative (Fin d → ℤ)))
    (hpoly : HasPolynomialGrowth (Multiplicative (Fin d → ℤ) ⋊[zAction φ] Multiplicative ℤ)) :
    ∃ r : ℕ, 0 < r ∧ ∀ x : Multiplicative (Fin d → ℤ), iterComm (φ ^ r) d x = 1 := by
  classical
  -- Convert φ to a ℤ-linear equiv on Fin d → ℤ, hence a matrix A ∈ GL(d, ℤ)
  let φ_add : (Fin d → ℤ) ≃+ (Fin d → ℤ) :=
    { toFun := fun v => Multiplicative.toAdd (φ (Multiplicative.ofAdd v))
      invFun := fun v => Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd v))
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' := fun u v => by simp [ofAdd_add] }
  let φ_lin : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) := φ_add.toIntLinearEquiv
  let A : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' φ_lin.toLinearMap
  let B : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' φ_lin.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : φ_lin.toLinearMap.comp φ_lin.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; simp
    rw [this, LinearMap.toMatrix'_id]
  have hA_apply : ∀ v : Fin d → ℤ, A.mulVec v = φ_add v := fun v => by
    change (LinearMap.toMatrix' φ_lin.toLinearMap).mulVec v = φ_lin v
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hA_pow_apply : ∀ (m : ℕ) (v : Fin d → ℤ),
      (A ^ m).mulVec v = Multiplicative.toAdd ((φ ^ m) (Multiplicative.ofAdd v)) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
        intro v
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hA_apply, pow_succ']
        simp [φ_add]
  have hA_det_unit : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩
  let Aℂ : Matrix (Fin d) (Fin d) ℂ := A.map (Int.castRingHom ℂ)
  have hAℂ_det_ne : Aℂ.det ≠ 0 := by
    have hdet : Aℂ.det = ((A.det : ℤ) : ℂ) := by
      simpa [Aℂ] using (Int.castRingHom ℂ).map_det A |>.symm
    rw [hdet]
    exact Int.cast_ne_zero.mpr hA_det_unit.ne_zero
  -- Step 1: Every root μ of Aℂ.charpoly satisfies ‖μ‖ ≤ 1
  have hroots_le_one : ∀ μ : ℂ, μ ∈ Aℂ.charpoly.roots → ‖μ‖ ≤ 1 := by
    intro μ hμ
    by_contra hgt
    push_neg at hgt
    -- Find left eigenvector v ≠ 0 with Aℂ.transpose *ᵥ v = μ • v
    have hdet0 : (Matrix.scalar (Fin d) μ - Aℂ.transpose).det = 0 := by
      have hroot : Polynomial.eval μ (Aℂ.transpose).charpoly = 0 := by
        rw [Matrix.charpoly_transpose]
        exact (Polynomial.mem_roots (Aℂ.charpoly_monic.ne_zero)).mp hμ
      rw [Matrix.charpoly, Matrix.charmatrix] at hroot
      have hmap := (Polynomial.evalRingHom μ).map_det
        (Matrix.scalar (Fin d) Polynomial.X - Polynomial.C.mapMatrix Aℂ.transpose)
      change Polynomial.eval μ _ = _ at hmap
      rw [hmap] at hroot
      convert hroot using 2
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_eig : Aℂ.transpose.mulVec v = μ • v := by
      have : (Matrix.scalar (Fin d) μ).mulVec v - Aℂ.transpose.mulVec v = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      have h1 : (Matrix.scalar (Fin d) μ).mulVec v = μ • v := by
        ext i; rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]; rfl
      rw [h1, sub_eq_zero] at this
      exact this.symm
    have hdot_step : ∀ w : Fin d → ℂ, dotProduct v (Aℂ.mulVec w) = μ * dotProduct v w := by
      intro w
      have h1 : dotProduct v (Aℂ.mulVec w) = dotProduct (Aℂ.transpose.mulVec v) w := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1; ext i; congr 1; ext j; ring
      rw [h1, hv_eig, smul_dotProduct, smul_eq_mul]
    have hdot_pow : ∀ (m : ℕ) (w : Fin d → ℂ),
        dotProduct v ((Aℂ ^ m).mulVec w) = μ ^ m * dotProduct v w := by
      intro m
      induction m with
      | zero => intro w; simp
      | succ m ih =>
          intro w
          rw [pow_succ', ← Matrix.mulVec_mulVec, hdot_step, ih, pow_succ', mul_assoc]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, v j₀ ≠ 0 := Function.ne_iff.mp hv_ne
    let e : Fin d → ℤ := Pi.single j₀ 1
    let eℂ : Fin d → ℂ := fun i => (e i : ℂ)
    have hve_ne : dotProduct v eℂ ≠ 0 := by
      have : dotProduct v eℂ = v j₀ := by
        simp [dotProduct, eℂ, e, Pi.single_apply]
      rwa [this]
    -- Choose k ≥ 1 such that 3 < ‖μ‖ ^ k
    have hnorm_pos : (0 : ℝ) < ‖μ‖ := lt_trans zero_lt_one hgt
    obtain ⟨k, hk_inv⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 3 by norm_num) (inv_lt_one_of_one_lt₀ hgt)
    have hk : (3 : ℝ) < ‖μ‖ ^ k := by
      have hpos_pow : (0 : ℝ) < ‖μ‖ ^ k := pow_pos hnorm_pos k
      rw [inv_pow] at hk_inv
      have hmul := mul_lt_mul_of_pos_left hk_inv hpos_pow
      rw [mul_inv_cancel₀ hpos_pow.ne'] at hmul
      linarith
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0; norm_num at hk
    -- Build finite subset S containing (ofAdd e, 1) and (1, ofAdd 1)
    let G := Multiplicative (Fin d → ℤ) ⋊[zAction φ] Multiplicative ℤ
    let g_e : G := SemidirectProduct.inl (Multiplicative.ofAdd e)
    let t : G := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
    let S : Finset G := {g_e, t}
    obtain ⟨C, D, hbound⟩ := hasPolynomialGrowth_of_gens hpoly S
    -- For every N, construct an injection (Fin N → Bool) → wordBall S ((2*k + 1) * N)
    have hinj_card : ∀ N : ℕ, 2 ^ N ≤ (wordBall S ((2 * k + 1) * N)).ncard := by
      intro N
      let wordVec : (Fin N → Bool) → (Fin d → ℤ) := fun ε =>
        ∑ j : Fin N, if ε j then (A ^ (k * j.val)).mulVec e else 0
      let wordG : (Fin N → Bool) → G := fun ε => SemidirectProduct.inl (Multiplicative.ofAdd (wordVec ε))
      -- Show wordG ε ∈ wordBall S ((2*k + 1) * N) by induction on N!
      have hmem_ball : ∀ (M : ℕ) (ε : Fin M → Bool),
          SemidirectProduct.inl (Multiplicative.ofAdd
            (∑ j : Fin M, if ε j then (A ^ (k * j.val)).mulVec e else 0)) ∈
          wordBall S ((2 * k + 1) * M) := by
        intro M
        induction M with
        | zero =>
            intro ε
            simp [one_mem_wordBall]
        | succ M ih =>
            intro ε
            let ε' : Fin M → Bool := fun j => ε j.succ
            let u : G := SemidirectProduct.inl (Multiplicative.ofAdd
              (∑ j : Fin M, if ε' j then (A ^ (k * j.val)).mulVec e else 0))
            have hu : u ∈ wordBall S ((2 * k + 1) * M) := ih ε'
            have ht_pow : ∀ m : ℕ, t ^ m ∈ wordBall S m := by
              intro m; induction m with
              | zero => simp [one_mem_wordBall]
              | succ m ihm =>
                  rw [pow_succ]
                  exact wordBall_mul S ihm (mem_wordBall_one S (by simp [S]))
            have hconj : t ^ k * u * (t ^ k)⁻¹ =
                SemidirectProduct.inl (Multiplicative.ofAdd
                  (∑ j : Fin M, if ε' j then (A ^ (k * (j.val + 1))).mulVec e else 0)) := by
              have htk : t ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ℤ)) := by
                simp only [t, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
              have htk_inv : (t ^ k)⁻¹ = SemidirectProduct.inr (Multiplicative.ofAdd (-(k : ℤ))) := by
                rw [htk, ← map_inv]; rfl
              rw [htk_inv, htk]
              apply SemidirectProduct.ext
              · change ((⟨1, Multiplicative.ofAdd (k : ℤ)⟩ : G) *
                    ⟨Multiplicative.ofAdd (∑ j : Fin M, if ε' j then (A ^ (k * j.val)).mulVec e else 0), 1⟩ *
                    ⟨1, Multiplicative.ofAdd (-(k : ℤ))⟩).left = _
                rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, map_one, one_mul, mul_one]
                simp only [zAction, zpowersHom_apply, toAdd_ofAdd, zpow_natCast]
                apply Multiplicative.toAdd.injective
                rw [← hA_pow_apply k, Matrix.mulVec_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs
                · rw [Matrix.mulVec_mulVec, ← pow_add, show k + k * j.val = k * (j.val + 1) by ring]
                · simp
              · change ((⟨1, Multiplicative.ofAdd (k : ℤ)⟩ : G) *
                    ⟨Multiplicative.ofAdd (∑ j : Fin M, if ε' j then (A ^ (k * j.val)).mulVec e else 0), 1⟩ *
                    ⟨1, Multiplicative.ofAdd (-(k : ℤ))⟩).right = 1
                rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
                simp
            have hfirst : (if ε 0 then g_e else 1) ∈ wordBall S 1 := by
              split_ifs
              · exact mem_wordBall_one S (by simp [S])
              · exact one_mem_wordBall S 1
            have hprod_eq : (if ε 0 then g_e else 1) * (t ^ k * u * (t ^ k)⁻¹) =
                SemidirectProduct.inl (Multiplicative.ofAdd
                  (∑ j : Fin (M + 1), if ε j then (A ^ (k * j.val)).mulVec e else 0)) := by
              rw [hconj, Fin.sum_univ_succ]
              split_ifs with h0
              · simp only [g_e, ← map_mul, ← ofAdd_add]
                congr 2
                simp [ε']
              · simp [ε']
            rw [← hprod_eq]
            have hstep1 := wordBall_mul S (ht_pow k) hu
            have hstep2 := wordBall_mul S hstep1 (wordBall_inv S (ht_pow k))
            have hstep3 := wordBall_mul S hfirst hstep2
            refine wordBall_mono S ?_ hstep3
            linarith
      -- Show wordG is injective via dotProduct with v!
      have hword_inj : Function.Injective wordG := by
        intro ε₁ ε₂ heq
        have hv_eq_vec : wordVec ε₁ = wordVec ε₂ := by
          have := congrArg (fun g : G => Multiplicative.toAdd g.left) heq
          simpa [wordG] using this
        by_contra hne
        have hdiff : ∃ j : Fin N, ε₁ j ≠ ε₂ j := Function.ne_iff.mp hne
        let Sdiff : Finset (Fin N) := Finset.univ.filter fun j => ε₁ j ≠ ε₂ j
        have hSdiff_ne : Sdiff.Nonempty := by
          rcases hdiff with ⟨j, hj⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        let m : Fin N := Sdiff.max' hSdiff_ne
        have hm_diff : ε₁ m ≠ ε₂ m := (Finset.mem_filter.mp (Finset.max'_mem Sdiff hSdiff_ne)).2
        have hgt_eq : ∀ j : Fin N, m < j → ε₁ j = ε₂ j := by
          intro j hj
          by_contra hjne
          have hjmem : j ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
          exact not_le_of_gt hj (Finset.le_max' Sdiff j hjmem)
        -- Apply dotProduct v (Int.cast ∘ -) to wordVec ε₁ = wordVec ε₂
        let c : Fin N → ℂ := fun j =>
          (if ε₁ j then (1 : ℂ) else 0) - (if ε₂ j then (1 : ℂ) else 0)
        have hdot_zero : ∑ j : Fin N, c j * μ ^ (k * j.val) = 0 := by
          have hcast_eq : (fun i => (wordVec ε₁ i : ℂ)) = (fun i => (wordVec ε₂ i : ℂ)) := by
            rw [hv_eq_vec]
          have hdot_calc : ∀ ε : Fin N → Bool,
              dotProduct v (fun i => (wordVec ε i : ℂ)) =
                (∑ j : Fin N, (if ε j then (1 : ℂ) else 0) * μ ^ (k * j.val)) * dotProduct v eℂ := by
            intro ε
            have hvec_eq : (fun i => (wordVec ε i : ℂ)) =
                ∑ j : Fin N, if ε j then (Aℂ ^ (k * j.val)).mulVec eℂ else 0 := by
              ext i
              simp only [wordVec, Finset.sum_apply, Int.cast_sum]
              congr 1; ext j
              split_ifs
              · have hmap : (A ^ (k * j.val)).map (Int.castRingHom ℂ) = Aℂ ^ (k * j.val) :=
                  RingHom.map_pow ((Int.castRingHom ℂ).mapMatrix) A (k * j.val)
                rw [← hmap]
                simp [Matrix.mulVec, dotProduct, eℂ]
              · simp
            rw [hvec_eq, dotProduct_sum, Finset.sum_mul]
            congr 1; ext j
            split_ifs
            · rw [hdot_pow, one_mul]
            · simp
          have h1 := congrArg (dotProduct v) hcast_eq
          rw [hdot_calc ε₁, hdot_calc ε₂, ← sub_eq_zero, ← sub_mul, ← Finset.sum_sub_distrib] at h1
          have h2 : ∑ j : Fin N, ((if ε₁ j then (1 : ℂ) else 0) * μ ^ (k * j.val) -
              (if ε₂ j then (1 : ℂ) else 0) * μ ^ (k * j.val)) = 0 :=
            (mul_eq_zero.mp h1).resolve_right hve_ne
          convert h2 using 1
          congr 1; ext j; simp only [c]; ring
        -- Split sum into j = m, j < m, and m < j (where c j = 0)
        have hcm_norm : ‖c m‖ = 1 := by
          cases h1 : ε₁ m <;> cases h2 : ε₂ m
          · exact absurd (h1.trans h2.symm) hm_diff
          · simp [c, h1, h2]
          · simp [c, h1, h2]
          · exact absurd (h1.trans h2.symm) hm_diff
        have hcj_le : ∀ j : Fin N, ‖c j‖ ≤ 1 := by
          intro j; dsimp only [c]; cases ε₁ j <;> cases ε₂ j <;> norm_num
        have hsplit : c m * μ ^ (k * m.val) =
            -(∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m), c j * μ ^ (k * j.val)) := by
          have hsum_eq : ∑ j : Fin N, c j * μ ^ (k * j.val) =
              c m * μ ^ (k * m.val) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m), c j * μ ^ (k * j.val) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j ≤ m)]
            have hgt0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ j ≤ m), c j * μ ^ (k * j.val) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              have hlt : m < j := not_le.mp (Finset.mem_filter.mp hj).2
              simp [c, hgt_eq j hlt]
            rw [hgt0, add_zero]
            have hfilt : Finset.univ.filter (fun j : Fin N => j ≤ m) =
                insert m (Finset.univ.filter (fun j : Fin N => j < m)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              exact le_iff_eq_or_lt
            rw [hfilt, Finset.sum_insert (by simp)]
          rw [hsum_eq] at hdot_zero
          exact eq_neg_of_add_eq_zero_left hdot_zero
        have hnorm_lhs : ‖c m * μ ^ (k * m.val)‖ = (‖μ‖ ^ k) ^ m.val := by
          rw [norm_mul, hcm_norm, one_mul, norm_pow, pow_mul]
        have hnorm_rhs : ‖∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m), c j * μ ^ (k * j.val)‖ ≤
            ∑ i ∈ Finset.range m.val, (‖μ‖ ^ k) ^ i := by
          calc
            ‖∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m), c j * μ ^ (k * j.val)‖
                ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m), ‖c j * μ ^ (k * j.val)‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m), (‖μ‖ ^ k) ^ j.val := by
                  apply Finset.sum_le_sum
                  intro j _
                  rw [norm_mul, norm_pow, pow_mul]
                  calc ‖c j‖ * (‖μ‖ ^ k) ^ j.val ≤ 1 * (‖μ‖ ^ k) ^ j.val :=
                        mul_le_mul_of_nonneg_right (hcj_le j) (by positivity)
                    _ = (‖μ‖ ^ k) ^ j.val := one_mul _
            _ = ∑ i ∈ Finset.range m.val, (‖μ‖ ^ k) ^ i := by
                  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
                  · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                  · intro j₁ _ j₂ _ h; exact Fin.ext h
                  · intro i hi
                    have hi_lt : i < m.val := Finset.mem_range.mp hi
                    exact ⟨⟨i, lt_trans hi_lt m.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩
                  · intro _ _; rfl
        have hgeom : (‖μ‖ ^ k - 1) * ∑ i ∈ Finset.range m.val, (‖μ‖ ^ k) ^ i = (‖μ‖ ^ k) ^ m.val - 1 := by
          simpa [mul_comm] using geom_sum_mul (‖μ‖ ^ k) m.val
        have hle_total : (‖μ‖ ^ k) ^ m.val ≤ ∑ i ∈ Finset.range m.val, (‖μ‖ ^ k) ^ i := by
          rw [← hnorm_lhs, hsplit, norm_neg]
          exact hnorm_rhs
        have hlk_pos : (0 : ℝ) < (‖μ‖ ^ k) ^ m.val := by positivity
        nlinarith
      -- Cardinality comparison
      have hsub : Set.range wordG ⊆ wordBall S ((2 * k + 1) * N) := by
        rintro _ ⟨ε, rfl⟩; exact hmem_ball N ε
      calc
        2 ^ N = Nat.card (Fin N → Bool) := by simp
        _ = (Set.range wordG).ncard := by
              rw [Set.ncard_range_of_injective hword_inj]
        _ ≤ (wordBall S ((2 * k + 1) * N)).ncard :=
              Set.ncard_le_ncard hsub (wordBall_finite S _)
    obtain ⟨N, hN⟩ := exists_pol_lt_two_pow C (2 * k + 1) D
    have h1 := hinj_card N
    have h2 := hbound ((2 * k + 1) * N)
    omega
  -- Step 2: Every root of Aℂ.charpoly is nonzero and a root of unity (Kronecker's Theorem!)
  have hroots_unity : ∀ μ : ℂ, μ ∈ Aℂ.charpoly.roots → ∃ r : ℕ, 0 < r ∧ μ ^ r = 1 := by
    intro μ hμ
    have hμ_ne : μ ≠ 0 := by
      intro h0
      subst h0
      have hdet_prod : Aℂ.det = Aℂ.charpoly.roots.prod := Matrix.det_eq_prod_roots_charpoly Aℂ
      rw [hdet_prod] at hAℂ_det_ne
      exact hAℂ_det_ne (Multiset.prod_eq_zero hμ)
    have hP_int : IsIntegral ℤ μ := by
      refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
      have hmap : A.charpoly.map (algebraMap ℤ ℂ) = Aℂ.charpoly :=
        (Matrix.charpoly_map A (Int.castRingHom ℂ)).symm
      rw [Polynomial.eval₂_eq_eval_map, hmap]
      exact (Polynomial.mem_roots Aℂ.charpoly_monic.ne_zero).mp hμ
    have hP_rat : IsIntegral ℚ μ := hP_int.tower_top
    let f : Polynomial ℚ := minpoly ℚ μ
    have hf_irred : Fact (Irreducible f) := ⟨minpoly.irreducible hP_rat⟩
    let K := AdjoinRoot f
    let x : K := AdjoinRoot.root f
    have hf_eval : f.eval₂ (algebraMap ℚ ℂ) μ = 0 := by
      simpa [Polynomial.aeval_def] using minpoly.aeval ℚ μ
    let ι : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) μ hf_eval
    have hιx : ι x = μ := AdjoinRoot.lift_root hf_eval
    have hx_ne : x ≠ 0 := fun h0 => hμ_ne (by rw [← hιx, h0, map_zero])
    have hf_dvd : f ∣ A.charpoly.map (Int.castRingHom ℚ) := by
      apply minpoly.dvd ℚ μ
      have hmap_comp : (A.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = Aℂ.charpoly := by
        rw [Polynomial.map_map]
        have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
          ext; simp
        rw [hcomp]
        exact (Matrix.charpoly_map A (Int.castRingHom ℂ)).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap_comp]
      exact (Polynomial.mem_roots Aℂ.charpoly_monic.ne_zero).mp hμ
    have hx_eval_int : Polynomial.eval₂ (Int.castRingHom K) x A.charpoly = 0 := by
      rcases hf_dvd with ⟨q, hq⟩
      have halg : algebraMap ℚ (AdjoinRoot f) = AdjoinRoot.of f := by
        apply RingHom.ext; intro q; simp
      have hf_root : Polynomial.aeval (AdjoinRoot.root f) f = 0 := by
        rw [Polynomial.aeval_def, halg, AdjoinRoot.eval₂_root]
      have h1 : Polynomial.aeval (AdjoinRoot.root f) (A.charpoly.map (Int.castRingHom ℚ)) = 0 := by
        rw [hq, map_mul, hf_root, zero_mul]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h1
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
        ext; simp
      rwa [hcomp] at h1
    have hx_int : IsIntegral ℤ x := by
      refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
      have hcomp : algebraMap ℤ K = Int.castRingHom K := by ext; simp
      rwa [hcomp]
    have hx_norm : ∀ ψ : K →+* ℂ, ‖ψ x‖ ≤ 1 := by
      intro ψ
      apply hroots_le_one (ψ x)
      rw [Polynomial.mem_roots Aℂ.charpoly_monic.ne_zero, Polynomial.IsRoot]
      have hψ := congrArg ψ hx_eval_int
      rw [map_zero, Polynomial.hom_eval₂] at hψ
      have hcomp : ψ.comp (Int.castRingHom K) = Int.castRingHom ℂ := by
        ext; simp
      rw [hcomp, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map A (Int.castRingHom ℂ)] at hψ
      exact hψ
    obtain ⟨r, hr_pos, hxr⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx_ne hx_int hx_norm
    refine ⟨r, hr_pos, ?_⟩
    have := congrArg ι hxr
    rwa [map_pow, map_one, hιx] at this
  -- Step 3: Common positive exponent r kills all roots, so charpoly Aℂ ∣ (X^r - 1)^d
  choose r_of hr_pos hr_eq using hroots_unity
  let Rfin : Finset ℂ := Aℂ.charpoly.roots.toFinset
  let r : ℕ := ∏ μ ∈ Rfin.attach, r_of μ.1 (Multiset.mem_toFinset.mp μ.2)
  have hr_pos' : 0 < r := Finset.prod_pos fun μ _ => hr_pos μ.1 (Multiset.mem_toFinset.mp μ.2)
  have hr_all : ∀ μ ∈ Aℂ.charpoly.roots, μ ^ r = 1 := by
    intro μ hμ
    have hmem : (⟨μ, Multiset.mem_toFinset.mpr hμ⟩ : {x // x ∈ Rfin}) ∈ Rfin.attach :=
      Finset.mem_attach _ _
    have hdvd : r_of μ hμ ∣ r := Finset.dvd_prod_of_mem _ hmem
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, hr_eq μ hμ, one_pow]
  -- By Splits + Cayley-Hamilton, (Aℂ ^ r - 1) ^ d = 0
  have hsplits : Aℂ.charpoly.Splits := IsAlgClosed.splits Aℂ.charpoly
  have hprod_eq : Aℂ.charpoly = (Aℂ.charpoly.roots.map fun μ => Polynomial.X - Polynomial.C μ).prod :=
    hsplits.eq_prod_roots_of_monic Aℂ.charpoly_monic
  have hcard_roots : Aℂ.charpoly.roots.card = d := by
    have h1 := hsplits.natDegree_eq_card_roots
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    exact h1.symm
  have hdvd_poly : Aℂ.charpoly ∣ (Polynomial.X ^ r - 1 : Polynomial ℂ) ^ d := by
    have hmap_dvd : ∀ s : Multiset ℂ, (∀ μ ∈ s, μ ^ r = 1) →
        (s.map fun μ => Polynomial.X - Polynomial.C μ).prod ∣
          (Polynomial.X ^ r - 1 : Polynomial ℂ) ^ s.card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
          intro hs
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
          have ha : Polynomial.X - Polynomial.C a ∣ (Polynomial.X ^ r - 1 : Polynomial ℂ) := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hs a (Multiset.mem_cons_self a s),
              sub_self]
          exact mul_dvd_mul ha (ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
    have hdvd := hmap_dvd Aℂ.charpoly.roots hr_all
    rw [← hprod_eq, hcard_roots] at hdvd
    exact hdvd
  have hAℂ_unip : (Aℂ ^ r - 1) ^ d = 0 := by
    rcases hdvd_poly with ⟨q, hq⟩
    have hch : Polynomial.aeval Aℂ Aℂ.charpoly = 0 := Matrix.aeval_self_charpoly Aℂ
    have hval := congrArg (Polynomial.aeval Aℂ) hq
    simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, map_mul, hch, zero_mul] at hval
    exact hval
  have hA_unip : (A ^ r - 1) ^ d = 0 := by
    ext i j
    apply Int.cast_injective (α := ℂ)
    have hmap : ((A ^ r - 1) ^ d).map (Int.castRingHom ℂ) = (Aℂ ^ r - 1) ^ d := by
      change ((Int.castRingHom ℂ).mapMatrix) ((A ^ r - 1) ^ d) = (Aℂ ^ r - 1) ^ d
      simp [Aℂ, map_pow, map_sub, map_one]
    have := congrFun (congrFun hmap i) j
    rw [hAℂ_unip] at this
    simpa using this
  -- Finally relate iterComm (φ ^ r) c to (A ^ r - 1) ^ c
  have hiter_eq : ∀ (c : ℕ) (v : Fin d → ℤ),
      iterComm (φ ^ r) c (Multiplicative.ofAdd v) = Multiplicative.ofAdd (((A ^ r - 1) ^ c).mulVec v) := by
    intro c
    induction c with
    | zero => intro v; simp [iterComm]
    | succ c ih =>
        intro v
        simp only [iterComm, ih]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_inv, ← hA_pow_apply r, pow_succ', ← Matrix.mulVec_mulVec,
            Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
  refine ⟨r, hr_pos', fun x => ?_⟩
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
  rw [hx, hiter_eq d, hA_unip, Matrix.zero_mulVec]
  rfl

/-! ### Section 5: Hall's Lemma — unipotent action on `H^ab` implies `H ⋊_ψ ℤ` is nilpotent -/

private lemma iterComm_one {G : Type*} [Group G] (φ : MulAut G) :
    ∀ k : ℕ, iterComm φ k 1 = 1
  | 0 => rfl
  | k + 1 => by simp [iterComm, iterComm_one φ k]

private lemma iterComm_succ_shift {G : Type*} [Group G] (φ : MulAut G) :
    ∀ (k : ℕ) (x : G), iterComm φ (k + 1) x = iterComm φ k (φ x * x⁻¹)
  | 0, _ => rfl
  | k + 1, x => by
      change φ (iterComm φ (k + 1) x) * (iterComm φ (k + 1) x)⁻¹ =
        φ (iterComm φ k (φ x * x⁻¹)) * (iterComm φ k (φ x * x⁻¹))⁻¹
      rw [iterComm_succ_shift φ k x]

private lemma iterComm_apply_aut {G : Type*} [Group G] (φ : MulAut G) :
    ∀ (k : ℕ) (x : G), iterComm φ k (φ x) = φ (iterComm φ k x)
  | 0, _ => rfl
  | k + 1, x => by
      simp only [iterComm, iterComm_apply_aut φ k x, map_mul, map_inv]

private lemma map_top_lowerCentralSeries_le {G H : Type*} [Group G] [Group H]
    (f : G →* H) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f ≤ (⊤ : Subgroup H).lowerCentralSeries n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono ih le_top

private lemma map_top_lowerCentralSeries_eq_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f = (⊤ : Subgroup H).lowerCentralSeries n := by
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective f hf]

/-- Hall-Witt consequence: `[ [H, H], γ_j(H) ] ≤ γ_{j+2}(H)`. -/
private lemma commutator_commutator_lcs_le {H : Type*} [Group H] (j : ℕ) :
    ∀ z ∈ commutator H, ∀ w ∈ (⊤ : Subgroup H).lowerCentralSeries j,
      ⁅z, w⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2) := by
  let N : Subgroup H := (⊤ : Subgroup H).lowerCentralSeries (j + 2)
  have hN_norm : N.Normal := inferInstance
  have hstep : ∀ (a : H) (k : ℕ) (b : H), b ∈ (⊤ : Subgroup H).lowerCentralSeries k →
      ⁅a, b⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := by
    intro a k b hb
    have h1 : ⁅b, a⁆ ∈ ⁅(⊤ : Subgroup H).lowerCentralSeries k, (⊤ : Subgroup H)⁆ :=
      Subgroup.commutator_mem_commutator hb (Subgroup.mem_top a)
    have h2 : ⁅a, b⁆ = ⁅b, a⁆⁻¹ := by simp [commutatorElement_def]; group
    rw [h2, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.inv_mem _ h1
  -- The set C = { z ∈ H | ∀ w ∈ L_j, ⁅z, w⁆ ∈ N } is a subgroup of H
  let C : Subgroup H :=
    { carrier := {z : H | ∀ w ∈ (⊤ : Subgroup H).lowerCentralSeries j, ⁅z, w⁆ ∈ N}
      one_mem' := fun w _ => by simp [commutatorElement_def, N]
      mul_mem' := fun {z₁ z₂} hz₁ hz₂ w hw => by
        have heq : ⁅z₁ * z₂, w⁆ = (z₁ * ⁅z₂, w⁆ * z₁⁻¹) * ⁅z₁, w⁆ := by
          simp only [commutatorElement_def]; group
        rw [heq]
        exact N.mul_mem (hN_norm.conj_mem _ (hz₂ w hw) z₁) (hz₁ w hw)
      inv_mem' := fun {z} hz w hw => by
        have heq : ⁅z⁻¹, w⁆ = z⁻¹ * ⁅z, w⁆⁻¹ * z := by
          simp only [commutatorElement_def]; group
        rw [heq]
        have h1 := hN_norm.conj_mem _ (N.inv_mem (hz w hw)) z⁻¹
        simpa using h1 }
  -- Show commutator H ≤ C via the Hall-Witt identity!
  have hle : commutator H ≤ C := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩ w hw
    -- Hall-Witt: T(b, a⁻¹, w) * T(a⁻¹, w, b) * T(w, b, a⁻¹) = 1
    let T : H → H → H → H := fun x y z => y * ⁅⁅y⁻¹, x⁆, z⁆ * y⁻¹
    have hHW : T b a⁻¹ w * T a⁻¹ w b * T w b a⁻¹ = 1 := by
      simp only [T, commutatorElement_def]; group
    have hT2 : T a⁻¹ w b ∈ N := by
      have h1 : ⁅w⁻¹, a⁻¹⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 1) := by
        have h' : ⁅a⁻¹, w⁻¹⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 1) :=
          hstep a⁻¹ j w⁻¹ (((⊤ : Subgroup H).lowerCentralSeries j).inv_mem hw)
        have heq : ⁅w⁻¹, a⁻¹⁆ = ⁅a⁻¹, w⁻¹⁆⁻¹ := by simp [commutatorElement_def]; group
        rw [heq]; exact ((⊤ : Subgroup H).lowerCentralSeries (j + 1)).inv_mem h'
      have h2 : ⁅⁅w⁻¹, a⁻¹⁆, b⁆ ∈ N := by
        have h' : ⁅b, ⁅w⁻¹, a⁻¹⁆⁆ ∈ N := hstep b (j + 1) _ h1
        have heq : ⁅⁅w⁻¹, a⁻¹⁆, b⁆ = ⁅b, ⁅w⁻¹, a⁻¹⁆⁆⁻¹ := by simp [commutatorElement_def]; group
        rw [heq]; exact N.inv_mem h'
      exact hN_norm.conj_mem _ h2 w
    have hT3 : T w b a⁻¹ ∈ N := by
      have h1 : ⁅b⁻¹, w⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 1) := hstep b⁻¹ j w hw
      have h2 : ⁅⁅b⁻¹, w⁆, a⁻¹⁆ ∈ N := by
        have h' : ⁅a⁻¹, ⁅b⁻¹, w⁆⁆ ∈ N := hstep a⁻¹ (j + 1) _ h1
        have heq : ⁅⁅b⁻¹, w⁆, a⁻¹⁆ = ⁅a⁻¹, ⁅b⁻¹, w⁆⁆⁻¹ := by simp [commutatorElement_def]; group
        rw [heq]; exact N.inv_mem h'
      exact hN_norm.conj_mem _ h2 b
    have hT1 : T b a⁻¹ w ∈ N := by
      have heq : T b a⁻¹ w = (T a⁻¹ w b * T w b a⁻¹)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rwa [mul_assoc] at hHW)
      rw [heq]; exact N.inv_mem (N.mul_mem hT2 hT3)
    have hconj : ⁅⁅a, b⁆, w⁆ = a * T b a⁻¹ w * a⁻¹ := by
      simp only [T, commutatorElement_def]; group
    rw [hconj]
    exact hN_norm.conj_mem _ hT1 a
  intro z hz w hw
  exact hle hz w hw

/-- On each lower central factor `A = γ_k(H) / γ_{k+1}(H)` (embedded inside `H ⧸ γ_{k+1}(H)`),
every element of `A` is central, `ψ` induces `ψA : MulAut A`, and `D u = ψA u * u⁻¹` is a `MonoidHom`
commuting with `ψA` whose iterates match `iterComm ψ`. -/
private lemma lcs_factor_aut_and_diff {H : Type*} [Group H] (ψ : MulAut H) (k : ℕ) :
    let Lk := (⊤ : Subgroup H).lowerCentralSeries k
    let Lk1 := (⊤ : Subgroup H).lowerCentralSeries (k + 1)
    let π : H →* H ⧸ Lk1 := QuotientGroup.mk' Lk1
    let A : Subgroup (H ⧸ Lk1) := Lk.map π
    (∀ (q : H ⧸ Lk1) (u : A), q * u.1 = u.1 * q) ∧
    ∃ (ψA : MulAut A) (D : A →* A),
      (∀ (x : H) (hx : x ∈ Lk),
        (ψA ⟨π x, ⟨x, hx, rfl⟩⟩).1 = π (ψ x)) ∧
      (∀ (u : A), D u = ψA u * u⁻¹) ∧
      (∀ (u : A), D (ψA u) = ψA (D u)) ∧
      (∀ (m : ℕ) (x : H) (hx : x ∈ Lk),
        ((D^[m]) ⟨π x, ⟨x, hx, rfl⟩⟩).1 = π (iterComm ψ m x)) := by
  intro Lk Lk1 π A
  have hpres : ∀ m : ℕ, ∀ x ∈ (⊤ : Subgroup H).lowerCentralSeries m,
      ψ x ∈ (⊤ : Subgroup H).lowerCentralSeries m := by
    intro m x hx
    have hmap : ((⊤ : Subgroup H).lowerCentralSeries m).map ψ.toMonoidHom =
        (⊤ : Subgroup H).lowerCentralSeries m :=
      map_top_lowerCentralSeries_eq_of_surjective ψ.toMonoidHom ψ.surjective m
    rw [← hmap]; exact ⟨x, hx, rfl⟩
  have hpres_inv : ∀ m : ℕ, ∀ x ∈ (⊤ : Subgroup H).lowerCentralSeries m,
      ψ.symm x ∈ (⊤ : Subgroup H).lowerCentralSeries m := by
    intro m x hx
    have hmap : ((⊤ : Subgroup H).lowerCentralSeries m).map ψ.symm.toMonoidHom =
        (⊤ : Subgroup H).lowerCentralSeries m :=
      map_top_lowerCentralSeries_eq_of_surjective ψ.symm.toMonoidHom ψ.symm.surjective m
    rw [← hmap]; exact ⟨x, hx, rfl⟩
  have hcomm_Lk : ∀ (a : H) (b : H), b ∈ Lk → ⁅a, b⁆ ∈ Lk1 := by
    intro a b hb
    have h1 : ⁅b, a⁆ ∈ ⁅Lk, (⊤ : Subgroup H)⁆ :=
      Subgroup.commutator_mem_commutator hb (Subgroup.mem_top a)
    have h2 : ⁅a, b⁆ = ⁅b, a⁆⁻¹ := by simp [commutatorElement_def]; group
    rw [h2]
    exact Subgroup.inv_mem _ h1
  have hcentral : ∀ (q : H ⧸ Lk1) (u : A), q * u.1 = u.1 * q := by
    intro q u
    rcases QuotientGroup.mk_surjective q with ⟨a, rfl⟩
    rcases u.2 with ⟨b, hb, hbu⟩
    rw [← hbu]
    change π a * π b = π b * π a
    have h1 : π ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr (hcomm_Lk a b hb)
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    calc
      π a * π b = (π a * π b * (π a)⁻¹ * (π b)⁻¹) * (π b * π a) := by group
      _ = 1 * (π b * π a) := by rw [h1]
      _ = π b * π a := one_mul _
  let ψQ : (H ⧸ Lk1) →* (H ⧸ Lk1) :=
    QuotientGroup.map Lk1 Lk1 ψ.toMonoidHom (fun x hx => hpres (k + 1) x hx)
  let ψQ_inv : (H ⧸ Lk1) →* (H ⧸ Lk1) :=
    QuotientGroup.map Lk1 Lk1 ψ.symm.toMonoidHom (fun x hx => hpres_inv (k + 1) x hx)
  have hψQ_mk : ∀ x : H, ψQ (π x) = π (ψ x) := fun _ => rfl
  have hψQ_inv_mk : ∀ x : H, ψQ_inv (π x) = π (ψ.symm x) := fun _ => rfl
  have hψQ_left : ∀ q : H ⧸ Lk1, ψQ_inv (ψQ q) = q := by
    intro q; rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    change π (ψ.symm (ψ x)) = π x; simp
  have hψQ_right : ∀ q : H ⧸ Lk1, ψQ (ψQ_inv q) = q := by
    intro q; rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    change π (ψ (ψ.symm x)) = π x; simp
  have hψQ_mem : ∀ u : A, ψQ u.1 ∈ A := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨ψ x, hpres k x hx, rfl⟩
  have hψQ_inv_mem : ∀ u : A, ψQ_inv u.1 ∈ A := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨ψ.symm x, hpres_inv k x hx, rfl⟩
  let ψA : MulAut A :=
    { toFun := fun u => ⟨ψQ u.1, hψQ_mem u⟩
      invFun := fun u => ⟨ψQ_inv u.1, hψQ_inv_mem u⟩
      left_inv := fun u => Subtype.ext (hψQ_left u.1)
      right_inv := fun u => Subtype.ext (hψQ_right u.1)
      map_mul' := fun u v => Subtype.ext (map_mul ψQ u.1 v.1) }
  have hA_comm : ∀ u v : A, u * v = v * u := fun u v => Subtype.ext (hcentral u.1 v)
  let D : A →* A :=
    { toFun := fun u => ψA u * u⁻¹
      map_one' := by simp
      map_mul' := fun u v => by
        rw [map_mul, mul_inv_rev]
        have h1 : ψA v * v⁻¹ * u⁻¹ = u⁻¹ * (ψA v * v⁻¹) := hA_comm _ _
        calc
          ψA u * ψA v * (v⁻¹ * u⁻¹) = ψA u * (ψA v * v⁻¹ * u⁻¹) := by group
          _ = ψA u * (u⁻¹ * (ψA v * v⁻¹)) := by rw [h1]
          _ = (ψA u * u⁻¹) * (ψA v * v⁻¹) := by group }
  refine ⟨hcentral, ψA, D, fun _ _ => rfl, fun _ => rfl, fun u => ?_, ?_⟩
  · simp [D, map_mul, map_inv]
  · intro m
    induction m with
    | zero => intro x hx; rfl
    | succ m ih =>
        intro x hx
        have hiter_mem : iterComm ψ m x ∈ Lk := by
          clear ih
          induction m with
          | zero => exact hx
          | succ m' ihm' => exact Lk.mul_mem (hpres k _ ihm') (Lk.inv_mem ihm')
        rw [Function.iterate_succ_apply']
        have hstep_eq : (D^[m]) ⟨π x, ⟨x, hx, rfl⟩⟩ = ⟨π (iterComm ψ m x), ⟨iterComm ψ m x, hiter_mem, rfl⟩⟩ :=
          Subtype.ext (ih x hx)
        rw [hstep_eq]
        change ψQ (π (iterComm ψ m x)) * (π (iterComm ψ m x))⁻¹ = π (ψ (iterComm ψ m x) * (iterComm ψ m x)⁻¹)
        rw [hψQ_mk, map_mul, map_inv]

/-- Hall's Lemma: if `H` is nilpotent and `ψ ∈ Aut(H)` acts unipotently on `H / [H, H]`,
then `H ⋊_ψ ℤ` is nilpotent. -/
private lemma isNilpotent_semidirect_of_unipotent_ab {H : Type*} [Group H]
    [Group.IsNilpotent H] (ψ : MulAut H)
    (hunip : ∃ c₁ : ℕ, ∀ x : H, iterComm ψ c₁ x ∈ commutator H) :
    Group.IsNilpotent (H ⋊[zAction ψ] Multiplicative ℤ) := by
  have hpres : ∀ m : ℕ, ∀ x ∈ (⊤ : Subgroup H).lowerCentralSeries m,
      ψ x ∈ (⊤ : Subgroup H).lowerCentralSeries m := by
    intro m x hx
    have hmap : ((⊤ : Subgroup H).lowerCentralSeries m).map ψ.toMonoidHom =
        (⊤ : Subgroup H).lowerCentralSeries m :=
      map_top_lowerCentralSeries_eq_of_surjective ψ.toMonoidHom ψ.surjective m
    rw [← hmap]; exact ⟨x, hx, rfl⟩
  -- Part A: On each factor γ_j(H) / γ_{j+1}(H), ψ acts unipotently!
  have hlcs_unip : ∀ j : ℕ, ∃ c : ℕ, ∀ x ∈ (⊤ : Subgroup H).lowerCentralSeries j,
      iterComm ψ c x ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 1) := by
    intro j
    induction j with
    | zero =>
        rcases hunip with ⟨c₁, hc₁⟩
        refine ⟨c₁, fun x _ => ?_⟩
        rw [Subgroup.top_lowerCentralSeries_one]
        exact hc₁ x
    | succ j ih =>
        rcases hunip with ⟨c₁, hc₁⟩
        rcases ih with ⟨cj, hcj⟩
        let Lj := (⊤ : Subgroup H).lowerCentralSeries j
        let Lj1 := (⊤ : Subgroup H).lowerCentralSeries (j + 1)
        let Lj2 := (⊤ : Subgroup H).lowerCentralSeries (j + 2)
        let π : H →* H ⧸ Lj2 := QuotientGroup.mk' Lj2
        let A : Subgroup (H ⧸ Lj2) := Lj1.map π
        obtain ⟨hcentral, ψA, D, hψA_mk, hD_def, hD_comm, hD_iter⟩ :=
          lcs_factor_aut_and_diff ψ (j + 1)
        have hA_comm : ∀ u v : A, u * v = v * u := fun u v => Subtype.ext (hcentral u.1 v)
        have hD_pow_mul : ∀ (m : ℕ) (u v : A), (D^[m]) (u * v) = (D^[m]) u * (D^[m]) v := by
          intro m; induction m with
          | zero => intro u v; rfl
          | succ m ihm => intro u v; simp only [Function.iterate_succ_apply', ihm, map_mul]
        have hD_pow_one : ∀ m : ℕ, (D^[m]) 1 = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp only [Function.iterate_succ_apply', ihm, map_one]
        have hD_pow_inv : ∀ (m : ℕ) (u : A), (D^[m]) u⁻¹ = ((D^[m]) u)⁻¹ := by
          intro m; induction m with
          | zero => intro u; rfl
          | succ m ihm => intro u; simp only [Function.iterate_succ_apply', ihm, map_inv]
        have hcomm_Lj : ∀ (x : H) (y : Lj), ⁅x, y.1⁆ ∈ Lj1 := by
          intro x y
          have h1 : ⁅y.1, x⁆ ∈ ⁅Lj, (⊤ : Subgroup H)⁆ :=
            Subgroup.commutator_mem_commutator y.2 (Subgroup.mem_top x)
          have h2 : ⁅x, y.1⁆ = ⁅y.1, x⁆⁻¹ := by simp [commutatorElement_def]; group
          rw [h2]
          exact Subgroup.inv_mem _ h1
        let B : H → Lj → A := fun x y => ⟨π ⁅x, y.1⁆, ⟨⁅x, y.1⁆, hcomm_Lj x y, rfl⟩⟩
        have hB_mul_left : ∀ (x₁ x₂ : H) (y : Lj), B (x₁ * x₂) y = B x₁ y * B x₂ y := by
          intro x₁ x₂ y
          apply Subtype.ext
          change π ⁅x₁ * x₂, y.1⁆ = π ⁅x₁, y.1⁆ * π ⁅x₂, y.1⁆
          have heq : ⁅x₁ * x₂, y.1⁆ = (x₁ * ⁅x₂, y.1⁆ * x₁⁻¹) * ⁅x₁, y.1⁆ := by
            simp only [commutatorElement_def]; group
          rw [heq, map_mul, map_mul, map_mul, map_inv]
          have hc1 : π x₁ * (B x₂ y).1 = (B x₂ y).1 * π x₁ := hcentral (π x₁) (B x₂ y)
          have hc2 : (B x₂ y).1 * (B x₁ y).1 = (B x₁ y).1 * (B x₂ y).1 := hcentral (B x₂ y).1 (B x₁ y)
          change π x₁ * (B x₂ y).1 * (π x₁)⁻¹ * (B x₁ y).1 = (B x₁ y).1 * (B x₂ y).1
          rw [hc1, mul_inv_cancel_right, hc2]
        have hB_mul_right : ∀ (x : H) (y₁ y₂ : Lj), B x (y₁ * y₂) = B x y₁ * B x y₂ := by
          intro x y₁ y₂
          apply Subtype.ext
          change π ⁅x, y₁.1 * y₂.1⁆ = π ⁅x, y₁.1⁆ * π ⁅x, y₂.1⁆
          have heq : ⁅x, y₁.1 * y₂.1⁆ = ⁅x, y₁.1⁆ * (y₁.1 * ⁅x, y₂.1⁆ * y₁.1⁻¹) := by
            simp only [commutatorElement_def]; group
          rw [heq, map_mul, map_mul, map_mul, map_inv]
          have hc1 : π y₁.1 * (B x y₂).1 = (B x y₂).1 * π y₁.1 := hcentral (π y₁.1) (B x y₂)
          change (B x y₁).1 * (π y₁.1 * (B x y₂).1 * (π y₁.1)⁻¹) = (B x y₁).1 * (B x y₂).1
          rw [hc1, mul_inv_cancel_right]
        have hB_zero_left : ∀ (x : H) (y : Lj), x ∈ commutator H → B x y = 1 := by
          intro x y hx
          apply Subtype.ext
          change π ⁅x, y.1⁆ = 1
          exact (QuotientGroup.eq_one_iff _).mpr (commutator_commutator_lcs_le j x hx y.1 y.2)
        have hB_zero_right : ∀ (x : H) (y : Lj), y.1 ∈ Lj1 → B x y = 1 := by
          intro x y hy
          apply Subtype.ext
          change π ⁅x, y.1⁆ = 1
          have h1 : ⁅y.1, x⁆ ∈ ⁅Lj1, (⊤ : Subgroup H)⁆ :=
            Subgroup.commutator_mem_commutator hy (Subgroup.mem_top x)
          have h2 : ⁅x, y.1⁆ = ⁅y.1, x⁆⁻¹ := by simp [commutatorElement_def]; group
          refine (QuotientGroup.eq_one_iff _).mpr ?_
          rw [h2]
          exact Subgroup.inv_mem _ h1
        let ψL : Lj → Lj := fun y => ⟨ψ y.1, hpres j y.1 y.2⟩
        have hD_B : ∀ (x : H) (y : Lj),
            D (B x y) = B (ψ x * x⁻¹) (ψL y) * B x ⟨ψ y.1 * y.1⁻¹, Lj.mul_mem (hpres j y.1 y.2) (Lj.inv_mem y.2)⟩ := by
          intro x y
          rw [hD_def]
          have hψB : ψA (B x y) = B (ψ x) (ψL y) := by
            apply Subtype.ext
            rw [hψA_mk _ (hcomm_Lj x y)]
            change π (ψ ⁅x, y.1⁆) = π ⁅ψ x, ψ y.1⁆
            simp [commutatorElement_def, map_mul, map_inv]
          rw [hψB]
          have hx_eq : ψ x = (ψ x * x⁻¹) * x := by group
          have hy_eq : ψL y = ⟨ψ y.1 * y.1⁻¹, Lj.mul_mem (hpres j y.1 y.2) (Lj.inv_mem y.2)⟩ * y := by
            ext; simp [ψL, mul_assoc]
          have h1 : B (ψ x) (ψL y) = B (ψ x * x⁻¹) (ψL y) * B x (ψL y) := by
            conv_lhs => rw [hx_eq]
            exact hB_mul_left (ψ x * x⁻¹) x (ψL y)
          have h2 : B x (ψL y) =
              B x ⟨ψ y.1 * y.1⁻¹, Lj.mul_mem (hpres j y.1 y.2) (Lj.inv_mem y.2)⟩ * B x y := by
            conv_lhs => rw [hy_eq]
            exact hB_mul_right x _ y
          rw [h1, h2]
          group
        -- Induction on n = a + b
        have hleibniz : ∀ n : ℕ, ∀ a b : ℕ, n = a + b → ∀ (x : H) (y : Lj),
            iterComm ψ a x ∈ commutator H → iterComm ψ b y.1 ∈ Lj1 →
            (D^[n]) (B x y) = 1 := by
          intro n
          induction n with
          | zero =>
              intro a b hab x y hx hy
              have ha : a = 0 := by omega
              subst ha
              exact hB_zero_left x y hx
          | succ n ihn =>
              intro a b hab x y hx hy
              cases a with
              | zero =>
                  rw [hB_zero_left x y hx, hD_pow_one]
              | succ a =>
                  cases b with
                  | zero =>
                      rw [hB_zero_right x y hy, hD_pow_one]
                  | succ b =>
                      rw [Function.iterate_succ_apply, hD_B, hD_pow_mul]
                      have hterm1 : (D^[n]) (B (ψ x * x⁻¹) (ψL y)) = 1 := by
                        refine ihn a (b + 1) (by omega) (ψ x * x⁻¹) (ψL y) ?_ ?_
                        · rwa [← iterComm_succ_shift]
                        · show iterComm ψ (b + 1) (ψ y.1) ∈ Lj1
                          rw [iterComm_apply_aut]
                          exact hpres (j + 1) _ hy
                      have hterm2 : (D^[n]) (B x ⟨ψ y.1 * y.1⁻¹,
                          Lj.mul_mem (hpres j y.1 y.2) (Lj.inv_mem y.2)⟩) = 1 := by
                        refine ihn (a + 1) b (by omega) x
                          ⟨ψ y.1 * y.1⁻¹, Lj.mul_mem (hpres j y.1 y.2) (Lj.inv_mem y.2)⟩ hx ?_
                        show iterComm ψ b (ψ y.1 * y.1⁻¹) ∈ Lj1
                        rwa [← iterComm_succ_shift]
                      rw [hterm1, hterm2, mul_one]
        -- Apply with a = c₁, b = cj to all generators ⁅y, x⁆ of Lj1 = ⁅Lj, ⊤⁆
        refine ⟨c₁ + cj, ?_⟩
        let S_ok : Subgroup H :=
          { carrier := {z : H | ∃ hz : z ∈ Lj1, (D^[c₁ + cj]) ⟨π z, ⟨z, hz, rfl⟩⟩ = 1}
            one_mem' := ⟨Lj1.one_mem, hD_pow_one (c₁ + cj)⟩
            mul_mem' := fun {z₁ z₂} ⟨hz₁, h1⟩ ⟨hz₂, h2⟩ =>
              ⟨Lj1.mul_mem hz₁ hz₂, by
                have heq : (⟨π (z₁ * z₂), ⟨z₁ * z₂, Lj1.mul_mem hz₁ hz₂, rfl⟩⟩ : A) =
                    ⟨π z₁, ⟨z₁, hz₁, rfl⟩⟩ * ⟨π z₂, ⟨z₂, hz₂, rfl⟩⟩ :=
                  Subtype.ext (map_mul π z₁ z₂)
                rw [heq, hD_pow_mul, h1, h2, mul_one]⟩
            inv_mem' := fun {z} ⟨hz, h1⟩ =>
              ⟨Lj1.inv_mem hz, by
                have heq : (⟨π z⁻¹, ⟨z⁻¹, Lj1.inv_mem hz, rfl⟩⟩ : A) =
                    (⟨π z, ⟨z, hz, rfl⟩⟩ : A)⁻¹ :=
                  Subtype.ext (map_inv π z)
                rw [heq, hD_pow_inv, h1, inv_one]⟩ }
        have hLj1_le : Lj1 ≤ S_ok := by
          change ⁅Lj, (⊤ : Subgroup H)⁆ ≤ S_ok
          rw [Subgroup.commutator_def, Subgroup.closure_le]
          rintro _ ⟨y, hy, x, _, rfl⟩
          have hmem : ⁅y, x⁆ ∈ Lj1 :=
            Subgroup.commutator_mem_commutator hy (Subgroup.mem_top x)
          refine ⟨hmem, ?_⟩
          have heq : (⟨π ⁅y, x⁆, ⟨⁅y, x⁆, hmem, rfl⟩⟩ : A) = (B x ⟨y, hy⟩)⁻¹ := by
            apply Subtype.ext
            change π ⁅y, x⁆ = (π ⁅x, y⁆)⁻¹
            rw [← map_inv]
            congr 1; simp [commutatorElement_def]; group
          rw [heq, hD_pow_inv, hleibniz (c₁ + cj) c₁ cj rfl x ⟨y, hy⟩ (hc₁ x) (hcj y hy), inv_one]
        intro z hz
        obtain ⟨hz', hD0⟩ := hLj1_le hz
        have hπ0 : π (iterComm ψ (c₁ + cj) z) = 1 := by
          rw [← hD_iter (c₁ + cj) z hz', hD0]; rfl
        exact (QuotientGroup.eq_one_iff _).mp hπ0
  -- Part B: Descend lowerCentralSeries of G = H ⋊_ψ ℤ through ((⊤ : Subgroup H).lowerCentralSeries j).map inl!
  let G := H ⋊[zAction ψ] Multiplicative ℤ
  have hdescend : ∀ j : ℕ, ∃ N : ℕ,
      (⊤ : Subgroup G).lowerCentralSeries N ≤ ((⊤ : Subgroup H).lowerCentralSeries j).map SemidirectProduct.inl := by
    intro j
    induction j with
    | zero =>
        refine ⟨1, ?_⟩
        rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨g₁, g₂, rfl⟩
        refine ⟨⁅g₁, g₂⁆.left, ?_, ?_⟩
        · rw [Subgroup.lowerCentralSeries_zero]; trivial
        · apply SemidirectProduct.ext
          · rfl
          · change (1 : Multiplicative ℤ) = SemidirectProduct.rightHom ⁅g₁, g₂⁆
            simp only [commutatorElement_def, map_mul, map_inv]
            rw [mul_comm (SemidirectProduct.rightHom g₁), mul_inv_cancel_right, mul_inv_cancel]
    | succ j ih =>
        rcases ih with ⟨N, hN⟩
        obtain ⟨c, hc⟩ := hlcs_unip j
        let Lj := (⊤ : Subgroup H).lowerCentralSeries j
        let Lj1 := (⊤ : Subgroup H).lowerCentralSeries (j + 1)
        let π : H →* H ⧸ Lj1 := QuotientGroup.mk' Lj1
        let A : Subgroup (H ⧸ Lj1) := Lj.map π
        obtain ⟨hcentral, ψA, D, hψA_mk, hD_def, hD_comm, hD_iter⟩ := lcs_factor_aut_and_diff ψ j
        have hD_pow_mul : ∀ (m : ℕ) (u v : A), (D^[m]) (u * v) = (D^[m]) u * (D^[m]) v := by
          intro m; induction m with
          | zero => intro u v; rfl
          | succ m ihm => intro u v; simp only [Function.iterate_succ_apply', ihm, map_mul]
        have hD_pow_one : ∀ m : ℕ, (D^[m]) 1 = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp only [Function.iterate_succ_apply', ihm, map_one]
        have hD_pow_inv : ∀ (m : ℕ) (u : A), (D^[m]) u⁻¹ = ((D^[m]) u)⁻¹ := by
          intro m; induction m with
          | zero => intro u; rfl
          | succ m ihm => intro u; simp only [Function.iterate_succ_apply', ihm, map_inv]
        have hD_pow_comm_ψ : ∀ (m : ℕ) (u : A), (D^[m]) (ψA u) = ψA ((D^[m]) u) := by
          intro m; induction m with
          | zero => intro u; rfl
          | succ m ihm => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, hD_comm]
        have hD_pow_comm_ψ_inv : ∀ (m : ℕ) (u : A), (D^[m]) (ψA.symm u) = ψA.symm ((D^[m]) u) := by
          intro m u
          apply ψA.injective
          rw [← hD_pow_comm_ψ, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
        have hD_pow_comm_zpow : ∀ (m : ℕ) (k : ℤ) (u : A), (D^[m]) ((ψA ^ k) u) = (ψA ^ k) ((D^[m]) u) := by
          intro m k u
          have hnat : ∀ n : ℕ, ∀ v : A, (D^[m]) ((ψA ^ n) v) = (ψA ^ n) ((D^[m]) v) := by
            intro n; induction n with
            | zero => intro v; rfl
            | succ n ihn =>
                intro v
                rw [pow_succ']
                change (D^[m]) (ψA ((ψA ^ n) v)) = ψA ((ψA ^ n) ((D^[m]) v))
                rw [hD_pow_comm_ψ, ihn]
          cases k with
          | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n u
          | negSucc n =>
              rw [zpow_negSucc]
              have hinv_eq : ∀ (a : MulAut A) (v : A), a⁻¹ v = a.symm v := fun _ _ => rfl
              have hnat_inv : ∀ t : ℕ, ∀ v : A, (D^[m]) (((ψA ^ t)⁻¹) v) = ((ψA ^ t)⁻¹) ((D^[m]) v) := by
                intro t v
                apply (ψA ^ t).injective
                rw [← hnat t, MulAut.apply_inv_self, MulAut.apply_inv_self]
              exact hnat_inv (n + 1) u
        have hψA_zpow_mk : ∀ (k : ℤ) (x : H) (hx : x ∈ Lj),
            ((ψA ^ k) ⟨π x, ⟨x, hx, rfl⟩⟩).1 = π ((ψ ^ k) x) := by
          intro k
          have hnat : ∀ n : ℕ, ∀ (x : H) (hx : x ∈ Lj),
              ((ψA ^ n) ⟨π x, ⟨x, hx, rfl⟩⟩).1 = π ((ψ ^ n) x) := by
            intro n; induction n with
            | zero => intro x hx; rfl
            | succ n ihn =>
                intro x hx
                have hmem : (ψ ^ n) x ∈ Lj := by
                  clear ihn
                  induction n with
                  | zero => exact hx
                  | succ n' ihn' =>
                      rw [pow_succ']
                      exact hpres j _ ihn'
                rw [pow_succ', pow_succ']
                have hstep : (ψA ^ n) ⟨π x, ⟨x, hx, rfl⟩⟩ = ⟨π ((ψ ^ n) x), ⟨(ψ ^ n) x, hmem, rfl⟩⟩ :=
                  Subtype.ext (ihn x hx)
                change (ψA ((ψA ^ n) ⟨π x, ⟨x, hx, rfl⟩⟩)).1 = π (ψ ((ψ ^ n) x))
                rw [hstep, hψA_mk _ hmem]
          have hinv : ∀ (x : H) (hx : x ∈ Lj),
              (ψA.symm ⟨π x, ⟨x, hx, rfl⟩⟩).1 = π (ψ.symm x) := by
            intro x hx
            have hmem : ψ.symm x ∈ Lj := by
              have hmap : Lj.map ψ.symm.toMonoidHom = Lj :=
                map_top_lowerCentralSeries_eq_of_surjective ψ.symm.toMonoidHom ψ.symm.surjective j
              rw [← hmap]; exact ⟨x, hx, rfl⟩
            have h1 := hψA_mk (ψ.symm x) hmem
            have h2 : ψA ⟨π (ψ.symm x), ⟨ψ.symm x, hmem, rfl⟩⟩ = ⟨π x, ⟨x, hx, rfl⟩⟩ := by
              apply Subtype.ext; rw [h1, MulEquiv.apply_symm_apply]
            have h3 := congrArg ψA.symm h2
            rw [MulEquiv.symm_apply_apply] at h3
            exact congrArg Subtype.val h3.symm
          have hnat_inv : ∀ n : ℕ, ∀ (x : H) (hx : x ∈ Lj),
              (((ψA ^ n)⁻¹) ⟨π x, ⟨x, hx, rfl⟩⟩).1 = π (((ψ ^ n)⁻¹) x) := by
            intro n; induction n with
            | zero => intro x hx; rfl
            | succ n ihn =>
                intro x hx
                have hmem : ((ψ ^ n)⁻¹) x ∈ Lj := by
                  clear ihn
                  induction n with
                  | zero => exact hx
                  | succ n' ihn' =>
                      rw [pow_succ, mul_inv_rev]
                      change ψ.symm (((ψ ^ n')⁻¹) x) ∈ Lj
                      have hmap : Lj.map ψ.symm.toMonoidHom = Lj :=
                        map_top_lowerCentralSeries_eq_of_surjective ψ.symm.toMonoidHom ψ.symm.surjective j
                      rw [← hmap]; exact ⟨_, ihn', rfl⟩
                rw [pow_succ, mul_inv_rev, pow_succ, mul_inv_rev]
                have hstep : ((ψA ^ n)⁻¹) ⟨π x, ⟨x, hx, rfl⟩⟩ =
                    ⟨π (((ψ ^ n)⁻¹) x), ⟨((ψ ^ n)⁻¹) x, hmem, rfl⟩⟩ :=
                  Subtype.ext (ihn x hx)
                change (ψA.symm (((ψA ^ n)⁻¹) ⟨π x, ⟨x, hx, rfl⟩⟩)).1 = π (ψ.symm (((ψ ^ n)⁻¹) x))
                rw [hstep, hinv _ hmem]
          cases k with
          | ofNat n => intro x hx; rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hnat n x hx
          | negSucc n =>
              intro x hx
              rw [zpow_negSucc, zpow_negSucc]
              exact hnat_inv (n + 1) x hx
        -- Define intermediate subgroups U r ≤ Lj for r : ℕ
        let U : ℕ → Subgroup H := fun r =>
          { carrier := {x : H | ∃ hx : x ∈ Lj, (D^[r]) ⟨π x, ⟨x, hx, rfl⟩⟩ = 1}
            one_mem' := ⟨Lj.one_mem, hD_pow_one r⟩
            mul_mem' := fun {x₁ x₂} ⟨hx₁, h1⟩ ⟨hx₂, h2⟩ =>
              ⟨Lj.mul_mem hx₁ hx₂, by
                have heq : (⟨π (x₁ * x₂), ⟨x₁ * x₂, Lj.mul_mem hx₁ hx₂, rfl⟩⟩ : A) =
                    ⟨π x₁, ⟨x₁, hx₁, rfl⟩⟩ * ⟨π x₂, ⟨x₂, hx₂, rfl⟩⟩ :=
                  Subtype.ext (map_mul π x₁ x₂)
                rw [heq, hD_pow_mul, h1, h2, mul_one]⟩
            inv_mem' := fun {x} ⟨hx, h1⟩ =>
              ⟨Lj.inv_mem hx, by
                have heq : (⟨π x⁻¹, ⟨x⁻¹, Lj.inv_mem hx, rfl⟩⟩ : A) =
                    (⟨π x, ⟨x, hx, rfl⟩⟩ : A)⁻¹ :=
                  Subtype.ext (map_inv π x)
                rw [heq, hD_pow_inv, h1, inv_one]⟩ }
        have hUc : Lj ≤ U c := by
          intro x hx
          refine ⟨hx, Subtype.ext ?_⟩
          rw [hD_iter c x hx]
          exact (QuotientGroup.eq_one_iff _).mpr (hc x hx)
        have hU0 : U 0 ≤ Lj1 := by
          rintro x ⟨hx, h0⟩
          have : π x = 1 := congrArg Subtype.val h0
          exact (QuotientGroup.eq_one_iff _).mp this
        have hU_step : ∀ r : ℕ,
            ⁅(U (r + 1)).map (SemidirectProduct.inl : H →* G), (⊤ : Subgroup G)⁆ ≤
              (U r).map (SemidirectProduct.inl : H →* G) := by
          intro r
          rw [Subgroup.commutator_def, Subgroup.closure_le]
          rintro _ ⟨_, ⟨x, ⟨hxLj, hDr1⟩, rfl⟩, g, _, rfl⟩
          -- Compute ⁅inl x, g⁆ directly in G = H ⋊_ψ ℤ!
          set h : H := g.left
          set k : ℤ := Multiplicative.toAdd g.right
          have hgk : g.right = Multiplicative.ofAdd k := (ofAdd_toAdd g.right).symm
          have hg_eq : g = ⟨h, Multiplicative.ofAdd k⟩ := SemidirectProduct.ext rfl hgk
          have hcomm_eq : ⁅(SemidirectProduct.inl x : G), g⁆ =
              SemidirectProduct.inl (x * h * (ψ ^ k) x⁻¹ * h⁻¹) := by
            rw [hg_eq]
            apply SemidirectProduct.ext
            · change ((⟨x, 1⟩ : G) * ⟨h, Multiplicative.ofAdd k⟩ *
                  (⟨x, 1⟩ : G)⁻¹ * (⟨h, Multiplicative.ofAdd k⟩ : G)⁻¹).left =
                x * h * (ψ ^ k) x⁻¹ * h⁻¹
              simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
                SemidirectProduct.mul_right, SemidirectProduct.inv_right]
              simp only [one_mul, mul_one, inv_one, map_one, MulAut.one_apply, zAction,
                zpowersHom_apply, toAdd_inv, toAdd_ofAdd]
              have hcancel : (ψ ^ k) ((ψ ^ (-k)) h⁻¹) = h⁻¹ := by
                rw [← MulAut.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
              rw [hcancel]
            · have hinl_r : ∀ y : H, (SemidirectProduct.inl y : G).right = 1 := fun _ => rfl
              have hcomm_r : ∀ a b : G, (⁅a, b⁆).right = 1 := fun a b => by
                change SemidirectProduct.rightHom ⁅a, b⁆ = 1
                simp only [commutatorElement_def, map_mul, map_inv]
                rw [mul_comm (SemidirectProduct.rightHom a), mul_inv_cancel_right, mul_inv_cancel]
              rw [hinl_r, hcomm_r]
          rw [hcomm_eq]
          -- Show y := x * h * (ψ ^ k) x⁻¹ * h⁻¹ ∈ U r!
          have hψk_x : (ψ ^ k) x⁻¹ ∈ Lj := by
            have hnat : ∀ n : ℕ, ∀ z ∈ Lj, (ψ ^ n) z ∈ Lj := by
              intro n; induction n with
              | zero => intro z hz; exact hz
              | succ n ihn => intro z hz; rw [pow_succ']; exact hpres j _ (ihn z hz)
            have hinv : ∀ n : ℕ, ∀ z ∈ Lj, ((ψ ^ n)⁻¹) z ∈ Lj := by
              intro n; induction n with
              | zero => intro z hz; exact hz
              | succ n ihn =>
                  intro z hz
                  rw [pow_succ, mul_inv_rev]
                  have hmap : Lj.map ψ.symm.toMonoidHom = Lj :=
                    map_top_lowerCentralSeries_eq_of_surjective ψ.symm.toMonoidHom ψ.symm.surjective j
                  rw [← hmap]; exact ⟨_, ihn z hz, rfl⟩
            cases k with
            | ofNat n => simpa using hnat n x⁻¹ (Lj.inv_mem hxLj)
            | negSucc n => rw [zpow_negSucc]; exact hinv (n + 1) x⁻¹ (Lj.inv_mem hxLj)
          have hy_Lj : x * h * (ψ ^ k) x⁻¹ * h⁻¹ ∈ Lj := by
            have hconj : h * (ψ ^ k) x⁻¹ * h⁻¹ ∈ Lj :=
              (inferInstance : Lj.Normal).conj_mem _ hψk_x h
            simpa [mul_assoc] using Lj.mul_mem hxLj hconj
          refine ⟨x * h * (ψ ^ k) x⁻¹ * h⁻¹, ⟨hy_Lj, ?_⟩, rfl⟩
          -- In A, π(x * h * (ψ^k) x⁻¹ * h⁻¹) = u * (ψA ^ k) u⁻¹ where u = ⟨π x, ...⟩!
          let u : A := ⟨π x, ⟨x, hxLj, rfl⟩⟩
          have hπy : (⟨π (x * h * (ψ ^ k) x⁻¹ * h⁻¹), ⟨_, hy_Lj, rfl⟩⟩ : A) = u * (ψA ^ k) u⁻¹ := by
            apply Subtype.ext
            change π (x * h * (ψ ^ k) x⁻¹ * h⁻¹) = π x * ((ψA ^ k) u⁻¹).1
            have hinv_u : u⁻¹ = ⟨π x⁻¹, ⟨x⁻¹, Lj.inv_mem hxLj, rfl⟩⟩ := Subtype.ext (map_inv π x).symm
            have hψu : ((ψA ^ k) u⁻¹).1 = π ((ψ ^ k) x⁻¹) := by
              rw [hinv_u, hψA_zpow_mk k x⁻¹ (Lj.inv_mem hxLj)]
            rw [hψu, map_mul, map_mul, map_mul, map_inv π h]
            have hc : π h * π ((ψ ^ k) x⁻¹) = π ((ψ ^ k) x⁻¹) * π h :=
              hcentral (π h) ⟨π ((ψ ^ k) x⁻¹), ⟨(ψ ^ k) x⁻¹, hψk_x, rfl⟩⟩
            change π x * π h * π ((ψ ^ k) x⁻¹) * (π h)⁻¹ = π x * π ((ψ ^ k) x⁻¹)
            rw [mul_assoc (π x), hc, ← mul_assoc, mul_inv_cancel_right]
          rw [hπy, hD_pow_mul, hD_pow_comm_zpow, hD_pow_inv]
          let w : A := (D^[r]) u
          have hDw : D w = 1 := (Function.iterate_succ_apply' D r u).symm.trans hDr1
          have hψw : ψA w = w := eq_of_mul_inv_eq_one (by rw [← hD_def]; exact hDw)
          have hψkw : (ψA ^ k) w = w := by
            have hnat : ∀ n : ℕ, (ψA ^ n) w = w := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn => rw [pow_succ']; change ψA ((ψA ^ n) w) = w; rw [ihn, hψw]
            have hinv_w : ψA.symm w = w := by
              apply ψA.injective; rw [MulEquiv.apply_symm_apply, hψw]
            have hnat_inv : ∀ n : ℕ, ((ψA ^ n)⁻¹) w = w := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn =>
                  apply (ψA ^ (n + 1)).injective
                  rw [MulAut.apply_inv_self, hnat (n + 1)]
            cases k with
            | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
            | negSucc n => rw [zpow_negSucc]; exact hnat_inv (n + 1)
          change w * (ψA ^ k) w⁻¹ = 1
          rw [map_inv, hψkw, mul_inv_cancel]
        -- Induct t from 0 to c: (⊤ : Subgroup G).lowerCentralSeries (N + t) ≤ (U (c - t)).map inl
        have hdrop : ∀ t : ℕ, t ≤ c →
            (⊤ : Subgroup G).lowerCentralSeries (N + t) ≤ (U (c - t)).map SemidirectProduct.inl := by
          intro t
          induction t with
          | zero =>
              intro _
              simp only [Nat.add_zero, Nat.sub_zero]
              exact hN.trans (Subgroup.map_mono hUc)
          | succ t iht =>
              intro ht
              rw [← Nat.add_assoc, Subgroup.lowerCentralSeries_succ]
              have h1 : (⊤ : Subgroup G).lowerCentralSeries (N + t) ≤ (U (c - (t + 1) + 1)).map SemidirectProduct.inl := by
                have heq : c - (t + 1) + 1 = c - t := by omega
                rw [heq]; exact iht (by omega)
              exact (Subgroup.commutator_mono h1 le_rfl).trans (hU_step (c - (t + 1)))
        refine ⟨N + c, (hdrop c le_rfl).trans ?_⟩
        rw [Nat.sub_self]
        exact Subgroup.map_mono hU0
  obtain ⟨m, hm⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := H)).mp inferInstance
  obtain ⟨N, hN⟩ := hdescend m
  rw [hm, Subgroup.map_bot, le_bot_iff] at hN
  exact (Subgroup.nilpotent_iff_lowerCentralSeries (G := G)).mpr ⟨N, hN⟩

/-! ### Section 6: Abelianization bridge, main poly-ℤ induction, and `OMA.solution` -/

/-- A finitely generated torsion `ℤ`-module is finite. -/
private lemma finite_of_fg_torsion_int {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (htor : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0) : Finite A := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  choose n_of hn_pos hn_eq using htor
  let f : (∀ s : S, Fin (n_of s.1)) → A := fun c => ∑ s : S, (c s).val • s.1
  have hf_surj : Function.Surjective f := by
    intro x
    have hx : x ∈ Submodule.span ℤ (S : Set A) := by rw [hS]; trivial
    rw [Submodule.mem_span_finset] at hx
    rcases hx with ⟨a, _, ha_eq⟩
    let c : ∀ s : S, Fin (n_of s.1) := fun s =>
      ⟨(a s.1 % (n_of s.1 : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (n_of s.1 : ℤ) := Nat.cast_pos.mpr (hn_pos s.1)
        have h0 : 0 ≤ a s.1 % (n_of s.1 : ℤ) := Int.emod_nonneg _ hpos.ne'
        have hlt : a s.1 % (n_of s.1 : ℤ) < (n_of s.1 : ℤ) := Int.emod_lt_of_pos _ hpos
        omega⟩
    refine ⟨c, ?_⟩
    rw [← ha_eq, ← Finset.sum_attach S (fun s => a s • s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hpos : (0 : ℤ) < (n_of s.1 : ℤ) := Nat.cast_pos.mpr (hn_pos s.1)
    have h0 : 0 ≤ a s.1 % (n_of s.1 : ℤ) := Int.emod_nonneg _ hpos.ne'
    have hdiv : (n_of s.1 : ℤ) * (a s.1 / (n_of s.1 : ℤ)) + a s.1 % (n_of s.1 : ℤ) = a s.1 :=
      Int.mul_ediv_add_emod (a s.1) (n_of s.1 : ℤ)
    have hkill : ((n_of s.1 : ℤ) * (a s.1 / (n_of s.1 : ℤ))) • s.1 = 0 := by
      rw [mul_comm, mul_smul]
      have h1 : (n_of s.1 : ℤ) • s.1 = 0 := by simpa [natCast_zsmul] using hn_eq s.1
      rw [h1, smul_zero]
    have hrem : ((c s).val : ℤ) = a s.1 % (n_of s.1 : ℤ) := Int.toNat_of_nonneg h0
    calc
      (c s).val • s.1 = ((c s).val : ℤ) • s.1 := (natCast_zsmul s.1 (c s).val).symm
      _ = (a s.1 % (n_of s.1 : ℤ)) • s.1 := by rw [hrem]
      _ = ((n_of s.1 : ℤ) * (a s.1 / (n_of s.1 : ℤ))) • s.1 + (a s.1 % (n_of s.1 : ℤ)) • s.1 := by
            rw [hkill, zero_add]
      _ = a s.1 • s.1 := by rw [← add_smul, hdiv]
  exact Finite.of_surjective f hf_surj

/-- If `H` is finitely generated and `H ⋊_ψ ℤ` has polynomial growth, then some positive power
`ψ ^ r` acts unipotently on `H / [H, H]`. -/
private lemma exists_unipotent_pow_on_ab {H : Type*} [Group H] [Group.FG H]
    (ψ : MulAut H)
    (hpoly : HasPolynomialGrowth (H ⋊[zAction ψ] Multiplicative ℤ)) :
    ∃ r : ℕ, 0 < r ∧ ∃ c : ℕ, ∀ x : H, iterComm (ψ ^ r) c x ∈ commutator H := by
  classical
  let A := Additive (Abelianization H)
  -- Show A is Module.Finite ℤ
  have hA_fin : Module.Finite ℤ A := by
    obtain ⟨SH_set, hSH_clos, hSH_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
    let S : Finset H := hSH_fin.toFinset
    have hS_clos : Subgroup.closure (S : Set H) = ⊤ := by simpa [S] using hSH_clos
    let SA : Finset A := S.image (fun x => Additive.ofMul (Abelianization.of x))
    refine ⟨⟨SA, ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (s := commutator H) (Additive.toMul a)
    have ha_eq : a = Additive.ofMul (Abelianization.of x) := by
      change a = Additive.ofMul (QuotientGroup.mk x)
      rw [hx]; rfl
    rw [ha_eq]
    have hx_cl : x ∈ Subgroup.closure (S : Set H) := by rw [hS_clos]; trivial
    refine Subgroup.closure_induction
      (p := fun y _ => Additive.ofMul (Abelianization.of y) ∈ Submodule.span ℤ (SA : Set A))
      ?_ ?_ ?_ ?_ hx_cl
    · intro y hy
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    · simp only [map_one]; exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ h1 h2
      rw [map_mul, ofMul_mul]
      exact Submodule.add_mem _ h1 h2
    · intro y _ h1
      rw [map_inv, ofMul_inv]
      exact Submodule.neg_mem _ h1
  -- Torsion submodule T and free quotient F = A ⧸ T
  let T : Submodule ℤ A := Submodule.torsion ℤ A
  have : IsNoetherian ℤ A := isNoetherian_of_isNoetherianRing_of_finite ℤ A
  have : Module.Finite ℤ T := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian T)
  have hT_fin : Finite T := by
    refine finite_of_fg_torsion_int fun x => ?_
    obtain ⟨a, ha⟩ := x.2
    have ha_ne : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
    refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha_ne, Subtype.ext ?_⟩
    have h1 : (a : ℤ) • x.1 = 0 := ha
    change (a : ℤ).natAbs • x.1 = 0
    rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
    · have : ((a : ℤ).natAbs : ℤ) • x.1 = 0 := by rw [← hpos]; exact h1
      rwa [natCast_zsmul] at this
    · have : ((a : ℤ).natAbs : ℤ) • x.1 = 0 := by
        have h2 : (-((a : ℤ).natAbs : ℤ)) • x.1 = 0 := by rw [← hneg]; exact h1
        simpa [neg_smul] using h2
      rwa [natCast_zsmul] at this
  let F := A ⧸ T
  have : Module.Finite ℤ F := Module.Finite.quotient ℤ T
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ F
  let ι := Module.Free.ChooseBasisIndex ℤ F
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ F
  let d : ℕ := Fintype.card ι
  let eι : ι ≃ Fin d := Fintype.equivFin ι
  let eF : F ≃ₗ[ℤ] (Fin d → ℤ) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ eι.symm)
  -- Linear automorphism ψ_A : A ≃ₗ[ℤ] A induced by ψ
  let ψ_ab : MulAut (Abelianization H) :=
    { toFun := Abelianization.map ψ.toMonoidHom
      invFun := Abelianization.map ψ.symm.toMonoidHom
      left_inv := fun z => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := commutator H) z
        change Abelianization.map ψ.symm.toMonoidHom (Abelianization.map ψ.toMonoidHom (Abelianization.of x)) =
          Abelianization.of x
        simp [Abelianization.map_of]
      right_inv := fun z => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := commutator H) z
        change Abelianization.map ψ.toMonoidHom (Abelianization.map ψ.symm.toMonoidHom (Abelianization.of x)) =
          Abelianization.of x
        simp [Abelianization.map_of]
      map_mul' := map_mul (Abelianization.map ψ.toMonoidHom) }
  let ψ_add : A ≃+ A :=
    { toFun := fun a => Additive.ofMul (ψ_ab (Additive.toMul a))
      invFun := fun a => Additive.ofMul (ψ_ab.symm (Additive.toMul a))
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_add' := fun a b => by rw [toMul_add, map_mul, ofMul_mul] }
  let ψ_A : A ≃ₗ[ℤ] A := ψ_add.toIntLinearEquiv
  have hψA_of : ∀ x : H, ψ_A (Additive.ofMul (Abelianization.of x)) =
      Additive.ofMul (Abelianization.of (ψ x)) := fun x => by
    change Additive.ofMul (Abelianization.map ψ.toMonoidHom (Abelianization.of x)) = _
    rw [Abelianization.map_of]; rfl
  -- ψ_A preserves T
  have hψA_T : ∀ a : A, a ∈ T → ψ_A a ∈ T := by
    rintro a ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hc' : (c : ℤ) • a = 0 := hc
    change (c : ℤ) • ψ_A a = 0
    rw [← map_smul, hc', map_zero]
  have hψA_inv_T : ∀ a : A, a ∈ T → ψ_A.symm a ∈ T := by
    rintro a ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hc' : (c : ℤ) • a = 0 := hc
    change (c : ℤ) • ψ_A.symm a = 0
    rw [← map_smul, hc', map_zero]
  -- Induced linear equiv ψ_F : F ≃ₗ[ℤ] F
  let ψ_F_lin : F →ₗ[ℤ] F := Submodule.mapQ T T ψ_A.toLinearMap hψA_T
  let ψ_F_inv : F →ₗ[ℤ] F := Submodule.mapQ T T ψ_A.symm.toLinearMap hψA_inv_T
  have hψF_left : ∀ v : F, ψ_F_inv (ψ_F_lin v) = v := by
    intro v; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective T v
    change Submodule.Quotient.mk (ψ_A.symm (ψ_A a)) = Submodule.Quotient.mk a
    simp
  have hψF_right : ∀ v : F, ψ_F_lin (ψ_F_inv v) = v := by
    intro v; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective T v
    change Submodule.Quotient.mk (ψ_A (ψ_A.symm a)) = Submodule.Quotient.mk a
    simp
  let ψ_F : F ≃ₗ[ℤ] F := LinearEquiv.ofLinear ψ_F_lin ψ_F_inv
    (LinearMap.ext hψF_right) (LinearMap.ext hψF_left)
  -- Conjugate ψ_F by eF to get φ_mat : MulAut (Multiplicative (Fin d → ℤ))
  let φ_lin : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) := eF.symm.trans (ψ_F.trans eF)
  let φ_mat : MulAut (Multiplicative (Fin d → ℤ)) :=
    { toFun := fun v => Multiplicative.ofAdd (φ_lin (Multiplicative.toAdd v))
      invFun := fun v => Multiplicative.ofAdd (φ_lin.symm (Multiplicative.toAdd v))
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_mul' := fun u v => by simp [toAdd_mul, map_add, ofAdd_add] }
  -- Surjective homomorphism q : H →* Multiplicative (Fin d → ℤ) intertwined with ψ and φ_mat
  let q : H →* Multiplicative (Fin d → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (eF (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of x))))
      map_one' := by simp [map_one]
      map_mul' := fun x y => by simp [map_mul, ofMul_mul, ofAdd_add] }
  have hq_surj : Function.Surjective q := by
    intro v
    obtain ⟨f, hf⟩ := eF.surjective (Multiplicative.toAdd v)
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective T f
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (s := commutator H) (Additive.toMul a)
    refine ⟨x, ?_⟩
    change Multiplicative.ofAdd (eF (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of x)))) = v
    have h1 : Additive.ofMul (Abelianization.of x) = a := by
      change Additive.ofMul (QuotientGroup.mk x) = a
      rw [hx]; rfl
    rw [h1, ha, hf]; rfl
  have hq_eqv : ∀ x : H, q (ψ x) = φ_mat (q x) := by
    intro x
    change Multiplicative.ofAdd (eF (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (ψ x))))) =
      Multiplicative.ofAdd (eF (ψ_F (eF.symm (eF (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of x)))))))
    rw [LinearEquiv.symm_apply_apply, ← hψA_of]
    rfl
  have hq_zpow : ∀ (k : Multiplicative ℤ) (x : H),
      q ((zAction ψ k) x) = (zAction φ_mat k) (q x) := by
    intro k
    have hnat : ∀ (n : ℕ) (x : H), q ((ψ ^ n) x) = (φ_mat ^ n) (q x) := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ n ihn => intro x; rw [pow_succ', pow_succ']; change q (ψ ((ψ ^ n) x)) = φ_mat ((φ_mat ^ n) (q x)); rw [hq_eqv, ihn]
    have hinv_eqv : ∀ x : H, q (ψ.symm x) = φ_mat.symm (q x) := by
      intro x
      apply φ_mat.injective
      rw [← hq_eqv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    have hnat_inv : ∀ (n : ℕ) (x : H), q (((ψ ^ n)⁻¹) x) = ((φ_mat ^ n)⁻¹) (q x) := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ n ihn =>
          intro x; rw [pow_succ, mul_inv_rev, pow_succ, mul_inv_rev]
          change q (ψ.symm (((ψ ^ n)⁻¹) x)) = φ_mat.symm (((φ_mat ^ n)⁻¹) (q x))
          rw [hinv_eqv, ihn]
    intro x
    have hk : k = Multiplicative.ofAdd (Multiplicative.toAdd k) := (ofAdd_toAdd k).symm
    rw [hk]
    simp only [zAction, zpowersHom_apply, toAdd_ofAdd]
    cases Multiplicative.toAdd k with
    | ofNat n => simpa using hnat n x
    | negSucc n => rw [zpow_negSucc, zpow_negSucc]; exact hnat_inv (n + 1) x
  let proj : (H ⋊[zAction ψ] Multiplicative ℤ) →* (Multiplicative (Fin d → ℤ) ⋊[zAction φ_mat] Multiplicative ℤ) :=
    { toFun := fun g => ⟨q g.left, g.right⟩
      map_one' := by ext <;> simp
      map_mul' := fun g₁ g₂ => by
        ext
        · simp only [SemidirectProduct.mul_left, map_mul, hq_zpow]
        · rfl }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨v, k⟩
    obtain ⟨x, rfl⟩ := hq_surj v
    exact ⟨⟨x, k⟩, rfl⟩
  have hmat_poly : HasPolynomialGrowth (Multiplicative (Fin d → ℤ) ⋊[zAction φ_mat] Multiplicative ℤ) :=
    hasPolynomialGrowth_of_surjective proj hproj_surj hpoly
  obtain ⟨r₁, hr₁_pos, hr₁_unip⟩ := matrix_quasiUnipotent_of_polynomialGrowth φ_mat hmat_poly
  -- Torsion part: ψ_A restricted to finite T has finite order r₂ > 0
  let ψ_T : Equiv.Perm T :=
    { toFun := fun t => ⟨ψ_A t.1, hψA_T t.1 t.2⟩
      invFun := fun t => ⟨ψ_A.symm t.1, hψA_inv_T t.1 t.2⟩
      left_inv := fun t => Subtype.ext (ψ_A.symm_apply_apply t.1)
      right_inv := fun t => Subtype.ext (ψ_A.apply_symm_apply t.1) }
  have hfin_ord : IsOfFinOrder ψ_T := isOfFinOrder_of_finite ψ_T
  let r₂ : ℕ := orderOf ψ_T
  have hr₂_pos : 0 < r₂ := hfin_ord.orderOf_pos
  have hψT_pow : ψ_T ^ r₂ = 1 := pow_orderOf_eq_one ψ_T
  -- Set r = r₁ * r₂ and prove (ψ_A ^ r - 1) ^ (d + 1) = 0 on A!
  let r : ℕ := r₁ * r₂
  have hr_pos : 0 < r := Nat.mul_pos hr₁_pos hr₂_pos
  -- Relate iterComm (ψ ^ m) c to ((ψ_A.toLinearMap ^ m - 1) ^ c) on A!
  let E_A : Module.End ℤ A := ψ_A.toLinearMap
  let E_F : Module.End ℤ F := ψ_F.toLinearMap
  have hEA_pow : ∀ (m : ℕ) (x : H),
      (E_A ^ m) (Additive.ofMul (Abelianization.of x)) =
        Additive.ofMul (Abelianization.of ((ψ ^ m) x)) := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ihm =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, ihm]
        exact hψA_of ((ψ ^ m) x)
  have hiter_EA : ∀ (m c : ℕ) (x : H),
      ((E_A ^ m - 1) ^ c) (Additive.ofMul (Abelianization.of x)) =
        Additive.ofMul (Abelianization.of (iterComm (ψ ^ m) c x)) := by
    intro m c
    induction c with
    | zero => intro x; rfl
    | succ c ihc =>
        intro x
        rw [pow_succ', Module.End.mul_apply, ihc]
        simp only [iterComm, map_mul, map_inv, ofMul_mul, ofMul_inv, LinearMap.sub_apply,
          Module.End.one_apply, hEA_pow]
        exact sub_eq_add_neg _ _
  -- On F, (E_F ^ r₁ - 1) ^ d = 0 from hr₁_unip
  have hEF_r1 : (E_F ^ r₁ - 1) ^ d = 0 := by
    -- Relate (φ_mat ^ r₁) to E_F ^ r₁ via eF
    have hiter_EF : ∀ (c : ℕ) (v : F),
        Multiplicative.ofAdd (eF (((E_F ^ r₁ - 1) ^ c) v)) =
          iterComm (φ_mat ^ r₁) c (Multiplicative.ofAdd (eF v)) := by
      intro c; induction c with
      | zero => intro v; rfl
      | succ c ihc =>
          intro v
          rw [pow_succ', Module.End.mul_apply]
          simp only [iterComm, ← ihc]
          have hpow_EF : ∀ (m : ℕ) (w : F),
              Multiplicative.ofAdd (eF ((E_F ^ m) w)) = (φ_mat ^ m) (Multiplicative.ofAdd (eF w)) := by
            intro m; induction m with
            | zero => intro w; rfl
            | succ m ihm =>
                intro w
                rw [pow_succ', pow_succ', Module.End.mul_apply]
                change Multiplicative.ofAdd (eF (ψ_F ((E_F ^ m) w))) =
                  φ_mat ((φ_mat ^ m) (Multiplicative.ofAdd (eF w)))
                rw [← ihm]
                simp [φ_mat, φ_lin]
          rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← hpow_EF r₁]
          rfl
    apply LinearMap.ext
    intro v
    apply eF.injective
    apply Multiplicative.ofAdd.injective
    rw [hiter_EF d v, hr₁_unip, LinearMap.zero_apply, map_zero]; rfl
  -- Therefore (E_F ^ (r₁ * r₂) - 1) ^ d = 0!
  have hEF_r : (E_F ^ r - 1) ^ d = 0 := by
    have hcomm : Commute (E_F ^ r₁ - 1) (∑ i ∈ Finset.range r₂, (E_F ^ r₁) ^ i) := by
      refine Commute.sum_right _ _ _ fun i _ => ?_
      exact Commute.sub_left (Commute.pow_self (E_F ^ r₁) i).symm (Commute.one_left _)
    have hpow_eq : E_F ^ r - 1 = (E_F ^ r₁ - 1) * ∑ i ∈ Finset.range r₂, (E_F ^ r₁) ^ i := by
      rw [hcomm.eq, geom_sum_mul (E_F ^ r₁) r₂, ← pow_mul]
    rw [hpow_eq, hcomm.mul_pow, hEF_r1, zero_mul]
  -- For any a : A, ((E_A ^ r - 1) ^ d) a ∈ T
  have hEA_in_T : ∀ a : A, ((E_A ^ r - 1) ^ d) a ∈ T := by
    intro a
    rw [← Submodule.Quotient.mk_eq_zero]
    have hcomm_mk : ∀ (p : Module.End ℤ A) (q : Module.End ℤ F),
        (∀ x : A, Submodule.Quotient.mk (p x) = q (Submodule.Quotient.mk x)) →
        ∀ (k : ℕ) (x : A), Submodule.Quotient.mk ((p ^ k) x) = (q ^ k) (Submodule.Quotient.mk x) := by
      intro p q hpq k; induction k with
      | zero => intro x; rfl
      | succ k ihk => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hpq, ihk]
    have hstep_mk : ∀ x : A,
        Submodule.Quotient.mk ((E_A ^ r - 1) x) = (E_F ^ r - 1) (Submodule.Quotient.mk x) := by
      intro x
      simp only [LinearMap.sub_apply, Module.End.one_apply, Submodule.Quotient.mk_sub]
      congr 1
      exact hcomm_mk E_A E_F (fun _ => rfl) r x
    rw [hcomm_mk (E_A ^ r - 1) (E_F ^ r - 1) hstep_mk d a, hEF_r, LinearMap.zero_apply]
  -- On T, (E_A ^ r) t = t, so (E_A ^ r - 1) t = 0
  have hEA_T_fix : ∀ t : A, t ∈ T → (E_A ^ r) t = t := by
    intro t ht
    have hpow_T : ∀ m : ℕ, ∀ u : T, ((ψ_T ^ m) u).1 = (E_A ^ m) u.1 := by
      intro m; induction m with
      | zero => intro u; rfl
      | succ m ihm =>
          intro u
          rw [pow_succ', pow_succ', Module.End.mul_apply]
          change ψ_A ((ψ_T ^ m) u).1 = ψ_A ((E_A ^ m) u.1)
          rw [ihm]
    have h1 := hpow_T r ⟨t, ht⟩
    have hψT_r : ψ_T ^ r = 1 := by
      rw [show r = r₂ * r₁ by ring, pow_mul, hψT_pow, one_pow]
    rw [hψT_r] at h1
    exact h1.symm
  refine ⟨r, hr_pos, d + 1, fun x => ?_⟩
  have hzero : Additive.ofMul (Abelianization.of (iterComm (ψ ^ r) (d + 1) x)) = 0 := by
    rw [← hiter_EA r (d + 1) x, pow_succ', Module.End.mul_apply]
    set w := ((E_A ^ r - 1) ^ d) (Additive.ofMul (Abelianization.of x))
    have hw : w ∈ T := hEA_in_T _
    simp only [LinearMap.sub_apply, Module.End.one_apply, hEA_T_fix w hw, sub_self]
  have hab1 : Abelianization.of (iterComm (ψ ^ r) (d + 1) x) = 1 := hzero
  exact (QuotientGroup.eq_one_iff _).mp hab1

/-- Restrict a group automorphism `ψ` to a characteristic subgroup `H`. -/
private def restrictAut {N : Type*} [Group N] (ψ : MulAut N) (H : Subgroup N)
    [H.Characteristic] : MulAut H where
  toFun x := ⟨ψ x.1, by
    have h := (Subgroup.characteristic_iff_map_le.mp ‹H.Characteristic›) ψ
    exact h ⟨x.1, x.2, rfl⟩⟩
  invFun x := ⟨ψ.symm x.1, by
    have h := (Subgroup.characteristic_iff_map_le.mp ‹H.Characteristic›) ψ.symm
    exact h ⟨x.1, x.2, rfl⟩⟩
  left_inv x := Subtype.ext (ψ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (ψ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul ψ x.1 y.1)

private lemma restrictAut_pow_coe {N : Type*} [Group N] (ψ : MulAut N) (H : Subgroup N)
    [H.Characteristic] : ∀ (m : ℕ) (x : H), ((restrictAut ψ H ^ m) x).1 = (ψ ^ m) x.1
  | 0, _ => rfl
  | m + 1, x => by
      rw [pow_succ', pow_succ']
      change ψ ((restrictAut ψ H ^ m) x).1 = ψ ((ψ ^ m) x.1)
      rw [restrictAut_pow_coe ψ H m x]

private lemma restrictAut_zpow_coe {N : Type*} [Group N] (ψ : MulAut N) (H : Subgroup N)
    [H.Characteristic] (k : ℤ) (x : H) : ((restrictAut ψ H ^ k) x).1 = (ψ ^ k) x.1 := by
  have hinv : ∀ (m : ℕ) (y : H), (((restrictAut ψ H ^ m)⁻¹) y).1 = ((ψ ^ m)⁻¹) y.1 := by
    intro m y
    apply (ψ ^ m).injective
    rw [← restrictAut_pow_coe ψ H m, MulAut.apply_inv_self, MulAut.apply_inv_self]
  cases k with
  | ofNat n => simpa using restrictAut_pow_coe ψ H n x
  | negSucc n => rw [zpow_negSucc, zpow_negSucc]; exact hinv (n + 1) x

/-- Embed `H ⋊[ψ_H ^ r] ℤ` into `N ⋊[ψ] ℤ` via `(h, k) ↦ (h.1, r * k)`. -/
private def semidirectSubgroupEmb {N : Type*} [Group N] (ψ : MulAut N)
    (H : Subgroup N) [H.Characteristic] (r : ℕ) :
    (H ⋊[zAction (restrictAut ψ H ^ r)] Multiplicative ℤ) →* (N ⋊[zAction ψ] Multiplicative ℤ) where
  toFun g := ⟨g.left.1, Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd g.right)⟩
  map_one' := by ext <;> simp
  map_mul' g₁ g₂ := by
    apply SemidirectProduct.ext
    · have hpow : ∀ (k : ℤ) (x : H), (((restrictAut ψ H ^ r) ^ k) x : N) = (ψ ^ ((r : ℤ) * k)) x.1 := by
        intro k x
        rw [← zpow_natCast (restrictAut ψ H) r, ← zpow_mul, restrictAut_zpow_coe]
      change ((g₁ * g₂).left : N) =
        ((⟨g₁.left.1, Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd g₁.right)⟩ :
          N ⋊[zAction ψ] Multiplicative ℤ) *
         ⟨g₂.left.1, Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd g₂.right)⟩).left
      rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, Subgroup.coe_mul]
      simp only [zAction, zpowersHom_apply, toAdd_ofAdd, hpow]
    · change Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd (g₁ * g₂).right) =
        Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd g₁.right) *
        Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd g₂.right)
      simp only [SemidirectProduct.mul_right, toAdd_mul, mul_add, ofAdd_add]

private lemma semidirectSubgroupEmb_injective {N : Type*} [Group N] (ψ : MulAut N)
    (H : Subgroup N) [H.Characteristic] {r : ℕ} (hr : 0 < r) :
    Function.Injective (semidirectSubgroupEmb ψ H r) := by
  rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
  have hleft : h₁ = h₂ := Subtype.ext (congrArg SemidirectProduct.left heq)
  have hright_raw : (r : ℤ) * Multiplicative.toAdd k₁ = (r : ℤ) * Multiplicative.toAdd k₂ :=
    Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right heq)
  have hr_ne : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hright : k₁ = k₂ := Multiplicative.toAdd.injective (mul_left_cancel₀ hr_ne hright_raw)
  ext
  · exact congrArg Subtype.val hleft
  · exact hright

private lemma semidirectSubgroupEmb_finiteIndex {N : Type*} [Group N] (ψ : MulAut N)
    (H : Subgroup N) [H.Characteristic] [H.FiniteIndex] {r : ℕ} (hr : 0 < r) :
    (semidirectSubgroupEmb ψ H r).range.FiniteIndex := by
  classical
  let P := N ⋊[zAction ψ] Multiplicative ℤ
  let R : Subgroup P := (semidirectSubgroupEmb ψ H r).range
  have : Finite (N ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let f : (N ⧸ H) × Fin r → P ⧸ R := fun p =>
    QuotientGroup.mk ⟨Quotient.out p.1, Multiplicative.ofAdd (p.2.val : ℤ)⟩
  have hf_surj : Function.Surjective f := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨⟨x, k⟩, rfl⟩
    let c : N ⧸ H := QuotientGroup.mk x
    let t : N := Quotient.out c
    have ht_eq : (QuotientGroup.mk t : N ⧸ H) = QuotientGroup.mk x := Quotient.out_eq c
    have htx : t⁻¹ * x ∈ H := QuotientGroup.eq.mp ht_eq
    let kZ : ℤ := Multiplicative.toAdd k
    have hrZ : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr hr
    let qZ : ℤ := kZ / (r : ℤ)
    let mZ : ℤ := kZ % (r : ℤ)
    have hm0 : 0 ≤ mZ := Int.emod_nonneg kZ hrZ.ne'
    have hmlt : mZ < (r : ℤ) := Int.emod_lt_of_pos kZ hrZ
    let m : Fin r := ⟨mZ.toNat, by omega⟩
    have hm_val : (m.val : ℤ) = mZ := Int.toNat_of_nonneg hm0
    let h' : H := (restrictAut ψ H ^ (-mZ)) ⟨t⁻¹ * x, htx⟩
    refine ⟨(c, m), ?_⟩
    change (QuotientGroup.mk ⟨t, Multiplicative.ofAdd (m.val : ℤ)⟩ : P ⧸ R) = QuotientGroup.mk ⟨x, k⟩
    rw [QuotientGroup.eq]
    refine ⟨⟨h', Multiplicative.ofAdd qZ⟩, ?_⟩
    apply SemidirectProduct.ext
    · change (h' : N) = ((⟨t, Multiplicative.ofAdd (m.val : ℤ)⟩ : P)⁻¹ * (⟨x, k⟩ : P)).left
      rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right]
      simp only [zAction, zpowersHom_apply, h', restrictAut_zpow_coe, hm_val, toAdd_inv, toAdd_ofAdd]
      rw [← map_mul]
    · change Multiplicative.ofAdd ((r : ℤ) * qZ) =
        ((⟨t, Multiplicative.ofAdd (m.val : ℤ)⟩ : P)⁻¹ * (⟨x, k⟩ : P)).right
      simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hm_val]
      have hdiv : (r : ℤ) * qZ + mZ = kZ := Int.mul_ediv_add_emod kZ (r : ℤ)
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv, kZ]
      omega
  have : Finite (P ⧸ R) := Finite.of_surjective f hf_surj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Main 3-way induction on poly-`ℤ` groups of Hirsch length `n + 1`:
1. Every subgroup is finitely generated.
2. Wolf's theorem: polynomial growth ↔ virtually nilpotent.
3. Virtually nilpotent ↔ every gluing automorphism `φ i` is quasi-unipotent. -/
private lemma polyZ_induction :
    ∀ (n : ℕ) (G : Fin (n + 1) → Type) [∀ i, Group (G i)]
      (e0 : G 0 ≃* Multiplicative ℤ)
      (φ : ∀ i : Fin n, MulAut (G i.castSucc))
      (step : ∀ i : Fin n, G i.succ ≃* (G i.castSucc ⋊[zAction (φ i)] Multiplicative ℤ)),
      (∀ K : Subgroup (G (Fin.last n)), Group.FG K) ∧
      (HasPolynomialGrowth (G (Fin.last n)) ↔
        ∃ H : Subgroup (G (Fin.last n)), H.FiniteIndex ∧ Group.IsNilpotent H) ∧
      ((∃ H : Subgroup (G (Fin.last n)), H.FiniteIndex ∧ Group.IsNilpotent H) ↔
        ∀ i : Fin n, IsQuasiUnipotent (φ i)) := by
  intro n
  induction n with
  | zero =>
      intro G _ e0 φ step
      have hfg0 : ∀ K : Subgroup (G 0), Group.FG K := by
        intro K
        let K' : Subgroup (Multiplicative ℤ) := K.map e0.toMonoidHom
        have : IsCyclic K' := inferInstance
        have : Group.FG K' := by
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K')
          exact Group.fg_iff.mpr ⟨{g}, eq_top_iff.mpr fun x _ => by
            simpa [Subgroup.zpowers_eq_closure] using hg x, Set.finite_singleton g⟩
        let eK : K ≃* K' := K.equivMapOfInjective e0.toMonoidHom e0.injective
        exact Group.fg_of_surjective (f := eK.symm.toMonoidHom) eK.symm.surjective
      have hpoly0 : HasPolynomialGrowth (G 0) :=
        (hasPolynomialGrowth_iff_mulEquiv e0).mpr hasPolynomialGrowth_z
      have hnilp0 : Group.IsNilpotent (⊤ : Subgroup (G 0)) := by
        rw [Subgroup.nilpotent_iff_lowerCentralSeries]
        refine ⟨1, ?_⟩
        rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_closure, eq_bot_iff, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_bot]
        apply Subtype.ext
        apply e0.injective
        simp [commutatorElement_def, mul_comm]
      have hvn0 : ∃ H : Subgroup (G 0), H.FiniteIndex ∧ Group.IsNilpotent H :=
        ⟨⊤, inferInstance, hnilp0⟩
      refine ⟨hfg0, ⟨fun _ => hvn0, fun _ => hpoly0⟩, ⟨fun _ i => Fin.elim0 i, fun _ => hvn0⟩⟩
  | succ n ih =>
      intro G _ e0 φ step
      let G' : Fin (n + 1) → Type := fun i => G i.castSucc
      let φ' : ∀ i : Fin n, MulAut (G' i.castSucc) := fun i => φ i.castSucc
      let step' : ∀ i : Fin n, G' i.succ ≃* (G' i.castSucc ⋊[zAction (φ' i)] Multiplicative ℤ) :=
        fun i => step i.castSucc
      obtain ⟨hN_fg, hN_wolf, hN_qu⟩ := ih G' e0 φ' step'
      set N := G (Fin.last n).castSucc
      set ψ : MulAut N := φ (Fin.last n)
      set P := N ⋊[zAction ψ] Multiplicative ℤ
      set e_last : G (Fin.last (n + 1)) ≃* P := step (Fin.last n)
      have hP_fg : ∀ K : Subgroup P, Group.FG K := subgroup_fg_of_semidirect_z ψ hN_fg
      have hG_fg : ∀ K : Subgroup (G (Fin.last (n + 1))), Group.FG K := by
        intro K
        have : Group.FG (K.map e_last.toMonoidHom) := hP_fg _
        let eK : K ≃* K.map e_last.toMonoidHom := K.equivMapOfInjective e_last.toMonoidHom e_last.injective
        exact Group.fg_of_surjective (f := eK.symm.toMonoidHom) eK.symm.surjective
      -- Helper: transport virtual nilpotency across e_last
      have hvn_iff : (∃ H : Subgroup (G (Fin.last (n + 1))), H.FiniteIndex ∧ Group.IsNilpotent H) ↔
          (∃ H : Subgroup P, H.FiniteIndex ∧ Group.IsNilpotent H) := by
        constructor
        · rintro ⟨H, hfi, hnil⟩
          have := hfi; have := hnil
          let H' : Subgroup P := H.map e_last.toMonoidHom
          have hfi' : H'.FiniteIndex := by
            have hidx : H'.index = H.index := Subgroup.index_map_of_bijective e_last.bijective H
            exact ⟨by rw [hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
          let eH : H ≃* H' := H.equivMapOfInjective e_last.toMonoidHom e_last.injective
          have hnil' : Group.IsNilpotent H' := Group.nilpotent_of_surjective eH.toMonoidHom eH.surjective
          exact ⟨H', hfi', hnil'⟩
        · rintro ⟨H, hfi, hnil⟩
          have := hfi; have := hnil
          let H' : Subgroup (G (Fin.last (n + 1))) := H.map e_last.symm.toMonoidHom
          have hfi' : H'.FiniteIndex := by
            have hidx : H'.index = H.index := Subgroup.index_map_of_bijective e_last.symm.bijective H
            exact ⟨by rw [hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
          let eH : H ≃* H' := H.equivMapOfInjective e_last.symm.toMonoidHom e_last.symm.injective
          have hnil' : Group.IsNilpotent H' := Group.nilpotent_of_surjective eH.toMonoidHom eH.surjective
          exact ⟨H', hfi', hnil'⟩
      -- Prove the two equivalences on P!
      have hP_wolf : HasPolynomialGrowth P ↔ ∃ H : Subgroup P, H.FiniteIndex ∧ Group.IsNilpotent H := by
        constructor
        · intro hP_poly
          -- First get HasPolynomialGrowth N
          have hN_poly : HasPolynomialGrowth N := by
            let N_sub : Subgroup P := SemidirectProduct.inl.range
            have : Group.FG N_sub := hP_fg N_sub
            have hsub_poly : HasPolynomialGrowth N_sub := hasPolynomialGrowth_of_fg_subgroup N_sub hP_poly
            let eN : N ≃* N_sub := MulEquiv.ofBijective
              (SemidirectProduct.inl.rangeRestrict)
              ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
               SemidirectProduct.inl.rangeRestrict_surjective⟩
            exact (hasPolynomialGrowth_iff_mulEquiv eN).mpr hsub_poly
          obtain ⟨H₀, hH₀_fi, hH₀_nil⟩ := hN_wolf.mp hN_poly
          have := hH₀_fi; have := hH₀_nil
          have : Group.FG N := by
            have : Group.FG (⊤ : Subgroup N) := hN_fg ⊤
            exact Group.fg_of_surjective (f := (Subgroup.topEquiv (G := N)).toMonoidHom)
              (Subgroup.topEquiv (G := N)).surjective
          obtain ⟨H, hH_le, hH_fi, hH_char⟩ := exists_characteristic_finiteIndex_le H₀
          have := hH_fi; have := hH_char
          have hH_nil : Group.IsNilpotent H := by
            let ι : H →* H₀ := Subgroup.inclusion hH_le
            have hι_inj : Function.Injective ι := Subgroup.inclusion_injective hH_le
            obtain ⟨c, hc⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := H₀)).mp hH₀_nil
            rw [Subgroup.nilpotent_iff_lowerCentralSeries]
            refine ⟨c, ?_⟩
            rw [eq_bot_iff]
            intro x hx
            have h1 := map_top_lowerCentralSeries_le ι c ⟨x, hx, rfl⟩
            rw [hc, Subgroup.mem_bot] at h1
            exact hι_inj (by simpa using h1)
          have : Group.FG H := hN_fg H
          -- Restrict to U := H ⋊[restrictAut ψ H] ℤ inside P
          let emb1 : (H ⋊[zAction (restrictAut ψ H)] Multiplicative ℤ) →* P :=
            { toFun := fun g => ⟨g.left.1, g.right⟩
              map_one' := by apply SemidirectProduct.ext <;> rfl
              map_mul' := fun g₁ g₂ => by
                apply SemidirectProduct.ext
                · change ((g₁ * g₂).left : N) = ((⟨g₁.left.1, g₁.right⟩ : P) * (⟨g₂.left.1, g₂.right⟩ : P)).left
                  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, Subgroup.coe_mul]
                  simp only [zAction, zpowersHom_apply, restrictAut_zpow_coe]
                · rfl }
          have hemb1_inj : Function.Injective emb1 := by
            rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
            ext
            · exact congrArg SemidirectProduct.left heq
            · exact congrArg SemidirectProduct.right heq
          have : Group.FG emb1.range := hP_fg emb1.range
          have hU_poly : HasPolynomialGrowth (H ⋊[zAction (restrictAut ψ H)] Multiplicative ℤ) := by
            have hsub := hasPolynomialGrowth_of_fg_subgroup emb1.range hP_poly
            let eU := MulEquiv.ofBijective emb1.rangeRestrict
              ⟨fun a b h => hemb1_inj (congrArg Subtype.val h), emb1.rangeRestrict_surjective⟩
            exact (hasPolynomialGrowth_iff_mulEquiv eU).mpr hsub
          obtain ⟨r, hr_pos, c, hc⟩ := exists_unipotent_pow_on_ab (restrictAut ψ H) hU_poly
          have hKr_nil : Group.IsNilpotent (H ⋊[zAction (restrictAut ψ H ^ r)] Multiplicative ℤ) :=
            isNilpotent_semidirect_of_unipotent_ab (restrictAut ψ H ^ r) ⟨c, hc⟩
          let embr := semidirectSubgroupEmb ψ H r
          have hembr_inj : Function.Injective embr := semidirectSubgroupEmb_injective ψ H hr_pos
          have : embr.range.FiniteIndex := semidirectSubgroupEmb_finiteIndex ψ H hr_pos
          let eKr := MulEquiv.ofBijective embr.rangeRestrict
            ⟨fun a b h => hembr_inj (congrArg Subtype.val h), embr.rangeRestrict_surjective⟩
          exact ⟨embr.range, inferInstance, Group.nilpotent_of_surjective eKr.toMonoidHom eKr.surjective⟩
        · rintro ⟨H, hfi, hnil⟩
          have := hfi; have := hnil
          exact hasPolynomialGrowth_of_virtuallyNilpotent hP_fg H
      have hP_qu : (∃ H : Subgroup P, H.FiniteIndex ∧ Group.IsNilpotent H) ↔
          ∀ i : Fin (n + 1), IsQuasiUnipotent (φ i) := by
        constructor
        · rintro ⟨L, hL_fi, hL_nil⟩
          have := hL_fi; have := hL_nil
          -- First restrict L to N to get H₀ = L ∩ N
          let H₀ : Subgroup N := L.comap SemidirectProduct.inl
          have hH₀_fi : H₀.FiniteIndex := by
            have : Finite (P ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
            let f : (N ⧸ H₀) → (P ⧸ L) := fun q =>
              QuotientGroup.mk (SemidirectProduct.inl (Quotient.out q))
            have hf_inj : Function.Injective f := by
              intro a b hab
              have h1 : (SemidirectProduct.inl (Quotient.out a))⁻¹ *
                  SemidirectProduct.inl (Quotient.out b) ∈ L := QuotientGroup.eq.mp hab
              have h2 : (Quotient.out a)⁻¹ * Quotient.out b ∈ H₀ := by
                simpa [H₀, map_inv, map_mul] using h1
              have hq : (QuotientGroup.mk (Quotient.out a) : N ⧸ H₀) = QuotientGroup.mk (Quotient.out b) :=
                QuotientGroup.eq.mpr h2
              simpa [Quotient.out_eq] using hq
            have : Finite (N ⧸ H₀) := Finite.of_injective f hf_inj
            exact Subgroup.finiteIndex_of_finite_quotient
          have hH₀_nil : Group.IsNilpotent H₀ := by
            let ι : H₀ →* L :=
              { toFun := fun x => ⟨SemidirectProduct.inl x.1, x.2⟩
                map_one' := Subtype.ext (map_one SemidirectProduct.inl)
                map_mul' := fun a b => Subtype.ext (map_mul SemidirectProduct.inl a.1 b.1) }
            have hι_inj : Function.Injective ι := fun a b h =>
              Subtype.ext (SemidirectProduct.inl_injective (congrArg Subtype.val h))
            obtain ⟨c, hc⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := L)).mp hL_nil
            rw [Subgroup.nilpotent_iff_lowerCentralSeries]
            refine ⟨c, ?_⟩
            rw [eq_bot_iff]
            intro x hx
            have h1 := map_top_lowerCentralSeries_le ι c ⟨x, hx, rfl⟩
            rw [hc, Subgroup.mem_bot] at h1
            exact hι_inj (by simpa using h1)
          have hprev : ∀ j : Fin n, IsQuasiUnipotent (φ j.castSucc) :=
            hN_qu.mp ⟨H₀, hH₀_fi, hH₀_nil⟩
          -- Now prove IsQuasiUnipotent ψ!
          have hlast_qu : IsQuasiUnipotent ψ := by
            have : Group.FG N := by
              have : Group.FG (⊤ : Subgroup N) := hN_fg ⊤
              exact Group.fg_of_surjective (f := (Subgroup.topEquiv (G := N)).toMonoidHom)
                (Subgroup.topEquiv (G := N)).surjective
            obtain ⟨H, hH_le, hH_fi, hH_char⟩ := exists_characteristic_finiteIndex_le H₀
            have := hH_fi; have := hH_char
            -- Pick r₁ > 0 such that inr (ofAdd r₁) ∈ L
            have : Finite (P ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
            have hr1_ex : ∃ r₁ : ℕ, 0 < r₁ ∧ SemidirectProduct.inr (Multiplicative.ofAdd (r₁ : ℤ)) ∈ L := by
              obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
                (fun k : ℕ => (QuotientGroup.mk (SemidirectProduct.inr (Multiplicative.ofAdd (k : ℤ))) : P ⧸ L))
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · refine ⟨b - a, by omega, ?_⟩
                rw [QuotientGroup.eq] at heq
                have hdiff : ((SemidirectProduct.inr (Multiplicative.ofAdd (a : ℤ)) : P))⁻¹ *
                    SemidirectProduct.inr (Multiplicative.ofAdd (b : ℤ)) =
                    SemidirectProduct.inr (Multiplicative.ofAdd ((b - a : ℕ) : ℤ)) := by
                  rw [← map_inv, ← map_mul]; congr 1
                  apply Multiplicative.toAdd.injective; simp; omega
                rwa [← hdiff]
              · refine ⟨a - b, by omega, ?_⟩
                rw [QuotientGroup.eq] at heq
                have heq' := L.inv_mem heq
                have hdiff : (((SemidirectProduct.inr (Multiplicative.ofAdd (a : ℤ)) : P))⁻¹ *
                    SemidirectProduct.inr (Multiplicative.ofAdd (b : ℤ)))⁻¹ =
                    SemidirectProduct.inr (Multiplicative.ofAdd ((a - b : ℕ) : ℤ)) := by
                  rw [mul_inv_rev, inv_inv, ← map_inv, ← map_mul]; congr 1
                  apply Multiplicative.toAdd.injective; simp; omega
                rwa [← hdiff]
            obtain ⟨r₁, hr₁_pos, hr₁_mem⟩ := hr1_ex
            -- Induced automorphism ψ_Q on the finite group N ⧸ H has finite order s > 0
            have : Finite (N ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
            have hH_pres : ∀ x ∈ H, ψ x ∈ H := fun x hx =>
              (Subgroup.characteristic_iff_map_le.mp hH_char) ψ ⟨x, hx, rfl⟩
            have hH_pres_inv : ∀ x ∈ H, ψ.symm x ∈ H := fun x hx =>
              (Subgroup.characteristic_iff_map_le.mp hH_char) ψ.symm ⟨x, hx, rfl⟩
            let ψ_Q : Equiv.Perm (N ⧸ H) :=
              { toFun := QuotientGroup.map H H ψ.toMonoidHom hH_pres
                invFun := QuotientGroup.map H H ψ.symm.toMonoidHom hH_pres_inv
                left_inv := fun q => by
                  rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
                  change QuotientGroup.mk (ψ.symm (ψ x)) = QuotientGroup.mk x; simp
                right_inv := fun q => by
                  rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
                  change QuotientGroup.mk (ψ (ψ.symm x)) = QuotientGroup.mk x; simp }
            have hs_ord : IsOfFinOrder ψ_Q := isOfFinOrder_of_finite ψ_Q
            let s : ℕ := orderOf ψ_Q
            have hs_pos : 0 < s := hs_ord.orderOf_pos
            have hψQ_pow : ψ_Q ^ s = 1 := pow_orderOf_eq_one ψ_Q
            have hψQ_mk : ∀ (m : ℕ) (x : N),
                (ψ_Q ^ m) (QuotientGroup.mk x) = QuotientGroup.mk ((ψ ^ m) x) := by
              intro m; induction m with
              | zero => intro x; rfl
              | succ m ihm =>
                  intro x; rw [pow_succ', pow_succ']
                  change ψ_Q ((ψ_Q ^ m) (QuotientGroup.mk x)) = QuotientGroup.mk (ψ ((ψ ^ m) x))
                  rw [ihm]; rfl
            let r : ℕ := r₁ * s
            have hr_pos : 0 < r := Nat.mul_pos hr₁_pos hs_pos
            -- t_r = inr (ofAdd r) ∈ L!
            have htr_mem : SemidirectProduct.inr (Multiplicative.ofAdd (r : ℤ)) ∈ L := by
              have heq : (SemidirectProduct.inr (Multiplicative.ofAdd (r : ℤ)) : P) =
                  (SemidirectProduct.inr (Multiplicative.ofAdd (r₁ : ℤ))) ^ s := by
                rw [← map_pow]; congr 1
                apply Multiplicative.toAdd.injective; simp [r, mul_comm]
              rw [heq]; exact L.pow_mem hr₁_mem s
            let t_L : L := ⟨SemidirectProduct.inr (Multiplicative.ofAdd (r : ℤ)), htr_mem⟩
            obtain ⟨c, hc⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := L)).mp hL_nil
            -- For any h ∈ H, iterComm (ψ ^ r) c h = 1!
            have hH_kill : ∀ h ∈ H, iterComm (ψ ^ r) c h = 1 := by
              have hrec : ∀ (k : ℕ) (h : N) (hh : h ∈ H),
                  ∃ hmem : SemidirectProduct.inl (iterComm (ψ ^ r) k h) ∈ L,
                    (⟨SemidirectProduct.inl (iterComm (ψ ^ r) k h), hmem⟩ : L) ∈
                      (⊤ : Subgroup L).lowerCentralSeries k := by
                intro k
                induction k with
                | zero =>
                    intro h hh
                    refine ⟨hH_le hh, ?_⟩
                    rw [Subgroup.lowerCentralSeries_zero]; trivial
                | succ k ihk =>
                    intro h hh
                    obtain ⟨hmem_k, hmem_lcs⟩ := ihk h hh
                    have hcomm_eq : (SemidirectProduct.inl (iterComm (ψ ^ r) (k + 1) h) : P) =
                        ⁅t_L.1, SemidirectProduct.inl (iterComm (ψ ^ r) k h)⁆ := by
                      apply SemidirectProduct.ext
                      · change (ψ ^ r) (iterComm (ψ ^ r) k h) * (iterComm (ψ ^ r) k h)⁻¹ =
                          ((⟨1, Multiplicative.ofAdd (r : ℤ)⟩ : P) * ⟨iterComm (ψ ^ r) k h, 1⟩ *
                            (⟨1, Multiplicative.ofAdd (r : ℤ)⟩ : P)⁻¹ * (⟨iterComm (ψ ^ r) k h, 1⟩ : P)⁻¹).left
                        simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
                          SemidirectProduct.mul_right, SemidirectProduct.inv_right]
                        simp only [one_mul, mul_one, inv_one, map_one, MulAut.one_apply, zAction,
                          zpowersHom_apply, toAdd_ofAdd, zpow_natCast, mul_inv_cancel, zpow_zero]
                      · have hinl_r : ∀ y : N, (SemidirectProduct.inl y : P).right = 1 := fun _ => rfl
                        have hcomm_r : ∀ a b : P, (⁅a, b⁆).right = 1 := fun a b => by
                          change SemidirectProduct.rightHom ⁅a, b⁆ = 1
                          simp only [commutatorElement_def, map_mul, map_inv]
                          rw [mul_comm (SemidirectProduct.rightHom a), mul_inv_cancel_right, mul_inv_cancel]
                        rw [hinl_r, hcomm_r]
                    have hmem_L : SemidirectProduct.inl (iterComm (ψ ^ r) (k + 1) h) ∈ L := by
                      rw [hcomm_eq]
                      exact L.mul_mem (L.mul_mem (L.mul_mem htr_mem hmem_k) (L.inv_mem htr_mem))
                        (L.inv_mem hmem_k)
                    refine ⟨hmem_L, ?_⟩
                    have hcomm_L : (⟨SemidirectProduct.inl (iterComm (ψ ^ r) (k + 1) h), hmem_L⟩ : L) =
                        ⁅t_L, ⟨SemidirectProduct.inl (iterComm (ψ ^ r) k h), hmem_k⟩⁆ :=
                      Subtype.ext hcomm_eq
                    rw [hcomm_L, Subgroup.lowerCentralSeries_succ]
                    have h1 : ⁅(⟨SemidirectProduct.inl (iterComm (ψ ^ r) k h), hmem_k⟩ : L), t_L⁆ ∈
                        ⁅(⊤ : Subgroup L).lowerCentralSeries k, (⊤ : Subgroup L)⁆ :=
                      Subgroup.commutator_mem_commutator hmem_lcs (Subgroup.mem_top t_L)
                    have hinv : ⁅t_L, (⟨SemidirectProduct.inl (iterComm (ψ ^ r) k h), hmem_k⟩ : L)⁆ =
                        ⁅(⟨SemidirectProduct.inl (iterComm (ψ ^ r) k h), hmem_k⟩ : L), t_L⁆⁻¹ := by
                      simp [commutatorElement_def]; group
                    rw [hinv]; exact Subgroup.inv_mem _ h1
              intro h hh
              obtain ⟨hmem, hlcs⟩ := hrec c h hh
              rw [hc, Subgroup.mem_bot] at hlcs
              exact SemidirectProduct.inl_injective (congrArg Subtype.val hlcs)
            -- For ANY x : N, (ψ ^ r) x * x⁻¹ ∈ H, so iterComm (ψ ^ r) (c + 1) x = 1!
            refine ⟨r, hr_pos, c + 1, fun x => ?_⟩
            rw [iterComm_succ_shift]
            apply hH_kill
            have hmk : (QuotientGroup.mk ((ψ ^ r) x) : N ⧸ H) = QuotientGroup.mk x := by
              rw [← hψQ_mk r x, show r = s * r₁ by ring, pow_mul, hψQ_pow, one_pow]; rfl
            have hmemH : ((ψ ^ r) x)⁻¹ * x ∈ H := QuotientGroup.eq.mp hmk
            have hconj := (inferInstance : H.Normal).conj_mem _ (H.inv_mem hmemH) ((ψ ^ r) x)
            have heq : (ψ ^ r) x * x⁻¹ = (ψ ^ r) x * (((ψ ^ r) x)⁻¹ * x)⁻¹ * ((ψ ^ r) x)⁻¹ := by group
            rwa [heq]
          intro i
          refine Fin.lastCases hlast_qu hprev i
        · intro hqu
          have hprev : ∀ j : Fin n, IsQuasiUnipotent (φ' j) := fun j => hqu j.castSucc
          obtain ⟨H₀, hH₀_fi, hH₀_nil⟩ := hN_qu.mpr hprev
          have := hH₀_fi; have := hH₀_nil
          have : Group.FG N := by
            have : Group.FG (⊤ : Subgroup N) := hN_fg ⊤
            exact Group.fg_of_surjective (f := (Subgroup.topEquiv (G := N)).toMonoidHom)
              (Subgroup.topEquiv (G := N)).surjective
          obtain ⟨H, hH_le, hH_fi, hH_char⟩ := exists_characteristic_finiteIndex_le H₀
          have := hH_fi; have := hH_char
          have hH_nil : Group.IsNilpotent H := by
            let ι : H →* H₀ := Subgroup.inclusion hH_le
            have hι_inj : Function.Injective ι := Subgroup.inclusion_injective hH_le
            obtain ⟨c, hc⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := H₀)).mp hH₀_nil
            rw [Subgroup.nilpotent_iff_lowerCentralSeries]
            refine ⟨c, ?_⟩
            rw [eq_bot_iff]
            intro x hx
            have h1 := map_top_lowerCentralSeries_le ι c ⟨x, hx, rfl⟩
            rw [hc, Subgroup.mem_bot] at h1
            exact hι_inj (by simpa using h1)
          obtain ⟨r, hr_pos, c, hc⟩ := hqu (Fin.last n)
          have hH_unip : ∀ x : H, iterComm (restrictAut ψ H ^ r) c x ∈ commutator H := by
            intro x
            have hiter_coe : ∀ (k : ℕ) (y : H), (iterComm (restrictAut ψ H ^ r) k y).1 = iterComm (ψ ^ r) k y.1 := by
              intro k; induction k with
              | zero => intro y; rfl
              | succ k ihk =>
                  intro y
                  simp only [iterComm, Subgroup.coe_mul, Subgroup.coe_inv, restrictAut_pow_coe, ihk]
            have h1 : iterComm (restrictAut ψ H ^ r) c x = 1 :=
              Subtype.ext ((hiter_coe c x).trans (hc x.1))
            rw [h1]; exact Subgroup.one_mem _
          have hKr_nil : Group.IsNilpotent (H ⋊[zAction (restrictAut ψ H ^ r)] Multiplicative ℤ) :=
            isNilpotent_semidirect_of_unipotent_ab (restrictAut ψ H ^ r) ⟨c, hH_unip⟩
          let embr := semidirectSubgroupEmb ψ H r
          have hembr_inj : Function.Injective embr := semidirectSubgroupEmb_injective ψ H hr_pos
          have : embr.range.FiniteIndex := semidirectSubgroupEmb_finiteIndex ψ H hr_pos
          let eKr := MulEquiv.ofBijective embr.rangeRestrict
            ⟨fun a b h => hembr_inj (congrArg Subtype.val h), embr.rangeRestrict_surjective⟩
          exact ⟨embr.range, inferInstance, Group.nilpotent_of_surjective eKr.toMonoidHom eKr.surjective⟩
      refine ⟨hG_fg, ?_, ?_⟩
      · rw [hasPolynomialGrowth_iff_mulEquiv e_last, hP_wolf, ← hvn_iff]
      · rw [hvn_iff, hP_qu]

end OMA.Mo429500Proof

theorem OMA.solution : type_of% @OMA.S_mo_429500.main := by
  intro n G _ e0 φ step
  obtain ⟨_, h1, h2⟩ := OMA.Mo429500Proof.polyZ_induction n G e0 φ step
  exact h1.trans h2

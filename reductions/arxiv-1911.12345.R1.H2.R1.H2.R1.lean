import OMAReductions.R_arxiv_1911_12345_R1_H2_R1

-- Credit: @Deathtr0yer

/-!
# Reduction of `arxiv-1911.12345.R1.H2.R1.H2`

We unconditionally eliminate bipartite graphs, universal vertices, simplicial vertices,
clique cutsets (including disconnected graphs and cut vertices), true twins, and all
graphs on at most 4 vertices from the nonbipartite sufficiency problem over `ZMod 2`.

By strong induction on the number of vertices, any minimal counterexample `G` is a
nonbipartite atom with `|V(G)| >= 5`, `cliqueNum G >= 3`, no universal vertex, no
simplicial vertex (hence every vertex has two non-adjacent neighbors), no clique cutset,
and no true twins, still perfect and free of odd holes, antiholes, and odd stretchers.

We then split such atoms into three cases:
* `H1`: Meyniel atoms (every odd cycle of length >= 5 has at least two distinct chords);
  this class is known to satisfy the conjecture (Ohsugi-Shibata-Tsuchiya, arXiv:1911.12345).
* `H2`: non-Meyniel atoms with `cliqueNum G = 3`.
* `H3`: non-Meyniel atoms with `cliqueNum G >= 4`.
-/

namespace OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1

open OMA.S_arxiv_1911_12345 MvPolynomial

/-! ### Part 1: Monoid-algebra bridge (from `R_arxiv_1911_12345_R1_H2_R1`) -/

section MonoidBridge

noncomputable section

private abbrev Exponents (σ : Type) := σ →₀ ℕ

private def quad {σ : Type} (a b : σ) : Exponents σ :=
  Finsupp.single a 1 + Finsupp.single b 1

private def quadRelation {σ τ : Type} (w : Exponents σ →+ Exponents τ)
    (u v : Exponents σ) : Prop :=
  w u = w v ∧ ∃ a b c d : σ, u = quad a b ∧ v = quad c d

private def quadCongruence {σ τ : Type} (w : Exponents σ →+ Exponents τ) :
    AddCon (Exponents σ) :=
  addConGen (quadRelation w)

private abbrev monoidMap (K : Type) [Field K] {A B : Type} [AddCommMonoid A]
    [AddCommMonoid B] (w : A →+ B) :=
  AddMonoidAlgebra.mapDomainAlgHom K K w

private theorem monoidMap_single (K : Type) [Field K] {A B : Type}
    [AddCommMonoid A] [AddCommMonoid B] (w : A →+ B) (u : A) :
    monoidMap K w (AddMonoidAlgebra.single u 1) = AddMonoidAlgebra.single (w u) 1 :=
  AddMonoidAlgebra.mapDomain_single

private theorem quad_monomial (K : Type) [Field K] {σ : Type} (a b : σ) :
    (monomial (quad a b) 1 : MvPolynomial σ K) = X a * X b := by
  simp [quad, MvPolynomial.X, monomial_mul]

private abbrev toricKernel (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (monoidMap K w).toRingHom

private def quadraticIdeal (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) : Ideal (MvPolynomial σ K) :=
  Ideal.span {p | p ∈ toricKernel K w ∧ ∃ a b c d : σ,
    p = X a * X b - X c * X d}

private theorem quad_binomial_iff (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (u v : Exponents σ) :
    (monomial u 1 - monomial v 1 : MvPolynomial σ K) ∈ toricKernel K w ↔ w u = w v := by
  change monoidMap K w
    (AddMonoidAlgebra.single u 1 - AddMonoidAlgebra.single v 1) = 0 ↔ _
  rw [map_sub, monoidMap_single, monoidMap_single, sub_eq_zero]
  exact (AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : K) ≠ 0)).eq_iff

private theorem quad_span_le_quotient_ker (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) :
    quadraticIdeal K w ≤ RingHom.ker (monoidMap K (quadCongruence w).mk').toRingHom := by
  apply Ideal.span_le.mpr
  rintro p ⟨hp, a, b, c, d, rfl⟩
  rw [← quad_monomial K a b, ← quad_monomial K c d] at hp ⊢
  have hrel : quadCongruence w (quad a b) (quad c d) :=
    AddConGen.Rel.of _ _ ⟨(quad_binomial_iff K w _ _).mp hp, a, b, c, d, rfl, rfl⟩
  have hq : (quadCongruence w).mk' (quad a b) = (quadCongruence w).mk' (quad c d) :=
    (AddCon.eq _).mpr hrel
  change monoidMap K (quadCongruence w).mk'
    (AddMonoidAlgebra.single (quad a b) 1 - AddMonoidAlgebra.single (quad c d) 1) = 0
  rw [map_sub, monoidMap_single, monoidMap_single, hq, sub_self]

private theorem all_equal_weights_related (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (h : toricKernel K w = quadraticIdeal K w) :
    AddCon.ker w ≤ quadCongruence w := by
  intro u v huv
  have hp := (quad_binomial_iff K w u v).mpr huv
  rw [h] at hp
  have hq := quad_span_le_quotient_ker K w hp
  change monoidMap K (quadCongruence w).mk'
    (AddMonoidAlgebra.single u 1 - AddMonoidAlgebra.single v 1) = 0 at hq
  rw [map_sub, monoidMap_single, monoidMap_single, sub_eq_zero] at hq
  exact (AddCon.eq _).mp
    (AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : K) ≠ 0) hq)

private theorem weights_related_imp_generate (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (h : AddCon.ker w ≤ quadCongruence w) :
    toricKernel K w = quadraticIdeal K w := by
  let I := quadraticIdeal K w
  let q : MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⧸ I := Ideal.Quotient.mkₐ K I
  let m : Exponents σ →+ Additive (MvPolynomial σ K ⧸ I) :=
    ((q : MvPolynomial σ K →* MvPolynomial σ K ⧸ I).comp
      (MvPolynomial.monomialOneHom K σ)).toAdditiveRight
  have hm : quadCongruence w ≤ AddCon.ker m := by
    apply AddCon.addConGen_le.mpr
    rintro _ _ ⟨he, a, b, c, d, rfl, rfl⟩
    change q (monomial (quad a b) 1) = q (monomial (quad c d) 1)
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    exact ⟨(quad_binomial_iff K w _ _).mpr he, a, b, c, d,
      by rw [quad_monomial K, quad_monomial K]⟩
  let c := AddCon.ker w
  let μ := c.lift m (h.trans hm)
  let μₐ := AddMonoidAlgebra.lift K (MvPolynomial σ K ⧸ I) c.Quotient
    μ.toMultiplicativeLeft
  have hcomp : μₐ.comp (monoidMap K c.mk') = q := by
    apply MvPolynomial.algHom_ext
    intro a
    change μₐ (monoidMap K c.mk' (AddMonoidAlgebra.single (Finsupp.single a 1) 1)) = q (X a)
    rw [monoidMap_single]
    simp only [μₐ, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  let w' := c.lift w le_rfl
  have hwinj : Function.Injective w' := by
    intro u v huv
    obtain ⟨a, rfl⟩ := c.mk'_surjective u
    obtain ⟨b, rfl⟩ := c.mk'_surjective v
    exact (AddCon.eq _).mpr huv
  have hwcomp : (monoidMap K w').comp (monoidMap K c.mk') = monoidMap K w := by
    rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
    rfl
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hp => hp.1)
  intro p hp
  have he : monoidMap K w p = 0 := hp
  have hz : monoidMap K c.mk' p = 0 := by
    apply AddMonoidAlgebra.mapDomain_injective hwinj (R := K)
    change (monoidMap K w') ((monoidMap K c.mk') p) = (monoidMap K w') 0
    rw [← AlgHom.comp_apply, hwcomp, he, map_zero]
  have hq : q p = 0 := by
    rw [← hcomp, AlgHom.comp_apply, hz, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

private def stableWeight {V : Type} (G : SimpleGraph V) (s : StableSet G) :
    Exponents (Option V) :=
  Finsupp.single none 1 + ∑ v ∈ s.1, Finsupp.single (some v) 1

private def stableWeightMap {V : Type} (G : SimpleGraph V) :
    Exponents (StableSet G) →+ Exponents (Option V) :=
  Finsupp.liftAddHom fun s =>
    { toFun := fun n => n • stableWeight G s
      map_zero' := zero_nsmul _
      map_add' := fun m n => add_nsmul (stableWeight G s) m n }

private theorem stable_toricMap (K : Type) [Field K] {V : Type} (G : SimpleGraph V) :
    toricMap K G = monoidMap K (stableWeightMap G) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [toricMap, aeval_X]
  change X none * ∏ v ∈ s.1, X (some v) =
    monoidMap K (stableWeightMap G) (AddMonoidAlgebra.single (Finsupp.single s 1) 1)
  rw [monoidMap_single]
  have hw : stableWeightMap G (Finsupp.single s 1) = stableWeight G s := by
    simp [stableWeightMap]
  rw [hw]
  change X none * ∏ v ∈ s.1, X (some v) = monomial (stableWeight G s) 1
  have hprod (t : Finset V) :
      (∏ v ∈ t, X (some v) : MvPolynomial (Option V) K) =
        monomial (∑ v ∈ t, Finsupp.single (some v) 1) 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih]
      simp [MvPolynomial.X, monomial_mul]
  rw [hprod]
  simp [stableWeight, MvPolynomial.X, monomial_mul]

end

end MonoidBridge

/-! ### Part 2: Bipartite base case (Hibi straightening, from merged #324801) -/

section Lattice

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable (c : G.Coloring (Fin 2))

private def partA : Finset V := Finset.univ.filter (fun v => c v = 0)
private def partB : Finset V := Finset.univ.filter (fun v => c v = 1)

private lemma mem_partA (v : V) : v ∈ partA c ↔ c v = 0 := by simp [partA]
private lemma mem_partB (v : V) : v ∈ partB c ↔ c v = 1 := by simp [partB]

private lemma mem_partA_or_partB (v : V) : v ∈ partA c ∨ v ∈ partB c := by
  have hlt : (c v).val < 2 := (c v).isLt
  by_cases h0 : (c v).val = 0
  · left; rw [mem_partA]; exact Fin.ext h0
  · right; rw [mem_partB]; exact Fin.ext (by omega)

private lemma not_mem_partB_of_mem_partA {v : V} (hv : v ∈ partA c) : v ∉ partB c := by
  rw [mem_partA] at hv; rw [mem_partB, hv]; decide

private lemma not_mem_partA_of_mem_partB {v : V} (hv : v ∈ partB c) : v ∉ partA c := by
  rw [mem_partB] at hv; rw [mem_partA, hv]; decide

private lemma adj_diff_part {u v : V} (h : G.Adj u v) :
    (u ∈ partA c ∧ v ∈ partB c) ∨ (u ∈ partB c ∧ v ∈ partA c) := by
  have hne : c u ≠ c v := c.valid h
  rcases mem_partA_or_partB c u with hu | hu <;> rcases mem_partA_or_partB c v with hv | hv
  · exfalso; rw [mem_partA] at hu hv; exact hne (hu.trans hv.symm)
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hu, hv⟩
  · exfalso; rw [mem_partB] at hu hv; exact hne (hu.trans hv.symm)

variable [DecidableEq V]

private def flipFinset (F : Finset V) : Finset V :=
  (F ∩ partA c) ∪ (partB c \ F)

private lemma mem_flipFinset_of_partA (F : Finset V) {v : V} (hv : v ∈ partA c) :
    v ∈ flipFinset c F ↔ v ∈ F := by
  have hnb : v ∉ partB c := not_mem_partB_of_mem_partA c hv
  simp [flipFinset, hv, hnb]

private lemma mem_flipFinset_of_partB (F : Finset V) {v : V} (hv : v ∈ partB c) :
    v ∈ flipFinset c F ↔ v ∉ F := by
  have hna : v ∉ partA c := not_mem_partA_of_mem_partB c hv
  simp [flipFinset, hv, hna]

private lemma flipFinset_invol (F : Finset V) : flipFinset c (flipFinset c F) = F := by
  ext v
  rcases mem_partA_or_partB c v with hv | hv
  · simp [mem_flipFinset_of_partA c _ hv]
  · simp [mem_flipFinset_of_partB c _ hv]

private def flipS (S : StableSet G) : Finset V := flipFinset c S.1

private lemma flipS_injective : Function.Injective (flipS c : StableSet G → Finset V) := by
  intro S T h
  apply Subtype.ext
  have := congrArg (flipFinset c) h
  simpa [flipS, flipFinset_invol] using this

private lemma join_isIndep (S T : StableSet G) :
    G.IsIndepSet (flipFinset c (flipS c S ∪ flipS c T) : Set V) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe] at hu hv
  have check : ∀ x y : V, x ∈ flipFinset c (flipS c S ∪ flipS c T) →
      y ∈ flipFinset c (flipS c S ∪ flipS c T) → x ∈ partA c → y ∈ partB c → G.Adj x y → False := by
    intro x y hx hy hxA hyB hxy
    rw [mem_flipFinset_of_partA c _ hxA, Finset.mem_union] at hx
    rw [mem_flipFinset_of_partB c _ hyB, Finset.mem_union, not_or] at hy
    have hyS : y ∈ S.1 := by
      have h1 := hy.1; rw [flipS, mem_flipFinset_of_partB c _ hyB] at h1; exact not_not.mp h1
    have hyT : y ∈ T.1 := by
      have h2 := hy.2; rw [flipS, mem_flipFinset_of_partB c _ hyB] at h2; exact not_not.mp h2
    rcases hx with hxS | hxT
    · rw [flipS, mem_flipFinset_of_partA c _ hxA] at hxS
      exact S.2 hxS hyS (G.ne_of_adj hxy) hxy
    · rw [flipS, mem_flipFinset_of_partA c _ hxA] at hxT
      exact T.2 hxT hyT (G.ne_of_adj hxy) hxy
  rcases adj_diff_part c hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · exact check u v hu hv huA hvB hadj
  · exact check v u hv hu hvA huB hadj.symm

private lemma meet_isIndep (S T : StableSet G) :
    G.IsIndepSet (flipFinset c (flipS c S ∩ flipS c T) : Set V) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe] at hu hv
  have check : ∀ x y : V, x ∈ flipFinset c (flipS c S ∩ flipS c T) →
      y ∈ flipFinset c (flipS c S ∩ flipS c T) → x ∈ partA c → y ∈ partB c → G.Adj x y → False := by
    intro x y hx hy hxA hyB hxy
    rw [mem_flipFinset_of_partA c _ hxA, Finset.mem_inter] at hx
    rw [mem_flipFinset_of_partB c _ hyB, Finset.mem_inter, not_and_or] at hy
    rcases hx with ⟨hx1, hx2⟩
    have hxS : x ∈ S.1 := by rwa [flipS, mem_flipFinset_of_partA c _ hxA] at hx1
    have hxT : x ∈ T.1 := by rwa [flipS, mem_flipFinset_of_partA c _ hxA] at hx2
    rcases hy with hyS | hyT
    · rw [flipS, mem_flipFinset_of_partB c _ hyB] at hyS
      exact S.2 hxS (not_not.mp hyS) (G.ne_of_adj hxy) hxy
    · rw [flipS, mem_flipFinset_of_partB c _ hyB] at hyT
      exact T.2 hxT (not_not.mp hyT) (G.ne_of_adj hxy) hxy
  rcases adj_diff_part c hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · exact check u v hu hv huA hvB hadj
  · exact check v u hv hu hvA huB hadj.symm

private def joinS (S T : StableSet G) : StableSet G :=
  ⟨flipFinset c (flipS c S ∪ flipS c T), join_isIndep c S T⟩

private def meetS (S T : StableSet G) : StableSet G :=
  ⟨flipFinset c (flipS c S ∩ flipS c T), meet_isIndep c S T⟩

private lemma flipS_joinS (S T : StableSet G) :
    flipS c (joinS c S T) = flipS c S ∪ flipS c T :=
  flipFinset_invol c _

private lemma flipS_meetS (S T : StableSet G) :
    flipS c (meetS c S T) = flipS c S ∩ flipS c T :=
  flipFinset_invol c _

private lemma indicator_join_meet (S T : StableSet G) (v : V) :
    (if v ∈ S.1 then (1 : ℕ) else 0) + (if v ∈ T.1 then 1 else 0) =
      (if v ∈ (joinS c S T).1 then 1 else 0) + (if v ∈ (meetS c S T).1 then 1 else 0) := by
  rcases mem_partA_or_partB c v with hv | hv
  · have hJ : v ∈ (joinS c S T).1 ↔ v ∈ S.1 ∨ v ∈ T.1 := by
      simp only [joinS, mem_flipFinset_of_partA c _ hv, Finset.mem_union, flipS]
    have hM : v ∈ (meetS c S T).1 ↔ v ∈ S.1 ∧ v ∈ T.1 := by
      simp only [meetS, mem_flipFinset_of_partA c _ hv, Finset.mem_inter, flipS]
    by_cases hS : v ∈ S.1 <;> by_cases hT : v ∈ T.1 <;> simp [hJ, hM, hS, hT]
  · have hJ : v ∈ (joinS c S T).1 ↔ v ∈ S.1 ∧ v ∈ T.1 := by
      simp only [joinS, mem_flipFinset_of_partB c _ hv, Finset.mem_union, not_or, flipS, not_not]
    have hM : v ∈ (meetS c S T).1 ↔ v ∈ S.1 ∨ v ∈ T.1 := by
      simp only [meetS, mem_flipFinset_of_partB c _ hv, Finset.mem_inter, not_and_or, flipS, not_not]
    by_cases hS : v ∈ S.1 <;> by_cases hT : v ∈ T.1 <;> simp [hJ, hM, hS, hT]

end Lattice

section Toric

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private noncomputable def weight (m : Multiset (StableSet G)) : Option V →₀ ℕ :=
  Finsupp.single none m.card +
    ∑ v : V, Finsupp.single (some v) (m.filter fun S => v ∈ S.1).card

private lemma weight_zero : weight (0 : Multiset (StableSet G)) = 0 := by
  ext x; simp [weight]

private lemma weight_none (m : Multiset (StableSet G)) : weight m none = m.card := by
  simp only [weight, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.finsetSum_apply]
  have hz : ∀ v ∈ (Finset.univ : Finset V),
      (Finsupp.single (some v) (m.filter fun S => v ∈ S.1).card) (none : Option V) = 0 :=
    fun v _ => Finsupp.single_eq_of_ne (Option.some_ne_none v).symm
  rw [Finset.sum_eq_zero hz, add_zero]

private lemma weight_some (m : Multiset (StableSet G)) (v : V) :
    weight m (some v) = (m.filter fun S => v ∈ S.1).card := by
  simp only [weight, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_of_ne (Option.some_ne_none v), zero_add, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hne; exact Finsupp.single_eq_of_ne (by simpa using hne.symm)
  · intro hv; exact absurd (Finset.mem_univ v) hv

private lemma weight_cons (S : StableSet G) (m : Multiset (StableSet G)) :
    weight (S ::ₘ m) =
      Finsupp.single none 1 + (∑ v ∈ S.1, Finsupp.single (some v) 1) + weight m := by
  ext x
  cases x with
  | none =>
    simp only [Finsupp.coe_add, Pi.add_apply, weight_none, Finsupp.single_eq_same,
      Finsupp.finsetSum_apply, Multiset.card_cons]
    have hz : ∀ v ∈ S.1, (Finsupp.single (some v) (1 : ℕ)) (none : Option V) = 0 :=
      fun v _ => Finsupp.single_eq_of_ne (Option.some_ne_none v).symm
    rw [Finset.sum_eq_zero hz]
    omega
  | some v =>
    have hsum1 : (∑ w ∈ S.1, (Finsupp.single (some w) (1 : ℕ)) (some v)) =
        if v ∈ S.1 then 1 else 0 := by
      by_cases hv : v ∈ S.1
      · rw [Finset.sum_eq_single v
          (fun w _ hne => Finsupp.single_eq_of_ne (by simpa using hne.symm))
          (fun h => absurd hv h)]
        simp [hv]
      · rw [Finset.sum_eq_zero (fun w hw => Finsupp.single_eq_of_ne
          (by intro heq; exact hv (Option.some.inj heq ▸ hw)))]
        simp [hv]
    simp only [Finsupp.coe_add, Pi.add_apply, weight_some,
      Finsupp.single_eq_of_ne (Option.some_ne_none v), zero_add, Finsupp.finsetSum_apply,
      hsum1, Multiset.filter_cons]
    by_cases hv : v ∈ S.1
    · simp only [hv, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
    · simp only [hv, ↓reduceIte, zero_add]

private lemma weight_add (m₁ m₂ : Multiset (StableSet G)) :
    weight (m₁ + m₂) = weight m₁ + weight m₂ := by
  ext x
  cases x with
  | none => simp [weight_none]
  | some v => simp [weight_some, Multiset.filter_add]

private lemma weight_pair_some (S T : StableSet G) (v : V) :
    weight (S ::ₘ T ::ₘ 0) (some v) =
      (if v ∈ S.1 then 1 else 0) + (if v ∈ T.1 then 1 else 0) := by
  simp only [weight_some, Multiset.filter_cons, Multiset.filter_zero]
  by_cases hS : v ∈ S.1 <;> by_cases hT : v ∈ T.1 <;> simp [hS, hT]

private noncomputable def mon (m : Multiset (StableSet G)) :
    MvPolynomial (StableSet G) (ZMod 2) :=
  (m.map X).prod

omit [Fintype V] [DecidableEq V] in
private lemma mon_zero : mon (0 : Multiset (StableSet G)) = 1 := by simp [mon]

omit [Fintype V] [DecidableEq V] in
private lemma mon_cons (S : StableSet G) (m : Multiset (StableSet G)) :
    mon (S ::ₘ m) = X S * mon m := by simp [mon]

omit [Fintype V] in
private lemma toricMap_X (S : StableSet G) :
    toricMap (ZMod 2) G (X S) =
      monomial (Finsupp.single none 1 + ∑ v ∈ S.1, Finsupp.single (some v) 1) (1 : ZMod 2) := by
  simp only [toricMap, aeval_X]
  have hprod : (∏ v ∈ S.1, (X (some v) : MvPolynomial (Option V) (ZMod 2))) =
      monomial (∑ v ∈ S.1, Finsupp.single (some v) 1) 1 := by
    induction S.1 using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, MvPolynomial.X, monomial_mul, mul_one]
  rw [hprod, MvPolynomial.X, monomial_mul, mul_one]

private lemma toricMap_mon (m : Multiset (StableSet G)) :
    toricMap (ZMod 2) G (mon m) = monomial (weight m) (1 : ZMod 2) := by
  induction m using Multiset.induction_on with
  | empty => simp [mon_zero, weight_zero]
  | cons S m ih =>
    rw [mon_cons, map_mul, toricMap_X, ih, monomial_mul, mul_one, weight_cons]

private noncomputable def toMS (e : StableSet G →₀ ℕ) : Multiset (StableSet G) :=
  e.sum (fun S k => Multiset.replicate k S)

omit [Fintype V] in
private lemma mon_toMS (e : StableSet G →₀ ℕ) :
    mon (toMS e) = monomial e (1 : ZMod 2) := by
  classical
  have hprod : mon (toMS e) = e.prod (fun S k => (X S : MvPolynomial (StableSet G) (ZMod 2)) ^ k) := by
    unfold mon toMS Finsupp.sum Finsupp.prod
    induction e.support using Finset.induction_on with
    | empty => simp
    | @insert S s hS ih =>
      rw [Finset.sum_insert hS, Finset.prod_insert hS, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate, ih]
  rw [hprod, MvPolynomial.monomial_eq, map_one, one_mul]

private lemma quad_mem_toricIdeal (c : G.Coloring (Fin 2)) (S T : StableSet G) :
    (X S * X T - X (joinS c S T) * X (meetS c S T) : MvPolynomial (StableSet G) (ZMod 2)) ∈
      toricIdeal (ZMod 2) G := by
  rw [toricIdeal, RingHom.mem_ker, map_sub]
  have heq1 : (X S * X T : MvPolynomial (StableSet G) (ZMod 2)) = mon (S ::ₘ T ::ₘ 0) := by
    simp [mon]
  have heq2 : (X (joinS c S T) * X (meetS c S T) : MvPolynomial (StableSet G) (ZMod 2)) =
      mon (joinS c S T ::ₘ meetS c S T ::ₘ 0) := by
    simp [mon]
  rw [heq1, heq2, toricMap_mon, toricMap_mon]
  have hw : weight (S ::ₘ T ::ₘ 0) = weight (joinS c S T ::ₘ meetS c S T ::ₘ 0) := by
    ext x
    cases x with
    | none => simp [weight_none]
    | some v =>
      simp only [weight_some, Multiset.filter_cons, Multiset.filter_zero]
      have hi := indicator_join_meet c S T v
      by_cases h1 : v ∈ S.1 <;> by_cases h2 : v ∈ T.1 <;>
        by_cases h3 : v ∈ (joinS c S T).1 <;> by_cases h4 : v ∈ (meetS c S T).1 <;>
        simp_all
  rw [hw, sub_self]

private def IsChain (c : G.Coloring (Fin 2)) (m : Multiset (StableSet G)) : Prop :=
  ∀ S ∈ m, ∀ T ∈ m, flipS c S ⊆ flipS c T ∨ flipS c T ⊆ flipS c S

private def pot (c : G.Coloring (Fin 2)) (m : Multiset (StableSet G)) : ℕ :=
  (m.map fun S => (flipS c S).card ^ 2).sum

private lemma pot_le (c : G.Coloring (Fin 2)) (m : Multiset (StableSet G)) :
    pot c m ≤ m.card * (Fintype.card V) ^ 2 := by
  induction m using Multiset.induction_on with
  | empty => simp [pot]
  | cons S m ih =>
    simp only [pot, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ih ⊢
    have hle : (flipS c S).card ≤ Fintype.card V := Finset.card_le_univ _
    have hsq : (flipS c S).card ^ 2 ≤ (Fintype.card V) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith

private lemma strict_pot_step (c : G.Coloring (Fin 2)) (S T : StableSet G)
    (h1 : ¬ flipS c S ⊆ flipS c T) (h2 : ¬ flipS c T ⊆ flipS c S) :
    (flipS c S).card ^ 2 + (flipS c T).card ^ 2 <
      (flipS c (joinS c S T)).card ^ 2 + (flipS c (meetS c S T)).card ^ 2 := by
  rw [flipS_joinS, flipS_meetS]
  have hsum : (flipS c S ∪ flipS c T).card + (flipS c S ∩ flipS c T).card =
      (flipS c S).card + (flipS c T).card := Finset.card_union_add_card_inter _ _
  have hlt1 : (flipS c S ∩ flipS c T).card < (flipS c S).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_left, fun heq => h1 ?_⟩
    rw [← heq]
    exact Finset.inter_subset_right
  have hlt2 : (flipS c S ∩ flipS c T).card < (flipS c T).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_right, fun heq => h2 ?_⟩
    rw [← heq]
    exact Finset.inter_subset_left
  zify at hsum hlt1 hlt2 ⊢
  nlinarith

private lemma exists_chain_equiv (c : G.Coloring (Fin 2)) :
    let Q := Ideal.span {f : MvPolynomial (StableSet G) (ZMod 2) |
      f ∈ toricIdeal (ZMod 2) G ∧ ∃ a b d e : StableSet G, f = X a * X b - X d * X e}
    ∀ m : Multiset (StableSet G),
      ∃ m' : Multiset (StableSet G), IsChain c m' ∧ mon m - mon m' ∈ Q := by
  classical
  intro Q m
  have go : ∀ k : ℕ, ∀ m : Multiset (StableSet G),
      m.card * (Fintype.card V) ^ 2 - pot c m ≤ k →
      ∃ m' : Multiset (StableSet G), IsChain c m' ∧ mon m - mon m' ∈ Q := by
    intro k
    induction k with
    | zero =>
      intro m hk
      refine ⟨m, ?_, by rw [sub_self]; exact Q.zero_mem⟩
      intro S hS T hT
      by_contra hnc
      push Not at hnc
      have hne : S ≠ T := fun h => hnc.1 (h ▸ Finset.Subset.refl _)
      have hT' : T ∈ m.erase S := (Multiset.mem_erase_of_ne hne.symm).mpr hT
      set r := (m.erase S).erase T
      have hm_eq : m = S ::ₘ T ::ₘ r := by
        rw [Multiset.cons_erase hT', Multiset.cons_erase hS]
      set m1 := joinS c S T ::ₘ meetS c S T ::ₘ r
      have hcard : m1.card = m.card := by simp [m1, hm_eq]
      have hpot : pot c m < pot c m1 := by
        have hstep := strict_pot_step c S T hnc.1 hnc.2
        simp only [pot, hm_eq, m1, Multiset.map_cons, Multiset.sum_cons]
        omega
      have hle1 := pot_le c m1
      rw [hcard] at hle1
      omega
    | succ k ih =>
      intro m hk
      by_cases hch : IsChain c m
      · exact ⟨m, hch, by rw [sub_self]; exact Q.zero_mem⟩
      · unfold IsChain at hch
        push Not at hch
        obtain ⟨S, hS, T, hT, h1, h2⟩ := hch
        have hne : S ≠ T := fun h => h1 (h ▸ Finset.Subset.refl _)
        have hT' : T ∈ m.erase S := (Multiset.mem_erase_of_ne hne.symm).mpr hT
        set r := (m.erase S).erase T
        have hm_eq : m = S ::ₘ T ::ₘ r := by
          rw [Multiset.cons_erase hT', Multiset.cons_erase hS]
        set m1 := joinS c S T ::ₘ meetS c S T ::ₘ r
        have hcard : m1.card = m.card := by simp [m1, hm_eq]
        have hpot : pot c m < pot c m1 := by
          have hstep := strict_pot_step c S T h1 h2
          simp only [pot, hm_eq, m1, Multiset.map_cons, Multiset.sum_cons]
          omega
        have hle1 := pot_le c m1
        rw [hcard] at hle1
        have hk1 : m1.card * (Fintype.card V) ^ 2 - pot c m1 ≤ k := by rw [hcard]; omega
        obtain ⟨m', hm'_ch, hm'_mem⟩ := ih m1 hk1
        have hstep_Q : mon m - mon m1 ∈ Q := by
          have hq : (X S * X T - X (joinS c S T) * X (meetS c S T) :
              MvPolynomial (StableSet G) (ZMod 2)) ∈ Q :=
            Ideal.subset_span ⟨quad_mem_toricIdeal c S T, S, T, joinS c S T, meetS c S T, rfl⟩
          have hmul : (X S * X T - X (joinS c S T) * X (meetS c S T)) * mon r ∈ Q :=
            Q.mul_mem_right (mon r) hq
          have heq : mon m - mon m1 =
              (X S * X T - X (joinS c S T) * X (meetS c S T)) * mon r := by
            simp only [hm_eq, m1, mon_cons]
            ring
          rwa [heq]
        refine ⟨m', hm'_ch, ?_⟩
        have hadd : mon m - mon m' = (mon m - mon m1) + (mon m1 - mon m') := by ring
        rw [hadd]
        exact Q.add_mem hstep_Q hm'_mem
  exact go (m.card * (Fintype.card V) ^ 2 - pot c m) m le_rfl

private lemma flip_count_eq_of_weight_eq (c : G.Coloring (Fin 2))
    {m1 m2 : Multiset (StableSet G)} (hw : weight m1 = weight m2) (v : V) :
    (m1.filter fun S => v ∈ flipS c S).card = (m2.filter fun S => v ∈ flipS c S).card := by
  have hcard : m1.card = m2.card := by
    have := congrArg (fun f => f none) hw
    simpa [weight_none] using this
  have hcnt : (m1.filter fun S => v ∈ S.1).card = (m2.filter fun S => v ∈ S.1).card := by
    have := congrArg (fun f => f (some v)) hw
    simpa [weight_some] using this
  rcases mem_partA_or_partB c v with hv | hv
  · have h1 : (m1.filter fun S => v ∈ flipS c S) = m1.filter fun S => v ∈ S.1 := by
      congr 1; ext S; exact mem_flipFinset_of_partA c S.1 hv
    have h2 : (m2.filter fun S => v ∈ flipS c S) = m2.filter fun S => v ∈ S.1 := by
      congr 1; ext S; exact mem_flipFinset_of_partA c S.1 hv
    rw [h1, h2, hcnt]
  · have h1 : (m1.filter fun S => v ∈ flipS c S) = m1.filter fun S => v ∉ S.1 := by
      congr 1; ext S; exact mem_flipFinset_of_partB c S.1 hv
    have h2 : (m2.filter fun S => v ∈ flipS c S) = m2.filter fun S => v ∉ S.1 := by
      congr 1; ext S; exact mem_flipFinset_of_partB c S.1 hv
    have hadd1 := Multiset.filter_add_not (fun S : StableSet G => v ∈ S.1) m1
    have hadd2 := Multiset.filter_add_not (fun S : StableSet G => v ∈ S.1) m2
    have hc1 := congrArg Multiset.card hadd1
    have hc2 := congrArg Multiset.card hadd2
    simp only [Multiset.card_add] at hc1 hc2
    rw [h1, h2]
    omega

private lemma chain_exists_max (c : G.Coloring (Fin 2)) {m : Multiset (StableSet G)}
    (hch : IsChain c m) (hne : m ≠ 0) :
    ∃ S ∈ m, ∀ T ∈ m, flipS c T ⊆ flipS c S := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    by_cases hs : s = 0
    · subst hs
      exact ⟨a, by simp, fun T hT => by simp at hT; subst hT; exact Finset.Subset.refl _⟩
    · have hch_s : IsChain c s := fun X hX Y hY =>
        hch X (Multiset.mem_cons_of_mem hX) Y (Multiset.mem_cons_of_mem hY)
      obtain ⟨b, hb_mem, hb_max⟩ := ih hch_s hs
      rcases hch a (Multiset.mem_cons_self a s) b (Multiset.mem_cons_of_mem hb_mem) with hab | hba
      · refine ⟨b, Multiset.mem_cons_of_mem hb_mem, fun T hT => ?_⟩
        rcases Multiset.mem_cons.mp hT with rfl | hTs
        · exact hab
        · exact hb_max T hTs
      · refine ⟨a, Multiset.mem_cons_self a s, fun T hT => ?_⟩
        rcases Multiset.mem_cons.mp hT with rfl | hTs
        · exact Finset.Subset.refl _
        · exact (hb_max T hTs).trans hba

private lemma chain_unique_of_counts (c : G.Coloring (Fin 2)) :
    ∀ n : ℕ, ∀ m1 m2 : Multiset (StableSet G),
      m1.card = n → m2.card = n → IsChain c m1 → IsChain c m2 →
      (∀ v : V, (m1.filter fun S => v ∈ flipS c S).card =
        (m2.filter fun S => v ∈ flipS c S).card) →
      m1 = m2 := by
  classical
  intro n
  induction n with
  | zero =>
    intro m1 m2 h1 h2 _ _ _
    rw [Multiset.card_eq_zero.mp h1, Multiset.card_eq_zero.mp h2]
  | succ n ih =>
    intro m1 m2 h1 h2 hc1 hc2 hcnt
    have hne1 : m1 ≠ 0 := by intro h; rw [h] at h1; simp at h1
    have hne2 : m2 ≠ 0 := by intro h; rw [h] at h2; simp at h2
    obtain ⟨S1, hS1_mem, hS1_max⟩ := chain_exists_max c hc1 hne1
    obtain ⟨S2, hS2_mem, hS2_max⟩ := chain_exists_max c hc2 hne2
    have hflip_eq : flipS c S1 = flipS c S2 := by
      ext v
      have hiff1 : v ∈ flipS c S1 ↔ 0 < (m1.filter fun S => v ∈ flipS c S).card := by
        rw [Multiset.card_pos_iff_exists_mem]
        constructor
        · intro hv; exact ⟨S1, Multiset.mem_filter.mpr ⟨hS1_mem, hv⟩⟩
        · rintro ⟨T, hT⟩
          obtain ⟨hTm, hTv⟩ := Multiset.mem_filter.mp hT
          exact hS1_max T hTm hTv
      have hiff2 : v ∈ flipS c S2 ↔ 0 < (m2.filter fun S => v ∈ flipS c S).card := by
        rw [Multiset.card_pos_iff_exists_mem]
        constructor
        · intro hv; exact ⟨S2, Multiset.mem_filter.mpr ⟨hS2_mem, hv⟩⟩
        · rintro ⟨T, hT⟩
          obtain ⟨hTm, hTv⟩ := Multiset.mem_filter.mp hT
          exact hS2_max T hTm hTv
      rw [hiff1, hiff2, hcnt v]
    have hS_eq : S1 = S2 := flipS_injective c hflip_eq
    subst hS_eq
    have hm1_eq : S1 ::ₘ m1.erase S1 = m1 := Multiset.cons_erase hS1_mem
    have hm2_eq : S1 ::ₘ m2.erase S1 = m2 := Multiset.cons_erase hS2_mem
    have hcard1 : (m1.erase S1).card = n := by
      have := congrArg Multiset.card hm1_eq
      rw [Multiset.card_cons, h1] at this; omega
    have hcard2 : (m2.erase S1).card = n := by
      have := congrArg Multiset.card hm2_eq
      rw [Multiset.card_cons, h2] at this; omega
    have hce1 : IsChain c (m1.erase S1) := fun X hX Y hY =>
      hc1 X (Multiset.mem_of_mem_erase hX) Y (Multiset.mem_of_mem_erase hY)
    have hce2 : IsChain c (m2.erase S1) := fun X hX Y hY =>
      hc2 X (Multiset.mem_of_mem_erase hX) Y (Multiset.mem_of_mem_erase hY)
    have hcnt' : ∀ v : V, ((m1.erase S1).filter fun S => v ∈ flipS c S).card =
        ((m2.erase S1).filter fun S => v ∈ flipS c S).card := by
      intro v
      have hv1 : (m1.filter fun S => v ∈ flipS c S).card =
          ((S1 ::ₘ m1.erase S1).filter fun S => v ∈ flipS c S).card := by rw [hm1_eq]
      have hv2 : (m2.filter fun S => v ∈ flipS c S).card =
          ((S1 ::ₘ m2.erase S1).filter fun S => v ∈ flipS c S).card := by rw [hm2_eq]
      rw [Multiset.filter_cons] at hv1 hv2
      by_cases hv : v ∈ flipS c S1
      · simp only [hv, ↓reduceIte, Multiset.card_add, Multiset.card_singleton] at hv1 hv2
        have := hcnt v; omega
      · simp only [hv, ↓reduceIte, zero_add] at hv1 hv2
        have := hcnt v; omega
    have herase := ih (m1.erase S1) (m2.erase S1) hcard1 hcard2 hce1 hce2 hcnt'
    rw [← hm1_eq, ← hm2_eq, herase]

private lemma chain_unique_of_weight_eq (c : G.Coloring (Fin 2))
    {m1 m2 : Multiset (StableSet G)} (hc1 : IsChain c m1) (hc2 : IsChain c m2)
    (hw : weight m1 = weight m2) : m1 = m2 := by
  have hcard : m1.card = m2.card := by
    have := congrArg (fun f => f none) hw
    simpa [weight_none] using this
  exact chain_unique_of_counts c m1.card m1 m2 rfl hcard.symm hc1 hc2
    (flip_count_eq_of_weight_eq c hw)

private lemma bipartite_toric_quad (c : G.Coloring (Fin 2)) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
  classical
  set I := toricIdeal (ZMod 2) G
  set Q := Ideal.span {f : MvPolynomial (StableSet G) (ZMod 2) |
    f ∈ I ∧ ∃ a b d e : StableSet G, f = X a * X b - X d * X e}
  apply le_antisymm _ (Ideal.span_le.mpr fun _ h => h.1)
  intro f hf
  have hch_all : ∀ e : StableSet G →₀ ℕ,
      ∃ m' : Multiset (StableSet G), IsChain c m' ∧ mon (toMS e) - mon m' ∈ Q :=
    fun e => exists_chain_equiv c (toMS e)
  choose canon hcanon_ch hcanon_Q using hch_all
  set f' : MvPolynomial (StableSet G) (ZMod 2) :=
    ∑ e ∈ f.support, C (f.coeff e) * mon (canon e)
  have hsub_Q : f - f' ∈ Q := by
    have hf_eq : f = ∑ e ∈ f.support, C (f.coeff e) * mon (toMS e) := by
      conv_lhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mon_toMS, MvPolynomial.C_mul_monomial, mul_one]
    have hdiff : f - f' = ∑ e ∈ f.support, C (f.coeff e) * (mon (toMS e) - mon (canon e)) := by
      conv_lhs => rw [hf_eq]
      simp only [f', ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    exact Q.sum_mem fun e _ => Q.mul_mem_left (C (f.coeff e)) (hcanon_Q e)
  have hf'_ker : toricMap (ZMod 2) G f' = 0 := by
    have hsub_I : f - f' ∈ I := (Ideal.span_le.mpr fun _ h => h.1) hsub_Q
    have hf'_I : f' ∈ I := by
      have : f' = f - (f - f') := by ring
      rw [this]
      exact I.sub_mem hf hsub_I
    exact hf'_I
  have hf'_zero : f' = 0 := by
    set S_ch : Finset (Multiset (StableSet G)) := f.support.image canon
    have hgroup : f' = ∑ m ∈ S_ch,
        C (∑ e ∈ f.support.filter (fun e => canon e = m), f.coeff e) * mon m := by
      rw [show f' = ∑ m ∈ S_ch, ∑ e ∈ f.support.filter (fun e => canon e = m),
          C (f.coeff e) * mon (canon e) from
        (Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem canon he) _).symm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    have hcoeff_zero : ∀ m ∈ S_ch,
        (∑ e ∈ f.support.filter (fun e => canon e = m), f.coeff e) = 0 := by
      intro m hm
      have hmap : toricMap (ZMod 2) G f' =
          ∑ m' ∈ S_ch, C (∑ e ∈ f.support.filter (fun e => canon e = m'), f.coeff e) *
            monomial (weight m') (1 : ZMod 2) := by
        rw [hgroup, map_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [map_mul, toricMap_mon]
        congr 1
        simp [toricMap, MvPolynomial.algebraMap_eq]
      have h0 : (toricMap (ZMod 2) G f').coeff (weight m) = 0 := by rw [hf'_ker]; simp
      rw [hmap, MvPolynomial.coeff_sum] at h0
      rw [Finset.sum_eq_single m] at h0
      · rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl] at h0
        exact h0
      · intro m' hm' hne
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        have hw_ne : weight m' ≠ weight m := by
          intro hweq
          obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp hm'
          obtain ⟨e2, _, rfl⟩ := Finset.mem_image.mp hm
          exact hne (chain_unique_of_weight_eq c (hcanon_ch e1) (hcanon_ch e2) hweq)
        simp [hw_ne]
      · intro hnm; exact absurd hm hnm
    rw [hgroup]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [hcoeff_zero m hm, map_zero, zero_mul]
  rw [hf'_zero, sub_zero] at hsub_Q
  exact hsub_Q

end Toric

/-! ### Part 3: Combinatorial characterization via quadratic moves -/

section QuadMoves

private def QuadStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m₁ m₂ : Multiset (StableSet G)) : Prop :=
  ∃ S T S' T' : StableSet G, ∃ r : Multiset (StableSet G),
    weight (S ::ₘ T ::ₘ 0) = weight (S' ::ₘ T' ::ₘ 0) ∧
    m₁ = S ::ₘ T ::ₘ r ∧ m₂ = S' ::ₘ T' ::ₘ r

private lemma quadStep_symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m₁ m₂ : Multiset (StableSet G)} (h : QuadStep G m₁ m₂) : QuadStep G m₂ m₁ := by
  obtain ⟨S, T, S', T', r, hw, h1, h2⟩ := h
  exact ⟨S', T', S, T, r, hw.symm, h2, h1⟩

private lemma eqvGen_add_right {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m₁ m₂ : Multiset (StableSet G)} (h : Relation.EqvGen (QuadStep G) m₁ m₂)
    (t : Multiset (StableSet G)) :
    Relation.EqvGen (QuadStep G) (m₁ + t) (m₂ + t) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨S, T, S', T', r, hw, hx, hy⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨S, T, S', T', r + t, hw,
      by rw [hx, Multiset.cons_add, Multiset.cons_add],
      by rw [hy, Multiset.cons_add, Multiset.cons_add]⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma eqvGen_add_left {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (t : Multiset (StableSet G)) {m₁ m₂ : Multiset (StableSet G)}
    (h : Relation.EqvGen (QuadStep G) m₁ m₂) :
    Relation.EqvGen (QuadStep G) (t + m₁) (t + m₂) := by
  rw [add_comm t m₁, add_comm t m₂]
  exact eqvGen_add_right h t

private lemma eqvGen_cons {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S : StableSet G) {m₁ m₂ : Multiset (StableSet G)}
    (h : Relation.EqvGen (QuadStep G) m₁ m₂) :
    Relation.EqvGen (QuadStep G) (S ::ₘ m₁) (S ::ₘ m₂) := by
  have := eqvGen_add_left ({S} : Multiset (StableSet G)) h
  simpa using this

private lemma eqvGen_add {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m₁ m₂ n₁ n₂ : Multiset (StableSet G)}
    (h1 : Relation.EqvGen (QuadStep G) m₁ m₂)
    (h2 : Relation.EqvGen (QuadStep G) n₁ n₂) :
    Relation.EqvGen (QuadStep G) (m₁ + n₁) (m₂ + n₂) :=
  Relation.EqvGen.trans _ _ _ (eqvGen_add_right h1 n₁) (eqvGen_add_left m₂ h2)

private lemma eqvGen_lift {α β : Type*} {rα : α → α → Prop} {rβ : β → β → Prop}
    {γ : Type*} (proj : α → β) (inv : α → γ)
    (hstep : ∀ x y a, rβ x y → proj a = x →
      ∃ a', proj a' = y ∧ inv a' = inv a ∧ Relation.EqvGen rα a a')
    (hstep_symm : ∀ x y a, rβ x y → proj a = y →
      ∃ a', proj a' = x ∧ inv a' = inv a ∧ Relation.EqvGen rα a a')
    {x y : β} (h : Relation.EqvGen rβ x y) :
    ∀ a, (proj a = x → ∃ a', proj a' = y ∧ inv a' = inv a ∧ Relation.EqvGen rα a a') ∧
         (proj a = y → ∃ a', proj a' = x ∧ inv a' = inv a ∧ Relation.EqvGen rα a a') := by
  induction h with
  | rel u v huv =>
    intro a
    exact ⟨hstep u v a huv, hstep_symm u v a huv⟩
  | refl u =>
    intro a
    exact ⟨fun ha => ⟨a, ha, rfl, Relation.EqvGen.refl a⟩,
           fun ha => ⟨a, ha, rfl, Relation.EqvGen.refl a⟩⟩
  | symm u v _ ih =>
    intro a
    exact (ih a).symm
  | trans u v w _ _ ih1 ih2 =>
    intro a
    constructor
    · intro ha
      obtain ⟨b, hb, hbi, hab⟩ := (ih1 a).1 ha
      obtain ⟨c, hc, hci, hbc⟩ := (ih2 b).1 hb
      exact ⟨c, hc, hci.trans hbi, Relation.EqvGen.trans _ _ _ hab hbc⟩
    · intro ha
      obtain ⟨b, hb, hbi, hab⟩ := (ih2 a).2 ha
      obtain ⟨c, hc, hci, hbc⟩ := (ih1 b).2 hb
      exact ⟨c, hc, hci.trans hbi, Relation.EqvGen.trans _ _ _ hab hbc⟩

private lemma multiset_map_cons_eq {α β : Type*} [DecidableEq α]
    {f : α → β} {m : Multiset α} {a : β} {t : Multiset β}
    (h : m.map f = a ::ₘ t) :
    ∃ s m₀, m = s ::ₘ m₀ ∧ f s = a ∧ m₀.map f = t := by
  have ha : a ∈ m.map f := by rw [h]; exact Multiset.mem_cons_self a t
  obtain ⟨s, hs, hfs⟩ := Multiset.mem_map.mp ha
  refine ⟨s, m.erase s, (Multiset.cons_erase hs).symm, hfs, ?_⟩
  have hmap : (s ::ₘ m.erase s).map f = a ::ₘ t := by
    rw [Multiset.cons_erase hs, h]
  rw [Multiset.map_cons, hfs] at hmap
  exact (Multiset.cons_inj_right a).mp hmap

private noncomputable def toExp {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (m : Multiset (StableSet G)) : StableSet G →₀ ℕ :=
  (m.map fun S => Finsupp.single S 1).sum

private lemma toExp_zero {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    toExp (0 : Multiset (StableSet G)) = 0 := by simp [toExp]

private lemma toExp_cons {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (S : StableSet G) (m : Multiset (StableSet G)) :
    toExp (S ::ₘ m) = Finsupp.single S 1 + toExp m := by simp [toExp]

private lemma toMS_eq_sum_of_subset {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (e : StableSet G →₀ ℕ) (s : Finset (StableSet G)) (hs : e.support ⊆ s) :
    toMS e = ∑ S ∈ s, Multiset.replicate (e S) S := by
  unfold toMS Finsupp.sum
  exact Finset.sum_subset hs fun S _ hnot => by
    dsimp only
    rw [Finsupp.notMem_support_iff.mp hnot, Multiset.replicate_zero]

private lemma toMS_add {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (e₁ e₂ : StableSet G →₀ ℕ) :
    toMS (e₁ + e₂) = toMS e₁ + toMS e₂ := by
  set s := e₁.support ∪ e₂.support
  have h12 : (e₁ + e₂).support ⊆ s := Finsupp.support_add
  rw [toMS_eq_sum_of_subset (e₁ + e₂) s h12,
      toMS_eq_sum_of_subset e₁ s Finset.subset_union_left,
      toMS_eq_sum_of_subset e₂ s Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finsupp.add_apply, Multiset.replicate_add]

private lemma toMS_single_one {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (S : StableSet G) :
    toMS (Finsupp.single S 1) = {S} := by
  rw [toMS_eq_sum_of_subset (Finsupp.single S 1) {S} Finsupp.support_single_subset]
  simp

private lemma toMS_toExp {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (m : Multiset (StableSet G)) :
    toMS (toExp m) = m := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [toExp_zero]
    simp [toMS]
  | cons S m ih =>
    rw [toExp_cons, toMS_add, toMS_single_one, ih, Multiset.singleton_add]

private lemma toExp_toMS {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (e : StableSet G →₀ ℕ) :
    toExp (toMS e) = e := by
  have hadd : ∀ m₁ m₂ : Multiset (StableSet G), toExp (m₁ + m₂) = toExp m₁ + toExp m₂ := by
    intro m₁ m₂; simp [toExp]
  have hsum : ∀ (s : Finset (StableSet G)) (f : StableSet G → Multiset (StableSet G)),
      toExp (∑ S ∈ s, f S) = ∑ S ∈ s, toExp (f S) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [toExp_zero]
    | @insert S s hS ih =>
      rw [Finset.sum_insert hS, Finset.sum_insert hS, hadd, ih]
  have hrep : ∀ (k : ℕ) (S : StableSet G), toExp (Multiset.replicate k S) = Finsupp.single S k := by
    intro k S
    induction k with
    | zero => simp [toExp_zero]
    | succ k ih =>
      rw [Multiset.replicate_succ, toExp_cons, ih, ← Finsupp.single_add, add_comm]
  rw [toMS_eq_sum_of_subset e e.support (Finset.Subset.refl _), hsum]
  ext T
  rw [Finsupp.finsetSum_apply]
  by_cases hT : T ∈ e.support
  · rw [Finset.sum_eq_single T]
    · rw [hrep, Finsupp.single_eq_same]
    · intro S _ hne; rw [hrep, Finsupp.single_eq_of_ne hne.symm]
    · intro hn; exact absurd hT hn
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hT).symm
    · intro S hS
      have hne : S ≠ T := fun h => hT (h ▸ hS)
      rw [hrep, Finsupp.single_eq_of_ne hne.symm]

private lemma stableWeightMap_toExp {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (m : Multiset (StableSet G)) :
    stableWeightMap G (toExp m) = weight m := by
  induction m using Multiset.induction_on with
  | empty => simp [toExp_zero, weight_zero]
  | cons S m ih =>
    rw [toExp_cons, map_add, ih, weight_cons]
    have hs : stableWeightMap G (Finsupp.single S 1) = stableWeight G S := by
      simp [stableWeightMap]
    rw [hs]; rfl

private lemma weight_toMS {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (e : StableSet G →₀ ℕ) :
    weight (toMS e) = stableWeightMap G e := by
  rw [← stableWeightMap_toExp, toExp_toMS]

private def eqvAddCon {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    AddCon (StableSet G →₀ ℕ) where
  r u v := Relation.EqvGen (QuadStep G) (toMS u) (toMS v)
  iseqv := ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
            fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩
  add' := fun {_ _ _ _} h1 h2 => by
    rw [toMS_add, toMS_add]
    exact eqvGen_add h1 h2

private theorem quad_iff_eqvGen {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) ↔
      ∀ m₁ m₂ : Multiset (StableSet G), weight m₁ = weight m₂ →
        Relation.EqvGen (QuadStep G) m₁ m₂ := by
  unfold IsGeneratedByQuadraticBinomials toricIdeal
  rw [stable_toricMap]
  constructor
  · intro h m₁ m₂ hw
    have hle : AddCon.ker (stableWeightMap G) ≤ quadCongruence (stableWeightMap G) :=
      all_equal_weights_related (ZMod 2) (stableWeightMap G) h
    have hle2 : quadCongruence (stableWeightMap G) ≤ eqvAddCon G := by
      apply AddCon.addConGen_le.mpr
      rintro _ _ ⟨hwq, a, b, c, d, rfl, rfl⟩
      have hq1 : toMS (quad a b) = a ::ₘ b ::ₘ 0 := by
        simp [quad, toMS_add, toMS_single_one]
      have hq2 : toMS (quad c d) = c ::ₘ d ::ₘ 0 := by
        simp [quad, toMS_add, toMS_single_one]
      have hw' : weight (a ::ₘ b ::ₘ 0) = weight (c ::ₘ d ::ₘ 0) := by
        rw [← hq1, ← hq2, weight_toMS, weight_toMS, hwq]
      change Relation.EqvGen (QuadStep G) (toMS (quad a b)) (toMS (quad c d))
      rw [hq1, hq2]
      exact Relation.EqvGen.rel _ _ ⟨a, b, c, d, 0, hw', rfl, rfl⟩
    have hker : AddCon.ker (stableWeightMap G) (toExp m₁) (toExp m₂) := by
      change stableWeightMap G (toExp m₁) = stableWeightMap G (toExp m₂)
      rw [stableWeightMap_toExp, stableWeightMap_toExp, hw]
    have heqv := hle2 (hle hker)
    change Relation.EqvGen (QuadStep G) (toMS (toExp m₁)) (toMS (toExp m₂)) at heqv
    rwa [toMS_toExp, toMS_toExp] at heqv
  · intro h
    apply weights_related_imp_generate (ZMod 2) (stableWeightMap G)
    intro u v huv
    have hw : weight (toMS u) = weight (toMS v) := by
      rw [weight_toMS, weight_toMS]; exact huv
    have heqv := h (toMS u) (toMS v) hw
    have hrel : ∀ x y : Multiset (StableSet G), Relation.EqvGen (QuadStep G) x y →
        quadCongruence (stableWeightMap G) (toExp x) (toExp y) := by
      intro x y hxy
      induction hxy with
      | rel x y hstep =>
        obtain ⟨S, T, S', T', r, hws, hx, hy⟩ := hstep
        have hx' : toExp x = quad S T + toExp r := by
          rw [hx, toExp_cons, toExp_cons, quad, add_assoc]
        have hy' : toExp y = quad S' T' + toExp r := by
          rw [hy, toExp_cons, toExp_cons, quad, add_assoc]
        have hws' : stableWeightMap G (quad S T) = stableWeightMap G (quad S' T') := by
          have h1 : toExp (S ::ₘ T ::ₘ 0) = quad S T := by
            simp only [toExp_cons, toExp_zero, add_zero, quad]
          have h2 : toExp (S' ::ₘ T' ::ₘ 0) = quad S' T' := by
            simp only [toExp_cons, toExp_zero, add_zero, quad]
          rw [← h1, ← h2, stableWeightMap_toExp, stableWeightMap_toExp, hws]
        have hq : quadCongruence (stableWeightMap G) (quad S T) (quad S' T') :=
          AddConGen.Rel.of _ _ ⟨hws', S, T, S', T', rfl, rfl⟩
        rw [hx', hy']
        exact (quadCongruence (stableWeightMap G)).add hq
          ((quadCongruence (stableWeightMap G)).refl _)
      | refl x => exact (quadCongruence (stableWeightMap G)).refl _
      | symm x y _ ih => exact (quadCongruence (stableWeightMap G)).symm ih
      | trans x y z _ _ ih1 ih2 => exact (quadCongruence (stableWeightMap G)).trans ih1 ih2
    have hres := hrel (toMS u) (toMS v) heqv
    rwa [toExp_toMS, toExp_toMS] at hres

end QuadMoves

/-! ### Part 4: Unconditional graph reductions (clique cutset, universal vertex, true twins) -/

section Reductions

private theorem clique_cutset_reduces {V : Type} [Fintype V] (G : SimpleGraph V)
    (A C B : Set V)
    (hAB : Disjoint A B)
    (hunion : A ∪ C ∪ B = Set.univ)
    (hC : G.IsClique C)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hQ1 : IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) (G.induce (A ∪ C))))
    (hQ2 : IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) (G.induce (B ∪ C)))) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
  classical
  let G₁ := G.induce (A ∪ C)
  let G₂ := G.induce (B ∪ C)
  let res₁ : StableSet G → StableSet G₁ := fun S =>
    ⟨S.1.preimage Subtype.val Subtype.val_injective.injOn, by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_preimage] at hx hy
      exact S.2 hx hy (fun h => hxy (Subtype.ext h)) hadj⟩
  let res₂ : StableSet G → StableSet G₂ := fun S =>
    ⟨S.1.preimage Subtype.val Subtype.val_injective.injOn, by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_preimage] at hx hy
      exact S.2 hx hy (fun h => hxy (Subtype.ext h)) hadj⟩
  let glue : ∀ (S₁ : StableSet G₁) (S₂ : StableSet G₂),
      (∀ c (hc : c ∈ C), (⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ S₁.1 ↔
        (⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ S₂.1) → StableSet G := fun S₁ S₂ hagree =>
    ⟨Finset.univ.filter (fun v : V =>
      (∃ h : v ∈ A ∪ C, (⟨v, h⟩ : ↥(A ∪ C)) ∈ S₁.1) ∨
      (∃ h : v ∈ B ∪ C, (⟨v, h⟩ : ↥(B ∪ C)) ∈ S₂.1)), by
      intro u hu v hv huv hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have mem_AC : ∀ w, (∃ h : w ∈ A ∪ C, (⟨w, h⟩ : ↥(A ∪ C)) ∈ S₁.1) ∨
          (∃ h : w ∈ B ∪ C, (⟨w, h⟩ : ↥(B ∪ C)) ∈ S₂.1) →
          ∀ hw : w ∈ A ∪ C, (⟨w, hw⟩ : ↥(A ∪ C)) ∈ S₁.1 := by
        rintro w (⟨_, h⟩ | ⟨hwB, h⟩) hw
        · exact h
        · have hwC : w ∈ C := by
            rcases hw with hA | hC'
            · rcases hwB with hB | hC'
              · exact False.elim (Set.disjoint_left.mp hAB hA hB)
              · exact hC'
            · exact hC'
          exact (hagree w hwC).mpr h
      have mem_BC : ∀ w, (∃ h : w ∈ A ∪ C, (⟨w, h⟩ : ↥(A ∪ C)) ∈ S₁.1) ∨
          (∃ h : w ∈ B ∪ C, (⟨w, h⟩ : ↥(B ∪ C)) ∈ S₂.1) →
          ∀ hw : w ∈ B ∪ C, (⟨w, hw⟩ : ↥(B ∪ C)) ∈ S₂.1 := by
        rintro w (⟨hwA, h⟩ | ⟨_, h⟩) hw
        · have hwC : w ∈ C := by
            rcases hw with hB | hC'
            · rcases hwA with hA | hC'
              · exact False.elim (Set.disjoint_left.mp hAB hA hB)
              · exact hC'
            · exact hC'
          exact (hagree w hwC).mp h
        · exact h
      have huU : u ∈ A ∪ C ∪ B := by rw [hunion]; trivial
      have hvU : v ∈ A ∪ C ∪ B := by rw [hunion]; trivial
      rcases huU with huAC | huB
      · rcases hvU with hvAC | hvB
        · exact S₁.2 (mem_AC u hu.2 huAC) (mem_AC v hv.2 hvAC) (fun h => huv (congrArg Subtype.val h)) hadj
        · rcases huAC with huA | huC
          · exact hno u huA v hvB hadj
          · exact S₂.2 (mem_BC u hu.2 (Or.inr huC)) (mem_BC v hv.2 (Or.inl hvB))
              (fun h => huv (congrArg Subtype.val h)) hadj
      · rcases hvU with hvAC | hvB
        · rcases hvAC with hvA | hvC
          · exact hno v hvA u huB hadj.symm
          · exact S₂.2 (mem_BC u hu.2 (Or.inl huB)) (mem_BC v hv.2 (Or.inr hvC))
              (fun h => huv (congrArg Subtype.val h)) hadj
        · exact S₂.2 (mem_BC u hu.2 (Or.inl huB)) (mem_BC v hv.2 (Or.inl hvB))
            (fun h => huv (congrArg Subtype.val h)) hadj⟩
  have hres1_glue : ∀ S₁ S₂ hagree, res₁ (glue S₁ S₂ hagree) = S₁ := by
    intro S₁ S₂ hagree
    apply Subtype.ext; ext x
    simp only [res₁, glue, Finset.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨hxB, h⟩)
      · exact h
      · have hxC : x.1 ∈ C := by
          rcases x.2 with hA | hC'
          · rcases hxB with hB | hC'
            · exact False.elim (Set.disjoint_left.mp hAB hA hB)
            · exact hC'
          · exact hC'
        exact (hagree x.1 hxC).mpr h
    · intro h; exact Or.inl ⟨x.2, h⟩
  have hres2_glue : ∀ S₁ S₂ hagree, res₂ (glue S₁ S₂ hagree) = S₂ := by
    intro S₁ S₂ hagree
    apply Subtype.ext; ext x
    simp only [res₂, glue, Finset.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hxA, h⟩ | ⟨_, h⟩)
      · have hxC : x.1 ∈ C := by
          rcases x.2 with hB | hC'
          · rcases hxA with hA | hC'
            · exact False.elim (Set.disjoint_left.mp hAB hA hB)
            · exact hC'
          · exact hC'
        exact (hagree x.1 hxC).mp h
      · exact h
    · intro h; exact Or.inr ⟨x.2, h⟩
  have hglue_res : ∀ S : StableSet G,
      glue (res₁ S) (res₂ S) (fun c hc => by simp [res₁, res₂]) = S := by
    intro S
    apply Subtype.ext; ext v
    simp only [glue, res₁, res₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_preimage]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hvU : v ∈ A ∪ C ∪ B := by rw [hunion]; trivial
      rcases hvU with hAC | hB
      · exact Or.inl ⟨hAC, h⟩
      · exact Or.inr ⟨Or.inl hB, h⟩
  have hres_inj : ∀ S T : StableSet G, res₁ S = res₁ T → res₂ S = res₂ T → S = T := by
    intro S T h1 h2
    apply Subtype.ext; ext x
    have hxU : x ∈ A ∪ C ∪ B := by rw [hunion]; trivial
    rcases hxU with hx | hx
    · have h := congrArg (fun Z : StableSet G₁ => (⟨x, hx⟩ : ↥(A ∪ C)) ∈ Z.1) h1
      simpa [res₁] using h
    · have h := congrArg (fun Z : StableSet G₂ => (⟨x, Or.inl hx⟩ : ↥(B ∪ C)) ∈ Z.1) h2
      simpa [res₂] using h
  have hweight_res1 : ∀ (m : Multiset (StableSet G)) (x : ↥(A ∪ C)),
      weight (m.map res₁) (some x) = weight m (some x.1) := by
    intro m x
    simp only [weight_some, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun S _ => by simp [res₁])
  have hweight_res2 : ∀ (m : Multiset (StableSet G)) (x : ↥(B ∪ C)),
      weight (m.map res₂) (some x) = weight m (some x.1) := by
    intro m x
    simp only [weight_some, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun S _ => by simp [res₂])
  have hweight_eq_map1 : ∀ {m₁ m₂ : Multiset (StableSet G)},
      weight m₁ = weight m₂ → weight (m₁.map res₁) = weight (m₂.map res₁) := by
    intro m₁ m₂ hw
    ext x
    cases x with
    | none =>
      simp only [weight_none, Multiset.card_map]
      simpa [weight_none] using congrArg (fun f => f none) hw
    | some v => rw [hweight_res1, hweight_res1, hw]
  have hweight_eq_map2 : ∀ {m₁ m₂ : Multiset (StableSet G)},
      weight m₁ = weight m₂ → weight (m₁.map res₂) = weight (m₂.map res₂) := by
    intro m₁ m₂ hw
    ext x
    cases x with
    | none =>
      simp only [weight_none, Multiset.card_map]
      simpa [weight_none] using congrArg (fun f => f none) hw
    | some v => rw [hweight_res2, hweight_res2, hw]
  have hC_unique1 : ∀ (X : StableSet G₁) (c₁ c₂ : V) (h1 : c₁ ∈ C) (h2 : c₂ ∈ C),
      (⟨c₁, Or.inr h1⟩ : ↥(A ∪ C)) ∈ X.1 → (⟨c₂, Or.inr h2⟩ : ↥(A ∪ C)) ∈ X.1 → c₁ = c₂ := by
    intro X c₁ c₂ h1 h2 hm1 hm2
    by_contra hne
    exact X.2 hm1 hm2 (fun h => hne (congrArg Subtype.val h)) (hC h1 h2 hne)
  have hC_uniqueG : ∀ (X : StableSet G) (c₁ c₂ : V), c₁ ∈ C → c₂ ∈ C →
      c₁ ∈ X.1 → c₂ ∈ X.1 → c₁ = c₂ := by
    intro X c₁ c₂ h1 h2 hm1 hm2
    by_contra hne
    exact X.2 hm1 hm2 hne (hC h1 h2 hne)
  have hC_unique2 : ∀ (X : StableSet G₂) (c₁ c₂ : V) (h1 : c₁ ∈ C) (h2 : c₂ ∈ C),
      (⟨c₁, Or.inr h1⟩ : ↥(B ∪ C)) ∈ X.1 → (⟨c₂, Or.inr h2⟩ : ↥(B ∪ C)) ∈ X.1 → c₁ = c₂ := by
    intro X c₁ c₂ h1 h2 hm1 hm2
    by_contra hne
    exact X.2 hm1 hm2 (fun h => hne (congrArg Subtype.val h)) (hC h1 h2 hne)
  have hpair_eq : ∀ {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d],
      ((if a then 1 else 0) + (if b then 1 else 0) = (if c then 1 else 0) + (if d then 1 else 0)) →
      c → d → a ∧ b := fun h hc hd => by
    split_ifs at h <;> first | exact ⟨‹_›, ‹_›⟩ | omega
  have hpair_none : ∀ {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d],
      ((if a then 1 else 0) + (if b then 1 else 0) = (if c then 1 else 0) + (if d then 1 else 0)) →
      ¬ c → ¬ d → ¬ a ∧ ¬ b := fun h hc hd => by
    split_ifs at h <;> first | exact ⟨‹_›, ‹_›⟩ | omega
  have hmatch1 : ∀ (S T : StableSet G) (P Q : StableSet G₁),
      weight (P ::ₘ Q ::ₘ 0) = weight (res₁ S ::ₘ res₁ T ::ₘ 0) →
      (∀ c (hc : c ∈ C), ((⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ P.1 ↔ c ∈ S.1) ∧
        ((⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ Q.1 ↔ c ∈ T.1)) ∨
      (∀ c (hc : c ∈ C), ((⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ P.1 ↔ c ∈ T.1) ∧
        ((⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ Q.1 ↔ c ∈ S.1)) := by
    intro S T P Q hw
    have hcnt : ∀ c (hc : c ∈ C),
        (if (⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ P.1 then 1 else 0) +
          (if (⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ Q.1 then 1 else 0) =
        (if c ∈ S.1 then 1 else 0) + (if c ∈ T.1 then 1 else 0) := by
      intro c hc
      have h := congrArg (fun f => f (some (⟨c, Or.inr hc⟩ : ↥(A ∪ C)))) hw
      rw [weight_pair_some, weight_pair_some] at h
      simpa [res₁] using h
    by_cases hS : ∃ c ∈ C, c ∈ S.1
    · obtain ⟨c₀, hc₀C, hc₀S⟩ := hS
      by_cases hT : ∃ d ∈ C, d ∈ T.1
      · obtain ⟨d₀, hd₀C, hd₀T⟩ := hT
        by_cases hcd : c₀ = d₀
        · subst hcd
          left
          intro c hc
          have h := hcnt c hc
          by_cases he : c = c₀
          · subst he
            obtain ⟨hP', hQ'⟩ := hpair_eq h hc₀S hd₀T; exact ⟨iff_of_true hP' hc₀S, iff_of_true hQ' hd₀T⟩
          · have hnS : c ∉ S.1 := fun hs => he (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
            have hnT : c ∉ T.1 := fun ht => he (hC_uniqueG T c c₀ hc hc₀C ht hd₀T)
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨iff_of_false hP' hnS, iff_of_false hQ' hnT⟩
        · have hnS_d : d₀ ∉ S.1 := fun hs => hcd (hC_uniqueG S c₀ d₀ hc₀C hd₀C hc₀S hs)
          have hnT_c : c₀ ∉ T.1 := fun ht => hcd (hC_uniqueG T c₀ d₀ hc₀C hd₀C ht hd₀T)
          have hc0 := hcnt c₀ hc₀C
          have hd0 := hcnt d₀ hd₀C
          by_cases hPc : (⟨c₀, Or.inr hc₀C⟩ : ↥(A ∪ C)) ∈ P.1
          · have hnQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(A ∪ C)) ∉ Q.1 := by
              intro hq; simp [hPc, hq, hc₀S, hnT_c] at hc0
            have hnPd : (⟨d₀, Or.inr hd₀C⟩ : ↥(A ∪ C)) ∉ P.1 :=
              fun hp => hcd (hC_unique1 P c₀ d₀ hc₀C hd₀C hPc hp)
            have hQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(A ∪ C)) ∈ Q.1 := by
              by_contra hq; simp [hnPd, hq, hnS_d, hd₀T] at hd0
            left
            intro c hc
            by_cases h1 : c = c₀
            · subst h1; simp [hPc, hnQc, hc₀S, hnT_c]
            · by_cases h2 : c = d₀
              · subst h2; simp [hnPd, hQd, hnS_d, hd₀T]
              · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
                have hnT : c ∉ T.1 := fun ht => h2 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
                have h := hcnt c hc
                obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT
                exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
          · have hQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(A ∪ C)) ∈ Q.1 := by
              by_contra hq; simp [hPc, hq, hc₀S, hnT_c] at hc0
            have hnQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(A ∪ C)) ∉ Q.1 :=
              fun hq => hcd (hC_unique1 Q c₀ d₀ hc₀C hd₀C hQc hq)
            have hPd : (⟨d₀, Or.inr hd₀C⟩ : ↥(A ∪ C)) ∈ P.1 := by
              by_contra hp; simp [hp, hnQd, hnS_d, hd₀T] at hd0
            right
            intro c hc
            by_cases h1 : c = c₀
            · subst h1; simp [hPc, hQc, hc₀S, hnT_c]
            · by_cases h2 : c = d₀
              · subst h2; simp [hPd, hnQd, hnS_d, hd₀T]
              · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
                have hnT : c ∉ T.1 := fun ht => h2 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
                have h := hcnt c hc
                obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT
                exact ⟨⟨fun hp => absurd hp hP', fun ht => absurd ht hnT⟩, ⟨fun hq => absurd hq hQ', fun hs => absurd hs hnS⟩⟩
      · push Not at hT
        have hc0 := hcnt c₀ hc₀C
        have hnTc : c₀ ∉ T.1 := hT c₀ hc₀C
        by_cases hPc : (⟨c₀, Or.inr hc₀C⟩ : ↥(A ∪ C)) ∈ P.1
        · have hnQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(A ∪ C)) ∉ Q.1 := by
            intro hq; simp [hPc, hq, hc₀S, hnTc] at hc0
          left
          intro c hc
          by_cases h1 : c = c₀
          · subst h1; simp [hPc, hnQc, hc₀S, hnTc]
          · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
            have hnT : c ∉ T.1 := hT c hc
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
        · have hQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(A ∪ C)) ∈ Q.1 := by
            by_contra hq; simp [hPc, hq, hc₀S, hnTc] at hc0
          right
          intro c hc
          by_cases h1 : c = c₀
          · subst h1; simp [hPc, hQc, hc₀S, hnTc]
          · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
            have hnT : c ∉ T.1 := hT c hc
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun ht => absurd ht hnT⟩, ⟨fun hq => absurd hq hQ', fun hs => absurd hs hnS⟩⟩
    · push Not at hS
      by_cases hT : ∃ d ∈ C, d ∈ T.1
      · obtain ⟨d₀, hd₀C, hd₀T⟩ := hT
        have hd0 := hcnt d₀ hd₀C
        have hnSd : d₀ ∉ S.1 := hS d₀ hd₀C
        by_cases hPd : (⟨d₀, Or.inr hd₀C⟩ : ↥(A ∪ C)) ∈ P.1
        · have hnQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(A ∪ C)) ∉ Q.1 := by
            intro hq; simp [hPd, hq, hnSd, hd₀T] at hd0
          right
          intro c hc
          by_cases h1 : c = d₀
          · subst h1; simp [hPd, hnQd, hnSd, hd₀T]
          · have hnS : c ∉ S.1 := hS c hc
            have hnT : c ∉ T.1 := fun ht => h1 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun ht => absurd ht hnT⟩, ⟨fun hq => absurd hq hQ', fun hs => absurd hs hnS⟩⟩
        · have hQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(A ∪ C)) ∈ Q.1 := by
            by_contra hq; simp [hPd, hq, hnSd, hd₀T] at hd0
          left
          intro c hc
          by_cases h1 : c = d₀
          · subst h1; simp [hPd, hQd, hnSd, hd₀T]
          · have hnS : c ∉ S.1 := hS c hc
            have hnT : c ∉ T.1 := fun ht => h1 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
      · push Not at hT
        left
        intro c hc
        have hnS := hS c hc
        have hnT := hT c hc
        have h := hcnt c hc
        obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT
        exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
  have hmatch2 : ∀ (S T : StableSet G) (P Q : StableSet G₂),
      weight (P ::ₘ Q ::ₘ 0) = weight (res₂ S ::ₘ res₂ T ::ₘ 0) →
      (∀ c (hc : c ∈ C), ((⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ P.1 ↔ c ∈ S.1) ∧
        ((⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ Q.1 ↔ c ∈ T.1)) ∨
      (∀ c (hc : c ∈ C), ((⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ P.1 ↔ c ∈ T.1) ∧
        ((⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ Q.1 ↔ c ∈ S.1)) := by
    intro S T P Q hw
    have hcnt : ∀ c (hc : c ∈ C),
        (if (⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ P.1 then 1 else 0) +
          (if (⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ Q.1 then 1 else 0) =
        (if c ∈ S.1 then 1 else 0) + (if c ∈ T.1 then 1 else 0) := by
      intro c hc
      have h := congrArg (fun f => f (some (⟨c, Or.inr hc⟩ : ↥(B ∪ C)))) hw
      rw [weight_pair_some, weight_pair_some] at h
      simpa [res₂] using h
    by_cases hS : ∃ c ∈ C, c ∈ S.1
    · obtain ⟨c₀, hc₀C, hc₀S⟩ := hS
      by_cases hT : ∃ d ∈ C, d ∈ T.1
      · obtain ⟨d₀, hd₀C, hd₀T⟩ := hT
        by_cases hcd : c₀ = d₀
        · subst hcd
          left
          intro c hc
          have h := hcnt c hc
          by_cases he : c = c₀
          · subst he
            obtain ⟨hP', hQ'⟩ := hpair_eq h hc₀S hd₀T
            exact ⟨iff_of_true hP' hc₀S, iff_of_true hQ' hd₀T⟩
          · have hnS : c ∉ S.1 := fun hs => he (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
            have hnT : c ∉ T.1 := fun ht => he (hC_uniqueG T c c₀ hc hc₀C ht hd₀T)
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
        · have hnS_d : d₀ ∉ S.1 := fun hs => hcd (hC_uniqueG S c₀ d₀ hc₀C hd₀C hc₀S hs)
          have hnT_c : c₀ ∉ T.1 := fun ht => hcd (hC_uniqueG T c₀ d₀ hc₀C hd₀C ht hd₀T)
          have hc0 := hcnt c₀ hc₀C
          have hd0 := hcnt d₀ hd₀C
          by_cases hPc : (⟨c₀, Or.inr hc₀C⟩ : ↥(B ∪ C)) ∈ P.1
          · have hnQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(B ∪ C)) ∉ Q.1 := by
              intro hq; simp [hPc, hq, hc₀S, hnT_c] at hc0
            have hnPd : (⟨d₀, Or.inr hd₀C⟩ : ↥(B ∪ C)) ∉ P.1 :=
              fun hp => hcd (hC_unique2 P c₀ d₀ hc₀C hd₀C hPc hp)
            have hQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(B ∪ C)) ∈ Q.1 := by
              by_contra hq; simp [hnPd, hq, hnS_d, hd₀T] at hd0
            left
            intro c hc
            by_cases h1 : c = c₀
            · subst h1; simp [hPc, hnQc, hc₀S, hnT_c]
            · by_cases h2 : c = d₀
              · subst h2; simp [hnPd, hQd, hnS_d, hd₀T]
              · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
                have hnT : c ∉ T.1 := fun ht => h2 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
                have h := hcnt c hc
                obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT
                exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
          · have hQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(B ∪ C)) ∈ Q.1 := by
              by_contra hq; simp [hPc, hq, hc₀S, hnT_c] at hc0
            have hnQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(B ∪ C)) ∉ Q.1 :=
              fun hq => hcd (hC_unique2 Q c₀ d₀ hc₀C hd₀C hQc hq)
            have hPd : (⟨d₀, Or.inr hd₀C⟩ : ↥(B ∪ C)) ∈ P.1 := by
              by_contra hp; simp [hp, hnQd, hnS_d, hd₀T] at hd0
            right
            intro c hc
            by_cases h1 : c = c₀
            · subst h1; simp [hPc, hQc, hc₀S, hnT_c]
            · by_cases h2 : c = d₀
              · subst h2; simp [hPd, hnQd, hnS_d, hd₀T]
              · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
                have hnT : c ∉ T.1 := fun ht => h2 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
                have h := hcnt c hc
                obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT
                exact ⟨⟨fun hp => absurd hp hP', fun ht => absurd ht hnT⟩, ⟨fun hq => absurd hq hQ', fun hs => absurd hs hnS⟩⟩
      · push Not at hT
        have hc0 := hcnt c₀ hc₀C
        have hnTc : c₀ ∉ T.1 := hT c₀ hc₀C
        by_cases hPc : (⟨c₀, Or.inr hc₀C⟩ : ↥(B ∪ C)) ∈ P.1
        · have hnQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(B ∪ C)) ∉ Q.1 := by
            intro hq; simp [hPc, hq, hc₀S, hnTc] at hc0
          left
          intro c hc
          by_cases h1 : c = c₀
          · subst h1; simp [hPc, hnQc, hc₀S, hnTc]
          · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
            have hnT : c ∉ T.1 := hT c hc
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
        · have hQc : (⟨c₀, Or.inr hc₀C⟩ : ↥(B ∪ C)) ∈ Q.1 := by
            by_contra hq; simp [hPc, hq, hc₀S, hnTc] at hc0
          right
          intro c hc
          by_cases h1 : c = c₀
          · subst h1; simp [hPc, hQc, hc₀S, hnTc]
          · have hnS : c ∉ S.1 := fun hs => h1 (hC_uniqueG S c c₀ hc hc₀C hs hc₀S)
            have hnT : c ∉ T.1 := hT c hc
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun ht => absurd ht hnT⟩, ⟨fun hq => absurd hq hQ', fun hs => absurd hs hnS⟩⟩
    · push Not at hS
      by_cases hT : ∃ d ∈ C, d ∈ T.1
      · obtain ⟨d₀, hd₀C, hd₀T⟩ := hT
        have hd0 := hcnt d₀ hd₀C
        have hnSd : d₀ ∉ S.1 := hS d₀ hd₀C
        by_cases hPd : (⟨d₀, Or.inr hd₀C⟩ : ↥(B ∪ C)) ∈ P.1
        · have hnQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(B ∪ C)) ∉ Q.1 := by
            intro hq; simp [hPd, hq, hnSd, hd₀T] at hd0
          right
          intro c hc
          by_cases h1 : c = d₀
          · subst h1; simp [hPd, hnQd, hnSd, hd₀T]
          · have hnS : c ∉ S.1 := hS c hc
            have hnT : c ∉ T.1 := fun ht => h1 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun ht => absurd ht hnT⟩, ⟨fun hq => absurd hq hQ', fun hs => absurd hs hnS⟩⟩
        · have hQd : (⟨d₀, Or.inr hd₀C⟩ : ↥(B ∪ C)) ∈ Q.1 := by
            by_contra hq; simp [hPd, hq, hnSd, hd₀T] at hd0
          left
          intro c hc
          by_cases h1 : c = d₀
          · subst h1; simp [hPd, hQd, hnSd, hd₀T]
          · have hnS : c ∉ S.1 := hS c hc
            have hnT : c ∉ T.1 := fun ht => h1 (hC_uniqueG T c d₀ hc hd₀C ht hd₀T)
            have h := hcnt c hc
            obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT; exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
      · push Not at hT
        left
        intro c hc
        have hnS := hS c hc
        have hnT := hT c hc
        have h := hcnt c hc
        obtain ⟨hP', hQ'⟩ := hpair_none h hnS hnT
        exact ⟨⟨fun hp => absurd hp hP', fun hs => absurd hs hnS⟩, ⟨fun hq => absurd hq hQ', fun ht => absurd ht hnT⟩⟩
  have hstep1 : ∀ x y (m : Multiset (StableSet G)), QuadStep G₁ x y → m.map res₁ = x →
      ∃ m', m'.map res₁ = y ∧ m'.map res₂ = m.map res₂ ∧ Relation.EqvGen (QuadStep G) m m' := by
    rintro x y m ⟨P, Q, P', Q', r, hwp, rfl, rfl⟩ hm
    obtain ⟨S, m1, rfl, hS, hm1⟩ := multiset_map_cons_eq hm
    obtain ⟨T, rm, rfl, hT, hrm⟩ := multiset_map_cons_eq hm1
    subst hS hT
    have hagree := hmatch1 S T P' Q' hwp.symm
    have hpair_step : ∀ (U V : StableSet G₁)
        (hU : ∀ c (hc : c ∈ C), (⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ U.1 ↔ c ∈ S.1)
        (hV : ∀ c (hc : c ∈ C), (⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ V.1 ↔ c ∈ T.1),
        weight (U ::ₘ V ::ₘ 0) = weight (res₁ S ::ₘ res₁ T ::ₘ 0) →
        let S' := glue U (res₂ S) (fun c hc => (hU c hc).trans (by simp [res₂]))
        let T' := glue V (res₂ T) (fun c hc => (hV c hc).trans (by simp [res₂]))
        (S' ::ₘ T' ::ₘ rm).map res₁ = U ::ₘ V ::ₘ r ∧
        (S' ::ₘ T' ::ₘ rm).map res₂ = (S ::ₘ T ::ₘ rm).map res₂ ∧
        weight (S ::ₘ T ::ₘ 0) = weight (S' ::ₘ T' ::ₘ 0) := by
      intro U V hU hV hwUV S' T'
      refine ⟨?_, ?_, ?_⟩
      · simp [S', T', hres1_glue, hrm]
      · simp [S', T', hres2_glue]
      · ext z
        cases z with
        | none => simp [weight_none]
        | some v =>
          have hvU : v ∈ A ∪ C ∪ B := by rw [hunion]; trivial
          rcases hvU with hvAC | hvB
          · have h1 := hweight_res1 (S ::ₘ T ::ₘ 0) ⟨v, hvAC⟩
            have h2 := hweight_res1 (S' ::ₘ T' ::ₘ 0) ⟨v, hvAC⟩
            rw [← h1, ← h2]
            simpa [S', T', hres1_glue] using
              (congrArg (fun f => f (some (⟨v, hvAC⟩ : ↥(A ∪ C)))) hwUV).symm
          · have h1 := hweight_res2 (S ::ₘ T ::ₘ 0) ⟨v, Or.inl hvB⟩
            have h2 := hweight_res2 (S' ::ₘ T' ::ₘ 0) ⟨v, Or.inl hvB⟩
            rw [← h1, ← h2]
            simp [S', T', hres2_glue]
    rcases hagree with hdir | hsw
    · obtain ⟨h1, h2, hwG⟩ := hpair_step P' Q' (fun c hc => (hdir c hc).1) (fun c hc => (hdir c hc).2) hwp.symm
      exact ⟨_, h1, h2, Relation.EqvGen.rel _ _ ⟨S, T, _, _, rm, hwG, rfl, rfl⟩⟩
    · have hwp' : weight (Q' ::ₘ P' ::ₘ 0) = weight (res₁ S ::ₘ res₁ T ::ₘ 0) := by
        rw [Multiset.cons_swap]; exact hwp.symm
      obtain ⟨h1, h2, hwG⟩ := hpair_step Q' P' (fun c hc => (hsw c hc).2) (fun c hc => (hsw c hc).1) hwp'
      exact ⟨_, by rw [h1, Multiset.cons_swap], h2,
        Relation.EqvGen.rel _ _ ⟨S, T, _, _, rm, hwG, rfl, rfl⟩⟩
  have hstep2 : ∀ x y (m : Multiset (StableSet G)), QuadStep G₂ x y → m.map res₂ = x →
      ∃ m', m'.map res₂ = y ∧ m'.map res₁ = m.map res₁ ∧ Relation.EqvGen (QuadStep G) m m' := by
    rintro x y m ⟨P, Q, P', Q', r, hwp, rfl, rfl⟩ hm
    obtain ⟨S, m1, rfl, hS, hm1⟩ := multiset_map_cons_eq hm
    obtain ⟨T, rm, rfl, hT, hrm⟩ := multiset_map_cons_eq hm1
    subst hS hT
    have hagree := hmatch2 S T P' Q' hwp.symm
    have hpair_step : ∀ (U V : StableSet G₂)
        (hU : ∀ c (hc : c ∈ C), (⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ U.1 ↔ c ∈ S.1)
        (hV : ∀ c (hc : c ∈ C), (⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ V.1 ↔ c ∈ T.1),
        weight (U ::ₘ V ::ₘ 0) = weight (res₂ S ::ₘ res₂ T ::ₘ 0) →
        let S' := glue (res₁ S) U (fun c hc => by simp [res₁, (hU c hc)])
        let T' := glue (res₁ T) V (fun c hc => by simp [res₁, (hV c hc)])
        (S' ::ₘ T' ::ₘ rm).map res₂ = U ::ₘ V ::ₘ r ∧
        (S' ::ₘ T' ::ₘ rm).map res₁ = (S ::ₘ T ::ₘ rm).map res₁ ∧
        weight (S ::ₘ T ::ₘ 0) = weight (S' ::ₘ T' ::ₘ 0) := by
      intro U V hU hV hwUV S' T'
      refine ⟨?_, ?_, ?_⟩
      · simp [S', T', hres2_glue, hrm]
      · simp [S', T', hres1_glue]
      · ext z
        cases z with
        | none => simp [weight_none]
        | some v =>
          have hvU : v ∈ A ∪ C ∪ B := by rw [hunion]; trivial
          rcases hvU with hvAC | hvB
          · have h1 := hweight_res1 (S ::ₘ T ::ₘ 0) ⟨v, hvAC⟩
            have h2 := hweight_res1 (S' ::ₘ T' ::ₘ 0) ⟨v, hvAC⟩
            rw [← h1, ← h2]
            simp [S', T', hres1_glue]
          · have h1 := hweight_res2 (S ::ₘ T ::ₘ 0) ⟨v, Or.inl hvB⟩
            have h2 := hweight_res2 (S' ::ₘ T' ::ₘ 0) ⟨v, Or.inl hvB⟩
            rw [← h1, ← h2]
            simpa [S', T', hres2_glue] using
              (congrArg (fun f => f (some (⟨v, Or.inl hvB⟩ : ↥(B ∪ C)))) hwUV).symm
    rcases hagree with hdir | hsw
    · obtain ⟨h1, h2, hwG⟩ := hpair_step P' Q' (fun c hc => (hdir c hc).1) (fun c hc => (hdir c hc).2) hwp.symm
      exact ⟨_, h1, h2, Relation.EqvGen.rel _ _ ⟨S, T, _, _, rm, hwG, rfl, rfl⟩⟩
    · have hwp' : weight (Q' ::ₘ P' ::ₘ 0) = weight (res₂ S ::ₘ res₂ T ::ₘ 0) := by
        rw [Multiset.cons_swap]; exact hwp.symm
      obtain ⟨h1, h2, hwG⟩ := hpair_step Q' P' (fun c hc => (hsw c hc).2) (fun c hc => (hsw c hc).1) hwp'
      exact ⟨_, by rw [h1, Multiset.cons_swap], h2,
        Relation.EqvGen.rel _ _ ⟨S, T, _, _, rm, hwG, rfl, rfl⟩⟩
  have hfiber : ∀ n : ℕ, ∀ m₁ m₂ : Multiset (StableSet G),
      m₁.card = n → m₁.map res₁ = m₂.map res₁ → m₁.map res₂ = m₂.map res₂ →
      Relation.EqvGen (QuadStep G) m₁ m₂ := by
    intro n
    induction n with
    | zero =>
      intro m₁ m₂ hc1 hm1 _
      have hm1z : m₁ = 0 := Multiset.card_eq_zero.mp hc1
      have hc2 : m₂.card = 0 := by
        have := congrArg Multiset.card hm1
        simp [hm1z] at this
        exact this.symm
      rw [hm1z, Multiset.card_eq_zero.mp hc2]
      exact Relation.EqvGen.refl 0
    | succ n ih =>
      intro m₁ m₂ hc1 hm1 hm2
      have hne : m₁ ≠ 0 := by intro h; rw [h] at hc1; simp at hc1
      obtain ⟨S, hSm1⟩ := Multiset.exists_mem_of_ne_zero hne
      set r₁ := m₁.erase S
      have hm1_eq : m₁ = S ::ₘ r₁ := (Multiset.cons_erase hSm1).symm
      rw [hm1_eq] at hc1 hm1 hm2 ⊢
      have hcr1 : r₁.card = n := by simp at hc1; omega
      have hS1 : res₁ S ∈ m₂.map res₁ := by rw [← hm1]; simp
      obtain ⟨T, hTm2, hTS1⟩ := Multiset.mem_map.mp hS1
      set r₂ := m₂.erase T
      have hm2_eq : m₂ = T ::ₘ r₂ := (Multiset.cons_erase hTm2).symm
      by_cases hST : T = S
      · subst hST
        rw [hm2_eq] at hm1 hm2 ⊢
        simp only [Multiset.map_cons, Multiset.cons_inj_right] at hm1 hm2
        exact eqvGen_cons T (ih r₁ r₂ hcr1 hm1 hm2)
      · have hS2 : res₂ S ∈ m₂.map res₂ := by rw [← hm2]; simp
        obtain ⟨U, hUm2, hUS2⟩ := Multiset.mem_map.mp hS2
        have hUT : U ≠ T := by
          intro heq
          rw [heq] at hUS2
          exact hST (hres_inj T S hTS1 hUS2)
        have hUr2 : U ∈ r₂ := (Multiset.mem_erase_of_ne hUT).mpr hUm2
        set r₂' := r₂.erase U
        have hm2_eq' : m₂ = T ::ₘ U ::ₘ r₂' := by
          rw [hm2_eq, (Multiset.cons_erase hUr2).symm]
        have hUT_agree : ∀ c (hc : c ∈ C),
            (⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ (res₁ U).1 ↔
            (⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ (res₂ T).1 := by
          intro c hc
          have h1 : c ∈ T.1 ↔ c ∈ S.1 := by
            have := congrArg (fun X => (⟨c, Or.inr hc⟩ : ↥(A ∪ C)) ∈ X.1) hTS1
            simpa [res₁] using this
          have h2 : c ∈ U.1 ↔ c ∈ S.1 := by
            have := congrArg (fun X => (⟨c, Or.inr hc⟩ : ↥(B ∪ C)) ∈ X.1) hUS2
            simpa [res₂] using this
          simp only [res₁, res₂, Finset.mem_preimage]
          exact h2.trans h1.symm
        let W : StableSet G := glue (res₁ U) (res₂ T) hUT_agree
        have hW1 : res₁ W = res₁ U := hres1_glue _ _ hUT_agree
        have hW2 : res₂ W = res₂ T := hres2_glue _ _ hUT_agree
        have hw_swap : weight (T ::ₘ U ::ₘ 0) = weight (S ::ₘ W ::ₘ 0) := by
          ext z
          cases z with
          | none => simp [weight_none]
          | some v =>
            have hvU : v ∈ A ∪ C ∪ B := by rw [hunion]; trivial
            rcases hvU with hvAC | hvB
            · rw [← hweight_res1 (T ::ₘ U ::ₘ 0) ⟨v, hvAC⟩,
                  ← hweight_res1 (S ::ₘ W ::ₘ 0) ⟨v, hvAC⟩]
              simp [hTS1, hW1]
            · rw [← hweight_res2 (T ::ₘ U ::ₘ 0) ⟨v, Or.inl hvB⟩,
                  ← hweight_res2 (S ::ₘ W ::ₘ 0) ⟨v, Or.inl hvB⟩]
              simp only [Multiset.map_cons, Multiset.map_zero, hUS2, hW2]
              rw [Multiset.cons_swap]
        have hstep : Relation.EqvGen (QuadStep G) (S ::ₘ W ::ₘ r₂') m₂ := by
          rw [hm2_eq']
          exact Relation.EqvGen.rel _ _ ⟨S, W, T, U, r₂', hw_swap.symm, rfl, rfl⟩
        have hm1' : r₁.map res₁ = (W ::ₘ r₂').map res₁ := by
          rw [hm2_eq'] at hm1
          simp only [Multiset.map_cons, hTS1, hW1, Multiset.cons_inj_right] at hm1 ⊢
          exact hm1
        have hm2' : r₁.map res₂ = (W ::ₘ r₂').map res₂ := by
          rw [hm2_eq'] at hm2
          simp only [Multiset.map_cons, hUS2, hW2] at hm2 ⊢
          rw [Multiset.cons_swap (res₂ T) (res₂ S)] at hm2
          exact (Multiset.cons_inj_right (res₂ S)).mp hm2
        exact Relation.EqvGen.trans _ _ _ (eqvGen_cons S (ih r₁ (W ::ₘ r₂') hcr1 hm1' hm2')) hstep
  rw [quad_iff_eqvGen] at hQ1 hQ2 ⊢
  intro m₁ m₂ hw
  have heq1 : Relation.EqvGen (QuadStep G₁) (m₁.map res₁) (m₂.map res₁) :=
    hQ1 _ _ (hweight_eq_map1 hw)
  obtain ⟨m₁', hm1'_1, hm1'_2, hrel1⟩ :=
    (eqvGen_lift (fun m => m.map res₁) (fun m => m.map res₂) hstep1
      (fun x y m hxy => hstep1 y x m (quadStep_symm hxy)) heq1 m₁).1 rfl
  have hw' : weight (m₁'.map res₂) = weight (m₂.map res₂) := by
    rw [hm1'_2]; exact hweight_eq_map2 hw
  have heq2 : Relation.EqvGen (QuadStep G₂) (m₁'.map res₂) (m₂.map res₂) := hQ2 _ _ hw'
  obtain ⟨m₁'', hm1''_2, hm1''_1, hrel2⟩ :=
    (eqvGen_lift (fun m => m.map res₂) (fun m => m.map res₁) hstep2
      (fun x y m hxy => hstep2 y x m (quadStep_symm hxy)) heq2 m₁').1 rfl
  have hrel3 : Relation.EqvGen (QuadStep G) m₁'' m₂ :=
    hfiber m₁''.card m₁'' m₂ rfl (hm1''_1.trans hm1'_1) hm1''_2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hrel1 hrel2) hrel3

private theorem universal_reduces {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (huniv : ∀ w : V, w ≠ v → G.Adj v w)
    (hQ : IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) (G.induce ({v}ᶜ : Set V)))) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let singV : StableSet G := ⟨{v}, by simp⟩
  let emb : StableSet H → StableSet G := fun T =>
    ⟨T.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact T.2 hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj⟩
  let res : StableSet G → StableSet H := fun S =>
    ⟨S.1.preimage Subtype.val Subtype.val_injective.injOn, by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_preimage] at hx hy
      exact S.2 hx hy (fun h => hxy (Subtype.ext h)) hadj⟩
  have hemb_notMem : ∀ T : StableSet H, v ∉ (emb T).1 := by
    intro T hv
    rw [Finset.mem_map] at hv
    obtain ⟨x, _, hx⟩ := hv
    exact x.2 hx
  have hemb_res : ∀ S : StableSet G, v ∉ S.1 → emb (res S) = S := by
    intro S hv
    apply Subtype.ext; ext w
    simp only [emb, res, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hw
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      exact ⟨⟨w, hne⟩, hw, rfl⟩
  have heq_sing : ∀ S : StableSet G, v ∈ S.1 → S = singV := by
    intro S hv
    apply Subtype.ext; ext w
    simp only [singV, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hne
      exact S.2 hv hw (Ne.symm hne) (huniv w hne)
    · rintro rfl; exact hv
  have hweight_emb : ∀ (m : Multiset (StableSet H)) (x : ↥({v}ᶜ : Set V)),
      weight (m.map emb) (some x.1) = weight m (some x) := by
    intro m x
    simp only [weight_some, Multiset.filter_map, Multiset.card_map]
    refine congrArg Multiset.card (Multiset.filter_congr fun T _ => ?_)
    simp only [emb, Function.comp, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hmap_step : ∀ {x y : Multiset (StableSet H)}, Relation.EqvGen (QuadStep H) x y →
      Relation.EqvGen (QuadStep G) (x.map emb) (y.map emb) := by
    intro x y h
    induction h with
    | rel a b hab =>
      obtain ⟨T₁, T₂, T₁', T₂', r, hwt, rfl, rfl⟩ := hab
      have hwg : weight (emb T₁ ::ₘ emb T₂ ::ₘ 0) = weight (emb T₁' ::ₘ emb T₂' ::ₘ 0) := by
        ext z
        cases z with
        | none => simp [weight_none]
        | some w =>
          by_cases hwv : w = v
          · subst hwv
            rw [weight_pair_some, weight_pair_some]
            simp [hemb_notMem]
          · have h1 := hweight_emb (T₁ ::ₘ T₂ ::ₘ 0) ⟨w, hwv⟩
            have h2 := hweight_emb (T₁' ::ₘ T₂' ::ₘ 0) ⟨w, hwv⟩
            simpa using h1.trans ((congrArg (fun f => f (some ⟨w, hwv⟩)) hwt).trans h2.symm)
      exact Relation.EqvGen.rel _ _ ⟨emb T₁, emb T₂, emb T₁', emb T₂', r.map emb, hwg, by simp, by simp⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  rw [quad_iff_eqvGen] at hQ ⊢
  intro m₁ m₂ hw
  have hsplit : ∀ m : Multiset (StableSet G),
      m = Multiset.replicate (weight m (some v)) singV + ((m.filter fun S => v ∉ S.1).map res).map emb := by
    intro m
    have hf1 : m.filter (fun S => v ∈ S.1) = Multiset.replicate (weight m (some v)) singV := by
      rw [weight_some]
      exact Multiset.eq_replicate.mpr ⟨rfl, fun S hS => heq_sing S (Multiset.mem_filter.mp hS).2⟩
    have hf2 : ((m.filter fun S => v ∉ S.1).map res).map emb = m.filter (fun S => v ∉ S.1) := by
      rw [Multiset.map_map]
      calc (m.filter fun S => v ∉ S.1).map (emb ∘ res)
          = (m.filter fun S => v ∉ S.1).map id :=
            Multiset.map_congr rfl fun S hS => hemb_res S (Multiset.mem_filter.mp hS).2
        _ = m.filter fun S => v ∉ S.1 := Multiset.map_id _
    rw [← hf1, hf2]
    exact (Multiset.filter_add_not (fun S : StableSet G => v ∈ S.1) m).symm
  set r₁ := (m₁.filter fun S => v ∉ S.1).map res
  set r₂ := (m₂.filter fun S => v ∉ S.1).map res
  have hwr : weight r₁ = weight r₂ := by
    ext z
    cases z with
    | none =>
      have hc1 := congrArg Multiset.card (hsplit m₁)
      have hc2 := congrArg Multiset.card (hsplit m₂)
      simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_map] at hc1 hc2
      have hcard : m₁.card = m₂.card := by simpa [weight_none] using congrArg (fun f => f none) hw
      have hv : weight m₁ (some v) = weight m₂ (some v) := congrArg (fun f => f (some v)) hw
      have hcard1 : r₁.card = (m₁.filter fun S => v ∉ S.1).card := Multiset.card_map _ _
      have hcard2 : r₂.card = (m₂.filter fun S => v ∉ S.1).card := Multiset.card_map _ _
      rw [hv] at hc1
      simp only [weight_none]; omega
    | some x =>
      rw [← hweight_emb r₁ x, ← hweight_emb r₂ x]
      have h1 := congrArg (fun f => f (some x.1)) (congrArg weight (hsplit m₁))
      have h2 := congrArg (fun f => f (some x.1)) (congrArg weight (hsplit m₂))
      have hxne : x.1 ≠ v := x.2
      have hzrep : ∀ k : ℕ, weight (Multiset.replicate k singV) (some x.1) = 0 := by
        intro k
        have hnil : (Multiset.replicate k singV).filter (fun S => x.1 ∈ S.1) = 0 :=
          Multiset.filter_eq_nil.mpr fun S hS => by
            rw [Multiset.eq_of_mem_replicate hS]
            simp [singV, hxne]
        rw [weight_some, hnil]; rfl
      rw [weight_add, Finsupp.add_apply, hzrep, zero_add] at h1 h2
      rw [← h1, ← h2, hw]
  rw [hsplit m₁, hsplit m₂]
  have hv : weight m₁ (some v) = weight m₂ (some v) := congrArg (fun f => f (some v)) hw
  rw [hv]
  exact eqvGen_add_left _ (hmap_step (hQ r₁ r₂ hwr))

private theorem true_twin_reduces {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V)
    (huv : u ≠ v) (hadj : G.Adj u v)
    (htwin : ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hQ : IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) (G.induce ({v}ᶜ : Set V)))) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let u₀ : ↥({v}ᶜ : Set V) := ⟨u, huv⟩
  let collapse : StableSet G → StableSet H := fun S =>
    ⟨Finset.univ.filter (fun x : ↥({v}ᶜ : Set V) =>
      (x.1 = u ∧ (u ∈ S.1 ∨ v ∈ S.1)) ∨ (x.1 ≠ u ∧ x.1 ∈ S.1)), by
      intro x hx y hy hxy hxyadj
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hne_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      rcases hx.2 with ⟨hxu, hxor⟩ | ⟨hxu, hxS⟩
      · rcases hy.2 with ⟨hyu, _⟩ | ⟨hyu, hyS⟩
        · exact hne_val (hxu.trans hyu.symm)
        · rcases hxor with huS | hvS
          · exact S.2 huS hyS (hxu ▸ hne_val) (hxu ▸ hxyadj)
          · exact S.2 hvS hyS (Ne.symm y.2) ((htwin y.1 hyu y.2).mp (hxu ▸ hxyadj))
      · rcases hy.2 with ⟨hyu, hyor⟩ | ⟨_, hyS⟩
        · rcases hyor with huS | hvS
          · exact S.2 hxS huS (hyu ▸ hne_val) (hyu ▸ hxyadj)
          · exact S.2 hxS hvS x.2 ((htwin x.1 hxu x.2).mp (hyu ▸ hxyadj.symm)).symm
        · exact S.2 hxS hyS hne_val hxyadj⟩
  let embU : StableSet H → StableSet G := fun T =>
    ⟨T.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
      intro x hx y hy hxy hxyadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact T.2 hx' hy' (fun h => hxy (congrArg Subtype.val h)) hxyadj⟩
  let embV : StableSet H → StableSet G := fun T =>
    ⟨if u₀ ∈ T.1
     then insert v ((T.1.erase u₀).map ⟨Subtype.val, Subtype.val_injective⟩)
     else T.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
      intro x hx y hy hxy hxyadj
      rw [Finset.mem_coe] at hx hy
      by_cases huT : u₀ ∈ T.1
      · simp only [huT, ↓reduceIte, Finset.mem_insert, Finset.mem_map, Finset.mem_erase,
          Function.Embedding.coeFn_mk] at hx hy
        rcases hx with rfl | ⟨x', ⟨hxne, hxT⟩, rfl⟩
        · rcases hy with rfl | ⟨y', ⟨hyne, hyT⟩, rfl⟩
          · exact hxy rfl
          · have hyu : y'.1 ≠ u := fun h => hyne (Subtype.ext h)
            exact T.2 huT hyT (fun h => hyne h.symm) ((htwin y'.1 hyu y'.2).mpr hxyadj)
        · rcases hy with rfl | ⟨y', ⟨_, hyT⟩, rfl⟩
          · have hxu : x'.1 ≠ u := fun h => hxne (Subtype.ext h)
            exact T.2 hxT huT hxne ((htwin x'.1 hxu x'.2).mpr hxyadj.symm).symm
          · exact T.2 hxT hyT (fun h => hxy (congrArg Subtype.val h)) hxyadj
      · simp only [huT, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact T.2 hx' hy' (fun h => hxy (congrArg Subtype.val h)) hxyadj⟩
  have hmem_collapse : ∀ (S : StableSet G) (x : ↥({v}ᶜ : Set V)),
      x ∈ (collapse S).1 ↔ (x.1 = u ∧ (u ∈ S.1 ∨ v ∈ S.1)) ∨ (x.1 ≠ u ∧ x.1 ∈ S.1) := by
    intro S x; simp [collapse]
  have hmem_embU : ∀ (T : StableSet H) (w : V),
      w ∈ (embU T).1 ↔ ∃ hw : w ≠ v, (⟨w, hw⟩ : ↥({v}ᶜ : Set V)) ∈ T.1 := by
    intro T w
    simp only [embU, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    · rintro ⟨hw, hx⟩; exact ⟨⟨w, hw⟩, hx, rfl⟩
  have hmem_embV : ∀ (T : StableSet H) (w : V),
      w ∈ (embV T).1 ↔
        (u₀ ∈ T.1 ∧ w = v) ∨ (∃ hw : w ≠ v, (w ≠ u ∨ u₀ ∉ T.1) ∧ (⟨w, hw⟩ : ↥({v}ᶜ : Set V)) ∈ T.1) := by
    intro T w
    by_cases huT : u₀ ∈ T.1
    · simp only [embV, huT, ↓reduceIte, Finset.mem_insert, Finset.mem_map, Finset.mem_erase,
        Function.Embedding.coeFn_mk, true_and, not_true_eq_false, or_false]
      constructor
      · rintro (rfl | ⟨x, ⟨hxne, hxT⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨x.2, fun h => hxne (Subtype.ext h), hxT⟩
      · rintro (rfl | ⟨hw, hne, hxT⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨w, hw⟩, ⟨fun h => hne (congrArg Subtype.val h), hxT⟩, rfl⟩
    · simp only [embV, huT, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk, false_and,
        false_or, not_false_eq_true, or_true, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
      · rintro ⟨hw, hx⟩; exact ⟨⟨w, hw⟩, hx, rfl⟩
  have hcol_embU : ∀ T : StableSet H, collapse (embU T) = T := by
    intro T; apply Subtype.ext; ext x
    rw [hmem_collapse]
    by_cases hxu : x.1 = u
    · have hxeq : x = u₀ := Subtype.ext hxu
      subst hxeq
      simp [hmem_embU, u₀, huv]
    · simp only [hxu, hmem_embU, false_and, false_or]
      exact ⟨fun ⟨_, hw, h⟩ => by
        have heq : (⟨x.1, hw⟩ : _) = x := Subtype.ext rfl
        rwa [heq] at h, fun h => ⟨hxu, x.2, h⟩⟩
  have hcol_embV : ∀ T : StableSet H, collapse (embV T) = T := by
    intro T; apply Subtype.ext; ext x
    rw [hmem_collapse]
    by_cases hxu : x.1 = u
    · have hxeq : x = u₀ := Subtype.ext hxu
      subst hxeq
      by_cases huT : u₀ ∈ T.1 <;> simp [hmem_embV, huT, u₀, huv]
    · simp only [hxu, hmem_embV, false_and, false_or, ne_eq, not_false_eq_true, true_or, true_and]
      constructor
      · rintro (⟨_, hxv⟩ | ⟨_, h⟩)
        · exact absurd hxv x.2
        · simpa using h
      · intro h; exact Or.inr ⟨x.2, h⟩
  have hv_embU : ∀ T : StableSet H, v ∉ (embU T).1 := by
    intro T hv; rw [hmem_embU] at hv; exact hv.1 rfl
  have hv_embV : ∀ T : StableSet H, v ∈ (embV T).1 ↔ u₀ ∈ T.1 := by
    intro T; rw [hmem_embV]; simp
  have hu_embU : ∀ T : StableSet H, u ∈ (embU T).1 ↔ u₀ ∈ T.1 := by
    intro T; rw [hmem_embU]; simp [huv, u₀]
  have hu_embV : ∀ T : StableSet H, u ∉ (embV T).1 := by
    intro T hu; rw [hmem_embV] at hu
    rcases hu with ⟨_, h⟩ | ⟨_, hne, hx⟩
    · exact huv h
    · rcases hne with h | h
      · exact h rfl
      · exact h hx
  have hnot_both : ∀ S : StableSet G, ¬ (u ∈ S.1 ∧ v ∈ S.1) := by
    intro S ⟨huS, hvS⟩; exact S.2 huS hvS huv hadj
  have heq_emb : ∀ S : StableSet G,
      (v ∉ S.1 ∧ S = embU (collapse S)) ∨ (v ∈ S.1 ∧ S = embV (collapse S)) := by
    intro S
    by_cases hvS : v ∈ S.1
    · right; refine ⟨hvS, ?_⟩
      have huS : u ∉ S.1 := fun h => hnot_both S ⟨h, hvS⟩
      have hu0 : u₀ ∈ (collapse S).1 := by rw [hmem_collapse]; exact Or.inl ⟨rfl, Or.inr hvS⟩
      apply Subtype.ext; ext w
      rw [hmem_embV]
      by_cases hwv : w = v
      · subst hwv; simp [hvS, hu0]
      · by_cases hwu : w = u
        · subst hwu; simp [huS, hwv, hu0]
        · simp [hwv, hwu, hmem_collapse]
    · left; refine ⟨hvS, ?_⟩
      apply Subtype.ext; ext w
      rw [hmem_embU]
      by_cases hwv : w = v
      · subst hwv; simp [hvS]
      · by_cases hwu : w = u
        · subst hwu; simp [hwv, hmem_collapse, hvS]
        · simp [hwv, hwu, hmem_collapse]
  have hweight_col_u0 : ∀ m : Multiset (StableSet G),
      weight (m.map collapse) (some u₀) = weight m (some u) + weight m (some v) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp [weight_zero]
    | cons S m ih =>
      simp only [Multiset.map_cons, weight_some, Multiset.filter_cons] at ih ⊢
      have hu0_iff : u₀ ∈ (collapse S).1 ↔ u ∈ S.1 ∨ v ∈ S.1 := by
        rw [hmem_collapse]; simp [u₀]
      have hnb := hnot_both S
      by_cases huS : u ∈ S.1 <;> by_cases hvS : v ∈ S.1 <;>
        simp [hu0_iff, huS, hvS] at hnb ih ⊢ <;> omega
  have hweight_col_other : ∀ (m : Multiset (StableSet G)) (x : ↥({v}ᶜ : Set V)),
      x.1 ≠ u → weight (m.map collapse) (some x) = weight m (some x.1) := by
    intro m x hxu
    simp only [weight_some, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun S _ => by simp [hmem_collapse, hxu])
  have hw_pair_eq : ∀ (S₁ S₂ S₁' S₂' : StableSet G),
      weight (collapse S₁ ::ₘ collapse S₂ ::ₘ 0) = weight (collapse S₁' ::ₘ collapse S₂' ::ₘ 0) →
      (if v ∈ S₁.1 then 1 else 0) + (if v ∈ S₂.1 then 1 else 0) =
        (if v ∈ S₁'.1 then 1 else 0) + (if v ∈ S₂'.1 then 1 else 0) →
      weight (S₁ ::ₘ S₂ ::ₘ 0) = weight (S₁' ::ₘ S₂' ::ₘ 0) := by
    intro S₁ S₂ S₁' S₂' hwc hvs
    ext z
    cases z with
    | none => simp [weight_none]
    | some w =>
      by_cases hwv : w = v
      · subst hwv; rw [weight_pair_some, weight_pair_some]; exact hvs
      · by_cases hwu : w = u
        · subst hwu
          have h1 := hweight_col_u0 (S₁ ::ₘ S₂ ::ₘ 0)
          have h2 := hweight_col_u0 (S₁' ::ₘ S₂' ::ₘ 0)
          simp only [Multiset.map_cons, Multiset.map_zero] at h1 h2
          have hcu : weight (collapse S₁ ::ₘ collapse S₂ ::ₘ 0) (some u₀) =
              weight (collapse S₁' ::ₘ collapse S₂' ::ₘ 0) (some u₀) :=
            congrArg (fun f => f (some u₀)) hwc
          have hvs' : weight (S₁ ::ₘ S₂ ::ₘ 0) (some v) = weight (S₁' ::ₘ S₂' ::ₘ 0) (some v) := by
            rw [weight_pair_some, weight_pair_some]; exact hvs
          omega
        · have h1 := hweight_col_other (S₁ ::ₘ S₂ ::ₘ 0) ⟨w, hwv⟩ hwu
          have h2 := hweight_col_other (S₁' ::ₘ S₂' ::ₘ 0) ⟨w, hwv⟩ hwu
          simp only [Multiset.map_cons, Multiset.map_zero] at h1 h2
          rw [← h1, ← h2, hwc]
  have hlift : ∀ x y (m : Multiset (StableSet G)), QuadStep H x y → m.map collapse = x →
      ∃ m', m'.map collapse = y ∧ weight m' (some v) = weight m (some v) ∧
        Relation.EqvGen (QuadStep G) m m' := by
    rintro x y m ⟨T₁, T₂, T₁', T₂', r, hwt, rfl, rfl⟩ hm
    obtain ⟨S₁, m1, rfl, hS₁, hm1⟩ := multiset_map_cons_eq hm
    obtain ⟨S₂, rm, rfl, hS₂, hrm⟩ := multiset_map_cons_eq hm1
    have hdu : (if u₀ ∈ T₁.1 then 1 else 0) + (if u₀ ∈ T₂.1 then 1 else 0) =
        (if u₀ ∈ T₁'.1 then 1 else 0) + (if u₀ ∈ T₂'.1 then 1 else 0) := by
      have := congrArg (fun f => f (some u₀)) hwt
      rwa [weight_pair_some, weight_pair_some] at this
    have hc_le : (if v ∈ S₁.1 then 1 else 0) + (if v ∈ S₂.1 then 1 else 0) ≤
        (if u₀ ∈ T₁.1 then 1 else 0) + (if u₀ ∈ T₂.1 then 1 else 0) := by
      have h1 : v ∈ S₁.1 → u₀ ∈ T₁.1 := fun hv => by rw [← hS₁, hmem_collapse]; exact Or.inl ⟨rfl, Or.inr hv⟩
      have h2 : v ∈ S₂.1 → u₀ ∈ T₂.1 := fun hv => by rw [← hS₂, hmem_collapse]; exact Or.inl ⟨rfl, Or.inr hv⟩
      have h1' : (if v ∈ S₁.1 then 1 else 0) ≤ (if u₀ ∈ T₁.1 then 1 else 0) := by
        split_ifs with a b
        · exact le_rfl
        · exact absurd (h1 a) b
        · exact Nat.zero_le _
        · exact le_rfl
      have h2' : (if v ∈ S₂.1 then 1 else 0) ≤ (if u₀ ∈ T₂.1 then 1 else 0) := by
        split_ifs with a b
        · exact le_rfl
        · exact absurd (h2 a) b
        · exact Nat.zero_le _
        · exact le_rfl
      omega
    have hfinish : ∀ (S₁' S₂' : StableSet G),
        collapse S₁' = T₁' → collapse S₂' = T₂' →
        (if v ∈ S₁.1 then 1 else 0) + (if v ∈ S₂.1 then 1 else 0) =
          (if v ∈ S₁'.1 then 1 else 0) + (if v ∈ S₂'.1 then 1 else 0) →
        ∃ m', m'.map collapse = T₁' ::ₘ T₂' ::ₘ r ∧
          weight m' (some v) = weight (S₁ ::ₘ S₂ ::ₘ rm) (some v) ∧
          Relation.EqvGen (QuadStep G) (S₁ ::ₘ S₂ ::ₘ rm) m' := by
      intro S₁' S₂' hc1 hc2 hv_eq
      have hwc' : weight (collapse S₁ ::ₘ collapse S₂ ::ₘ 0) =
          weight (collapse S₁' ::ₘ collapse S₂' ::ₘ 0) := by
        rw [hS₁, hS₂, hc1, hc2]; exact hwt
      have hwg := hw_pair_eq S₁ S₂ S₁' S₂' hwc' hv_eq
      refine ⟨S₁' ::ₘ S₂' ::ₘ rm, by simp [hc1, hc2, hrm], ?_,
        Relation.EqvGen.rel _ _ ⟨S₁, S₂, S₁', S₂', rm, hwg, rfl, rfl⟩⟩
      have hw_add1 : weight (S₁' ::ₘ S₂' ::ₘ rm) (some v) =
          weight (S₁' ::ₘ S₂' ::ₘ 0) (some v) + weight rm (some v) := by
        have := congrArg (fun f => f (some v)) (weight_add (S₁' ::ₘ S₂' ::ₘ 0) rm)
        simpa using this
      have hw_add2 : weight (S₁ ::ₘ S₂ ::ₘ rm) (some v) =
          weight (S₁ ::ₘ S₂ ::ₘ 0) (some v) + weight rm (some v) := by
        have := congrArg (fun f => f (some v)) (weight_add (S₁ ::ₘ S₂ ::ₘ 0) rm)
        simpa using this
      rw [hw_add1, hw_add2, weight_pair_some, weight_pair_some, hv_eq]
    have hdu_ge : (if v ∈ S₁.1 then 1 else 0) + (if v ∈ S₂.1 then 1 else 0) ≤
        (if u₀ ∈ T₁'.1 then 1 else 0) + (if u₀ ∈ T₂'.1 then 1 else 0) :=
      hdu ▸ hc_le
    by_cases hv1 : v ∈ S₁.1 <;> by_cases hv2 : v ∈ S₂.1
    · have hu1' : u₀ ∈ T₁'.1 := by
        by_contra h; simp only [hv1, hv2, h, ↓reduceIte] at hdu_ge
        split_ifs at hdu_ge <;> omega
      have hu2' : u₀ ∈ T₂'.1 := by
        by_contra h; simp only [hv1, hv2, h, hu1', ↓reduceIte] at hdu_ge; omega
      exact hfinish (embV T₁') (embV T₂') (hcol_embV T₁') (hcol_embV T₂')
        (by simp [hv1, hv2, hv_embV, hu1', hu2'])
    · by_cases hu1' : u₀ ∈ T₁'.1
      · exact hfinish (embV T₁') (embU T₂') (hcol_embV T₁') (hcol_embU T₂')
          (by simp [hv1, hv2, hv_embV, hv_embU, hu1'])
      · have hu2' : u₀ ∈ T₂'.1 := by
          by_contra h; simp only [hv1, hv2, hu1', h, ↓reduceIte] at hdu_ge; omega
        exact hfinish (embU T₁') (embV T₂') (hcol_embU T₁') (hcol_embV T₂')
          (by simp [hv1, hv2, hv_embU, hv_embV, hu2'])
    · by_cases hu1' : u₀ ∈ T₁'.1
      · exact hfinish (embV T₁') (embU T₂') (hcol_embV T₁') (hcol_embU T₂')
          (by simp [hv1, hv2, hv_embV, hv_embU, hu1'])
      · have hu2' : u₀ ∈ T₂'.1 := by
          by_contra h; simp only [hv1, hv2, hu1', h, ↓reduceIte] at hdu_ge; omega
        exact hfinish (embU T₁') (embV T₂') (hcol_embU T₁') (hcol_embV T₂')
          (by simp [hv1, hv2, hv_embU, hv_embV, hu2'])
    · exact hfinish (embU T₁') (embU T₂') (hcol_embU T₁') (hcol_embU T₂')
        (by simp [hv1, hv2, hv_embU])
  have hfiber : ∀ n : ℕ, ∀ m₁ m₂ : Multiset (StableSet G),
      m₁.card = n → m₁.map collapse = m₂.map collapse →
      weight m₁ (some v) = weight m₂ (some v) →
      Relation.EqvGen (QuadStep G) m₁ m₂ := by
    intro n
    induction n with
    | zero =>
      intro m₁ m₂ hc1 hm _
      have hm1z : m₁ = 0 := Multiset.card_eq_zero.mp hc1
      have hc2 : m₂.card = 0 := by
        have := congrArg Multiset.card hm
        simp [hm1z] at this; exact this.symm
      rw [hm1z, Multiset.card_eq_zero.mp hc2]
      exact Relation.EqvGen.refl 0
    | succ n ih =>
      intro m₁ m₂ hc1 hm hv
      have hne : m₁ ≠ 0 := by intro h; rw [h] at hc1; simp at hc1
      obtain ⟨S, hSm1⟩ := Multiset.exists_mem_of_ne_zero hne
      set r₁ := m₁.erase S
      have hm1_eq : m₁ = S ::ₘ r₁ := (Multiset.cons_erase hSm1).symm
      rw [hm1_eq] at hc1 hm hv ⊢
      have hcr1 : r₁.card = n := by simp at hc1; omega
      have hSm2 : collapse S ∈ m₂.map collapse := by rw [← hm]; simp
      obtain ⟨T, hTm2, hTcol⟩ := Multiset.mem_map.mp hSm2
      set r₂ := m₂.erase T
      have hm2_eq : m₂ = T ::ₘ r₂ := (Multiset.cons_erase hTm2).symm
      by_cases hST : T = S
      · subst hST
        rw [hm2_eq] at hm hv ⊢
        simp only [Multiset.map_cons, Multiset.cons_inj_right] at hm
        have hvr : weight r₁ (some v) = weight r₂ (some v) := by
          simp only [weight_some, Multiset.filter_cons] at hv ⊢
          by_cases hvT : v ∈ T.1 <;> simp only [hvT, ↓reduceIte, Multiset.card_add,
            Multiset.card_singleton, zero_add] at hv <;> omega
        exact eqvGen_cons T (ih r₁ r₂ hcr1 hm hvr)
      · rw [hm2_eq] at hm hv ⊢
        simp only [Multiset.map_cons, hTcol, Multiset.cons_inj_right] at hm
        rcases heq_emb S with ⟨hvS, hSeq⟩ | ⟨hvS, hSeq⟩
        · have hvT : v ∈ T.1 := by
            by_contra hn
            rcases heq_emb T with ⟨_, hTeq⟩ | ⟨h, _⟩
            · rw [hTcol] at hTeq; exact hST (hTeq.trans hSeq.symm)
            · exact hn h
          have hTeq : T = embV (collapse S) := by
            rcases heq_emb T with ⟨hn, _⟩ | ⟨_, hTeq⟩
            · exact absurd hvT hn
            · rwa [hTcol] at hTeq
          have hu0S : u₀ ∈ (collapse S).1 := by
            rw [← hv_embV, ← hTeq]; exact hvT
          have huS : u ∈ S.1 := by rw [hSeq, hu_embU]; exact hu0S
          have huT : u ∉ T.1 := by rw [hTeq]; exact hu_embV _
          have hu_eq : weight (S ::ₘ r₁) (some u) = weight (T ::ₘ r₂) (some u) := by
            have h1 := hweight_col_u0 (S ::ₘ r₁)
            have h2 := hweight_col_u0 (T ::ₘ r₂)
            have hcm : (S ::ₘ r₁).map collapse = (T ::ₘ r₂).map collapse := by
              simp [hTcol, hm]
            rw [hcm] at h1
            omega
          have hpos_u : 0 < weight r₂ (some u) := by
            simp only [weight_some, Multiset.filter_cons, huS, huT, ↓reduceIte,
              Multiset.card_add, Multiset.card_singleton, zero_add] at hu_eq ⊢
            omega
          rw [weight_some, Multiset.card_pos_iff_exists_mem] at hpos_u
          obtain ⟨U, hU⟩ := hpos_u
          obtain ⟨hUr2, huU⟩ := Multiset.mem_filter.mp hU
          have hvU : v ∉ U.1 := fun h => hnot_both U ⟨huU, h⟩
          have hu0U : u₀ ∈ (collapse U).1 := by rw [hmem_collapse]; exact Or.inl ⟨rfl, Or.inl huU⟩
          set r₂' := r₂.erase U
          have hr2_eq : r₂ = U ::ₘ r₂' := (Multiset.cons_erase hUr2).symm
          let U' : StableSet G := embV (collapse U)
          have hU'col : collapse U' = collapse U := hcol_embV _
          have hU'v : v ∈ U'.1 := (hv_embV _).mpr hu0U
          have hw_swap : weight (S ::ₘ U' ::ₘ 0) = weight (T ::ₘ U ::ₘ 0) :=
            hw_pair_eq S U' T U (by simp [hTcol, hU'col])
              (by simp [hvS, hU'v, hvT, hvU])
          have hstep : Relation.EqvGen (QuadStep G) (S ::ₘ U' ::ₘ r₂') (T ::ₘ U ::ₘ r₂') :=
            Relation.EqvGen.rel _ _ ⟨S, U', T, U, r₂', hw_swap, rfl, rfl⟩
          have hm' : r₁.map collapse = (U' ::ₘ r₂').map collapse := by
            rw [hr2_eq] at hm; simpa [hU'col] using hm
          have hv' : weight r₁ (some v) = weight (U' ::ₘ r₂') (some v) := by
            rw [hr2_eq] at hv
            simp only [weight_some, Multiset.filter_cons, hvS, hvT, hvU, hU'v, ↓reduceIte,
              Multiset.card_add, Multiset.card_singleton, zero_add] at hv ⊢
            omega
          rw [hr2_eq]
          exact Relation.EqvGen.trans _ _ _ (eqvGen_cons S (ih r₁ (U' ::ₘ r₂') hcr1 hm' hv')) hstep
        · have hvT : v ∉ T.1 := by
            intro h
            rcases heq_emb T with ⟨hn, _⟩ | ⟨_, hTeq⟩
            · exact hn h
            · rw [hTcol] at hTeq; exact hST (hTeq.trans hSeq.symm)
          have hpos_v : 0 < weight r₂ (some v) := by
            simp only [weight_some, Multiset.filter_cons, hvS, hvT, ↓reduceIte,
              Multiset.card_add, Multiset.card_singleton, zero_add] at hv ⊢
            omega
          rw [weight_some, Multiset.card_pos_iff_exists_mem] at hpos_v
          obtain ⟨U, hU⟩ := hpos_v
          obtain ⟨hUr2, hvU⟩ := Multiset.mem_filter.mp hU
          have hu0U : u₀ ∈ (collapse U).1 := by rw [hmem_collapse]; exact Or.inl ⟨rfl, Or.inr hvU⟩
          set r₂' := r₂.erase U
          have hr2_eq : r₂ = U ::ₘ r₂' := (Multiset.cons_erase hUr2).symm
          let U' : StableSet G := embU (collapse U)
          have hU'col : collapse U' = collapse U := hcol_embU _
          have hU'v : v ∉ U'.1 := hv_embU _
          have hw_swap : weight (S ::ₘ U' ::ₘ 0) = weight (T ::ₘ U ::ₘ 0) :=
            hw_pair_eq S U' T U (by simp [hTcol, hU'col])
              (by simp [hvS, hU'v, hvT, hvU])
          have hstep : Relation.EqvGen (QuadStep G) (S ::ₘ U' ::ₘ r₂') (T ::ₘ U ::ₘ r₂') :=
            Relation.EqvGen.rel _ _ ⟨S, U', T, U, r₂', hw_swap, rfl, rfl⟩
          have hm' : r₁.map collapse = (U' ::ₘ r₂').map collapse := by
            rw [hr2_eq] at hm; simpa [hU'col] using hm
          have hv' : weight r₁ (some v) = weight (U' ::ₘ r₂') (some v) := by
            rw [hr2_eq] at hv
            simp only [weight_some, Multiset.filter_cons, hvS, hvT, hvU, hU'v, ↓reduceIte,
              Multiset.card_add, Multiset.card_singleton, zero_add] at hv ⊢
            omega
          rw [hr2_eq]
          exact Relation.EqvGen.trans _ _ _ (eqvGen_cons S (ih r₁ (U' ::ₘ r₂') hcr1 hm' hv')) hstep
  rw [quad_iff_eqvGen] at hQ ⊢
  intro m₁ m₂ hw
  have hwc : weight (m₁.map collapse) = weight (m₂.map collapse) := by
    ext z
    cases z with
    | none =>
      simp only [weight_none, Multiset.card_map]
      simpa [weight_none] using congrArg (fun f => f none) hw
    | some x =>
      by_cases hxu : x.1 = u
      · have hxeq : x = u₀ := Subtype.ext hxu
        subst hxeq
        rw [hweight_col_u0, hweight_col_u0, hw]
      · rw [hweight_col_other m₁ x hxu, hweight_col_other m₂ x hxu, hw]
  have heqH := hQ _ _ hwc
  obtain ⟨m₁', hm1'_col, hm1'_v, hrel1⟩ :=
    (eqvGen_lift (fun m => m.map collapse) (fun m => weight m (some v)) hlift
      (fun x y m hxy => hlift y x m (quadStep_symm hxy)) heqH m₁).1 rfl
  have hrel2 := hfiber m₁'.card m₁' m₂ rfl hm1'_col (hm1'_v.trans (congrArg (fun f => f (some v)) hw))
  exact Relation.EqvGen.trans _ _ _ hrel1 hrel2

end Reductions

/-! ### Part 5: Hereditary closure and basic properties of minimal counterexamples -/

section Structure

private lemma colorable_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} (h : G.Colorable n) : H.Colorable n :=
  ⟨h.some.comp e.symm.toHom⟩

private lemma chromaticNumber_eq_of_iso {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.chromaticNumber = H.chromaticNumber := by
  have hGfin : G.chromaticNumber ≠ ⊤ := by
    classical
    have := Fintype.ofFinite V
    intro htop
    have : G.chromaticNumber ≤ (Fintype.card V : ℕ∞) := by
      have hcol : G.Colorable (Fintype.card V) :=
        ⟨⟨Fintype.equivFin V, fun h => (Fintype.equivFin V).injective.ne (G.ne_of_adj h)⟩⟩
      exact hcol.chromaticNumber_le
    rw [htop] at this; exact not_lt_of_ge this (ENat.natCast_lt_top _)
  have hHfin : H.chromaticNumber ≠ ⊤ := by
    classical
    have := Fintype.ofFinite W
    have hcol : H.Colorable (Fintype.card W) :=
      ⟨⟨Fintype.equivFin W, fun h => (Fintype.equivFin W).injective.ne (H.ne_of_adj h)⟩⟩
    intro htop
    have := hcol.chromaticNumber_le
    rw [htop] at this; exact not_lt_of_ge this (ENat.natCast_lt_top _)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hGfin
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hHfin
  rw [← ha, ← hb]
  have hab : a ≤ b := by
    have h1 : H.Colorable b := SimpleGraph.chromaticNumber_le_iff_colorable.mp hb.symm.le
    have h2 : G.Colorable b := colorable_of_iso e.symm h1
    have h3 : (a : ℕ∞) ≤ b := ha.symm ▸ h2.chromaticNumber_le
    exact Nat.cast_le.mp h3
  have hba : b ≤ a := by
    have h1 : G.Colorable a := SimpleGraph.chromaticNumber_le_iff_colorable.mp ha.symm.le
    have h2 : H.Colorable a := colorable_of_iso e h1
    have h3 : (b : ℕ∞) ≤ a := hb.symm ▸ h2.chromaticNumber_le
    exact Nat.cast_le.mp h3
  exact congrArg Nat.cast (le_antisymm hab hba)

private lemma cliqueNum_eq_of_iso {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  have hle : ∀ {A B : Type} [Finite A] [Finite B] {G₁ : SimpleGraph A} {G₂ : SimpleGraph B},
      (G₁ ≃g G₂) → G₁.cliqueNum ≤ G₂.cliqueNum := by
    intro A B _ _ G₁ G₂ f
    obtain ⟨s, hs, hcard⟩ := G₁.exists_isNClique_cliqueNum
    have hs' : G₂.IsClique (s.map f.toEquiv.toEmbedding) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact f.map_adj_iff.mpr (hs hx' hy' (fun h => hxy (congrArg f h)))
    have := SimpleGraph.IsClique.card_le_cliqueNum (tc := hs')
    rwa [Finset.card_map, hcard] at this
  exact le_antisymm (hle e) (hle e.symm)

private lemma hereditary_perfect {V : Type} [Fintype V] {G : SimpleGraph V}
    (hperf : IsPerfectGraph G) (s : Set V) : IsPerfectGraph (G.induce s) := by
  intro t
  let t' : Set V := Subtype.val '' t
  let iso : (G.induce s).induce t ≃g G.induce t' :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, by rcases y.2 with ⟨z, _, hz⟩; exact hz ▸ z.2⟩,
         by rcases y.2 with ⟨z, hz, hze⟩; exact (Subtype.ext hze : z = ⟨y.1, by exact hze ▸ z.2⟩) ▸ hz⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [chromaticNumber_eq_of_iso iso, cliqueNum_eq_of_iso iso]
  exact hperf t'

private lemma hereditary_free {V : Type} [Fintype V] {G : SimpleGraph V}
    (hfree : ¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) (s : Set V) :
    ¬ HasOddHole (G.induce s) ∧ ¬ HasAntihole (G.induce s) ∧ ¬ HasOddStretcher (G.induce s) := by
  let e : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk, hodd, ⟨f⟩⟩; exact hfree.1 ⟨k, hk, hodd, ⟨e.comp f⟩⟩
  · rintro ⟨k, hk, ⟨f⟩⟩; exact hfree.2.1 ⟨k, hk, ⟨e.comp f⟩⟩
  · rintro ⟨a, b, c, ha, hb, hc, ⟨f⟩⟩; exact hfree.2.2 ⟨a, b, c, ha, hb, hc, ⟨e.comp f⟩⟩

private lemma three_le_cliqueNum {V : Type} [Fintype V] {G : SimpleGraph V}
    (hnbip : ¬ G.Colorable 2) (hperf : IsPerfectGraph G) : 3 ≤ G.cliqueNum := by
  have hu := hperf Set.univ
  have iso := SimpleGraph.induceUnivIso G
  rw [chromaticNumber_eq_of_iso iso, cliqueNum_eq_of_iso iso] at hu
  by_contra hlt
  have hle : G.chromaticNumber ≤ (2 : ℕ∞) := by
    rw [hu]; exact_mod_cast (show G.cliqueNum ≤ 2 by omega)
  exact hnbip (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)

private lemma card_ge_5 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hω : 3 ≤ G.cliqueNum)
    (hno_univ : ∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w)
    (hno_simp : ∀ v : V, ¬ G.IsClique (G.neighborSet v)) :
    5 ≤ Fintype.card V := by
  classical
  obtain ⟨t, ht, htcard⟩ := G.exists_isNClique_cliqueNum
  have htc : 3 ≤ t.card := by rw [htcard]; exact hω
  have hle : 3 ≤ Fintype.card V := by
    have := Finset.card_le_univ t; omega
  by_contra hlt
  have hcases : Fintype.card V = 3 ∨ Fintype.card V = 4 := by omega
  rcases hcases with h3 | h4
  · have htuniv : t = Finset.univ := Finset.eq_univ_of_card t (by have := Finset.card_le_univ t; omega)
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, _⟩ := hne
    obtain ⟨w, hne_wv, hnadj⟩ := hno_univ v
    exact hnadj (ht (by simp [htuniv]) (by simp [htuniv]) hne_wv.symm)
  · by_cases ht4 : t.card = 4
    · have htuniv : t = Finset.univ := Finset.eq_univ_of_card t (by omega)
      obtain ⟨v, _⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
      obtain ⟨w, hne_wv, hnadj⟩ := hno_univ v
      exact hnadj (ht (by simp [htuniv]) (by simp [htuniv]) hne_wv.symm)
    · have ht3 : t.card = 3 := by have := Finset.card_le_univ t; omega
      have hne_compl : tᶜ.Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl]; omega
      obtain ⟨d, hd⟩ := hne_compl
      rw [Finset.mem_compl] at hd
      have hsub : G.neighborSet d ⊆ (t : Set V) := by
        intro w hw
        have hwd : w ≠ d := (G.ne_of_adj hw).symm
        have hins : insert d t = Finset.univ :=
          Finset.eq_univ_of_card (insert d t) (by rw [Finset.card_insert_of_notMem hd, ht3, h4])
        have hwmem : w ∈ insert d t := by simp [hins]
        rw [Finset.mem_insert] at hwmem
        rcases hwmem with rfl | hwt
        · exact absurd rfl hwd
        · exact hwt
      exact hno_simp d (ht.subset hsub)

private lemma card_subtype_lt_of_notMem {V : Type} [Fintype V] {s : Set V}
    [Fintype ↥s] {b : V} (hb : b ∉ s) : Fintype.card ↥s < Fintype.card V :=
  Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := b)
    (fun ⟨x, hxb⟩ => by exact hb (hxb ▸ x.2))

end Structure

/-! ### Part 6: Remaining three atom classes (Meyniel inlined) -/

/-- Meyniel nonbipartite atom class (proved in Ohsugi-Shibata-Tsuchiya, arXiv:1911.12345). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
    5 ≤ Fintype.card V →
    3 ≤ G.cliqueNum →
    (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w) →
    (∀ v : V, ¬ G.IsClique (G.neighborSet v)) →
    (∀ C : Set V, G.IsClique C → ∀ A B : Set V, A.Nonempty → B.Nonempty →
      A ∩ B = ∅ → A ∪ B = Cᶜ → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    (∀ u v : V, u ≠ v → G.Adj u v →
      ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)) →
    (∀ (k : ℕ) (hk : 5 ≤ k), Odd k → ∀ f : Fin k → V, Function.Injective f →
      (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
      ∃ a₁ b₁ a₂ b₂ : Fin k,
        a₁ < b₁ ∧ a₁.val + 1 ≠ b₁.val ∧ ¬ (a₁.val = 0 ∧ b₁.val + 1 = k) ∧ G.Adj (f a₁) (f b₁) ∧
        a₂ < b₂ ∧ a₂.val + 1 ≠ b₂.val ∧ ¬ (a₂.val = 0 ∧ b₂.val + 1 = k) ∧ G.Adj (f a₂) (f b₂) ∧
        (a₁, b₁) ≠ (a₂, b₂)) →
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

/-- Non-Meyniel atoms with clique number 3. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
    5 ≤ Fintype.card V →
    G.cliqueNum = 3 →
    (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w) →
    (∀ v : V, ¬ G.IsClique (G.neighborSet v)) →
    (∀ C : Set V, G.IsClique C → ∀ A B : Set V, A.Nonempty → B.Nonempty →
      A ∩ B = ∅ → A ∪ B = Cᶜ → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    (∀ u v : V, u ≠ v → G.Adj u v →
      ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)) →
    ¬ (∀ (k : ℕ) (hk : 5 ≤ k), Odd k → ∀ f : Fin k → V, Function.Injective f →
      (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
      ∃ a₁ b₁ a₂ b₂ : Fin k,
        a₁ < b₁ ∧ a₁.val + 1 ≠ b₁.val ∧ ¬ (a₁.val = 0 ∧ b₁.val + 1 = k) ∧ G.Adj (f a₁) (f b₁) ∧
        a₂ < b₂ ∧ a₂.val + 1 ≠ b₂.val ∧ ¬ (a₂.val = 0 ∧ b₂.val + 1 = k) ∧ G.Adj (f a₂) (f b₂) ∧
        (a₁, b₁) ≠ (a₂, b₂)) →
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

/-- Non-Meyniel atoms with clique number at least 4. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
    5 ≤ Fintype.card V →
    4 ≤ G.cliqueNum →
    (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w) →
    (∀ v : V, ¬ G.IsClique (G.neighborSet v)) →
    (∀ C : Set V, G.IsClique C → ∀ A B : Set V, A.Nonempty → B.Nonempty →
      A ∩ B = ∅ → A ∪ B = Cᶜ → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    (∀ u v : V, u ≠ v → G.Adj u v →
      ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)) →
    ¬ (∀ (k : ℕ) (hk : 5 ≤ k), Odd k → ∀ f : Fin k → V, Function.Injective f →
      (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
      ∃ a₁ b₁ a₂ b₂ : Fin k,
        a₁ < b₁ ∧ a₁.val + 1 ≠ b₁.val ∧ ¬ (a₁.val = 0 ∧ b₁.val + 1 = k) ∧ G.Adj (f a₁) (f b₁) ∧
        a₂ < b₂ ∧ a₂.val + 1 ≠ b₂.val ∧ ¬ (a₂.val = 0 ∧ b₂.val + 1 = k) ∧ G.Adj (f a₂) (f b₂) ∧
        (a₁, b₁) ≠ (a₂, b₂)) →
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1911_12345_R1_H2_R1.H2 := by
  intro h1 h2 h3
  have hstrong : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → ¬ G.Colorable 2 → IsPerfectGraph G →
      (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
      IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ G hcard hnbip hperf hfree
      classical
      have hsub : ∀ (s : Set V), (∃ b : V, b ∉ s) →
          IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) (G.induce s)) := by
        intro s ⟨b, hb⟩
        by_cases hcb : (G.induce s).Colorable 2
        · obtain ⟨c⟩ := hcb
          exact bipartite_toric_quad c
        · have hlt : Fintype.card ↥s < n := hcard ▸ card_subtype_lt_of_notMem hb
          exact ih (Fintype.card ↥s) hlt (↥s) (G.induce s) rfl hcb
            (hereditary_perfect hperf s) (hereditary_free hfree s)
      by_cases huniv : ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w
      · obtain ⟨v, hv⟩ := huniv
        exact universal_reduces G v hv (hsub ({v}ᶜ : Set V) ⟨v, by simp⟩)
      push Not at huniv
      by_cases hcut : ∃ C : Set V, G.IsClique C ∧ ∃ A B : Set V,
          A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ A ∪ B = Cᶜ ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b
      · obtain ⟨C, hC, A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hABeq, hABu, hno⟩ := hcut
        have hAB : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr hABeq
        have hAC : Disjoint A C := Set.disjoint_left.mpr fun x hxA hxC => by
          have : x ∈ A ∪ B := Or.inl hxA; rw [hABu] at this; exact this hxC
        have hCB : Disjoint C B := Set.disjoint_left.mpr fun x hxC hxB => by
          have : x ∈ A ∪ B := Or.inr hxB; rw [hABu] at this; exact this hxC
        have hun : A ∪ C ∪ B = Set.univ := by
          ext x
          simp only [Set.mem_union, Set.mem_univ, iff_true]
          by_cases hxC : x ∈ C
          · exact Or.inl (Or.inr hxC)
          · have : x ∈ A ∪ B := by rw [hABu]; exact hxC
            rcases this with hxA | hxB
            · exact Or.inl (Or.inl hxA)
            · exact Or.inr hxB
        have hbnot : b₀ ∉ A ∪ C := by
          rintro (h | h)
          · exact Set.disjoint_left.mp hAB h hb₀
          · exact Set.disjoint_left.mp hCB h hb₀
        have hanot : a₀ ∉ B ∪ C := by
          rintro (h | h)
          · exact Set.disjoint_left.mp hAB ha₀ h
          · exact Set.disjoint_left.mp hAC ha₀ h
        exact clique_cutset_reduces G A C B hAB hun hC hno
          (hsub (A ∪ C) ⟨b₀, hbnot⟩) (hsub (B ∪ C) ⟨a₀, hanot⟩)
      push Not at hcut
      have hno_simp : ∀ v : V, ¬ G.IsClique (G.neighborSet v) := by
        intro v hNv
        obtain ⟨b, hbv, hbnadj⟩ := huniv v
        let A : Set V := {v}
        let C : Set V := G.neighborSet v
        let B : Set V := (A ∪ C)ᶜ
        have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB => hxB (Or.inl hxA)
        have hbB : b ∈ B := by
          rintro (h | h)
          · exact hbv h
          · exact hbnadj h
        have hno : ∀ a ∈ A, ∀ w ∈ B, ¬ G.Adj a w := fun a ha w hw haw => by
          rw [Set.mem_singleton_iff] at ha; subst ha
          exact hw (Or.inr haw)
        obtain ⟨a, haA, w, hwB, haw⟩ :=
          hcut C hNv A B ⟨v, rfl⟩ ⟨b, hbB⟩
            (Set.disjoint_iff_inter_eq_empty.mp hAB)
            (by
              ext x
              simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, B, A, C]
              constructor
              · rintro (rfl | h)
                · exact fun h' => G.loopless.irrefl x h'
                · exact fun h' => h (Or.inr h')
              · intro hn
                by_cases hx : x = v
                · exact Or.inl hx
                · exact Or.inr (by rintro (rfl | h'); exact hx rfl; exact hn h'))
        exact hno a haA w hwB haw
      by_cases htwin : ∃ u v : V, u ≠ v ∧ G.Adj u v ∧
          ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)
      · obtain ⟨u, v, huv, hadj, htw⟩ := htwin
        exact true_twin_reduces G u v huv hadj htw (hsub ({v}ᶜ : Set V) ⟨v, by simp⟩)
      push Not at htwin
      have htwin' : ∀ u v : V, u ≠ v → G.Adj u v →
          ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w) := fun u v huv hadj => by
        obtain ⟨w, hw1, hw2, hw⟩ := htwin u v huv hadj
        exact ⟨w, hw1, hw2, by tauto⟩
      have hω : 3 ≤ G.cliqueNum := three_le_cliqueNum hnbip hperf
      have h5 : 5 ≤ Fintype.card V := card_ge_5 hω huniv hno_simp
      by_cases hmey : ∀ (k : ℕ) (hk : 5 ≤ k), Odd k → ∀ f : Fin k → V, Function.Injective f →
          (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
          ∃ a₁ b₁ a₂ b₂ : Fin k,
            a₁ < b₁ ∧ a₁.val + 1 ≠ b₁.val ∧ ¬ (a₁.val = 0 ∧ b₁.val + 1 = k) ∧ G.Adj (f a₁) (f b₁) ∧
            a₂ < b₂ ∧ a₂.val + 1 ≠ b₂.val ∧ ¬ (a₂.val = 0 ∧ b₂.val + 1 = k) ∧ G.Adj (f a₂) (f b₂) ∧
            (a₁, b₁) ≠ (a₂, b₂)
      · exact h1 V G hnbip hperf hfree h5 hω huniv hno_simp hcut htwin' hmey
      · by_cases hω3 : G.cliqueNum = 3
        · exact h2 V G hnbip hperf hfree h5 hω3 huniv hno_simp hcut htwin' hmey
        · exact h3 V G hnbip hperf hfree h5 (by omega) huniv hno_simp hcut htwin' hmey
  intro V _ G hnbip hperf hfree
  exact hstrong (Fintype.card V) V G rfl hnbip hperf hfree

end OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1

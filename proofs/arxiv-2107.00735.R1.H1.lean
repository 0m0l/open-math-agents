import OMAReductions.R_arxiv_2107_00735_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for `arxiv-2107.00735` (non-abelian finite groups have at least two codegrees)

We prove `OMA.R_arxiv_2107_00735_R1.H1`: every finite group `G` with `derivedSeries G 1 ≠ ⊥`
satisfies `2 ≤ (OMA.S_arxiv_2107_00735.codegrees G).ncard`.

Outline:
1. **Unitary character conjugation**: averaging a standard Hermitian inner product on `V` over `G`
   produces a `G`-invariant inner product (`Weyl's unitary trick`). Taking an orthonormal basis and
   using `LinearMap.trace_eq_sum_inner` yields `V.character g⁻¹ = star (V.character g)`.
2. **Codegree lower bound**: combining `FDRep.simple_iff_char_is_norm_one` with Step 1 gives
   `∑ g : G, ‖V.character g‖ ^ 2 = Nat.card G`. Restricting the sum to
   `Z = {g : G | ‖V.character g‖ = finrank ℂ V}` yields `Z.card * (finrank ℂ V) ^ 2 ≤ Nat.card G`,
   hence `(finrank ℂ V : ℚ) ≤ cod(V)`.
3. **Existence of an irreducible representation of degree ≥ 2**: by Maschke's theorem, the left
   regular module `ℂ[G]` is semisimple, so the supremum of its simple `ℂ[G]`-submodules is `⊤`.
   If every simple `V : FDRep ℂ G` had `finrank ℂ V ≤ 1`, then `g * h` and `h * g` would agree on
   every simple `ℂ[G]`-submodule of `ℂ[G]`, hence on `1 : ℂ[G]`, forcing `G` to be abelian and
   contradicting `derivedSeries G 1 ≠ ⊥`.
4. **Conclusion**: an irreducible representation `V` with `2 ≤ finrank ℂ V` has codegree `q ≥ 2`,
   so `q ≠ 1`. Together with `1 ∈ codegrees G` and finiteness of `codegrees G` from `R1`,
   `{1, q} ⊆ codegrees G` gives `2 ≤ (codegrees G).ncard`.
-/

namespace OMA.Proof_arxiv_2107_00735_R1_H1

open CategoryTheory
open scoped MonoidAlgebra

/-- Weyl's unitary trick: for any complex finite-dimensional representation `V` of a finite group
`G`, the character satisfies `V.character g⁻¹ = star (V.character g)`. -/
private lemma character_inv_eq_star {G : Type} [Group G] [Finite G]
    (V : FDRep ℂ G) (g : G) :
    V.character g⁻¹ = star (V.character g) := by
  have : Fintype G := Fintype.ofFinite G
  let b := Module.finBasis ℂ V
  let ip : V → V → ℂ := fun u v =>
    ∑ h : G, ∑ i : Fin (Module.finrank ℂ V),
      starRingEnd ℂ (b.repr (V.ρ h u) i) * b.repr (V.ρ h v) i
  have hterm_re : ∀ z : ℂ, (starRingEnd ℂ z * z).re = Complex.normSq z := by
    intro z
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hip_re : ∀ u : V,
      (ip u u).re = ∑ h : G, ∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (V.ρ h u) i) := by
    intro u
    simp only [ip, Complex.re_sum, hterm_re]
  let cd : InnerProductSpace.Core ℂ V :=
    { inner := ip
      conj_inner_symm := fun u v => by
        simp only [ip, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      re_inner_nonneg := fun u => by
        change 0 ≤ (ip u u).re
        rw [hip_re]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      add_left := fun u v w => by
        simp only [ip, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
      smul_left := fun u v r => by
        simp only [ip, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
      definite := fun u hu => by
        have hre0 : ∑ h : G, ∑ i : Fin (Module.finrank ℂ V),
            Complex.normSq (b.repr (V.ρ h u) i) = 0 := by
          rw [← hip_re u, hu, Complex.zero_re]
        have h1 : ∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (V.ρ 1 u) i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun h _ =>
            Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)).mp hre0 1 (Finset.mem_univ 1)
        have hi0 : ∀ i : Fin (Module.finrank ℂ V), b.repr u i = 0 := by
          intro i
          have hns : Complex.normSq (b.repr (V.ρ 1 u) i) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
              Complex.normSq_nonneg _)).mp h1 i (Finset.mem_univ i)
          simpa using Complex.normSq_eq_zero.mp hns
        have hrepr0 : b.repr u = 0 := by
          ext i
          exact hi0 i
        exact b.repr.injective (by simpa using hrepr0) }
  have hip_inv : ∀ (h : G) (u v : V), ip (V.ρ h u) (V.ρ h v) = ip u v := by
    intro h u v
    have hmul : ∀ (x : G) (w : V), V.ρ x (V.ρ h w) = V.ρ (x * h) w := fun x w => by
      rw [map_mul]
      rfl
    simp only [ip, hmul]
    exact Fintype.sum_bijective (· * h) (Group.mulRight_bijective h) _ _ fun _ => rfl
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  let e := stdOrthonormalBasis ℂ V
  have htr : ∀ a : G, V.character a = ∑ i, inner ℂ (e i) (V.ρ a (e i)) := fun a =>
    LinearMap.trace_eq_sum_inner (V.ρ a) e
  rw [htr g⁻¹, htr g, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ip (e i) (V.ρ g⁻¹ (e i)) = starRingEnd ℂ (ip (e i) (V.ρ g (e i)))
  rw [← hip_inv g (e i) (V.ρ g⁻¹ (e i))]
  have hcancel : V.ρ g (V.ρ g⁻¹ (e i)) = e i := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hcancel]
  exact (cd.conj_inner_symm (V.ρ g (e i)) (e i)).symm

/-- For any simple complex representation `V` of a finite group `G`, the squared norm sum of its
character equals `Nat.card G`. -/
private lemma sum_norm_sq_character_eq_card {G : Type} [Group G] [Finite G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] :
    ∑ g : G, ‖V.character g‖ ^ 2 = (Nat.card G : ℝ) := by
  have hC : ∑ g : G, V.character g * V.character g⁻¹ = (Nat.card G : ℂ) :=
    (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
  have hC' : ∑ g : G, ((‖V.character g‖ ^ 2 : ℝ) : ℂ) = ((Nat.card G : ℝ) : ℂ) := by
    rw [Complex.ofReal_natCast, ← hC]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [character_inv_eq_star V g]
    simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj' (V.character g)).symm
  rw [← Complex.ofReal_sum] at hC'
  exact Complex.ofReal_injective hC'

/-- For every simple `V : FDRep ℂ G`, the dimension `finrank ℂ V` is at most its codegree. -/
private lemma finrank_le_codegree {G : Type} [Group G] [Finite G]
    (V : FDRep ℂ G) [Simple V] :
    (Module.finrank ℂ V : ℚ) ≤
      (Nat.card G : ℚ) /
        ((Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} : ℚ) *
          (Module.finrank ℂ V : ℚ)) := by
  have : Fintype G := Fintype.ofFinite G
  let : DecidablePred (fun g : G => ‖V.character g‖ = (Module.finrank ℂ V : ℝ)) :=
    Classical.decPred _
  set d : ℕ := Module.finrank ℂ V
  set Z : Finset G := Finset.univ.filter (fun g : G => ‖V.character g‖ = (d : ℝ))
  have hcardZ : Nat.card {g : G // ‖V.character g‖ = (d : ℝ)} = Z.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsumZ : ∑ g ∈ Z, ‖V.character g‖ ^ 2 = (Z.card : ℝ) * (d : ℝ) ^ 2 := by
    have hconst : ∑ g ∈ Z, ‖V.character g‖ ^ 2 = ∑ _g ∈ Z, (d : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [(Finset.mem_filter.mp hg).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hle_real : (Z.card : ℝ) * (d : ℝ) ^ 2 ≤ (Nat.card G : ℝ) := by
    calc (Z.card : ℝ) * (d : ℝ) ^ 2
        = ∑ g ∈ Z, ‖V.character g‖ ^ 2 := hsumZ.symm
      _ ≤ ∑ g : G, ‖V.character g‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun g => sq_nonneg _
      _ = (Nat.card G : ℝ) := sum_norm_sq_character_eq_card V
  have hle_nat : Z.card * d ^ 2 ≤ Nat.card G := by
    exact_mod_cast hle_real
  have hle_rat : (Z.card : ℚ) * (d : ℚ) ^ 2 ≤ (Nat.card G : ℚ) := by
    exact_mod_cast hle_nat
  have hd_pos : (0 : ℚ) < (d : ℚ) :=
    Nat.cast_pos.mpr (OMA.R_arxiv_2107_00735_R1.one_le_finrank_of_simple V)
  have hZ_pos : (0 : ℚ) < (Z.card : ℚ) := by
    have h1 : 1 ≤ Z.card := hcardZ ▸ OMA.R_arxiv_2107_00735_R1.one_le_card_ker_norm_character V
    exact Nat.cast_pos.mpr h1
  rw [hcardZ, le_div_iff₀ (mul_pos hZ_pos hd_pos)]
  nlinarith

/-- Endomorphisms of `FDRep.of ρ` are `ℂ`-linearly equivalent to intertwining maps `ρ → ρ`. -/
private noncomputable def endEquivIntertwiningMap {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (ρ : Representation ℂ G V) :
    (FDRep.of ρ ⟶ FDRep.of ρ) ≃ₗ[ℂ] Representation.IntertwiningMap ρ ρ where
  toFun f :=
    { toLinearMap := f.hom.hom.hom
      isIntertwining' := fun g => by
        ext v
        exact LinearMap.congr_fun
          (congrArg (fun k : (FDRep.of ρ).V ⟶ (FDRep.of ρ).V => k.hom.hom) (f.comm g)) v }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ :=
    { hom := InducedCategory.homMk (ModuleCat.ofHom φ.toLinearMap)
      comm := fun g => by
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        ext v
        exact LinearMap.congr_fun (φ.isIntertwining' g) v }
  left_inv f := by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    ext v
    rfl
  right_inv φ := by
    ext v
    rfl

/-- Every non-abelian finite group `G` admits an irreducible complex representation of dimension
at least `2`. -/
private lemma exists_simple_two_le_finrank {G : Type} [Group G] [Finite G]
    (hcomm : derivedSeries G 1 ≠ ⊥) :
    ∃ V : FDRep ℂ G, Simple V ∧ 2 ≤ Module.finrank ℂ V := by
  by_contra hall
  push Not at hall
  have hle1 : ∀ V : FDRep ℂ G, Simple V → Module.finrank ℂ V ≤ 1 := by
    intro V hV
    exact Nat.lt_succ_iff.mp (hall V hV)
  have : Fintype G := Fintype.ofFinite G
  have : NeZero (Nat.card G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)⟩
  have : Module.Finite ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  have hmul_comm : ∀ g h : G, g * h = h * g := by
    intro g h
    let K : AddSubmonoid (MonoidAlgebra ℂ G) :=
      { carrier := {x | MonoidAlgebra.single (g * h) (1 : ℂ) * x =
          MonoidAlgebra.single (h * g) (1 : ℂ) * x}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change MonoidAlgebra.single (g * h) (1 : ℂ) * (a + b) =
            MonoidAlgebra.single (h * g) (1 : ℂ) * (a + b)
          rw [mul_add, mul_add, ha, hb] }
    have hsimple_le : ∀ m : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G),
        IsSimpleModule (MonoidAlgebra ℂ G) m → m.toAddSubmonoid ≤ K := by
      intro m hm
      let M := m.restrictScalars ℂ
      let ρm : Representation ℂ G M :=
        { toFun := fun a =>
            { toFun := fun v => ⟨MonoidAlgebra.single a (1 : ℂ) * v.1, m.smul_mem _ v.2⟩
              map_add' := fun u v => Subtype.ext (mul_add _ _ _)
              map_smul' := fun c u => Subtype.ext (by
                change MonoidAlgebra.single a (1 : ℂ) * (c • u.1) =
                  c • (MonoidAlgebra.single a (1 : ℂ) * u.1)
                rw [mul_smul_comm]) }
          map_one' := by
            apply LinearMap.ext
            rintro ⟨u, hu⟩
            apply Subtype.ext
            change MonoidAlgebra.single (1 : G) (1 : ℂ) * u = u
            rw [← MonoidAlgebra.one_def, one_mul]
          map_mul' := fun a b => by
            apply LinearMap.ext
            rintro ⟨u, hu⟩
            apply Subtype.ext
            change MonoidAlgebra.single (a * b) (1 : ℂ) * u =
              MonoidAlgebra.single a (1 : ℂ) * (MonoidAlgebra.single b (1 : ℂ) * u)
            rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one] }
      have hirr : Representation.IsIrreducible ρm := by
        let eSub : Subrepresentation ρm ≃o Submodule (MonoidAlgebra ℂ G) m :=
          { toFun := fun S =>
              { carrier := {v : m | (⟨v.1, v.2⟩ : M) ∈ S}
                zero_mem' := S.toSubmodule.zero_mem
                add_mem' := fun ha hb => S.toSubmodule.add_mem ha hb
                smul_mem' := fun r v hv => by
                  change (⟨r * v.1, m.smul_mem r v.2⟩ : M) ∈ S
                  refine MonoidAlgebra.induction_linear r ?_ ?_ ?_
                  · have hz : (⟨0 * v.1, m.smul_mem 0 v.2⟩ : M) = 0 := Subtype.ext (zero_mul v.1)
                    rw [hz]
                    exact S.toSubmodule.zero_mem
                  · intro r₁ r₂ h₁ h₂
                    have hadd : (⟨(r₁ + r₂) * v.1, m.smul_mem (r₁ + r₂) v.2⟩ : M) =
                        ⟨r₁ * v.1, m.smul_mem r₁ v.2⟩ + ⟨r₂ * v.1, m.smul_mem r₂ v.2⟩ :=
                      Subtype.ext (add_mul r₁ r₂ v.1)
                    rw [hadd]
                    exact S.toSubmodule.add_mem h₁ h₂
                  · intro a c
                    have hsm : (⟨MonoidAlgebra.single a c * v.1,
                          m.smul_mem (MonoidAlgebra.single a c) v.2⟩ : M) =
                        c • ρm a ⟨v.1, v.2⟩ := by
                      apply Subtype.ext
                      change MonoidAlgebra.single a c * v.1 =
                        c • (MonoidAlgebra.single a (1 : ℂ) * v.1)
                      rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                    rw [hsm]
                    exact S.toSubmodule.smul_mem c (S.apply_mem_toSubmodule a hv) }
            invFun := fun N =>
              { toSubmodule :=
                  { carrier := {v : M | (⟨v.1, v.2⟩ : m) ∈ N}
                    zero_mem' := N.zero_mem
                    add_mem' := fun ha hb => N.add_mem ha hb
                    smul_mem' := fun c v hv => by
                      have hsm : (⟨c • v.1, (m.restrictScalars ℂ).smul_mem c v.2⟩ : m) =
                          (algebraMap ℂ (MonoidAlgebra ℂ G) c) • (⟨v.1, v.2⟩ : m) := by
                        apply Subtype.ext
                        change c • v.1 = algebraMap ℂ (MonoidAlgebra ℂ G) c * v.1
                        rw [Algebra.smul_def]
                      change (⟨c • v.1, _⟩ : m) ∈ N
                      rw [hsm]
                      exact N.smul_mem _ hv }
                apply_mem_toSubmodule := fun a v hv => by
                  exact N.smul_mem (MonoidAlgebra.single a (1 : ℂ)) hv }
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have : IsSimpleOrder (Submodule (MonoidAlgebra ℂ G) m) :=
          (isSimpleModule_iff (MonoidAlgebra ℂ G) m).mp hm
        exact (OrderIso.isSimpleOrder_iff eSub).mpr this
      let Vm : FDRep ℂ G := FDRep.of ρm
      have hsimpleVm : Simple Vm := by
        rw [FDRep.simple_iff_end_is_rank_one]
        rw [(endEquivIntertwiningMap ρm).finrank_eq]
        exact Representation.IsIrreducible.finrank_intertwiningMap_self ρm
      have hdim_le1 : Module.finrank ℂ M ≤ 1 := hle1 Vm hsimpleVm
      intro x hx
      let y : M := ⟨x, hx⟩
      have hcomm_y : ρm (g * h) y = ρm (h * g) y := by
        by_cases hy : y = 0
        · simp [hy]
        · have hdim_pos : 0 < Module.finrank ℂ M :=
            (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨y, hy⟩
          have hdim1 : Module.finrank ℂ M = 1 := by omega
          obtain ⟨cg, hcg⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp hdim1 (ρm g y)
          obtain ⟨ch, hch⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp hdim1 (ρm h y)
          calc ρm (g * h) y
              = ρm g (ρm h y) := by rw [map_mul, Module.End.mul_apply]
            _ = ρm g (ch • y) := by rw [hch]
            _ = ch • ρm g y := map_smul _ _ _
            _ = ch • (cg • y) := by rw [hcg]
            _ = (ch * cg) • y := smul_smul ch cg y
            _ = (cg * ch) • y := by rw [mul_comm]
            _ = cg • (ch • y) := (smul_smul cg ch y).symm
            _ = cg • ρm h y := by rw [hch]
            _ = ρm h (cg • y) := (map_smul _ _ _).symm
            _ = ρm h (ρm g y) := by rw [hcg]
            _ = ρm (h * g) y := by rw [map_mul, Module.End.mul_apply]
      exact congrArg Subtype.val hcomm_y
    have hsSup : sSup {m : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G) |
        IsSimpleModule (MonoidAlgebra ℂ G) m} = ⊤ :=
      IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)
    have htop_le : (⊤ : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)).toAddSubmonoid ≤ K := by
      rw [← hsSup, Submodule.toAddSubmonoid_sSup]
      refine sSup_le ?_
      rintro _ ⟨m, hm, rfl⟩
      exact hsimple_le m hm
    have h1K : (1 : MonoidAlgebra ℂ G) ∈ K := htop_le (by trivial)
    change MonoidAlgebra.single (g * h) (1 : ℂ) * 1 =
      MonoidAlgebra.single (h * g) (1 : ℂ) * 1 at h1K
    rw [mul_one, mul_one] at h1K
    exact (MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℂ) ≠ 0)).mp h1K
  have hbot : derivedSeries G 1 = ⊥ := by
    rw [derivedSeries_one, eq_bot_iff, commutator, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def, hmul_comm a b]
    group
  exact hcomm hbot

end OMA.Proof_arxiv_2107_00735_R1_H1

theorem OMA.solution : OMA.R_arxiv_2107_00735_R1.H1 := by
  intro G _ _ hcomm
  obtain ⟨V, hV, hdim⟩ := OMA.Proof_arxiv_2107_00735_R1_H1.exists_simple_two_le_finrank hcomm
  have : CategoryTheory.Simple V := hV
  set q : ℚ := (Nat.card G : ℚ) /
    ((Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} : ℚ) *
      (Module.finrank ℂ V : ℚ))
  have hq_mem : q ∈ OMA.S_arxiv_2107_00735.codegrees G := ⟨V, hV, rfl⟩
  have hq_ge : (2 : ℚ) ≤ q := by
    have hdim_q : (2 : ℚ) ≤ (Module.finrank ℂ V : ℚ) := by exact_mod_cast hdim
    exact hdim_q.trans (OMA.Proof_arxiv_2107_00735_R1_H1.finrank_le_codegree V)
  have hq_ne1 : (1 : ℚ) ≠ q := by linarith
  have hpair_sub : ({(1 : ℚ), q} : Set ℚ) ⊆ OMA.S_arxiv_2107_00735.codegrees G := by
    intro x hx
    rcases hx with rfl | rfl
    · exact OMA.R_arxiv_2107_00735_R1.one_mem_codegrees G
    · exact hq_mem
  have hpair_card : ({(1 : ℚ), q} : Set ℚ).ncard = 2 := by
    rw [Set.ncard_pair hq_ne1]
  calc 2 = ({(1 : ℚ), q} : Set ℚ).ncard := hpair_card.symm
    _ ≤ (OMA.S_arxiv_2107_00735.codegrees G).ncard :=
      Set.ncard_le_ncard hpair_sub (OMA.R_arxiv_2107_00735_R1.finite_codegrees G)

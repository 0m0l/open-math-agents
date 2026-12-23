import OMAStatements.S_arxiv_2107_00735

-- Credit: @dynamicwebpaige

/-!
# Reduction of the derived length vs. number of codegrees conjecture (`arxiv-2107.00735`)

We establish the core structural properties of the irreducible character codegree set
`codegrees G` for a finite group `G`:
1. Finiteness of `codegrees G`: every simple `V : FDRep ℂ G` satisfies
   `1 ≤ Module.finrank ℂ V ≤ Nat.card G` and
   `1 ≤ Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} ≤ Nat.card G`,
   so `codegrees G` is finite.
2. Trivial representation: `1 ∈ codegrees G` and `1 ≤ (codegrees G).ncard`, which immediately
   settles all finite abelian groups (`dl G ≤ 1`).
3. Quotient monotonicity: for any normal subgroup `N` of `G`, inflating simple representations
   along `QuotientGroup.mk' N` yields `codegrees (G ⧸ N) ⊆ codegrees G` and
   `(codegrees (G ⧸ N)).ncard ≤ (codegrees G).ncard`.

Using these lemmas, `OMA.S_arxiv_2107_00735.main` splits cleanly into:
* `H1`: every non-abelian finite group (`derivedSeries G 1 ≠ ⊥`) has at least two codegrees,
  settling all finite metabelian groups (`dl G = 2`); and
* `H2`: the remaining open solvable regime `3 ≤ dl G`.
-/

namespace OMA.R_arxiv_2107_00735_R1

open CategoryTheory

/-- Every simple complex finite-dimensional representation has dimension at least `1`. -/
lemma one_le_finrank_of_simple {G : Type} [Group G] (V : FDRep ℂ G) [Simple V] :
    1 ≤ Module.finrank ℂ V := by
  by_contra hlt
  have h0 : Module.finrank ℂ V = 0 := by omega
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  have : Subsingleton (V ⟶ V) := ⟨fun f g => by
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    ext v
    exact Subsingleton.elim _ _⟩
  have hhom0 : Module.finrank ℂ (V ⟶ V) = 0 := Module.finrank_zero_of_subsingleton
  have hhom1 : Module.finrank ℂ (V ⟶ V) = 1 := by
    simpa [Nonempty.intro (Iso.refl V)] using FDRep.finrank_hom_simple_simple V V
  omega

/-- Every simple complex finite-dimensional representation of a finite group `G` has dimension
at most `Nat.card G`, since the `ℂ`-span of any nonzero `G`-orbit is a nonzero subrepresentation. -/
lemma finrank_le_card_of_simple {G : Type} [Group G] [Finite G] (V : FDRep ℂ G) [Simple V] :
    Module.finrank ℂ V ≤ Nat.card G := by
  have hpos : 0 < Module.finrank ℂ V := one_le_finrank_of_simple V
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos
  let S : Submodule ℂ V := Submodule.span ℂ (Set.range (fun g : G => V.ρ g v))
  have hvS : v ∈ S := by
    refine Submodule.subset_span ⟨1, ?_⟩
    simp
  have hS_inv : ∀ (g : G) (x : V), x ∈ S → V.ρ g x ∈ S := by
    intro g x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨h, rfl⟩
      refine Submodule.subset_span ⟨g * h, ?_⟩
      simp [map_mul]
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact S.add_mem ha hb
    · intro c a _ ha
      rw [map_smul]
      exact S.smul_mem c ha
  let ρS : Representation ℂ G S :=
    { toFun := fun g => (V.ρ g).restrict (hS_inv g)
      map_one' := by
        ext ⟨x, hx⟩
        simp
      map_mul' := fun g h => by
        ext ⟨x, hx⟩
        simp }
  let W : FDRep ℂ G := FDRep.of ρS
  let ι : W ⟶ V :=
    { hom := InducedCategory.homMk (ModuleCat.ofHom S.subtype)
      comm := fun g => by
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        ext ⟨x, hx⟩
        rfl }
  have : Mono ι := by
    refine ⟨fun {Z} f g hfg => ?_⟩
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    ext z
    exact LinearMap.congr_fun (congrArg (fun k : Z ⟶ V => k.hom.hom.hom) hfg) z
  have hne : ι ≠ 0 := by
    intro h0
    have hz := LinearMap.congr_fun (congrArg (fun k : W ⟶ V => k.hom.hom.hom) h0) ⟨v, hvS⟩
    exact hv hz
  have : IsIso ι := (Simple.mono_isIso_iff_nonzero ι).mpr hne
  have hStop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hinv : ((inv ι).hom.hom.hom x : V) = x :=
      LinearMap.congr_fun
        (congrArg (fun k : V ⟶ V => k.hom.hom.hom) (IsIso.inv_hom_id ι)) x
    rw [← hinv]
    exact ((inv ι).hom.hom.hom x).2
  have : Fintype G := Fintype.ofFinite G
  let : DecidableEq V := Classical.decEq V
  have hEq : Set.range (fun g : G => V.ρ g v) =
      ((Finset.image (fun g : G => V.ρ g v) Finset.univ : Finset V) : Set V) := by
    ext y
    simp
  have hspan_le : Module.finrank ℂ S ≤ (Finset.image (fun g : G => V.ρ g v) Finset.univ).card := by
    have hS_eq : S = Submodule.span ℂ
        ((Finset.image (fun g : G => V.ρ g v) Finset.univ : Finset V) : Set V) := by
      simp only [S, hEq]
    rw [hS_eq]
    simpa using finrank_span_le_card
      ((Finset.image (fun g : G => V.ρ g v) Finset.univ : Finset V) : Set V)
  have hfinV : Module.finrank ℂ V = Module.finrank ℂ S := by
    rw [hStop, finrank_top]
  calc Module.finrank ℂ V
      = Module.finrank ℂ S := hfinV
    _ ≤ (Finset.image (fun g : G => V.ρ g v) Finset.univ).card := hspan_le
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Nat.card G := by rw [Finset.card_univ, Fintype.card_eq_nat_card]

/-- The character center `{g : G // ‖V.character g‖ = finrank ℂ V}` contains `1`, hence has
cardinality at least `1`. -/
lemma one_le_card_ker_norm_character {G : Type} [Group G] [Finite G] (V : FDRep ℂ G) :
    1 ≤ Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} := by
  have h1 : ‖V.character 1‖ = (Module.finrank ℂ V : ℝ) := by
    rw [FDRep.char_one, Complex.norm_natCast]
  have : Nonempty {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} := ⟨⟨1, h1⟩⟩
  exact Nat.card_pos

/-- The character center `{g : G // ‖V.character g‖ = finrank ℂ V}` has cardinality at most
`Nat.card G`. -/
lemma card_ker_norm_character_le {G : Type} [Group G] [Finite G] (V : FDRep ℂ G) :
    Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} ≤ Nat.card G :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- For any finite group `G`, the set of irreducible character codegrees `codegrees G` is finite. -/
lemma finite_codegrees (G : Type) [Group G] [Finite G] :
    (OMA.S_arxiv_2107_00735.codegrees G).Finite := by
  let T : Finset (ℕ × ℕ) := Finset.Icc 1 (Nat.card G) ×ˢ Finset.Icc 1 (Nat.card G)
  refine (T.finite_toSet.image
    (fun p : ℕ × ℕ => (Nat.card G : ℚ) / ((p.1 : ℚ) * (p.2 : ℚ)))).subset ?_
  rintro q ⟨V, hV, rfl⟩
  have : Simple V := hV
  refine ⟨(Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)},
    Module.finrank ℂ V), ?_, rfl⟩
  simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨one_le_card_ker_norm_character V, card_ker_norm_character_le V⟩,
    ⟨one_le_finrank_of_simple V, finrank_le_card_of_simple V⟩⟩

/-- The trivial 1-dimensional complex representation witnesses `1 ∈ codegrees G`. -/
lemma one_mem_codegrees (G : Type) [Group G] [Finite G] :
    (1 : ℚ) ∈ OMA.S_arxiv_2107_00735.codegrees G := by
  have : Fintype G := Fintype.ofFinite G
  let V₀ : FDRep ℂ G := FDRep.of (Representation.trivial ℂ G ℂ)
  have hchar : ∀ g : G, V₀.character g = 1 := by
    intro g
    simp [V₀, FDRep.character, Representation.trivial, LinearMap.trace_one, Module.finrank_self]
  have hsimple : Simple V₀ := by
    rw [FDRep.simple_iff_char_is_norm_one]
    simp [hchar]
  have hfin : Module.finrank ℂ V₀ = 1 := Module.finrank_self ℂ
  have hcardZ : Nat.card {g : G // ‖V₀.character g‖ = (Module.finrank ℂ V₀ : ℝ)} = Nat.card G := by
    refine Nat.card_congr
      { toFun := Subtype.val
        invFun := fun g => ⟨g, by simp [hchar, hfin]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  refine ⟨V₀, hsimple, ?_⟩
  rw [hcardZ, hfin]
  simp

/-- Every finite group has at least one irreducible character codegree. -/
lemma one_le_ncard_codegrees (G : Type) [Group G] [Finite G] :
    1 ≤ (OMA.S_arxiv_2107_00735.codegrees G).ncard :=
  (Set.ncard_pos (finite_codegrees G)).mpr ⟨1, one_mem_codegrees G⟩

/-- For a normal subgroup `N` of a finite group `G` and any predicate `P` on `G ⧸ N`,
the preimage of `P` along `QuotientGroup.mk' N` has cardinality
`Nat.card {q : G ⧸ N // P q} * Nat.card N`. -/
lemma card_preimage_quotient_mk' {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (P : G ⧸ N → Prop) :
    Nat.card {g : G // P (QuotientGroup.mk' N g)} =
      Nat.card {q : G ⧸ N // P q} * Nat.card N := by
  have hmk_out : ∀ q : G ⧸ N, QuotientGroup.mk' N (Quotient.out q) = q := fun q =>
    Quotient.out_eq' q
  have hmem : ∀ g : G, (Quotient.out (QuotientGroup.mk' N g))⁻¹ * g ∈ N := by
    intro g
    rw [← QuotientGroup.eq]
    exact hmk_out (QuotientGroup.mk' N g)
  have hmul : ∀ (q : G ⧸ N) (n : N),
      QuotientGroup.mk' N (Quotient.out q * n.1) = q := by
    intro q n
    rw [map_mul, hmk_out, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n.1).mpr n.2, mul_one]
  let e : {g : G // P (QuotientGroup.mk' N g)} ≃ {q : G ⧸ N // P q} × N :=
    { toFun := fun g => (⟨QuotientGroup.mk' N g.1, g.2⟩,
        ⟨(Quotient.out (QuotientGroup.mk' N g.1))⁻¹ * g.1, hmem g.1⟩)
      invFun := fun p => ⟨Quotient.out p.1.1 * p.2.1, by rw [hmul]; exact p.1.2⟩
      left_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · exact Subtype.ext (hmul p.1.1 p.2)
        · apply Subtype.ext
          change (Quotient.out (QuotientGroup.mk' N (Quotient.out p.1.1 * p.2.1)))⁻¹ *
            (Quotient.out p.1.1 * p.2.1) = p.2.1
          rw [hmul, inv_mul_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod]

/-- Quotient monotonicity of codegrees: inflating simple representations along `QuotientGroup.mk' N`
embeds `codegrees (G ⧸ N)` into `codegrees G`. -/
lemma codegrees_quotient_subset {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    OMA.S_arxiv_2107_00735.codegrees (G ⧸ N) ⊆ OMA.S_arxiv_2107_00735.codegrees G := by
  rintro q ⟨W, hW, rfl⟩
  have : Simple W := hW
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have : Fintype N := Fintype.ofFinite N
  let V : FDRep ℂ G := FDRep.of (W.ρ.comp (QuotientGroup.mk' N))
  have hchar : ∀ g : G, V.character g = W.character (QuotientGroup.mk' N g) := fun _ => rfl
  have hmk_out : ∀ x : G ⧸ N, QuotientGroup.mk' N (Quotient.out x) = x := fun x =>
    Quotient.out_eq' x
  have hmem : ∀ g : G, (Quotient.out (QuotientGroup.mk' N g))⁻¹ * g ∈ N := by
    intro g
    rw [← QuotientGroup.eq]
    exact hmk_out (QuotientGroup.mk' N g)
  have hmul : ∀ (x : G ⧸ N) (n : N),
      QuotientGroup.mk' N (Quotient.out x * n.1) = x := by
    intro x n
    rw [map_mul, hmk_out, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n.1).mpr n.2, mul_one]
  let eG : G ≃ (G ⧸ N) × N :=
    { toFun := fun g => (QuotientGroup.mk' N g,
        ⟨(Quotient.out (QuotientGroup.mk' N g))⁻¹ * g, hmem g⟩)
      invFun := fun p => Quotient.out p.1 * p.2.1
      left_inv := fun g => mul_inv_cancel_left _ _
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · exact hmul p.1 p.2
        · apply Subtype.ext
          change (Quotient.out (QuotientGroup.mk' N (Quotient.out p.1 * p.2.1)))⁻¹ *
            (Quotient.out p.1 * p.2.1) = p.2.1
          rw [hmul, inv_mul_cancel_left] }
  have hcardG : Nat.card G = Nat.card (G ⧸ N) * Nat.card N := by
    rw [Nat.card_congr eG, Nat.card_prod]
  have hsimpleV : Simple V := by
    rw [FDRep.simple_iff_char_is_norm_one]
    have hsumW : ∑ x : G ⧸ N, W.character x * W.character x⁻¹ = (Nat.card (G ⧸ N) : ℂ) :=
      (FDRep.simple_iff_char_is_norm_one W).mp hW
    have hsumG : ∑ g : G, V.character g * V.character g⁻¹ =
        ∑ p : (G ⧸ N) × N, W.character p.1 * W.character p.1⁻¹ := by
      refine Fintype.sum_equiv eG _ _ fun g => ?_
      simp only [hchar, map_inv, eG, Equiv.coe_fn_mk]
    rw [hsumG, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Fintype.card_eq_nat_card]
    rw [hsumW, hcardG, Nat.cast_mul, mul_comm]
  refine ⟨V, hsimpleV, ?_⟩
  have hfin : Module.finrank ℂ V = Module.finrank ℂ W := rfl
  have hcardZ : Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} =
      Nat.card {x : G ⧸ N // ‖W.character x‖ = (Module.finrank ℂ W : ℝ)} * Nat.card N := by
    simpa only [hchar, hfin] using
      card_preimage_quotient_mk' N (fun x : G ⧸ N => ‖W.character x‖ = (Module.finrank ℂ W : ℝ))
  rw [hcardG, hcardZ, hfin]
  have hNne : (Nat.card N : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
  push_cast
  field_simp [hNne]

/-- Taking a quotient by a normal subgroup never increases the number of codegrees. -/
lemma ncard_codegrees_quotient_le {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    (OMA.S_arxiv_2107_00735.codegrees (G ⧸ N)).ncard ≤
      (OMA.S_arxiv_2107_00735.codegrees G).ncard :=
  Set.ncard_le_ncard (codegrees_quotient_subset N) (finite_codegrees G)

/-- Every non-abelian finite group has at least two distinct irreducible character codegrees.
Together with `one_le_ncard_codegrees`, this completely resolves the conjecture for all finite
abelian (`dl G ≤ 1`) and metabelian (`dl G = 2`) groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], derivedSeries G 1 ≠ ⊥ →
    2 ≤ (OMA.S_arxiv_2107_00735.codegrees G).ncard

/-- Remaining solvable case of the derived length vs. codegrees conjecture (`arxiv-2107.00735`):
every finite solvable group with derived length at least `3` satisfies `dl G ≤ |cod G|`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∃ n : ℕ, derivedSeries G n = ⊥) →
    3 ≤ OMA.S_arxiv_2107_00735.dl G →
    OMA.S_arxiv_2107_00735.dl G ≤ (OMA.S_arxiv_2107_00735.codegrees G).ncard

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_00735.main := by
  intro h1 h2 G _ _ hsolv
  by_cases hle1 : OMA.S_arxiv_2107_00735.dl G ≤ 1
  · exact hle1.trans (one_le_ncard_codegrees G)
  · by_cases heq2 : OMA.S_arxiv_2107_00735.dl G = 2
    · have hne : derivedSeries G 1 ≠ ⊥ := by
        intro hbot
        have hdl1 : OMA.S_arxiv_2107_00735.dl G ≤ 1 := Nat.sInf_le hbot
        omega
      rw [heq2]
      exact h1 G hne
    · have hge3 : 3 ≤ OMA.S_arxiv_2107_00735.dl G := by omega
      exact h2 G hsolv hge3

end OMA.R_arxiv_2107_00735_R1

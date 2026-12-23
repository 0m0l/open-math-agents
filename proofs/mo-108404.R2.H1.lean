import OMAReductions.R_mo_108404_R2

/-!
# Proof of `mo-108404.R2.H1`: Kaplansky's sixth conjecture for two-degree semisimple Hopf algebras

Let `k` be an algebraically closed field, `H` a finite-dimensional semisimple Hopf algebra over `k`,
and suppose every simple left `H`-module has `k`-dimension `1` or `d` (`1 < d`). We prove that
`d ∣ dim_k H` by:
1. Weight spaces `weightSpace M χ = {v ∈ M | ∀ h, h • v = χ h • v}` for `χ : H →ₐ[k] k`, which are
   additive across `H`-module complements; induction on `finrank k M` using `IsSemisimpleRing H`
   gives a finite support `S` with `finrank k M ≡ ∑ χ ∈ S, finrank k (weightSpace M χ) [MOD d]`.
2. For the left regular module `H`, semisimplicity implies `finrank k (weightSpace H χ) = 1` for
   every `χ`, whence `G := H →ₐ[k] k` is finite and `finrank k H ≡ Nat.card G [MOD d]`.
3. Convolution makes `G` a group, with winding automorphisms `wind χ : H →ₐ[k] H`.
4. For the adjoint `H`-module `AdjEnd k H V` (underlying space `V →ₗ[k] V`),
   `f ∈ weightSpace (AdjEnd k H V) χ` iff `∀ h v, h • f v = f (wind χ h • v)`. By Schur's lemma
   over `IsAlgClosed k`, this weight space has dimension `1` iff `χ` belongs to the stabilizer
   subgroup `Stab ≤ G`, and `0` otherwise.
5. Applying step 1 to `AdjEnd k H V` gives `d ∣ Nat.card Stab`; Lagrange's theorem gives
   `Nat.card Stab ∣ Nat.card G`, hence `d ∣ Nat.card G`, and step 2 yields `d ∣ finrank k H`.
-/

namespace MO108404_R2_H1

open scoped TensorProduct

section ScalarTowerHelpers

variable {k H M : Type} [Field k] [Ring H] [Algebra k H]
  [AddCommGroup M] [Module H M] [Module k M] [IsScalarTower k H M]

lemma smul_comm_k_H (c : k) (h : H) (v : M) : h • (c • v) = c • (h • v) := by
  rw [← algebraMap_smul H c v, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]

end ScalarTowerHelpers

section WeightSpaces

variable (k H : Type) [Field k] [Ring H] [Algebra k H]

/-- The `χ`-weight space of a left `H`-module `M`. -/
def weightSpace (M : Type) [AddCommGroup M] [Module H M] [Module k M] [IsScalarTower k H M]
    (χ : H →ₐ[k] k) : Submodule k M where
  carrier := {v : M | ∀ h : H, h • v = χ h • v}
  zero_mem' := by intro h; simp
  add_mem' := by
    intro a b ha hb h
    simp [smul_add, ha h, hb h]
  smul_mem' := by
    intro c v hv h
    rw [smul_comm_k_H, hv h, smul_comm]

lemma mem_weightSpace {M : Type} [AddCommGroup M] [Module H M] [Module k M] [IsScalarTower k H M]
    {χ : H →ₐ[k] k} {v : M} :
    v ∈ weightSpace k H M χ ↔ ∀ h : H, h • v = χ h • v := Iff.rfl

lemma isCompl_restrictScalars {M : Type} [AddCommGroup M] [Module H M] [Module k M]
    [IsScalarTower k H M] {U W : Submodule H M} (hUW : IsCompl U W) :
    IsCompl (U.restrictScalars k) (W.restrictScalars k) := by
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · intro ⟨hxU, hxW⟩
      have hx : x ∈ U ⊓ W := ⟨hxU, hxW⟩
      rw [hUW.inf_eq_bot] at hx
      exact hx
    · intro hx; subst hx; exact ⟨U.zero_mem, W.zero_mem⟩
  · rw [codisjoint_iff]
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
    exact Submodule.mem_sup.mpr ⟨u, hu, w, hw, rfl⟩

/-- Weight spaces split across a complementary decomposition of `H`-submodules. -/
noncomputable def weightSpaceComplEquiv {M : Type} [AddCommGroup M] [Module H M] [Module k M]
    [IsScalarTower k H M] {U W : Submodule H M} (hUW : IsCompl U W) (χ : H →ₐ[k] k) :
    (weightSpace k H U χ × weightSpace k H W χ) ≃ₗ[k] weightSpace k H M χ := by
  let f : (weightSpace k H U χ × weightSpace k H W χ) →ₗ[k] weightSpace k H M χ :=
    { toFun := fun p =>
        ⟨p.1.1.1 + p.2.1.1, fun h => by
          have h1 : h • (p.1.1 : U) = χ h • (p.1.1 : U) := p.1.2 h
          have h2 : h • (p.2.1 : W) = χ h • (p.2.1 : W) := p.2.2 h
          have h1' : h • p.1.1.1 = χ h • p.1.1.1 := congrArg Subtype.val h1
          have h2' : h • p.2.1.1 = χ h • p.2.1.1 := congrArg Subtype.val h2
          rw [smul_add, smul_add, h1', h2']⟩
      map_add' := fun p q => Subtype.ext (add_add_add_comm p.1.1.1 q.1.1.1 p.2.1.1 q.2.1.1)
      map_smul' := fun c p => Subtype.ext (smul_add c p.1.1.1 p.2.1.1).symm }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have hval : p.1.1.1 + p.2.1.1 = q.1.1.1 + q.2.1.1 := congrArg Subtype.val hpq
    have hdiff : p.1.1.1 - q.1.1.1 = q.2.1.1 - p.2.1.1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm q.2.1.1 q.1.1.1]; exact hval
    have hmemU : p.1.1.1 - q.1.1.1 ∈ U := U.sub_mem p.1.1.2 q.1.1.2
    have hmemW : p.1.1.1 - q.1.1.1 ∈ W := by rw [hdiff]; exact W.sub_mem q.2.1.2 p.2.1.2
    have h0 : p.1.1.1 - q.1.1.1 = 0 := by
      have hm : p.1.1.1 - q.1.1.1 ∈ U ⊓ W := ⟨hmemU, hmemW⟩
      rw [hUW.inf_eq_bot] at hm
      exact hm
    have hp1 : p.1.1.1 = q.1.1.1 := sub_eq_zero.mp h0
    have hp2 : p.2.1.1 = q.2.1.1 := by
      have : q.2.1.1 - p.2.1.1 = 0 := hdiff.symm.trans h0
      exact (sub_eq_zero.mp this).symm
    exact Prod.ext (Subtype.ext (Subtype.ext hp1)) (Subtype.ext (Subtype.ext hp2))
  · intro ⟨v, hv⟩
    have hvmem : v ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hvmem with ⟨u, hu, w, hw, rfl⟩
    have huw : ∀ h : H, h • u = χ h • u ∧ h • w = χ h • w := by
      intro h
      have htot : (h • u - χ h • u) + (h • w - χ h • w) = 0 := by
        have hv' := hv h
        rw [smul_add, smul_add] at hv'
        calc (h • u - χ h • u) + (h • w - χ h • w)
            = (h • u + h • w) - (χ h • u + χ h • w) := by abel
          _ = 0 := sub_eq_zero.mpr hv'
      have hneg : h • u - χ h • u = -(h • w - χ h • w) := eq_neg_of_add_eq_zero_left htot
      have hmU : h • u - χ h • u ∈ U := by
        refine U.sub_mem (U.smul_mem h hu) ?_
        rw [← algebraMap_smul H (χ h) u]
        exact U.smul_mem _ hu
      have hmW : h • u - χ h • u ∈ W := by
        rw [hneg]
        refine W.neg_mem (W.sub_mem (W.smul_mem h hw) ?_)
        rw [← algebraMap_smul H (χ h) w]
        exact W.smul_mem _ hw
      have hzU : h • u - χ h • u = 0 := by
        have hm : h • u - χ h • u ∈ U ⊓ W := ⟨hmU, hmW⟩
        rw [hUW.inf_eq_bot] at hm
        exact hm
      have hzW : h • w - χ h • w = 0 := by
        rw [hzU, zero_add] at htot
        exact htot
      exact ⟨sub_eq_zero.mp hzU, sub_eq_zero.mp hzW⟩
    refine ⟨(⟨⟨u, hu⟩, fun h => Subtype.ext (huw h).1⟩,
             ⟨⟨w, hw⟩, fun h => Subtype.ext (huw h).2⟩), ?_⟩
    exact Subtype.ext rfl

lemma finrank_weightSpace_eq_add {M : Type} [AddCommGroup M] [Module H M] [Module k M]
    [IsScalarTower k H M] [FiniteDimensional k M]
    {U W : Submodule H M} (hUW : IsCompl U W) (χ : H →ₐ[k] k) :
    Module.finrank k (weightSpace k H M χ) =
      Module.finrank k (weightSpace k H U χ) + Module.finrank k (weightSpace k H W χ) := by
  have : FiniteDimensional k U :=
    Module.Finite.of_injective (U.subtype.restrictScalars k) Subtype.val_injective
  have : FiniteDimensional k W :=
    Module.Finite.of_injective (W.subtype.restrictScalars k) Subtype.val_injective
  rw [← (weightSpaceComplEquiv k H hUW χ).finrank_eq, Module.finrank_prod]

lemma weightSpace_eq_bot_of_isCompl {M : Type} [AddCommGroup M] [Module H M] [Module k M]
    [IsScalarTower k H M] {U W : Submodule H M} (hUW : IsCompl U W) {χ : H →ₐ[k] k}
    (hU : weightSpace k H U χ = ⊥) (hW : weightSpace k H W χ = ⊥) :
    weightSpace k H M χ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨⟨⟨u, hu⟩, ⟨w, hw⟩⟩, hvw⟩ := (weightSpaceComplEquiv k H hUW χ).surjective ⟨v, hv⟩
  have hu0 : u = 0 := by
    rw [hU] at hu
    exact hu
  have hw0 : w = 0 := by
    rw [hW] at hw
    exact hw
  have hval : u.1 + w.1 = v := congrArg Subtype.val hvw
  rw [hu0, hw0] at hval
  simpa using hval.symm

lemma weightSpace_dim_one {S : Type} [AddCommGroup S] [Module H S] [Module k S]
    [IsScalarTower k H S] (hdim : Module.finrank k S = 1) :
    ∃ χ₀ : H →ₐ[k] k,
      Module.finrank k (weightSpace k H S χ₀) = 1 ∧
      ∀ χ : H →ₐ[k] k, χ ≠ χ₀ → weightSpace k H S χ = ⊥ := by
  have hpos : 0 < Module.finrank k S := by omega
  have : FiniteDimensional k S := Module.finite_of_finrank_pos hpos
  have : Nontrivial S := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  have hspan : Submodule.span k ({s₀} : Set S) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hs₀, hdim]
  have hcoord_ex : ∀ s : S, ∃ c : k, c • s₀ = s := by
    intro s
    have hs : s ∈ Submodule.span k ({s₀} : Set S) := by rw [hspan]; trivial
    exact Submodule.mem_span_singleton.mp hs
  let coord : S → k := fun s => Classical.choose (hcoord_ex s)
  have hcoord : ∀ s : S, coord s • s₀ = s := fun s => Classical.choose_spec (hcoord_ex s)
  have coord_eq : ∀ (c : k) (s : S), c • s₀ = s → coord s = c := fun c s hcs =>
    smul_left_injective k hs₀ ((hcoord s).trans hcs.symm)
  let χ₀ : H →ₐ[k] k :=
    { toFun := fun h => coord (h • s₀)
      map_one' := coord_eq 1 (1 • s₀) (by simp)
      map_mul' := fun a b => by
        apply coord_eq
        calc (coord (a • s₀) * coord (b • s₀)) • s₀
            = coord (b • s₀) • (coord (a • s₀) • s₀) := by rw [mul_comm, mul_smul]
          _ = coord (b • s₀) • (a • s₀) := by rw [hcoord]
          _ = a • (coord (b • s₀) • s₀) := (smul_comm_k_H _ _ _).symm
          _ = a • (b • s₀) := by rw [hcoord]
          _ = (a * b) • s₀ := (mul_smul _ _ _).symm
      map_zero' := coord_eq 0 (0 • s₀) (by simp)
      map_add' := fun a b => by
        apply coord_eq
        rw [add_smul, add_smul, hcoord (a • s₀), hcoord (b • s₀)]
      commutes' := fun r => by
        apply coord_eq
        exact (algebraMap_smul H r s₀).symm }
  have hact : ∀ (h : H) (s : S), h • s = χ₀ h • s := by
    intro h s
    calc h • s = h • (coord s • s₀) := by rw [hcoord]
      _ = coord s • (h • s₀) := smul_comm_k_H _ _ _
      _ = coord s • (coord (h • s₀) • s₀) := by rw [hcoord]
      _ = coord (h • s₀) • (coord s • s₀) := smul_comm _ _ _
      _ = χ₀ h • s := by rw [hcoord]; rfl
  refine ⟨χ₀, ?_, ?_⟩
  · have htop : weightSpace k H S χ₀ = ⊤ := by
      ext s
      simp only [Submodule.mem_top, iff_true, mem_weightSpace]
      intro h
      exact hact h s
    rw [htop, finrank_top, hdim]
  · intro χ hne
    rw [Submodule.eq_bot_iff]
    intro s hs
    have hne_h : ∃ h : H, χ h ≠ χ₀ h := by
      by_contra hall
      push Not at hall
      exact hne (AlgHom.ext hall)
    obtain ⟨h, hh⟩ := hne_h
    have hsub : (χ h - χ₀ h) • s = 0 := by
      rw [sub_smul, ← hs h, ← hact h s, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hs0
    · exact absurd (sub_eq_zero.mp h0) hh
    · exact hs0

lemma weightSpace_simple_dim_gt_one {S : Type} [AddCommGroup S] [Module H S] [Module k S]
    [IsScalarTower k H S] (hS : IsSimpleModule H S) (hgt : 1 < Module.finrank k S)
    (χ : H →ₐ[k] k) :
    weightSpace k H S χ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  by_contra hs0
  let L : Submodule H S :=
    { carrier := (Submodule.span k ({s} : Set S) : Set S)
      zero_mem' := (Submodule.span k ({s} : Set S)).zero_mem
      add_mem' := fun ha hb => (Submodule.span k ({s} : Set S)).add_mem ha hb
      smul_mem' := fun h x hx => by
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [smul_comm_k_H, hs h, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨c * χ h, rfl⟩ }
  have hLne : L ≠ ⊥ := by
    intro hbot
    have hmem : s ∈ L := Submodule.subset_span (Set.mem_singleton s)
    rw [hbot] at hmem
    exact hs0 hmem
  have hLtop : L = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top L).resolve_left hLne
  have hspantop : Submodule.span k ({s} : Set S) = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x ∈ L := by rw [hLtop]; trivial
    exact hx
  have hdim1 : Module.finrank k S = 1 := by
    rw [← finrank_top (R := k) (M := S), ← hspantop, finrank_span_singleton hs0]
  omega

/-- Master semisimple weight-space congruence: if every simple `H`-module has dimension `1` or `d`
(`1 < d`), then any finite-dimensional `H`-module `M` has finitely many nonzero weight spaces and
`finrank k M ≡ ∑ χ ∈ S, finrank k (weightSpace M χ) [MOD d]`. -/
theorem weightSpace_summary [IsSemisimpleRing H] (d : ℕ) (hd : 1 < d)
    (h_two : ∀ (W : Type) [AddCommGroup W] [Module H W] [Module k W] [IsScalarTower k H W],
      IsSimpleModule H W → Module.finrank k W = 1 ∨ Module.finrank k W = d) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module H M] [Module k M] [IsScalarTower k H M]
      [FiniteDimensional k M], Module.finrank k M = n →
      ∃ S : Finset (H →ₐ[k] k),
        (∀ χ : H →ₐ[k] k, χ ∉ S → weightSpace k H M χ = ⊥) ∧
        Module.finrank k M ≡ ∑ χ ∈ S, Module.finrank k (weightSpace k H M χ) [MOD d] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ _ _ hMn
    by_cases hn0 : n = 0
    · refine ⟨∅, ?_, ?_⟩
      · intro χ _
        rw [Submodule.eq_bot_iff]
        intro v _
        by_contra hv0
        have : Nontrivial M := ⟨⟨v, 0, hv0⟩⟩
        have hpos : 0 < Module.finrank k M := Module.finrank_pos
        omega
      · rw [hMn, hn0, Finset.sum_empty]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let P : ℕ → Prop := fun m => 0 < m ∧ ∃ U : Submodule H M, Module.finrank k U = m
      have hP : ∃ m, P m := by
        refine ⟨n, hn_pos, ⊤, ?_⟩
        let e : (⊤ : Submodule H M) ≃ₗ[k] M :=
          { toFun := fun x => x.1
            invFun := fun x => ⟨x, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [e.finrank_eq, hMn]
      classical
      let m := Nat.find hP
      have hm_spec : P m := Nat.find_spec hP
      obtain ⟨hm_pos, U, hU_dim⟩ := hm_spec
      have : FiniteDimensional k U :=
        Module.Finite.of_injective (U.subtype.restrictScalars k) Subtype.val_injective
      have hU_simple : IsSimpleModule H U := by
        rw [isSimpleModule_iff_isAtom]
        constructor
        · intro hbot
          have hsub : Subsingleton U := by
            constructor
            intro a b
            ext
            have ha : a.1 = 0 := by
              have hmem : a.1 ∈ (⊥ : Submodule H M) := hbot ▸ a.2
              exact hmem
            have hb : b.1 = 0 := by
              have hmem : b.1 ∈ (⊥ : Submodule H M) := hbot ▸ b.2
              exact hmem
            exact ha.trans hb.symm
          have h0 : Module.finrank k U = 0 := Module.finrank_zero_of_subsingleton
          omega
        · intro U' hU'lt
          by_contra hU'ne
          have : FiniteDimensional k U' :=
            Module.Finite.of_injective (U'.subtype.restrictScalars k) Subtype.val_injective
          have hU'nontriv : Nontrivial U' := by
            have : ∃ x : M, x ∈ U' ∧ x ≠ 0 := by
              by_contra hno
              push Not at hno
              apply hU'ne
              rw [Submodule.eq_bot_iff]
              exact hno
            obtain ⟨x, hx, hx0⟩ := this
            exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
          have hU'pos : 0 < Module.finrank k U' := Module.finrank_pos
          have hlt_k : U'.restrictScalars k < U.restrictScalars k := by
            refine lt_of_le_of_ne (fun x hx => hU'lt.le hx) ?_
            intro heq
            apply hU'lt.ne
            ext x
            exact SetLike.ext_iff.mp heq x
          have hU'dim_lt : Module.finrank k U' < Module.finrank k U := by
            have h1 : Module.finrank k U' = Module.finrank k (U'.restrictScalars k) := rfl
            have h2 : Module.finrank k U = Module.finrank k (U.restrictScalars k) := rfl
            rw [h1, h2]
            exact Submodule.finrank_lt_finrank_of_lt hlt_k
          have hPU' : P (Module.finrank k U') := ⟨hU'pos, U', rfl⟩
          exact Nat.find_min hP (by omega : Module.finrank k U' < m) hPU'
      have : IsSemisimpleModule H M := IsSemisimpleRing.isSemisimpleModule
      obtain ⟨W, hUW⟩ := exists_isCompl U
      have : FiniteDimensional k W :=
        Module.Finite.of_injective (W.subtype.restrictScalars k) Subtype.val_injective
      have hdim_sum : Module.finrank k U + Module.finrank k W = Module.finrank k M := by
        have h1 : Module.finrank k U = Module.finrank k (U.restrictScalars k) := rfl
        have h2 : Module.finrank k W = Module.finrank k (W.restrictScalars k) := rfl
        rw [h1, h2]
        exact Submodule.finrank_add_eq_of_isCompl (isCompl_restrictScalars k H hUW)
      have hW_lt : Module.finrank k W < n := by omega
      obtain ⟨SW, hSW_bot, hSW_mod⟩ := ih (Module.finrank k W) hW_lt W rfl
      rcases h_two U hU_simple with hU1 | hUd
      · obtain ⟨χ₀, hχ₀_dim, hχ₀_other⟩ := weightSpace_dim_one k H hU1
        refine ⟨insert χ₀ SW, ?_, ?_⟩
        · intro χ hχ
          have hne : χ ≠ χ₀ := fun h => hχ (by simp [h])
          have hnotSW : χ ∉ SW := fun h => hχ (Finset.mem_insert_of_mem h)
          exact weightSpace_eq_bot_of_isCompl k H hUW (hχ₀_other χ hne) (hSW_bot χ hnotSW)
        · have hsum_split :
              ∑ χ ∈ insert χ₀ SW, Module.finrank k (weightSpace k H M χ) =
                (∑ χ ∈ insert χ₀ SW, Module.finrank k (weightSpace k H U χ)) +
                (∑ χ ∈ insert χ₀ SW, Module.finrank k (weightSpace k H W χ)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun χ _ => finrank_weightSpace_eq_add k H hUW χ
          have hsumU : ∑ χ ∈ insert χ₀ SW, Module.finrank k (weightSpace k H U χ) = 1 := by
            rw [Finset.sum_eq_single χ₀]
            · exact hχ₀_dim
            · intro χ _ hne
              rw [hχ₀_other χ hne, finrank_bot]
            · intro hnot; exact absurd (Finset.mem_insert_self χ₀ SW) hnot
          have hsumW :
              ∑ χ ∈ insert χ₀ SW, Module.finrank k (weightSpace k H W χ) =
                ∑ χ ∈ SW, Module.finrank k (weightSpace k H W χ) := by
            symm
            apply Finset.sum_subset (Finset.subset_insert χ₀ SW)
            intro χ _ hnot
            rw [hSW_bot χ hnot, finrank_bot]
          rw [hsum_split, hsumU, hsumW, ← hdim_sum, hU1]
          exact Nat.ModEq.add_left 1 hSW_mod
      · have hUbot : ∀ χ : H →ₐ[k] k, weightSpace k H U χ = ⊥ :=
          weightSpace_simple_dim_gt_one k H hU_simple (by omega)
        refine ⟨SW, ?_, ?_⟩
        · intro χ hχ
          exact weightSpace_eq_bot_of_isCompl k H hUW (hUbot χ) (hSW_bot χ hχ)
        · have hsum_eq :
              ∑ χ ∈ SW, Module.finrank k (weightSpace k H M χ) =
                ∑ χ ∈ SW, Module.finrank k (weightSpace k H W χ) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [finrank_weightSpace_eq_add k H hUW χ, hUbot χ, finrank_bot, zero_add]
          rw [hsum_eq, ← hdim_sum, hUd]
          have hd0 : d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl d)
          simpa using Nat.ModEq.add hd0 hSW_mod

/-- For a semisimple `k`-algebra `H`, every character `χ : H →ₐ[k] k` has a 1-dimensional
left-integral weight space in the left regular module `H`. -/
lemma finrank_weightSpace_regular [IsSemisimpleRing H] (χ : H →ₐ[k] k) :
    Module.finrank k (weightSpace k H H χ) = 1 := by
  let I : Submodule H H :=
    { carrier := {x : H | χ x = 0}
      zero_mem' := χ.map_zero
      add_mem' := fun {a b} ha hb => by change χ (a + b) = 0; rw [map_add, ha, hb, add_zero]
      smul_mem' := fun h x hx => by change χ (h * x) = 0; rw [map_mul, hx, mul_zero] }
  have : IsSemisimpleModule H H := IsSemisimpleRing.isSemisimpleModule
  obtain ⟨L, hIL⟩ := exists_isCompl I
  have h1 : (1 : H) ∈ I ⊔ L := by rw [hIL.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp h1 with ⟨e₁, he₁, e₂, he₂, hesum⟩
  have hχe₁ : χ e₁ = 0 := he₁
  have hχe₂ : χ e₂ = 1 := by
    have := congrArg χ hesum
    rw [map_add, hχe₁, zero_add, map_one] at this
    exact this
  have he₂_ne : e₂ ≠ 0 := fun h => by rw [h, map_zero] at hχe₂; exact zero_ne_one hχe₂
  have he₂_mem : e₂ ∈ weightSpace k H H χ := by
    intro h
    have hmemL : h * e₂ - χ h • e₂ ∈ L := by
      refine L.sub_mem (L.smul_mem h he₂) ?_
      rw [← algebraMap_smul H (χ h) e₂]
      exact L.smul_mem _ he₂
    have hmemI : h * e₂ - χ h • e₂ ∈ I := by
      change χ (h * e₂ - χ h • e₂) = 0
      rw [map_sub, map_mul, hχe₂, mul_one, map_smul, hχe₂, smul_eq_mul, mul_one, sub_self]
    have h0 : h * e₂ - χ h • e₂ = 0 := by
      have hm : h * e₂ - χ h • e₂ ∈ I ⊓ L := ⟨hmemI, hmemL⟩
      rw [hIL.inf_eq_bot] at hm
      exact hm
    exact sub_eq_zero.mp h0
  have hspan : weightSpace k H H χ = Submodule.span k ({e₂} : Set H) := by
    apply le_antisymm
    · intro y hy
      let z : H := y - χ y • e₂
      have hz_wt : z ∈ weightSpace k H H χ :=
        (weightSpace k H H χ).sub_mem hy ((weightSpace k H H χ).smul_mem (χ y) he₂_mem)
      have hχz : χ z = 0 := by
        simp [z, hχe₂]
      let J : Submodule H H := Submodule.span H ({z} : Set H)
      obtain ⟨K, hJK⟩ := exists_isCompl J
      have h1JK : (1 : H) ∈ J ⊔ K := by rw [hJK.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp h1JK with ⟨j, hj, k', hk', hjk⟩
      rcases Submodule.mem_span_singleton.mp hj with ⟨a, rfl⟩
      have haj_sq : (a • z) * (a • z) = 0 := by
        change (a * z) * (a * z) = 0
        have hza : (z * a) * z = χ (z * a) • z := hz_wt (z * a)
        rw [map_mul, hχz, zero_mul, zero_smul] at hza
        calc (a * z) * (a * z) = a * ((z * a) * z) := by rw [mul_assoc, mul_assoc]
          _ = a * 0 := by rw [hza]
          _ = 0 := mul_zero a
      have hj_eq : a • z = (a • z) * k' := by
        calc a • z = (a • z) * 1 := (mul_one _).symm
          _ = (a • z) * (a • z + k') := by rw [hjk]
          _ = (a • z) * (a • z) + (a • z) * k' := mul_add _ _ _
          _ = (a • z) * k' := by rw [haj_sq, zero_add]
      have hj0 : a • z = 0 := by
        have hmK : a • z ∈ K := by
          rw [hj_eq]
          exact K.smul_mem (a • z) hk'
        have hm : a • z ∈ J ⊓ K := ⟨hj, hmK⟩
        rw [hJK.inf_eq_bot] at hm
        exact hm
      have hk'1 : k' = 1 := by rw [hj0, zero_add] at hjk; exact hjk
      have hz0 : z = 0 := by
        have hzJ : z ∈ J := Submodule.subset_span (Set.mem_singleton z)
        have hzK : z ∈ K := by
          have := K.smul_mem z hk'
          simpa [hk'1] using this
        have hm : z ∈ J ⊓ K := ⟨hzJ, hzK⟩
        rw [hJK.inf_eq_bot] at hm
        exact hm
      have hy_eq : y = χ y • e₂ := sub_eq_zero.mp hz0
      exact Submodule.mem_span_singleton.mpr ⟨χ y, hy_eq.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact he₂_mem
  rw [hspan, finrank_span_singleton he₂_ne]

end WeightSpaces

section HopfCharacters

variable {k H : Type} [Field k] [Ring H] [HopfAlgebra k H]

/-- Wrapper for algebra characters `H →ₐ[k] k` equipped with the convolution group structure. -/
structure CharGrp (k H : Type) [Field k] [Ring H] [HopfAlgebra k H] where
  toAlgHom : H →ₐ[k] k

lemma CharGrp.ext {χ₁ χ₂ : CharGrp k H} (h : ∀ x : H, χ₁.toAlgHom x = χ₂.toAlgHom x) :
    χ₁ = χ₂ := by
  cases χ₁; cases χ₂
  congr 1
  exact AlgHom.ext h

/-- Convolution product of characters `χ₁, χ₂ : H →ₐ[k] k`. -/
noncomputable def charMul (χ₁ χ₂ : CharGrp k H) : CharGrp k H :=
  ⟨(Algebra.TensorProduct.lmul' k).comp
    ((Algebra.TensorProduct.map χ₁.toAlgHom χ₂.toAlgHom).comp (Bialgebra.comulAlgHom k H))⟩

/-- Counit character `1 : CharGrp k H`. -/
noncomputable def charOne : CharGrp k H :=
  ⟨Bialgebra.counitAlgHom k H⟩

/-- Antipode inverse `χ⁻¹` of a character `χ : CharGrp k H`. -/
noncomputable def charInv (χ : CharGrp k H) : CharGrp k H :=
  ⟨{ toFun := fun h => χ.toAlgHom (HopfAlgebraStruct.antipode k h)
     map_one' := by rw [HopfAlgebra.antipode_one, map_one]
     map_mul' := fun a b => by
       rw [HopfAlgebra.antipode_mul_antidistrib, map_mul, mul_comm]
     map_zero' := by rw [map_zero, map_zero]
     map_add' := fun a b => by rw [map_add, map_add]
     commutes' := fun r => by
       simp [Algebra.algebraMap_eq_smul_one, HopfAlgebra.antipode_one] }⟩

lemma charMul_apply (χ₁ χ₂ : CharGrp k H) (h : H) :
    (charMul χ₁ χ₂).toAlgHom h =
      LinearMap.mul' k k
        ((TensorProduct.map χ₁.toAlgHom.toLinearMap χ₂.toAlgHom.toLinearMap)
          (CoalgebraStruct.comul (R := k) h)) := rfl

lemma charOne_apply (h : H) :
    (charOne (k := k) (H := H)).toAlgHom h = CoalgebraStruct.counit (R := k) h := rfl

lemma charInv_apply (χ : CharGrp k H) (h : H) :
    (charInv χ).toAlgHom h = χ.toAlgHom (HopfAlgebraStruct.antipode k h) := rfl

lemma charMul_assoc (χ₁ χ₂ χ₃ : CharGrp k H) :
    charMul (charMul χ₁ χ₂) χ₃ = charMul χ₁ (charMul χ₂ χ₃) := by
  apply CharGrp.ext
  intro h
  let L₁ : H ⊗[k] (H ⊗[k] H) →ₗ[k] k :=
    TensorProduct.lift (LinearMap.mk₂ k (fun a t =>
      χ₁.toAlgHom a * LinearMap.mul' k k
        (TensorProduct.map χ₂.toAlgHom.toLinearMap χ₃.toAlgHom.toLinearMap t))
      (fun a₁ a₂ t => by simp [map_add, add_mul])
      (fun c a t => by simp [map_smul, smul_eq_mul, mul_assoc])
      (fun a t₁ t₂ => by simp [map_add, mul_add])
      (fun c a t => by simp [map_smul, smul_eq_mul, mul_left_comm]))
  have hL₁_pure : ∀ a b c : H,
      L₁ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = χ₁.toAlgHom a * χ₂.toAlgHom b * χ₃.toAlgHom c := by
    intro a b c
    change χ₁.toAlgHom a * LinearMap.mul' k k (χ₂.toAlgHom b ⊗ₜ[k] χ₃.toAlgHom c) = _
    simp [LinearMap.mul'_apply, mul_assoc]
  have hRHS : ∀ t : H ⊗[k] H,
      L₁ (LinearMap.lTensor H (CoalgebraStruct.comul (R := k)) t) =
        LinearMap.mul' k k
          (TensorProduct.map χ₁.toAlgHom.toLinearMap (charMul χ₂ χ₃).toAlgHom.toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      change χ₁.toAlgHom a * LinearMap.mul' k k
        (TensorProduct.map χ₂.toAlgHom.toLinearMap χ₃.toAlgHom.toLinearMap
          (CoalgebraStruct.comul (R := k) b)) =
        LinearMap.mul' k k (χ₁.toAlgHom a ⊗ₜ[k] (charMul χ₂ χ₃).toAlgHom b)
      simp [LinearMap.mul'_apply, charMul_apply]
  have hLHS : ∀ t : H ⊗[k] H,
      L₁ (TensorProduct.assoc k H H H
        (LinearMap.rTensor H (CoalgebraStruct.comul (R := k)) t)) =
        LinearMap.mul' k k
          (TensorProduct.map (charMul χ₁ χ₂).toAlgHom.toLinearMap χ₃.toAlgHom.toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a c =>
      have hinner : ∀ u : H ⊗[k] H,
          L₁ (TensorProduct.assoc k H H H (u ⊗ₜ[k] c)) =
            LinearMap.mul' k k
              (TensorProduct.map χ₁.toAlgHom.toLinearMap χ₂.toAlgHom.toLinearMap u) *
              χ₃.toAlgHom c := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy, add_mul]
        | tmul x y =>
          simp only [TensorProduct.assoc_tmul, hL₁_pure, TensorProduct.map_tmul,
            AlgHom.toLinearMap_apply, LinearMap.mul'_apply]
      simpa [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        charMul_apply] using hinner (CoalgebraStruct.comul (R := k) a)
  have hco := congrArg (fun f => L₁ (f h)) (Coalgebra.coassoc (R := k) (A := H))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  rw [hLHS, hRHS] at hco
  exact hco

lemma charOne_mul (χ : CharGrp k H) : charMul charOne χ = χ := by
  apply CharGrp.ext
  intro h
  rw [charMul_apply]
  have hmap :
      TensorProduct.map (charOne (k := k) (H := H)).toAlgHom.toLinearMap χ.toAlgHom.toLinearMap =
        LinearMap.lTensor k χ.toAlgHom.toLinearMap ∘ₗ
          LinearMap.rTensor H (CoalgebraStruct.counit (R := k)) := by
    apply TensorProduct.ext'
    intro a b
    rfl
  rw [hmap, LinearMap.comp_apply]
  have hco := congrArg (fun f => f h) (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H))
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hco
  rw [hco]
  simp [LinearMap.mul'_apply]

lemma charInv_mul (χ : CharGrp k H) : charMul (charInv χ) χ = charOne := by
  apply CharGrp.ext
  intro h
  rw [charMul_apply, charOne_apply]
  have hlin :
      LinearMap.mul' k k ∘ₗ
        TensorProduct.map (charInv χ).toAlgHom.toLinearMap χ.toAlgHom.toLinearMap =
      χ.toAlgHom.toLinearMap ∘ₗ LinearMap.mul' k H ∘ₗ
        LinearMap.rTensor H (HopfAlgebraStruct.antipode k) := by
    apply TensorProduct.ext'
    intro a b
    simp [LinearMap.mul'_apply, charInv_apply]
  have h1 := congrArg (fun f => f (CoalgebraStruct.comul (R := k) h)) hlin
  simp only [LinearMap.comp_apply] at h1
  rw [h1]
  have hant := congrArg (fun f => χ.toAlgHom (f h))
    (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H))
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, AlgHom.commutes] at hant
  exact hant

noncomputable instance : Group (CharGrp k H) :=
  letI : Mul (CharGrp k H) := ⟨charMul⟩
  letI : One (CharGrp k H) := ⟨charOne⟩
  letI : Inv (CharGrp k H) := ⟨charInv⟩
  Group.ofLeftAxioms charMul_assoc charOne_mul charInv_mul

/-- Left winding automorphism `wind χ h = ∑ χ(h_{(1)}) • h_{(2)}`. -/
noncomputable def wind (χ : CharGrp k H) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map χ.toAlgHom (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

lemma wind_apply (χ : CharGrp k H) (h : H) :
    wind χ h =
      TensorProduct.lid k H
        (LinearMap.rTensor H χ.toAlgHom.toLinearMap (CoalgebraStruct.comul (R := k) h)) := rfl

lemma wind_one (h : H) : wind (1 : CharGrp k H) h = h := by
  rw [wind_apply]
  have hco := congrArg (fun f => f h) (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H))
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hco
  change TensorProduct.lid k H
    (LinearMap.rTensor H (CoalgebraStruct.counit (R := k)) (CoalgebraStruct.comul (R := k) h)) = h
  rw [hco]
  simp

lemma wind_comp (χ₁ χ₂ : CharGrp k H) (h : H) :
    wind χ₁ (wind χ₂ h) = wind (χ₂ * χ₁) h := by
  let L : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    TensorProduct.lift (LinearMap.mk₂ k (fun a t =>
      χ₂.toAlgHom a •
        TensorProduct.lid k H (LinearMap.rTensor H χ₁.toAlgHom.toLinearMap t))
      (fun a₁ a₂ t => by simp [map_add, add_smul])
      (fun c a t => by simp [map_smul, smul_eq_mul, mul_smul])
      (fun a t₁ t₂ => by simp [map_add, smul_add])
      (fun c a t => by rw [map_smul, map_smul, smul_comm]))
  have hL_pure : ∀ a b c : H,
      L (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (χ₂.toAlgHom a * χ₁.toAlgHom b) • c := by
    intro a b c
    change χ₂.toAlgHom a • (χ₁.toAlgHom b • c) = _
    rw [smul_smul]
  have hRHS : ∀ t : H ⊗[k] H,
      L (LinearMap.lTensor H (CoalgebraStruct.comul (R := k)) t) =
        wind χ₁ (TensorProduct.lid k H (LinearMap.rTensor H χ₂.toAlgHom.toLinearMap t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      change χ₂.toAlgHom a • wind χ₁ b = wind χ₁ (χ₂.toAlgHom a • b)
      rw [map_smul]
  have hLHS : ∀ t : H ⊗[k] H,
      L (TensorProduct.assoc k H H H
        (LinearMap.rTensor H (CoalgebraStruct.comul (R := k)) t)) =
        TensorProduct.lid k H
          (LinearMap.rTensor H (charMul χ₂ χ₁).toAlgHom.toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a c =>
      have hinner : ∀ u : H ⊗[k] H,
          L (TensorProduct.assoc k H H H (u ⊗ₜ[k] c)) =
            LinearMap.mul' k k
              (TensorProduct.map χ₂.toAlgHom.toLinearMap χ₁.toAlgHom.toLinearMap u) • c := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy, add_smul]
        | tmul x y =>
          simp only [TensorProduct.assoc_tmul, hL_pure, TensorProduct.map_tmul,
            AlgHom.toLinearMap_apply, LinearMap.mul'_apply]
      simpa [LinearMap.rTensor_tmul, charMul_apply] using
        hinner (CoalgebraStruct.comul (R := k) a)
  have hco := congrArg (fun f => L (f h)) (Coalgebra.coassoc (R := k) (A := H))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  rw [hLHS, hRHS] at hco
  exact hco.symm

lemma wind_inv_cancel_left (χ : CharGrp k H) (h : H) : wind χ (wind χ⁻¹ h) = h := by
  rw [wind_comp, inv_mul_cancel, wind_one]

lemma wind_inv_cancel_right (χ : CharGrp k H) (h : H) : wind χ⁻¹ (wind χ h) = h := by
  rw [wind_comp, mul_inv_cancel, wind_one]

end HopfCharacters

section AdjointModule

variable (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]

/-- Wrapper for `V →ₗ[k] V` parameterized by `H` to carry the Hopf adjoint `H`-module action
without clashing with `Module k`. -/
structure AdjEnd (k H V : Type) [Field k] [AddCommGroup V] [Module k V] where
  toLinearMap : V →ₗ[k] V

namespace AdjEnd

variable {k H V : Type} [Field k] [AddCommGroup V] [Module k V]

lemma ext {f g : AdjEnd k H V} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; congr

instance : Zero (AdjEnd k H V) := ⟨⟨0⟩⟩
instance : Add (AdjEnd k H V) := ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap⟩⟩
instance : Neg (AdjEnd k H V) := ⟨fun f => ⟨-f.toLinearMap⟩⟩
instance : Sub (AdjEnd k H V) := ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap⟩⟩
instance : SMul ℕ (AdjEnd k H V) := ⟨fun n f => ⟨n • f.toLinearMap⟩⟩

instance : AddCommGroup (AdjEnd k H V) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)

instance : Module k (AdjEnd k H V) where
  smul c f := ⟨c • f.toLinearMap⟩
  one_smul _ := ext (one_smul k _)
  mul_smul c₁ c₂ _ := ext (mul_smul c₁ c₂ _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c₁ c₂ _ := ext (add_smul c₁ c₂ _)
  zero_smul _ := ext (zero_smul k _)

@[simp] lemma toLinearMap_zero : (0 : AdjEnd k H V).toLinearMap = 0 := rfl
@[simp] lemma toLinearMap_add (f g : AdjEnd k H V) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl
@[simp] lemma toLinearMap_smul (c : k) (f : AdjEnd k H V) :
    (c • f).toLinearMap = c • f.toLinearMap := rfl

/-- Linear equivalence between `AdjEnd k H V` and `V →ₗ[k] V`. -/
def linearEquiv : AdjEnd k H V ≃ₗ[k] (V →ₗ[k] V) where
  toFun := AdjEnd.toLinearMap
  invFun := AdjEnd.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AdjEnd

/-- Left action of `H` on `V` as a `k`-linear endomorphism. -/
def actL (h : H) : V →ₗ[k] V where
  toFun v := h • v
  map_add' x y := smul_add h x y
  map_smul' c v := smul_comm_k_H c h v

@[simp] lemma actL_apply (h : H) (v : V) : actL k H V h v = h • v := rfl

/-- Tensor-product operator `a ⊗ b ↦ (f ↦ a • f (S b • ·))`. -/
noncomputable def adjOp : H ⊗[k] H →ₗ[k] (AdjEnd k H V →ₗ[k] AdjEnd k H V) :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun a b =>
        { toFun := fun f =>
            ⟨(actL k H V a).comp (f.toLinearMap.comp (actL k H V (HopfAlgebraStruct.antipode k b)))⟩
          map_add' := fun f g => by
            apply AdjEnd.ext; ext v; simp [smul_add]
          map_smul' := fun c f => by
            apply AdjEnd.ext; ext v; simp })
      (fun a₁ a₂ b => by
        ext f; apply AdjEnd.ext; ext v; simp [add_smul])
      (fun c a b => by
        ext f; apply AdjEnd.ext; ext v; simp [smul_assoc])
      (fun a b₁ b₂ => by
        ext f; apply AdjEnd.ext; ext v; simp [map_add, add_smul])
      (fun c a b => by
        ext f; apply AdjEnd.ext; ext v; simp [map_smul, smul_assoc]))

lemma adjOp_tmul (a b : H) (f : AdjEnd k H V) (v : V) :
    (adjOp k H V (a ⊗ₜ[k] b) f).toLinearMap v =
      a • f.toLinearMap (HopfAlgebraStruct.antipode k b • v) :=
  rfl

lemma adjOp_mul (t₁ t₂ : H ⊗[k] H) (f : AdjEnd k H V) :
    adjOp k H V (t₁ * t₂) f = adjOp k H V t₁ (adjOp k H V t₂ f) := by
  induction t₁ using TensorProduct.induction_on generalizing f with
  | zero => simp
  | add x y hx hy => simp [add_mul, map_add, hx, hy]
  | tmul a₁ a₂ =>
    induction t₂ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [mul_add, map_add, hx, hy]
    | tmul b₁ b₂ =>
      apply AdjEnd.ext
      ext v
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [adjOp_tmul, HopfAlgebra.antipode_mul_antidistrib, mul_smul]

/-- The Hopf adjoint `H`-module structure on `AdjEnd k H V`. -/
noncomputable instance adjModule : Module H (AdjEnd k H V) where
  smul h f := adjOp k H V (CoalgebraStruct.comul (R := k) h) f
  one_smul f := by
    apply AdjEnd.ext
    ext v
    change (adjOp k H V (CoalgebraStruct.comul (R := k) (1 : H)) f).toLinearMap v = f.toLinearMap v
    rw [Bialgebra.comul_one]
    change (adjOp k H V ((1 : H) ⊗ₜ[k] (1 : H)) f).toLinearMap v = f.toLinearMap v
    simp [adjOp_tmul, HopfAlgebra.antipode_one]
  mul_smul a b f := by
    change adjOp k H V (CoalgebraStruct.comul (R := k) (a * b)) f =
      adjOp k H V (CoalgebraStruct.comul (R := k) a)
        (adjOp k H V (CoalgebraStruct.comul (R := k) b) f)
    rw [Bialgebra.comul_mul, adjOp_mul]
  smul_zero h := map_zero _
  smul_add h f g := map_add _ f g
  add_smul a b f := by
    change adjOp k H V (CoalgebraStruct.comul (R := k) (a + b)) f =
      adjOp k H V (CoalgebraStruct.comul (R := k) a) f +
      adjOp k H V (CoalgebraStruct.comul (R := k) b) f
    simp [map_add]
  zero_smul f := by
    change adjOp k H V (CoalgebraStruct.comul (R := k) (0 : H)) f = 0
    simp

instance adj_isScalarTower : IsScalarTower k H (AdjEnd k H V) where
  smul_assoc c h f := by
    change adjOp k H V (CoalgebraStruct.comul (R := k) (c • h)) f =
      c • adjOp k H V (CoalgebraStruct.comul (R := k) h) f
    rw [map_smul, map_smul, LinearMap.smul_apply]

lemma adj_smul_eq (h : H) (f : AdjEnd k H V) :
    h • f = adjOp k H V (CoalgebraStruct.comul (R := k) h) f := rfl

/-- Twisted `H`-linearity predicate characterizing the `χ`-weight space of `AdjEnd k H V`. -/
def IsTwistedLinear (χ : CharGrp k H) (f : V →ₗ[k] V) : Prop :=
  ∀ (h : H) (v : V), h • f v = f (wind χ h • v)

/-- Fundamental Hopf equivalence: `f ∈ weightSpace (AdjEnd k H V) χ ↔ IsTwistedLinear χ f`. -/
lemma mem_weightSpace_adjEnd_iff (χ : CharGrp k H) (f : AdjEnd k H V) :
    f ∈ weightSpace k H (AdjEnd k H V) χ.toAlgHom ↔ IsTwistedLinear k H V χ f.toLinearMap := by
  constructor
  · intro hf h v
    let Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] V :=
      TensorProduct.lift (LinearMap.mk₂ k (fun a t =>
        a • (TensorProduct.lift (LinearMap.mk₂ k (fun b c =>
          f.toLinearMap (HopfAlgebraStruct.antipode k b • (c • v)))
          (fun b₁ b₂ c => by simp [map_add, add_smul])
          (fun r b c => by simp [map_smul, smul_assoc])
          (fun b c₁ c₂ => by simp [add_smul, smul_add, map_add])
          (fun r b c => by simp [smul_assoc, smul_comm_k_H, map_smul])) t))
        (fun a₁ a₂ t => by simp [add_smul])
        (fun r a t => by simp [smul_assoc])
        (fun a t₁ t₂ => by simp [map_add, smul_add])
        (fun r a t => by simp [map_smul, smul_comm_k_H]))
    have hΦ_pure : ∀ a b c : H,
        Φ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = a • f.toLinearMap (HopfAlgebraStruct.antipode k b • (c • v)) :=
      fun _ _ _ => rfl
    have hLHS : ∀ t : H ⊗[k] H,
        Φ (LinearMap.lTensor H (CoalgebraStruct.comul (R := k)) t) =
          (TensorProduct.rid k H (LinearMap.lTensor H (CoalgebraStruct.counit (R := k)) t)) •
            f.toLinearMap v := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, add_smul, hx, hy]
      | tmul a x =>
        have hinner : ∀ u : H ⊗[k] H,
            Φ (a ⊗ₜ[k] u) =
              a • f.toLinearMap
                ((LinearMap.mul' k H (LinearMap.rTensor H (HopfAlgebraStruct.antipode k) u)) • v) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.tmul_add, map_add, add_smul, smul_add, hu₁, hu₂]
          | tmul b c =>
            simp only [hΦ_pure, LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_smul]
        have hant := congrArg (fun g => g x) (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H))
        simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hant
        rw [LinearMap.lTensor_tmul, hinner, hant, algebraMap_smul, map_smul, smul_comm_k_H]
        simp [smul_assoc]
    have hRHS : ∀ t : H ⊗[k] H,
        Φ (TensorProduct.assoc k H H H (LinearMap.rTensor H (CoalgebraStruct.comul (R := k)) t)) =
          f.toLinearMap
            ((TensorProduct.lid k H (LinearMap.rTensor H χ.toAlgHom.toLinearMap t)) • v) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, add_smul, hx, hy]
      | tmul x c =>
        have hinner : ∀ u : H ⊗[k] H,
            Φ (TensorProduct.assoc k H H H (u ⊗ₜ[k] c)) =
              (adjOp k H V u f).toLinearMap (c • v) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.add_tmul, map_add, hu₁, hu₂]
          | tmul a b =>
            simp only [TensorProduct.assoc_tmul, hΦ_pure, adjOp_tmul]
        rw [LinearMap.rTensor_tmul, hinner]
        have hfx : (adjOp k H V (CoalgebraStruct.comul (R := k) x) f).toLinearMap (c • v) =
            χ.toAlgHom x • f.toLinearMap (c • v) := by
          have := congrArg (fun g : AdjEnd k H V => g.toLinearMap (c • v)) (hf x)
          rw [adj_smul_eq] at this
          simpa using this
        rw [hfx]
        simp [smul_assoc]
    have hco := congrArg (fun g => Φ (g h)) (Coalgebra.coassoc (R := k) (A := H))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
    rw [hRHS, hLHS] at hco
    have hcounit := congrArg (fun g => g h) (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H))
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hcounit
    rw [hcounit, TensorProduct.rid_tmul, one_smul] at hco
    exact hco.symm
  · intro hf h
    apply AdjEnd.ext
    ext v
    let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] V :=
      TensorProduct.lift (LinearMap.mk₂ k (fun a t =>
        χ.toAlgHom a • (TensorProduct.lift (LinearMap.mk₂ k (fun b c =>
          f.toLinearMap (b • (HopfAlgebraStruct.antipode k c • v)))
          (fun b₁ b₂ c => by simp [add_smul])
          (fun r b c => by simp [smul_assoc])
          (fun b c₁ c₂ => by simp [map_add, add_smul, smul_add])
          (fun r b c => by simp [map_smul, smul_assoc, smul_comm_k_H])) t))
        (fun a₁ a₂ t => by simp [map_add, add_smul])
        (fun r a t => by simp [map_smul, smul_eq_mul, mul_smul])
        (fun a t₁ t₂ => by simp [map_add, smul_add])
        (fun r a t => by rw [map_smul, smul_comm]))
    have hΨ_pure : ∀ a b c : H,
        Ψ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = χ.toAlgHom a • f.toLinearMap (b • (HopfAlgebraStruct.antipode k c • v)) :=
      fun _ _ _ => rfl
    have hLHS : ∀ t : H ⊗[k] H,
        Ψ (LinearMap.lTensor H (CoalgebraStruct.comul (R := k)) t) =
          χ.toAlgHom (TensorProduct.rid k H (LinearMap.lTensor H (CoalgebraStruct.counit (R := k)) t)) •
            f.toLinearMap v := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, add_smul, hx, hy]
      | tmul a x =>
        have hinner : ∀ u : H ⊗[k] H,
            Ψ (a ⊗ₜ[k] u) =
              χ.toAlgHom a • f.toLinearMap
                ((LinearMap.mul' k H (LinearMap.lTensor H (HopfAlgebraStruct.antipode k) u)) • v) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.tmul_add, map_add, add_smul, smul_add, hu₁, hu₂]
          | tmul b c =>
            simp only [hΨ_pure, LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_smul]
        have hant := congrArg (fun g => g x) (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H))
        simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hant
        rw [LinearMap.lTensor_tmul, hinner, hant, algebraMap_smul, map_smul, smul_smul]
        simp [mul_comm]
    have hRHS : ∀ t : H ⊗[k] H,
        Ψ (TensorProduct.assoc k H H H (LinearMap.rTensor H (CoalgebraStruct.comul (R := k)) t)) =
          (adjOp k H V t f).toLinearMap v := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul x c =>
        have hinner : ∀ u : H ⊗[k] H,
            Ψ (TensorProduct.assoc k H H H (u ⊗ₜ[k] c)) =
              f.toLinearMap
                ((TensorProduct.lid k H (LinearMap.rTensor H χ.toAlgHom.toLinearMap u)) •
                  (HopfAlgebraStruct.antipode k c • v)) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.add_tmul, map_add, add_smul, hu₁, hu₂]
          | tmul a b =>
            simp only [TensorProduct.assoc_tmul, hΨ_pure, LinearMap.rTensor_tmul,
              AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, smul_assoc, map_smul]
        rw [LinearMap.rTensor_tmul, hinner]
        change f.toLinearMap (wind χ x • (HopfAlgebraStruct.antipode k c • v)) =
          x • f.toLinearMap (HopfAlgebraStruct.antipode k c • v)
        exact (hf x (HopfAlgebraStruct.antipode k c • v)).symm
    have hco := congrArg (fun g => Ψ (g h)) (Coalgebra.coassoc (R := k) (A := H))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
    rw [hRHS, hLHS] at hco
    have hcounit := congrArg (fun g => g h) (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H))
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hcounit
    rw [hcounit, TensorProduct.rid_tmul, one_smul] at hco
    rw [adj_smul_eq]
    simpa [AdjEnd.toLinearMap_smul] using hco

omit [IsScalarTower k H V] in
/-- Any nonzero `χ`-twisted linear map on a simple finite-dimensional `H`-module is bijective. -/
lemma bijective_of_isTwistedLinear [FiniteDimensional k V]
    (hV : IsSimpleModule H V) {χ : CharGrp k H} {f : V →ₗ[k] V}
    (hf0 : f ≠ 0) (hf : IsTwistedLinear k H V χ f) : Function.Bijective f := by
  let K : Submodule H V :=
    { carrier := {v : V | f v = 0}
      zero_mem' := map_zero f
      add_mem' := fun {a b} ha hb => by change f (a + b) = 0; rw [map_add, ha, hb, add_zero]
      smul_mem' := fun h v hv => by
        change f (h • v) = 0
        rw [← wind_inv_cancel_left χ h, ← hf (wind χ⁻¹ h) v, hv, smul_zero] }
  have hKne : K ≠ ⊤ := by
    intro htop
    apply hf0
    ext v
    have hv : v ∈ K := by rw [htop]; trivial
    exact hv
  have hKbot : K = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_right hKne
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hvK : v ∈ K := hv
    rw [hKbot] at hvK
    exact hvK
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Schur's lemma for twisted intertwiners over an algebraically closed field. -/
lemma isTwistedLinear_unique_up_to_scalar [IsAlgClosed k] [FiniteDimensional k V]
    (hV : IsSimpleModule H V) {χ : CharGrp k H} {f g : V →ₗ[k] V}
    (hf0 : f ≠ 0) (hf : IsTwistedLinear k H V χ f) (hg : IsTwistedLinear k H V χ g) :
    ∃ c : k, g = c • f := by
  have hbij := bijective_of_isTwistedLinear k H V hV hf0 hf
  let e : V ≃ₗ[k] V := LinearEquiv.ofBijective f hbij
  have he_apply : ∀ x : V, f (e.symm x) = x := e.apply_symm_apply
  let u : Module.End k V := e.symm.toLinearMap.comp g
  have hu_H : ∀ (h : H) (v : V), u (h • v) = h • u v := by
    intro h v
    apply e.injective
    change f (e.symm (g (h • v))) = f (h • e.symm (g v))
    rw [he_apply]
    have h1 : g (h • v) = wind χ⁻¹ h • g v := by
      conv_lhs => rw [← wind_inv_cancel_left χ h]
      exact (hg (wind χ⁻¹ h) v).symm
    have h2 : f (h • e.symm (g v)) = wind χ⁻¹ h • f (e.symm (g v)) := by
      conv_lhs => rw [← wind_inv_cancel_left χ h]
      exact (hf (wind χ⁻¹ h) (e.symm (g v))).symm
    rw [h1, h2, he_apply]
  have : Nontrivial V := hV.nontrivial
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue u
  let E : Submodule H V :=
    { carrier := {v : V | u v = c • v}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change u (a + b) = c • (a + b)
        rw [map_add, ha, hb, smul_add]
      smul_mem' := fun h v hv => by
        change u (h • v) = c • (h • v)
        rw [hu_H h v, hv, smul_comm_k_H] }
  have hEne : E ≠ ⊥ := by
    intro hbot
    apply hc
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' : u v = c • v := Module.End.mem_eigenspace_iff.mp hv
    have hvE : v ∈ E := hv'
    rw [hbot] at hvE
    exact hvE
  have hEtop : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left hEne
  refine ⟨c, ?_⟩
  ext v
  have hvE : u v = c • v := by
    have hm : v ∈ E := by rw [hEtop]; trivial
    exact hm
  have hfv := congrArg f hvE
  change f (e.symm (g v)) = f (c • v) at hfv
  rw [he_apply, map_smul] at hfv
  exact hfv

omit [IsScalarTower k H V] in
/-- Stabilizer subgroup of characters `χ` admitting a nonzero `χ`-twisted intertwiner on `V`. -/
def stabSubgroup [FiniteDimensional k V] (hV : IsSimpleModule H V) : Subgroup (CharGrp k H) where
  carrier := {χ : CharGrp k H | ∃ f : V →ₗ[k] V, f ≠ 0 ∧ IsTwistedLinear k H V χ f}
  one_mem' := by
    refine ⟨LinearMap.id, ?_, fun h v => by simp [wind_one]⟩
    have : Nontrivial V := hV.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro h0
    exact hv (congrArg (fun g : V →ₗ[k] V => g v) h0)
  mul_mem' := by
    intro χ₁ χ₂ ⟨f₁, hf₁0, hf₁⟩ ⟨f₂, hf₂0, hf₂⟩
    have hb₁ := bijective_of_isTwistedLinear k H V hV hf₁0 hf₁
    have hb₂ := bijective_of_isTwistedLinear k H V hV hf₂0 hf₂
    refine ⟨f₁.comp f₂, ?_, ?_⟩
    · intro h0
      have : Nontrivial V := hV.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have h1 : f₁ (f₂ v) = 0 := congrArg (fun g : V →ₗ[k] V => g v) h0
      have h2 : f₂ v = 0 := hb₁.1 (h1.trans (map_zero f₁).symm)
      exact hv (hb₂.1 (h2.trans (map_zero f₂).symm))
    · intro h v
      simp only [LinearMap.comp_apply]
      rw [hf₁ h (f₂ v), hf₂ (wind χ₁ h) v, wind_comp]
  inv_mem' := by
    intro χ ⟨f, hf0, hf⟩
    have hb := bijective_of_isTwistedLinear k H V hV hf0 hf
    let e : V ≃ₗ[k] V := LinearEquiv.ofBijective f hb
    have he_apply : ∀ x : V, f (e.symm x) = x := e.apply_symm_apply
    refine ⟨e.symm.toLinearMap, ?_, ?_⟩
    · intro h0
      have : Nontrivial V := hV.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have h1 : e.symm v = 0 := congrArg (fun g : V →ₗ[k] V => g v) h0
      exact hv (e.symm.injective (h1.trans (map_zero e.symm).symm))
    · intro h v
      apply e.injective
      change f (h • e.symm v) = f (e.symm (wind χ⁻¹ h • v))
      rw [he_apply]
      conv_lhs => rw [← wind_inv_cancel_left χ h]
      rw [← hf (wind χ⁻¹ h) (e.symm v), he_apply]

lemma finrank_weightSpace_adjEnd [IsAlgClosed k] [FiniteDimensional k V]
    (hV : IsSimpleModule H V) (χ : CharGrp k H) [Decidable (χ ∈ stabSubgroup k H V hV)] :
    Module.finrank k (weightSpace k H (AdjEnd k H V) χ.toAlgHom) =
      if χ ∈ stabSubgroup k H V hV then 1 else 0 := by
  by_cases hmem : χ ∈ stabSubgroup k H V hV
  · rw [if_pos hmem]
    obtain ⟨f, hf0, hf⟩ := hmem
    let F : AdjEnd k H V := ⟨f⟩
    have hF0 : F ≠ 0 := fun h => hf0 (congrArg AdjEnd.toLinearMap h)
    have hFmem : F ∈ weightSpace k H (AdjEnd k H V) χ.toAlgHom :=
      (mem_weightSpace_adjEnd_iff k H V χ F).mpr hf
    have hspan :
        weightSpace k H (AdjEnd k H V) χ.toAlgHom = Submodule.span k ({F} : Set (AdjEnd k H V)) := by
      apply le_antisymm
      · intro g hg
        have hg' : IsTwistedLinear k H V χ g.toLinearMap :=
          (mem_weightSpace_adjEnd_iff k H V χ g).mp hg
        obtain ⟨c, hc⟩ := isTwistedLinear_unique_up_to_scalar k H V hV hf0 hf hg'
        exact Submodule.mem_span_singleton.mpr ⟨c, (AdjEnd.ext hc).symm⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hFmem
    rw [hspan, finrank_span_singleton hF0]
  · rw [if_neg hmem]
    have hbot : weightSpace k H (AdjEnd k H V) χ.toAlgHom = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro g hg
      by_contra hg0
      have hg0' : g.toLinearMap ≠ 0 := fun h => hg0 (AdjEnd.ext h)
      exact hmem ⟨g.toLinearMap, hg0', (mem_weightSpace_adjEnd_iff k H V χ g).mp hg⟩
    rw [hbot, finrank_bot]

/-- Main proof of the two-degree Kaplansky sixth conjecture (`mo-108404.R2.H1`). -/
theorem two_degree_kaplansky : OMA.R_mo_108404_R2.H1 := by
  intro k _ _ _ H _ _ _ _ d h_two V _ _ _ _ hV
  have hVpos : 0 < Module.finrank k V :=
    OMA.R_mo_108404_R2.finrank_pos_of_isSimpleModule k H V hV
  rcases h_two V hV with hV1 | hVd
  · rw [hV1]; exact one_dvd _
  · by_cases hd1 : d = 1
    · rw [hVd, hd1]; exact one_dvd _
    · have hd : 1 < d := by omega
      have : FiniteDimensional k V := Module.finite_of_finrank_pos hVpos
      -- Step 1: Apply master weight-space congruence to the left regular module H.
      obtain ⟨SH, hSH_bot, hSH_mod⟩ := weightSpace_summary k H d hd h_two (Module.finrank k H) H rfl
      have hSH_all : ∀ χ : H →ₐ[k] k, χ ∈ SH := by
        intro χ
        by_contra hnot
        have h1 : Module.finrank k (weightSpace k H H χ) = 1 :=
          finrank_weightSpace_regular k H χ
        rw [hSH_bot χ hnot, finrank_bot] at h1
        omega
      let : Fintype (H →ₐ[k] k) := ⟨SH, hSH_all⟩
      have hSH_card : SH.card = Fintype.card (H →ₐ[k] k) := by
        have h : SH = Finset.univ := by ext χ; simp [hSH_all χ]
        rw [h, Finset.card_univ]
      have hH_mod_card : Module.finrank k H ≡ Fintype.card (H →ₐ[k] k) [MOD d] := by
        have hsum : ∑ χ ∈ SH, Module.finrank k (weightSpace k H H χ) = SH.card := by
          calc ∑ χ ∈ SH, Module.finrank k (weightSpace k H H χ)
              = ∑ _χ ∈ SH, 1 := Finset.sum_congr rfl fun χ _ => finrank_weightSpace_regular k H χ
            _ = SH.card := by simp
        rw [hsum, hSH_card] at hSH_mod
        exact hSH_mod
      -- Transfer Fintype to CharGrp k H.
      let eChar : CharGrp k H ≃ (H →ₐ[k] k) :=
        { toFun := CharGrp.toAlgHom
          invFun := CharGrp.mk
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let : Fintype (CharGrp k H) := Fintype.ofEquiv (H →ₐ[k] k) eChar.symm
      have hcard_G : Nat.card (CharGrp k H) = Fintype.card (H →ₐ[k] k) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr eChar]
      -- Step 2: Apply master weight-space congruence to the adjoint module AdjEnd k H V.
      have : FiniteDimensional k (AdjEnd k H V) :=
        Module.Finite.equiv (AdjEnd.linearEquiv (k := k) (H := H) (V := V)).symm
      have hdim_adj : Module.finrank k (AdjEnd k H V) = d * d := by
        rw [(AdjEnd.linearEquiv (k := k) (H := H) (V := V)).finrank_eq,
            Module.finrank_linearMap k k V V, hVd]
      obtain ⟨SE, hSE_bot, hSE_mod⟩ :=
        weightSpace_summary k H d hd h_two (Module.finrank k (AdjEnd k H V)) (AdjEnd k H V) rfl
      classical
      let Stab := stabSubgroup k H V hV
      have hSE_sum :
          ∑ χ ∈ SE, Module.finrank k (weightSpace k H (AdjEnd k H V) χ) =
            Nat.card Stab := by
        have hsum_univ :
            ∑ χ ∈ SE, Module.finrank k (weightSpace k H (AdjEnd k H V) χ) =
              ∑ χ : H →ₐ[k] k, Module.finrank k (weightSpace k H (AdjEnd k H V) χ) := by
          apply Finset.sum_subset (Finset.subset_univ SE)
          intro χ _ hnot
          rw [hSE_bot χ hnot, finrank_bot]
        rw [hsum_univ]
        have hsum_G :
            ∑ χ : H →ₐ[k] k, Module.finrank k (weightSpace k H (AdjEnd k H V) χ) =
              ∑ χ : CharGrp k H, Module.finrank k (weightSpace k H (AdjEnd k H V) χ.toAlgHom) :=
          Fintype.sum_equiv eChar.symm _ _ fun _ => rfl
        rw [hsum_G]
        have hsum_ind :
            ∑ χ : CharGrp k H, Module.finrank k (weightSpace k H (AdjEnd k H V) χ.toAlgHom) =
              ∑ χ : CharGrp k H, (if χ ∈ Stab then 1 else 0) :=
          Fintype.sum_congr _ _ fun χ => finrank_weightSpace_adjEnd k H V hV χ
        rw [hsum_ind, Finset.sum_boole, Nat.cast_id]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hdim_adj, hSE_sum] at hSE_mod
      have hd_dvd_stab : d ∣ Nat.card Stab := by
        rw [← Nat.modEq_zero_iff_dvd]
        exact hSE_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr ⟨d, rfl⟩)
      -- Step 3: Lagrange's theorem gives Nat.card Stab ∣ Nat.card (CharGrp k H), hence d ∣ finrank k H.
      have hstab_dvd_G : Nat.card Stab ∣ Nat.card (CharGrp k H) :=
        Subgroup.card_subgroup_dvd_card Stab
      have hd_dvd_G : d ∣ Fintype.card (H →ₐ[k] k) := by
        rw [← hcard_G]
        exact dvd_trans hd_dvd_stab hstab_dvd_G
      rw [hVd]
      rw [← Nat.modEq_zero_iff_dvd]
      exact hH_mod_card.trans (Nat.modEq_zero_iff_dvd.mpr hd_dvd_G)

end AdjointModule

end MO108404_R2_H1

theorem OMA.solution : OMA.R_mo_108404_R2.H1 :=
  MO108404_R2_H1.two_degree_kaplansky

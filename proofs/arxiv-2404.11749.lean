import OMAStatements.S_arxiv_2404_11749
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2404_11749
open TensorProduct

variable {n : ℕ} {Chat : Fin (n + 1) → Fin (n + 1) → ℤ} {d : Fin (n + 1) → ℕ} {q : ℂˣ}

theorem comps {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
    (hN : ∀ u : Uqb Chat d q, ∀ v ∈ N, ρ u v ∈ N) (s : Finset (Fin n → ℂˣ)) :
    ∀ f : (Fin n → ℂˣ) → V, (∀ ω ∈ s, f ω ∈ weightSpace ρ ω) → ∑ ω ∈ s, f ω ∈ N →
      ∀ ω ∈ s, f ω ∈ N := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro f hf hs ω0 h0
    by_cases h : ∃ ω1 ∈ s, ω1 ≠ ω0
    · obtain ⟨ω1, h1, hne⟩ := h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      let g := fun ω : Fin n → ℂˣ => ((ω i : ℂ) - (ω1 i : ℂ)) • f ω
      have hsum : ∑ ω ∈ s.erase ω1, g ω ∈ N := by
        rw [Finset.sum_erase s (by simp [g])]
        have : ∑ ω ∈ s, g ω = ρ (kGen Chat d q i) (∑ ω ∈ s, f ω) - (ω1 i : ℂ) • ∑ ω ∈ s, f ω := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω hω => ?_
          rw [hf ω hω i]; simp only [g, sub_smul]
        rw [this]
        exact N.sub_mem (hN _ _ hs) (N.smul_mem _ hs)
      have := ih _ (Finset.erase_ssubset h1) g
        (fun ω hω => Submodule.smul_mem _ _ (hf ω (Finset.mem_of_mem_erase hω))) hsum ω0
        (Finset.mem_erase.mpr ⟨hne.symm, h0⟩)
      refine (N.smul_mem_iff ?_).mp this
      rw [sub_ne_zero]
      exact fun e => hi (Units.ext e).symm
    · push Not at h
      have : s = {ω0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, h⟩
      rw [this, Finset.sum_singleton] at hs
      exact hs

theorem indep {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V) : iSupIndep (weightSpace ρ) := by
  classical
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  rw [iSup_subtype', Submodule.mem_iSup_iff_exists_finsupp] at hx'
  obtain ⟨f, hf, hsum⟩ := hx'
  let g : (Fin n → ℂˣ) →₀ V := f.mapDomain Subtype.val - Finsupp.single i x
  have hfi : f.mapDomain Subtype.val i = 0 :=
    Finsupp.mapDomain_notin_range _ _ (by simp)
  have hg : ∀ ω, g ω ∈ weightSpace ρ ω := by
    intro ω
    by_cases h : ω = i
    · subst h
      simp only [g, Finsupp.sub_apply, hfi, Finsupp.single_eq_same, zero_sub]
      exact neg_mem hx
    · have : ω = (⟨ω, h⟩ : {j // j ≠ i}).val := rfl
      simp only [g, Finsupp.sub_apply, Finsupp.single_eq_of_ne h, sub_zero]
      rw [this, Finsupp.mapDomain_apply Subtype.val_injective]
      exact hf _
  have h0 : g.sum (fun _ v => v) = 0 := by
    simp only [g]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, hsum, sub_self]
  have hgi : g i = 0 := by
    by_cases h : i ∈ g.support
    · have := comps ρ ⊥ (fun u v hv => by
        rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]) g.support g (fun ω _ => hg ω)
        (by rw [Submodule.mem_bot]; exact h0) i h
      simpa using this
    · simpa using h
  simpa [g, hfi] using hgi

theorem eqlem {ι V : Type*} [AddCommGroup V] [Module ℂ V] (p r : ι → Submodule ℂ V)
    (hr : iSupIndep r) (hle : ∀ i, p i ≤ r i) (ht : iSup p = ⊤) (i : ι) : r i = p i := by
  refine le_antisymm (fun x hx => ?_) (hle i)
  have : x ∈ p i ⊔ ⨆ j, ⨆ (_ : j ≠ i), p j := by
    rw [← iSup_split_single p i, ht]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp this
  have hz' : z ∈ ⨆ j, ⨆ (_ : j ≠ i), r j := (iSup₂_mono fun j _ => hle j) hz
  have hzr : z ∈ r i := by
    have := sub_mem hx (hle i hy)
    simpa using this
  have : z = 0 := Submodule.disjoint_def.mp (hr i) z hzr hz'
  simpa [this] using hy

theorem wt_add (x y : Fin n → ℤ) : wtOfP d q (x + y) = wtOfP d q x * wtOfP d q y := by
  funext i; simp [wtOfP, zpow_add]

end OMA_H_S

open OMA.S_arxiv_2404_11749 OMA_H_S TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11749.main := by
  classical
  intro n C Chat d q w hd hq hC
  have int : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V), iSup (weightSpace ρ) = ⊤ →
      DirectSum.IsInternal (weightSpace ρ) := fun V _ _ ρ h =>
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨indep ρ, h⟩
  have top : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Uqb Chat d q →ₐ[ℂ] Module.End ℂ V), DirectSum.IsInternal (weightSpace ρ) →
      iSup (weightSpace ρ) = ⊤ := fun V _ _ ρ h =>
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp h).2
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hk
    have h1 : weightSpace ρ 1 = ⊤ := by
      rw [eq_top_iff]
      intro v _ i
      rw [hk i]; simp
    refine ⟨int _ ρ (eq_top_iff.mpr (h1 ▸ le_iSup (weightSpace ρ) 1)), fun ω => inferInstance, {1}, ?_⟩
    intro ω hω
    refine ⟨1, Finset.mem_singleton_self _, 0, ?_⟩
    have e0 : wtOfP d q (w (negRootCombo C 0)) = 1 := by
      have : negRootCombo C 0 = 0 := by funext i; simp [negRootCombo]
      rw [this, map_zero]; funext i; simp [wtOfP]
    rw [e0, mul_one]
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hω
    funext i
    have := hv i
    rw [hk i, LinearMap.id_apply] at this
    have : (((ω i : ℂ)) - 1) • v = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact Units.ext (by simpa using sub_eq_zero.mp h)
    · exact absurd h hv0
  · intro V _ _ ρ ⟨hint, hfin, A, hA⟩ N hN
    have htop := top V ρ hint
    constructor
    · have hw : ∀ ω, weightSpace (subAction ρ N hN) ω = (weightSpace ρ ω).comap N.subtype := by
        intro ω
        ext v
        exact forall_congr' fun i => Subtype.ext_iff
      refine ⟨int _ _ ?_, ?_, A, ?_⟩
      · rw [eq_top_iff]
        rintro ⟨v, hv⟩ -
        have : v ∈ iSup (weightSpace ρ) := htop ▸ Submodule.mem_top
        rw [Submodule.mem_iSup_iff_exists_finsupp] at this
        obtain ⟨f, hf, hsum⟩ := this
        have hm := comps ρ N hN f.support f (fun ω _ => hf ω) (by
          change f.sum (fun _ x => x) ∈ N
          rw [hsum]; exact hv)
        have : (⟨v, hv⟩ : N) = ∑ x ∈ f.support.attach, ⟨f x.1, hm x.1 x.2⟩ := by
          apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum]
          dsimp only
          rw [Finset.sum_attach f.support (fun x => f x)]
          exact hsum.symm
        rw [this]
        refine Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem x.1 ?_
        rw [hw]; exact hf x.1
      · intro ω
        have := hfin ω
        let g : weightSpace (subAction ρ N hN) ω →ₗ[ℂ] weightSpace ρ ω :=
          (N.subtype.domRestrict _).codRestrict _ (fun v => (le_of_eq (hw ω)) v.2)
        exact Module.Finite.of_injective g (fun a b h => by
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : weightSpace ρ ω => (z : V)) h)
      · intro ω hω
        refine hA ω fun h => hω ?_
        rw [hw, h, Submodule.comap_bot, Submodule.ker_subtype]
    · let p := fun ω => (weightSpace ρ ω).map N.mkQ
      have hle : ∀ ω, p ω ≤ weightSpace (quotAction ρ N hN) ω := by
        rintro ω x ⟨v, hv, rfl⟩ i
        change Submodule.Quotient.mk (ρ (kGen Chat d q i) v) = _
        rw [hv i]; rfl
      have hp : iSup p = ⊤ := by
        simp only [p]
        rw [← Submodule.map_iSup, htop, Submodule.map_top, Submodule.range_mkQ]
      have heq := eqlem p _ (indep (quotAction ρ N hN)) hle hp
      refine ⟨int _ _ (eq_top_iff.mpr (hp ▸ iSup_mono hle)), fun ω => ?_, A, fun ω hω => ?_⟩
      · rw [heq ω]
        have := hfin ω
        exact Module.Finite.map _ _
      · refine hA ω fun h => hω ?_
        rw [heq ω]; simp only [p, h, Submodule.map_bot]
  · intro V W _ _ _ _ ρV ρW ρT ⟨hiV, hfV, A, hA⟩ ⟨hiW, hfW, B, hB⟩ hk
    let p := fun x : (Fin n → ℂˣ) × (Fin n → ℂˣ) =>
      LinearMap.range (TensorProduct.map (weightSpace ρV x.1).subtype (weightSpace ρW x.2).subtype)
    let r := fun ω => ⨆ x : {x : (Fin n → ℂˣ) × (Fin n → ℂˣ) // x.1 * x.2 = ω}, p x.1
    have hle : ∀ ω, r ω ≤ weightSpace ρT ω := by
      intro ω
      refine iSup_le fun ⟨x, hx⟩ => ?_
      simp only [p]
      rw [TensorProduct.range_map_eq_span_tmul, Submodule.span_le]
      rintro t ⟨a, b, rfl⟩ i
      rw [hk i, TensorProduct.map_tmul]
      rw [show ρV (kGen Chat d q i) ((weightSpace ρV x.1).subtype a) = (x.1 i : ℂ) • (a : V) from a.2 i,
        show ρW (kGen Chat d q i) ((weightSpace ρW x.2).subtype b) = (x.2 i : ℂ) • (b : W) from b.2 i,
        TensorProduct.smul_tmul_smul, ← hx]
      simp
    have hr : iSup r = ⊤ := by
      rw [eq_top_iff]
      rintro t -
      induction t using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem ha hb
      | tmul a b =>
        have ha : a ∈ iSup (weightSpace ρV) := top V ρV hiV ▸ Submodule.mem_top
        have hb : b ∈ iSup (weightSpace ρW) := top W ρW hiW ▸ Submodule.mem_top
        induction ha using Submodule.iSup_induction' with
        | zero => rw [zero_tmul]; exact zero_mem _
        | add x y _ _ hx hy => rw [add_tmul]; exact add_mem hx hy
        | mem ω1 a ha =>
          induction hb using Submodule.iSup_induction' with
          | zero => rw [tmul_zero]; exact zero_mem _
          | add x y _ _ hx hy => rw [tmul_add]; exact add_mem hx hy
          | mem ω2 b hb =>
            refine Submodule.mem_iSup_of_mem (ω1 * ω2)
              (Submodule.mem_iSup_of_mem ⟨(ω1, ω2), rfl⟩ ?_)
            exact ⟨(⟨a, ha⟩ : weightSpace ρV ω1) ⊗ₜ (⟨b, hb⟩ : weightSpace ρW ω2), rfl⟩
    have heq := eqlem r _ (indep ρT) hle hr
    have pne : ∀ x, p x ≠ ⊥ → weightSpace ρV x.1 ≠ ⊥ ∧ weightSpace ρW x.2 ≠ ⊥ := by
      intro x hx
      constructor
      · intro h
        apply hx
        simp only [p]
        rw [TensorProduct.range_map_eq_span_tmul, Submodule.span_eq_bot]
        rintro t ⟨a, b, rfl⟩
        have : (a : V) = 0 := by simpa [h] using a.2
        simp [this]
      · intro h
        apply hx
        simp only [p]
        rw [TensorProduct.range_map_eq_span_tmul, Submodule.span_eq_bot]
        rintro t ⟨a, b, rfl⟩
        have : (b : W) = 0 := by simpa [h] using b.2
        simp [this]
    have wtinj : Function.Injective (wtOfP d q) := by
      intro x y h
      funext i
      have h1 := congrFun h i
      simp only [wtOfP] at h1
      by_contra hne
      have h2 : (q ^ d i.castSucc) ^ (x i - y i) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
      rw [← zpow_natCast, ← zpow_mul] at h2
      have h3 : q ^ ((d i.castSucc : ℤ) * (x i - y i)).natAbs = 1 := by
        rcases Int.natAbs_eq ((d i.castSucc : ℤ) * (x i - y i)) with e | e
        · rw [← zpow_natCast, ← e, h2]
        · rw [← zpow_natCast, ← inv_inj, ← zpow_neg, ← e, h2, inv_one]
      have h4 : (d i.castSucc : ℤ) * (x i - y i) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (hd i.castSucc).ne') (sub_ne_zero.mpr hne)
      have h5 : 0 < ((d i.castSucc : ℤ) * (x i - y i)).natAbs := Int.natAbs_pos.mpr h4
      exact hq _ h5 (by simpa using congrArg Units.val h3)
    have nadd : ∀ c c' : Fin n → ℕ, negRootCombo C (c + c') = negRootCombo C c + negRootCombo C c' := by
      intro c c'
      funext i
      simp [negRootCombo, add_mul, Finset.sum_add_distrib, add_comm]
    have ninj : Function.Injective (negRootCombo C) := by
      intro c c' h
      have : (fun j => (c j : ℤ)) = fun j => (c' j : ℤ) := by
        apply hC
        funext i
        have := congrFun h i
        simp only [negRootCombo, neg_inj] at this
        simpa only [mul_comm] using this
      funext j
      exact_mod_cast congrFun this j
    have prodwt : ∀ (a b : Fin n → ℂˣ) (c c' : Fin n → ℕ),
        (a * wtOfP d q (w (negRootCombo C c))) * (b * wtOfP d q (w (negRootCombo C c')))
          = (a * b) * wtOfP d q (w (negRootCombo C (c + c'))) := by
      intro a b c c'
      rw [nadd, map_add, wt_add, mul_mul_mul_comm]
    have fin : ∀ ω, Set.Finite {x : (Fin n → ℂˣ) × (Fin n → ℂˣ) |
        x.1 * x.2 = ω ∧ weightSpace ρV x.1 ≠ ⊥ ∧ weightSpace ρW x.2 ≠ ⊥} := by
      intro ω
      have key : ∀ a b : Fin n → ℂˣ, Set.Finite {y : (Fin n → ℕ) × (Fin n → ℕ) |
          (a * b) * wtOfP d q (w (negRootCombo C (y.1 + y.2))) = ω} := by
        intro a b
        have hs : Set.Subsingleton {e : Fin n → ℕ | (a * b) * wtOfP d q (w (negRootCombo C e)) = ω} :=
          fun e he e' he' => ninj (w.injective (wtinj (mul_left_cancel (he.trans he'.symm))))
        have : Set.Finite (⋃ e ∈ {e : Fin n → ℕ | (a * b) * wtOfP d q (w (negRootCombo C e)) = ω},
            Set.Iic e ×ˢ Set.Iic e) :=
          hs.finite.biUnion fun e _ => (Set.finite_Iic e).prod (Set.finite_Iic e)
        refine this.subset fun y hy => ?_
        refine Set.mem_biUnion (x := y.1 + y.2) hy ⟨?_, ?_⟩
        · exact fun i => Nat.le_add_right _ _
        · exact fun i => Nat.le_add_left _ _
      have : Set.Finite (⋃ a ∈ A, ⋃ b ∈ B,
          (fun y : (Fin n → ℕ) × (Fin n → ℕ) =>
            (a * wtOfP d q (w (negRootCombo C y.1)), b * wtOfP d q (w (negRootCombo C y.2)))) ''
          {y | (a * b) * wtOfP d q (w (negRootCombo C (y.1 + y.2))) = ω}) :=
        A.finite_toSet.biUnion fun a _ => B.finite_toSet.biUnion fun b _ => (key a b).image _
      refine this.subset ?_
      rintro ⟨x1, x2⟩ ⟨h, h1, h2⟩
      obtain ⟨a, ha, c, hc⟩ := hA x1 h1
      obtain ⟨b, hb, c', hc'⟩ := hB x2 h2
      refine Set.mem_biUnion ha (Set.mem_biUnion hb ⟨(c, c'), ?_, ?_⟩)
      · change _ = ω
        rw [← prodwt, ← hc, ← hc']; exact h
      · rw [hc, hc']
    refine ⟨int _ _ (eq_top_iff.mpr (hr ▸ iSup_mono hle)), fun ω => ?_,
      (A ×ˢ B).image (fun y => y.1 * y.2), fun ω hω => ?_⟩
    · rw [heq ω]
      have e : r ω = ⨆ x ∈ (fin ω).toFinset, p x := by
        apply le_antisymm
        · refine iSup_le fun ⟨x, hx⟩ => ?_
          by_cases h : p x = ⊥
          · change p x ≤ _
            rw [h]; exact bot_le
          · exact le_iSup₂_of_le x ((fin ω).mem_toFinset.mpr ⟨hx, pne x h⟩) le_rfl
        · refine iSup₂_le fun x hx => ?_
          exact le_iSup_of_le ⟨x, ((fin ω).mem_toFinset.mp hx).1⟩ le_rfl
      rw [e]
      have : ∀ x, Module.Finite ℂ (p x) := fun x => by
        have := hfV x.1
        have := hfW x.2
        exact Module.Finite.range _
      exact Submodule.finite_finset_sup _ _ |> fun h => by
        rw [← Finset.sup_eq_iSup]; exact h
    · rw [heq ω] at hω
      have : ∃ x : {x : (Fin n → ℂˣ) × (Fin n → ℂˣ) // x.1 * x.2 = ω}, p x.1 ≠ ⊥ := by
        by_contra h
        push Not at h
        exact hω (iSup_eq_bot.mpr h)
      obtain ⟨⟨x, hx⟩, h⟩ := this
      obtain ⟨h1, h2⟩ := pne x h
      obtain ⟨a, ha, c, hc⟩ := hA x.1 h1
      obtain ⟨b, hb, c', hc'⟩ := hB x.2 h2
      refine ⟨a * b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, c + c', ?_⟩
      rw [← prodwt, ← hc, ← hc', hx]

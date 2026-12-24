import OMAStatements.S_mo_486529

open OMA.S_mo_486529
open Cardinal FirstOrder Order
open scoped ZFSet

namespace OMA.P_mo_486529

lemma hc_rank {θ : Cardinal.{0}} (hθ : θ.IsRegular) {x : V} (hx : HC θ x) :
    x.rank < θ.ord := by
  obtain ⟨t, ht, hcard, hx⟩ := hx
  revert hx
  induction x using ZFSet.inductionOn with
  | h x ih =>
    intro hx
    have hs : x.card < θ := (ZFSet.card_mono (ht.subset_of_mem hx)).trans_lt hcard
    have hb : (⨆ i : x, (i.val.rank + 1)) < θ.ord := by
      apply Ordinal.lift_iSup_add_one_lt_of_lt_cof
      · rw [← Ordinal.lift_cof, hθ.cof_ord, Cardinal.lift_uzero, ZFSet.cardinalMk_coe_sort]
        exact Cardinal.lift_lt.mpr hs
      · exact fun i => ih _ i.property (ht.mem_trans i.property hx)
    exact (ZFSet.rank_le_iff.mpr fun y hy => Ordinal.lt_iSup_add_one
      (fun i : x => i.val.rank) ⟨y, hy⟩).trans_lt hb

lemma graph_card_le : Language.graph.card ≤ ℵ₀ := by
  let e : Language.graph.Symbols ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Sum.inr ⟨2, Language.adj⟩
      left_inv := by
        rintro (⟨n, f⟩ | ⟨n, r⟩)
        · exact f.elim
        · change Language.graphRel n at r
          cases r
          rfl
      right_inv := fun x => by cases x; rfl }
  exact (Cardinal.mk_congr e).le.trans (by simp)

lemma model_exists {κ θ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hκθ : κ < θ)
    {H : V} (hH : ∀ x, x ∈ H ↔ HC θ x) : ∃ M, M ∈ models H κ := by
  let t := κ.ord.toZFSet
  have ht : t.card = κ := by simp [t, Ordinal.card_toZFSet]
  have hsub : t ⊆ H := fun x hx =>
    (hH x).mpr ⟨t, (ZFSet.isOrdinal_toZFSet _).isTransitive, ht ▸ hκθ, hx⟩
  have hlarge : Cardinal.lift.{1} κ ≤ #H := by
    rw [ZFSet.cardinalMk_coe_sort, Cardinal.lift_le, ← ht]
    exact ZFSet.card_mono hsub
  obtain ⟨S, _, hS⟩ :=
    Language.exists_elementarySubstructure_card_eq Language.graph (∅ : Set H) κ hκ
      (by simp) (by simpa using graph_card_le.trans hκ) (by simpa using hlarge)
  let M := H.sep (fun x => ∃ hx : x ∈ H, (⟨x, hx⟩ : H) ∈ S)
  have hM (x : V) : x ∈ M ↔ ∃ hx : x ∈ H, (⟨x, hx⟩ : H) ∈ S := by
    rw [ZFSet.mem_sep]
    exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩
  let e : M ≃ S :=
    { toFun := fun x => ⟨⟨x.val, ((hM x.val).mp x.property).choose⟩,
        ((hM x.val).mp x.property).choose_spec⟩
      invFun := fun x => ⟨x.val.val, (hM x.val.val).mpr ⟨x.val.property, x.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  refine ⟨M, ⟨S, hM⟩, Cardinal.lift_inj.mp ?_⟩
  rw [← ZFSet.cardinalMk_coe_sort, Cardinal.mk_congr e]
  simpa using hS

end OMA.P_mo_486529

open OMA.P_mo_486529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486529.main) := by
  classical
  intro h
  let κ : Cardinal.{0} := ℵ₁
  let θ : Cardinal.{0} := succ (succ κ)
  have hk : ℵ₀ < κ := aleph0_lt_aleph_one
  have hkt : succ κ < θ := lt_succ _
  have hks : κ < succ κ := lt_succ _
  have ht : ℵ₀ < θ := hk.trans (hks.trans hkt)
  have htr : θ.IsRegular := isRegular_succ (hk.trans hks).le
  let H := (ZFSet.vonNeumann θ.ord).sep (HC θ)
  have hH (x : V) : x ∈ H ↔ HC θ x := by
    rw [ZFSet.mem_sep, ZFSet.mem_vonNeumann]
    exact ⟨And.right, fun hx => ⟨hc_rank htr hx, hx⟩⟩
  obtain ⟨Z, hZ, _, hc⟩ :=
    h κ θ hk isRegular_aleph_one ht htr hkt H hH (models H κ) (fun _ hM => hM)
      ⟨_, DeltaZero.eq (0 : Fin 1) 0, fun _ => ⟨fun hM => ⟨hM, rfl⟩, And.left⟩⟩
      (fun f hf _ => ⟨Set.univ, IsClub.univ, fun i _ => hf i.val i.property⟩)
  have hz : 0 < (succ κ).ord := Cardinal.ord_pos.mpr (aleph0_pos.trans (hk.trans hks))
  let f : O → V := fun _ => ∅
  have hnil := hc 0 hz f
    (fun a ha => (not_lt_of_ge zero_le ha).elim)
    (fun a ha => (not_lt_of_ge zero_le ha).elim)
  have he : chainUnion f 0 = ∅ := by
    ext x
    simp [chainUnion, f]
  rw [he] at hnil
  have hzcard : (∅ : V).card = κ := (hZ hnil).2
  exact (aleph0_pos.trans hk).ne' (by simpa using hzcard.symm)

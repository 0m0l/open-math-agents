import OMAStatements.S_arxiv_1907_03111
import Mathlib

namespace OMA.P_arxiv_1907_03111

open Cardinal Set Order
open scoped Cardinal OMA.S_arxiv_1907_03111

open OMA.S_arxiv_1907_03111

private lemma mk_idx (c : Cardinal.{u}) : #(Idx c) = c := by
  simp [Idx]

private lemma nonempty_idx {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) : Nonempty (Idx c) := by
  rw [← Cardinal.mk_ne_zero_iff, mk_idx]
  exact (Cardinal.aleph0_pos.trans_le hc).ne'

private lemma mk_Iio_idx {c : Cardinal.{u}} (i : Idx c) : #(Set.Iio i) < c := by
  have h : #(Set.Iio i) < #(Idx c) :=
    Cardinal.mk_Iio_lt i (by simp [Idx, Cardinal.mk_toType, Ordinal.type_toType])
  rwa [mk_idx] at h

private lemma exists_gt_idx {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (x : Idx c) :
    ∃ y : Idx c, x < y := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set (Idx c)) = Set.Iio x ∪ {x} := by
    ext y
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, true_iff]
    exact lt_or_eq_of_le (h y)
  have hlt : #(Set.univ : Set (Idx c)) < c := by
    rw [huniv]
    refine (Cardinal.mk_union_le _ _).trans_lt ?_
    refine Cardinal.add_lt_of_lt hc (mk_Iio_idx x) ?_
    simpa using Cardinal.one_lt_aleph0.trans_le hc
  rw [Cardinal.mk_univ, mk_idx] at hlt
  exact lt_irrefl c hlt

private lemma mk_Ici_idx_ge {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (x : Idx c) :
    c ≤ #(Set.Ici x) := by
  by_contra hlt
  rw [not_le] at hlt
  have huniv : (Set.univ : Set (Idx c)) = Set.Iio x ∪ Set.Ici x := by
    ext y
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ici, true_iff]
    exact lt_or_ge y x
  have hbad : #(Set.univ : Set (Idx c)) < c := by
    rw [huniv]
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hc (mk_Iio_idx x) hlt)
  rw [Cardinal.mk_univ, mk_idx] at hbad
  exact lt_irrefl c hbad

private lemma exists_inj_ge {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    {P : Type u} (b : P → Idx lam) (hP : #P ≤ lam) :
    ∃ a : P → Idx lam, Function.Injective a ∧ ∀ p, b p ≤ a p := by
  have heq : #(Idx (#P)) = #P := mk_idx #P
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  have step_nonempty : ∀ (α : Idx (#P)) (rec : ∀ β : Idx (#P), β < α → Idx lam),
      {x : Idx lam | b (e α) ≤ x ∧ ∀ β (hβ : β < α), rec β hβ ≠ x}.Nonempty := by
    intro α rec
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : Set.Ici (b (e α)) ⊆ Set.range (fun β : Set.Iio α => rec β.1 β.2) := by
      intro x hx
      by_contra hnx
      have hmem : x ∈ {x : Idx lam | b (e α) ≤ x ∧ ∀ β (hβ : β < α), rec β hβ ≠ x} :=
        ⟨hx, fun β hβ hrec => hnx ⟨⟨β, hβ⟩, hrec⟩⟩
      rw [hempty] at hmem
      exact hmem
    have hcard1 : lam ≤ #(Set.Ici (b (e α))) := mk_Ici_idx_ge hlam (b (e α))
    have hcard2 : #(Set.range (fun β : Set.Iio α => rec β.1 β.2)) ≤ #(Set.Iio α) :=
      Cardinal.mk_range_le
    have hcard3 : #(Set.Iio α) < #P := mk_Iio_idx α
    exact (hcard1.trans ((Cardinal.mk_le_mk_of_subset hsub).trans hcard2)).not_gt
      (hcard3.trans_le hP)
  let F : ∀ α : Idx (#P), (∀ β : Idx (#P), β < α → Idx lam) → Idx lam :=
    fun α rec => Classical.choose (step_nonempty α rec)
  let a' : Idx (#P) → Idx lam := wellFounded_lt.fix F
  have ha'_eq : ∀ α, a' α = Classical.choose (step_nonempty α (fun β _ => a' β)) :=
    fun α => wellFounded_lt.fix_eq F α
  have hspec : ∀ α, b (e α) ≤ a' α ∧ ∀ β (hβ : β < α), a' β ≠ a' α := by
    intro α
    have hs := Classical.choose_spec (step_nonempty α (fun β _ => a' β))
    rwa [← ha'_eq α] at hs
  refine ⟨a' ∘ e.symm, ?_, ?_⟩
  · intro p₁ p₂ hp
    apply e.symm.injective
    by_contra hne
    rcases lt_trichotomy (e.symm p₁) (e.symm p₂) with hlt | heq' | hgt
    · exact (hspec (e.symm p₂)).2 (e.symm p₁) hlt hp
    · exact hne heq'
    · exact (hspec (e.symm p₁)).2 (e.symm p₂) hgt hp.symm
  · intro p
    simpa using (hspec (e.symm p)).1

private lemma dominatingNumber_le_of_imp {κ lam : Cardinal.{u}}
    (r₁ r₂ : Maps κ lam → Maps κ lam → Prop)
    (hrefl : ∀ f, r₁ f f)
    (himp : ∀ f g, r₁ f g → r₂ f g) :
    dominatingNumber (κ := κ) (lam := lam) r₂ ≤ dominatingNumber (κ := κ) (lam := lam) r₁ := by
  refine le_csInf ⟨#(Maps κ lam), Set.univ, by simp, fun f => ⟨f, Set.mem_univ f, hrefl f⟩⟩ ?_
  rintro c ⟨F, rfl, hF⟩
  exact csInf_le' ⟨F, rfl, fun f => let ⟨g, hg, hfg⟩ := hF f; ⟨g, hg, himp f g hfg⟩⟩

private lemma lam_lt_of_tailLE {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hkl : κ ≤ lam)
    (F : Set (Maps κ lam)) (hF : ∀ f, ∃ g ∈ F, tailLE f g) : lam < #F := by
  classical
  have hlam : ℵ₀ ≤ lam := hκ.trans hkl
  by_contra hle
  rw [not_lt] at hle
  let P := F × Idx lam
  have hP : #P ≤ lam := by
    calc #P = #F * lam := by simp [P, Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ lam * lam := by gcongr
      _ = lam := Cardinal.mul_eq_self hlam
  obtain ⟨a, hainj, hage⟩ := exists_inj_ge hlam (fun p : P => p.2) hP
  let d0 : Idx κ := (nonempty_idx hκ).some
  let f : Maps κ lam := fun x =>
    if hx : ∃ p : P, a p = x then (exists_gt_idx hκ ((Classical.choose hx).1.1 x)).choose
    else d0
  obtain ⟨g, hg, b, hb⟩ := hF f
  let p : P := (⟨g, hg⟩, b)
  let x := a p
  have hx : ∃ q : P, a q = x := ⟨p, rfl⟩
  have hq : Classical.choose hx = p := hainj (Classical.choose_spec hx)
  have hfx : g x < f x := by
    change g x < if hx' : ∃ q : P, a q = x then _ else _
    rw [dif_pos hx, hq]
    exact (exists_gt_idx hκ (g x)).choose_spec
  exact (hb x (hage p)).not_gt hfx

private lemma le_dominatingNumber_tailLE {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hkl : κ ≤ lam) :
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤
      dominatingNumber (κ := κ) (lam := lam) (tailLE (κ := κ) (lam := lam)) := by
  classical
  have hlam : ℵ₀ ≤ lam := hκ.trans hkl
  have hne : {c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, tailLE f g}.Nonempty := by
    let b0 : Idx lam := (nonempty_idx hlam).some
    exact ⟨#(Maps κ lam), Set.univ, by simp, fun f => ⟨f, Set.mem_univ f, b0, fun _ _ => le_rfl⟩⟩
  refine le_csInf hne ?_
  rintro c ⟨F, rfl, hF⟩
  have hlamlt : lam < #F := lam_lt_of_tailLE hκ hkl F hF
  have hFinf : ℵ₀ ≤ #F := hlam.trans hlamlt.le
  let d0 : Idx κ := (nonempty_idx hκ).some
  have hpatch : ∀ b : Idx lam, ∃ a : ({x : Idx lam // x < b} × Idx lam) → Idx lam,
      Function.Injective a ∧ ∀ p, p.2 ≤ a p := fun b => by
    let Pb := {x : Idx lam // x < b} × Idx lam
    have hPb : #Pb ≤ lam := by
      have h1 : #{x : Idx lam // x < b} ≤ lam := by
        change #(Set.Iio b) ≤ lam
        exact (mk_Iio_idx b).le
      calc #Pb = #{x : Idx lam // x < b} * lam := by simp [Pb, Cardinal.mk_prod, Cardinal.lift_id]
        _ ≤ lam * lam := by gcongr
        _ = lam := Cardinal.mul_eq_self hlam
    exact exists_inj_ge hlam (fun p : Pb => p.2) hPb
  let a : ∀ b : Idx lam, ({x : Idx lam // x < b} × Idx lam) → Idx lam :=
    fun b => (hpatch b).choose
  have hainj : ∀ b, Function.Injective (a b) := fun b => (hpatch b).choose_spec.1
  have hage : ∀ b p, p.2 ≤ a b p := fun b => (hpatch b).choose_spec.2
  let G : Idx lam × F × Idx lam × F → Maps κ lam := fun q y =>
    if hy : y < q.1 then q.2.1.1 (a q.1 (⟨y, hy⟩, q.2.2.1)) else q.2.2.2.1 y
  have hGdom : ∀ f : Maps κ lam, ∃ g ∈ Set.range G, f ≤ g := fun f => by
    obtain ⟨g2, hg2, b, hb⟩ := hF f
    let f' : Maps κ lam := fun z =>
      if hz : ∃ p : {x : Idx lam // x < b} × Idx lam, a b p = z then f (Classical.choose hz).1.1
      else d0
    obtain ⟨g1, hg1, c0, hc0⟩ := hF f'
    refine ⟨G (b, ⟨g1, hg1⟩, c0, ⟨g2, hg2⟩), ⟨_, rfl⟩, fun y => ?_⟩
    by_cases hy : y < b
    · simp only [G, dif_pos hy]
      let p : {x : Idx lam // x < b} × Idx lam := (⟨y, hy⟩, c0)
      have hz : ∃ q, a b q = a b p := ⟨p, rfl⟩
      have hq : Classical.choose hz = p := hainj b (Classical.choose_spec hz)
      have hle := hc0 (a b p) (hage b p)
      have hf' : f' (a b p) = f y := by
        change (if hz' : ∃ q, a b q = a b p then f (Classical.choose hz').1.1 else d0) = f y
        rw [dif_pos hz, hq]
      rwa [hf'] at hle
    · simp only [G, dif_neg hy]
      exact hb y (le_of_not_gt hy)
  have hGcard : #(Set.range G) ≤ #F := by
    refine Cardinal.mk_range_le.trans ?_
    calc #(Idx lam × F × Idx lam × F)
        = lam * (#F * (lam * #F)) := by simp [mk_idx, Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ #F * (#F * (#F * #F)) := by
          gcongr <;> exact hlamlt.le
      _ = #F := by
          simp [Cardinal.mul_eq_self hFinf]
  have hdomle : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤ #(Set.range G) :=
    csInf_le' ⟨Set.range G, rfl, hGdom⟩
  exact hdomle.trans hGcard

private lemma smallLE_imp_tailLE {κ lam : Cardinal.{u}} (hκ : κ.IsRegular)
    (hcof : κ ≤ lam.ord.cof) {f g : Maps κ lam} (h : smallLE f g) : tailLE f g := by
  by_contra hnot
  let S : Set (Idx lam) := {a : Idx lam | g a < f a}
  have hcofS : IsCofinal S := by
    intro b
    by_contra hnb
    push Not at hnb
    apply hnot
    refine ⟨b, fun a ha => ?_⟩
    by_contra hlt
    exact (hnb a (not_le.mp hlt)).not_ge ha
  have hle : lam.ord.cof ≤ #S := by
    rw [← Ordinal.cof_toType]
    exact Order.cof_le hcofS
  exact h.not_ge (hcof.trans hle)

end OMA.P_arxiv_1907_03111

open Cardinal OMA.S_arxiv_1907_03111 OMA.P_arxiv_1907_03111

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111.main := by
  intro κ lam hreg hkl
  have hκ : ℵ₀ ≤ κ := hreg.aleph0_le
  have hlam : ℵ₀ ≤ lam := hκ.trans hkl
  have hle_tail : dominatingNumber (κ := κ) (lam := lam) (tailLE (κ := κ) (lam := lam)) ≤
      dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) := by
    let b0 : Idx lam := (nonempty_idx hlam).some
    exact dominatingNumber_le_of_imp _ _ (fun _ _ => le_rfl) (fun _ _ h => ⟨b0, fun _ _ => h _⟩)
  have h1 : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) =
      dominatingNumber (κ := κ) (lam := lam) (tailLE (κ := κ) (lam := lam)) :=
    le_antisymm (le_dominatingNumber_tailLE hκ hkl) hle_tail
  refine ⟨h1, fun hcof => le_antisymm ?_ ?_⟩
  · rw [← h1]
    refine dominatingNumber_le_of_imp _ _ (fun _ _ => le_rfl) (fun f g h => ?_)
    have he : {a : Idx lam | g a < f a} = ∅ := by
      ext a
      simp [not_lt.mpr (h a)]
    simpa [smallLE, he] using Cardinal.aleph0_pos.trans_le hκ
  · refine dominatingNumber_le_of_imp _ _ (fun f => ?_) (fun _ _ h => smallLE_imp_tailLE hreg hcof h)
    have he : {a : Idx lam | f a < f a} = ∅ := by
      ext a
      simp
    simpa [smallLE, he] using Cardinal.aleph0_pos.trans_le hκ

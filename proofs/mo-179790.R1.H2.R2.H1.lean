import OMAReductions.R_mo_179790_R1_H2_R2

/-!
# Products of posets with the fixed point property when one factor has binary meets or joins

We prove hypothesis `H1` of reduction `mo-179790.R1.H2.R2`: if `P` and `Q` are partial orders with
the fixed point property (`FPP`) and either `P` or `Q` admits all binary meets or all binary joins,
then `P × Q` has the fixed point property.

By duality and swapping factors, it suffices to assume `P` has all binary meets. For any monotone
map `g : P →o P`, every chain in `S = {x | g x ≤ x}` admits a lower bound in `S` (using a
reverse-well-ordered coinitial subchain and `FPP P`). Zorn's lemma then produces a minimal element
of `S`, which by closure under binary meets is the unique least element of `S` and a fixed point of
`g`. For a monotone map `f : P × Q →o P × Q`, assigning to each `q : Q` the least prefixed point
of `x ↦ (f (x, q)).1` defines a monotone map `φ : Q →o P`, and `FPP Q` applied to
`q ↦ (f (φ q, q)).2` yields a fixed point of `f`.
-/

namespace OMA.Proof_mo_179790_R1_H2_R2_H1

open OMA.S_mo_179790 (FPP)
open scoped Classical

private lemma fpp_orderDual {P : Type} [PartialOrder P] (hP : FPP P) : FPP Pᵒᵈ := by
  intro f
  let f' : P →o P :=
    ⟨fun x => OrderDual.ofDual (f (OrderDual.toDual x)),
     fun _ _ h => f.monotone (OrderDual.toDual_le_toDual.mpr h)⟩
  obtain ⟨x, hx⟩ := hP f'
  refine ⟨OrderDual.toDual x, ?_⟩
  exact OrderDual.ofDual.injective hx

private lemma fpp_of_orderIso {α β : Type} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (hα : FPP α) : FPP β := by
  intro f
  let g : α →o α :=
    ⟨fun x => e.symm (f (e x)),
     fun _ _ h => e.symm.monotone (f.monotone (e.monotone h))⟩
  obtain ⟨x, hx⟩ := hα g
  change e.symm (f (e x)) = x at hx
  refine ⟨e x, ?_⟩
  simpa using congrArg e hx

private lemma exists_lowerBound_in_prefixed {P : Type} [PartialOrder P] (hP : FPP P)
    (g : P →o P) (C : Set P) (hC_chain : IsChain (· ≤ ·) C)
    (hC_sub : C ⊆ {x : P | g x ≤ x}) :
    ∃ u : P, g u ≤ u ∧ ∀ c ∈ C, u ≤ c := by
  let r : C → C → Prop := WellOrderingRel
  have hwf : WellFounded r := IsWellFounded.wf
  let D : Set C := {c : C | ∀ c' : C, r c' c → c.1 < c'.1}
  have hcoinit : ∀ x : C, ∃ d ∈ D, d.1 ≤ x.1 := by
    intro x
    let Sx : Set C := {c : C | c.1 ≤ x.1}
    have hSx : Sx.Nonempty := ⟨x, le_rfl⟩
    let d : C := hwf.min Sx hSx
    have hd_mem : d ∈ Sx := hwf.min_mem Sx hSx
    refine ⟨d, ?_, hd_mem⟩
    intro c' hc'
    have hc'_not : c' ∉ Sx := fun h => hwf.not_lt_min Sx h hc'
    have hnotle : ¬ c'.1 ≤ x.1 := hc'_not
    have hx_lt : x.1 < c'.1 := by
      rcases eq_or_ne c'.1 x.1 with heq | hne
      · exact absurd (le_of_eq heq) hnotle
      · rcases hC_chain c'.2 x.2 hne with h1 | h2
        · exact absurd h1 hnotle
        · exact lt_of_le_of_ne h2 (Ne.symm hne)
    exact lt_of_le_of_lt hd_mem hx_lt
  have hD_le_min : ∀ (E : Set C) (hED : E ⊆ D) (hE : E.Nonempty),
      ∀ e ∈ E, e.1 ≤ (hwf.min E hE).1 := by
    intro E hED hE e he
    set m := hwf.min E hE
    have hm : m ∈ E := hwf.min_mem E hE
    rcases trichotomous_of r e m with hlt | rfl | hgt
    · exact absurd hlt (hwf.not_lt_min E he)
    · exact le_rfl
    · exact le_of_lt (hED he m hgt)
  let L : Set P := {u : P | ∀ c ∈ C, u ≤ c}
  have hgL : ∀ u ∈ L, g u ∈ L := by
    intro u hu c hc
    exact le_trans (g.monotone (hu c hc)) (hC_sub hc)
  let E : P → Set C := fun x => {d : C | d ∈ D ∧ ¬ x ≤ d.1}
  have hE_ne : ∀ {x : P}, x ∉ L → (E x).Nonempty := by
    intro x hx
    have : ∃ c ∈ C, ¬ x ≤ c := by
      by_contra hall
      apply hx
      intro c hc
      by_contra hnot
      exact hall ⟨c, hc, hnot⟩
    obtain ⟨c, hc, hnot⟩ := this
    obtain ⟨d, hdD, hdc⟩ := hcoinit ⟨c, hc⟩
    exact ⟨d, hdD, fun hxd => hnot (le_trans hxd hdc)⟩
  let gtilde : P → P := fun x =>
    if hx : x ∈ L then g x else (hwf.min (E x) (hE_ne hx)).1
  have hgtilde_mono : Monotone gtilde := by
    intro x y hxy
    by_cases hx : x ∈ L
    · by_cases hy : y ∈ L
      · simp only [gtilde, hx, hy, ↓reduceDIte]
        exact g.monotone hxy
      · simp only [gtilde, hx, hy, ↓reduceDIte]
        exact hgL x hx _ (hwf.min (E y) (hE_ne hy)).2
    · have hy : y ∉ L := fun hyL => hx (fun c hc => le_trans hxy (hyL c hc))
      simp only [gtilde, hx, hy, ↓reduceDIte]
      have hsub : E x ⊆ E y := fun d hd => ⟨hd.1, fun hyd => hd.2 (le_trans hxy hyd)⟩
      exact hD_le_min (E y) (fun _ h => h.1) (hE_ne hy)
        (hwf.min (E x) (hE_ne hx)) (hsub (hwf.min_mem (E x) (hE_ne hx)))
  obtain ⟨u, hu⟩ := hP ⟨gtilde, hgtilde_mono⟩
  have huL : u ∈ L := by
    by_contra hu_not
    have hmem : hwf.min (E u) (hE_ne hu_not) ∈ E u := hwf.min_mem (E u) (hE_ne hu_not)
    have heq : (hwf.min (E u) (hE_ne hu_not)).1 = u := by
      simpa [gtilde, hu_not] using hu
    exact hmem.2 (le_of_eq heq.symm)
  have hgu : g u = u := by
    simpa [gtilde, huL] using hu
  exact ⟨u, le_of_eq hgu, huL⟩

private lemma exists_least_prefixed_of_meets {P : Type} [PartialOrder P] (hP : FPP P)
    (hmeet : ∀ x y : P, ∃ z, IsGLB ({x, y} : Set P) z) (g : P →o P) :
    ∃ m : P, g m = m ∧ ∀ x : P, g x ≤ x → m ≤ x := by
  let S : Set P := {x : P | g x ≤ x}
  let Sd : Set Pᵒᵈ := {x : Pᵒᵈ | OrderDual.ofDual x ∈ S}
  have hzorn : ∀ c ⊆ Sd, IsChain (· ≤ ·) c → ∃ ub ∈ Sd, ∀ a ∈ c, a ≤ ub := by
    intro c hc hchain
    let C : Set P := OrderDual.ofDual '' c
    have hC_sub : C ⊆ S := by
      rintro _ ⟨a, ha, rfl⟩
      exact hc ha
    have hC_chain : IsChain (· ≤ ·) C := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have hab : a ≠ b := fun h => hne (congrArg OrderDual.ofDual h)
      rcases hchain ha hb hab with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    obtain ⟨u, huS, hu_lb⟩ := exists_lowerBound_in_prefixed hP g C hC_chain hC_sub
    refine ⟨OrderDual.toDual u, huS, ?_⟩
    intro a ha
    exact hu_lb (OrderDual.ofDual a) ⟨a, ha, rfl⟩
  obtain ⟨m', hm'_mem, hm'_max⟩ := zorn_le₀ Sd hzorn
  let m : P := OrderDual.ofDual m'
  have hmS : g m ≤ m := hm'_mem
  have hm_least : ∀ x : P, g x ≤ x → m ≤ x := by
    intro x hx
    obtain ⟨z, hz⟩ := hmeet m x
    have hzm : z ≤ m := hz.1 (by simp)
    have hzx : z ≤ x := hz.1 (by simp)
    have hgz : g z ≤ z := by
      apply hz.2
      rintro w (rfl | rfl)
      · exact le_trans (g.monotone hzm) hmS
      · exact le_trans (g.monotone hzx) hx
    have hm_le_z : m ≤ z := by
      have h1 : OrderDual.toDual z ≤ m' := hm'_max hgz hzm
      exact h1
    exact le_trans hm_le_z hzx
  have hgm_eq : g m = m :=
    le_antisymm hmS (hm_least (g m) (g.monotone hmS))
  exact ⟨m, hgm_eq, hm_least⟩

private lemma fpp_prod_of_left_meets {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (hP : FPP P) (hQ : FPP Q) (hmeet : ∀ x y : P, ∃ z, IsGLB ({x, y} : Set P) z) :
    FPP (P × Q) := by
  intro f
  let gq : Q → (P →o P) := fun q =>
    ⟨fun x => (f (x, q)).1, fun x y hxy => (f.monotone (Prod.mk_le_mk.mpr ⟨hxy, le_rfl⟩)).1⟩
  have hphi_ex : ∀ q : Q, ∃ m : P, gq q m = m ∧ ∀ x : P, gq q x ≤ x → m ≤ x :=
    fun q => exists_least_prefixed_of_meets hP hmeet (gq q)
  choose phi hphi_fix hphi_least using hphi_ex
  have hphi_mono : Monotone phi := by
    intro q₁ q₂ hq
    apply hphi_least q₁ (phi q₂)
    calc
      gq q₁ (phi q₂) = (f (phi q₂, q₁)).1 := rfl
      _ ≤ (f (phi q₂, q₂)).1 := (f.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq⟩)).1
      _ = phi q₂ := hphi_fix q₂
  let h : Q →o Q :=
    ⟨fun q => (f (phi q, q)).2,
     fun q₁ q₂ hq => (f.monotone (Prod.mk_le_mk.mpr ⟨hphi_mono hq, hq⟩)).2⟩
  obtain ⟨q₀, hq₀⟩ := hQ h
  refine ⟨(phi q₀, q₀), ?_⟩
  exact Prod.ext (hphi_fix q₀) hq₀

private lemma fpp_prod_of_left_joins {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (hP : FPP P) (hQ : FPP Q) (hjoin : ∀ x y : P, ∃ z, IsLUB ({x, y} : Set P) z) :
    FPP (P × Q) := by
  have hmeet : ∀ x y : Pᵒᵈ, ∃ z, IsGLB ({x, y} : Set Pᵒᵈ) z := by
    intro x y
    obtain ⟨z, hz⟩ := hjoin (OrderDual.ofDual x) (OrderDual.ofDual y)
    refine ⟨OrderDual.toDual z, ?_, ?_⟩
    · rintro w (rfl | rfl)
      · exact hz.1 (Or.inl rfl)
      · exact hz.1 (Or.inr rfl)
    · intro w hw
      apply hz.2
      rintro u (hu | hu)
      · rw [hu]; exact hw (Or.inl rfl)
      · rw [hu]; exact hw (Or.inr rfl)
  have hdual : FPP (Pᵒᵈ × Qᵒᵈ) :=
    fpp_prod_of_left_meets (fpp_orderDual hP) (fpp_orderDual hQ) hmeet
  let e : (Pᵒᵈ × Qᵒᵈ) ≃o (P × Q)ᵒᵈ :=
    { toFun := fun p => OrderDual.toDual (OrderDual.ofDual p.1, OrderDual.ofDual p.2)
      invFun := fun p => (OrderDual.toDual (OrderDual.ofDual p).1, OrderDual.toDual (OrderDual.ofDual p).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro a b; rfl }
  have hprod_dual : FPP (P × Q)ᵒᵈ := fpp_of_orderIso e hdual
  have hback : FPP (P × Q)ᵒᵈᵒᵈ := fpp_orderDual hprod_dual
  let e2 : (P × Q)ᵒᵈᵒᵈ ≃o (P × Q) :=
    { toFun := fun p => OrderDual.ofDual (OrderDual.ofDual p)
      invFun := fun p => OrderDual.toDual (OrderDual.toDual p)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro a b; rfl }
  exact fpp_of_orderIso e2 hback

end OMA.Proof_mo_179790_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_179790_R1_H2_R2.H1 := by
  intro P Q _ _ hP hQ hcases
  rcases hcases with hPmeet | hPjoin | hQmeet | hQjoin
  · exact OMA.Proof_mo_179790_R1_H2_R2_H1.fpp_prod_of_left_meets hP hQ hPmeet
  · exact OMA.Proof_mo_179790_R1_H2_R2_H1.fpp_prod_of_left_joins hP hQ hPjoin
  · exact OMA.Proof_mo_179790_R1_H2_R2_H1.fpp_of_orderIso (OrderIso.prodComm (α := Q) (β := P))
      (OMA.Proof_mo_179790_R1_H2_R2_H1.fpp_prod_of_left_meets hQ hP hQmeet)
  · exact OMA.Proof_mo_179790_R1_H2_R2_H1.fpp_of_orderIso (OrderIso.prodComm (α := Q) (β := P))
      (OMA.Proof_mo_179790_R1_H2_R2_H1.fpp_prod_of_left_joins hQ hP hQjoin)

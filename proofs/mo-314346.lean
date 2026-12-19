import OMAStatements.S_mo_314346

open OMA.S_mo_314346 OMA.S_mo_314346.ModalFormula MO314346

namespace OMA.P_mo_314346

universe u

section UpperBound

open scoped TensorProduct

lemma access_refl (F : FieldWorld.{u}) : FieldWorld.access F F :=
  ⟨RingHom.id F.carrier⟩

lemma access_trans {F G H : FieldWorld.{u}}
    (h1 : FieldWorld.access F G) (h2 : FieldWorld.access G H) :
    FieldWorld.access F H := by
  rcases h1 with ⟨f⟩
  rcases h2 with ⟨g⟩
  exact ⟨g.comp f⟩

lemma access_confluent {F G₁ G₂ : FieldWorld.{u}}
    (h1 : FieldWorld.access F G₁) (h2 : FieldWorld.access F G₂) :
    ∃ H : FieldWorld.{u}, FieldWorld.access G₁ H ∧ FieldWorld.access G₂ H := by
  rcases h1 with ⟨f⟩
  rcases h2 with ⟨g⟩
  let _ : Algebra F.carrier G₁.carrier := f.toAlgebra
  let _ : Algebra F.carrier G₂.carrier := g.toAlgebra
  haveI : Nontrivial (G₁.carrier ⊗[F.carrier] G₂.carrier) :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M := G₁.carrier)
      (Algebra.linearMap F.carrier G₂.carrier) (algebraMap F.carrier G₂.carrier).injective).comp
      (TensorProduct.rid F.carrier G₁.carrier).symm.injective |>.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (G₁.carrier ⊗[F.carrier] G₂.carrier)
  haveI : m.IsMaximal := hm
  let _ : Field ((G₁.carrier ⊗[F.carrier] G₂.carrier) ⧸ m) := Ideal.Quotient.field m
  let H : FieldWorld.{u} := ⟨(G₁.carrier ⊗[F.carrier] G₂.carrier) ⧸ m, inferInstance⟩
  let q : (G₁.carrier ⊗[F.carrier] G₂.carrier) →+* H.carrier := Ideal.Quotient.mk m
  let i1 : G₁.carrier →+* G₁.carrier ⊗[F.carrier] G₂.carrier :=
    (Algebra.TensorProduct.includeLeft : G₁.carrier →ₐ[F.carrier] _).toRingHom
  let i2 : G₂.carrier →+* G₁.carrier ⊗[F.carrier] G₂.carrier :=
    (Algebra.TensorProduct.includeRight : G₂.carrier →ₐ[F.carrier] _).toRingHom
  exact ⟨H, ⟨q.comp i1⟩, ⟨q.comp i2⟩⟩

def subformulas : ModalFormula → List ModalFormula
  | .atom i => [.atom i]
  | .falsum => [.falsum]
  | .impl a b => .impl a b :: (subformulas a ++ subformulas b)
  | .box a => .box a :: subformulas a

lemma mem_subformulas_self (φ : ModalFormula) : φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

lemma subformulas_impl_left {a b ψ : ModalFormula} (h : .impl a b ∈ subformulas ψ) :
    a ∈ subformulas ψ := by
  induction ψ with
  | atom i => simp [subformulas] at h
  | falsum => simp [subformulas] at h
  | impl c d ihc ihd =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | hc | hd
    · cases h
      exact Or.inr (Or.inl (mem_subformulas_self a))
    · exact Or.inr (Or.inl (ihc hc))
    · exact Or.inr (Or.inr (ihd hd))
  | box c ihc =>
    simp only [subformulas, List.mem_cons] at h ⊢
    rcases h with h | hc
    · cases h
    · exact Or.inr (ihc hc)

lemma subformulas_impl_right {a b ψ : ModalFormula} (h : .impl a b ∈ subformulas ψ) :
    b ∈ subformulas ψ := by
  induction ψ with
  | atom i => simp [subformulas] at h
  | falsum => simp [subformulas] at h
  | impl c d ihc ihd =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | hc | hd
    · cases h
      exact Or.inr (Or.inr (mem_subformulas_self b))
    · exact Or.inr (Or.inl (ihc hc))
    · exact Or.inr (Or.inr (ihd hd))
  | box c ihc =>
    simp only [subformulas, List.mem_cons] at h ⊢
    rcases h with h | hc
    · cases h
    · exact Or.inr (ihc hc)

lemma subformulas_box {a ψ : ModalFormula} (h : .box a ∈ subformulas ψ) :
    a ∈ subformulas ψ := by
  induction ψ with
  | atom i => simp [subformulas] at h
  | falsum => simp [subformulas] at h
  | impl c d ihc ihd =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | hc | hd
    · cases h
    · exact Or.inr (Or.inl (ihc hc))
    · exact Or.inr (Or.inr (ihd hd))
  | box c ihc =>
    simp only [subformulas, List.mem_cons] at h ⊢
    rcases h with h | hc
    · cases h
      exact Or.inr (mem_subformulas_self a)
    · exact Or.inr (ihc hc)

theorem validS42_imp_validInFields (φ : ModalFormula) (h : validS42 φ) :
    validInFields.{u} φ := by
  classical
  intro substitute F₀
  let val : ℕ → FieldWorld.{u} → Prop := fun i E => fieldRealizes E.carrier (substitute i)
  let W₀ := {F : FieldWorld.{u} // FieldWorld.access F₀ F}
  let Sφ : Finset ModalFormula := (subformulas φ).toFinset
  let sig : W₀ → (Sφ → Bool) := fun F ψ => decide (Holds FieldWorld.access val F.1 ψ.1)
  let W : Type := {t : Sφ → Bool // ∃ F : W₀, sig F = t}
  let rStep : W → W → Prop := fun x y =>
    ∃ F G : W₀, sig F = x.1 ∧ sig G = y.1 ∧ FieldWorld.access F.1 G.1
  let r : W → W → Prop := Relation.ReflTransGen rStep
  have hr_refl : Reflexive r := fun _ => Relation.ReflTransGen.refl
  have hr_trans : Transitive r := fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2
  have hr_dir : ∀ x y : W, ∃ z : W, r x z ∧ r y z := by
    intro x y
    rcases x.2 with ⟨F, hF⟩
    rcases y.2 with ⟨G, hG⟩
    obtain ⟨H, hFH, hGH⟩ := access_confluent F.2 G.2
    let H₀ : W₀ := ⟨H, access_trans F.2 hFH⟩
    refine ⟨⟨sig H₀, ⟨H₀, rfl⟩⟩, ?_, ?_⟩
    · exact Relation.ReflTransGen.single ⟨F, H₀, hF, rfl, hFH⟩
    · exact Relation.ReflTransGen.single ⟨G, H₀, hG, rfl, hGH⟩
  let v : ℕ → W → Prop := fun i x =>
    if hi : ModalFormula.atom i ∈ Sφ then x.1 ⟨.atom i, hi⟩ = true else False
  have hbox_step : ∀ {x y : W} (a : ModalFormula) (ha : ModalFormula.box a ∈ Sφ),
      r x y → x.1 ⟨.box a, ha⟩ = true → y.1 ⟨.box a, ha⟩ = true := by
    intro x y a ha hxy
    induction hxy with
    | refl => exact id
    | tail _ hstep ih =>
      intro hx
      have hb := ih hx
      rcases hstep with ⟨E₁, E₂, hE₁, hE₂, hacc⟩
      have h1 : Holds FieldWorld.access val E₁.1 (.box a) := by
        have := hE₁ ▸ hb
        exact of_decide_eq_true this
      have h2 : Holds FieldWorld.access val E₂.1 (.box a) := by
        intro E₃ hE₂₃
        exact h1 E₃ (access_trans hacc hE₂₃)
      rw [← hE₂]
      exact decide_eq_true h2
  have hfilt : ∀ (ψ : ModalFormula) (hψ : ψ ∈ Sφ) (F : W₀),
      Holds FieldWorld.access val F.1 ψ ↔ Holds r v ⟨sig F, ⟨F, rfl⟩⟩ ψ := by
    intro ψ
    induction ψ with
    | atom i =>
      intro hψ F
      simp only [Holds, v, dif_pos hψ, sig]
      exact ⟨decide_eq_true, of_decide_eq_true⟩
    | falsum =>
      intro _ _
      simp [Holds]
    | impl a b iha ihb =>
      intro hψ F
      have ha : a ∈ Sφ := List.mem_toFinset.2 (subformulas_impl_left (List.mem_toFinset.1 hψ))
      have hb : b ∈ Sφ := List.mem_toFinset.2 (subformulas_impl_right (List.mem_toFinset.1 hψ))
      simp only [Holds, iha ha F, ihb hb F]
    | box a iha =>
      intro hψ F
      have ha : a ∈ Sφ := List.mem_toFinset.2 (subformulas_box (List.mem_toFinset.1 hψ))
      constructor
      · intro hF y hFy
        rcases y.2 with ⟨G, hG⟩
        have hboxG : y.1 ⟨.box a, hψ⟩ = true :=
          hbox_step a hψ hFy (decide_eq_true hF)
        have hGbox : Holds FieldWorld.access val G.1 (.box a) := by
          have := hG ▸ hboxG
          exact of_decide_eq_true this
        have hGa : Holds FieldWorld.access val G.1 a := hGbox G.1 (access_refl G.1)
        have hsub : y = ⟨sig G, ⟨G, rfl⟩⟩ := Subtype.ext hG.symm
        rw [hsub]
        exact (iha ha G).1 hGa
      · intro hF G hFG
        let G₀ : W₀ := ⟨G, access_trans F.2 hFG⟩
        have hstep : r ⟨sig F, ⟨F, rfl⟩⟩ ⟨sig G₀, ⟨G₀, rfl⟩⟩ :=
          Relation.ReflTransGen.single ⟨F, G₀, rfl, rfl, hFG⟩
        exact (iha ha G₀).2 (hF ⟨sig G₀, ⟨G₀, rfl⟩⟩ hstep)
  let F₀' : W₀ := ⟨F₀, access_refl F₀⟩
  have hvalid := h W r hr_refl hr_trans hr_dir v ⟨sig F₀', ⟨F₀', rfl⟩⟩
  exact (hfilt φ (List.mem_toFinset.2 (mem_subformulas_self φ)) F₀').2 hvalid

end UpperBound

section Combinatorics

lemma poset_pmorphism :
    ∀ (k : ℕ) (P : Type) [Fintype P] [PartialOrder P] (bot top : P),
      Fintype.card P ≤ k →
      (∀ x : P, bot ≤ x) →
      (∀ x : P, x ≤ top) →
      ∃ (n : ℕ) (g : Finset (Fin n) → P),
        g ∅ = bot ∧
        (∀ A B, A ⊆ B → g A ≤ g B) ∧
        (∀ A q, g A ≤ q → ∃ B, A ⊆ B ∧ g B = q) := by
  classical
  intro k
  induction k with
  | zero =>
    intro P _ _ bot _ hk _ _
    have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.2 ⟨bot⟩
    omega
  | succ k ih =>
    intro P _ _ bot top hk hbot htop
    by_cases htriv : ∀ x : P, x = bot
    · refine ⟨0, fun _ => bot, rfl, fun _ _ _ => le_rfl, fun A q _ => ⟨A, Finset.Subset.refl _, (htriv q).symm⟩⟩
    · let Q := {q : P // q ≠ bot}
      have hcard_lt : ∀ q : Q, Fintype.card {x : P // q.1 ≤ x} ≤ k := by
        intro q
        have hlt : Fintype.card {x : P // q.1 ≤ x} < Fintype.card P := by
          apply Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := bot)
          rintro ⟨⟨x, hqx⟩, hxb⟩
          have : q.1 ≤ bot := hqx.trans_eq hxb
          exact q.2 (le_antisymm this (hbot q.1))
        omega
      have hsub : ∀ q : Q,
          ∃ (nq : ℕ) (gq : Finset (Fin nq) → {x : P // q.1 ≤ x}),
            gq ∅ = ⟨q.1, le_rfl⟩ ∧
            (∀ A B, A ⊆ B → gq A ≤ gq B) ∧
            (∀ A x, gq A ≤ x → ∃ B, A ⊆ B ∧ gq B = x) := by
        intro q
        exact ih {x : P // q.1 ≤ x} ⟨q.1, le_rfl⟩ ⟨top, htop q.1⟩ (hcard_lt q)
          (fun x => x.2) (fun x => htop x.1)
      choose nq gq hgq_empty hgq_mono hgq_back using hsub
      let I := Σ q : Q, Option (Fin (nq q))
      let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
      let proj : (q : Q) → Finset I → Finset (Fin (nq q)) := fun q A =>
        (Finset.univ.filter (fun i : Fin (nq q) => (⟨q, some i⟩ : I) ∈ A))
      let gI : Finset I → P := fun A =>
        if hA : A = ∅ then bot
        else if hq : ∃ q : Q, ∀ x ∈ A, x.1 = q then
          (gq (Classical.choose hq) (proj (Classical.choose hq) A)).1
        else top
      have hgI_single : ∀ (A : Finset I) (q : Q), A ≠ ∅ → (∀ x ∈ A, x.1 = q) →
          gI A = (gq q (proj q A)).1 := by
        intro A q hA hAq
        have hq : ∃ q' : Q, ∀ x ∈ A, x.1 = q' := ⟨q, hAq⟩
        simp only [gI, dif_neg hA, dif_pos hq]
        have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 hA
        rcases hne with ⟨x, hx⟩
        have heq : Classical.choose hq = q := (Classical.choose_spec hq x hx).symm.trans (hAq x hx)
        cases heq
        rfl
      have hgI_mono : ∀ A B : Finset I, A ⊆ B → gI A ≤ gI B := by
        intro A B hAB
        by_cases hA : A = ∅
        · simp only [gI, dif_pos hA]
          exact hbot _
        · have hB : B ≠ ∅ := fun h => hA (Finset.subset_empty.1 (h ▸ hAB))
          by_cases hqA : ∃ q : Q, ∀ x ∈ A, x.1 = q
          · rcases hqA with ⟨q, hAq⟩
            rw [hgI_single A q hA hAq]
            by_cases hqB : ∃ q' : Q, ∀ x ∈ B, x.1 = q'
            · rcases hqB with ⟨q', hBq'⟩
              have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 hA
              rcases hne with ⟨x, hx⟩
              have hqq' : q = q' := (hAq x hx).symm.trans (hBq' x (hAB hx))
              subst hqq'
              rw [hgI_single B q hB hBq']
              apply hgq_mono q
              intro i hi
              simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hAB hi
            · simp only [gI, dif_neg hB, dif_neg hqB]
              exact htop _
          · have hqB : ¬ ∃ q : Q, ∀ x ∈ B, x.1 = q := by
              rintro ⟨q, hBq⟩
              exact hqA ⟨q, fun x hx => hBq x (hAB hx)⟩
            simp only [gI, dif_neg hA, dif_neg hqA, dif_neg hB, dif_neg hqB]
            exact le_rfl
      have hgI_back : ∀ (A : Finset I) (y : P), gI A ≤ y → ∃ B, A ⊆ B ∧ gI B = y := by
        intro A y hAy
        by_cases hA : A = ∅
        · by_cases hy : y = bot
          · exact ⟨∅, by simp [hA], by simp [gI, hy]⟩
          · let q : Q := ⟨y, hy⟩
            let B : Finset I := {⟨q, none⟩}
            refine ⟨B, by simp [hA], ?_⟩
            have hBne : B ≠ ∅ := Finset.singleton_ne_empty _
            have hBq : ∀ x ∈ B, x.1 = q := by
              intro x hx
              simp only [B, Finset.mem_singleton] at hx
              rw [hx]
            rw [hgI_single B q hBne hBq]
            have hproj : proj q B = ∅ := by
              ext i
              simp [proj, B]
            rw [hproj, hgq_empty q]
        · by_cases hqA : ∃ q : Q, ∀ x ∈ A, x.1 = q
          · rcases hqA with ⟨q, hAq⟩
            rw [hgI_single A q hA hAq] at hAy
            have hqy : q.1 ≤ y := le_trans (gq q (proj q A)).2 hAy
            obtain ⟨C, hAC, hC⟩ := hgq_back q (proj q A) ⟨y, hqy⟩ hAy
            let B : Finset I := A ∪ C.image (fun i => (⟨q, some i⟩ : I))
            refine ⟨B, Finset.subset_union_left, ?_⟩
            have hBne : B ≠ ∅ := fun h => hA (Finset.subset_empty.1 (h ▸ Finset.subset_union_left))
            have hBq : ∀ x ∈ B, x.1 = q := by
              intro x hx
              simp only [B, Finset.mem_union, Finset.mem_image] at hx
              rcases hx with hxA | ⟨i, _, rfl⟩
              · exact hAq x hxA
              · rfl
            rw [hgI_single B q hBne hBq]
            have hproj : proj q B = C := by
              ext i
              simp only [proj, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image, Sigma.mk.inj_iff, heq_eq_eq, true_and, Option.some.injEq]
              constructor
              · rintro (hiA | ⟨j, hjC, rfl⟩)
                · exact hAC (by simp [proj, hiA])
                · exact hjC
              · intro hiC
                exact Or.inr ⟨i, hiC, rfl⟩
            rw [hproj, hC]
          · simp only [gI, dif_neg hA, dif_neg hqA] at hAy
            have hy : y = top := le_antisymm (htop y) hAy
            exact ⟨A, Finset.Subset.refl _, by simp only [gI, dif_neg hA, dif_neg hqA, hy]⟩
      refine ⟨Fintype.card I, fun A => gI (A.map e.toEmbedding), ?_, ?_, ?_⟩
      · simp [gI]
      · intro A B hAB
        exact hgI_mono _ _ (Finset.map_subset_map.2 hAB)
      · intro A y hAy
        obtain ⟨B, hAB, hBy⟩ := hgI_back (A.map e.toEmbedding) y hAy
        refine ⟨B.map e.symm.toEmbedding, ?_, ?_⟩
        · intro i hi
          have : e i ∈ B := hAB (Finset.mem_map_of_mem _ hi)
          simpa using Finset.mem_map_of_mem e.symm.toEmbedding this
        · have hmap : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
            ext x
            simp
          dsimp only
          rw [hmap, hBy]

lemma preorder_pmorphism (W : Type) [Fintype W] (r : W → W → Prop)
    (hrefl : Reflexive r) (htrans : Transitive r) (hdir : ∀ x y, ∃ z, r x z ∧ r y z)
    (w₀ : W) :
    ∃ (n m : ℕ) (s₀ : Fin m → Bool) (f : Finset (Fin n) × (Fin m → Bool) → W),
      f (∅, s₀) = w₀ ∧
      (∀ A B s t, A ⊆ B → r (f (A, s)) (f (B, t))) ∧
      (∀ A s w', r (f (A, s)) w' → ∃ B t, A ⊆ B ∧ f (B, t) = w') := by
  classical
  let W₀ := {w : W // r w₀ w}
  let r₀ : W₀ → W₀ → Prop := fun x y => r x.1 y.1
  let setoidW : Setoid W₀ :=
    { r := fun x y => r₀ x y ∧ r₀ y x
      iseqv := ⟨fun x => ⟨hrefl x.1, hrefl x.1⟩,
        fun h => ⟨h.2, h.1⟩,
        fun h1 h2 => ⟨htrans h1.1 h2.1, htrans h2.2 h1.2⟩⟩ }
  let P := Quotient setoidW
  let leP : P → P → Prop := Quotient.lift₂ r₀ (by
    intro a₁ b₁ a₂ b₂ ha hb
    exact propext ⟨fun h => htrans ha.2 (htrans h hb.1), fun h => htrans ha.1 (htrans h hb.2)⟩)
  let _ : PartialOrder P :=
    { le := leP
      le_refl := fun x => Quotient.inductionOn x (fun a => hrefl a.1)
      le_trans := fun x y z => Quotient.inductionOn₃ x y z (fun _ _ _ h1 h2 => htrans h1 h2)
      le_antisymm := fun x y => Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩) }
  have hex_top : ∃ t : W₀, ∀ x : W₀, r₀ x t := by
    have hfin : ∀ S : Finset W₀, ∃ t : W₀, ∀ x ∈ S, r₀ x t := by
      intro S
      induction S using Finset.induction with
      | empty => exact ⟨⟨w₀, hrefl w₀⟩, by simp⟩
      | @insert a S _ ih =>
        rcases ih with ⟨t, ht⟩
        obtain ⟨z, haz, htz⟩ := hdir a.1 t.1
        refine ⟨⟨z, htrans a.2 haz⟩, ?_⟩
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hxS
        · exact haz
        · exact htrans (ht x hxS) htz
    obtain ⟨t, ht⟩ := hfin Finset.univ
    exact ⟨t, fun x => ht x (Finset.mem_univ x)⟩
  rcases hex_top with ⟨topW, htopW⟩
  let botP : P := Quotient.mk setoidW ⟨w₀, hrefl w₀⟩
  let topP : P := Quotient.mk setoidW topW
  obtain ⟨n, g, hg_empty, hg_mono, hg_back⟩ :=
    poset_pmorphism (Fintype.card P) P botP topP le_rfl
      (fun x => Quotient.inductionOn x (fun a => a.2))
      (fun x => Quotient.inductionOn x (fun a => htopW a))
  let m := Fintype.card W₀
  have hsurj : ∀ c : P, ∃ dec : (Fin m → Bool) → {w : W₀ // Quotient.mk setoidW w = c},
      Function.Surjective dec := by
    intro c
    have hne : Nonempty {w : W₀ // Quotient.mk setoidW w = c} := by
      rcases Quotient.exists_rep c with ⟨w, rfl⟩
      exact ⟨⟨w, rfl⟩⟩
    have hcard : Fintype.card {w : W₀ // Quotient.mk setoidW w = c} ≤ Fintype.card (Fin m → Bool) := by
      calc Fintype.card {w : W₀ // Quotient.mk setoidW w = c}
          ≤ Fintype.card W₀ := Fintype.card_subtype_le _
        _ = m := rfl
        _ ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
        _ = Fintype.card (Fin m → Bool) := by simp
    have hinj : Nonempty ({w : W₀ // Quotient.mk setoidW w = c} ↪ (Fin m → Bool)) :=
      Function.Embedding.nonempty_of_card_le hcard
    rcases hinj with ⟨emb⟩
    exact ⟨Function.invFun emb, Function.invFun_surjective emb.injective⟩
  choose dec hdec using hsurj
  let f : Finset (Fin n) × (Fin m → Bool) → W := fun p => (dec (g p.1) p.2).1.1
  have hf_mk : ∀ A s, Quotient.mk setoidW (dec (g A) s).1 = g A := fun A s => (dec (g A) s).2
  have hw₀_mem : Quotient.mk setoidW ⟨w₀, hrefl w₀⟩ = g ∅ := hg_empty.symm
  obtain ⟨s₀, hs₀⟩ := hdec (g ∅) ⟨⟨w₀, hrefl w₀⟩, hw₀_mem⟩
  refine ⟨n, m, s₀, f, ?_, ?_, ?_⟩
  · simp [f, hs₀]
  · intro A B s t hAB
    have hle : g A ≤ g B := hg_mono A B hAB
    rw [← hf_mk A s, ← hf_mk B t] at hle
    exact hle
  · intro A s w' hrw
    have hw'₀ : r w₀ w' := htrans (dec (g A) s).1.2 hrw
    let w'₀ : W₀ := ⟨w', hw'₀⟩
    have hle : g A ≤ Quotient.mk setoidW w'₀ := by
      rw [← hf_mk A s]
      exact hrw
    obtain ⟨B, hAB, hB⟩ := hg_back A (Quotient.mk setoidW w'₀) hle
    obtain ⟨t, ht⟩ := hdec (g B) ⟨w'₀, hB.symm⟩
    refine ⟨B, t, hAB, ?_⟩
    simp [f, ht, w'₀]

end Combinatorics

section Capelli

open Polynomial

lemma capelli_prime {F : Type u} [Field F] {q : ℕ} (hq : q.Prime) {a : F} (ha : a ≠ 0)
    (hno : ∀ x : F, x ^ q ≠ a) :
    Irreducible (X ^ q - C a : F[X]) := by
  have hq_pos : 0 < q := hq.pos
  have hf_monic : (X ^ q - C a : F[X]).Monic := monic_X_pow_sub_C a hq.ne_zero
  have hf_deg : (X ^ q - C a : F[X]).natDegree = q := natDegree_X_pow_sub_C
  have hf_ne_zero : (X ^ q - C a : F[X]) ≠ 0 := hf_monic.ne_zero
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hf_deg] at hdeg0
    exact hq.ne_zero hdeg0
  · intro g h hgh
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hg_nu, hh_nu⟩
    have hg0 : g ≠ 0 := fun h0 => hf_ne_zero (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hf_ne_zero (by rw [hgh, h0, mul_zero])
    have hdeg_sum : g.natDegree + h.natDegree = q := by
      rw [← natDegree_mul hg0 hh0, ← hgh, hf_deg]
    have hg_pos : 0 < g.natDegree := by
      by_contra h0
      have hd0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hc0 : g.coeff 0 ≠ 0 := fun hc => hg0 (by rw [this, hc, map_zero])
      exact hg_nu (by rw [this]; exact isUnit_C.2 (Ne.isUnit hc0))
    have hh_pos : 0 < h.natDegree := by
      by_contra h0
      have hd0 : h.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hc0 : h.coeff 0 ≠ 0 := fun hc => hh0 (by rw [this, hc, map_zero])
      exact hh_nu (by rw [this]; exact isUnit_C.2 (Ne.isUnit hc0))
    let d := g.natDegree
    have hd_lt : d < q := by omega
    let g₁ : F[X] := C g.leadingCoeff⁻¹ * g
    have hg₁_monic : g₁.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hg0)]
    have hg₁_deg : g₁.natDegree = d := by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hg0))]
    have hg₁_dvd : g₁ ∣ X ^ q - C a := by
      refine ⟨C g.leadingCoeff * h, ?_⟩
      calc X ^ q - C a = g * h := hgh
        _ = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * h) := by
          rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hg0), map_one, one_mul]
        _ = g₁ * (C g.leadingCoeff * h) := by ring
    let K := AlgebraicClosure F
    let ι : F →+* K := algebraMap F K
    let gm : K[X] := g₁.map ι
    have hgm_monic : gm.Monic := hg₁_monic.map ι
    have hgm_deg : gm.natDegree = d := by rw [natDegree_map_eq_of_injective ι.injective, hg₁_deg]
    have hgm_splits : gm.Splits := IsAlgClosed.splits gm
    have hgm_prod : gm = (gm.roots.map (fun r => X - C r)).prod :=
      hgm_splits.eq_prod_roots_of_monic hgm_monic
    have hroots_card : gm.roots.card = d := by
      rw [hgm_splits.natDegree_eq_card_roots.symm, hgm_deg]
    have hroot_pow : ∀ r ∈ gm.roots, r ^ q = ι a := by
      intro r hr
      have hrm : IsRoot gm r := (mem_roots hgm_monic.ne_zero).1 hr
      have hdvd : gm ∣ (X ^ q - C a).map ι := Polynomial.map_dvd ι hg₁_dvd
      have hrm2 : ((X ^ q - C a).map ι).eval r = 0 := by
        rcases hdvd with ⟨k, hk⟩
        rw [hk, eval_mul, hrm, zero_mul]
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
        eval_X, eval_C, sub_eq_zero] at hrm2
      exact hrm2
    let c : F := (-1) ^ d * g₁.eval 0
    have hc_map : ι c = gm.roots.prod := by
      have heval : gm.eval 0 = (gm.roots.map (fun r => -r)).prod := by
        conv_lhs => rw [hgm_prod]
        rw [eval_multiset_prod, Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro r _
        simp
      have hneg : (gm.roots.map (fun r => -r)).prod = (-1) ^ gm.roots.card * gm.roots.prod := by
        induction gm.roots using Multiset.induction with
        | empty => simp
        | cons r s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons, ih]
          ring
      have hιeval : ι (g₁.eval 0) = gm.eval 0 := by
        rw [← eval_map_apply, map_zero]
      calc ι c = (-1) ^ d * ι (g₁.eval 0) := by simp [c]
        _ = (-1) ^ d * ((-1) ^ d * gm.roots.prod) := by rw [hιeval, heval, hneg, hroots_card]
        _ = ((-1 : K) * (-1)) ^ d * gm.roots.prod := by rw [← mul_assoc, ← mul_pow]
        _ = gm.roots.prod := by norm_num
    have hcq : c ^ q = a ^ d := by
      apply ι.injective
      rw [map_pow, map_pow, hc_map]
      have hpow_prod : ∀ s : Multiset K, s.prod ^ q = (s.map (fun r => r ^ q)).prod := by
        intro s
        induction s using Multiset.induction with
        | empty => simp
        | cons r s ih =>
          rw [Multiset.prod_cons, mul_pow, Multiset.map_cons, Multiset.prod_cons, ih]
      rw [hpow_prod]
      have hmap : gm.roots.map (fun r => r ^ q) = Multiset.replicate d (ι a) := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp [hroots_card], fun y hy => ?_⟩
        rcases Multiset.mem_map.1 hy with ⟨r, hr, rfl⟩
        exact hroot_pow r hr
      rw [hmap, Multiset.prod_replicate]
    have hc0 : c ≠ 0 := by
      intro h0
      have : a ^ d = 0 := by rw [← hcq, h0, zero_pow hq.ne_zero]
      exact pow_ne_zero d ha this
    have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hg_pos hd_lt)).symm
    have hbez : (1 : ℤ) = d * Nat.gcdA d q + q * Nat.gcdB d q := by
      have := Nat.gcd_eq_gcd_ab d q
      rw [hcop.gcd_eq_one] at this
      simpa using this
    let x : F := c ^ (Nat.gcdA d q) * a ^ (Nat.gcdB d q)
    have hx : x ^ q = a := by
      calc x ^ q = (c ^ (Nat.gcdA d q)) ^ q * (a ^ (Nat.gcdB d q)) ^ q := mul_pow _ _ _
        _ = (c ^ (q : ℤ)) ^ (Nat.gcdA d q) * a ^ ((Nat.gcdB d q) * (q : ℤ)) := by
          congr 1
          · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
          · rw [← zpow_natCast, ← zpow_mul]
        _ = (a ^ (d : ℤ)) ^ (Nat.gcdA d q) * a ^ ((Nat.gcdB d q) * (q : ℤ)) := by
          rw [zpow_natCast, hcq, ← zpow_natCast]
        _ = a ^ ((d : ℤ) * Nat.gcdA d q + (q : ℤ) * Nat.gcdB d q) := by
          rw [← zpow_mul, ← zpow_add₀ ha, mul_comm (Nat.gcdB d q)]
        _ = a ^ (1 : ℤ) := by rw [← hbez]
        _ = a := zpow_one a
    exact hno x hx

lemma no_root_of_finrank_prime {F E : Type u} [Field F] [Field E] [Algebra F E]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hdim : Module.finrank F E = p) {a : F} (ha : a ≠ 0)
    (hno : ∀ x : F, x ^ q ≠ a) :
    ∀ x : E, x ^ q ≠ algebraMap F E a := by
  intro x hx
  have hirr : Irreducible (X ^ q - C a : F[X]) := capelli_prime hq ha hno
  have hmonic : (X ^ q - C a : F[X]).Monic := monic_X_pow_sub_C a hq.ne_zero
  have haeval : aeval x (X ^ q - C a : F[X]) = 0 := by
    simp [hx]
  have hint : IsIntegral F x := ⟨X ^ q - C a, hmonic, haeval⟩
  have hmin : minpoly F x = X ^ q - C a := (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
  have hdvd : Module.finrank F (IntermediateField.adjoin F ({x} : Set E)) ∣ Module.finrank F E := by
    have h1 := IntermediateField.finrank_dvd_of_le_right (le_top : IntermediateField.adjoin F ({x} : Set E) ≤ ⊤)
    rwa [IntermediateField.finrank_top'] at h1
  rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C, hdim] at hdvd
  rcases (Nat.dvd_prime hp).1 hdvd with hq1 | hqp
  · exact hq.ne_one hq1
  · exact hpq hqp.symm

end Capelli

section Sentences

open FirstOrder FirstOrder.Language FirstOrder.Ring

def powTerm {α : Type*} : ℕ → Language.ring.Term α → Language.ring.Term α
  | 0, _ => 1
  | n + 1, t => powTerm n t * t

lemma realize_powTerm {α : Type*} {R : Type*} [Ring R] [CompatibleRing R]
    (v : α → R) (t : Language.ring.Term α) (n : ℕ) :
    Term.realize v (powTerm n t) = (Term.realize v t) ^ n := by
  induction n with
  | zero => simp [powTerm]
  | succ n ih => simp [powTerm, ih, pow_succ]

def twoTerm {α : Type*} : Language.ring.Term α := 1 + 1

lemma realize_twoTerm {α : Type*} {R : Type*} [Ring R] [CompatibleRing R] (v : α → R) :
    Term.realize v (twoTerm : Language.ring.Term α) = 2 := by
  simp [twoTerm, one_add_one_eq_two]

def buttonSent (q : ℕ) : RingSentence :=
  BoundedFormula.ex (Term.bdEqual (powTerm q (Term.var (Sum.inr (0 : Fin 1)))) twoTerm)

def switchSent (r : ℕ) : RingSentence :=
  BoundedFormula.all (BoundedFormula.ex
    (Term.bdEqual (powTerm r (Term.var (Sum.inr (1 : Fin 2)))) (Term.var (Sum.inr (0 : Fin 2)))))

lemma fieldRealizes_buttonSent (K : Type u) [Field K] (q : ℕ) :
    fieldRealizes K (buttonSent q) ↔ ∃ x : K, x ^ q = 2 := by
  let _ : CompatibleRing K := compatibleRingOfRing K
  change Sentence.Realize K (buttonSent q) ↔ _
  simp only [Sentence.Realize, Formula.Realize, buttonSent, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_powTerm, realize_twoTerm, Term.realize_var,
    Sum.elim_inr]
  rfl

lemma fieldRealizes_switchSent (K : Type u) [Field K] (r : ℕ) :
    fieldRealizes K (switchSent r) ↔ ∀ x : K, ∃ y : K, y ^ r = x := by
  let _ : CompatibleRing K := compatibleRingOfRing K
  change Sentence.Realize K (switchSent r) ↔ _
  simp only [Sentence.Realize, Formula.Realize, switchSent, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_powTerm,
    Term.realize_var, Sum.elim_inr]
  constructor
  · intro h x
    rcases h x with ⟨y, hy⟩
    exact ⟨y, hy⟩
  · intro h x
    rcases h x with ⟨y, hy⟩
    exact ⟨y, hy⟩

def listAnd : List RingSentence → RingSentence
  | [] => ⊤
  | φ :: l => φ ⊓ listAnd l

def listOr : List RingSentence → RingSentence
  | [] => ⊥
  | φ :: l => φ ⊔ listOr l

lemma fieldRealizes_listAnd (K : Type u) [Field K] (l : List RingSentence) :
    fieldRealizes K (listAnd l) ↔ ∀ φ ∈ l, fieldRealizes K φ := by
  let _ : CompatibleRing K := compatibleRingOfRing K
  induction l with
  | nil =>
    change Sentence.Realize K ⊤ ↔ _
    simp [Sentence.Realize, Formula.Realize]
  | cons φ l ih =>
    change Sentence.Realize K (φ ⊓ listAnd l) ↔ _
    rw [Sentence.realize_inf]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

lemma fieldRealizes_listOr (K : Type u) [Field K] (l : List RingSentence) :
    fieldRealizes K (listOr l) ↔ ∃ φ ∈ l, fieldRealizes K φ := by
  let _ : CompatibleRing K := compatibleRingOfRing K
  induction l with
  | nil =>
    change Sentence.Realize K ⊥ ↔ _
    simp [Sentence.Realize, Formula.Realize]
  | cons φ l ih =>
    change Sentence.Realize K (φ ⊔ listOr l) ↔ _
    rw [Sentence.realize_sup]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

lemma fieldRealizes_not (K : Type u) [Field K] (φ : RingSentence) :
    fieldRealizes K φ.not ↔ ¬ fieldRealizes K φ := by
  let _ : CompatibleRing K := compatibleRingOfRing K
  exact Sentence.realize_not K

end Sentences

section FieldExtensions

open Polynomial

lemma rat_no_prime_root_two {q : ℕ} (hq : q.Prime) : ∀ x : ℚ, x ^ q ≠ 2 := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne_zero] at hx
    norm_num at hx
  have hnum : (x.num.natAbs) ^ q = 2 * x.den ^ q := by
    have hqeq : ((x.num : ℚ) / (x.den : ℚ)) ^ q = 2 := by
      rwa [Rat.num_div_den]
    rw [div_pow, div_eq_iff (pow_ne_zero q (Nat.cast_ne_zero.2 x.den_nz))] at hqeq
    have hz : x.num ^ q = 2 * (x.den : ℤ) ^ q := by
      exact_mod_cast hqeq
    have habs : (x.num ^ q).natAbs = (2 * (x.den : ℤ) ^ q).natAbs := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  have hnum0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx0)
  have hden0 : x.den ≠ 0 := x.den_nz
  have hval := congrArg (fun n => n.factorization 2) hnum
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (pow_ne_zero q hden0),
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at hval
  have hdvd : q ∣ 1 := by
    have h1 : q * (x.num.natAbs.factorization 2) - q * (x.den.factorization 2) = 1 := by omega
    rw [← Nat.mul_sub] at h1
    exact ⟨_, h1.symm⟩
  exact hq.not_dvd_one hdvd

lemma charZero_of_ringHom {F M : Type u} [Field F] [CharZero F] [Field M] (φ : F →+* M) :
    CharZero M :=
  ⟨fun a b h => Nat.cast_injective (R := F) (φ.injective (by simpa using h))⟩

lemma ratFunc_no_root_two {F : Type u} [Field F] [CharZero F] {q : ℕ} (hq : q.Prime)
    (hno : ∀ x : F, x ^ q ≠ 2) : ∀ x : RatFunc F, x ^ q ≠ 2 := by
  intro x hx
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) x
  have hg0 : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hg
  have hg' : (algebraMap F[X] (RatFunc F) g) ≠ 0 := by
    intro h0
    exact hg0 (IsFractionRing.injective F[X] (RatFunc F) (by simpa using h0))
  rw [div_pow, div_eq_iff (pow_ne_zero q hg')] at hx
  have hpoly : f ^ q = C (2 : F) * g ^ q := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_pow, map_mul, map_pow, map_ofNat C 2, map_ofNat]
    exact hx
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne_zero] at hpoly
    have h2 : (C (2 : F) : F[X]) ≠ 0 := by simp
    exact mul_ne_zero h2 (pow_ne_zero q hg0) hpoly.symm
  have hlc := congrArg Polynomial.leadingCoeff hpoly
  rw [leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow] at hlc
  have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
  have hres : (f.leadingCoeff / g.leadingCoeff) ^ q = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero q hglc), hlc]
  exact hno _ hres

lemma ratFunc_no_root_X {F : Type u} [Field F] {r : ℕ} (hr : r.Prime) :
    ∀ x : RatFunc F, x ^ r ≠ RatFunc.X := by
  intro x hx
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) x
  have hg0 : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hg
  have hg' : (algebraMap F[X] (RatFunc F) g) ≠ 0 := by
    intro h0
    exact hg0 (IsFractionRing.injective F[X] (RatFunc F) (by simpa using h0))
  rw [div_pow, div_eq_iff (pow_ne_zero r hg')] at hx
  have hpoly : f ^ r = Polynomial.X * g ^ r := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
    exact hx
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr.ne_zero] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero r hg0) hpoly.symm
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [natDegree_pow, natDegree_mul Polynomial.X_ne_zero (pow_ne_zero r hg0),
    natDegree_X, natDegree_pow] at hdeg
  have hdvd : r ∣ 1 := by
    have h1 : r * f.natDegree - r * g.natDegree = 1 := by omega
    rw [← Nat.mul_sub] at h1
    exact ⟨_, h1.symm⟩
  exact hr.not_dvd_one hdvd

lemma adjoin_one_button {F : Type u} [Field F] [CharZero F]
    {p : ℕ} (hp : p.Prime) (hno : ∀ x : F, x ^ p ≠ 2) :
    ∃ (L : Type u) (_ : Field L) (_ : F →+* L),
      (∃ x : L, x ^ p = 2) ∧
      ∀ (q : ℕ), q.Prime → q ≠ p → (∀ x : F, x ^ q ≠ 2) → (∀ x : L, x ^ q ≠ 2) := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hirr : Irreducible (X ^ p - C (2 : F) : F[X]) := capelli_prime hp h2 hno
  let _ : Fact (Irreducible (X ^ p - C (2 : F) : F[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ p - C (2 : F) : F[X])
  have hdim : Module.finrank F L = p := by
    let hpb := AdjoinRoot.powerBasis (monic_X_pow_sub_C (2 : F) hp.ne_zero).ne_zero
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  refine ⟨L, inferInstance, AdjoinRoot.of _, ?_, ?_⟩
  · refine ⟨AdjoinRoot.root _, ?_⟩
    have hrt := AdjoinRoot.eval₂_root (X ^ p - C (2 : F) : F[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hrt
    exact hrt.trans (map_ofNat (AdjoinRoot.of (X ^ p - C (2 : F) : F[X])) 2)
  · intro q hq hqp hnoq x hx
    have hno' := no_root_of_finrank_prime hp hq hqp.symm hdim h2 hnoq x
    exact hno' (hx.trans (map_ofNat (algebraMap F L) 2).symm)

lemma adjoin_buttons {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    ∀ (A : Finset (Fin n)) (F : Type u) [Field F] [CharZero F],
      ∃ (L : Type u) (_ : Field L) (_ : F →+* L),
        ∀ i : Fin n, (∃ x : L, x ^ p i = 2) ↔ (∃ x : F, x ^ p i = 2) ∨ i ∈ A := by
  classical
  intro A
  induction A using Finset.induction with
  | empty =>
    intro F _ _
    exact ⟨F, inferInstance, RingHom.id F, fun i => by simp⟩
  | @insert a S haS ih =>
    intro F _ _
    obtain ⟨M, hMf, φ₁, hM⟩ := ih F
    let _ : Field M := hMf
    let _ : CharZero M := charZero_of_ringHom φ₁
    by_cases hhas : ∃ x : M, x ^ p a = 2
    · refine ⟨M, hMf, φ₁, fun i => ?_⟩
      rw [hM i, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact (hM i).1 hhas
        · exact Or.inr h
    · push Not at hhas
      obtain ⟨L, hLf, φ₂, hLa, hLother⟩ := adjoin_one_button (hp a) hhas
      let _ : Field L := hLf
      refine ⟨L, hLf, φ₂.comp φ₁, fun i => ?_⟩
      by_cases hia : i = a
      · rw [hia]
        simp [hLa]
      · have hne : p i ≠ p a := fun h => hia (hinj h)
        constructor
        · intro hx
          by_contra hnot
          have hnoM : ∀ x : M, x ^ p i ≠ 2 := by
            intro x hxp
            have h1 := (hM i).1 ⟨x, hxp⟩
            rcases h1 with hF | hiS
            · exact hnot (Or.inl hF)
            · exact hnot (Or.inr (Finset.mem_insert_of_mem hiS))
          rcases hx with ⟨x, hxp⟩
          exact hLother (p i) (hp i) hne hnoM x hxp
        · rintro (hF | hiA)
          · rcases hF with ⟨x, hxp⟩
            exact ⟨φ₂ (φ₁ x), by rw [← map_pow, ← map_pow, hxp, map_ofNat, map_ofNat]⟩
          · rcases Finset.mem_insert.1 hiA with rfl | hiS
            · exact (hia rfl).elim
            · rcases (hM i).2 (Or.inr hiS) with ⟨x, hxp⟩
              exact ⟨φ₂ x, by rw [← map_pow, hxp, map_ofNat]⟩

lemma zorn_switch_closure {F₁ : Type u} [Field F₁]
    (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime)
    (Bad : Finset (ℕ × F₁))
    (hBad_prime : ∀ x ∈ Bad, x.1.Prime)
    (hBad_notS : ∀ x ∈ Bad, x.1 ∉ S)
    (hBad_ne0 : ∀ x ∈ Bad, x.2 ≠ 0)
    (hBad_no : ∀ x ∈ Bad, ∀ y : F₁, y ^ x.1 ≠ x.2) :
    ∃ L : IntermediateField F₁ (AlgebraicClosure F₁),
      (∀ x ∈ Bad, ∀ y : L, y ^ x.1 ≠ algebraMap F₁ L x.2) ∧
      (∀ r ∈ S, ∀ a : L, ∃ y : L, y ^ r = a) := by
  classical
  let K := AlgebraicClosure F₁
  let Pset : Set (IntermediateField F₁ K) :=
    {E | ∀ x ∈ Bad, ∀ y ∈ E, y ^ x.1 ≠ algebraMap F₁ K x.2}
  have hbot : (⊥ : IntermediateField F₁ K) ∈ Pset := by
    intro x hx y hy hyq
    rcases IntermediateField.mem_bot.1 hy with ⟨z, rfl⟩
    rw [← map_pow] at hyq
    exact hBad_no x hx z ((algebraMap F₁ K).injective hyq)
  have hzorn : ∀ c ⊆ Pset, IsChain (· ≤ ·) c → ∃ ub ∈ Pset, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain
    by_cases hne : c.Nonempty
    · let carrier : Set K := ⋃ E ∈ c, (E : Set K)
      have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
      have hmem : ∀ y, y ∈ carrier ↔ ∃ E ∈ c, y ∈ E := fun y => by simp [carrier]
      let ub : IntermediateField F₁ K :=
        { carrier := carrier
          add_mem' := by
            intro a b ha hb
            rcases (hmem a).1 ha with ⟨E₁, hE₁, ha₁⟩
            rcases (hmem b).1 hb with ⟨E₂, hE₂, hb₂⟩
            rcases hdir E₁ hE₁ E₂ hE₂ with ⟨E₃, hE₃, h13, h23⟩
            exact (hmem _).2 ⟨E₃, hE₃, E₃.add_mem (h13 ha₁) (h23 hb₂)⟩
          zero_mem' := by
            rcases hne with ⟨E, hE⟩
            exact (hmem 0).2 ⟨E, hE, E.zero_mem⟩
          mul_mem' := by
            intro a b ha hb
            rcases (hmem a).1 ha with ⟨E₁, hE₁, ha₁⟩
            rcases (hmem b).1 hb with ⟨E₂, hE₂, hb₂⟩
            rcases hdir E₁ hE₁ E₂ hE₂ with ⟨E₃, hE₃, h13, h23⟩
            exact (hmem _).2 ⟨E₃, hE₃, E₃.mul_mem (h13 ha₁) (h23 hb₂)⟩
          one_mem' := by
            rcases hne with ⟨E, hE⟩
            exact (hmem 1).2 ⟨E, hE, E.one_mem⟩
          inv_mem' := by
            intro a ha
            rcases (hmem a).1 ha with ⟨E, hE, haE⟩
            exact (hmem _).2 ⟨E, hE, E.inv_mem haE⟩
          algebraMap_mem' := by
            intro a
            rcases hne with ⟨E, hE⟩
            exact (hmem _).2 ⟨E, hE, E.algebraMap_mem a⟩ }
      refine ⟨ub, ?_, ?_⟩
      · intro x hx y hy
        rcases (hmem y).1 hy with ⟨E, hE, hyE⟩
        exact hc hE x hx y hyE
      · intro E hE y hy
        exact (hmem y).2 ⟨E, hE, hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨⊥, hbot, by simp⟩
  obtain ⟨L, hLmem, hLmax⟩ := zorn_le₀ Pset hzorn
  refine ⟨L, ?_, ?_⟩
  · intro x hx y hy
    have hval : (y.1) ^ x.1 = algebraMap F₁ K x.2 := by
      simpa using congrArg Subtype.val hy
    exact hLmem x hx y.1 y.2 hval
  · intro r hr a
    by_contra hno
    push Not at hno
    have hrp : r.Prime := hS r hr
    have ha0 : a ≠ 0 := by
      intro h0
      exact hno 0 (by rw [h0, zero_pow hrp.ne_zero])
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (k := K) a.1 hrp.pos
    let L' : IntermediateField L K := IntermediateField.adjoin L ({y} : Set K)
    let L'' : IntermediateField F₁ K := L'.restrictScalars F₁
    have hdim : Module.finrank L L' = r := by
      have hirr : Irreducible (X ^ r - C a : L[X]) := capelli_prime hrp ha0 hno
      have hmonic : (X ^ r - C a : L[X]).Monic := monic_X_pow_sub_C a hrp.ne_zero
      have haeval : aeval y (X ^ r - C a : L[X]) = 0 := by
        simp [hy]
      have hint : IsIntegral L y := ⟨X ^ r - C a, hmonic, haeval⟩
      have hmin : minpoly L y = X ^ r - C a :=
        (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
      rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
    have hL''_mem : L'' ∈ Pset := by
      intro x hx z hz hzq
      have hq : x.1.Prime := hBad_prime x hx
      have hrq : r ≠ x.1 := fun h => hBad_notS x hx (h ▸ hr)
      have hb0 : algebraMap F₁ L x.2 ≠ 0 :=
        (map_ne_zero (algebraMap F₁ L)).2 (hBad_ne0 x hx)
      have hnoL : ∀ w : L, w ^ x.1 ≠ algebraMap F₁ L x.2 := by
        intro w hw
        have hval : (w.1) ^ x.1 = algebraMap F₁ K x.2 := by
          simpa using congrArg Subtype.val hw
        exact hLmem x hx w.1 w.2 hval
      have hnoL' := no_root_of_finrank_prime hrp hq hrq hdim hb0 hnoL ⟨z, hz⟩
      apply hnoL'
      apply Subtype.ext
      simpa using hzq
    have hle : L ≤ L'' := by
      intro w hw
      exact L'.algebraMap_mem ⟨w, hw⟩
    have heq : L'' = L := le_antisymm (hLmax hL''_mem hle) hle
    have hyL : y ∈ L := by
      rw [← heq]
      exact IntermediateField.subset_adjoin L ({y} : Set K) rfl
    exact hno ⟨y, hyL⟩ (Subtype.ext hy)

lemma extend_buttons_switches {n m : ℕ}
    (p : Fin n → ℕ) (r : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hr : ∀ j, (r j).Prime)
    (hp_inj : Function.Injective p) (hr_inj : Function.Injective r)
    (hdisj : ∀ i j, p i ≠ r j)
    (F : Type u) [Field F] [CharZero F]
    (A : Finset (Fin n)) (ε : Fin m → Bool) :
    ∃ (L : Type u) (_ : Field L) (_ : F →+* L),
      (∀ i : Fin n, (∃ x : L, x ^ p i = 2) ↔ (∃ x : F, x ^ p i = 2) ∨ i ∈ A) ∧
      (∀ j : Fin m, (∀ x : L, ∃ y : L, y ^ r j = x) ↔ ε j = true) := by
  classical
  obtain ⟨M, hMf, φ₁, hM⟩ := adjoin_buttons p hp hp_inj A F
  let _ : Field M := hMf
  let _ : CharZero M := charZero_of_ringHom φ₁
  let F₁ := RatFunc M
  let φ₂ : M →+* F₁ := algebraMap M F₁
  let _ : CharZero F₁ := charZero_of_ringHom φ₂
  let S : Finset ℕ := (Finset.univ.filter (fun j : Fin m => ε j = true)).image r
  let BadBtn : Finset (ℕ × F₁) :=
    (Finset.univ.filter (fun i : Fin n => ¬ ∃ x : M, x ^ p i = 2)).image (fun i => (p i, (2 : F₁)))
  let BadSw : Finset (ℕ × F₁) :=
    (Finset.univ.filter (fun j : Fin m => ε j = false)).image (fun j => (r j, RatFunc.X))
  let Bad : Finset (ℕ × F₁) := BadBtn ∪ BadSw
  have hS : ∀ q ∈ S, q.Prime := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨j, _, rfl⟩
    exact hr j
  have hBad_prime : ∀ x ∈ Bad, x.1.Prime := by
    intro x hx
    rcases Finset.mem_union.1 hx with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      exact hp i
    · rcases Finset.mem_image.1 h2 with ⟨j, _, rfl⟩
      exact hr j
  have hBad_notS : ∀ x ∈ Bad, x.1 ∉ S := by
    intro x hx hxs
    rcases Finset.mem_image.1 hxs with ⟨k, hk, hkr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases Finset.mem_union.1 hx with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      exact hdisj i k hkr.symm
    · rcases Finset.mem_image.1 h2 with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjk : k = j := hr_inj hkr
      rw [hjk, hj] at hk
      cases hk
  have hBad_ne0 : ∀ x ∈ Bad, x.2 ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.1 hx with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      norm_num
    · rcases Finset.mem_image.1 h2 with ⟨j, _, rfl⟩
      exact RatFunc.X_ne_zero
  have hBad_no : ∀ x ∈ Bad, ∀ y : F₁, y ^ x.1 ≠ x.2 := by
    intro x hx
    rcases Finset.mem_union.1 hx with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hi
      exact ratFunc_no_root_two (hp i) hi
    · rcases Finset.mem_image.1 h2 with ⟨j, _, rfl⟩
      exact ratFunc_no_root_X (hr j)
  obtain ⟨L, hL_bad, hL_sw⟩ := zorn_switch_closure S hS Bad hBad_prime hBad_notS hBad_ne0 hBad_no
  let φ₃ : F₁ →+* L := algebraMap F₁ L
  refine ⟨L, inferInstance, φ₃.comp (φ₂.comp φ₁), ?_, ?_⟩
  · intro i
    rw [← hM i]
    constructor
    · intro hx
      by_contra hno
      have hmem : (p i, (2 : F₁)) ∈ Bad := by
        apply Finset.mem_union_left
        apply Finset.mem_image.2
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hno⟩, rfl⟩
      rcases hx with ⟨y, hy⟩
      have hbad := hL_bad (p i, (2 : F₁)) hmem y
      rw [map_ofNat] at hbad
      exact hbad hy
    · rintro ⟨x, hx⟩
      exact ⟨φ₃ (φ₂ x), by rw [← map_pow, ← map_pow, hx, map_ofNat, map_ofNat]⟩
  · intro j
    constructor
    · intro hsurj
      by_cases hε : ε j = true
      · exact hε
      · have hεf : ε j = false := Bool.eq_false_iff.2 hε
        have hmem : (r j, RatFunc.X) ∈ Bad := by
          apply Finset.mem_union_right
          apply Finset.mem_image.2
          exact ⟨j, by simp [hεf], rfl⟩
        rcases hsurj (algebraMap F₁ L RatFunc.X) with ⟨y, hy⟩
        exact (hL_bad (r j, RatFunc.X) hmem y hy).elim
    · intro hε
      have hmem : r j ∈ S := by
        apply Finset.mem_image.2
        exact ⟨j, by simp [hε], rfl⟩
      exact hL_sw (r j) hmem

end FieldExtensions

section LowerBound

theorem validInFields_imp_validS42 (φ : ModalFormula) (h : validInFields.{u} φ) :
    validS42 φ := by
  classical
  intro W _ r hrefl htrans hdir v w₀
  obtain ⟨n, m, s₀, f, hf0, hf_forth, hf_back⟩ :=
    preorder_pmorphism W r hrefl htrans hdir w₀
  let p : Fin n → ℕ := fun i => Nat.nth Nat.Prime i.1
  let rP : Fin m → ℕ := fun j => Nat.nth Nat.Prime (n + j.1)
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hp : ∀ i, (p i).Prime := fun i => Nat.nth_mem_of_infinite hinf i.1
  have hrP : ∀ j, (rP j).Prime := fun j => Nat.nth_mem_of_infinite hinf (n + j.1)
  have hnth_inj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective hinf
  have hp_inj : Function.Injective p := fun i₁ i₂ heq => Fin.ext (hnth_inj heq)
  have hrP_inj : Function.Injective rP := fun j₁ j₂ heq => Fin.ext (by
    have := hnth_inj heq
    omega)
  have hdisj : ∀ i j, p i ≠ rP j := fun i j heq => by
    have := hnth_inj heq
    omega
  let Q₀ : Type u := ULift.{u} ℚ
  let eQ : Q₀ ≃+* ℚ := ULift.ringEquiv
  let _ : CharZero Q₀ := RingHom.charZero (eQ.toRingHom : Q₀ →+* ℚ)
  have hQ₀_no : ∀ i : Fin n, ¬ ∃ x : Q₀, x ^ p i = 2 := by
    intro i ⟨x, hx⟩
    have hx' : eQ x ^ p i = 2 := by
      rw [← map_pow, hx, map_ofNat]
    exact rat_no_prime_root_two (hp i) (eQ x) hx'
  obtain ⟨F₀_ty, hF₀_field, φ₀, hF₀_btn, hF₀_sw⟩ :=
    extend_buttons_switches p rP hp hrP hp_inj hrP_inj hdisj Q₀ ∅ s₀
  let _ : Field F₀_ty := hF₀_field
  let _ : CharZero F₀_ty := charZero_of_ringHom φ₀
  let F₀ : FieldWorld.{u} := ⟨F₀_ty, hF₀_field⟩
  let btnSet : FieldWorld.{u} → Finset (Fin n) := fun E =>
    Finset.univ.filter (fun i : Fin n => ∃ x : E.carrier, x ^ p i = 2)
  let swVec : FieldWorld.{u} → (Fin m → Bool) := fun E j =>
    decide (∀ x : E.carrier, ∃ y : E.carrier, y ^ rP j = x)
  let stateSent : Finset (Fin n) × (Fin m → Bool) → RingSentence := fun st =>
    let btnList : List RingSentence :=
      (List.finRange n).map (fun i => if i ∈ st.1 then buttonSent (p i) else (buttonSent (p i)).not)
    let swList : List RingSentence :=
      (List.finRange m).map (fun j => if st.2 j = true then switchSent (rP j) else (switchSent (rP j)).not)
    listAnd (btnList ++ swList)
  have hstateSent : ∀ (E : FieldWorld.{u}) (st : Finset (Fin n) × (Fin m → Bool)),
      fieldRealizes E.carrier (stateSent st) ↔ btnSet E = st.1 ∧ swVec E = st.2 := by
    intro E st
    simp only [stateSent, fieldRealizes_listAnd, List.mem_append, List.mem_map, List.mem_finRange,
      true_and]
    constructor
    · intro hst
      constructor
      · ext i
        have hi := hst _ (Or.inl ⟨i, rfl⟩)
        simp only [btnSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hmem : i ∈ st.1
        · simp only [if_pos hmem, fieldRealizes_buttonSent] at hi
          exact ⟨fun _ => hmem, fun _ => hi⟩
        · simp only [if_neg hmem, fieldRealizes_not, fieldRealizes_buttonSent] at hi
          exact ⟨fun h => (hi h).elim, fun h => (hmem h).elim⟩
      · funext j
        have hj := hst _ (Or.inr ⟨j, rfl⟩)
        simp only [swVec]
        cases hval : st.2 j
        · simp only [hval, Bool.false_eq_true, ↓reduceIte, fieldRealizes_not,
            fieldRealizes_switchSent] at hj
          exact decide_eq_false hj
        · simp only [hval, ↓reduceIte, fieldRealizes_switchSent] at hj
          exact decide_eq_true hj
    · rintro ⟨hbtn, hsw⟩ ψ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · by_cases hmem : i ∈ st.1
        · simp only [if_pos hmem, fieldRealizes_buttonSent]
          have : i ∈ btnSet E := hbtn ▸ hmem
          simpa [btnSet] using this
        · simp only [if_neg hmem, fieldRealizes_not, fieldRealizes_buttonSent]
          have : i ∉ btnSet E := hbtn ▸ hmem
          simpa [btnSet] using this
      · cases hval : st.2 j
        · simp only [Bool.false_eq_true, ↓reduceIte, fieldRealizes_not,
            fieldRealizes_switchSent]
          have : swVec E j = false := by rw [hsw, hval]
          exact of_decide_eq_false this
        · simp only [↓reduceIte, fieldRealizes_switchSent]
          have : swVec E j = true := by rw [hsw, hval]
          exact of_decide_eq_true this
  let allStates : List (Finset (Fin n) × (Fin m → Bool)) :=
    (Finset.univ : Finset (Finset (Fin n) × (Fin m → Bool))).toList
  let substitute : ℕ → RingSentence := fun k =>
    listOr ((allStates.filter (fun st => decide (v k (f st)))).map stateSent)
  have hsubst : ∀ (k : ℕ) (E : FieldWorld.{u}),
      fieldRealizes E.carrier (substitute k) ↔ v k (f (btnSet E, swVec E)) := by
    intro k E
    simp only [substitute, fieldRealizes_listOr, List.mem_map, List.mem_filter, allStates,
      Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨st, hv, rfl⟩, hreal⟩
      rcases (hstateSent E st).1 hreal with ⟨h1, h2⟩
      have hst : st = (btnSet E, swVec E) := Prod.ext h1.symm h2.symm
      rwa [← hst]
    · intro hv
      refine ⟨stateSent (btnSet E, swVec E), ⟨(btnSet E, swVec E), hv, rfl⟩, ?_⟩
      exact (hstateSent E (btnSet E, swVec E)).2 ⟨rfl, rfl⟩
  have hbisim : ∀ (ψ : ModalFormula) (E : FieldWorld.{u}), FieldWorld.access F₀ E →
      (Holds FieldWorld.access (fun i G => fieldRealizes G.carrier (substitute i)) E ψ ↔
        Holds r v (f (btnSet E, swVec E)) ψ) := by
    intro ψ
    induction ψ with
    | atom k =>
      intro E _
      exact hsubst k E
    | falsum =>
      intro _ _
      simp [Holds]
    | impl a b iha ihb =>
      intro E hE
      simp only [Holds, iha E hE, ihb E hE]
    | box a iha =>
      intro E hE
      constructor
      · intro hEbox w' hrw
        obtain ⟨B, t, hAB, hBt⟩ := hf_back (btnSet E) (swVec E) w' hrw
        rcases hE with ⟨φE⟩
        let _ : CharZero E.carrier := charZero_of_ringHom φE
        obtain ⟨L, hLf, φL, hLbtn, hLsw⟩ :=
          extend_buttons_switches p rP hp hrP hp_inj hrP_inj hdisj E.carrier B t
        let G : FieldWorld.{u} := ⟨L, hLf⟩
        have hEG : FieldWorld.access E G := ⟨φL⟩
        have hF₀G : FieldWorld.access F₀ G := access_trans ⟨φE⟩ hEG
        have hGa := (iha G hF₀G).1 (hEbox G hEG)
        have hbtnG : btnSet G = B := by
          ext i
          simp only [btnSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change (∃ x : L, x ^ p i = 2) ↔ i ∈ B
          rw [hLbtn i]
          constructor
          · rintro (h | h)
            · exact hAB (by simp [btnSet, h])
            · exact h
          · exact Or.inr
        have hswG : swVec G = t := by
          funext j
          simp only [swVec]
          cases ht : t j
          · exact decide_eq_false (by rw [hLsw j, ht]; simp)
          · exact decide_eq_true (by rw [hLsw j, ht])
        rw [hbtnG, hswG, hBt] at hGa
        exact hGa
      · intro hbox G hEG
        have hF₀G : FieldWorld.access F₀ G := access_trans hE hEG
        apply (iha G hF₀G).2
        apply hbox
        apply hf_forth
        intro i hi
        simp only [btnSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hEG with ⟨φEG⟩
        rcases hi with ⟨x, hx⟩
        exact ⟨φEG x, by rw [← map_pow, hx, map_ofNat]⟩
  have hF₀_btn_eq : btnSet F₀ = ∅ := by
    ext i
    simp only [btnSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rw [hF₀_btn i]
    simp [hQ₀_no i]
  have hF₀_sw_eq : swVec F₀ = s₀ := by
    funext j
    simp only [swVec]
    cases hs : s₀ j
    · exact decide_eq_false (by rw [hF₀_sw j, hs]; simp)
    · exact decide_eq_true (by rw [hF₀_sw j, hs])
  have hmain := (hbisim φ F₀ (access_refl F₀)).1 (h substitute F₀)
  rwa [hF₀_btn_eq, hF₀_sw_eq, hf0] at hmain

end LowerBound

end OMA.P_mo_314346

theorem OMA.solution : type_of% @OMA.S_mo_314346.main := by
  intro φ
  exact ⟨OMA.P_mo_314346.validInFields_imp_validS42 φ,
    OMA.P_mo_314346.validS42_imp_validInFields φ⟩

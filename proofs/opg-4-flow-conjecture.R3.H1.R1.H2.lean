import OMAReductions.R_opg_4_flow_conjecture_R3_H1_R1
import Mathlib

open Finset OMA.S_opg_4_flow_conjecture

namespace OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2

section NoLoops

private lemma adjWithout_reflTransGen_const {V E : Type} (tail head : E → V) (e : E)
    (P : V → Prop) (hP : ∀ x y, AdjWithout tail head e x y → (P x ↔ P y)) :
    ∀ {u w}, Relation.ReflTransGen (AdjWithout tail head e) u w → (P u ↔ P w) := by
  intro u w h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (hP _ _ hstep)

private lemma no_loops_of_bridgeless_cubic {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (hcub : ∀ v, (univ.filter (fun e => tail e = v)).card +
      (univ.filter (fun e => head e = v)).card = 3) :
    ∀ e : E, tail e ≠ head e := by
  classical
  intro e hloop
  set v := tail e
  have ht : e ∈ univ.filter (fun d => tail d = v) := by simp [v]
  have hh : e ∈ univ.filter (fun d => head d = v) := by simp [v, ← hloop]
  set Ft := (univ.filter (fun d => tail d = v)).erase e
  set Fh := (univ.filter (fun d => head d = v)).erase e
  have hcard : Ft.card + Fh.card = 1 := by
    have h1 : Ft.card + 1 = (univ.filter (fun d => tail d = v)).card := card_erase_add_one ht
    have h2 : Fh.card + 1 = (univ.filter (fun d => head d = v)).card := card_erase_add_one hh
    have h3 := hcub v
    omega
  have hex : ∃ e' : E, e' ≠ e ∧
      ((tail e' = v ∧ head e' ≠ v) ∨ (head e' = v ∧ tail e' ≠ v)) ∧
      ∀ d : E, d ≠ e' → (tail d = v ∨ head d = v) → d = e := by
    by_cases hFt : Ft.card = 1
    · have hFh : Fh.card = 0 := by omega
      obtain ⟨e', he'⟩ := card_eq_one.mp hFt
      have hmem : e' ∈ Ft := he'.symm ▸ mem_singleton_self e'
      obtain ⟨hne, htv⟩ := mem_erase.mp hmem
      have htv' : tail e' = v := (mem_filter.mp htv).2
      have hhv' : head e' ≠ v := by
        intro hh'
        have : e' ∈ Fh := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hh'⟩⟩
        rw [card_eq_zero.mp hFh] at this
        exact notMem_empty _ this
      refine ⟨e', hne, Or.inl ⟨htv', hhv'⟩, fun d hd hinc => ?_⟩
      by_contra hde
      rcases hinc with hdt | hdh
      · have hdFt : d ∈ Ft := mem_erase.mpr ⟨hde, mem_filter.mpr ⟨mem_univ _, hdt⟩⟩
        rw [he', mem_singleton] at hdFt
        exact hd hdFt
      · have hdFh : d ∈ Fh := mem_erase.mpr ⟨hde, mem_filter.mpr ⟨mem_univ _, hdh⟩⟩
        rw [card_eq_zero.mp hFh] at hdFh
        exact notMem_empty _ hdFh
    · have hFh : Fh.card = 1 := by omega
      have hFt0 : Ft.card = 0 := by omega
      obtain ⟨e', he'⟩ := card_eq_one.mp hFh
      have hmem : e' ∈ Fh := he'.symm ▸ mem_singleton_self e'
      obtain ⟨hne, hhv⟩ := mem_erase.mp hmem
      have hhv' : head e' = v := (mem_filter.mp hhv).2
      have htv' : tail e' ≠ v := by
        intro ht'
        have : e' ∈ Ft := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, ht'⟩⟩
        rw [card_eq_zero.mp hFt0] at this
        exact notMem_empty _ this
      refine ⟨e', hne, Or.inr ⟨hhv', htv'⟩, fun d hd hinc => ?_⟩
      by_contra hde
      rcases hinc with hdt | hdh
      · have hdFt : d ∈ Ft := mem_erase.mpr ⟨hde, mem_filter.mpr ⟨mem_univ _, hdt⟩⟩
        rw [card_eq_zero.mp hFt0] at hdFt
        exact notMem_empty _ hdFt
      · have hdFh : d ∈ Fh := mem_erase.mpr ⟨hde, mem_filter.mpr ⟨mem_univ _, hdh⟩⟩
        rw [he', mem_singleton] at hdFh
        exact hd hdFh
  obtain ⟨e', _, hside, honly⟩ := hex
  have hinv : ∀ x y, AdjWithout tail head e' x y → (x = v ↔ y = v) := by
    intro x y ⟨d, hdne, hxy⟩
    constructor
    · intro hxv
      subst hxv
      rcases hxy with ⟨hdt, hdh⟩ | ⟨hdt, hdh⟩
      · have hde := honly d hdne (Or.inl hdt)
        rw [← hdh, hde, ← hloop]
      · have hde := honly d hdne (Or.inr hdh)
        rw [← hdt, hde]
    · intro hyv
      subst hyv
      rcases hxy with ⟨hdt, hdh⟩ | ⟨hdt, hdh⟩
      · have hde := honly d hdne (Or.inr hdh)
        rw [← hdt, hde]
      · have hde := honly d hdne (Or.inl hdt)
        rw [← hdh, hde, ← hloop]
  have heq := adjWithout_reflTransGen_const tail head e' (· = v) hinv (hbr e')
  rcases hside with ⟨ht', hh'⟩ | ⟨hh', ht'⟩
  · exact hh' (heq.mp ht')
  · exact ht' (heq.mpr hh')

end NoLoops

section BlowUp

private abbrev Half {V E : Type} (tail head : E → V) (v : V) :=
  { x : E × Bool // (if x.2 then head x.1 else tail x.1) = v }

private lemma card_half {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hcub : ∀ v, (univ.filter (fun e => tail e = v)).card +
      (univ.filter (fun e => head e = v)).card = 3) (v : V) :
    Fintype.card (Half tail head v) = 3 := by
  classical
  let eEquiv : { e : E // tail e = v } ⊕ { e : E // head e = v } ≃ Half tail head v :=
    { toFun := fun s => match s with
        | .inl ⟨e, h⟩ => ⟨(e, false), h⟩
        | .inr ⟨e, h⟩ => ⟨(e, true), h⟩
      invFun := fun ⟨⟨e, b⟩, h⟩ => match b, h with
        | false, h => .inl ⟨e, h⟩
        | true, h => .inr ⟨e, h⟩
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun ⟨⟨e, b⟩, h⟩ => by cases b <;> rfl }
  rw [← Fintype.card_congr eEquiv, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  exact hcub v

private def s₀ {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) : E ⊕ (V × Fin 3) → V × Fin 3
  | .inl e => (tail e, port (tail e) ⟨(e, false), rfl⟩)
  | .inr x => x

private def t₀ {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) : E ⊕ (V × Fin 3) → V × Fin 3
  | .inl e => (head e, port (head e) ⟨(e, true), rfl⟩)
  | .inr x => (x.1, x.2 + 1)

private def extEdge {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (x : V × Fin 3) : E :=
  ((port x.1).symm x.2).1.1

private def extOther {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (x : V × Fin 3) : V × Fin 3 :=
  if ((port x.1).symm x.2).1.2 then s₀ port (.inl (extEdge port x))
  else t₀ port (.inl (extEdge port x))

private lemma ext_endpoints {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (x : V × Fin 3) :
    (s₀ port (.inl (extEdge port x)) = x ∧ t₀ port (.inl (extEdge port x)) = extOther port x) ∨
    (s₀ port (.inl (extEdge port x)) = extOther port x ∧ t₀ port (.inl (extEdge port x)) = x) := by
  rcases x with ⟨v, i⟩
  set h := (port v).symm i with hh
  have happly : port v h = i := by simp [hh]
  have he : extEdge port (v, i) = h.1.1 := by simp [extEdge, ← hh]
  rcases h with ⟨⟨e, b⟩, hprop⟩
  cases b
  · left
    have hv : tail e = v := hprop
    refine ⟨?_, ?_⟩
    · rw [he]
      change (tail e, port (tail e) ⟨(e, false), rfl⟩) = (v, i)
      cases hv
      exact Prod.ext rfl happly
    · simp [extOther, extEdge, ← hh]
  · right
    have hv : head e = v := hprop
    refine ⟨?_, ?_⟩
    · simp [extOther, extEdge, ← hh]
    · rw [he]
      change (head e, port (head e) ⟨(e, true), rfl⟩) = (v, i)
      cases hv
      exact Prod.ext rfl happly

private lemma ext_edgeBetween {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (x : V × Fin 3) :
    EdgeBetween (s₀ port) (t₀ port) {x} {extOther port x} := by
  refine ⟨.inl (extEdge port x), ?_⟩
  rcases ext_endpoints port x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

private lemma extOther_fst_ne {V E : Type} {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (x : V × Fin 3) :
    (extOther port x).1 ≠ x.1 := by
  rcases x with ⟨v, i⟩
  set h := (port v).symm i with hh
  rcases h with ⟨⟨e, b⟩, hprop⟩
  cases b
  · have hv : tail e = v := hprop
    simp only [extOther, extEdge, ← hh, Bool.false_eq_true, ↓reduceIte, t₀]
    exact fun h' => hnoloop e (hv.trans h'.symm)
  · have hv : head e = v := hprop
    simp only [extOther, extEdge, ← hh, ↓reduceIte, s₀]
    exact fun h' => hnoloop e (h'.trans hv.symm)

private lemma inl_s₀_eq {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (e : E) (v : V) (i : Fin 3)
    (h : s₀ port (.inl e) = (v, i)) :
    ((port v).symm i).1 = (e, false) := by
  simp only [s₀, Prod.mk.injEq] at h
  rcases h with ⟨ht, hp⟩
  subst ht
  have : ⟨(e, false), rfl⟩ = (port (tail e)).symm i := by
    apply (port (tail e)).injective
    simpa using hp
  exact congrArg Subtype.val this.symm

private lemma inl_t₀_eq {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (e : E) (v : V) (i : Fin 3)
    (h : t₀ port (.inl e) = (v, i)) :
    ((port v).symm i).1 = (e, true) := by
  simp only [t₀, Prod.mk.injEq] at h
  rcases h with ⟨hh, hp⟩
  subst hh
  have : ⟨(e, true), rfl⟩ = (port (head e)).symm i := by
    apply (port (head e)).injective
    simpa using hp
  exact congrArg Subtype.val this.symm

private lemma nbr_cases {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (v : V) (i : Fin 3) (y : V × Fin 3)
    (h : EdgeBetween (s₀ port) (t₀ port) {(v, i)} {y}) :
    y = (v, i + 1) ∨ y = (v, i + 2) ∨ y = extOther port (v, i) := by
  obtain ⟨e, hst | hts⟩ := h
  · rcases hst with ⟨hs, ht⟩
    rw [Set.mem_singleton_iff] at hs ht
    cases e with
    | inl e =>
      right; right
      have hsym := inl_s₀_eq port e v i hs
      simp only [extOther, extEdge, hsym, Bool.false_eq_true, ↓reduceIte]
      exact ht.symm
    | inr z =>
      left
      simp only [s₀, t₀] at hs ht
      subst hs
      exact ht.symm
  · rcases hts with ⟨hs, ht⟩
    rw [Set.mem_singleton_iff] at hs ht
    cases e with
    | inl e =>
      right; right
      have hsym := inl_t₀_eq port e v i ht
      simp only [extOther, extEdge, hsym, ↓reduceIte]
      exact hs.symm
    | inr z =>
      right; left
      rcases z with ⟨u, j⟩
      simp only [s₀, t₀, Prod.mk.injEq] at hs ht
      rcases ht with ⟨rfl, hj⟩
      have hji : j = i + 2 := by
        revert hj
        fin_cases i <;> fin_cases j <;> decide
      exact hs.symm.trans (Prod.ext rfl hji)

private lemma blowup_loopless {V E : Type} {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3) :
    ∀ e, s₀ port e ≠ t₀ port e := by
  intro e h
  cases e with
  | inl e =>
    exact hnoloop e (congrArg Prod.fst h)
  | inr x =>
    rcases x with ⟨v, i⟩
    have hi : i = i + 1 := congrArg Prod.snd h
    revert hi
    fin_cases i <;> decide

private lemma blowup_simple {V E : Type} {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3) :
    ∀ e d, ((s₀ port e = s₀ port d ∧ t₀ port e = t₀ port d) ∨
      (s₀ port e = t₀ port d ∧ t₀ port e = s₀ port d)) → e = d := by
  intro e d h
  cases e with
  | inl e₁ =>
    cases d with
    | inl e₂ =>
      rcases h with ⟨hs, _⟩ | ⟨hs, _⟩
      · have h1 := inl_s₀_eq port e₁ (tail e₂) (port (tail e₂) ⟨(e₂, false), rfl⟩) hs
        have h2 : ((port (tail e₂)).symm (port (tail e₂) ⟨(e₂, false), rfl⟩)).1 = (e₂, false) := by
          simp
        rw [h2] at h1
        exact congrArg Sum.inl (congrArg Prod.fst h1).symm
      · have h1 := inl_s₀_eq port e₁ (head e₂) (port (head e₂) ⟨(e₂, true), rfl⟩) hs
        have h2 : ((port (head e₂)).symm (port (head e₂) ⟨(e₂, true), rfl⟩)).1 = (e₂, true) := by
          simp
        rw [h2] at h1
        have hb : true = false := congrArg Prod.snd h1
        exact absurd hb (by decide)
    | inr z =>
      rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · have h1 := congrArg Prod.fst hs
        have h2 := congrArg Prod.fst ht
        simp only [s₀, t₀] at h1 h2
        exact absurd (h1.trans h2.symm) (hnoloop e₁)
      · have h1 := congrArg Prod.fst hs
        have h2 := congrArg Prod.fst ht
        simp only [s₀, t₀] at h1 h2
        exact absurd (h1.trans h2.symm) (hnoloop e₁)
  | inr z₁ =>
    cases d with
    | inl e₂ =>
      rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · have h1 := congrArg Prod.fst hs
        have h2 := congrArg Prod.fst ht
        simp only [s₀, t₀] at h1 h2
        exact absurd (h1.symm.trans h2) (hnoloop e₂)
      · have h1 := congrArg Prod.fst hs
        have h2 := congrArg Prod.fst ht
        simp only [s₀, t₀] at h1 h2
        exact absurd (h2.symm.trans h1) (hnoloop e₂)
    | inr z₂ =>
      rcases h with ⟨hs, _⟩ | ⟨hs, ht⟩
      · exact congrArg Sum.inr hs
      · rcases z₁ with ⟨v₁, i₁⟩
        rcases z₂ with ⟨v₂, i₂⟩
        have h1 : i₁ = i₂ + 1 := congrArg Prod.snd hs
        have h2 : i₁ + 1 = i₂ := congrArg Prod.snd ht
        exfalso
        revert h1 h2
        fin_cases i₁ <;> fin_cases i₂ <;> decide

private lemma blowup_cubic {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {tail head : E → V} (port : ∀ v : V, Half tail head v ≃ Fin 3) :
    ∀ x : V × Fin 3,
      (univ.filter (fun e => s₀ port e = x)).card +
      (univ.filter (fun e => t₀ port e = x)).card = 3 := by
  intro ⟨v, i⟩
  have hsum : ∀ (p : E ⊕ (V × Fin 3) → Prop) [DecidablePred p],
      (univ.filter p).card =
        (univ.filter (fun e : E => p (.inl e))).card +
        (univ.filter (fun z : V × Fin 3 => p (.inr z))).card := by
    intro p _
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => match x, hx with
          | .inl e, h => .inl ⟨e, h⟩
          | .inr z, h => .inr ⟨z, h⟩
        invFun := fun y => match y with
          | .inl ⟨e, h⟩ => ⟨.inl e, h⟩
          | .inr ⟨z, h⟩ => ⟨.inr z, h⟩
        left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
        right_inv := fun y => by cases y <;> rfl }
  rw [hsum, hsum]
  have hinr_s : (univ.filter (fun z : V × Fin 3 => s₀ port (.inr z) = (v, i))).card = 1 := by
    have : univ.filter (fun z : V × Fin 3 => s₀ port (.inr z) = (v, i)) = {(v, i)} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [this, card_singleton]
  have hinr_t : (univ.filter (fun z : V × Fin 3 => t₀ port (.inr z) = (v, i))).card = 1 := by
    have : univ.filter (fun z : V × Fin 3 => t₀ port (.inr z) = (v, i)) = {(v, i + 2)} := by
      ext ⟨u, j⟩
      simp only [mem_filter, mem_univ, true_and, t₀, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hj⟩
        refine ⟨rfl, ?_⟩
        revert hj
        fin_cases i <;> fin_cases j <;> decide
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        fin_cases i <;> decide
    rw [this, card_singleton]
  have hinl : (univ.filter (fun e : E => s₀ port (.inl e) = (v, i))).card +
      (univ.filter (fun e : E => t₀ port (.inl e) = (v, i))).card = 1 := by
    set e₀ := extEdge port (v, i)
    rcases hside : ((port v).symm i).1.2 with _ | _
    · have hs_eq : univ.filter (fun e : E => s₀ port (.inl e) = (v, i)) = {e₀} := by
        ext e
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hs
          have h1 := inl_s₀_eq port e v i hs
          exact (congrArg Prod.fst h1).symm
        · rintro rfl
          rcases ext_endpoints port (v, i) with ⟨hs, _⟩ | ⟨_, ht⟩
          · exact hs
          · have h1 := inl_t₀_eq port e₀ v i ht
            have := congrArg Prod.snd h1
            simp [hside] at this
      have ht_eq : univ.filter (fun e : E => t₀ port (.inl e) = (v, i)) = ∅ := by
        ext e
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro ht
        have h1 := inl_t₀_eq port e v i ht
        have := congrArg Prod.snd h1
        simp [hside] at this
      rw [hs_eq, ht_eq, card_singleton, card_empty]
    · have hs_eq : univ.filter (fun e : E => s₀ port (.inl e) = (v, i)) = ∅ := by
        ext e
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hs
        have h1 := inl_s₀_eq port e v i hs
        have := congrArg Prod.snd h1
        simp [hside] at this
      have ht_eq : univ.filter (fun e : E => t₀ port (.inl e) = (v, i)) = {e₀} := by
        ext e
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro ht
          have h1 := inl_t₀_eq port e v i ht
          exact (congrArg Prod.fst h1).symm
        · rintro rfl
          rcases ext_endpoints port (v, i) with ⟨hs, _⟩ | ⟨_, ht⟩
          · have h1 := inl_s₀_eq port e₀ v i hs
            have := congrArg Prod.snd h1
            simp [hside] at this
          · exact ht
      rw [hs_eq, ht_eq, card_empty, card_singleton]
  omega

private lemma fibre_conn_avoid_inl {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3) (e : E) (v : V) (i j : Fin 3) :
    Relation.ReflTransGen (AdjWithout (s₀ port) (t₀ port) (.inl e)) (v, i) (v, j) := by
  have step1 : ∀ k : Fin 3,
      AdjWithout (s₀ port) (t₀ port) (.inl e) (v, k) (v, k + 1) := fun k =>
    ⟨.inr (v, k), by simp, Or.inl ⟨rfl, rfl⟩⟩
  have hcases : j = i ∨ j = i + 1 ∨ j = (i + 1) + 1 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hcases with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (step1 i)
  · exact (Relation.ReflTransGen.single (step1 i)).tail (step1 (i + 1))

private lemma blowup_bridgeless {V E : Type} {tail head : E → V}
    (hbr : Bridgeless tail head) (port : ∀ v : V, Half tail head v ≃ Fin 3) :
    Bridgeless (s₀ port) (t₀ port) := by
  intro e
  cases e with
  | inr x =>
    rcases x with ⟨v, k⟩
    have hne1 : (.inr (v, k + 2) : E ⊕ (V × Fin 3)) ≠ .inr (v, k) := by
      intro h
      have hk : k + 2 = k := congrArg Prod.snd (Sum.inr.inj h)
      revert hk; fin_cases k <;> decide
    have hne2 : (.inr (v, k + 1) : E ⊕ (V × Fin 3)) ≠ .inr (v, k) := by
      intro h
      have hk : k + 1 = k := congrArg Prod.snd (Sum.inr.inj h)
      revert hk; fin_cases k <;> decide
    have h1 : AdjWithout (s₀ port) (t₀ port) (.inr (v, k)) (v, k) (v, k + 2) := by
      refine ⟨.inr (v, k + 2), hne1, Or.inr ⟨rfl, ?_⟩⟩
      simp only [t₀, Prod.mk.injEq, true_and]
      fin_cases k <;> decide
    have h2 : AdjWithout (s₀ port) (t₀ port) (.inr (v, k)) (v, k + 2) (v, k + 1) := by
      refine ⟨.inr (v, k + 1), hne2, Or.inr ⟨rfl, ?_⟩⟩
      simp only [t₀, Prod.mk.injEq, true_and]
      fin_cases k <;> decide
    exact (Relation.ReflTransGen.single h1).tail h2
  | inl e =>
    have lift : ∀ {u w : V}, Relation.ReflTransGen (AdjWithout tail head e) u w →
        ∀ i j : Fin 3,
          Relation.ReflTransGen (AdjWithout (s₀ port) (t₀ port) (.inl e)) (u, i) (w, j) := by
      intro u w hwalk
      induction hwalk with
      | refl =>
        intro i j
        exact fibre_conn_avoid_inl port e u i j
      | tail _ hstep ih =>
        intro i j
        obtain ⟨e', hne, hxy⟩ := hstep
        rcases hxy with ⟨hxt, hyh⟩ | ⟨hyt, hxh⟩
        · have h1 := ih i (port (tail e') ⟨(e', false), rfl⟩)
          rw [← hxt] at h1
          have h2 : AdjWithout (s₀ port) (t₀ port) (.inl e)
              (tail e', port (tail e') ⟨(e', false), rfl⟩)
              (head e', port (head e') ⟨(e', true), rfl⟩) :=
            ⟨.inl e', by simpa using hne, Or.inl ⟨rfl, rfl⟩⟩
          have h3 := fibre_conn_avoid_inl port e (head e') (port (head e') ⟨(e', true), rfl⟩) j
          rw [← hyh]
          exact (h1.tail h2).trans h3
        · have h1 := ih i (port (head e') ⟨(e', true), rfl⟩)
          rw [← hxh] at h1
          have h2 : AdjWithout (s₀ port) (t₀ port) (.inl e)
              (head e', port (head e') ⟨(e', true), rfl⟩)
              (tail e', port (tail e') ⟨(e', false), rfl⟩) :=
            ⟨.inl e', by simpa using hne, Or.inr ⟨rfl, rfl⟩⟩
          have h3 := fibre_conn_avoid_inl port e (tail e') (port (tail e') ⟨(e', false), rfl⟩) j
          rw [← hyt]
          exact (h1.tail h2).trans h3
    exact lift (hbr e) _ _

end BlowUp

section PetersenMinor

private abbrev PetV := { s : Finset (Fin 5) // s.card = 2 }

private lemma petersen_adj_iff (p q : PetV) : petersen.Adj p q ↔ Disjoint p.1 q.1 := by
  simp only [petersen, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hpq
    subst hpq
    have hemp : p.1 = ∅ := Disjoint.eq_bot_of_self h
    have hcard := p.2
    rw [hemp, card_empty] at hcard
    omega

private instance : DecidableRel petersen.Adj :=
  fun p q => decidable_of_iff (Disjoint p.1 q.1) (petersen_adj_iff p q).symm

private lemma petersen_triangle_free (p q r : PetV)
    (hpq : petersen.Adj p q) (hqr : petersen.Adj q r) : ¬ petersen.Adj p r := by
  rw [petersen_adj_iff] at hpq hqr ⊢
  intro hpr
  have h1 : (p.1 ∪ q.1).card = 4 := by
    rw [card_union_of_disjoint hpq, p.2, q.2]
  have hdisj : Disjoint (p.1 ∪ q.1) r.1 := disjoint_union_left.mpr ⟨hpr, hqr⟩
  have h2 : ((p.1 ∪ q.1) ∪ r.1).card = 6 := by
    rw [card_union_of_disjoint hdisj, h1, r.2]
  have hle : ((p.1 ∪ q.1) ∪ r.1).card ≤ Fintype.card (Fin 5) := card_le_univ _
  rw [Fintype.card_fin] at hle
  omega

private lemma petersen_deg (p : PetV) :
    Fintype.card { q : PetV // petersen.Adj p q } = 3 := by
  let e : { q : PetV // petersen.Adj p q } ≃ { t : Finset (Fin 5) // t ∈ p.1ᶜ.powersetCard 2 } :=
    { toFun := fun ⟨q, hq⟩ => ⟨q.1, mem_powersetCard.mpr
        ⟨subset_compl_iff_disjoint_left.mpr ((petersen_adj_iff p q).mp hq), q.2⟩⟩
      invFun := fun ⟨t, ht⟩ =>
        ⟨⟨t, (mem_powersetCard.mp ht).2⟩,
          (petersen_adj_iff p ⟨t, (mem_powersetCard.mp ht).2⟩).mpr
            (subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp ht).1)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_compl, Fintype.card_fin, p.2]
  decide

private structure IsPetMinor {V E : Type} (tail head : E → V) (B : PetV → Set V) : Prop where
  nonempty : ∀ p, (B p).Nonempty
  disjoint : ∀ p q, p ≠ q → Disjoint (B p) (B q)
  conn : ∀ p, InducesConnected tail head (B p)
  adj : ∀ p q, petersen.Adj p q → EdgeBetween tail head (B p) (B q)

private def fibre {V : Type} (v : V) : Set (V × Fin 3) := { x | x.1 = v }

private def Clean {V : Type} (B : PetV → Set (V × Fin 3)) (v : V) : Prop :=
  ∀ p q, (B p ∩ fibre v).Nonempty → (B q ∩ fibre v).Nonempty → p = q

private lemma edgeBetween_symm {V E : Type} {tail head : E → V} {A B : Set V}
    (h : EdgeBetween tail head A B) : EdgeBetween tail head B A := by
  obtain ⟨e, h1 | h2⟩ := h
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

private lemma ext_mem_of_singleton_inter {V E : Type} {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {A : Set (V × Fin 3)} (hconn : InducesConnected (s₀ port) (t₀ port) A)
    {v : V} {i : Fin 3} (hinter : A ∩ fibre v = {(v, i)})
    (hrest : (A \ {(v, i)}).Nonempty) :
    extOther port (v, i) ∈ A \ fibre v := by
  have hmem : (v, i) ∈ A := by
    have : (v, i) ∈ A ∩ fibre v := by rw [hinter]; exact Set.mem_singleton _
    exact this.1
  obtain ⟨z, hzA, hzne⟩ := hrest
  have hstep_gen : ∀ a, Relation.ReflTransGen
      (fun x y => x ∈ A ∧ y ∈ A ∧ EdgeBetween (s₀ port) (t₀ port) {x} {y}) a z →
      a = (v, i) →
      ∃ y, y ∈ A ∧ y ≠ (v, i) ∧ EdgeBetween (s₀ port) (t₀ port) {(v, i)} {y} := by
    intro a hwalk
    induction hwalk using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro ha
      exact absurd (Set.mem_singleton_iff.mpr ha) hzne
    | @head a b hstep _ ih =>
      intro ha
      subst ha
      by_cases hb : b = (v, i)
      · exact ih hb
      · exact ⟨b, hstep.2.1, hb, hstep.2.2⟩
  obtain ⟨y, hyA, hyne, hyadj⟩ := hstep_gen (v, i) (hconn (v, i) hmem z hzA) rfl
  have hy_cases := nbr_cases port v i y hyadj
  have hy_ext : y = extOther port (v, i) := by
    rcases hy_cases with rfl | rfl | h
    · have : (v, i + 1) ∈ A ∩ fibre v := ⟨hyA, rfl⟩
      rw [hinter, Set.mem_singleton_iff] at this
      exact absurd this hyne
    · have : (v, i + 2) ∈ A ∩ fibre v := ⟨hyA, rfl⟩
      rw [hinter, Set.mem_singleton_iff] at this
      exact absurd this hyne
    · exact h
  subst hy_ext
  exact ⟨hyA, extOther_fst_ne hnoloop port (v, i)⟩

private lemma inducesConnected_erase_leaf {V E : Type} {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {A : Set (V × Fin 3)} (hconn : InducesConnected (s₀ port) (t₀ port) A)
    {v : V} {i : Fin 3} (hinter : A ∩ fibre v = {(v, i)})
    (hrest : (A \ {(v, i)}).Nonempty) :
    InducesConnected (s₀ port) (t₀ port) (A \ fibre v) := by
  classical
  have hw := ext_mem_of_singleton_inter hnoloop port hconn hinter hrest
  set w := extOther port (v, i)
  let f : V × Fin 3 → V × Fin 3 := fun x => if x = (v, i) then w else x
  have hf_mem : ∀ x ∈ A, f x ∈ A \ fibre v := by
    intro x hx
    by_cases hxi : x = (v, i)
    · simpa [f, hxi] using hw
    · simp only [f, hxi, ↓reduceIte]
      refine ⟨hx, fun hxv => hxi ?_⟩
      have : x ∈ A ∩ fibre v := ⟨hx, hxv⟩
      rwa [hinter, Set.mem_singleton_iff] at this
  let R : V × Fin 3 → V × Fin 3 → Prop := fun a b =>
    a ∈ A \ fibre v ∧ b ∈ A \ fibre v ∧ EdgeBetween (s₀ port) (t₀ port) {a} {b}
  have hstep_map : ∀ {x y : V × Fin 3},
      x ∈ A ∧ y ∈ A ∧ EdgeBetween (s₀ port) (t₀ port) {x} {y} →
      Relation.ReflTransGen R (f x) (f y) := by
    intro x y ⟨hx, hy, hadj⟩
    by_cases hxi : x = (v, i)
    · subst hxi
      by_cases hyi : y = (v, i)
      · subst hyi; exact Relation.ReflTransGen.refl
      · have hyw : y = w := by
          rcases nbr_cases port v i y hadj with rfl | rfl | h
          · have : (v, i + 1) ∈ A ∩ fibre v := ⟨hy, rfl⟩
            rw [hinter, Set.mem_singleton_iff] at this; exact absurd this hyi
          · have : (v, i + 2) ∈ A ∩ fibre v := ⟨hy, rfl⟩
            rw [hinter, Set.mem_singleton_iff] at this; exact absurd this hyi
          · exact h
        simp only [f, ↓reduceIte, hyw, ite_self]
        exact Relation.ReflTransGen.refl
    · by_cases hyi : y = (v, i)
      · subst hyi
        have hxw : x = w := by
          rcases nbr_cases port v i x (edgeBetween_symm hadj) with rfl | rfl | h
          · have : (v, i + 1) ∈ A ∩ fibre v := ⟨hx, rfl⟩
            rw [hinter, Set.mem_singleton_iff] at this; exact absurd this hxi
          · have : (v, i + 2) ∈ A ∩ fibre v := ⟨hx, rfl⟩
            rw [hinter, Set.mem_singleton_iff] at this; exact absurd this hxi
          · exact h
        simp only [f, ↓reduceIte, hxw, ite_self]
        exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨hf_mem x hx, hf_mem y hy, ?_⟩
        simpa [f, hxi, hyi] using hadj
  have hwalk_map : ∀ {a b : V × Fin 3},
      Relation.ReflTransGen
        (fun x y => x ∈ A ∧ y ∈ A ∧ EdgeBetween (s₀ port) (t₀ port) {x} {y}) a b →
      Relation.ReflTransGen R (f a) (f b) := by
    intro a b hwalk
    induction hwalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.trans (hstep_map hstep)
  intro a ha b hb
  have ha_ne : a ≠ (v, i) := fun h => ha.2 (h ▸ rfl)
  have hb_ne : b ≠ (v, i) := fun h => hb.2 (h ▸ rfl)
  simpa only [f, ha_ne, hb_ne, ↓reduceIte] using hwalk_map (hconn a ha.1 b hb.1)

private lemma inducesConnected_union_fibre {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {A : Set (V × Fin 3)} (hconn : InducesConnected (s₀ port) (t₀ port) A)
    {v : V} (hmeet : (A ∩ fibre v).Nonempty) :
    InducesConnected (s₀ port) (t₀ port) (A ∪ fibre v) := by
  obtain ⟨⟨u, k⟩, hukA, hukv⟩ := hmeet
  change u = v at hukv
  subst hukv
  let R : V × Fin 3 → V × Fin 3 → Prop := fun x y =>
    x ∈ A ∪ fibre u ∧ y ∈ A ∪ fibre u ∧ EdgeBetween (s₀ port) (t₀ port) {x} {y}
  have hlift : ∀ {a b : V × Fin 3},
      Relation.ReflTransGen
        (fun x y => x ∈ A ∧ y ∈ A ∧ EdgeBetween (s₀ port) (t₀ port) {x} {y}) a b →
      Relation.ReflTransGen R a b := by
    intro a b hwalk
    induction hwalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact ih.tail ⟨Or.inl hst.1, Or.inl hst.2.1, hst.2.2⟩
  have hfib : ∀ i j : Fin 3, Relation.ReflTransGen R (u, i) (u, j) := by
    intro i j
    have step1 : ∀ r : Fin 3, R (u, r) (u, r + 1) :=
      fun r => ⟨Or.inr rfl, Or.inr rfl, ⟨.inr (u, r), Or.inl ⟨rfl, rfl⟩⟩⟩
    have hcases : j = i ∨ j = i + 1 ∨ j = (i + 1) + 1 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (step1 i)
    · exact (Relation.ReflTransGen.single (step1 i)).tail (step1 (i + 1))
  have hreach_to : ∀ x ∈ A ∪ fibre u, Relation.ReflTransGen R x (u, k) := by
    rintro x (hxA | hxf)
    · exact hlift (hconn x hxA (u, k) hukA)
    · rcases x with ⟨w, i⟩
      change w = u at hxf
      subst hxf
      exact hfib i k
  have hreach_from : ∀ x ∈ A ∪ fibre u, Relation.ReflTransGen R (u, k) x := by
    rintro x (hxA | hxf)
    · exact hlift (hconn (u, k) hukA x hxA)
    · rcases x with ⟨w, i⟩
      change w = u at hxf
      subst hxf
      exact hfib k i
  intro a ha b hb
  exact (hreach_to a ha).trans (hreach_from b hb)

private lemma singleton_in_fibre_adj {V E : Type} {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {B : PetV → Set (V × Fin 3)} (hB : IsPetMinor (s₀ port) (t₀ port) B)
    {p : PetV} {v : V} {i : Fin 3} (hBp : B p = {(v, i)}) :
    ∃ q₁ q₂ : PetV, q₁ ≠ q₂ ∧ petersen.Adj p q₁ ∧ petersen.Adj p q₂ ∧
      (v, i + 1) ∈ B q₁ ∧ (v, i + 2) ∈ B q₂ := by
  classical
  set S : Finset (V × Fin 3) := {(v, i + 1), (v, i + 2), extOther port (v, i)}
  have hpick : ∀ q : { q : PetV // petersen.Adj p q },
      ∃ y : S, y.1 ∈ B q.1 := by
    intro ⟨q, hq⟩
    obtain ⟨e, hst | hts⟩ := hB.adj p q hq
    · rcases hst with ⟨hs, ht⟩
      rw [hBp, Set.mem_singleton_iff] at hs
      have hadj : EdgeBetween (s₀ port) (t₀ port) {(v, i)} {t₀ port e} :=
        ⟨e, Or.inl ⟨hs, rfl⟩⟩
      have hmem : t₀ port e ∈ S := by
        simp only [S, mem_insert, mem_singleton]
        exact nbr_cases port v i (t₀ port e) hadj
      exact ⟨⟨t₀ port e, hmem⟩, ht⟩
    · rcases hts with ⟨hs, ht⟩
      rw [hBp, Set.mem_singleton_iff] at ht
      have hadj : EdgeBetween (s₀ port) (t₀ port) {(v, i)} {s₀ port e} :=
        ⟨e, Or.inr ⟨rfl, ht⟩⟩
      have hmem : s₀ port e ∈ S := by
        simp only [S, mem_insert, mem_singleton]
        exact nbr_cases port v i (s₀ port e) hadj
      exact ⟨⟨s₀ port e, hmem⟩, hs⟩
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro q₁ q₂ hfeq
    by_contra hne
    have hqne : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
    have hm1 : (f q₁).1 ∈ B q₁.1 := hf q₁
    have hm2 : (f q₁).1 ∈ B q₂.1 := hfeq ▸ hf q₂
    exact Set.disjoint_left.mp (hB.disjoint q₁.1 q₂.1 hqne) hm1 hm2
  have hcardS : Fintype.card S = 3 := by
    rw [Fintype.card_coe]
    have h12 : (v, i + 1) ≠ (v, i + 2) := by
      intro h
      have hi : i + 1 = i + 2 := congrArg Prod.snd h
      revert hi; fin_cases i <;> decide
    have h13 : (v, i + 1) ≠ extOther port (v, i) := by
      intro h
      have hfst : (extOther port (v, i)).1 = v := congrArg Prod.fst h.symm
      exact extOther_fst_ne hnoloop port (v, i) hfst
    have h23 : (v, i + 2) ≠ extOther port (v, i) := by
      intro h
      have hfst : (extOther port (v, i)).1 = v := congrArg Prod.fst h.symm
      exact extOther_fst_ne hnoloop port (v, i) hfst
    rw [card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
      card_singleton]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [petersen_deg p, hcardS]⟩).2
  have hm1 : (v, i + 1) ∈ S := by simp [S]
  have hm2 : (v, i + 2) ∈ S := by simp [S]
  obtain ⟨⟨q₁, hq₁⟩, hf₁⟩ := hsurj ⟨(v, i + 1), hm1⟩
  obtain ⟨⟨q₂, hq₂⟩, hf₂⟩ := hsurj ⟨(v, i + 2), hm2⟩
  refine ⟨q₁, q₂, ?_, hq₁, hq₂, ?_, ?_⟩
  · intro heq
    subst heq
    have : (⟨(v, i + 1), hm1⟩ : S) = ⟨(v, i + 2), hm2⟩ := hf₁.symm.trans hf₂
    have hi : i + 1 = i + 2 := congrArg (fun x : S => x.1.2) this
    revert hi; fin_cases i <;> decide
  · have := hf ⟨q₁, hq₁⟩
    rwa [hf₁] at this
  · have := hf ⟨q₂, hq₂⟩
    rwa [hf₂] at this

private lemma exists_dominant_in_fibre {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {B : PetV → Set (V × Fin 3)} (hB : IsPetMinor (s₀ port) (t₀ port) B)
    (v : V) (hnc : ¬ Clean B v) :
    ∃ p₀ : PetV,
      (B p₀ ∩ fibre v).Nonempty ∧
      (∀ p, p ≠ p₀ → (B p ∩ fibre v).Subsingleton) ∧
      (∀ p₁ p₂, p₁ ≠ p₀ → p₂ ≠ p₀ → p₁ ≠ p₂ →
        (B p₁ ∩ fibre v).Nonempty → (B p₂ ∩ fibre v).Nonempty → ¬ petersen.Adj p₁ p₂) := by
  classical
  have huniq : ∀ (i : Fin 3) (p q : PetV), (v, i) ∈ B p → (v, i) ∈ B q → p = q := by
    intro i p q hp hq
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint p q hne) hp hq
  by_cases h3 : ∃ p0 p1 p2 : PetV,
      (v, (0 : Fin 3)) ∈ B p0 ∧ (v, (1 : Fin 3)) ∈ B p1 ∧ (v, (2 : Fin 3)) ∈ B p2 ∧
      p0 ≠ p1 ∧ p1 ≠ p2 ∧ p0 ≠ p2
  · obtain ⟨p0, p1, p2, h0, h1, h2, h01, h12, h02⟩ := h3
    have hcover : ∀ (p : PetV) (x : V × Fin 3), x ∈ B p ∩ fibre v →
        (p = p0 ∧ x = (v, 0)) ∨ (p = p1 ∧ x = (v, 1)) ∨ (p = p2 ∧ x = (v, 2)) := by
      intro p ⟨u, i⟩ ⟨hxp, hxv⟩
      change u = v at hxv
      subst hxv
      fin_cases i
      · exact Or.inl ⟨huniq 0 p p0 hxp h0, rfl⟩
      · exact Or.inr (Or.inl ⟨huniq 1 p p1 hxp h1, rfl⟩)
      · exact Or.inr (Or.inr ⟨huniq 2 p p2 hxp h2, rfl⟩)
    have hsub : ∀ p : PetV, (B p ∩ fibre v).Subsingleton := by
      intro p x hx y hy
      rcases hcover p x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcover p y hy with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      all_goals first | rfl | exact absurd hp h01 | exact absurd hp.symm h01 |
        exact absurd hp h12 | exact absurd hp.symm h12 |
        exact absurd hp h02 | exact absurd hp.symm h02
    by_cases ha01 : petersen.Adj p0 p1
    · by_cases ha12 : petersen.Adj p1 p2
      · have hna02 : ¬ petersen.Adj p0 p2 := petersen_triangle_free p0 p1 p2 ha01 ha12
        refine ⟨p1, ⟨(v, 1), h1, rfl⟩, fun p _ => hsub p, fun q1 q2 hq1 hq2 hq12 hm1 hm2 => ?_⟩
        obtain ⟨x1, hx1⟩ := hm1
        obtain ⟨x2, hx2⟩ := hm2
        rcases hcover q1 x1 hx1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases hcover q2 x2 hx2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl hq12
        · exact absurd rfl hq2
        · exact hna02
        · exact absurd rfl hq1
        · exact absurd rfl hq1
        · exact absurd rfl hq1
        · exact fun h => hna02 h.symm
        · exact absurd rfl hq2
        · exact absurd rfl hq12
      · refine ⟨p0, ⟨(v, 0), h0, rfl⟩, fun p _ => hsub p, fun q1 q2 hq1 hq2 hq12 hm1 hm2 => ?_⟩
        obtain ⟨x1, hx1⟩ := hm1
        obtain ⟨x2, hx2⟩ := hm2
        rcases hcover q1 x1 hx1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases hcover q2 x2 hx2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl hq1
        · exact absurd rfl hq1
        · exact absurd rfl hq1
        · exact absurd rfl hq2
        · exact absurd rfl hq12
        · exact ha12
        · exact absurd rfl hq2
        · exact fun h => ha12 h.symm
        · exact absurd rfl hq12
    · refine ⟨p2, ⟨(v, 2), h2, rfl⟩, fun p _ => hsub p, fun q1 q2 hq1 hq2 hq12 hm1 hm2 => ?_⟩
      obtain ⟨x1, hx1⟩ := hm1
      obtain ⟨x2, hx2⟩ := hm2
      rcases hcover q1 x1 hx1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases hcover q2 x2 hx2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl hq12
      · exact ha01
      · exact absurd rfl hq2
      · exact fun h => ha01 h.symm
      · exact absurd rfl hq12
      · exact absurd rfl hq2
      · exact absurd rfl hq1
      · exact absurd rfl hq1
      · exact absurd rfl hq1
  · simp only [Clean, not_forall] at hnc
    obtain ⟨pa, pb, hma, hmb, hpab⟩ := hnc
    have hno3 : ∀ p : PetV, (B p ∩ fibre v).Nonempty → p = pa ∨ p = pb := by
      intro p hmp
      by_contra hneither
      push Not at hneither
      obtain ⟨⟨ua, ia⟩, haB, hav⟩ := hma
      obtain ⟨⟨ub, ib⟩, hbB, hbv⟩ := hmb
      obtain ⟨⟨uc, ic⟩, hcB, hcv⟩ := hmp
      change ua = v at hav; subst ua
      change ub = v at hbv; subst ub
      change uc = v at hcv; subst uc
      have hab : ia ≠ ib := fun h => hpab (huniq ia pa pb haB (h ▸ hbB))
      have hac : ia ≠ ic := fun h => hneither.1.symm (huniq ia pa p haB (h ▸ hcB))
      have hbc : ib ≠ ic := fun h => hneither.2.symm (huniq ib pb p hbB (h ▸ hcB))
      have hcov3 : ∀ k : Fin 3, k = ia ∨ k = ib ∨ k = ic := by
        intro k
        have h3c : ({ia, ib, ic} : Finset (Fin 3)).card = Fintype.card (Fin 3) := by
          rw [card_insert_of_notMem (by simp [hab, hac]),
            card_insert_of_notMem (by simp [hbc]), card_singleton, Fintype.card_fin]
        have huniv : ({ia, ib, ic} : Finset (Fin 3)) = univ := eq_univ_of_card _ h3c
        have hk : k ∈ ({ia, ib, ic} : Finset (Fin 3)) := huniv ▸ mem_univ k
        simpa [mem_insert, mem_singleton] using hk
      let f : Fin 3 → PetV := fun k => if k = ia then pa else if k = ib then pb else p
      have hf_mem : ∀ k : Fin 3, (v, k) ∈ B (f k) := by
        intro k
        rcases hcov3 k with rfl | rfl | rfl
        · simpa [f] using haB
        · simpa [f, hab.symm] using hbB
        · simpa [f, hac.symm, hbc.symm] using hcB
      have hf_inj : Function.Injective f := by
        intro k₁ k₂ hfk
        rcases hcov3 k₁ with rfl | rfl | rfl <;> rcases hcov3 k₂ with rfl | rfl | rfl
        all_goals simp only [f, ↓reduceIte, hab.symm, hac.symm, hbc.symm] at hfk
        all_goals first | rfl | exact absurd hfk hpab | exact absurd hfk.symm hpab |
          exact absurd hfk hneither.1.symm | exact absurd hfk.symm hneither.1.symm |
          exact absurd hfk hneither.2.symm | exact absurd hfk.symm hneither.2.symm
      exact h3 ⟨f 0, f 1, f 2, hf_mem 0, hf_mem 1, hf_mem 2,
        fun h => absurd (hf_inj h) (by decide),
        fun h => absurd (hf_inj h) (by decide),
        fun h => absurd (hf_inj h) (by decide)⟩
    have hatmost : (B pa ∩ fibre v).Subsingleton ∨ (B pb ∩ fibre v).Subsingleton := by
      by_contra hboth
      rw [not_or] at hboth
      obtain ⟨⟨u1, i1⟩, ⟨h1B, h1v⟩, ⟨u2, i2⟩, ⟨h2B, h2v⟩, h12⟩ :=
        Set.not_subsingleton_iff.mp hboth.1
      obtain ⟨⟨u3, i3⟩, ⟨h3B, h3v⟩, ⟨u4, i4⟩, ⟨h4B, h4v⟩, h34⟩ :=
        Set.not_subsingleton_iff.mp hboth.2
      change u1 = v at h1v; subst u1
      change u2 = v at h2v; subst u2
      change u3 = v at h3v; subst u3
      change u4 = v at h4v; subst u4
      have hi12 : i1 ≠ i2 := fun h => h12 (by rw [h])
      have hi34 : i3 ≠ i4 := fun h => h34 (by rw [h])
      have hi13 : i1 ≠ i3 := fun h => hpab (huniq i1 pa pb h1B (h ▸ h3B))
      have hi14 : i1 ≠ i4 := fun h => hpab (huniq i1 pa pb h1B (h ▸ h4B))
      have hi23 : i2 ≠ i3 := fun h => hpab (huniq i2 pa pb h2B (h ▸ h3B))
      have hi24 : i2 ≠ i4 := fun h => hpab (huniq i2 pa pb h2B (h ▸ h4B))
      have h4 : ({i1, i2, i3, i4} : Finset (Fin 3)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hi12, hi13, hi14]),
          card_insert_of_notMem (by simp [hi23, hi24]),
          card_insert_of_notMem (by simp [hi34]), card_singleton]
      have hle : ({i1, i2, i3, i4} : Finset (Fin 3)).card ≤ Fintype.card (Fin 3) := card_le_univ _
      rw [h4, Fintype.card_fin] at hle
      omega
    rcases hatmost with hsuba | hsubb
    · refine ⟨pb, hmb, fun p hp => ?_, fun q1 q2 hq1 hq2 hq12 hm1 hm2 => ?_⟩
      · by_cases hpa : p = pa
        · exact hpa ▸ hsuba
        · intro x hx
          rcases hno3 p ⟨x, hx⟩ with rfl | rfl
          · exact absurd rfl hpa
          · exact absurd rfl hp
      · rcases hno3 q1 hm1 with rfl | rfl
        · rcases hno3 q2 hm2 with rfl | rfl
          · exact absurd rfl hq12
          · exact absurd rfl hq2
        · exact absurd rfl hq1
    · refine ⟨pa, hma, fun p hp => ?_, fun q1 q2 hq1 hq2 hq12 hm1 hm2 => ?_⟩
      · by_cases hpb : p = pb
        · exact hpb ▸ hsubb
        · intro x hx
          rcases hno3 p ⟨x, hx⟩ with rfl | rfl
          · exact absurd rfl hp
          · exact absurd rfl hpb
      · rcases hno3 q1 hm1 with rfl | rfl
        · exact absurd rfl hq1
        · rcases hno3 q2 hm2 with rfl | rfl
          · exact absurd rfl hq2
          · exact absurd rfl hq12

private lemma clean_one_fibre {V E : Type} {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {B : PetV → Set (V × Fin 3)} (hB : IsPetMinor (s₀ port) (t₀ port) B)
    (v : V) (hnc : ¬ Clean B v) :
    ∃ B₁ : PetV → Set (V × Fin 3),
      IsPetMinor (s₀ port) (t₀ port) B₁ ∧
      Clean B₁ v ∧
      ∀ u, u ≠ v → Clean B u → Clean B₁ u := by
  classical
  obtain ⟨p₀, hmeet₀, hsub, hnonadj⟩ := exists_dominant_in_fibre port hB v hnc
  have hinter_eq : ∀ {p : PetV} {i : Fin 3}, p ≠ p₀ → (v, i) ∈ B p →
      B p ∩ fibre v = {(v, i)} := by
    intro p i hp hmem
    ext x
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hx => hsub p hp hx ⟨hmem, rfl⟩, fun hx => hx ▸ ⟨hmem, rfl⟩⟩
  have hrest_nonempty : ∀ {p : PetV} {i : Fin 3}, p ≠ p₀ → (v, i) ∈ B p →
      (B p \ {(v, i)}).Nonempty := by
    intro p i hp hmem
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hBp : B p = {(v, i)} := Set.Subset.antisymm hemp (Set.singleton_subset_iff.mpr hmem)
    obtain ⟨q₁, q₂, hq12, hadj1, hadj2, hm1, hm2⟩ := singleton_in_fibre_adj hnoloop port hB hBp
    by_cases hq1 : q₁ = p₀
    · have hq2 : q₂ ≠ p₀ := fun h => hq12 (hq1.trans h.symm)
      have hpq2 : p ≠ q₂ := hadj2.ne
      exact hnonadj p q₂ hp hq2 hpq2 ⟨(v, i), hmem, rfl⟩ ⟨(v, i + 2), hm2, rfl⟩ hadj2
    · have hpq1 : p ≠ q₁ := hadj1.ne
      exact hnonadj p q₁ hp hq1 hpq1 ⟨(v, i), hmem, rfl⟩ ⟨(v, i + 1), hm1, rfl⟩ hadj1
  have hext_mem : ∀ {p : PetV} {i : Fin 3}, p ≠ p₀ → (v, i) ∈ B p →
      extOther port (v, i) ∈ B p \ fibre v := by
    intro p i hp hmem
    exact ext_mem_of_singleton_inter hnoloop port (hB.conn p) (hinter_eq hp hmem)
      (hrest_nonempty hp hmem)
  let B₁ : PetV → Set (V × Fin 3) := fun p => if p = p₀ then B p ∪ fibre v else B p \ fibre v
  refine ⟨B₁, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p
      by_cases hp : p = p₀
      · subst hp
        obtain ⟨x, hx⟩ := hB.nonempty p
        exact ⟨x, by simp [B₁, hx]⟩
      · simp only [B₁, hp, ↓reduceIte]
        by_cases hm : (B p ∩ fibre v).Nonempty
        · obtain ⟨⟨u, i⟩, hmem, huv⟩ := hm
          change u = v at huv; subst huv
          exact ⟨extOther port (u, i), hext_mem hp hmem⟩
        · obtain ⟨x, hx⟩ := hB.nonempty p
          refine ⟨x, hx, fun hxv => hm ⟨x, hx, hxv⟩⟩
    · intro p q hpq
      by_cases hp : p = p₀
      · subst hp
        have hq : q ≠ p := hpq.symm
        simp only [B₁, ↓reduceIte, hq]
        rw [Set.disjoint_left]
        rintro x (hxp | hxv) ⟨hxq, hxn⟩
        · exact Set.disjoint_left.mp (hB.disjoint p q hpq) hxp hxq
        · exact hxn hxv
      · by_cases hq : q = p₀
        · subst hq
          simp only [B₁, hp, ↓reduceIte]
          rw [Set.disjoint_left]
          rintro x ⟨hxp, hxn⟩ (hxq | hxv)
          · exact Set.disjoint_left.mp (hB.disjoint p q hpq) hxp hxq
          · exact hxn hxv
        · simp only [B₁, hp, hq, ↓reduceIte]
          exact (hB.disjoint p q hpq).mono Set.sdiff_subset Set.sdiff_subset
    · intro p
      by_cases hp : p = p₀
      · subst hp
        simpa [B₁] using inducesConnected_union_fibre port (hB.conn p) hmeet₀
      · simp only [B₁, hp, ↓reduceIte]
        by_cases hm : (B p ∩ fibre v).Nonempty
        · obtain ⟨⟨u, i⟩, hmem, huv⟩ := hm
          change u = v at huv; subst huv
          exact inducesConnected_erase_leaf hnoloop port (hB.conn p) (hinter_eq hp hmem)
            (hrest_nonempty hp hmem)
        · have heq : B p \ fibre v = B p := by
            ext x
            exact ⟨fun h => h.1, fun hx => ⟨hx, fun hxv => hm ⟨x, hx, hxv⟩⟩⟩
          rw [heq]
          exact hB.conn p
    · intro p q hpq
      have hne : p ≠ q := hpq.ne
      by_cases hp : p = p₀
      · subst hp
        have hq : q ≠ p := hne.symm
        simp only [B₁, ↓reduceIte, hq]
        by_cases hm : (B q ∩ fibre v).Nonempty
        · obtain ⟨⟨u, i⟩, hmem, huv⟩ := hm
          change u = v at huv; subst huv
          obtain ⟨e, hst | hts⟩ := ext_edgeBetween port (u, i)
          · exact ⟨e, Or.inl ⟨Or.inr (hst.1 ▸ rfl), hst.2 ▸ hext_mem hq hmem⟩⟩
          · exact ⟨e, Or.inr ⟨hts.1 ▸ hext_mem hq hmem, Or.inr (hts.2 ▸ rfl)⟩⟩
        · obtain ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := hB.adj p q hpq
          · exact ⟨e, Or.inl ⟨Or.inl hs, ht, fun hxv => hm ⟨t₀ port e, ht, hxv⟩⟩⟩
          · exact ⟨e, Or.inr ⟨⟨hs, fun hxv => hm ⟨s₀ port e, hs, hxv⟩⟩, Or.inl ht⟩⟩
      · by_cases hq : q = p₀
        · subst hq
          simp only [B₁, hp, ↓reduceIte]
          by_cases hm : (B p ∩ fibre v).Nonempty
          · obtain ⟨⟨u, i⟩, hmem, huv⟩ := hm
            change u = v at huv; subst huv
            obtain ⟨e, hst | hts⟩ := ext_edgeBetween port (u, i)
            · exact ⟨e, Or.inr ⟨Or.inr (hst.1 ▸ rfl), hst.2 ▸ hext_mem hp hmem⟩⟩
            · exact ⟨e, Or.inl ⟨hts.1 ▸ hext_mem hp hmem, Or.inr (hts.2 ▸ rfl)⟩⟩
          · obtain ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := hB.adj p q hpq
            · exact ⟨e, Or.inl ⟨⟨hs, fun hxv => hm ⟨s₀ port e, hs, hxv⟩⟩, Or.inl ht⟩⟩
            · exact ⟨e, Or.inr ⟨Or.inl hs, ht, fun hxv => hm ⟨t₀ port e, ht, hxv⟩⟩⟩
        · simp only [B₁, hp, hq, ↓reduceIte]
          have hno_fib : ∀ {a b : PetV} {x y : V × Fin 3},
              a ≠ p₀ → b ≠ p₀ → petersen.Adj a b →
              x ∈ B a → y ∈ B b → EdgeBetween (s₀ port) (t₀ port) {x} {y} → x ∉ fibre v := by
            intro a b x y ha hb hab hxa hyb hxy hxf
            rcases x with ⟨u, i⟩
            change u = v at hxf; subst hxf
            have hy_in_fib : y ∈ fibre u := by
              rcases nbr_cases port u i y hxy with rfl | rfl | hyw
              · exact rfl
              · exact rfl
              · exfalso
                have hwA : extOther port (u, i) ∈ B a := (hext_mem ha hxa).1
                exact Set.disjoint_left.mp (hB.disjoint a b hab.ne) hwA (hyw ▸ hyb)
            exact hnonadj a b ha hb hab.ne ⟨(u, i), hxa, rfl⟩ ⟨y, hyb, hy_in_fib⟩ hab
          obtain ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := hB.adj p q hpq
          · have hs_nf := hno_fib hp hq hpq hs ht ⟨e, Or.inl ⟨rfl, rfl⟩⟩
            have ht_nf := hno_fib hq hp hpq.symm ht hs ⟨e, Or.inr ⟨rfl, rfl⟩⟩
            exact ⟨e, Or.inl ⟨⟨hs, hs_nf⟩, ⟨ht, ht_nf⟩⟩⟩
          · have hs_nf := hno_fib hq hp hpq.symm hs ht ⟨e, Or.inl ⟨rfl, rfl⟩⟩
            have ht_nf := hno_fib hp hq hpq ht hs ⟨e, Or.inr ⟨rfl, rfl⟩⟩
            exact ⟨e, Or.inr ⟨⟨hs, hs_nf⟩, ⟨ht, ht_nf⟩⟩⟩
  · intro p q ⟨x, hx1, hxv⟩ ⟨y, hy1, hyv⟩
    have hp : p = p₀ := by
      by_contra hne
      simp only [B₁, hne, ↓reduceIte] at hx1
      exact hx1.2 hxv
    have hq : q = p₀ := by
      by_contra hne
      simp only [B₁, hne, ↓reduceIte] at hy1
      exact hy1.2 hyv
    exact hp.trans hq.symm
  · intro u huv hcu p q ⟨x, hx1, hxu⟩ ⟨y, hy1, hyu⟩
    have hxf : x ∉ fibre v := fun h => huv (hxu.symm.trans h)
    have hyf : y ∉ fibre v := fun h => huv (hyu.symm.trans h)
    have hxB : x ∈ B p := by
      by_cases hp : p = p₀
      · subst hp
        simp only [B₁, ↓reduceIte, Set.mem_union] at hx1
        exact hx1.resolve_right hxf
      · simp only [B₁, hp, ↓reduceIte, Set.mem_sdiff] at hx1
        exact hx1.1
    have hyB : y ∈ B q := by
      by_cases hq : q = p₀
      · subst hq
        simp only [B₁, ↓reduceIte, Set.mem_union] at hy1
        exact hy1.resolve_right hyf
      · simp only [B₁, hq, ↓reduceIte, Set.mem_sdiff] at hy1
        exact hy1.1
    exact hcu p q ⟨x, hxB, hxu⟩ ⟨y, hyB, hyu⟩

private lemma clean_all_fibres {V E : Type} [Fintype V] {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {B : PetV → Set (V × Fin 3)} (hB : IsPetMinor (s₀ port) (t₀ port) B) :
    ∃ B' : PetV → Set (V × Fin 3), IsPetMinor (s₀ port) (t₀ port) B' ∧ ∀ v, Clean B' v := by
  classical
  suffices h : ∀ (k : ℕ) (B : PetV → Set (V × Fin 3)),
      IsPetMinor (s₀ port) (t₀ port) B →
      (univ.filter (fun v => ¬ Clean B v)).card ≤ k →
      ∃ B' : PetV → Set (V × Fin 3), IsPetMinor (s₀ port) (t₀ port) B' ∧ ∀ v, Clean B' v by
    exact h _ B hB le_rfl
  intro k
  induction k with
  | zero =>
    intro B hB hcard
    refine ⟨B, hB, fun v => ?_⟩
    by_contra hnc
    have hv : v ∈ univ.filter (fun u => ¬ Clean B u) := mem_filter.mpr ⟨mem_univ _, hnc⟩
    rw [card_eq_zero.mp (Nat.le_zero.mp hcard)] at hv
    exact notMem_empty _ hv
  | succ k ih =>
    intro B hB hcard
    by_cases hall : ∀ v, Clean B v
    · exact ⟨B, hB, hall⟩
    · push Not at hall
      obtain ⟨v, hnc⟩ := hall
      obtain ⟨B₁, hB₁, hcv, hpres⟩ := clean_one_fibre hnoloop port hB v hnc
      have hss : univ.filter (fun u => ¬ Clean B₁ u) ⊂ univ.filter (fun u => ¬ Clean B u) := by
        rw [ssubset_iff_subset_ne]
        refine ⟨fun u hu => ?_, fun heq => ?_⟩
        · have hnc₁ : ¬ Clean B₁ u := (mem_filter.mp hu).2
          have huv : u ≠ v := fun h => hnc₁ (h ▸ hcv)
          exact mem_filter.mpr ⟨mem_univ _, fun hcu => hnc₁ (hpres u huv hcu)⟩
        · have hv : v ∈ univ.filter (fun u => ¬ Clean B u) := mem_filter.mpr ⟨mem_univ _, hnc⟩
          rw [← heq] at hv
          exact (mem_filter.mp hv).2 hcv
      have hlt := card_lt_card hss
      exact ih B₁ hB₁ (by omega)

private lemma hasMinor_of_all_clean {V E : Type} {tail head : E → V}
    (port : ∀ v : V, Half tail head v ≃ Fin 3)
    {B : PetV → Set (V × Fin 3)} (hB : IsPetMinor (s₀ port) (t₀ port) B)
    (hclean : ∀ v, Clean B v) :
    HasMinor tail head petersen := by
  let B' : PetV → Set V := fun p => Prod.fst '' B p
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · intro p
    exact (hB.nonempty p).image Prod.fst
  · intro p q hpq
    rw [Set.disjoint_left]
    rintro v ⟨x, hxp, rfl⟩ ⟨y, hyq, hyx⟩
    exact hpq (hclean x.1 p q ⟨x, hxp, rfl⟩ ⟨y, hyq, hyx⟩)
  · intro p u hu w hw
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hw
    have hproj : ∀ {a b : V × Fin 3},
        Relation.ReflTransGen
          (fun x y => x ∈ B p ∧ y ∈ B p ∧ EdgeBetween (s₀ port) (t₀ port) {x} {y}) a b →
        Relation.ReflTransGen
          (fun x y => x ∈ B' p ∧ y ∈ B' p ∧ EdgeBetween tail head {x} {y}) a.1 b.1 := by
      intro a b hwalk
      induction hwalk with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨ha, hb, e, hst | hts⟩ := hstep
        · cases e with
          | inr z =>
            have heq : (s₀ port (.inr z)).1 = (t₀ port (.inr z)).1 := rfl
            rw [Set.mem_singleton_iff] at hst
            rw [hst.1, hst.2] at heq
            exact heq ▸ ih
          | inl e =>
            rw [Set.mem_singleton_iff] at hst
            exact ih.tail ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩,
              ⟨e, Or.inl ⟨congrArg Prod.fst hst.1, congrArg Prod.fst hst.2⟩⟩⟩
        · cases e with
          | inr z =>
            have heq : (s₀ port (.inr z)).1 = (t₀ port (.inr z)).1 := rfl
            rw [Set.mem_singleton_iff] at hts
            rw [hts.1, hts.2] at heq
            exact heq.symm ▸ ih
          | inl e =>
            rw [Set.mem_singleton_iff] at hts
            exact ih.tail ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩,
              ⟨e, Or.inr ⟨congrArg Prod.fst hts.1, congrArg Prod.fst hts.2⟩⟩⟩
    exact hproj (hB.conn p x hx y hy)
  · intro p q hpq
    obtain ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := hB.adj p q hpq
    · cases e with
      | inl e =>
        exact ⟨e, Or.inl ⟨⟨s₀ port (.inl e), hs, rfl⟩, ⟨t₀ port (.inl e), ht, rfl⟩⟩⟩
      | inr z =>
        exfalso
        exact hpq.ne (hclean z.1 p q ⟨s₀ port (.inr z), hs, rfl⟩ ⟨t₀ port (.inr z), ht, rfl⟩)
    · cases e with
      | inl e =>
        exact ⟨e, Or.inr ⟨⟨s₀ port (.inl e), hs, rfl⟩, ⟨t₀ port (.inl e), ht, rfl⟩⟩⟩
      | inr z =>
        exfalso
        exact hpq.ne (hclean z.1 p q ⟨t₀ port (.inr z), ht, rfl⟩ ⟨s₀ port (.inr z), hs, rfl⟩)

private lemma blowup_no_petersen {V E : Type} [Fintype V] {tail head : E → V}
    (hnoloop : ∀ e, tail e ≠ head e)
    (hno : ¬ HasMinor tail head petersen)
    (port : ∀ v : V, Half tail head v ≃ Fin 3) :
    ¬ HasMinor (s₀ port) (t₀ port) petersen := by
  rintro ⟨B, hne, hdisj, hconn, hadj⟩
  obtain ⟨B', hB', hclean⟩ := clean_all_fibres hnoloop port ⟨hne, hdisj, hconn, hadj⟩
  exact hno (hasMinor_of_all_clean port hB' hclean)

end PetersenMinor

section Transport

private lemma transport_solution {V E W₀ : Type} [Fintype W₀] [Fintype E]
    [DecidableEq W₀] [DecidableEq E]
    {tail head : E → V}
    (p₀ : W₀ → V) (s₀ t₀ : E ⊕ W₀ → W₀)
    (hs : ∀ e, p₀ (s₀ (.inl e)) = tail e)
    (ht : ∀ e, p₀ (t₀ (.inl e)) = head e)
    (hi : ∀ i, p₀ (s₀ (.inr i)) = p₀ (t₀ (.inr i)))
    (hbr : Bridgeless s₀ t₀)
    (hno : ¬ HasMinor s₀ t₀ petersen)
    (hl : ∀ e, s₀ e ≠ t₀ e)
    (hp : ∀ e d, ((s₀ e = s₀ d ∧ t₀ e = t₀ d) ∨ (s₀ e = t₀ d ∧ t₀ e = s₀ d)) → e = d)
    (hc : ∀ v, (univ.filter (fun e => s₀ e = v)).card +
      (univ.filter (fun e => t₀ e = v)).card = 3) :
    ∃ w m : ℕ, ∃ (p : Fin w → V) (s t : E ⊕ Fin m → Fin w),
      (∀ e, p (s (.inl e)) = tail e) ∧ (∀ e, p (t (.inl e)) = head e) ∧
      (∀ i, p (s (.inr i)) = p (t (.inr i))) ∧
      Bridgeless s t ∧ ¬ HasMinor s t petersen ∧
      (∀ e, s e ≠ t e) ∧
      (∀ e d, ((s e = s d ∧ t e = t d) ∨ (s e = t d ∧ t e = s d)) → e = d) ∧
      (∀ v, (univ.filter (fun e => s e = v)).card +
        (univ.filter (fun e => t e = v)).card = 3) := by
  let w := Fintype.card W₀
  let eW : W₀ ≃ Fin w := Fintype.equivFin W₀
  let eE : E ⊕ W₀ ≃ E ⊕ Fin w := Equiv.sumCongr (Equiv.refl E) eW
  let p : Fin w → V := fun x => p₀ (eW.symm x)
  let s : E ⊕ Fin w → Fin w := fun e => eW (s₀ (eE.symm e))
  let t : E ⊕ Fin w → Fin w := fun e => eW (t₀ (eE.symm e))
  refine ⟨w, w, p, s, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; simp [p, s, eE, hs]
  · intro e; simp [p, t, eE, ht]
  · intro i; simp [p, s, t, eE, hi]
  · intro e
    have hstep : ∀ {x y : W₀}, AdjWithout s₀ t₀ (eE.symm e) x y →
        AdjWithout s t e (eW x) (eW y) := by
      rintro x y ⟨d, hdne, ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩⟩
      · refine ⟨eE d, fun h => hdne (eE.injective (by simpa using h)), Or.inl ⟨?_, ?_⟩⟩
        · simp [s, hd1]
        · simp [t, hd2]
      · refine ⟨eE d, fun h => hdne (eE.injective (by simpa using h)), Or.inr ⟨?_, ?_⟩⟩
        · simp [s, hd1]
        · simp [t, hd2]
    have hlifted : ∀ {a b : W₀},
        Relation.ReflTransGen (AdjWithout s₀ t₀ (eE.symm e)) a b →
        Relation.ReflTransGen (AdjWithout s t e) (eW a) (eW b) := by
      intro a b hwalk
      induction hwalk with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.tail (hstep hst)
    exact hlifted (hbr (eE.symm e))
  · rintro ⟨B, hne, hdisj, hconn, hadj⟩
    apply hno
    refine ⟨fun q => eW.symm '' B q, ?_, ?_, ?_, ?_⟩
    · intro q; exact (hne q).image eW.symm
    · intro q₁ q₂ hq
      exact Set.disjoint_image_of_injective eW.symm.injective (hdisj q₁ q₂ hq)
    · intro q u hu w hw
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hw
      have hwalk_lift : ∀ {a b : Fin w},
          Relation.ReflTransGen
            (fun x y => x ∈ B q ∧ y ∈ B q ∧ EdgeBetween s t {x} {y}) a b →
          Relation.ReflTransGen
            (fun x y => x ∈ eW.symm '' B q ∧ y ∈ eW.symm '' B q ∧ EdgeBetween s₀ t₀ {x} {y})
            (eW.symm a) (eW.symm b) := by
        intro a b hwalk
        induction hwalk with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih =>
          obtain ⟨ha, hb, e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hst
          · rw [Set.mem_singleton_iff] at h1 h2
            refine ih.tail ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ⟨eE.symm e, Or.inl ⟨?_, ?_⟩⟩⟩
            · exact eW.injective (by simpa [s] using h1)
            · exact eW.injective (by simpa [t] using h2)
          · rw [Set.mem_singleton_iff] at h1 h2
            refine ih.tail ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ⟨eE.symm e, Or.inr ⟨?_, ?_⟩⟩⟩
            · exact eW.injective (by simpa [s] using h1)
            · exact eW.injective (by simpa [t] using h2)
      exact hwalk_lift (hconn q x hx y hy)
    · intro q₁ q₂ hq
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj q₁ q₂ hq
      · refine ⟨eE.symm e, Or.inl ⟨⟨s e, h1, ?_⟩, ⟨t e, h2, ?_⟩⟩⟩
        · simp [s]
        · simp [t]
      · refine ⟨eE.symm e, Or.inr ⟨⟨s e, h1, ?_⟩, ⟨t e, h2, ?_⟩⟩⟩
        · simp [s]
        · simp [t]
  · intro e h
    exact hl (eE.symm e) (eW.injective h)
  · intro e d h
    have h' : (s₀ (eE.symm e) = s₀ (eE.symm d) ∧ t₀ (eE.symm e) = t₀ (eE.symm d)) ∨
        (s₀ (eE.symm e) = t₀ (eE.symm d) ∧ t₀ (eE.symm e) = s₀ (eE.symm d)) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨eW.injective h1, eW.injective h2⟩
      · exact Or.inr ⟨eW.injective h1, eW.injective h2⟩
    exact eE.symm.injective (hp _ _ h')
  · intro v
    have hcard_s : (univ.filter (fun e => s e = v)).card =
        (univ.filter (fun e => s₀ e = eW.symm v)).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨e, he⟩ => ⟨eE.symm e, (eW.eq_symm_apply).mpr he⟩
          invFun := fun ⟨e, he⟩ => ⟨eE e, by simp [s, he]⟩
          left_inv := fun ⟨e, _⟩ => Subtype.ext (eE.apply_symm_apply e)
          right_inv := fun ⟨e, _⟩ => Subtype.ext (eE.symm_apply_apply e) }
    have hcard_t : (univ.filter (fun e => t e = v)).card =
        (univ.filter (fun e => t₀ e = eW.symm v)).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨e, he⟩ => ⟨eE.symm e, (eW.eq_symm_apply).mpr he⟩
          invFun := fun ⟨e, he⟩ => ⟨eE e, by simp [t, he]⟩
          left_inv := fun ⟨e, _⟩ => Subtype.ext (eE.apply_symm_apply e)
          right_inv := fun ⟨e, _⟩ => Subtype.ext (eE.symm_apply_apply e) }
    rw [hcard_s, hcard_t]
    exact hc (eW.symm v)

end Transport

end OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2

theorem OMA.solution : OMA.R_opg_4_flow_conjecture_R3_H1_R1.H2 := by
  classical
  intro V E _ _ _ tail head hbr hno hcub
  have hnoloop := OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.no_loops_of_bridgeless_cubic
    tail head hbr hcub
  let port : ∀ v : V, OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.Half tail head v ≃ Fin 3 :=
    fun v => Fintype.equivOfCardEq (by
      rw [OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.card_half tail head hcub v, Fintype.card_fin])
  exact OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.transport_solution
    Prod.fst
    (OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.s₀ port)
    (OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.t₀ port)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => rfl)
    (OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.blowup_bridgeless hbr port)
    (OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.blowup_no_petersen hnoloop hno port)
    (OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.blowup_loopless hnoloop port)
    (OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.blowup_simple hnoloop port)
    (OMA.P_opg_4_flow_conjecture_R3_H1_R1_H2.blowup_cubic port)

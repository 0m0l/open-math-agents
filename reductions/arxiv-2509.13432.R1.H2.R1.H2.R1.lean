import OMAReductions.R_arxiv_2509_13432_R1_H2_R1
import Mathlib

-- Reduction arxiv-2509.13432.R1.H2.R1.H2.R1 of step arxiv-2509.13432.R1.H2.R1.H2
-- Credit: @TheBeems

open Finset

-- Reused from WidePart.regularColor and its private dependencies, LTS Wiki source:
-- https://github.com/lefttosolve2/open-math-agents/blob/a547d3b9738ea5aa1d2b48e46300352ff21a9e03/proofs/opg-wide-partition-conjecture.R1.H3.lean#L15-L132
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1

open OMA.S_arxiv_2509_13432

open scoped BigOperators Classical

private theorem card_filter_endpoints {E A : Type} [Fintype E] (f : E → A) (S : Finset A) :
    (univ.filter fun e => f e ∈ S).card = ∑ a ∈ S, (univ.filter fun e => f e = a).card := by
  classical
  exact (sum_card_fiberwise_eq_card_filter univ S f).symm

private theorem sum_degree {E A : Type} [Fintype E] [Fintype A] (f : E → A) :
    (∑ a, (univ.filter fun e => f e = a).card) = Fintype.card E := by
  classical
  rw [← card_filter_endpoints]
  simp

private theorem removed_degree {E A : Type} [Fintype E] (f : E → A)
    (Q : Finset E) (e : A → E) (he : ∀ a, f (e a) = a)
    (hQ : ∀ x, x ∈ Q ↔ ∃ a, e a = x) (a : A) :
    (univ.filter fun x : {x : E // x ∉ Q} => f x.val = a).card = (univ.filter fun e => f e = a).card - 1 := by
  classical
  have hEq : ((univ.filter fun x => f x = a).erase (e a) : Finset E) =
      univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [mem_erase, mem_filter, mem_univ, true_and, hQ, not_exists]
    constructor
    · rintro ⟨hne, ha⟩
      refine ⟨fun b hb => hne ?_, ha⟩
      have hab : b = a := (he b).symm.trans ((congrArg f hb).trans ha)
      subst b
      exact hb.symm
    · rintro ⟨hn, ha⟩
      exact ⟨fun h => hn a h.symm, ha⟩
  let S : Finset {x : E // x ∉ Q} := univ.filter fun x => f x.val = a
  have himage : S.image Subtype.val = univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [S, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, hy, ha, rfl⟩
      exact ⟨hy, ha⟩
    · rintro ⟨hx, ha⟩
      exact ⟨x, hx, ha, rfl⟩
  change S.card = (univ.filter fun e => f e = a).card - 1
  have hm : e a ∈ (univ.filter fun x => f x = a) :=
    mem_filter.mpr ⟨mem_univ _, he a⟩
  rw [← card_image_of_injective S Subtype.val_injective, himage, ← hEq, card_erase_of_mem hm]

-- A regular bipartite multigraph has a perfect matching by Hall's theorem.
-- Removing one chosen edge per vertex reduces the common degree by one.
private theorem regularColor {E A B : Type} [Fintype E] [Fintype A] [Fintype B]
    (l : E → A) (r : E → B) (d : ℕ)
    (hl : ∀ a, (univ.filter fun e => l e = a).card = d) (hr : ∀ b, (univ.filter fun e => r e = b).card = d) :
    ∃ c : E → Fin d, Function.Injective (fun e => (l e, c e)) ∧
      Function.Injective (fun e => (r e, c e)) := by
  classical
  induction d generalizing E with
  | zero =>
    have hcard : Fintype.card E = 0 := by rw [← sum_degree l]; simp [hl]
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  | succ d ih =>
    let rel (a : A) (b : B) : Prop := ∃ e, l e = a ∧ r e = b
    have hHall (S : Finset A) :
        S.card ≤ (univ.filter fun b => ∃ a ∈ S, rel a b).card := by
      let N : Finset B := univ.filter fun b => ∃ a ∈ S, rel a b
      have hsub : (univ.filter fun e => l e ∈ S) ⊆ (univ.filter fun e => r e ∈ N) := by
        intro e he
        simp only [mem_filter, mem_univ, true_and, N] at he ⊢
        exact ⟨l e, he, e, rfl, rfl⟩
      have hcards := card_le_card hsub
      rw [card_filter_endpoints l S, card_filter_endpoints r N] at hcards
      simp only [hl, hr, sum_const, smul_eq_mul] at hcards
      exact Nat.le_of_mul_le_mul_right hcards (by omega)
    obtain ⟨g, hg, heg⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hHall
    have hL : Fintype.card E = Fintype.card A * (d + 1) := by
      rw [← sum_degree l]; simp [hl]
    have hR : Fintype.card E = Fintype.card B * (d + 1) := by
      rw [← sum_degree r]; simp [hr]
    have hAB : Fintype.card A = Fintype.card B :=
      Nat.eq_of_mul_eq_mul_right (by omega) (hL.symm.trans hR)
    have hgs := hg.surjective_of_finite (Fintype.equivOfCardEq hAB)
    let eqv := Equiv.ofBijective g ⟨hg, hgs⟩
    choose edge hleft hright using heg
    let Q : Finset E := univ.image edge
    have hQ (e : E) : e ∈ Q ↔ ∃ a, edge a = e := by simp [Q]
    let edge' (b : B) := edge (eqv.symm b)
    have hright' (b : B) : r (edge' b) = b := by
      exact (hright (eqv.symm b)).trans (eqv.apply_symm_apply b)
    have hQ' (e : E) : e ∈ Q ↔ ∃ b, edge' b = e := by
      rw [hQ]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨eqv a, by simp [edge']⟩
      · rintro ⟨b, hb⟩
        exact ⟨eqv.symm b, hb⟩
    obtain ⟨c, hcL, hcR⟩ := ih
      (fun e : {e : E // e ∉ Q} => l e.val) (fun e : {e : E // e ∉ Q} => r e.val)
      (fun a => by rw [removed_degree l Q edge hleft hQ, hl]; omega)
      (fun b => by rw [removed_degree r Q edge' hright' hQ', hr]; omega)
    let color (e : E) : Fin (d + 1) := if he : e ∈ Q then 0 else (c ⟨e, he⟩).succ
    have hinj {D : Type} (f : E → D) (ed : D → E)
        (hf : ∀ a, f (ed a) = a)
        (hmem : ∀ x, x ∈ Q ↔ ∃ a, ed a = x)
        (hc : Function.Injective (fun e : {e : E // e ∉ Q} => (f e.val, c e))) :
        Function.Injective (fun e => (f e, color e)) := by
      intro x y heq
      obtain ⟨hxy, hcol⟩ := Prod.mk.inj heq
      by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
      · obtain ⟨a, rfl⟩ := (hmem x).mp hx
        obtain ⟨b, rfl⟩ := (hmem y).mp hy
        simpa [hf] using congrArg ed (show a = b by simpa [hf] using hxy)
      · have hv := congrArg Fin.val hcol
        simp [color, hx, hy] at hv
      · simp [color, hx, hy] at hcol
      · have hcc : c ⟨x, hx⟩ = c ⟨y, hy⟩ := Fin.succ_injective _ (by simpa [color, hx, hy] using hcol)
        exact congrArg Subtype.val (hc (Prod.ext hxy hcc))
    exact ⟨color, hinj l edge hleft hQ hcL, hinj r edge' hright' hQ' hcR⟩


/-- Convert the reused edge coloring into indexed bijective rows. -/
private theorem rows_of_regular {E C : Type} [Fintype E] [Fintype C]
    (left right : E → C) (d : ℕ)
    (hl : ∀ u, (univ.filter fun e => left e = u).card = d) (hr : ∀ u, (univ.filter fun e => right e = u).card = d) :
    ∃ rows : Fin d → C → E,
      (∀ i u, left (rows i u) = u) ∧
      (∀ i, Function.Bijective (fun u => right (rows i u))) ∧
      (∀ e, ∃! i, rows i (left e) = e) := by
  classical
  obtain ⟨c, hL, hR⟩ := regularColor left right d hl hr
  have hcE : Fintype.card E = Fintype.card (C × Fin d) := by
    rw [← sum_degree left, Fintype.card_prod]
    simp [hl]
  let eq : E ≃ C × Fin d :=
    Equiv.ofBijective (fun e => (left e, c e))
      ⟨hL, hL.surjective_of_finite (Fintype.equivOfCardEq hcE)⟩
  let rows : Fin d → C → E := fun i u => eq.symm (u, i)
  have coords (i : Fin d) (u : C) :
      (left (rows i u), c (rows i u)) = (u, i) :=
    eq.apply_symm_apply (u, i)
  refine ⟨rows, fun i u => congrArg Prod.fst (coords i u), ?_, ?_⟩
  · intro i
    apply Finite.injective_iff_bijective.mp
    intro u v h
    have hcu : c (rows i u) = i := congrArg Prod.snd (coords i u)
    have hcv : c (rows i v) = i := congrArg Prod.snd (coords i v)
    have hrows : rows i u = rows i v := hR (Prod.ext h (hcu.trans hcv.symm))
    exact (congrArg Prod.fst (coords i u)).symm.trans
      ((congrArg left hrows).trans (congrArg Prod.fst (coords i v)))
  · intro e
    refine ⟨c e, eq.symm_apply_apply e, ?_⟩
    intro i hi
    have h : c (rows i (left e)) = i := congrArg Prod.snd (coords i (left e))
    rw [hi] at h
    exact h.symm


private theorem degree_eq_natcard {E C : Type} [Fintype E] (f : E → C) (u : C) :
    (univ.filter fun e => f e = u).card = Nat.card {e // f e = u} := by
  classical
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem degree_of_complement_range {K X : Type} [Fintype K] [Fintype X]
    (f : K → X) (hf : Function.Injective f) :
    Nat.card {x : X // x ∉ Set.range f} = Fintype.card X - Fintype.card K := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  let emb : K ↪ X := ⟨f, hf⟩
  exact congrArg (Fintype.card X - ·) (Fintype.card_range emb)

private theorem residual_degrees {C D : Type} [Fintype C] [Fintype D]
    (σ : Fin 3 → Equiv.Perm C) (sh : Fin 3 → C → D)
    (hinj : ∀ u, Function.Injective (fun i => (σ i u, sh i u))) :
    let used (t : C × C × D) : Prop :=
      ∃ i : Fin 3, σ i t.1 = t.2.1 ∧ sh i t.1 = t.2.2
    ∀ u : C,
      Nat.card {e : {t : C × C × D // ¬ used t} // e.val.1 = u} =
        Fintype.card (C × D) - 3 ∧
      Nat.card {e : {t : C × C × D // ¬ used t} // e.val.2.1 = u} =
        Fintype.card (C × D) - 3 := by
  classical
  dsimp only
  intro u
  let used (t : C × C × D) : Prop :=
    ∃ i : Fin 3, σ i t.1 = t.2.1 ∧ sh i t.1 = t.2.2
  let leftTag (i : Fin 3) : C × D := (σ i u, sh i u)
  let rightTag (i : Fin 3) : C × D := ((σ i).symm u, sh i ((σ i).symm u))
  have leftUsed (x : C × D) : used (u, x) ↔ x ∈ Set.range leftTag := by
    change (∃ i, σ i u = x.1 ∧ sh i u = x.2) ↔ _
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨i, Prod.ext h1 h2⟩
    · rintro ⟨i, h⟩
      exact ⟨i, congrArg Prod.fst h, congrArg Prod.snd h⟩
  have rightUsed (x : C × D) : used (x.1, u, x.2) ↔ x ∈ Set.range rightTag := by
    change (∃ i, σ i x.1 = u ∧ sh i x.1 = x.2) ↔ _
    constructor
    · rintro ⟨i, h1, h2⟩
      have e : (σ i).symm u = x.1 := by rw [← h1, (σ i).symm_apply_apply]
      refine ⟨i, Prod.ext e ?_⟩
      change sh i ((σ i).symm u) = x.2
      exact (congrArg (sh i) e).trans h2
    · rintro ⟨i, h⟩
      have h1 : (σ i).symm u = x.1 := congrArg Prod.fst h
      refine ⟨i, ?_, ?_⟩
      · rw [← h1, (σ i).apply_symm_apply]
      · rw [← h1]
        exact congrArg Prod.snd h
  have rightInj : Function.Injective rightTag := by
    intro i j h
    have hs : (σ i).symm u = (σ j).symm u := congrArg Prod.fst h
    let x := (σ i).symm u
    have hi : σ i x = u := (σ i).apply_symm_apply u
    have hj : σ j x = u := by change σ j ((σ i).symm u) = u; rw [hs, (σ j).apply_symm_apply]
    have hd : sh i x = sh j x := by
      change sh i ((σ i).symm u) = sh j ((σ i).symm u)
      conv_rhs => rw [hs]
      exact congrArg Prod.snd h
    exact hinj x (Prod.ext (hi.trans hj.symm) hd)
  let eL : {e : {t : C × C × D // ¬ used t} // e.val.1 = u} ≃
          {x : C × D // x ∉ Set.range leftTag} :=
    { toFun := fun e => ⟨e.val.val.2, by
        intro h
        apply e.val.property
        have hUsed : used (u, e.val.val.2) := (leftUsed _).2 h
        have hs : e.val.val.1 = u := e.property
        change used (e.val.val.1, e.val.val.2)
        rw [hs]
        exact hUsed⟩
      invFun := fun x => ⟨⟨(u, x.val), fun he => x.property ((leftUsed _).1 he)⟩,rfl⟩
      left_inv := by rintro ⟨⟨⟨a,b,c⟩,ha⟩,h⟩; change a = u at h; subst a; rfl
      right_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl }
  let eR : {e : {t : C × C × D // ¬ used t} // e.val.2.1 = u} ≃
          {x : C × D // x ∉ Set.range rightTag} :=
    { toFun := fun e => ⟨(e.val.val.1,e.val.val.2.2), by
        intro h
        apply e.val.property
        have hUsed : used (e.val.val.1, u, e.val.val.2.2) := (rightUsed _).2 h
        have hs : e.val.val.2.1 = u := e.property
        change used (e.val.val.1, e.val.val.2.1, e.val.val.2.2)
        rw [hs]
        exact hUsed⟩
      invFun := fun x =>
        ⟨⟨(x.val.1, u, x.val.2), fun he => x.property ((rightUsed _).1 he)⟩,rfl⟩
      left_inv := by rintro ⟨⟨⟨a,b,c⟩,ha⟩,h⟩; change b = u at h; subst b; rfl
      right_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl }
  exact ⟨(Nat.card_congr eL).trans (by simpa using degree_of_complement_range leftTag (hinj u)),
    (Nat.card_congr eR).trans (by simpa using degree_of_complement_range rightTag rightInj)⟩


/-- Prescribed rows and regular-color residual rows together supply each tag just once. -/
private theorem complete_tags {C D : Type} [Fintype C] [Fintype D]
    (σ : Fin 3 → Equiv.Perm C) (sh : Fin 3 → C → D)
    (hinj : ∀ u, Function.Injective (fun i => (σ i u, sh i u))) :
    ∃ (τ : Fin 3 ⊕ Fin (Fintype.card (C × D) - 3) → Equiv.Perm C)
      (b : Fin 3 ⊕ Fin (Fintype.card (C × D) - 3) → C → D),
      (∀ i, τ (Sum.inl i) = σ i) ∧ (∀ i, b (Sum.inl i) = sh i) ∧
      (∀ u x, ∃! j, (τ j u, b j u) = x) := by
  classical
  let used (t : C × C × D) : Prop :=
    ∃ i : Fin 3, σ i t.1 = t.2.1 ∧ sh i t.1 = t.2.2
  let R := {t : C × C × D // ¬ used t}
  letI : Fintype R := Fintype.ofFinite _
  let l (e : R) : C := e.val.1
  let r (e : R) : C := e.val.2.1
  let d := Fintype.card (C × D) - 3
  have hL (u : C) : (univ.filter fun e => l e = u).card = d := by
    rw [degree_eq_natcard]
    exact (residual_degrees σ sh hinj u).1
  have hR (u : C) : (univ.filter fun e => r e = u).card = d := by
    rw [degree_eq_natcard]
    exact (residual_degrees σ sh hinj u).2
  obtain ⟨f, hf, hb, hc⟩ := rows_of_regular l r d hL hR
  let τ : Fin 3 ⊕ Fin d → Equiv.Perm C :=
    Sum.elim σ (fun j => Equiv.ofBijective (fun u => r (f j u)) (hb j))
  let b : Fin 3 ⊕ Fin d → C → D := Sum.elim sh (fun j u => (f j u).val.2.2)
  have tagLeft (j : Fin 3) (u : C) : (τ (Sum.inl j) u,b (Sum.inl j) u) = (σ j u,sh j u) := rfl
  have tagRight (j : Fin d) (u : C) : (τ (Sum.inr j) u,b (Sum.inr j) u) = (f j u).val.2 := rfl
  refine ⟨τ, b, fun _ => rfl, fun _ => rfl, ?_⟩
  intro u x
  by_cases h : used (u,x)
  · obtain ⟨i,h1,h2⟩ := h
    refine ⟨Sum.inl i, (tagLeft i u).trans (Prod.ext h1 h2), ?_⟩
    intro j hj
    cases j with
    | inl j =>
      rw [tagLeft] at hj
      exact congrArg Sum.inl (hinj u (hj.trans (Prod.ext h1 h2).symm))
    | inr j =>
      rw [tagRight] at hj
      have he : (f j u).val = (u,x) := Prod.ext (hf j u) hj
      apply False.elim
      exact (f j u).property (he.symm ▸ ⟨i,h1,h2⟩)
  · let e : R := ⟨(u,x),h⟩
    obtain ⟨i,hi,hu⟩ := hc e
    change f i u = e at hi
    refine ⟨Sum.inr i, (tagRight i u).trans (congrArg (fun y : R => y.val.2) hi), ?_⟩
    intro j hj
    cases j with
    | inl j =>
      rw [tagLeft] at hj
      exact (h ⟨j,congrArg Prod.fst hj,congrArg Prod.snd hj⟩).elim
    | inr j =>
      rw [tagRight] at hj
      have hfe : f j u = e := Subtype.ext (Prod.ext (hf j u) hj)
      exact congrArg Sum.inr (hu j hfe)

/-- A tag determines the target block and group increment, giving sharp evaluation. -/
private theorem complete_wreath_rows {C D : Type} [Fintype C] [Fintype D]
    [AddGroup D] (σ : Fin 3 → Equiv.Perm C) (sh : Fin 3 → C → D)
    (hinj : ∀ u, Function.Injective (fun i => (σ i u, sh i u))) :
    ∃ (τ : Fin 3 ⊕ Fin (Fintype.card (C × D) - 3) → Equiv.Perm C)
      (b : Fin 3 ⊕ Fin (Fintype.card (C × D) - 3) → C → D),
      (∀ i, τ (Sum.inl i) = σ i) ∧ (∀ i, b (Sum.inl i) = sh i) ∧
      (∀ x y : C × D, ∃! j, (τ j x.1, x.2 + b j x.1) = y) := by
  obtain ⟨τ,b,hτ,hb,hs⟩ := complete_tags σ sh hinj
  refine ⟨τ,b,hτ,hb,?_⟩
  intro x y
  have iff (i : Fin 3 ⊕ Fin (Fintype.card (C × D) - 3)) :
      (τ i x.1, x.2 + b i x.1) = y ↔ (τ i x.1, b i x.1) = (y.1, -x.2 + y.2) := by
    constructor
    · intro h
      have hfst : τ i x.1 = y.1 := congrArg (fun z : C × D => z.1) h
      have k : x.2 + b i x.1 = y.2 := congrArg (fun z : C × D => z.2) h
      refine Prod.ext hfst ?_
      change b i x.1 = -x.2 + y.2
      rw [← k, neg_add_cancel_left]
    · intro h
      have hfst : τ i x.1 = y.1 := congrArg (fun z : C × D => z.1) h
      have k : b i x.1 = -x.2 + y.2 := congrArg (fun z : C × D => z.2) h
      refine Prod.ext hfst ?_
      change x.2 + b i x.1 = y.2
      rw [k, add_neg_cancel_left]
  obtain ⟨i,hi,huniq⟩ := hs x.1 (y.1, -x.2 + y.2)
  exact ⟨i, (iff i).2 hi, fun j hj => huniq j ((iff j).1 hj)⟩


/-- Transfer the block-coordinate family back to the exact Faber vertex type.
The group hypothesis says that every block permutation with independent
translations is present, rather than assuming any sharp family. -/
private theorem wreath_lift_sharp {C D : Type} [Fintype C] [Fintype D] [AddGroup D]
    (n : ℕ) (hn : 0 < n) (e : Fin n ≃ C × D)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (σ : Fin 3 → Equiv.Perm C) (sh : Fin 3 → C → D)
    (hinj : ∀ u, Function.Injective (fun i => (σ i u, sh i u)))
    (gen : Fin 3 → Equiv.Perm (Fin n))
    (h0 : gen 0 = 1) (h1 : gen 1 = F 0) (h2 : gen 2 = F 1)
    (hcoords : ∀ i v,
      e (gen i v) = (σ i (e v).1, (e v).2 + sh i (e v).1))
    (hfull : ∀ (σ' : Equiv.Perm C) (s : C → D),
      ∃ g ∈ Subgroup.closure (Set.range F), ∀ v,
        e (g v) = (σ' (e v).1, (e v).2 + s (e v).1)) :
    ∃ P : Fin n → Equiv.Perm (Fin n),
      (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ v u, ∃! i, P i v = u) ∧
      (1 : Equiv.Perm (Fin n)) ∈ Set.range P ∧
      F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P := by
  classical
  obtain ⟨τ,b,hτ,hb,hs⟩ := complete_wreath_rows σ sh hinj
  let J := Fin 3 ⊕ Fin (Fintype.card (C × D) - 3)
  have family (j : J) := hfull (τ j) (b j)
  choose Q hQ hEval using family
  have sharpQ (v u : Fin n) : ∃! i : J, Q i v = u := by
    obtain ⟨j,hj,hjuniq⟩ := hs (e v) (e u)
    refine ⟨j, e.injective ((hEval j v).trans hj), ?_⟩
    intro i hi
    apply hjuniq i
    rw [← hEval i v, hi]
  let base : Fin n := ⟨0,hn⟩
  have reindex_bij : Function.Bijective (fun j : J => Q j base) := by
    refine ⟨?_, ?_⟩
    · intro i j h
      obtain ⟨k,hk,huniq⟩ := sharpQ base (Q j base)
      exact (huniq i h).trans (huniq j rfl).symm
    · intro y
      obtain ⟨j,hj,_⟩ := sharpQ base y
      exact ⟨j,hj⟩
  let index : J ≃ Fin n := Equiv.ofBijective _ reindex_bij
  let P : Fin n → Equiv.Perm (Fin n) := fun i => Q (index.symm i)
  have pres (i : Fin 3) : Q (Sum.inl i) = gen i := by
    apply Equiv.ext
    intro v
    apply e.injective
    rw [hEval (Sum.inl i) v, hτ i, hb i, hcoords i v]
  have hpres (i : Fin 3) : gen i ∈ Set.range P := by
    refine ⟨index (Sum.inl i), ?_⟩
    change Q (index.symm (index (Sum.inl i))) = gen i
    rw [index.symm_apply_apply, pres]
  refine ⟨P, fun i => hQ (index.symm i), ?_, ?_, ?_, ?_⟩
  · intro v u
    obtain ⟨j,hj,huniq⟩ := sharpQ v u
    refine ⟨index j, ?_, ?_⟩
    · change Q (index.symm (index j)) v = u
      rw [index.symm_apply_apply]
      exact hj
    · intro i hi
      change Q (index.symm i) v = u at hi
      have hh := congrArg index (huniq (index.symm i) hi)
      simpa only [index.apply_symm_apply] using hh
  · simpa only [h0] using hpres 0
  · simpa only [h1] using hpres 1
  · simpa only [h2] using hpres 2


/-- The prime-order residual has no compatible cyclic wreath witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ m k : ℕ, 2 ≤ m ∧ 0 < k ∧ ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    Nat.Prime n → (¬ (∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ k m : ℕ, 0 < m ∧
      ∃ e : Fin n ≃ Fin k × ZMod m,
      ∃ (σ : Fin 3 → Equiv.Perm (Fin k)) (sh : Fin 3 → Fin k → ZMod m),
        (∀ u, Function.Injective (fun i => (σ i u, sh i u))) ∧
        ∃ gen : Fin 3 → Equiv.Perm (Fin n),
          (gen 0 = 1) ∧ (gen 1 = F 0) ∧ (gen 2 = F 1) ∧
          (∀ i v, e (gen i v) = (σ i (e v).1, (e v).2 + sh i (e v).1)) ∧
          (∀ (σ' : Equiv.Perm (Fin k)) (s : Fin k → ZMod m),
            ∃ g ∈ Subgroup.closure (Set.range F), ∀ v,
              e (g v) = (σ' (e v).1, (e v).2 + s (e v).1)))) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ P : Fin n → Equiv.Perm (Fin n),
        (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
        (∀ v u, ∃! i, P i v = u) ∧ (1 : Equiv.Perm (Fin n)) ∈ Set.range P ∧
        F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

/-- The non-prime-order residual has no compatible cyclic wreath witness. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ m k : ℕ, 2 ≤ m ∧ 0 < k ∧ ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    (¬ Nat.Prime n) → (¬ (∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ k m : ℕ, 0 < m ∧
      ∃ e : Fin n ≃ Fin k × ZMod m,
      ∃ (σ : Fin 3 → Equiv.Perm (Fin k)) (sh : Fin 3 → Fin k → ZMod m),
        (∀ u, Function.Injective (fun i => (σ i u, sh i u))) ∧
        ∃ gen : Fin 3 → Equiv.Perm (Fin n),
          (gen 0 = 1) ∧ (gen 1 = F 0) ∧ (gen 2 = F 1) ∧
          (∀ i v, e (gen i v) = (σ i (e v).1, (e v).2 + sh i (e v).1)) ∧
          (∀ (σ' : Equiv.Perm (Fin k)) (s : Fin k → ZMod m),
            ∃ g ∈ Subgroup.closure (Set.range F), ∀ v,
              e (g v) = (σ' (e v).1, (e v).2 + s (e v).1)))) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ P : Fin n → Equiv.Perm (Fin n),
        (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
        (∀ v u, ∃! i, P i v = u) ∧ (1 : Equiv.Perm (Fin n)) ∈ Set.range P ∧
        F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn E hloop hconn hvt hdeg hshift hasym hneq
  by_cases hgood : (∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ k m : ℕ, 0 < m ∧
      ∃ e : Fin n ≃ Fin k × ZMod m,
      ∃ (σ : Fin 3 → Equiv.Perm (Fin k)) (sh : Fin 3 → Fin k → ZMod m),
        (∀ u, Function.Injective (fun i => (σ i u, sh i u))) ∧
        ∃ gen : Fin 3 → Equiv.Perm (Fin n),
          (gen 0 = 1) ∧ (gen 1 = F 0) ∧ (gen 2 = F 1) ∧
          (∀ i v, e (gen i v) = (σ i (e v).1, (e v).2 + sh i (e v).1)) ∧
          (∀ (σ' : Equiv.Perm (Fin k)) (s : Fin k → ZMod m),
            ∃ g ∈ Subgroup.closure (Set.range F), ∀ v,
              e (g v) = (σ' (e v).1, (e v).2 + s (e v).1)))
  · obtain ⟨F, valid, cover, k, m, hm, e, σ, sh, hinj, gen, hz, hA, hB, hcoords, hfull⟩ := hgood
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    exact ⟨F, valid, cover, wreath_lift_sharp n hn e F σ sh hinj gen hz hA hB hcoords hfull⟩
  · by_cases hp : Nat.Prime n
    · exact h1 n hn E hloop hconn hvt hdeg hshift hasym hneq hp hgood
    · exact h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hp hgood

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1

import OMAStatements.S_mo_158452

open OMA.S_mo_158452
open scoped BigOperators

namespace VectorIdentities

universe u

noncomputable section

private abbrev Edge := ℕ × ℕ
private def edge (a b : ℕ) : Edge := (min a b, max a b)
private def Ordered (E : Multiset Edge) : Prop := ∀ e ∈ E, e.1 ≤ e.2
private def rises (e f : Edge) : Prop := e.1 < f.1 ∧ e.2 < f.2
private def Nested (E : Multiset Edge) : Prop := ∀ e ∈ E, ∀ f ∈ E, ¬ rises e f
private def Standard (E : Multiset Edge) : Prop :=
  ¬ ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E, rises a b ∧ rises b c ∧ rises c d

private def ends (E : Multiset Edge) : Multiset ℕ := E.map Prod.fst + E.map Prod.snd
private def weight (E : Multiset Edge) : ℕ := (E.map fun e => e.1 * e.2).sum

private theorem ends_add (E F : Multiset Edge) : ends (E + F) = ends E + ends F := by
  simp only [ends, Multiset.map_add]
  ac_rfl

@[simp] private theorem ends_cons (e : Edge) (E : Multiset Edge) :
    ends (e ::ₘ E) = {e.1} + {e.2} + ends E := by
  rw [← Multiset.singleton_add, ends_add]
  rfl

@[simp] private theorem weight_cons (e : Edge) (E : Multiset Edge) :
    weight (e ::ₘ E) = e.1 * e.2 + weight E := by simp [weight]

@[simp] private theorem weight_add (E F : Multiset Edge) :
    weight (E + F) = weight E + weight F := by simp [weight]

private theorem mem_ends {E : Multiset Edge} {a : ℕ} :
    a ∈ ends E ↔ ∃ e ∈ E, e.1 = a ∨ e.2 = a := by
  simp only [ends, Multiset.mem_add, Multiset.mem_map]
  aesop

private theorem edge_ends (a b : ℕ) :
    ({(edge a b).1} : Multiset ℕ) + {(edge a b).2} = {a} + {b} := by
  rcases le_total a b with h | h
  · simp [edge, min_eq_left h, max_eq_right h]
  · simp [edge, min_eq_right h, max_eq_left h, add_comm]

private theorem edge_weight (a b : ℕ) : (edge a b).1 * (edge a b).2 = a * b := by
  rcases le_total a b with h | h
  · simp [edge, min_eq_left h, max_eq_right h]
  · simp [edge, min_eq_right h, max_eq_left h, mul_comm]

private theorem outer_edge {E : Multiset Edge} (hne : E ≠ 0) (hn : Nested E) :
    ∃ e ∈ E, ∀ f ∈ E, e.1 ≤ f.1 ∧ f.2 ≤ e.2 := by
  classical
  induction E using Multiset.induction_on with
  | empty => contradiction
  | @cons a E ih =>
    have subE : ∀ f ∈ E, f ∈ a ::ₘ E := fun f hf => Multiset.mem_cons_of_mem hf
    by_cases hE : E = 0
    · subst E
      refine ⟨a, by simp, ?_⟩
      simp
    obtain ⟨b, hb, h⟩ := ih hE (fun e he f hf => hn e (subE e he) f (subE f hf))
    have hc : (a.1 ≤ b.1 ∧ b.2 ≤ a.2) ∨ (b.1 ≤ a.1 ∧ a.2 ≤ b.2) := by
      have h₁ := hn a (Multiset.mem_cons_self _ _) b (subE b hb)
      have h₂ := hn b (subE b hb) a (Multiset.mem_cons_self _ _)
      simp only [rises] at h₁ h₂
      omega
    rcases hc with ha | hb'
    · refine ⟨a, by simp, fun f hf => ?_⟩
      rcases Multiset.mem_cons.mp hf with rfl | hf
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨ha.1.trans (h f hf).1, (h f hf).2.trans ha.2⟩
    · refine ⟨b, subE b hb, fun f hf => ?_⟩
      rcases Multiset.mem_cons.mp hf with rfl | hf
      · exact hb'
      · exact h f hf

-- For a fixed multiset of endpoints, the nested matching is the unique minimizer
-- of the sum of endpoint products. Replacing two edges to pair the extreme endpoints
-- gives the induction step.
private theorem matching_minimal (E F : Multiset Edge) (hE : Ordered E) (hF : Ordered F)
    (hn : Nested E) (he : ends E = ends F) :
    weight E ≤ weight F ∧ (weight E = weight F → E = F) := by
  classical
  induction hnCard : E.card using Nat.strong_induction_on generalizing E F with
  | h n ih =>
    by_cases hne : E = 0
    · subst E
      have hz : F = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro e h
        have := mem_ends.mpr ⟨e, h, Or.inl rfl⟩
        rw [← he] at this
        simpa [ends] using this
      subst F
      exact ⟨le_rfl, fun _ => rfl⟩
    obtain ⟨⟨a, b⟩, hab, houter⟩ := outer_edge hne hn
    let E' := E.erase (a,b)
    have hsplit : (a,b) ::ₘ E' = E := Multiset.cons_erase hab
    have hc : E'.card < n := by
      rw [← hsplit, Multiset.card_cons] at hnCard
      omega
    have hsub : ∀ e ∈ E', e ∈ E := fun e h => Multiset.mem_of_mem_erase h
    have hbounded : ∀ x ∈ ends F, a ≤ x ∧ x ≤ b := by
      intro x hx
      rw [← he, mem_ends] at hx
      obtain ⟨e, hem, hx⟩ := hx
      have h := houter e hem
      have ho := hE e hem
      rcases hx with rfl | rfl
      · exact ⟨h.1, ho.trans h.2⟩
      · exact ⟨h.1.trans ho, h.2⟩
    have hh (G : Multiset Edge) (hG : Ordered G) (hg : ends E' = ends G) :=
      ih E'.card hc E' G (fun e h => hE e (hsub e h)) hG
        (fun e h f hf => hn e (hsub e h) f (hsub f hf)) hg rfl
    by_cases hf : (a,b) ∈ F
    · let F' := F.erase (a,b)
      have hsplitF : (a,b) ::ₘ F' = F := Multiset.cons_erase hf
      rw [← hsplit, ← hsplitF, ends_cons, ends_cons, add_right_inj] at he
      obtain ⟨hle, heq⟩ := hh F' (fun e hm => hF e (Multiset.mem_of_mem_erase hm)) he
      rw [← hsplit, ← hsplitF, weight_cons, weight_cons]
      exact ⟨Nat.add_le_add_left hle _, fun h => congrArg _ (heq (Nat.add_left_cancel h))⟩
    · have ha : a ∈ ends F := he ▸ mem_ends.mpr ⟨(a,b), hab, Or.inl rfl⟩
      have hb : b ∈ ends F := he ▸ mem_ends.mpr ⟨(a,b), hab, Or.inr rfl⟩
      obtain ⟨⟨a',c⟩, h1, h1'⟩ := mem_ends.mp ha
      obtain ⟨⟨d,b'⟩, h2, h2'⟩ := mem_ends.mp hb
      have ha' : a' = a := by
        have hlo := (hbounded a' (mem_ends.mpr ⟨_, h1, Or.inl rfl⟩)).1
        have ho := hF _ h1
        simp at h1' ho
        omega
      have hb' : b' = b := by
        have hhi := (hbounded b' (mem_ends.mpr ⟨_, h2, Or.inr rfl⟩)).2
        have ho := hF _ h2
        simp at h2' ho
        omega
      subst a'
      subst b'
      have hlt₁ : a < d := by
        have := (hbounded d (mem_ends.mpr ⟨_, h2, Or.inl rfl⟩)).1
        have hne : d ≠ a := fun e => hf (e ▸ h2)
        omega
      have hlt₂ : c < b := by
        have := (hbounded c (mem_ends.mpr ⟨_, h1, Or.inr rfl⟩)).2
        have hne : c ≠ b := fun e => hf (e ▸ h1)
        omega
      let F₁ := F.erase (a,c)
      have hm : (d,b) ∈ F₁ := by
        apply (Multiset.mem_erase_of_ne _).2 h2
        exact fun e => (ne_of_gt hlt₁) (congrArg Prod.fst e)
      let F₂ := F₁.erase (d,b)
      have hsplitF : (a,c) ::ₘ (d,b) ::ₘ F₂ = F := by
        rw [Multiset.cons_erase hm, Multiset.cons_erase h1]
      have hgate : ends E' = ends (edge c d ::ₘ F₂) := by
        apply add_left_cancel (a := ({a} : Multiset ℕ) + {b})
        rw [← ends_cons (a,b), hsplit, he, ← hsplitF]
        simp only [ends_cons, edge_ends]
        ac_rfl
      obtain ⟨hle, -⟩ := hh _ (by
        intro e hm
        rcases Multiset.mem_cons.mp hm with rfl | hm
        · exact (min_le_left _ _).trans (le_max_left _ _)
        · exact hF e (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hm))) hgate
      rw [weight_cons, edge_weight] at hle
      rw [← hsplit, ← hsplitF, weight_cons, weight_cons, weight_cons]
      have hp : a * b + c * d < a * c + d * b := by
        exact_mod_cast (show (a : ℤ) * b + (c : ℤ) * d < (a : ℤ) * c + (d : ℤ) * b by
          have hda : (0 : ℤ) < (d : ℤ) - a := by exact sub_pos.mpr (by exact_mod_cast hlt₁)
          have hbc : (0 : ℤ) < (b : ℤ) - c := by exact sub_pos.mpr (by exact_mod_cast hlt₂)
          nlinarith only [mul_pos hda hbc])
      simp only [Prod.fst, Prod.snd]
      omega

private def level (E : Multiset Edge) (e : Edge) : Fin 3 := by
  classical
  exact if ∃ a ∈ E, ∃ b ∈ E, rises a b ∧ rises b e then 2
  else if ∃ a ∈ E, rises a e then 1 else 0

private theorem level_lt {E : Multiset Edge} (hs : Standard E)
    {e f : Edge} (he : e ∈ E) (hf : f ∈ E) (h : rises e f) :
    level E e < level E f := by
  classical
  unfold level
  split
  · rename_i h₂
    obtain ⟨a, ha, b, hb, hab, hbe⟩ := h₂
    exact False.elim (hs ⟨a, ha, b, hb, e, he, f, hf, hab, hbe, h⟩)
  · split
    · rename_i h₁
      obtain ⟨a, ha, hae⟩ := h₁
      rw [if_pos ⟨a, ha, e, he, hae, h⟩]
      decide
    · split
      · decide
      · rw [if_pos ⟨e, he, h⟩]
        decide

private abbrev ColorEdge := Fin 3 × Edge

private def fiber (C : Multiset ColorEdge) (i : Fin 3) : Multiset Edge :=
  (C.filter fun e => e.1 = i).map Prod.snd

private def points (C : Multiset ColorEdge) : Multiset (Fin 3 × ℕ) :=
  C.map (fun x => (x.1,x.2.1)) + C.map (fun x => (x.1,x.2.2))

private theorem points_add (C D : Multiset ColorEdge) :
    points (C + D) = points C + points D := by
  simp only [points, Multiset.map_add]
  ac_rfl

private theorem points_fiber (C : Multiset ColorEdge) (i : Fin 3) :
    ends (fiber C i) = ((points C).filter fun x => x.1 = i).map Prod.snd := by
  simp only [ends, fiber, points, Multiset.filter_add, Multiset.map_add,
    Multiset.filter_map, Multiset.map_map, Function.comp_def]

private theorem fiber_cons (e : ColorEdge) (C : Multiset ColorEdge) (i : Fin 3) :
    fiber (e ::ₘ C) i = if e.1 = i then e.2 ::ₘ fiber C i else fiber C i := by
  by_cases h : e.1 = i <;> simp [fiber, h, Multiset.filter_cons_of_pos,
    Multiset.filter_cons_of_neg]

private theorem sum_color_fibers (C : Multiset ColorEdge) :
    C = ∑ i : Fin 3, (fiber C i).map (fun e => (i,e)) := by
  induction C using Multiset.induction_on with
  | empty => simp [fiber]
  | @cons e C ih =>
    rw [Fin.sum_univ_three] at ih ⊢
    calc
      e ::ₘ C = {e} + C := (Multiset.singleton_add _ _).symm
      _ = {e} + _ := congrArg (fun E : Multiset ColorEdge => {e} + E) ih
      _ = _ := by
        obtain ⟨i,e⟩ := e
        fin_cases i <;> simp only [fiber_cons, id_eq, Prod.fst, Prod.snd] <;>
          norm_num <;> simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, if_pos rfl,
            if_true, Multiset.map_cons, ← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton] <;> ac_rfl

private theorem mMapSum {ι α β : Type*} (s : Finset ι) (f : α → β) (g : ι → Multiset α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

private theorem weight_fibers (C : Multiset ColorEdge) :
    weight (C.map Prod.snd) = ∑ i : Fin 3, weight (fiber C i) := by
  conv_lhs => rw [sum_color_fibers C, mMapSum]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_id']
  exact map_sum (show Multiset Edge →+ ℕ from
    { toFun := weight, map_zero' := by simp [weight], map_add' := weight_add }) _ _

private theorem fibers_injective {C D : Multiset ColorEdge}
    (h : ∀ i, fiber C i = fiber D i) : C = D := by
  rw [sum_color_fibers C, sum_color_fibers D]
  simp only [h]

private theorem colored_minimal (C D : Multiset ColorEdge)
    (hC : Ordered (C.map Prod.snd)) (hD : Ordered (D.map Prod.snd))
    (hn : ∀ i, Nested (fiber C i)) (hp : points C = points D) :
    weight (C.map Prod.snd) ≤ weight (D.map Prod.snd) ∧
      (weight (C.map Prod.snd) = weight (D.map Prod.snd) → C = D) := by
  have ho {E : Multiset ColorEdge} (h : Ordered (E.map Prod.snd)) (i) :
      Ordered (fiber E i) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp he
    exact h _ (Multiset.mem_map.mpr ⟨_, (Multiset.mem_filter.mp hx).1, rfl⟩)
  have hh (i : Fin 3) := matching_minimal (fiber C i) (fiber D i) (ho hC i) (ho hD i)
    (hn i) (by rw [points_fiber, points_fiber, hp])
  rw [weight_fibers, weight_fibers]
  refine ⟨Finset.sum_le_sum fun i _ => (hh i).1, fun he => fibers_injective fun i => ?_⟩
  apply (hh i).2
  have h₀ := (hh 0).1
  have h₁ := (hh 1).1
  have h₂ := (hh 2).1
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at he
  fin_cases i
  · change weight (fiber C 0) = weight (fiber D 0); omega
  · change weight (fiber C 1) = weight (fiber D 1); omega
  · change weight (fiber C 2) = weight (fiber D 2); omega

private def color (E : Multiset Edge) : Multiset ColorEdge :=
  E.map fun e => (level E e,e)

private theorem fiber_color_nested {E : Multiset Edge} (hs : Standard E)
    (i : Fin 3) : Nested (fiber (color E) i) := by
  have hm {e : Edge} (he : e ∈ fiber (color E) i) : e ∈ E ∧ level E e = i := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp he
    obtain ⟨hx, hc⟩ := Multiset.mem_filter.mp hx
    obtain ⟨e, he', rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨he',hc⟩
  intro e he f hf h
  have hlt := level_lt hs (hm he).1 (hm hf).1 h
  rw [(hm he).2, (hm hf).2] at hlt
  exact lt_irrefl _ hlt

private structure Monomial where
  pairs : Multiset Edge
  triple : Option (Fin 3 → ℕ)
  deriving DecidableEq

private def shift (e : Edge) : Edge := (e.1 + 3,e.2 + 3)

-- Encode a triple as three edges from fixed vertices preceding the ordinary labels.
-- A four-edge chain can use an initial segment of these three edges and ordinary
-- edges for the rest.
private def augment (m : Monomial) : Multiset Edge :=
  m.pairs.map shift +
    match m.triple with
    | none => 0
    | some t => ∑ i : Fin 3, {(i.val, t i + 3)}

private def Sorted (m : Monomial) : Prop :=
  Ordered m.pairs ∧ ∀ t, m.triple = some t → StrictMono t

private def Normal (m : Monomial) : Prop := Sorted m ∧ Standard (augment m)

private abbrev pairColors (m : Monomial) := Fin m.pairs.toList.length → Fin 3

private def shadePairs (m : Monomial) (f : pairColors m) : Multiset ColorEdge :=
  ∑ i : Fin m.pairs.toList.length, {(f i, shift (m.pairs.toList.get i))}

private def shadeTriple (m : Monomial) (σ : Equiv.Perm (Fin 3)) : Multiset ColorEdge :=
  match m.triple with
  | none => 0
  | some t => ∑ i : Fin 3, {(i, (i.val, t (σ i) + 3))}

private def shade (m : Monomial) (f : pairColors m) (σ : Equiv.Perm (Fin 3)) :
    Multiset ColorEdge := shadePairs m f + shadeTriple m σ

private theorem unshadePairs (m : Monomial) (f : pairColors m) :
    (shadePairs m f).map Prod.snd = m.pairs.map shift := by
  classical
  have h (l : List Edge) :
      (∑ i : Fin l.length, ({shift (l.get i)} : Multiset Edge)) = (↑l : Multiset Edge).map shift := by
    induction l with
    | nil => simp
    | cons a l ih =>
      change (∑ i : Fin (l.length+1), ({shift ((a :: l).get i)} : Multiset Edge)) = _
      rw [Fin.sum_univ_succ]
      change {shift a} + (∑ i : Fin l.length, {shift (l.get i)}) = _
      rw [ih]
      rfl
  simpa only [shadePairs, mMapSum, Multiset.map_singleton, Multiset.coe_toList] using h m.pairs.toList

private theorem augment_ordered {m : Monomial} (h : Sorted m) : Ordered (augment m) := by
  intro e he
  unfold augment at he
  rcases Multiset.mem_add.mp he with he | he
  · obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp he
    simpa [shift] using h.1 p hp
  · cases hmt : m.triple with
    | none => simp [hmt] at he
    | some t =>
      simp only [hmt, Fin.sum_univ_three, Multiset.mem_add, Multiset.mem_singleton] at he
      rcases he with (rfl | rfl) | rfl <;> simp <;> omega

private theorem shade_weight (m : Monomial) (f : pairColors m) (σ : Equiv.Perm (Fin 3))
    (hm : Sorted m) : weight ((shade m f σ).map Prod.snd) ≤ weight (augment m) ∧
    (weight ((shade m f σ).map Prod.snd) = weight (augment m) →
      m.triple = none ∨ σ = 1) := by
  classical
  have ws (g : Fin 3 → ℕ) :
      weight (∑ i : Fin 3, ({(i.val,g i + 3)} : Multiset Edge)) =
        ∑ i : Fin 3, i.val * (g i + 3) := by
    simp [Fin.sum_univ_three, weight, Multiset.map_add]
  cases ht : m.triple with
  | none =>
    simp [shade, shadeTriple, augment, ht, unshadePairs]
  | some t =>
    have h := hm.2 t ht
    have hv : StrictMono (fun (i : Fin 3) => i.val) := fun _ _ h => h
    have hg : StrictMono (fun i : Fin 3 => t i + 3) := fun _ _ hx => Nat.add_lt_add_right (h hx) _
    have hcov : Monovary (fun i : Fin 3 => i.val) (fun i => t i + 3) :=
      fun i j hlt => hv.monotone (le_of_lt (hg.lt_iff_lt.mp hlt))
    have hw := hcov.sum_mul_comp_perm_le_sum_mul (σ := σ)
    have he := hcov.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ)
    simp only [shade, shadeTriple, augment, ht, Multiset.map_add,
      mMapSum, Multiset.map_singleton, unshadePairs, weight_add, ws,
      Option.some_ne_none, false_or, add_right_inj, add_le_add_iff_left]
    constructor
    · exact hw
    · intro heq
      have hh := he.mp heq
      suffices hmono : StrictMono σ from Equiv.ext (congrFun hmono.eq_id)
      intro i j hij
      by_contra hn
      have hne := σ.injective.ne (ne_of_lt hij)
      have hrev : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hne)
      have := hh (i := j) (j := i) (show (fun i => t i + 3) (σ j) < (fun i => t i + 3) (σ i) from hg hrev)
      exact (not_le_of_gt hij) this

private theorem tint_level (m : Monomial) (t : Fin 3 → ℕ) (ht : m.triple = some t)
    (hts : StrictMono t) (i : Fin 3) : level (augment m) (i.val,t i + 3) = i := by
  classical
  have hm (j : Fin 3) : (j.val,t j + 3) ∈ augment m := by
    unfold augment
    rw [ht, Multiset.mem_add]
    right
    change (j.val,t j+3) ∈ (∑ i : Fin 3, ({(i.val,t i+3)} : Multiset Edge))
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp
  have hr {j k : Fin 3} (h : j < k) : rises (j.val,t j+3) (k.val,t k+3) :=
    ⟨h, Nat.add_lt_add_right (hts h) _⟩
  fin_cases i
  · have h₁ : ¬ ∃ a ∈ augment m, rises a (0,t 0+3) := by
      rintro ⟨a, -, h⟩
      exact Nat.not_lt_zero _ h.1
    have h₂ : ¬ ∃ a ∈ augment m, ∃ b ∈ augment m,
          rises a b ∧ rises b (0,t 0+3) := by
      rintro ⟨a, -, b, hb, -, h⟩
      exact h₁ ⟨b,hb,h⟩
    exact if_neg h₂ |>.trans (if_neg h₁)
  · have h₁ : ∃ a ∈ augment m, rises a (1,t 1+3) := ⟨_, hm 0, hr (by decide : (0 : Fin 3) < 1)⟩
    have h₂ : ¬ ∃ a ∈ augment m, ∃ b ∈ augment m,
          rises a b ∧ rises b (1,t 1+3) := by
      rintro ⟨a, -, b, -, hab, hb⟩
      have ha := hab.1
      have hb' : b.1 < 1 := hb.1
      omega
    exact if_neg h₂ |>.trans (if_pos h₁)
  · have h₂ : ∃ a ∈ augment m, ∃ b ∈ augment m, rises a b ∧ rises b (2,t 2+3) :=
      ⟨_, hm 0, _, hm 1, hr (by decide : (0 : Fin 3) < 1), hr (by decide : (1 : Fin 3) < 2)⟩
    exact if_pos h₂

private def canonicalColors (m : Monomial) : pairColors m :=
  fun i => level (augment m) (shift (m.pairs.toList.get i))

private theorem shade_canonical (m : Monomial) (h : Sorted m) :
    shade m (canonicalColors m) 1 = color (augment m) := by
  classical
  have hp :
      shadePairs m (canonicalColors m) =
        (m.pairs.map shift).map (fun e => (level (augment m) e,e)) := by
    rw [← unshadePairs m (canonicalColors m)]
    simp [shadePairs, canonicalColors, mMapSum]
  simp only [shade, color, augment, Multiset.map_add, hp]
  cases ht : m.triple with
  | none => simp [shadeTriple, ht]
  | some t =>
    simp only [shadeTriple, ht, Equiv.Perm.one_apply, mMapSum, Multiset.map_singleton]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hh := tint_level m t ht (h.2 t ht) i
    rw [augment, ht] at hh
    rw [hh]

private theorem augment_injective : Function.Injective augment := by
  intro m n h
  have hp (m : Monomial) :
      (augment m).filter (fun e => 3 ≤ e.1) = m.pairs.map shift := by
    cases ht : m.triple <;> simp [augment, ht, Multiset.filter_add,
      Multiset.filter_map, Function.comp_def, shift, Fin.sum_univ_three]
  have hpn := congrArg (fun E : Multiset Edge => E.filter (fun e => 3 ≤ e.1)) h
  rw [hp, hp] at hpn
  have hs : Function.Injective shift := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [shift] using h
  have hpair := Multiset.map_injective hs hpn
  have hh (m : Monomial) (i : Fin 3) :
      (augment m).filter (fun e => e.1 = i.val) =
        match m.triple with
        | none => 0
        | some t => {(i.val,t i+3)} := by
    have hn (a : ℕ) : a + 3 ≠ i.val := by omega
    cases ht : m.triple
    · simp [augment, ht, Multiset.filter_map, Function.comp_def, shift, hn]
    · fin_cases i <;> norm_num [augment, ht, Multiset.filter_add, Multiset.filter_map,
        Function.comp_def, shift, Fin.sum_univ_three, hn, Multiset.filter_singleton] <;> rfl
  have ht (i : Fin 3) := congrArg (fun E : Multiset Edge => E.filter (fun e => e.1 = i.val)) h
  simp only [hh] at ht
  have htriple : m.triple = n.triple := by
    cases h₁ : m.triple <;> cases h₂ : n.triple <;> simp only [h₁,h₂] at ht ⊢
    · exact False.elim (by simpa using ht 0)
    · exact False.elim (by simpa using ht 0)
    · congr
      funext i
      simpa using ht i
  cases m
  cases n
  cases hpair
  cases htriple
  rfl

private theorem shade_ordered (m : Monomial) (f : pairColors m) (σ : Equiv.Perm (Fin 3))
    (hm : Sorted m) : Ordered ((shade m f σ).map Prod.snd) := by
  intro e he
  rw [shade, Multiset.map_add, unshadePairs] at he
  rcases Multiset.mem_add.mp he with he | he
  · obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp he
    simpa [shift] using hm.1 p hp
  · cases hmt : m.triple with
    | none => simp [shadeTriple, hmt] at he
    | some t =>
      have htmap : (shadeTriple m σ).map Prod.snd =
          ∑ i : Fin 3, {(i.val,t (σ i) + 3)} := by
        simp only [shadeTriple, hmt, mMapSum, Multiset.map_singleton]
      rw [htmap] at he
      simp only [Fin.sum_univ_three, Multiset.mem_add, Multiset.mem_singleton] at he
      rcases he with (rfl | rfl) | rfl <;> simp

private def permutations (m : Monomial) : Finset (Equiv.Perm (Fin 3)) :=
  if m.triple.isSome then Finset.univ else {1}

private theorem perm_one_mem (m : Monomial) : (1 : Equiv.Perm (Fin 3)) ∈ permutations m := by
  cases h : m.triple <;> simp [permutations, h]

private theorem shade_compare {m n : Monomial} (hm : Normal m) (hn : Sorted n)
    (f : pairColors n) (σ : Equiv.Perm (Fin 3)) (hσ : σ ∈ permutations n)
    (h : points (shade n f σ) = points (color (augment m))) :
    weight (augment m) ≤ weight (augment n) ∧
    (weight (augment m) = weight (augment n) →
      ∃ (e : n = m), e ▸ f = canonicalColors m ∧ σ = 1) := by
  have hc : (color (augment m)).map Prod.snd = augment m := by
    simp [color]
  have hmin := colored_minimal (color (augment m)) (shade n f σ)
    (by rw [hc]; exact augment_ordered hm.1) (shade_ordered n f σ hn)
    (fiber_color_nested hm.2) h.symm
  rw [hc] at hmin
  have hw := shade_weight n f σ hn
  refine ⟨hmin.1.trans hw.1, fun he => ?_⟩
  have hweight : weight ((shade n f σ).map Prod.snd) = weight (augment n) := by omega
  have hs : σ = 1 := by
    rcases hw.2 hweight with hn' | hs
    · simpa [permutations, hn'] using hσ
    · exact hs
  subst σ
  have hmatch := hmin.2 (he.trans hweight.symm)
  have hunshade (n : Monomial) (f : pairColors n) :
      (shade n f 1).map Prod.snd = augment n := by
    cases hn' : n.triple <;> simp [shade, shadeTriple, augment, hn', mMapSum, unshadePairs]
  have hnm : n = m := augment_injective (by rw [← hunshade n f, ← hc, hmatch])
  subst n
  refine ⟨rfl, ?_, rfl⟩
  funext i
  have he : (f i, shift (m.pairs.toList.get i)) ∈ shade m f 1 := by
    apply Multiset.mem_add.mpr
    left
    exact Multiset.mem_of_le (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
      (by simp)
  rw [← hmatch] at he
  obtain ⟨e, -, h⟩ := Multiset.mem_map.mp he
  exact (congrArg Prod.fst h).symm.trans (congrArg (level (augment m)) (congrArg Prod.snd h))

private abbrev Poly (R : Type*) [CommRing R] := MvPolynomial (Fin 3 × ℕ) R

private def supportMonomial {R : Type*} [CommRing R] (P : Multiset (Fin 3 × ℕ)) : Poly R :=
  MvPolynomial.monomial P.toFinsupp 1

private theorem supportMonomial_add {R : Type*} [CommRing R] (P Q : Multiset (Fin 3 × ℕ)) :
    supportMonomial (P+Q) = (supportMonomial P : Poly R) * supportMonomial Q := by
  simp [supportMonomial, MvPolynomial.monomial_mul]

private def coordinatePoly {R : Type*} [CommRing R] (m : Monomial) : Poly R :=
  ∑ f : pairColors m, ∑ σ ∈ permutations m,
    (Equiv.Perm.sign σ : ℤ) • supportMonomial (points (shade m f σ))

-- Color the edges by the length of the longest chain ending at each edge.
-- The resulting coordinate monomial determines a minimum-weight matching in each
-- color, and singles out a coefficient of a maximum-weight term.
private theorem coordinate_independent {R : Type*} [CommRing R] (s : Finset Monomial)
    (h : ∀ m ∈ s, Normal m) (c : Monomial → R)
    (hz : ∑ m ∈ s, MvPolynomial.C (c m) * coordinatePoly m = 0) :
    ∀ m ∈ s, c m = 0 := by
  classical
  have aux (t : Finset Monomial) (ht : ∀ m ∈ t, Normal m)
      (hz : ∑ m ∈ t, MvPolynomial.C (c m) * coordinatePoly m = 0) : ∀ m ∈ t, c m = 0 := by
    induction t using Finset.strongInduction with
    | H t ih =>
      intro m hm
      obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image t (weight ∘ augment) ⟨m,hm⟩
      let d := points (color (augment b))
      have hc : c b = 0 := by
        have hcoeff := congrArg (MvPolynomial.coeff d.toFinsupp) hz
        simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, coordinatePoly, MvPolynomial.coeff_smul] at hcoeff
        rw [Finset.sum_eq_single b] at hcoeff
        · rw [Finset.sum_eq_single (canonicalColors b)] at hcoeff
          · rw [Finset.sum_eq_single 1] at hcoeff
            · simpa [shade_canonical b (ht b hb).1, supportMonomial, d] using hcoeff
            · intro σ hσ hne
              have hh : points (shade b (canonicalColors b) σ) ≠ d := by
                intro eq
                obtain ⟨_, _, he⟩ := (shade_compare (ht b hb) (ht b hb).1 _ _ hσ eq).2 rfl
                contradiction
              simp [supportMonomial, ne_comm, hh, Multiset.toFinsupp.injective.eq_iff]
            · simp [perm_one_mem]
          · intro f _ hne
            apply Finset.sum_eq_zero
            intro σ hσ
            have hh : points (shade b f σ) ≠ d := by
              intro eq
              obtain ⟨e, hf, _⟩ := (shade_compare (ht b hb) (ht b hb).1 _ _ hσ eq).2 rfl
              cases e
              exact hne hf
            simp [supportMonomial, ne_comm, hh, Multiset.toFinsupp.injective.eq_iff]
          · simp
        · intro n hn hne
          suffices h0 : ∑ f : pairColors n, ∑ σ ∈ permutations n,
              (Equiv.Perm.sign σ : ℤ) •
                MvPolynomial.coeff d.toFinsupp (supportMonomial (points (shade n f σ)) : Poly R) = 0 by
            rw [h0, mul_zero]
          apply Finset.sum_eq_zero
          intro f _
          apply Finset.sum_eq_zero
          intro σ hσ
          have hh : points (shade n f σ) ≠ d := by
            intro eq
            have hx := shade_compare (ht b hb) (ht n hn).1 _ _ hσ eq
            obtain ⟨e, _, _⟩ := hx.2 (le_antisymm hx.1 (hmax n hn))
            exact hne e
          simp [supportMonomial, ne_comm, hh, Multiset.toFinsupp.injective.eq_iff]
        · simp [hb]
      by_cases hmb : m = b
      · simpa [hmb] using hc
      · apply ih (t.erase b) (Finset.erase_ssubset hb)
        · exact fun n hn => ht n (Finset.mem_of_mem_erase hn)
        · have hs := Finset.sum_erase_add (f := fun n => MvPolynomial.C (c n) * coordinatePoly n) t hb
          simpa [hc, hz] using hs
        · exact Finset.mem_erase.mpr ⟨hmb,hm⟩
  exact aux s h hz


private def rankTable : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![0, 1, 3, 2],
    ![0, 2, 1, 3],
    ![0, 2, 3, 1],
    ![0, 3, 1, 2],
    ![0, 3, 2, 1],
    ![1, 0, 2, 3],
    ![1, 0, 3, 2],
    ![1, 2, 0, 3],
    ![1, 2, 3, 0],
    ![1, 3, 0, 2],
    ![1, 3, 2, 0],
    ![2, 0, 1, 3],
    ![2, 0, 3, 1],
    ![2, 1, 0, 3],
    ![2, 1, 3, 0],
    ![2, 3, 0, 1],
    ![2, 3, 1, 0],
    ![3, 0, 1, 2],
    ![3, 0, 2, 1],
    ![3, 1, 0, 2],
    ![3, 1, 2, 0],
    ![3, 2, 0, 1],
    ![3, 2, 1, 0]]

private def rankSigns : Fin 24 → ℤ :=
  ![1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1]

private theorem rankTable_injective (i : Fin 24) : Function.Injective (rankTable i) := by
  have h : ∀ i, ∀ a b, rankTable i a = rankTable i b → a = b := by decide
  exact h i

private theorem rankTable_ne_identity {i : Fin 24} (hi : i ≠ 0) : rankTable i ≠ id := by
  have h : ∀ i, i ≠ 0 → ∃ j, rankTable i j ≠ j := by decide
  obtain ⟨j,hj⟩ := h i hi
  exact fun e => hj (congrFun e j)

private def rankPerm (i : Fin 24) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (rankTable i) ⟨rankTable_injective i,
    Finite.injective_iff_surjective.mp (rankTable_injective i)⟩

private def admissible (k : Fin 4) (i : Fin 24) : Prop :=
  (1 < k.val → rankTable i 0 < rankTable i 1) ∧
  (2 < k.val → rankTable i 1 < rankTable i 2)

private instance (k : Fin 4) (i : Fin 24) : Decidable (admissible k i) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def rankIndices (k : Fin 4) : Finset (Fin 24) :=
  Finset.univ.filter (admissible k)

private def tailIndices (k : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun i => k ≤ i

private def rankTriple (k : Fin 4) (y : Fin 4 → ℕ) (t : Fin 3 → ℕ)
    (j : Fin 24) : Fin 3 → ℕ :=
  fun i => if i.val < k.val then y (rankTable j i.castSucc) else t i

private def rankMonomial (k : Fin 4) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ)
    (j : Fin 24) : Monomial :=
  ⟨∑ i ∈ tailIndices k, {edge (x i) (y (rankTable j i))},
    if k = 0 then none else some (rankTriple k y t j)⟩

-- The four-variable alternating sum has a distinguished term. The rearrangement
-- inequality makes every other summand strictly smaller in the weight of ordinary edges.
private theorem rank_cost {k : Fin 4} {x y : Fin 4 → ℕ}
    (hy : StrictMono y) (hx : StrictMonoOn x {i | k ≤ i}) {j : Fin 24}
    (hj : j ∈ rankIndices k) (hjne : j ≠ 0) (t : Fin 3 → ℕ) :
    weight ((rankMonomial k x y t j).pairs.map shift) <
      weight ((rankMonomial k x y t 0).pairs.map shift) := by
  classical
  let f (i : Fin 4) := if k ≤ i then x i + 3 else 0
  let g (i : Fin 4) := y i + 3
  have hfm : Monotone f := by
    intro i l hil
    dsimp [f]
    split <;> split
    · rename_i hi hl
      exact Nat.add_le_add_right (hx.monotoneOn hi hl hil) _
    · omega
    · exact Nat.zero_le _
    · rfl
  have hgm : StrictMono g := fun i l h => Nat.add_lt_add_right (hy h) _
  have hcov : Monovary f g := fun _ _ h => hfm (hgm.lt_iff_lt.mp h).le
  have he (a b : ℕ) : (shift (edge a b)).1 * (shift (edge a b)).2 =
      (a+3)*(b+3) := by
    rcases le_total a b with h | h <;> simp [shift, edge, min_eq_left, min_eq_right,
      max_eq_left, max_eq_right, h, mul_comm]
  have hw (j : Fin 24) :
      weight ((rankMonomial k x y t j).pairs.map shift) = ∑ i, f i * g (rankTable j i) := by
    simp only [rankMonomial, mMapSum, Multiset.map_singleton, tailIndices]
    let W : Multiset Edge →+ ℕ :=
      ⟨⟨weight, by simp [weight]⟩,weight_add⟩
    change W _ = _
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if k ≤ i then weight ({shift (edge (x i) (y (rankTable j i)))} : Multiset Edge)
      else 0) = f i * g (rankTable j i)
    simp only [weight, Multiset.map_singleton, Multiset.sum_singleton, he, f, g]
    split <;> simp
  rw [hw, hw]
  have h0 : rankTable 0 = id := by decide
  simp only [h0, id_eq]
  change (∑ i, f i * g (rankPerm j i)) < ∑ i, f i * g i
  apply (hcov.sum_mul_comp_perm_lt_sum_mul_iff (σ := rankPerm j)).2
  intro hc
  apply rankTable_ne_identity hjne
  change ((rankPerm j : Fin 4 → Fin 4) = id)
  apply StrictMono.eq_id
  intro i l hil
  by_cases hk : k ≤ l
  · have hfl : f i < f l := by
      by_cases hi : k ≤ i
      · exact by simpa [f, hi, hk] using hx hi hk hil
      · simp [f, hi, hk]
    by_contra hn
    have hne := (rankPerm j).injective.ne (ne_of_lt hil)
    have hrev : rankPerm j l < rankPerm j i :=
      lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hne)
    exact (not_le_of_gt hfl) (hc (i := l) (j := i) (hgm hrev))
  · have hj' := (Finset.mem_filter.mp hj).2
    have hp : ∀ (k : Fin 4) (j : Fin 24) (i l : Fin 4),
        admissible k j → i < l → ¬ k ≤ l → rankTable j i < rankTable j l := by decide
    exact hp k j i l hj' hil hk

private theorem augment_main (m : Monomial) (e : Edge) (h : e ∈ augment m) :
    (∃ p ∈ m.pairs, shift p = e) ∨
      ∃ (t : Fin 3 → ℕ) (i : Fin 3), m.triple = some t ∧ e = (i.val,t i + 3) := by
  classical
  unfold augment at h
  rcases Multiset.mem_add.mp h with h | h
  · exact Or.inl (Multiset.mem_map.mp h)
  · right
    cases ht : m.triple with
    | none => simp [ht] at h
    | some t =>
      simp only [ht, Fin.sum_univ_three, Multiset.mem_add, Multiset.mem_singleton] at h
      rcases h with (h | h) | h
      · exact ⟨t,0,rfl,h⟩
      · exact ⟨t,1,rfl,h⟩
      · exact ⟨t,2,rfl,h⟩

private theorem rank_zero (k : Fin 4) : (0 : Fin 24) ∈ rankIndices k := by
  have h : ∀ k, (0 : Fin 24) ∈ rankIndices k := by decide
  exact h k

private theorem first_rank_perm (i : Fin 4) : rankTable 0 i = i := by
  have h : ∀ i, rankTable 0 i = i := by decide
  exact h i

private theorem first_rank_sign : rankSigns 0 = 1 := rfl

private theorem sum_singletons {α ι : Type*} (s : Finset ι) (f : ι → α) :
    (∑ i ∈ s, ({f i} : Multiset α)) = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih, Multiset.singleton_add]

private theorem extract_rank {m : Monomial} (hm : Sorted m) (hs : ¬ Standard (augment m)) :
    ∃ (k : Fin 4) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) (rest : Multiset Edge),
      StrictMono y ∧ StrictMonoOn x {i | k ≤ i} ∧
      m.pairs = rest + (rankMonomial k x y t 0).pairs ∧
      (if k = 0 then True else m.triple = (rankMonomial k x y t 0).triple) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hbc,hcd⟩ := not_not.mp hs
  let g : Fin 4 → Edge := ![a,b,c,d]
  have hg (i : Fin 4) : g i ∈ augment m := by
    fin_cases i <;> assumption
  have h₁ : StrictMono (fun i => (g i).1) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab.1
    · exact hbc.1
    · exact hcd.1
  have h₂ : StrictMono (fun i => (g i).2) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab.2
    · exact hbc.2
    · exact hcd.2
  have ge₁ (i : Fin 4) : i.val ≤ (g i).1 := by
    have h₀₁ : (g 0).1 < (g 1).1 := h₁ (by decide : (0 : Fin 4) < 1)
    have h₁₂ : (g 1).1 < (g 2).1 := h₁ (by decide : (1 : Fin 4) < 2)
    have h₂₃ : (g 2).1 < (g 3).1 := h₁ (by decide : (2 : Fin 4) < 3)
    fin_cases i
    · exact Nat.zero_le _
    · change 1 ≤ (g 1).1; omega
    · change 2 ≤ (g 2).1; omega
    · change 3 ≤ (g 3).1; omega
  let k : Fin 4 := if 3 ≤ (g 0).1 then 0 else
    if 3 ≤ (g 1).1 then 1 else if 3 ≤ (g 2).1 then 2 else 3
  have hk (i : Fin 4) : k ≤ i ↔ 3 ≤ (g i).1 := by
    have mono : Monotone (fun i => (g i).1) := h₁.monotone
    dsimp [k]
    split
    · rename_i h
      have hh : (g 0).1 ≤ (g i).1 := mono (Fin.zero_le i)
      exact iff_of_true (Fin.zero_le i) (h.trans hh)
    · rename_i h0
      split
      · rename_i h1
        exact ⟨fun h => h1.trans (mono h), fun h => by
          by_contra hn
          have hh : i ≤ 0 := by omega
          exact h0 (h.trans (mono hh))⟩
      · rename_i h1
        split
        · rename_i h2
          exact ⟨fun h => h2.trans (mono h), fun h => by
            by_contra hn
            have hh : i ≤ 1 := by omega
            exact h1 (h.trans (mono hh))⟩
        · rename_i h2
          exact ⟨fun h => (ge₁ 3).trans (mono h), fun h => by
            by_contra hn
            have hh : i ≤ 2 := by omega
            exact h2 (h.trans (mono hh))⟩
  let t := m.triple.getD (fun _ => 0)
  let x (i : Fin 4) := (g i).1 - 3
  let y (i : Fin 4) := if hi : i.val < k.val then t ⟨i.val, by omega⟩ else (g i).2 - 3
  have hiTriple (i : Fin 4) (hi : i.val < k.val) :
      ∃ j : Fin 3, m.triple = some t ∧ i.val ≤ j.val ∧ (g i).2 = t j + 3 := by
    rcases augment_main m (g i) (hg i) with h | ⟨u,j,htu,hej⟩
    · obtain ⟨p,hp,he⟩ := h
      have hh : 3 ≤ (g i).1 := by rw [← he]; simp [shift]
      exact False.elim ((not_le_of_gt hi) ((hk i).2 hh))
    · have htu' : t = u := by simp [t, htu]
      refine ⟨j, htu'.symm ▸ htu, ?_, ?_⟩
      · have htt := ge₁ i
        rwa [hej] at htt
      · simpa [hej, htu']
  have hx : StrictMonoOn x {i | k ≤ i} := by
    intro i hi j hj hij
    show x i < x j
    have hi : k ≤ i := hi
    have hlt : (g i).1 < (g j).1 := h₁ hij
    have hi' := (hk i).1 hi
    dsimp [x]
    omega
  have hy : StrictMono y := by
    intro i j hij
    by_cases hj : j.val < k.val
    · have hi : i.val < k.val := lt_trans hij hj
      have ht := (hiTriple i hi).choose_spec.1
      simpa only [y, dif_pos hi, dif_pos hj] using
        hm.2 t ht (show (⟨i.val, by omega⟩ : Fin 3) < ⟨j.val, by omega⟩ from hij)
    · by_cases hi : i.val < k.val
      · obtain ⟨r,ht,hir,hr⟩ := hiTriple i hi
        have hle := (hm.2 t ht).monotone (show (⟨i.val, by omega⟩ : Fin 3) ≤ r from hir)
        have hlt : (g i).2 < (g j).2 := h₂ hij
        simp only [y, dif_pos hi, dif_neg hj]
        omega
      · have hge := (augment_ordered hm (g i) (hg i))
        have hleft := (hk i).mp (le_of_not_gt hi)
        have hlt : (g i).2 < (g j).2 := h₂ hij
        simp only [y, dif_neg hi, dif_neg hj]
        omega
  have hp (i : Fin 4) (hi : k ≤ i) :
      edge (x i) (y i) ∈ m.pairs ∧ shift (edge (x i) (y i)) = g i := by
    rcases augment_main m (g i) (hg i) with ⟨p,hp,he⟩ | ⟨u,j,_,hej⟩
    · have hne : ¬ i.val < k.val := not_lt_of_ge hi
      have hx' : x i = p.1 := by simp [x, ← he, shift]
      have hy' : y i = p.2 := by
        dsimp only [y]
        rw [dif_neg hne]
        simp [← he, shift]
      have h' := hm.1 p hp
      have eh : edge p.1 p.2 = p := by simp [edge, min_eq_left h', max_eq_right h']
      simpa only [hx', hy', eh] using And.intro hp he
    · have hl := (hk i).mp hi
      rw [hej] at hl
      omega
  have hle : (rankMonomial k x y t 0).pairs ≤ m.pairs := by
    simp only [rankMonomial, first_rank_perm, sum_singletons]
    apply (Multiset.le_iff_subset ?_).2
    · intro p hp'
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hp'
      exact (hp i (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2).1
    · apply (Multiset.nodup_map_iff_inj_on (Finset.nodup _)).2
      intro i hi j hj h
      have hi' := (hp i (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2).2
      have hj' := (hp j (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2).2
      apply h₁.injective
      change (g i).1 = (g j).1
      rw [← hi', ← hj', h]
  obtain ⟨r,hr⟩ := exists_add_of_le hle
  refine ⟨k,x,y,t,r,hy,hx,hr.trans (add_comm _ _),?_⟩
  split
  · trivial
  · rename_i hne
    have hi : (0 : Fin 4).val < k.val := by omega
    obtain ⟨_,ht,_,_⟩ := hiTriple 0 hi
    rw [ht]
    simp only [rankMonomial, hne, if_false, Option.some.injEq]
    funext j
    simp only [rankTriple, first_rank_perm]
    by_cases hj : j.val < k.val
    · rw [if_pos hj]
      dsimp only [y]
      rw [dif_pos (show j.castSucc.val < k.val from hj)]
      rfl
    · rw [if_neg hj]

private def qProd {R : Type*} [CommRing R] (q : ℕ → ℕ → R) (E : Multiset Edge) : R :=
  (E.map fun e => q e.1 e.2).prod

private def pFactor {R : Type*} [CommRing R] (p : (Fin 3 → ℕ) → R)
    (t : Option (Fin 3 → ℕ)) : R := t.elim 1 p

private def monEval {R : Type*} [CommRing R] (q : ℕ → ℕ → R) (p : (Fin 3 → ℕ) → R)
    (m : Monomial) : R := qProd q m.pairs * pFactor p m.triple

private def rankEval {R : Type*} [CommRing R] (q : ℕ → ℕ → R) (p : (Fin 3 → ℕ) → R)
    (k : Fin 4) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) : R :=
  ∑ j ∈ rankIndices k, rankSigns j •
    ((∏ i ∈ tailIndices k, q (x i) (y (rankTable j i))) *
      (if k = 0 then 1 else p (rankTriple k y t j)))

private theorem qProd_add {R : Type*} [CommRing R] (q : ℕ → ℕ → R) (E F : Multiset Edge) :
    qProd q (E + F) = qProd q E * qProd q F := by simp [qProd]

private theorem qProd_singletons {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    {α : Type*} (s : Finset α) (f : α → Edge) :
    qProd q (∑ i ∈ s, {f i}) = ∏ i ∈ s, q (f i).1 (f i).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qProd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, qProd_add, ih]
    simp [qProd]

private theorem q_edge {R : Type*} [CommRing R] {q : ℕ → ℕ → R}
    (hq : ∀ a b, q a b = q b a) (a b : ℕ) :
    q (edge a b).1 (edge a b).2 = q a b := by
  rcases le_total a b with h | h
  · simp [edge, h]
  · simp [edge, min_eq_right h, max_eq_left h, hq b a]

private theorem rankEval_eq {R : Type*} [CommRing R] {q : ℕ → ℕ → R}
    (hq : ∀ a b, q a b = q b a) (p : (Fin 3 → ℕ) → R)
    (k : Fin 4) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) :
    rankEval q p k x y t =
      ∑ j ∈ rankIndices k, rankSigns j • monEval q p (rankMonomial k x y t j) := by
  unfold rankEval
  apply Finset.sum_congr rfl
  intro j _
  simp only [monEval, rankMonomial, qProd_singletons, q_edge hq]
  by_cases hk : k = 0 <;> simp [hk, pFactor]

private def vecDot {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R) (a b : ℕ) : R :=
  dotProduct (v a) (v b)

private def vecVol {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R) (t : Fin 3 → ℕ) : R :=
  dotProduct (v (t 0)) (crossProduct (v (t 1)) (v (t 2)))

private theorem vol_det {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R) (t : Fin 3 → ℕ) :
    vecVol v t = Matrix.det (Matrix.of fun i j => v (t i) j) := by
  rw [vecVol, triple_product_eq_det]
  congr 1
  ext i j
  fin_cases i <;> rfl

private theorem eval_supportMonomial {R : Type*} [CommRing R] (ξ : Fin 3 × ℕ → R)
    (C : Multiset (Fin 3 × ℕ)) :
    MvPolynomial.eval ξ (supportMonomial C) = (C.map ξ).prod := by
  induction C using Multiset.induction_on with
  | empty => simp [supportMonomial]
  | cons a C ih =>
    rw [← Multiset.singleton_add, supportMonomial_add, map_mul, ih]
    have hh : supportMonomial ({a} : Multiset _) = (MvPolynomial.X a : Poly R) := by
      simp [supportMonomial, Multiset.toFinsupp_singleton, MvPolynomial.X]
    simp [hh, Multiset.singleton_add]

private theorem map_points_sum {R : Type*} [CommRing R] (ξ : Fin 3 × ℕ → R)
    {α : Type*} (s : Finset α) (f : α → ColorEdge) :
    ((points (∑ i ∈ s, {f i})).map ξ).prod =
      ∏ i ∈ s, ξ ((f i).1,(f i).2.1) * ξ ((f i).1,(f i).2.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [points]
  | insert a s ha ih => simp [Finset.sum_insert, Finset.prod_insert,
      points_add, points, Multiset.map_add, Multiset.prod_add, ha, ← ih] <;> ac_rfl

private theorem evaluate_coordinatePoly {R : Type*} [CommRing R] (ξ : Fin 3 × ℕ → R)
    (m : Monomial) :
    MvPolynomial.eval ξ (coordinatePoly m) =
      (if m.triple.isSome then ∏ i : Fin 3, ξ (i,i.val) else 1) *
        monEval (vecDot fun j i => ξ (i,j+3)) (vecVol fun j i => ξ (i,j+3)) m := by
  classical
  let v (j : ℕ) (i : Fin 3) := ξ (i,j+3)
  let A (f : pairColors m) := ∏ i : Fin m.pairs.toList.length,
    v (m.pairs.toList.get i).1 (f i) * v (m.pairs.toList.get i).2 (f i)
  have ha (f : pairColors m) :
      ((points (shadePairs m f)).map ξ).prod = A f :=
    map_points_sum ξ _ _
  have hap : ∑ f : pairColors m, A f = qProd (vecDot v) m.pairs := by
    unfold A
    rw [← Fintype.prod_sum (fun (i : Fin m.pairs.toList.length) (j : Fin 3) =>
      v (m.pairs.toList.get i).1 j * v (m.pairs.toList.get i).2 j)]
    unfold qProd
    conv_rhs => rw [← Multiset.coe_toList m.pairs]
    rw [Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_getElem_eq_map, List.prod_ofFn]
    rfl
  let B (σ : Equiv.Perm (Fin 3)) := ((points (shadeTriple m σ)).map ξ).prod
  have hb (σ : Equiv.Perm (Fin 3)) :
      B σ = match m.triple with
        | none => 1
        | some t => (∏ i : Fin 3, ξ (i,i.val)) * ∏ i : Fin 3, v (t (σ i)) i := by
    cases ht : m.triple with
    | none => simp [B, shadeTriple, ht, points]
    | some t =>
      simp only [B, shadeTriple, ht, map_points_sum, Finset.prod_mul_distrib, v]
  have hv : ∑ σ ∈ permutations m, (Equiv.Perm.sign σ : ℤ) • B σ =
      (if m.triple.isSome then ∏ i : Fin 3, ξ (i,i.val) else 1) * pFactor (vecVol v) m.triple := by
    cases ht : m.triple with
    | none => simp [permutations, pFactor, ht, hb]
    | some t =>
      simp only [permutations, pFactor, ht, hb, Option.isSome_some, if_true]
      change (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) •
        ((∏ i : Fin 3, ξ (i,i.val)) * ∏ i : Fin 3, v (t (σ i)) i)) =
          (∏ i : Fin 3, ξ (i,i.val)) * vecVol v t
      rw [vol_det, Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp [Units.smul_def, zsmul_eq_mul, v]
      ac_rfl
  calc
    MvPolynomial.eval ξ (coordinatePoly m) =
        ∑ f : pairColors m, A f * (∑ σ ∈ permutations m, (Equiv.Perm.sign σ : ℤ) • B σ) := by
      simp only [coordinatePoly, map_sum, map_zsmul, eval_supportMonomial, shade,
        points_add, Multiset.map_add, Multiset.prod_add, ha]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      dsimp only [B]
      simp only [zsmul_eq_mul]
      ac_rfl
    _ = _ := by
      rw [← Finset.sum_mul, hap, hv]
      unfold monEval
      ac_rfl


private theorem rankTriple_vec (k : Fin 4) (y : Fin 4 → ℕ) (t : Fin 3 → ℕ)
    (j : Fin 24) : rankTriple k y t j =
    ![if (0 : ℕ) < k.val then y (rankTable j 0) else t 0,
      if (1 : ℕ) < k.val then y (rankTable j 1) else t 1,
      if (2 : ℕ) < k.val then y (rankTable j 2) else t 2] := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1500000 in
private theorem unpack_rank_0 {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) :
    rankEval q p 0 x y t =
      (q (x 0) (y 0) * q (x 1) (y 1) * q (x 2) (y 2) * q (x 3) (y 3))
      - (q (x 0) (y 0) * q (x 1) (y 1) * q (x 2) (y 3) * q (x 3) (y 2))
      - (q (x 0) (y 0) * q (x 1) (y 2) * q (x 2) (y 1) * q (x 3) (y 3))
      + (q (x 0) (y 0) * q (x 1) (y 2) * q (x 2) (y 3) * q (x 3) (y 1))
      + (q (x 0) (y 0) * q (x 1) (y 3) * q (x 2) (y 1) * q (x 3) (y 2))
      - (q (x 0) (y 0) * q (x 1) (y 3) * q (x 2) (y 2) * q (x 3) (y 1))
      - (q (x 0) (y 1) * q (x 1) (y 0) * q (x 2) (y 2) * q (x 3) (y 3))
      + (q (x 0) (y 1) * q (x 1) (y 0) * q (x 2) (y 3) * q (x 3) (y 2))
      + (q (x 0) (y 1) * q (x 1) (y 2) * q (x 2) (y 0) * q (x 3) (y 3))
      - (q (x 0) (y 1) * q (x 1) (y 2) * q (x 2) (y 3) * q (x 3) (y 0))
      - (q (x 0) (y 1) * q (x 1) (y 3) * q (x 2) (y 0) * q (x 3) (y 2))
      + (q (x 0) (y 1) * q (x 1) (y 3) * q (x 2) (y 2) * q (x 3) (y 0))
      + (q (x 0) (y 2) * q (x 1) (y 0) * q (x 2) (y 1) * q (x 3) (y 3))
      - (q (x 0) (y 2) * q (x 1) (y 0) * q (x 2) (y 3) * q (x 3) (y 1))
      - (q (x 0) (y 2) * q (x 1) (y 1) * q (x 2) (y 0) * q (x 3) (y 3))
      + (q (x 0) (y 2) * q (x 1) (y 1) * q (x 2) (y 3) * q (x 3) (y 0))
      + (q (x 0) (y 2) * q (x 1) (y 3) * q (x 2) (y 0) * q (x 3) (y 1))
      - (q (x 0) (y 2) * q (x 1) (y 3) * q (x 2) (y 1) * q (x 3) (y 0))
      - (q (x 0) (y 3) * q (x 1) (y 0) * q (x 2) (y 1) * q (x 3) (y 2))
      + (q (x 0) (y 3) * q (x 1) (y 0) * q (x 2) (y 2) * q (x 3) (y 1))
      + (q (x 0) (y 3) * q (x 1) (y 1) * q (x 2) (y 0) * q (x 3) (y 2))
      - (q (x 0) (y 3) * q (x 1) (y 1) * q (x 2) (y 2) * q (x 3) (y 0))
      - (q (x 0) (y 3) * q (x 1) (y 2) * q (x 2) (y 0) * q (x 3) (y 1))
      + (q (x 0) (y 3) * q (x 1) (y 2) * q (x 2) (y 1) * q (x 3) (y 0)) := by
  classical
  have hr : rankIndices 0 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by decide
  have ht : tailIndices 0 = {0, 1, 2, 3} := by decide
  simp [rankEval, hr, ht, rankSigns, rankTriple_vec, rankTable, Finset.sum_insert, Finset.prod_insert]
  <;> ring


set_option maxHeartbeats 1500000 in
private theorem unpack_rank_1 {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) :
    rankEval q p 1 x y t =
      (q (x 1) (y 1) * q (x 2) (y 2) * q (x 3) (y 3) * p ![y 0, t 1, t 2])
      - (q (x 1) (y 1) * q (x 2) (y 3) * q (x 3) (y 2) * p ![y 0, t 1, t 2])
      - (q (x 1) (y 2) * q (x 2) (y 1) * q (x 3) (y 3) * p ![y 0, t 1, t 2])
      + (q (x 1) (y 2) * q (x 2) (y 3) * q (x 3) (y 1) * p ![y 0, t 1, t 2])
      + (q (x 1) (y 3) * q (x 2) (y 1) * q (x 3) (y 2) * p ![y 0, t 1, t 2])
      - (q (x 1) (y 3) * q (x 2) (y 2) * q (x 3) (y 1) * p ![y 0, t 1, t 2])
      - (q (x 1) (y 0) * q (x 2) (y 2) * q (x 3) (y 3) * p ![y 1, t 1, t 2])
      + (q (x 1) (y 0) * q (x 2) (y 3) * q (x 3) (y 2) * p ![y 1, t 1, t 2])
      + (q (x 1) (y 2) * q (x 2) (y 0) * q (x 3) (y 3) * p ![y 1, t 1, t 2])
      - (q (x 1) (y 2) * q (x 2) (y 3) * q (x 3) (y 0) * p ![y 1, t 1, t 2])
      - (q (x 1) (y 3) * q (x 2) (y 0) * q (x 3) (y 2) * p ![y 1, t 1, t 2])
      + (q (x 1) (y 3) * q (x 2) (y 2) * q (x 3) (y 0) * p ![y 1, t 1, t 2])
      + (q (x 1) (y 0) * q (x 2) (y 1) * q (x 3) (y 3) * p ![y 2, t 1, t 2])
      - (q (x 1) (y 0) * q (x 2) (y 3) * q (x 3) (y 1) * p ![y 2, t 1, t 2])
      - (q (x 1) (y 1) * q (x 2) (y 0) * q (x 3) (y 3) * p ![y 2, t 1, t 2])
      + (q (x 1) (y 1) * q (x 2) (y 3) * q (x 3) (y 0) * p ![y 2, t 1, t 2])
      + (q (x 1) (y 3) * q (x 2) (y 0) * q (x 3) (y 1) * p ![y 2, t 1, t 2])
      - (q (x 1) (y 3) * q (x 2) (y 1) * q (x 3) (y 0) * p ![y 2, t 1, t 2])
      - (q (x 1) (y 0) * q (x 2) (y 1) * q (x 3) (y 2) * p ![y 3, t 1, t 2])
      + (q (x 1) (y 0) * q (x 2) (y 2) * q (x 3) (y 1) * p ![y 3, t 1, t 2])
      + (q (x 1) (y 1) * q (x 2) (y 0) * q (x 3) (y 2) * p ![y 3, t 1, t 2])
      - (q (x 1) (y 1) * q (x 2) (y 2) * q (x 3) (y 0) * p ![y 3, t 1, t 2])
      - (q (x 1) (y 2) * q (x 2) (y 0) * q (x 3) (y 1) * p ![y 3, t 1, t 2])
      + (q (x 1) (y 2) * q (x 2) (y 1) * q (x 3) (y 0) * p ![y 3, t 1, t 2]) := by
  classical
  have hr : rankIndices 1 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by decide
  have ht : tailIndices 1 = {1, 2, 3} := by decide
  simp [rankEval, hr, ht, rankSigns, rankTriple_vec, rankTable, Finset.sum_insert, Finset.prod_insert]
  <;> ring


set_option maxHeartbeats 1500000 in
private theorem unpack_rank_2 {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) :
    rankEval q p 2 x y t =
      (q (x 2) (y 2) * q (x 3) (y 3) * p ![y 0, y 1, t 2])
      - (q (x 2) (y 3) * q (x 3) (y 2) * p ![y 0, y 1, t 2])
      - (q (x 2) (y 1) * q (x 3) (y 3) * p ![y 0, y 2, t 2])
      + (q (x 2) (y 3) * q (x 3) (y 1) * p ![y 0, y 2, t 2])
      + (q (x 2) (y 1) * q (x 3) (y 2) * p ![y 0, y 3, t 2])
      - (q (x 2) (y 2) * q (x 3) (y 1) * p ![y 0, y 3, t 2])
      + (q (x 2) (y 0) * q (x 3) (y 3) * p ![y 1, y 2, t 2])
      - (q (x 2) (y 3) * q (x 3) (y 0) * p ![y 1, y 2, t 2])
      - (q (x 2) (y 0) * q (x 3) (y 2) * p ![y 1, y 3, t 2])
      + (q (x 2) (y 2) * q (x 3) (y 0) * p ![y 1, y 3, t 2])
      + (q (x 2) (y 0) * q (x 3) (y 1) * p ![y 2, y 3, t 2])
      - (q (x 2) (y 1) * q (x 3) (y 0) * p ![y 2, y 3, t 2]) := by
  classical
  have hr : rankIndices 2 = {0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 16, 17} := by decide
  have ht : tailIndices 2 = {2, 3} := by decide
  simp [rankEval, hr, ht, rankSigns, rankTriple_vec, rankTable, Finset.sum_insert, Finset.prod_insert]
  <;> ring


set_option maxHeartbeats 1500000 in
private theorem unpack_rank_3 {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) :
    rankEval q p 3 x y t =
      (q (x 3) (y 3) * p ![y 0, y 1, y 2])
      - (q (x 3) (y 2) * p ![y 0, y 1, y 3])
      + (q (x 3) (y 1) * p ![y 0, y 2, y 3])
      - (q (x 3) (y 0) * p ![y 1, y 2, y 3]) := by
  classical
  have hr : rankIndices 3 = {0, 1, 3, 9} := by decide
  have ht : tailIndices 3 = {3} := by decide
  simp [rankEval, hr, ht, rankSigns, rankTriple_vec, rankTable, Finset.sum_insert, Finset.prod_insert]
  <;> ring

private theorem vecVol_vec {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R) (a b c : ℕ) :
    vecVol v ![a,b,c] = dotProduct (v a) (crossProduct (v b) (v c)) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem coordinate_rank {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R)
    (k : Fin 4) (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) :
    rankEval (vecDot v) (vecVol v) k x y t = 0 := by
  fin_cases k
  · change rankEval (vecDot v) (vecVol v) 0 x y t = 0
    rw [unpack_rank_0]
    simp only [vecDot, Matrix.vec3_dotProduct]
    ring
  · change rankEval (vecDot v) (vecVol v) 1 x y t = 0
    rw [unpack_rank_1]
    simp only [vecDot, vecVol_vec, Matrix.vec3_dotProduct]
    ring
  · change rankEval (vecDot v) (vecVol v) 2 x y t = 0
    rw [unpack_rank_2]
    simp only [vecDot, vecVol_vec, cross_apply, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    ring
  · change rankEval (vecDot v) (vecVol v) 3 x y t = 0
    rw [unpack_rank_3]
    simp only [vecDot, vecVol_vec, cross_apply, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    ring

private structure Laws {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) : Prop where
  symmetric : ∀ a b, q a b = q b a
  zero_volume : ∀ t, ¬ Function.Injective t → p t = 0
  perm_volume : ∀ t (σ : Equiv.Perm (Fin 3)),
    p (t ∘ σ) = (Equiv.Perm.sign σ : ℤ) • p t
  rank : ∀ k x y t, rankEval q p k x y t = 0

private theorem coordinate_laws {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R) :
    Laws (vecDot v) (vecVol v) where
  symmetric a b := dotProduct_comm _ _
  zero_volume t ht := by
    rw [vol_det]
    obtain ⟨i,j,h,hn⟩ := Function.not_injective_iff.mp ht
    exact Matrix.det_zero_of_row_eq hn (funext fun k => congrArg (fun a => v a k) h)
  perm_volume t σ := by
    simp only [vol_det, Function.comp_apply]
    rw [show (Matrix.of fun i j => v (t (σ i)) j) =
        (Matrix.of fun i j => v (t i) j).submatrix σ id from rfl, Matrix.det_permute]
    simp [Units.smul_def, zsmul_eq_mul]
  rank := coordinate_rank v

private theorem sorted_volume {R : Type*} [CommRing R] {q : ℕ → ℕ → R}
    {p : (Fin 3 → ℕ) → R} (h : Laws q p) (t : Fin 3 → ℕ) :
    p t = 0 ∨ ∃ (c : ℤ) (u : Fin 3 → ℕ), StrictMono u ∧ p t = c • p u := by
  classical
  by_cases ht : Function.Injective t
  · let s := Finset.univ.image t
    have hc : s.card = 3 := by simp [s, Finset.card_image_of_injective _ ht]
    let e := s.orderIsoOfFin hc
    let u : Fin 3 → ℕ := fun i => (e i).val
    let f (i : Fin 3) : s := ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
    have hf : Function.Injective f := fun _ _ he => ht (congrArg Subtype.val he)
    let g : Fin 3 → Fin 3 := e.symm ∘ f
    have hgi : Function.Injective g := e.symm.injective.comp hf
    let σ := Equiv.ofBijective g ⟨hgi, Finite.injective_iff_surjective.mp hgi⟩
    have he : u ∘ σ = t := by
      funext i
      exact congrArg Subtype.val (e.apply_symm_apply (f i))
    refine Or.inr ⟨Equiv.Perm.sign σ, u, (s.orderEmbOfFin hc).strictMono, ?_⟩
    rw [← h.perm_volume u σ, he]
  · exact Or.inl (h.zero_volume t ht)

private abbrev LinearForm := Monomial →₀ ℤ

private def formEval {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) : LinearForm →ₗ[ℤ] R :=
  Finsupp.lsum ℤ fun m => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (monEval q p m)

@[simp] private theorem formEval_single {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) (m : Monomial) (c : ℤ) :
    formEval q p (Finsupp.single m c) = c • monEval q p m := by
  simp [formEval]

private theorem straighten {R : Type*} [CommRing R] {q : ℕ → ℕ → R}
    {p : (Fin 3 → ℕ) → R} (h : Laws q p) (m : Monomial) (hm : Ordered m.pairs) :
    ∃ B : LinearForm, (∀ a ∈ B.support, Normal a) ∧ formEval q p B = monEval q p m := by
  classical
  induction hnWeight : weight (m.pairs.map shift) using Nat.strong_induction_on generalizing m with
  | h n ih =>
    have step {a : Monomial} (H : Sorted a) (ha : weight (a.pairs.map shift) = n) :
        ∃ B : LinearForm, (∀ b ∈ B.support, Normal b) ∧ formEval q p B = monEval q p a := by
      by_cases hs : Standard (augment a)
      · refine ⟨Finsupp.single a 1, fun b hb => ?_, by simp⟩
        have hba := Finsupp.support_single_subset hb
        have : b = a := Finset.mem_singleton.mp hba
        subst b
        exact ⟨H,hs⟩
      obtain ⟨k,x,y,t,r,hy,hx,he,ht⟩ := extract_rank H hs
      let m' (j : Fin 24) : Monomial :=
        ⟨r + (rankMonomial k x y t j).pairs,
          if k = 0 then a.triple else (rankMonomial k x y t j).triple⟩
      have hzero : m' 0 = a := by
        cases a
        simp only [m', Monomial.mk.injEq]
        exact ⟨he.symm, by split <;> simp_all⟩
      have hord (j : Fin 24) : Ordered (m' j).pairs := by
        intro e hem
        rcases Multiset.mem_add.mp hem with hem | hem
        · exact H.1 e (he ▸ Multiset.mem_add.mpr (Or.inl hem))
        · simp only [rankMonomial, sum_singletons] at hem
          obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hem
          exact (min_le_left _ _).trans (le_max_left _ _)
      have hlt {j : Fin 24} (hj : j ∈ (rankIndices k).erase 0) :
          weight ((m' j).pairs.map shift) < n := by
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        have hh := rank_cost hy hx hj hne t
        calc
          weight ((m' j).pairs.map shift) =
              weight (r.map shift) + weight ((rankMonomial k x y t j).pairs.map shift) := by
                simp [m', Multiset.map_add]
          _ < weight (r.map shift) + weight ((rankMonomial k x y t 0).pairs.map shift) :=
            Nat.add_lt_add_left hh _
          _ = n := by rw [← weight_add, ← Multiset.map_add, ← he, ha]
      have hR : ∑ j ∈ rankIndices k, rankSigns j • monEval q p (m' j) = 0 := by
        let factor := qProd q r * (if k = 0 then pFactor p a.triple else 1)
        have hfact (j : Fin 24) : monEval q p (m' j) =
            factor * monEval q p (rankMonomial k x y t j) := by
          simp only [monEval, m', qProd_add, factor]
          by_cases hk : k = 0
          · simp [hk, rankMonomial, pFactor]
            ac_rfl
          · simp [hk, mul_assoc]
        have hel (j : Fin 24) : rankSigns j • (factor * monEval q p (rankMonomial k x y t j))
            = factor * (rankSigns j • monEval q p (rankMonomial k x y t j)) := by
          simp only [zsmul_eq_mul]
          ac_rfl
        simp only [hfact, hel, ← Finset.mul_sum, ← rankEval_eq h.symmetric, h.rank, mul_zero]
      have hmain : ∑ j ∈ (rankIndices k).erase 0, (-rankSigns j) • monEval q p (m' j)
          = monEval q p a := by
        have hs' := Finset.sum_erase_add (f := fun j => rankSigns j • monEval q p (m' j))
          (rankIndices k) (rank_zero k)
        rw [hR, first_rank_sign, one_smul, hzero] at hs'
        simp only [neg_smul, Finset.sum_neg_distrib]
        exact neg_eq_of_add_eq_zero_left (by simpa only [add_comm] using hs')
      choose f hf using fun j : {j // j ∈ (rankIndices k).erase 0} =>
        ih _ (hlt j.2) (m' j.1) (hord j.1) rfl
      let F := ∑ j ∈ ((rankIndices k).erase 0).attach, (-rankSigns j.1) • f j
      refine ⟨F, ?_, ?_⟩
      · intro b hb
        by_contra hn
        have h0 (j : {j // j ∈ (rankIndices k).erase 0}) : f j b = 0 :=
          Finsupp.notMem_support_iff.mp (fun h => hn ((hf j).1 b h))
        rw [Finsupp.mem_support_iff] at hb
        apply hb
        simp [F, Finsupp.sum_apply, h0]
      · simp only [F, map_sum, map_zsmul, fun j => (hf j).2]
        exact (Finset.sum_attach ((rankIndices k).erase 0)
          (fun j => (-rankSigns j) • monEval q p (m' j))).trans hmain
    cases ht : m.triple with
    | none => exact step ⟨hm, by simp [ht]⟩ hnWeight
    | some t =>
      rcases sorted_volume h t with hz | ⟨c,u,hu,he⟩
      · exact ⟨0, by simp, by simp [monEval, pFactor, ht, hz]⟩
      · let a : Monomial := ⟨m.pairs,some u⟩
        obtain ⟨B,hB,hE⟩ := step (a := a) ⟨hm, by simpa [a]⟩ hnWeight
        refine ⟨c • B, fun b hb => hB b ?_, ?_⟩
        · exact Finsupp.support_smul hb
        · rw [map_zsmul, hE]
          simp [monEval, pFactor, a, ht, he, zsmul_eq_mul]
          ac_rfl

private def volumeProduct {R : Type*} [CommRing R] (q : ℕ → ℕ → R)
    (t u : Fin 3 → ℕ) : R :=
  ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 3, q (t (σ i)) (u i)

private theorem coordinate_volumeProduct {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R)
    (t u : Fin 3 → ℕ) :
    vecVol v t * vecVol v u = volumeProduct (vecDot v) t u := by
  let M := Matrix.of fun i j => v (t i) j
  let N := Matrix.of fun i j => v (u i) j
  have he : ∀ i j, (M * N.transpose) i j = vecDot v (t i) (u j) := by
    intro i j
    rfl
  simp only [vol_det]
  change M.det * N.det = _
  rw [← Matrix.det_transpose N, ← Matrix.det_mul, Matrix.det_apply]
  simp only [volumeProduct, he, Units.smul_def]

private inductive ScalarExpr (ι : Type)
  | num (z : ℤ)
  | svar (i : ℕ)
  | dot (i j : ι)
  | vol (t : Fin 3 → ι)
  | add (a b : ScalarExpr ι)
  | sub (a b : ScalarExpr ι)
  | mul (a b : ScalarExpr ι)

private def ScalarExpr.eval {R : Type*} {ι : Type} [CommRing R] (s : ℕ → R)
    (q : ι → ι → R) (p : (Fin 3 → ι) → R) : ScalarExpr ι → R
  | .num z => z
  | .svar i => s i
  | .dot i j => q i j
  | .vol t => p t
  | .add a b => eval s q p a + eval s q p b
  | .sub a b => eval s q p a - eval s q p b
  | .mul a b => eval s q p a * eval s q p b

private abbrev Coefficient := MvPolynomial ℕ ℤ
private abbrev NormalMon := {m : Monomial // Normal m}

private def normalSpan {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (q : ℕ → ℕ → R) (p : (Fin 3 → ℕ) → R) : Submodule B R :=
  Submodule.span B (Set.range fun m : NormalMon => monEval q p m.1)

private theorem normalSpan_mem {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {q : ℕ → ℕ → R} {p : (Fin 3 → ℕ) → R} (h : Laws q p)
    (m : Monomial) (hm : Ordered m.pairs) : monEval q p m ∈ normalSpan (B := B) q p := by
  obtain ⟨F,hF,hEval⟩ := straighten h m hm
  rw [← hEval]
  change F.sum (fun a z => z • monEval q p a) ∈ _
  apply Submodule.sum_mem
  intro a ha
  have hh : monEval q p a ∈ normalSpan (B := B) q p :=
    Submodule.subset_span ⟨⟨a,hF a ha⟩,rfl⟩
  exact zsmul_mem hh _

private theorem normalSpan_mul {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {q : ℕ → ℕ → R} {p : (Fin 3 → ℕ) → R} (h : Laws q p)
    (hv : ∀ t u, p t * p u = volumeProduct q t u)
    {x y : R} (hx : x ∈ normalSpan (B := B) q p) (hy : y ∈ normalSpan (B := B) q p) :
    x * y ∈ normalSpan (B := B) q p := by
  classical
  let U := normalSpan (B := B) q p
  apply Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ U) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨⟨m,hm⟩,rfl⟩ ⟨⟨n,hn⟩,rfl⟩
    let E := m.pairs + n.pairs
    have hE : Ordered E := by
      intro e he
      rcases Multiset.mem_add.mp he with he | he
      · exact hm.1.1 e he
      · exact hn.1.1 e he
    have hh (t : Option (Fin 3 → ℕ)) :
        qProd q E * pFactor p t ∈ U := normalSpan_mem h ⟨E,t⟩ hE
    have he : monEval q p m * monEval q p n =
        qProd q E * (pFactor p m.triple * pFactor p n.triple) := by
      simp only [monEval, E, qProd_add]
      ac_rfl
    rw [he]
    cases ht : m.triple with
    | none => simpa [ht, pFactor] using hh n.triple
    | some t =>
      cases hu : n.triple with
      | none => simpa [ht,hu,pFactor] using hh (some t)
      | some u =>
        simp only [ht,hu,pFactor,Option.elim_some,hv,volumeProduct,Finset.mul_sum,mul_zsmul]
        apply Submodule.sum_mem
        intro σ _
        have hs (r : ℤ) (x y : R) : x * (r • y) = r • (x*y) := by
          simp only [zsmul_eq_mul]
          ac_rfl
        rw [hs]
        apply zsmul_mem
        let pairs : Multiset Edge := ∑ i : Fin 3, {edge (t (σ i)) (u i)}
        have hh : Ordered (E + pairs) := by
          intro e he
          rcases Multiset.mem_add.mp he with he | he
          · exact hE e he
          · change e ∈ ∑ i : Fin 3, ({edge (t (σ i)) (u i)} : Multiset Edge) at he
            rw [sum_singletons] at he
            obtain ⟨i,-,rfl⟩ := Multiset.mem_map.mp he
            exact (min_le_left _ _).trans (le_max_left _ _)
        have hmem : monEval q p ⟨E+pairs,none⟩ ∈ U :=
          normalSpan_mem h ⟨E+pairs,none⟩ hh
        simpa [monEval,pFactor,qProd_add,pairs,qProd_singletons,q_edge h.symmetric] using hmem
  · intro y _
    simpa using U.zero_mem
  · intro x _
    simpa using U.zero_mem
  · intro a b c _ _ _ ha hb
    simpa only [add_mul] using U.add_mem ha hb
  · intro a b c _ _ _ hb hc
    simpa only [mul_add] using U.add_mem hb hc
  · intro r a b _ _ h
    simpa only [smul_mul_assoc] using U.smul_mem r h
  · intro r a b _ _ h
    simpa only [mul_smul_comm] using U.smul_mem r h

private theorem expr_mem_span {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {s : ℕ → R} (hs : ∀ i, ∃ c : B, algebraMap B R c = s i)
    {q : ℕ → ℕ → R} {p : (Fin 3 → ℕ) → R}
    (h : Laws q p) (hv : ∀ t u, p t * p u = volumeProduct q t u) (e : ScalarExpr ℕ) :
    e.eval s q p ∈ normalSpan (B := B) q p := by
  let U := normalSpan (B := B) q p
  have h1 : (1 : R) ∈ U := by
    simpa [monEval,qProd,pFactor] using normalSpan_mem (B := B) h ⟨0,none⟩ (by simp [Ordered])
  induction e with
  | num z =>
    simpa [ScalarExpr.eval] using zsmul_mem h1 z
  | svar i =>
    obtain ⟨c,hc⟩ := hs i
    simpa [ScalarExpr.eval, Algebra.smul_def, hc] using U.smul_mem c h1
  | dot i j =>
    simpa [ScalarExpr.eval,monEval,qProd,pFactor,q_edge h.symmetric] using
      normalSpan_mem (B := B) h ⟨{edge i j},none⟩ (by
        intro e he
        have := Multiset.mem_singleton.mp he
        subst e
        exact (min_le_left _ _).trans (le_max_left _ _))
  | vol t =>
    simpa [ScalarExpr.eval,monEval,qProd,pFactor] using
      normalSpan_mem (B := B) h ⟨0,some t⟩ (by simp [Ordered])
  | add a b ha hb => exact U.add_mem ha hb
  | sub a b ha hb => exact U.sub_mem ha hb
  | mul a b ha hb => exact normalSpan_mul h hv ha hb

private theorem normal_neg {R : Type*} [CommRing R] (v : ℕ → Fin 3 → R) (m : Monomial) :
    monEval (vecDot fun i => -v i) (vecVol fun i => -v i) m =
      if m.triple.isSome then -monEval (vecDot v) (vecVol v) m
      else monEval (vecDot v) (vecVol v) m := by
  have he : vecDot (fun i => -v i) = vecDot v := by
    funext a b
    simp [vecDot]
  rw [he]
  cases ht : m.triple <;> simp [ht, monEval, pFactor, vecVol]

private theorem normal_real_independent (T : Finset NormalMon) (c : NormalMon → ℝ)
    (h : ∀ v : ℕ → Fin 3 → ℝ, ∑ m ∈ T, c m * monEval (vecDot v) (vecVol v) m.1 = 0) :
    ∀ m ∈ T, c m = 0 := by
  classical
  let P : Poly ℝ := ∑ m ∈ T, MvPolynomial.C (c m) * coordinatePoly m.1
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro ξ
    let v (i : ℕ) (j : Fin 3) := ξ (j,i+3)
    let even := T.filter fun m => !m.1.triple.isSome
    let odd := T.filter fun m => m.1.triple.isSome
    have hs (f : NormalMon → ℝ) :
        (∑ m ∈ even, f m) + (∑ m ∈ odd, f m) = ∑ m ∈ T, f m := by
      rw [add_comm]
      simpa [even, odd] using
        Finset.sum_filter_add_sum_filter_not T (fun m => m.1.triple.isSome = true) f
    let E := ∑ m ∈ even, c m * monEval (vecDot v) (vecVol v) m.1
    let O := ∑ m ∈ odd, c m * monEval (vecDot v) (vecVol v) m.1
    have hplus : E + O = 0 := (hs _).trans (h v)
    have hminus : E - O = 0 := by
      have hh := (hs (fun m => c m * monEval (vecDot (fun i => -v i))
        (vecVol (fun i => -v i)) m.1)).trans (h (fun i => -v i))
      simp only [normal_neg] at hh
      have he (m : NormalMon) (hm : m ∈ even) : m.1.triple.isSome ≠ true := by
        simpa [even] using (Finset.mem_filter.mp hm).2
      have ho (m : NormalMon) (hm : m ∈ odd) : m.1.triple.isSome = true :=
        (Finset.mem_filter.mp hm).2
      rw [show (∑ m ∈ even, c m *
          (if m.1.triple.isSome = true then -monEval (vecDot v) (vecVol v) m.1
            else monEval (vecDot v) (vecVol v) m.1)) = E
        from Finset.sum_congr rfl fun m hm => by rw [if_neg (he m hm)]] at hh
      rw [show (∑ m ∈ odd, c m *
          (if m.1.triple.isSome = true then -monEval (vecDot v) (vecVol v) m.1
            else monEval (vecDot v) (vecVol v) m.1)) = -O from by
          simp only [O, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun m hm => by rw [if_pos (ho m hm), mul_neg])] at hh
      linarith
    have hE : E = 0 := by linarith
    have hO : O = 0 := by linarith
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, evaluate_coordinatePoly, map_zero]
    rw [← hs]
    have he : ∑ m ∈ even, c m *
        ((if m.1.triple.isSome then ∏ i : Fin 3, ξ (i,i.val) else 1) *
          monEval (vecDot v) (vecVol v) m.1) = E := by
      apply Finset.sum_congr rfl
      intro m hm
      have hno : m.1.triple.isSome ≠ true := by simpa [even] using (Finset.mem_filter.mp hm).2
      simp [hno]
    have ho : ∑ m ∈ odd, c m *
        ((if m.1.triple.isSome then ∏ i : Fin 3, ξ (i,i.val) else 1) *
          monEval (vecDot v) (vecVol v) m.1) = (∏ i : Fin 3, ξ (i,i.val)) * O := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [if_pos (Finset.mem_filter.mp hm).2]
      ac_rfl
    rw [he, ho, hE, hO, mul_zero, add_zero]
  let S := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS (m : Monomial) (hm : m ∈ S) : Normal m :=
    let ⟨a,_,he⟩ := Finset.mem_map.mp hm
    he ▸ a.2
  let c' (m : Monomial) : ℝ := if h : Normal m then c ⟨m,h⟩ else 0
  have hz : ∑ m ∈ S, MvPolynomial.C (c' m) * coordinatePoly m = 0 := by
    simpa [S, c', P, Subtype.property] using hP
  intro m hm
  have hh := coordinate_independent S hS c' hz m.1 (Finset.mem_map.mpr ⟨m,hm,rfl⟩)
  simpa [c', m.2] using hh

private theorem map_monEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q : ℕ → ℕ → R) (p : (Fin 3 → ℕ) → R) (m : Monomial) :
    f (monEval q p m) = monEval (fun i j => f (q i j)) (fun t => f (p t)) m := by
  cases ht : m.triple <;> simp [monEval, pFactor, qProd, ht, map_multiset_prod, Multiset.map_map]

private theorem map_expr {R S : Type*} [CommRing R] [CommRing S] {ι : Type} (f : R →+* S)
    (s : ℕ → R) (q : ι → ι → R) (p : (Fin 3 → ι) → R) (e : ScalarExpr ι) :
    f (e.eval s q p) = e.eval (f ∘ s) (fun i j => f (q i j)) (f ∘ p) := by
  induction e <;> simp [ScalarExpr.eval, *]

private def scalarCoeffs {R : Type*} [CommRing R] (s : ℕ → R) : Coefficient →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) s

private theorem coeff_eq_zero {c : Coefficient} (hc : ∀ s : ℕ → ℝ, scalarCoeffs s c = 0) :
    c = 0 := by
  apply (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective)
  rw [map_zero]
  apply MvPolynomial.funext
  intro s
  simpa only [← MvPolynomial.eval₂_eq_eval_map, scalarCoeffs, MvPolynomial.coe_eval₂Hom, map_zero]
    using hc s

private theorem map_rankEval {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (q : ℕ → ℕ → R) (p : (Fin 3 → ℕ) → R) (k x y t) :
    g (rankEval q p k x y t) =
      rankEval (fun i j => g (q i j)) (fun t => g (p t)) k x y t := by
  by_cases hk : k = 0 <;> simp [rankEval, hk]

private theorem map_volumeProduct {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (q : ℕ → ℕ → R) (t u) :
    g (volumeProduct q t u) = volumeProduct (fun i j => g (q i j)) t u := by
  simp [volumeProduct]

private theorem scalar_transfer {R : Type*} [CommRing R] (s : ℕ → R)
    {q : ℕ → ℕ → R} {p : (Fin 3 → ℕ) → R} (hq : Laws q p)
    (hv : ∀ t u, p t * p u = volumeProduct q t u) (e : ScalarExpr ℕ)
    (hval : ∀ (s : ℕ → ℝ) (v : ℕ → Fin 3 → ℝ), e.eval s (vecDot v) (vecVol v) = 0) :
    e.eval s q p = 0 := by
  classical
  let I := (ℕ → ℝ) × (ℕ → Fin 3 → ℝ)
  let A := (I → ℝ) × R
  let q' (i j : ℕ) : A := (fun x => vecDot x.2 i j, q i j)
  let p' (t : Fin 3 → ℕ) : A := (fun x => vecVol x.2 t, p t)
  let s' (i : ℕ) : A := (fun x => x.1 i, s i)
  let F : Coefficient →+* (I → ℝ) := RingHom.pi fun x : I => scalarCoeffs x.1
  let f : Coefficient →+* A := F.prod (scalarCoeffs s)
  letI : Algebra Coefficient A := f.toAlgebra
  let project (r : I) : A →+* ℝ :=
    (Pi.evalRingHom (fun _ : I => ℝ) r).comp (RingHom.fst _ _)
  let second : A →+* R := RingHom.snd _ _
  have H : Laws q' p' := by
    constructor
    · intro i j
      exact Prod.ext (funext fun x : I => (coordinate_laws x.2).symmetric i j)
        (hq.symmetric i j)
    · intro t ht
      exact Prod.ext (funext fun x : I => (coordinate_laws x.2).zero_volume t ht)
        (hq.zero_volume t ht)
    · intro t σ
      exact Prod.ext (funext fun x : I => (coordinate_laws x.2).perm_volume t σ)
        (hq.perm_volume t σ)
    · intro k x y t
      apply Prod.ext
      · funext r
        change project r (rankEval q' p' k x y t) = 0
        rw [map_rankEval]
        exact coordinate_rank r.2 k x y t
      · change second (rankEval q' p' k x y t) = 0
        rw [map_rankEval]
        exact hq.rank k x y t
  have HP (t u : Fin 3 → ℕ) : p' t * p' u = volumeProduct q' t u := by
    apply Prod.ext
    · funext r
      change project r (p' t * p' u) = project r (volumeProduct q' t u)
      rw [map_mul, map_volumeProduct]
      exact coordinate_volumeProduct r.2 t u
    · change second (p' t * p' u) = second (volumeProduct q' t u)
      rw [map_mul, map_volumeProduct]
      exact hv t u
  have hs : ∀ i, ∃ c : Coefficient, algebraMap Coefficient A c = s' i := by
    intro i
    refine ⟨MvPolynomial.X i, ?_⟩
    change f (MvPolynomial.X i) = s' i
    apply Prod.ext
    · funext x
      change scalarCoeffs x.1 (MvPolynomial.X i) = x.1 i
      simp [scalarCoeffs]
    · change scalarCoeffs s (MvPolynomial.X i) = s i
      simp [scalarCoeffs]
  have hspan := expr_mem_span hs H HP e
  obtain ⟨l,hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  have hev : ∑ m ∈ l.support, f (l m) * monEval q' p' m.1 = e.eval s' q' p' := by
    have hh := hl
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] at hh
    exact hh
  have hL (s₀ : ℕ → ℝ) : ∀ m ∈ l.support, scalarCoeffs s₀ (l m) = 0 := by
    apply normal_real_independent
    intro v
    have hh := congrArg (project (s₀,v)) hev
    simp only [map_mul, map_sum, map_monEval, map_expr] at hh
    change (∑ m ∈ l.support, scalarCoeffs s₀ (l m) * monEval (vecDot v) (vecVol v) m.1)
      = e.eval s₀ (vecDot v) (vecVol v) at hh
    exact hh.trans (hval s₀ v)
  have hlzero : l = 0 := by
    apply Finsupp.ext
    intro m
    change l m = 0
    by_cases hm : m ∈ l.support
    · exact coeff_eq_zero fun s₀ => hL s₀ m hm
    · exact Finsupp.notMem_support_iff.mp hm
  rw [hlzero] at hev
  have hz : e.eval s' q' p' = 0 := by simpa using hev.symm
  have he := congrArg second hz
  rw [map_expr, map_zero] at he
  exact he

private def scEq (a b : Term .scalar) : Equation := ⟨.scalar,a,b⟩
private def vecEq (a b : Term .vector) : Equation := ⟨.vector,a,b⟩

private structure Core {S V : Type u} (A : Operations S V) : Prop where
  sa_assoc (a b c : S) : A.add (A.add a b) c = A.add a (A.add b c)
  sa_comm (a b : S) : A.add a b = A.add b a
  sa_zero (a : S) : A.add A.zero a = a
  sa_inv (a : S) : A.add (A.sub A.zero a) a = A.zero
  s_sub (a b : S) : A.sub a b = A.add a (A.sub A.zero b)
  sm_assoc (a b c : S) : A.mul (A.mul a b) c = A.mul a (A.mul b c)
  sm_comm (a b : S) : A.mul a b = A.mul b a
  sm_one (a : S) : A.mul A.one a = a
  sm_distrib (a b c : S) : A.mul a (A.add b c) = A.add (A.mul a b) (A.mul a c)
  va_assoc (x y z : V) : A.vadd (A.vadd x y) z = A.vadd x (A.vadd y z)
  va_comm (x y : V) : A.vadd x y = A.vadd y x
  va_zero (x : V) : A.vadd A.vzero x = x
  va_inv (x : V) : A.vadd (A.vsub A.vzero x) x = A.vzero
  v_sub (x y : V) : A.vsub x y = A.vadd x (A.vsub A.vzero y)
  v_sadd (a : S) (x y : V) : A.smul a (A.vadd x y) = A.vadd (A.smul a x) (A.smul a y)
  v_adds (a b : S) (x : V) : A.smul (A.add a b) x = A.vadd (A.smul a x) (A.smul b x)
  v_mul (a b : S) (x : V) : A.smul (A.mul a b) x = A.smul a (A.smul b x)
  v_one (x : V) : A.smul A.one x = x
  dot_comm (x y : V) : A.dot x y = A.dot y x
  dot_add (x y z : V) : A.dot (A.vadd x y) z = A.add (A.dot x z) (A.dot y z)
  dot_smul (a : S) (x y : V) : A.dot (A.smul a x) y = A.mul a (A.dot x y)
  cross_add_left (x y z : V) : A.cross (A.vadd x y) z = A.vadd (A.cross x z) (A.cross y z)
  cross_add_right (x y z : V) : A.cross x (A.vadd y z) = A.vadd (A.cross x y) (A.cross x z)
  cross_smul_left (a : S) (x y : V) : A.cross (A.smul a x) y = A.smul a (A.cross x y)
  cross_smul_right (a : S) (x y : V) : A.cross x (A.smul a y) = A.smul a (A.cross x y)
  cross_anti (x y : V) : A.cross x y = A.vsub A.vzero (A.cross y x)
  bac_cab (x y z : V) : A.cross x (A.cross y z) = A.vsub (A.smul (A.dot x z) y) (A.smul (A.dot x y) z)
  dot_crosses (x y z w : V) : A.dot (A.cross x y) (A.cross z w) = A.sub (A.mul (A.dot x z) (A.dot y w)) (A.mul (A.dot x w) (A.dot y z))

private def coreEquation : Fin 28 → Equation :=
  ![scEq (.add (.add (.svar 0) (.svar 1)) (.svar 2)) (.add (.svar 0) (.add (.svar 1) (.svar 2))),
    scEq (.add (.svar 0) (.svar 1)) (.add (.svar 1) (.svar 0)),
    scEq (.add .zero (.svar 0)) (.svar 0),
    scEq (.add (.sub .zero (.svar 0)) (.svar 0)) (.zero),
    scEq (.sub (.svar 0) (.svar 1)) (.add (.svar 0) (.sub .zero (.svar 1))),
    scEq (.mul (.mul (.svar 0) (.svar 1)) (.svar 2)) (.mul (.svar 0) (.mul (.svar 1) (.svar 2))),
    scEq (.mul (.svar 0) (.svar 1)) (.mul (.svar 1) (.svar 0)),
    scEq (.mul .one (.svar 0)) (.svar 0),
    scEq (.mul (.svar 0) (.add (.svar 1) (.svar 2))) (.add (.mul (.svar 0) (.svar 1)) (.mul (.svar 0) (.svar 2))),
    vecEq (.vadd (.vadd (.vvar 0) (.vvar 1)) (.vvar 2)) (.vadd (.vvar 0) (.vadd (.vvar 1) (.vvar 2))),
    vecEq (.vadd (.vvar 0) (.vvar 1)) (.vadd (.vvar 1) (.vvar 0)),
    vecEq (.vadd .vzero (.vvar 0)) (.vvar 0),
    vecEq (.vadd (.vsub .vzero (.vvar 0)) (.vvar 0)) (.vzero),
    vecEq (.vsub (.vvar 0) (.vvar 1)) (.vadd (.vvar 0) (.vsub .vzero (.vvar 1))),
    vecEq (.smul (.svar 0) (.vadd (.vvar 0) (.vvar 1))) (.vadd (.smul (.svar 0) (.vvar 0)) (.smul (.svar 0) (.vvar 1))),
    vecEq (.smul (.add (.svar 0) (.svar 1)) (.vvar 0)) (.vadd (.smul (.svar 0) (.vvar 0)) (.smul (.svar 1) (.vvar 0))),
    vecEq (.smul (.mul (.svar 0) (.svar 1)) (.vvar 0)) (.smul (.svar 0) (.smul (.svar 1) (.vvar 0))),
    vecEq (.smul .one (.vvar 0)) (.vvar 0),
    scEq (.dot (.vvar 0) (.vvar 1)) (.dot (.vvar 1) (.vvar 0)),
    scEq (.dot (.vadd (.vvar 0) (.vvar 1)) (.vvar 2)) (.add (.dot (.vvar 0) (.vvar 2)) (.dot (.vvar 1) (.vvar 2))),
    scEq (.dot (.smul (.svar 0) (.vvar 0)) (.vvar 1)) (.mul (.svar 0) (.dot (.vvar 0) (.vvar 1))),
    vecEq (.cross (.vadd (.vvar 0) (.vvar 1)) (.vvar 2)) (.vadd (.cross (.vvar 0) (.vvar 2)) (.cross (.vvar 1) (.vvar 2))),
    vecEq (.cross (.vvar 0) (.vadd (.vvar 1) (.vvar 2))) (.vadd (.cross (.vvar 0) (.vvar 1)) (.cross (.vvar 0) (.vvar 2))),
    vecEq (.cross (.smul (.svar 0) (.vvar 0)) (.vvar 1)) (.smul (.svar 0) (.cross (.vvar 0) (.vvar 1))),
    vecEq (.cross (.vvar 0) (.smul (.svar 0) (.vvar 1))) (.smul (.svar 0) (.cross (.vvar 0) (.vvar 1))),
    vecEq (.cross (.vvar 0) (.vvar 1)) (.vsub .vzero (.cross (.vvar 1) (.vvar 0))),
    vecEq (.cross (.vvar 0) (.cross (.vvar 1) (.vvar 2))) (.vsub (.smul (.dot (.vvar 0) (.vvar 2)) (.vvar 1)) (.smul (.dot (.vvar 0) (.vvar 1)) (.vvar 2))),
    scEq (.dot (.cross (.vvar 0) (.vvar 1)) (.cross (.vvar 2) (.vvar 3))) (.sub (.mul (.dot (.vvar 0) (.vvar 2)) (.dot (.vvar 1) (.vvar 3))) (.mul (.dot (.vvar 0) (.vvar 3)) (.dot (.vvar 1) (.vvar 2))))]

private def assignment {T : Type*} (d : T) (xs : List T) (i : ℕ) : T := xs.getD i d

private theorem core_of_equations {S V : Type u} {A : Operations S V}
    (h : ∀ i, (coreEquation i).Holds A) : Core A where
  sa_assoc a b c := by
    exact h 0 (assignment A.zero [a, b, c]) (assignment A.vzero [])
  sa_comm a b := by
    exact h 1 (assignment A.zero [a, b]) (assignment A.vzero [])
  sa_zero a := by
    exact h 2 (assignment A.zero [a]) (assignment A.vzero [])
  sa_inv a := by
    exact h 3 (assignment A.zero [a]) (assignment A.vzero [])
  s_sub a b := by
    exact h 4 (assignment A.zero [a, b]) (assignment A.vzero [])
  sm_assoc a b c := by
    exact h 5 (assignment A.zero [a, b, c]) (assignment A.vzero [])
  sm_comm a b := by
    exact h 6 (assignment A.zero [a, b]) (assignment A.vzero [])
  sm_one a := by
    exact h 7 (assignment A.zero [a]) (assignment A.vzero [])
  sm_distrib a b c := by
    exact h 8 (assignment A.zero [a, b, c]) (assignment A.vzero [])
  va_assoc x y z := by
    exact h 9 (assignment A.zero []) (assignment A.vzero [x, y, z])
  va_comm x y := by
    exact h 10 (assignment A.zero []) (assignment A.vzero [x, y])
  va_zero x := by
    exact h 11 (assignment A.zero []) (assignment A.vzero [x])
  va_inv x := by
    exact h 12 (assignment A.zero []) (assignment A.vzero [x])
  v_sub x y := by
    exact h 13 (assignment A.zero []) (assignment A.vzero [x, y])
  v_sadd a x y := by
    exact h 14 (assignment A.zero [a]) (assignment A.vzero [x, y])
  v_adds a b x := by
    exact h 15 (assignment A.zero [a, b]) (assignment A.vzero [x])
  v_mul a b x := by
    exact h 16 (assignment A.zero [a, b]) (assignment A.vzero [x])
  v_one x := by
    exact h 17 (assignment A.zero []) (assignment A.vzero [x])
  dot_comm x y := by
    exact h 18 (assignment A.zero []) (assignment A.vzero [x, y])
  dot_add x y z := by
    exact h 19 (assignment A.zero []) (assignment A.vzero [x, y, z])
  dot_smul a x y := by
    exact h 20 (assignment A.zero [a]) (assignment A.vzero [x, y])
  cross_add_left x y z := by
    exact h 21 (assignment A.zero []) (assignment A.vzero [x, y, z])
  cross_add_right x y z := by
    exact h 22 (assignment A.zero []) (assignment A.vzero [x, y, z])
  cross_smul_left a x y := by
    exact h 23 (assignment A.zero [a]) (assignment A.vzero [x, y])
  cross_smul_right a x y := by
    exact h 24 (assignment A.zero [a]) (assignment A.vzero [x, y])
  cross_anti x y := by
    exact h 25 (assignment A.zero []) (assignment A.vzero [x, y])
  bac_cab x y z := by
    exact h 26 (assignment A.zero []) (assignment A.vzero [x, y, z])
  dot_crosses x y z w := by
    exact h 27 (assignment A.zero []) (assignment A.vzero [x, y, z, w])

private theorem coreEquation_real (i : Fin 28) : (coreEquation i).Holds realVector := by
  fin_cases i
  · intro s v
    change realVector.add (realVector.add (s 0) (s 1)) (s 2) = realVector.add (s 0) (realVector.add (s 1) (s 2))
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.add (s 0) (s 1) = realVector.add (s 1) (s 0)
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.add realVector.zero (s 0) = s 0
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.add (realVector.sub realVector.zero (s 0)) (s 0) = realVector.zero
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.sub (s 0) (s 1) = realVector.add (s 0) (realVector.sub realVector.zero (s 1))
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.mul (realVector.mul (s 0) (s 1)) (s 2) = realVector.mul (s 0) (realVector.mul (s 1) (s 2))
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.mul (s 0) (s 1) = realVector.mul (s 1) (s 0)
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.mul realVector.one (s 0) = s 0
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.mul (s 0) (realVector.add (s 1) (s 2)) = realVector.add (realVector.mul (s 0) (s 1)) (realVector.mul (s 0) (s 2))
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.vadd (realVector.vadd (v 0) (v 1)) (v 2) = realVector.vadd (v 0) (realVector.vadd (v 1) (v 2))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.vadd (v 0) (v 1) = realVector.vadd (v 1) (v 0)
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.vadd realVector.vzero (v 0) = v 0
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.vadd (realVector.vsub realVector.vzero (v 0)) (v 0) = realVector.vzero
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.vsub (v 0) (v 1) = realVector.vadd (v 0) (realVector.vsub realVector.vzero (v 1))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.smul (s 0) (realVector.vadd (v 0) (v 1)) = realVector.vadd (realVector.smul (s 0) (v 0)) (realVector.smul (s 0) (v 1))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.smul (realVector.add (s 0) (s 1)) (v 0) = realVector.vadd (realVector.smul (s 0) (v 0)) (realVector.smul (s 1) (v 0))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.smul (realVector.mul (s 0) (s 1)) (v 0) = realVector.smul (s 0) (realVector.smul (s 1) (v 0))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.smul realVector.one (v 0) = v 0
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.dot (v 0) (v 1) = realVector.dot (v 1) (v 0)
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.dot (realVector.vadd (v 0) (v 1)) (v 2) = realVector.add (realVector.dot (v 0) (v 2)) (realVector.dot (v 1) (v 2))
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.dot (realVector.smul (s 0) (v 0)) (v 1) = realVector.mul (s 0) (realVector.dot (v 0) (v 1))
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.cross (realVector.vadd (v 0) (v 1)) (v 2) = realVector.vadd (realVector.cross (v 0) (v 2)) (realVector.cross (v 1) (v 2))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.cross (v 0) (realVector.vadd (v 1) (v 2)) = realVector.vadd (realVector.cross (v 0) (v 1)) (realVector.cross (v 0) (v 2))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.cross (realVector.smul (s 0) (v 0)) (v 1) = realVector.smul (s 0) (realVector.cross (v 0) (v 1))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.cross (v 0) (realVector.smul (s 0) (v 1)) = realVector.smul (s 0) (realVector.cross (v 0) (v 1))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.cross (v 0) (v 1) = realVector.vsub realVector.vzero (realVector.cross (v 1) (v 0))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.cross (v 0) (realVector.cross (v 1) (v 2)) = realVector.vsub (realVector.smul (realVector.dot (v 0) (v 2)) (v 1)) (realVector.smul (realVector.dot (v 0) (v 1)) (v 2))
    ext j
    fin_cases j <;> simp [realVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring
  · intro s v
    change realVector.dot (realVector.cross (v 0) (v 1)) (realVector.cross (v 2) (v 3)) = realVector.sub (realVector.mul (realVector.dot (v 0) (v 2)) (realVector.dot (v 1) (v 3))) (realVector.mul (realVector.dot (v 0) (v 3)) (realVector.dot (v 1) (v 2)))
    simp [realVector, Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val] <;> ring

private abbrev scalarRing {S V : Type u} {A : Operations S V} (h : Core A) : CommRing S :=
  letI : Add S := ⟨A.add⟩
  letI : Mul S := ⟨A.mul⟩
  letI : Zero S := ⟨A.zero⟩
  letI : One S := ⟨A.one⟩
  letI : Neg S := ⟨A.sub A.zero⟩
  CommRing.ofMinimalAxioms h.sa_assoc h.sa_zero h.sa_inv h.sm_assoc h.sm_comm
    h.sm_one h.sm_distrib

private abbrev vectorGroup {S V : Type u} {A : Operations S V} (h : Core A) : AddCommGroup V :=
  letI : Add V := ⟨A.vadd⟩
  letI : Zero V := ⟨A.vzero⟩
  letI : Neg V := ⟨A.vsub A.vzero⟩
  { AddGroup.ofLeftAxioms h.va_assoc h.va_zero h.va_inv with add_comm := h.va_comm }

private abbrev vectorModule {S V : Type u} {A : Operations S V} (h : Core A) :
    letI := scalarRing h
    letI := vectorGroup h
    Module S V :=
  letI := scalarRing h
  letI := vectorGroup h
  letI : SMul S V := ⟨A.smul⟩
  Module.ofMinimalAxioms h.v_sadd h.v_adds h.v_mul h.v_one

private def sNat : ℕ → Term .scalar
  | 0 => .zero
  | n+1 => .add (sNat n) .one

private def sInt (z : ℤ) : Term .scalar :=
  if 0 ≤ z then sNat z.toNat else .sub .zero (sNat (-z).toNat)

private def opQ {S V : Type u} (A : Operations S V) {ι : Type}
    (v : ι → V) (i j : ι) : S := A.dot (v i) (v j)

private def opP {S V : Type u} (A : Operations S V) {ι : Type}
    (v : ι → V) (t : Fin 3 → ι) : S := A.dot (v (t 0)) (A.cross (v (t 1)) (v (t 2)))

private def ScalarExpr.term {ι : Type} (f : ι → ℕ) : ScalarExpr ι → Term .scalar
  | .num z => sInt z
  | .svar i => .svar i
  | .dot i j => .dot (.vvar (f i)) (.vvar (f j))
  | .vol t => .dot (.vvar (f (t 0))) (.cross (.vvar (f (t 1))) (.vvar (f (t 2))))
  | .add a b => .add (a.term f) (b.term f)
  | .sub a b => .sub (a.term f) (b.term f)
  | .mul a b => .mul (a.term f) (b.term f)

private def dotGrad {S V : Type u} (A : Operations S V) {ι : Type}
    (v : ι → V) (mark : ι → Bool) (i j : ι) : V :=
  A.vadd (if mark i then v j else A.vzero) (if mark j then v i else A.vzero)

private def volGrad {S V : Type u} (A : Operations S V) {ι : Type}
    (v : ι → V) (mark : ι → Bool) (t : Fin 3 → ι) : V :=
  A.vadd (A.vadd
    (if mark (t 0) then A.cross (v (t 1)) (v (t 2)) else A.vzero)
    (if mark (t 1) then A.cross (v (t 2)) (v (t 0)) else A.vzero))
    (if mark (t 2) then A.cross (v (t 0)) (v (t 1)) else A.vzero)

private def ScalarExpr.gradient {ι : Type} (f : ι → ℕ) (mark : ι → Bool) :
    ScalarExpr ι → Term .vector
  | .num _ | .svar _ => .vzero
  | .dot i j => .vadd (if mark i then .vvar (f j) else .vzero)
      (if mark j then .vvar (f i) else .vzero)
  | .vol t => .vadd (.vadd
      (if mark (t 0) then .cross (.vvar (f (t 1))) (.vvar (f (t 2))) else .vzero)
      (if mark (t 1) then .cross (.vvar (f (t 2))) (.vvar (f (t 0))) else .vzero))
      (if mark (t 2) then .cross (.vvar (f (t 0))) (.vvar (f (t 1))) else .vzero)
  | .add a b => .vadd (a.gradient f mark) (b.gradient f mark)
  | .sub a b => .vsub (a.gradient f mark) (b.gradient f mark)
  | .mul a b => .vadd (.smul (a.term f) (b.gradient f mark))
      (.smul (b.term f) (a.gradient f mark))

private def exprSum {ι α : Type} (s : Finset α) (f : α → ScalarExpr ι) : ScalarExpr ι :=
  s.toList.foldr (fun j e => (f j).add e) (.num 0)

private def exprProd {ι α : Type} (s : Finset α) (f : α → ScalarExpr ι) : ScalarExpr ι :=
  s.toList.foldr (fun j e => (f j).mul e) (.num 1)

private theorem eval_exprSum {R : Type*} [CommRing R] {ι α : Type}
    (s : ℕ → R) (q : ι → ι → R) (p : (Fin 3 → ι) → R)
    (I : Finset α) (f : α → ScalarExpr ι) :
    (exprSum I f).eval s q p = ∑ j ∈ I, (f j).eval s q p := by
  unfold exprSum
  rw [← Finset.sum_map_toList]
  induction I.toList <;> simp [ScalarExpr.eval, *]

private theorem eval_exprProd {R : Type*} [CommRing R] {ι α : Type}
    (s : ℕ → R) (q : ι → ι → R) (p : (Fin 3 → ι) → R)
    (I : Finset α) (f : α → ScalarExpr ι) :
    (exprProd I f).eval s q p = ∏ j ∈ I, (f j).eval s q p := by
  unfold exprProd
  rw [← Finset.prod_map_toList]
  induction I.toList <;> simp [ScalarExpr.eval, *]

private def rankExpr {ι : Type} (k : Fin 4) (x y : Fin 4 → ι) (t : Fin 3 → ι) :
    ScalarExpr ι :=
  exprSum (rankIndices k) fun j =>
    (ScalarExpr.num (rankSigns j)).mul
      ((exprProd (tailIndices k) fun i => .dot (x i) (y (rankTable j i))).mul
        (if k = 0 then .num 1 else .vol (fun i =>
          if i.val < k.val then y (rankTable j i.castSucc) else t i)))

private def volProdExpr {ι : Type} (t u : Fin 3 → ι) : ScalarExpr ι :=
  exprSum Finset.univ fun σ : Equiv.Perm (Fin 3) =>
    (ScalarExpr.num (Equiv.Perm.sign σ : ℤ)).mul
      (exprProd Finset.univ fun i : Fin 3 => .dot (t (σ i)) (u i))

private def repeatTriple (i : Fin 3) : Fin 3 → Fin 11 :=
  ![![0,0,1],![0,1,0],![0,1,1]] i

private abbrev Shape := Fin 1 ⊕ Fin 3 ⊕ Equiv.Perm (Fin 3) ⊕ Fin 4 ⊕ Fin 1

private def firstBlock (i : Fin 4) : Fin 11 := i.castLE (by decide)
private def secondBlock (i : Fin 4) : Fin 11 := ⟨i.val+4, by omega⟩
private def thirdBlock (i : Fin 3) : Fin 11 := ⟨i.val+8, by omega⟩
private def volumeFirst (i : Fin 3) : Fin 11 := i.castLE (by decide)
private def volumeSecond (i : Fin 3) : Fin 11 := ⟨i.val+3, by omega⟩

private def lawExpr : Shape → ScalarExpr (Fin 11)
  | .inl _ => .sub (.dot 0 1) (.dot 1 0)
  | .inr (.inl i) => .vol (repeatTriple i)
  | .inr (.inr (.inl σ)) =>
    let t := volumeFirst
    .sub (.vol (t ∘ σ)) (.mul (.num (Equiv.Perm.sign σ)) (.vol t))
  | .inr (.inr (.inr (.inl k))) =>
    rankExpr k firstBlock secondBlock thirdBlock
  | .inr (.inr (.inr (.inr _))) =>
    let t := volumeFirst
    let u := volumeSecond
    .sub (.mul (.vol t) (.vol u)) (volProdExpr t u)

private def localScalar (k : Shape) : Equation :=
  scEq ((lawExpr k).term Fin.val) .zero

private def localVector (km : Shape × (Fin 11 → Bool)) : Equation :=
  vecEq ((lawExpr km.1).gradient Fin.val km.2) .vzero

private structure Bridge {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    (A : Operations S V) : Prop where
  szero : A.zero = 0
  sone : A.one = 1
  sadd : A.add = (· + ·)
  ssub : A.sub = (· - ·)
  smul : A.mul = (· * ·)
  vzero : A.vzero = 0
  vadd : A.vadd = (· + ·)
  vsub : A.vsub = (· - ·)
  scale : A.smul = (· • ·)

private theorem bridge_real : Bridge realVector := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem bridge_core {S V : Type u} {A : Operations S V} (h : Core A) :
    letI := scalarRing h
    letI := vectorGroup h
    letI := vectorModule h
    Bridge A := by
  letI := scalarRing h
  letI := vectorGroup h
  letI := vectorModule h
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,?_,rfl⟩
  · exact funext fun a => funext (h.s_sub a)
  · exact funext fun a => funext (h.v_sub a)

private theorem sNat_eval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (s : ℕ → S) (v : ℕ → V) (n : ℕ) :
    (sNat n).eval A s v = (n : S) := by
  induction n <;> simp [sNat, Term.eval, B.sadd, B.sone, B.szero, *] <;> rfl

private theorem sInt_eval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (s : ℕ → S) (v : ℕ → V) (z : ℤ) :
    (sInt z).eval A s v = (z : S) := by
  cases z <;> simp [sInt, sNat_eval B, Term.eval, B.ssub, B.szero] <;> rfl

private theorem expr_term_eval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (s : ℕ → S) (v : ℕ → V)
    {ι : Type} (f : ι → ℕ) (e : ScalarExpr ι) :
    (e.term f).eval A s v = e.eval s (opQ A (v ∘ f)) (opP A (v ∘ f)) := by
  induction e <;> simp [ScalarExpr.term, ScalarExpr.eval, Term.eval, sInt_eval B,
    opQ, opP, B.sadd, B.ssub, B.smul, *] <;> rfl

private def oppositeRingMap (S : Type*) [CommRing S] : Sᵐᵒᵖ →+* S where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm b.unop a.unop

local instance oppositeAction (S V : Type*) [CommRing S] [AddCommGroup V] [Module S V] :
    Module Sᵐᵒᵖ V := Module.compHom V (oppositeRingMap S)

local instance oppositeCentral (S V : Type*) [CommRing S] [AddCommGroup V] [Module S V] :
    IsCentralScalar S V := ⟨fun _ _ => rfl⟩

private abbrev Dual := TrivSqZeroExt

private def dualQ {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    (A : Operations S V) {ι : Type} (v : ι → V) (mark : ι → Bool) (i j : ι) : Dual S V :=
  ⟨opQ A v i j, dotGrad A v mark i j⟩

private def dualP {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    (A : Operations S V) {ι : Type} (v : ι → V) (mark : ι → Bool) (t : Fin 3 → ι) : Dual S V :=
  ⟨opP A v t, volGrad A v mark t⟩

private def dualEval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    (A : Operations S V) (s : ℕ → S) {ι : Type} (v : ι → V) (mark : ι → Bool)
    (e : ScalarExpr ι) : Dual S V :=
  e.eval (fun i => TrivSqZeroExt.inl (s i)) (dualQ A v mark) (dualP A v mark)

private theorem dual_fst {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    (A : Operations S V) (s : ℕ → S) {ι : Type} (v : ι → V) (mark : ι → Bool)
    (e : ScalarExpr ι) :
    (dualEval A s v mark e).fst = e.eval s (opQ A v) (opP A v) := by
  unfold dualEval
  induction e <;> simp [ScalarExpr.eval, dualQ, dualP, *]

private theorem dual_snd {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (s : ℕ → S) (v : ℕ → V)
    {ι : Type} (f : ι → ℕ) (mark : ι → Bool) (e : ScalarExpr ι) :
    (dualEval A s (v ∘ f) mark e).snd = (e.gradient f mark).eval A s v := by
  have he (r : Sᵐᵒᵖ) (x : V) : r • x = r.unop • x := rfl
  induction e with
  | num z => simp [dualEval, ScalarExpr.eval, ScalarExpr.gradient, Term.eval, B.vzero]
  | svar i => simp [dualEval, ScalarExpr.eval, ScalarExpr.gradient, Term.eval, B.vzero]
  | dot i j => by_cases hi : mark i <;> by_cases hj : mark j <;>
      simp [dualEval, ScalarExpr.eval, ScalarExpr.gradient, Term.eval, dualQ, dotGrad, hi, hj]
  | vol t => by_cases h0 : mark (t 0) <;> by_cases h1 : mark (t 1) <;> by_cases h2 : mark (t 2) <;>
      simp [dualEval, ScalarExpr.eval, ScalarExpr.gradient, Term.eval, dualP, volGrad, h0, h1, h2]
  | add a b ha hb =>
    change (dualEval A s (v ∘ f) mark a).snd + (dualEval A s (v ∘ f) mark b).snd = _
    rw [ha,hb]
    exact (congrFun (congrFun B.vadd _ ) _).symm
  | sub a b ha hb =>
    change (dualEval A s (v ∘ f) mark a).snd - (dualEval A s (v ∘ f) mark b).snd = _
    rw [ha,hb]
    exact (congrFun (congrFun B.vsub _) _).symm
  | mul a b ha hb =>
    simp only [dualEval, ScalarExpr.eval, ScalarExpr.gradient, Term.eval, TrivSqZeroExt.snd_mul]
    change (dualEval A s (v ∘ f) mark a).fst • (dualEval A s (v ∘ f) mark b).snd +
        (MulOpposite.op (dualEval A s (v ∘ f) mark b).fst) • (dualEval A s (v ∘ f) mark a).snd = _
    rw [he, MulOpposite.unop_op, dual_fst, dual_fst, ha, hb,
      ← expr_term_eval B, ← expr_term_eval B, B.vadd, B.scale]

private theorem eval_rankExpr {R : Type*} [CommRing R] {ι : Type}
    (s : ℕ → R) (q : ℕ → ℕ → R) (p : (Fin 3 → ℕ) → R) (f : ι → ℕ)
    (k : Fin 4) (x y : Fin 4 → ι) (t : Fin 3 → ι) :
    (rankExpr k x y t).eval s (fun i j => q (f i) (f j)) (fun t => p (f ∘ t)) =
      rankEval q p k (f ∘ x) (f ∘ y) (f ∘ t) := by
  simp only [rankExpr, rankEval, eval_exprSum, eval_exprProd, ScalarExpr.eval, Function.comp_apply,
    zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hk : k = 0 <;> simp only [hk, ScalarExpr.eval, Int.cast_one, if_true, if_false]
  have he : (f ∘ fun i : Fin 3 =>
        if i.val < k.val then y (rankTable j i.castSucc) else t i) =
      rankTriple k (f ∘ y) (f ∘ t) j := by
    funext i
    by_cases hi : i.val < k.val <;> simp [rankTriple, hi]
  rw [he]

private theorem eval_volProdExpr {R : Type*} [CommRing R] {ι : Type}
    (s : ℕ → R) (q : ℕ → ℕ → R) (p : (Fin 3 → ℕ) → R) (f : ι → ℕ)
    (t u : Fin 3 → ι) :
    (volProdExpr t u).eval s (fun i j => q (f i) (f j)) (fun t => p (f ∘ t)) =
      volumeProduct q (f ∘ t) (f ∘ u) := by
  simp only [volProdExpr, volumeProduct, eval_exprSum, eval_exprProd, ScalarExpr.eval,
    Function.comp_apply, zsmul_eq_mul]

private theorem repeat_noninjective (i : Fin 3) : ¬ Function.Injective (repeatTriple i) := by
  have hh : ∀ i, ∃ a b, a ≠ b ∧ repeatTriple i a = repeatTriple i b := by decide
  obtain ⟨a,b,hn,he⟩ := hh i
  exact fun H => hn (H he)

private theorem law_expr_zero {R : Type*} [CommRing R] (s : ℕ → R)
    {q : ℕ → ℕ → R} {p : (Fin 3 → ℕ) → R} (h : Laws q p)
    (hv : ∀ t u, p t * p u = volumeProduct q t u)
    (f : Fin 11 → ℕ) (k : Shape) :
    (lawExpr k).eval s (fun i j => q (f i) (f j)) (fun t => p (f ∘ t)) = 0 := by
  rcases k with k | k | σ | k | k
  · exact sub_eq_zero.mpr (h.symmetric _ _)
  · exact h.zero_volume _ (fun hf => repeat_noninjective k (fun _ _ he => hf (congrArg f he)))
  · simpa only [lawExpr, ScalarExpr.eval, sub_eq_zero, ← zsmul_eq_mul, Function.comp_assoc]
      using h.perm_volume (f ∘ volumeFirst) σ
  · exact (eval_rankExpr s q p f k firstBlock secondBlock thirdBlock).trans (h.rank _ _ _ _)
  · simp only [lawExpr, ScalarExpr.eval, eval_volProdExpr, sub_eq_zero]
    exact hv _ _

private def extendFin {T : Type*} (zero : T) {n : ℕ} (x : Fin n → T) (i : ℕ) : T :=
  if hi : i < n then x ⟨i,hi⟩ else zero

private theorem extendFin_apply {T : Type*} (zero : T) {n : ℕ} (x : Fin n → T)
    (i : Fin n) : extendFin zero x i.val = x i := by
  simp [extendFin, i.isLt]

private theorem law_coordinate_zero {R : Type*} [CommRing R] (s : ℕ → R)
    (v : Fin 11 → Fin 3 → R) (k : Shape) :
    (lawExpr k).eval s (fun i j => dotProduct (v i) (v j))
      (fun t => dotProduct (v (t 0)) (crossProduct (v (t 1)) (v (t 2)))) = 0 := by
  let w := extendFin 0 v
  have h := law_expr_zero s (coordinate_laws w) (coordinate_volumeProduct w) Fin.val k
  simpa [vecDot, vecVol, w, extendFin_apply, Function.comp_apply] using h

private theorem realDualSndMul (x y : Dual ℝ ℝ) :
    (x*y).snd = x.fst * y.snd + y.fst * x.snd := rfl

private theorem realDualSndSub (x y : Dual ℝ ℝ) :
    (x-y).snd = x.snd - y.snd := rfl

private theorem realDualFstMul (x y : Dual ℝ ℝ) :
    (x*y).fst = x.fst * y.fst := rfl

private theorem realDualFstSub (x y : Dual ℝ ℝ) :
    (x-y).fst = x.fst - y.fst := rfl

private theorem realDualSndMk (x y : ℝ) : (⟨x,y⟩ : Dual ℝ ℝ).snd = y := rfl
private theorem realDualFstMk (x y : ℝ) : (⟨x,y⟩ : Dual ℝ ℝ).fst = x := rfl

-- Evaluating the gradient in one coordinate is equivalent to taking the
-- square-zero coefficient after perturbing the marked vectors in that coordinate.
private theorem dual_coordinate_zero (s : ℕ → ℝ) (v : Fin 11 → Fin 3 → ℝ)
    (mark : Fin 11 → Bool) (k : Shape) :
    dualEval realVector s v mark (lawExpr k) = 0 := by
  let e := dualEval realVector s v mark (lawExpr k)
  apply TrivSqZeroExt.ext
  · rw [dual_fst]
    exact law_coordinate_zero s v k
  · funext a
    let H : Dual ℝ (Fin 3 → ℝ) →+* Dual ℝ ℝ := {
      toFun := fun z => ⟨z.fst, z.snd a⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
    let w (i : Fin 11) (b : Fin 3) : Dual ℝ ℝ := ⟨v i b, if mark i ∧ b = a then 1 else 0⟩
    have hQ (i j : Fin 11) :
        H (dualQ realVector v mark i j) = dotProduct (w i) (w j) := by
      apply TrivSqZeroExt.ext
      · change dotProduct (v i) (v j) = (dotProduct (w i) (w j)).fst
        simp only [dotProduct,Fin.sum_univ_three,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul]
        rfl
      · change dotGrad realVector v mark i j a = (dotProduct (w i) (w j)).snd
        simp only [dotProduct,Fin.sum_univ_three,TrivSqZeroExt.snd_add,realDualSndMul]
        fin_cases a <;> by_cases hi : mark i <;> by_cases hj : mark j <;>
          simp [dotGrad,realVector,w,hi,hj,realDualFstMk,realDualSndMk,Pi.add_apply,add_comm]
    have hP (t : Fin 3 → Fin 11) :
        H (dualP realVector v mark t) =
          dotProduct (w (t 0)) (crossProduct (w (t 1)) (w (t 2))) := by
      apply TrivSqZeroExt.ext
      · change dotProduct (v (t 0)) (crossProduct (v (t 1)) (v (t 2))) =
          (dotProduct (w (t 0)) (crossProduct (w (t 1)) (w (t 2)))).fst
        rfl
      · change volGrad realVector v mark t a =
          (dotProduct (w (t 0)) (crossProduct (w (t 1)) (w (t 2)))).snd
        simp only [dotProduct,Fin.sum_univ_three,cross_apply]
        dsimp only [Matrix.cons_val]
        simp only [TrivSqZeroExt.snd_add,realDualSndMul,realDualSndSub,realDualFstMul,realDualFstSub]
        fin_cases a <;>
          by_cases h0 : mark (t 0) <;> by_cases h1 : mark (t 1) <;> by_cases h2 : mark (t 2) <;>
          simp [volGrad,realVector,cross_apply,Matrix.cons_val,w,h0,h1,h2,
            realDualFstMk,realDualSndMk,Pi.add_apply] <;> ring
    have hz : H e = 0 := by
      dsimp only [e, dualEval]
      rw [map_expr]
      simp only [hQ, Function.comp_def, hP]
      exact law_coordinate_zero _ w k
    exact congrArg TrivSqZeroExt.snd hz

private theorem localScalar_real (k : Shape) : (localScalar k).Holds realVector := by
  intro s v
  change ((lawExpr k).term Fin.val).eval realVector s v = (0 : ℝ)
  rw [expr_term_eval bridge_real]
  exact law_coordinate_zero s (v ∘ Fin.val) k

private theorem localVector_real (k : Shape × (Fin 11 → Bool)) :
    (localVector k).Holds realVector := by
  intro s v
  change ((lawExpr k.1).gradient Fin.val k.2).eval realVector s v = (0 : Fin 3 → ℝ)
  rw [← dual_snd bridge_real]
  rw [dual_coordinate_zero]
  rfl

private theorem local_dual_zero {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A)
    (h₁ : ∀ k, (localScalar k).Holds A) (h₂ : ∀ k, (localVector k).Holds A)
    (s : ℕ → S) (v : Fin 11 → V) (mark : Fin 11 → Bool) (k : Shape) :
    dualEval A s v mark (lawExpr k) = 0 := by
  let vv := extendFin A.vzero v
  have hExt : vv ∘ (Fin.val : Fin 11 → ℕ) = v := funext (extendFin_apply _ _)
  apply TrivSqZeroExt.ext
  · rw [dual_fst, ← hExt, ← expr_term_eval B]
    exact (h₁ k s vv).trans B.szero
  · rw [← hExt, dual_snd B]
    exact (h₂ (k,mark) s vv).trans B.vzero

private def fillRank (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) (i : Fin 11) : ℕ :=
  if h : i.val < 4 then x ⟨i.val,h⟩
  else if h' : i.val < 8 then y ⟨i.val-4,by omega⟩
  else t ⟨i.val-8,by omega⟩

private theorem fillRank_eq (x y : Fin 4 → ℕ) (t : Fin 3 → ℕ) :
    fillRank x y t ∘ firstBlock = x ∧ fillRank x y t ∘ secondBlock = y ∧
      fillRank x y t ∘ thirdBlock = t := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · simp [fillRank,firstBlock,i.isLt]
  · have hi : ¬ i.val + 4 < 4 := by omega
    have hj : i.val + 4 < 8 := by omega
    simp [fillRank,secondBlock,hi,hj]
  · have hi : ¬ i.val + 8 < 4 := by omega
    have hj : ¬ i.val + 8 < 8 := by omega
    simp [fillRank,thirdBlock,hi,hj]

private def fillVolume (t u : Fin 3 → ℕ) (i : Fin 11) : ℕ :=
  if h : i.val < 3 then t ⟨i.val,h⟩
  else if h' : i.val < 6 then u ⟨i.val-3,by omega⟩
  else 0

private theorem fillVolume_eq (t u : Fin 3 → ℕ) :
    fillVolume t u ∘ volumeFirst = t ∧ fillVolume t u ∘ volumeSecond = u := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simp [fillVolume,volumeFirst,i.isLt]
  · have hi : ¬ i.val + 3 < 3 := by omega
    have hj : i.val + 3 < 6 := by omega
    simp [fillVolume,volumeSecond,hi,hj]

private theorem triple_collision (t : Fin 3 → ℕ) (h : ¬ Function.Injective t) :
    t 0 = t 1 ∨ t 0 = t 2 ∨ t 1 = t 2 := by
  obtain ⟨i,j,h,hn⟩ := Function.not_injective_iff.mp h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact False.elim (hn rfl)
    | exact Or.inl h
    | exact Or.inl h.symm
    | exact Or.inr (Or.inl h)
    | exact Or.inr (Or.inl h.symm)
    | exact Or.inr (Or.inr h)
    | exact Or.inr (Or.inr h.symm)

private theorem local_implies_laws {R : Type*} [CommRing R] (s : ℕ → R)
    {q : ℕ → ℕ → R} {p : (Fin 3 → ℕ) → R}
    (h : ∀ (k : Shape) (f : Fin 11 → ℕ),
      (lawExpr k).eval s (fun i j => q (f i) (f j)) (fun t => p (f ∘ t)) = 0) :
    Laws q p ∧ ∀ t u, p t * p u = volumeProduct q t u := by
  constructor
  · constructor
    · intro a b
      exact sub_eq_zero.mp (h (.inl 0) (fun i => if i = 0 then a else b))
    · intro t ht
      rcases triple_collision t ht with he | he | he
      · let f (i : Fin 11) := if i = 0 then t 0 else t 2
        have hf : f ∘ repeatTriple 0 = t := by
          funext i
          fin_cases i
          · rfl
          · exact he
          · rfl
        exact hf ▸ h (.inr (.inl 0)) f
      · let f (i : Fin 11) := if i = 0 then t 0 else t 1
        have hf : f ∘ repeatTriple 1 = t := by
          funext i
          fin_cases i
          · rfl
          · rfl
          · exact he
        exact hf ▸ h (.inr (.inl 1)) f
      · let f (i : Fin 11) := if i = 0 then t 0 else t 1
        have hf : f ∘ repeatTriple 2 = t := by
          funext i
          fin_cases i
          · rfl
          · rfl
          · exact he
        exact hf ▸ h (.inr (.inl 2)) f
    · intro t σ
      have hh := h (.inr (.inr (.inl σ))) (fillVolume t t)
      simpa only [lawExpr, ScalarExpr.eval, sub_eq_zero, ← zsmul_eq_mul,
        ← Function.comp_assoc, (fillVolume_eq t t).1] using hh
    · intro k x y t
      have hh := h (.inr (.inr (.inr (.inl k)))) (fillRank x y t)
      change (rankExpr k firstBlock secondBlock thirdBlock).eval s _ _ = 0 at hh
      rw [eval_rankExpr, (fillRank_eq x y t).1, (fillRank_eq x y t).2.1,
        (fillRank_eq x y t).2.2] at hh
      exact hh
  · intro t u
    have hh := h (.inr (.inr (.inr (.inr 0)))) (fillVolume t u)
    simpa only [lawExpr, ScalarExpr.eval, eval_volProdExpr, sub_eq_zero,
      (fillVolume_eq t u).1, (fillVolume_eq t u).2] using hh

private theorem dual_laws {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A)
    (h₁ : ∀ k, (localScalar k).Holds A) (h₂ : ∀ k, (localVector k).Holds A)
    (s : ℕ → S) (v : ℕ → V) (mark : ℕ → Bool) :
    Laws (dualQ A v mark) (dualP A v mark) ∧
      ∀ t u, dualP A v mark t * dualP A v mark u = volumeProduct (dualQ A v mark) t u := by
  apply local_implies_laws (fun i => TrivSqZeroExt.inl (s i))
  intro k f
  exact local_dual_zero B h₁ h₂ s (v ∘ f) (mark ∘ f) k

private inductive VecAtom
  | var (i : ℕ)
  | cross (i j : ℕ)

private inductive VectorExpr
  | atom (a : VecAtom)
  | zero
  | add (a b : VectorExpr)
  | scale (a : ScalarExpr ℕ) (b : VectorExpr)

private def evalAtom {S V : Type u} (A : Operations S V) (v : ℕ → V) : VecAtom → V
  | .var i => v i
  | .cross i j => A.cross (v i) (v j)

private def VectorExpr.eval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    (A : Operations S V) (s : ℕ → S) (v : ℕ → V) : VectorExpr → V
  | .atom a => evalAtom A v a
  | .zero => 0
  | .add a b => eval A s v a + eval A s v b
  | .scale a b => a.eval s (opQ A v) (opP A v) • eval A s v b

private def dotAtoms : VecAtom → VecAtom → ScalarExpr ℕ
  | .var i, .var j => .dot i j
  | .var i, .cross j k => .vol ![i,j,k]
  | .cross i j, .var k => .vol ![k,i,j]
  | .cross i j, .cross k l =>
    .sub (.mul (.dot i k) (.dot j l)) (.mul (.dot i l) (.dot j k))

private def diffVector (a : ScalarExpr ℕ) (i : ℕ) (b : ScalarExpr ℕ) (j : ℕ) : VectorExpr :=
  .add (.scale a (.atom (.var i))) (.scale (.sub (.num 0) b) (.atom (.var j)))

private def crossAtoms : VecAtom → VecAtom → VectorExpr
  | .var i, .var j => .atom (.cross i j)
  | .var i, .cross j k => diffVector (.dot i k) j (.dot i j) k
  | .cross i j, .var k => diffVector (.dot k i) j (.dot k j) i
  | .cross i j, .cross k l => diffVector (.vol ![l,i,j]) k (.vol ![k,i,j]) l

private def dotWithAtom (a : VecAtom) : VectorExpr → ScalarExpr ℕ
  | .atom b => dotAtoms a b
  | .zero => .num 0
  | .add b c => .add (dotWithAtom a b) (dotWithAtom a c)
  | .scale b c => .mul b (dotWithAtom a c)

private def dotExpr : VectorExpr → VectorExpr → ScalarExpr ℕ
  | .atom a, b => dotWithAtom a b
  | .zero, _ => .num 0
  | .add a b, c => .add (dotExpr a c) (dotExpr b c)
  | .scale a b, c => .mul a (dotExpr b c)

private def crossWithAtom (a : VecAtom) : VectorExpr → VectorExpr
  | .atom b => crossAtoms a b
  | .zero => .zero
  | .add b c => .add (crossWithAtom a b) (crossWithAtom a c)
  | .scale b c => .scale b (crossWithAtom a c)

private def crossExpr : VectorExpr → VectorExpr → VectorExpr
  | .atom a, b => crossWithAtom a b
  | .zero, _ => .zero
  | .add a b, c => .add (crossExpr a c) (crossExpr b c)
  | .scale a b, c => .scale a (crossExpr b c)

private def dotLinear {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) : V →ₗ[S] V →ₗ[S] S :=
  LinearMap.mk₂ S A.dot
    (by simpa only [B.vadd,B.sadd] using C.dot_add)
    (by simpa only [B.scale,B.smul,smul_eq_mul] using C.dot_smul)
    (by intro a b c; simpa only [← B.vadd, ← B.sadd, C.dot_comm a] using C.dot_add b c a)
    (by intro r a b; simpa only [← B.scale, smul_eq_mul, ← B.smul, C.dot_comm a] using
      C.dot_smul r b a)

private def crossLinear {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) : V →ₗ[S] V →ₗ[S] V :=
  LinearMap.mk₂ S A.cross
    (by simpa only [B.vadd] using C.cross_add_left)
    (by simpa only [B.scale] using C.cross_smul_left)
    (by simpa only [B.vadd] using C.cross_add_right)
    (by simpa only [B.scale] using C.cross_smul_right)

private theorem atom_dot_eval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) (s : ℕ → S) (v : ℕ → V) (a b : VecAtom) :
    (dotAtoms a b).eval s (opQ A v) (opP A v) = dotLinear B C (evalAtom A v a) (evalAtom A v b) := by
  cases a with
  | var i => cases b <;> rfl
  | cross i j =>
    cases b with
    | var k => exact C.dot_comm (v k) (A.cross (v i) (v j))
    | cross k l =>
      simpa [dotAtoms,ScalarExpr.eval,dotLinear,LinearMap.mk₂_apply,evalAtom,opQ,
        B.smul,B.ssub] using (C.dot_crosses (v i) (v j) (v k) (v l)).symm

private theorem atom_cross_eval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) (s : ℕ → S) (v : ℕ → V) (a b : VecAtom) :
    (crossAtoms a b).eval A s v = crossLinear B C (evalAtom A v a) (evalAtom A v b) := by
  cases a with
  | var i =>
    cases b with
    | var j => rfl
    | cross j k =>
      simpa [crossAtoms,diffVector,VectorExpr.eval,ScalarExpr.eval,evalAtom,opQ,opP,sub_eq_add_neg,
        B.vsub,B.scale,crossLinear,LinearMap.mk₂_apply] using (C.bac_cab (v i) (v j) (v k)).symm
  | cross i j =>
    cases b with
    | var k =>
      have h := (C.cross_anti (A.cross (v i) (v j)) (v k)).trans
        (congrArg (A.vsub A.vzero) (C.bac_cab (v k) (v i) (v j)))
      simpa [crossAtoms,diffVector,VectorExpr.eval,ScalarExpr.eval,evalAtom,opQ,opP,sub_eq_add_neg,
        B.vsub,B.vzero,B.scale,crossLinear,LinearMap.mk₂_apply,neg_add_rev] using h.symm
    | cross k l =>
      simpa [crossAtoms,diffVector,VectorExpr.eval,ScalarExpr.eval,evalAtom,opQ,opP,sub_eq_add_neg,
        B.vsub,B.scale,crossLinear,LinearMap.mk₂_apply,Matrix.cons_val,
        C.dot_comm (A.cross (v i) (v j))] using (C.bac_cab (A.cross (v i) (v j)) (v k) (v l)).symm

private theorem eval_dotExpr {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) (s : ℕ → S) (v : ℕ → V)
    (a b : VectorExpr) :
    (dotExpr a b).eval s (opQ A v) (opP A v) = dotLinear B C (a.eval A s v) (b.eval A s v) := by
  have H (a : VecAtom) (b : VectorExpr) :
      (dotWithAtom a b).eval s (opQ A v) (opP A v) =
        dotLinear B C (evalAtom A v a) (b.eval A s v) := by
    induction b <;> simp [dotWithAtom, ScalarExpr.eval, VectorExpr.eval, atom_dot_eval B C, *, smul_eq_mul]
  induction a <;> simp [dotExpr, ScalarExpr.eval, VectorExpr.eval, H, *, smul_eq_mul]

private theorem eval_crossExpr {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) (s : ℕ → S) (v : ℕ → V)
    (a b : VectorExpr) :
    (crossExpr a b).eval A s v = crossLinear B C (a.eval A s v) (b.eval A s v) := by
  have H (a : VecAtom) (b : VectorExpr) :
      (crossWithAtom a b).eval A s v = crossLinear B C (evalAtom A v a) (b.eval A s v) := by
    induction b <;> simp [crossWithAtom, VectorExpr.eval, atom_cross_eval B C, *]
  induction a <;> simp [crossExpr, VectorExpr.eval, H, *]

private abbrev NormalExpr : Kind → Type
  | .scalar => ScalarExpr ℕ
  | .vector => VectorExpr

private def normalize : {k : Kind} → Term k → NormalExpr k
  | _, .svar i => ScalarExpr.svar i
  | _, .vvar i => VectorExpr.atom (.var i)
  | _, .zero => ScalarExpr.num 0
  | _, .one => ScalarExpr.num 1
  | _, .vzero => VectorExpr.zero
  | _, .add a b => ScalarExpr.add (normalize a) (normalize b)
  | _, .sub a b => ScalarExpr.sub (normalize a) (normalize b)
  | _, .mul a b => ScalarExpr.mul (normalize a) (normalize b)
  | _, .vadd a b => VectorExpr.add (normalize a) (normalize b)
  | _, .vsub a b => VectorExpr.add (normalize a) (.scale (.num (-1)) (normalize b))
  | _, .smul a b => VectorExpr.scale (normalize a) (normalize b)
  | _, .dot a b => dotExpr (normalize a) (normalize b)
  | _, .cross a b => crossExpr (normalize a) (normalize b)

private def evalNormal {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    (A : Operations S V) (s : ℕ → S) (v : ℕ → V) :
    {k : Kind} → NormalExpr k → Carrier S V k
  | .scalar, e => @ScalarExpr.eval S ℕ _ s (opQ A v) (opP A v) e
  | .vector, e => @VectorExpr.eval S V _ _ _ A s v e

private theorem normalize_eval {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) (s : ℕ → S) (v : ℕ → V) {k : Kind}
    (t : Term k) : evalNormal A s v (normalize t) = t.eval A s v := by
  induction t <;> simp_all [normalize, evalNormal, ScalarExpr.eval, VectorExpr.eval, Term.eval, evalAtom,
    eval_dotExpr B C, eval_crossExpr B C, dotLinear, crossLinear, LinearMap.mk₂_apply,
    B.szero, B.sone, B.sadd, B.ssub, B.smul, B.vzero, B.vadd, B.vsub, B.scale, sub_eq_add_neg] <;> try rfl
  case vsub a b _ _ =>
    have hv (x y : V) : x + (-1 : S) • y = x - y := by
      rw [neg_smul,one_smul,sub_eq_add_neg]
    exact hv (a.eval A s v) (b.eval A s v)

private def relabelExpr (f : ℕ → ℕ) : ScalarExpr ℕ → ScalarExpr ℕ
  | .num z => .num z
  | .svar i => .svar i
  | .dot i j => .dot (f i) (f j)
  | .vol t => .vol (f ∘ t)
  | .add a b => .add (relabelExpr f a) (relabelExpr f b)
  | .sub a b => .sub (relabelExpr f a) (relabelExpr f b)
  | .mul a b => .mul (relabelExpr f a) (relabelExpr f b)

-- Pair with a fresh vector variable. Its square-zero coefficient is the original
-- vector expression, even when the dot product of a model has a nonzero radical.
private def probeExpr : VectorExpr → ScalarExpr ℕ
  | .zero => .num 0
  | .atom (.var i) => .dot 0 (i+1)
  | .atom (.cross i j) => .vol ![0,i+1,j+1]
  | .add a b => .add (probeExpr a) (probeExpr b)
  | .scale a b => .mul (relabelExpr Nat.succ a) (probeExpr b)

private theorem relabel_eval {R : Type*} [CommRing R] (s : ℕ → R) (q : ℕ → ℕ → R)
    (p : (Fin 3 → ℕ) → R) (f : ℕ → ℕ) (e : ScalarExpr ℕ) :
    (relabelExpr f e).eval s q p =
      e.eval s (fun i j => q (f i) (f j)) (fun t => p (f ∘ t)) := by
  induction e <;> simp [relabelExpr, ScalarExpr.eval, *]

private theorem probe_real (s : ℕ → ℝ) (v : ℕ → Fin 3 → ℝ) (e : VectorExpr) :
    (probeExpr e).eval s (vecDot v) (vecVol v) =
      dotProduct (v 0) (e.eval realVector s (v ∘ Nat.succ)) := by
  induction e with
  | atom a => cases a <;> rfl
  | zero => simp [probeExpr, ScalarExpr.eval, VectorExpr.eval]
  | add a b ha hb => simp [probeExpr, ScalarExpr.eval, VectorExpr.eval, ha, hb, dotProduct_add]
  | scale a b hb =>
    simp only [probeExpr, ScalarExpr.eval, VectorExpr.eval, hb, relabel_eval, dotProduct_smul,
      smul_eq_mul]
    rfl

private def insertProbe {V : Type*} [Zero V] (v : ℕ → V) : ℕ → V
  | 0 => 0
  | i+1 => v i

private def markProbe (i : ℕ) : Bool := decide (i = 0)

private theorem probe_dual {S V : Type u} [CommRing S] [AddCommGroup V] [Module S V]
    {A : Operations S V} (B : Bridge A) (C : Core A) (s : ℕ → S) (v : ℕ → V) (e : VectorExpr) :
    dualEval A s (insertProbe v) markProbe (probeExpr e) =
      TrivSqZeroExt.inr (e.eval A s v) := by
  have hd0 (x : V) : A.dot 0 x = 0 := by
    exact (LinearMap.congr_fun (map_zero (dotLinear B C)) x)
  have hc0 (x : V) : A.cross 0 x = 0 := by
    exact (LinearMap.congr_fun (map_zero (crossLinear B C)) x)
  have hs (a : ScalarExpr ℕ) :
      dualEval A s (insertProbe v) markProbe (relabelExpr Nat.succ a) =
        TrivSqZeroExt.inl (a.eval s (opQ A v) (opP A v)) := by
    let incl : S →+* Dual S V := TrivSqZeroExt.inlHom S V
    have hx (i j : ℕ) : dualQ A (insertProbe v) markProbe (Nat.succ i) (Nat.succ j) =
        incl (opQ A v i j) := by
      simp [incl,dualQ,dotGrad,opQ,insertProbe,markProbe,B.vadd,B.vzero,TrivSqZeroExt.inr]
      rfl
    have hy (t : Fin 3 → ℕ) : dualP A (insertProbe v) markProbe (Nat.succ ∘ t) =
        incl (opP A v t) := by
      simp [incl,dualP,volGrad,opP,insertProbe,markProbe,B.vadd,B.vzero,TrivSqZeroExt.inr]
      rfl
    change (relabelExpr Nat.succ a).eval _ _ _ = incl (a.eval s (opQ A v) (opP A v))
    rw [relabel_eval, map_expr incl]
    simp only [hx,hy]
    rfl
  induction e with
  | atom a =>
    cases a <;> simp [dualEval,probeExpr,ScalarExpr.eval,dualQ,dualP,opQ,opP,dotGrad,volGrad,
      insertProbe,markProbe,VectorExpr.eval,evalAtom,B.vadd,B.vzero,hd0,Matrix.cons_val,
      TrivSqZeroExt.inr] <;> rfl
  | zero => simp [dualEval,probeExpr,ScalarExpr.eval,VectorExpr.eval]
  | add a b ha hb =>
    change dualEval A s (insertProbe v) markProbe (probeExpr a) +
      dualEval A s (insertProbe v) markProbe (probeExpr b) = _
    simp only [ha,hb,VectorExpr.eval,TrivSqZeroExt.inr_add]
  | scale a b hb =>
    change dualEval A s (insertProbe v) markProbe (relabelExpr Nat.succ a) *
      dualEval A s (insertProbe v) markProbe (probeExpr b) = _
    rw [hs,hb,TrivSqZeroExt.inl_mul_inr]
    rfl

private def basis : Finset Equation := by
  classical
  exact Finset.univ.image coreEquation ∪ Finset.univ.image localScalar ∪ Finset.univ.image localVector

private theorem basis_real : ∀ e ∈ basis, e.Holds realVector := by
  classical
  intro e he
  simp only [basis, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact coreEquation_real i
  · exact localScalar_real i
  · exact localVector_real i

private theorem basis_complete {S V : Type u} (A : Operations S V)
    (h : ∀ e ∈ basis, e.Holds A) (e : Equation) (he : e.Holds realVector) : e.Holds A := by
  classical
  have C : Core A := core_of_equations (fun i => h _ (by simp [basis]))
  have Cr : Core realVector := core_of_equations coreEquation_real
  have h₁ (k : Shape) : (localScalar k).Holds A := h _ (by simp [basis])
  have h₂ (k : Shape × (Fin 11 → Bool)) : (localVector k).Holds A := h _ (by simp [basis])
  letI := scalarRing C
  letI := vectorGroup C
  letI := vectorModule C
  have B := bridge_core C
  intro s v
  obtain ⟨k,l,r⟩ := e
  cases k
  · let d := ScalarExpr.sub (normalize l) (normalize r)
    have hd (sr : ℕ → ℝ) (vr : ℕ → Fin 3 → ℝ) : d.eval sr (vecDot vr) (vecVol vr) = 0 := by
      change (show ℝ from evalNormal realVector sr vr (normalize l)) -
        (show ℝ from evalNormal realVector sr vr (normalize r)) = 0
      rw [normalize_eval bridge_real Cr,normalize_eval bridge_real Cr]
      exact sub_eq_zero.mpr (he sr vr)
    obtain ⟨hl,hp⟩ := dual_laws B h₁ h₂ s v (fun _ => false)
    have hz := scalar_transfer (fun i => TrivSqZeroExt.inl (s i)) hl hp d hd
    change dualEval A s v (fun _ => false) d = 0 at hz
    have hh := congrArg TrivSqZeroExt.fst hz
    rw [dual_fst] at hh
    change (show S from evalNormal A s v (normalize l)) -
      (show S from evalNormal A s v (normalize r)) = 0 at hh
    rw [normalize_eval B C,normalize_eval B C] at hh
    have hv : (show S from l.eval A s v) = (show S from r.eval A s v) := sub_eq_zero.mp hh
    exact hv
  · let d := ScalarExpr.sub (probeExpr (normalize l)) (probeExpr (normalize r))
    have hd (sr : ℕ → ℝ) (vr : ℕ → Fin 3 → ℝ) : d.eval sr (vecDot vr) (vecVol vr) = 0 := by
      dsimp only [d,ScalarExpr.eval]
      rw [probe_real,probe_real]
      have hv : VectorExpr.eval realVector sr (vr ∘ Nat.succ) (normalize l) =
          VectorExpr.eval realVector sr (vr ∘ Nat.succ) (normalize r) :=
        (normalize_eval bridge_real Cr sr (vr ∘ Nat.succ) l).trans
          ((he sr (vr ∘ Nat.succ)).trans (normalize_eval bridge_real Cr sr (vr ∘ Nat.succ) r).symm)
      rw [hv,sub_self]
    obtain ⟨hl,hp⟩ := dual_laws B h₁ h₂ s (insertProbe v) markProbe
    have hz := scalar_transfer (fun i => TrivSqZeroExt.inl (s i)) hl hp d hd
    change dualEval A s (insertProbe v) markProbe (probeExpr (normalize l)) -
      dualEval A s (insertProbe v) markProbe (probeExpr (normalize r)) = 0 at hz
    have hh := congrArg TrivSqZeroExt.snd (sub_eq_zero.mp hz)
    rw [probe_dual B C,probe_dual B C] at hh
    change evalNormal A s v (normalize l) = evalNormal A s v (normalize r) at hh
    rw [normalize_eval B C,normalize_eval B C] at hh
    exact hh

end
end VectorIdentities

theorem OMA.solution : type_of% @OMA.S_mo_158452.main := by
  exact ⟨VectorIdentities.basis, VectorIdentities.basis_real,
    fun S V A h e he => VectorIdentities.basis_complete A h e he⟩

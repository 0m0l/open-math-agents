import OMAReductions.R_opg_three_4_flows_conjecture_R1_H2_R1
import Mathlib

open OMA.S_opg_three_4_flows_conjecture

namespace OMA.SmallThree4Flows

abbrev K4 := ZMod 2 × ZMod 2

lemma k4_add_self (x : K4) : x + x = 0 := by
  decide +revert

lemma k4_split : ∀ x : K4, x ≠ 0 → ∃ a b : K4, a ≠ 0 ∧ b ≠ 0 ∧ a + b = x := by
  decide

lemma k4_c4_fill : ∀ a b : K4, a ≠ 0 → b ≠ 0 →
    ∃ x y z : K4, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ a + x + y = 0 ∧ b + y + z = 0 := by
  decide

lemma k4_aut_trans {a b : K4} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ φ : K4 →+ K4, (∀ x, φ x = 0 ↔ x = 0) ∧ φ a = b := by
  let idH : K4 →+ K4 := AddMonoidHom.id K4
  let swH : K4 →+ K4 :=
    { toFun := fun p => (p.2, p.1)
      map_zero' := by decide
      map_add' := by decide }
  let sh1 : K4 →+ K4 :=
    { toFun := fun p => (p.1, p.1 + p.2)
      map_zero' := by decide
      map_add' := by decide }
  let sh2 : K4 →+ K4 :=
    { toFun := fun p => (p.1 + p.2, p.2)
      map_zero' := by decide
      map_add' := by decide }
  let sh3 : K4 →+ K4 :=
    { toFun := fun p => (p.1 + p.2, p.1)
      map_zero' := by decide
      map_add' := by decide }
  let sh4 : K4 →+ K4 :=
    { toFun := fun p => (p.2, p.1 + p.2)
      map_zero' := by decide
      map_add' := by decide }
  fin_cases a <;> fin_cases b
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨idH, by decide, by decide⟩
  · exact ⟨swH, by decide, by decide⟩
  · exact ⟨sh2, by decide, by decide⟩
  · contradiction
  · exact ⟨swH, by decide, by decide⟩
  · exact ⟨idH, by decide, by decide⟩
  · exact ⟨sh1, by decide, by decide⟩
  · contradiction
  · exact ⟨sh2, by decide, by decide⟩
  · exact ⟨sh1, by decide, by decide⟩
  · exact ⟨idH, by decide, by decide⟩

abbrev Three4Flows {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V) : Prop :=
  ∃ A : E → Fin 3, ∀ i : Fin 3, HasNZ4Flow ends {e | A e ≠ i}

lemma hasNZ4Flow_empty {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V) :
    HasNZ4Flow ends ∅ := by
  refine ⟨fun _ => 0, fun _ h => h.elim, fun v => ?_⟩
  simp

lemma hasNZ4Flow_of_isEmpty {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V)
    [IsEmpty E] : HasNZ4Flow ends Set.univ := by
  refine ⟨fun e => isEmptyElim e, fun e _ => isEmptyElim e, fun v => ?_⟩
  have h : Finset.univ.filter (fun e : E => v ∈ ends e) = ∅ := Finset.eq_empty_of_isEmpty _
  rw [h]; simp

lemma three4Flows_of_hasNZ4Flow {V E : Type} [Fintype E] [DecidableEq V] {ends : E → Sym2 V}
    (h : HasNZ4Flow ends Set.univ) : Three4Flows ends := by
  refine ⟨fun _ => 0, fun i => ?_⟩
  fin_cases i
  · convert hasNZ4Flow_empty ends using 1
    ext e; simp
  · convert h using 1
    ext e; simp
  · convert h using 1
    ext e; simp

lemma hasNZ4Flow_of_equiv {V E V' E' : Type} [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V']
    {ends : E → Sym2 V} {ends' : E' → Sym2 V'}
    (eV : V ≃ V') (eE : E ≃ E')
    (hmap : ∀ e, Sym2.map eV (ends e) = ends' (eE e))
    {F : Set E} {F' : Set E'} (hF : ∀ e, e ∈ F ↔ eE e ∈ F')
    (hflow : HasNZ4Flow ends' F') : HasNZ4Flow ends F := by
  classical
  rcases hflow with ⟨f', hnz', hsum'⟩
  refine ⟨fun e => f' (eE e), fun e he => hnz' (eE e) ((hF e).mp he), fun v => ?_⟩
  have hv := hsum' (eV v)
  have hbij :
      ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ ends e), (if e ∈ F then f' (eE e) else 0) =
      ∑ e' ∈ Finset.univ.filter (fun e' : E' => eV v ∈ ends' e'),
        (if e' ∈ F' then f' e' else 0) := by
    refine Finset.sum_nbij (fun e => eE e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [← hmap e]
      exact Sym2.mem_map.mpr ⟨v, he, rfl⟩
    · intro a _ b _ hab
      exact eE.injective hab
    · intro e' he'
      have he'' : eV v ∈ ends' e' := (Finset.mem_filter.mp he').2
      refine ⟨eE.symm e', ?_, eE.apply_symm_apply e'⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : eV v ∈ Sym2.map eV (ends (eE.symm e')) := by
        rw [hmap, eE.apply_symm_apply]; exact he''
      rcases Sym2.mem_map.mp h1 with ⟨u, hu, huv⟩
      have : u = v := eV.injective huv
      rwa [← this]
    · intro e _
      by_cases he : e ∈ F
      · simp [he, (hF e).mp he]
      · simp [he, mt (hF e).mpr he]
  rw [hbij, hv]

lemma three4Flows_of_equiv {V E V' E' : Type} [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V']
    {ends : E → Sym2 V} {ends' : E' → Sym2 V'}
    (eV : V ≃ V') (eE : E ≃ E')
    (hmap : ∀ e, Sym2.map eV (ends e) = ends' (eE e))
    (h : Three4Flows ends') : Three4Flows ends := by
  rcases h with ⟨A', hA'⟩
  refine ⟨fun e => A' (eE e), fun i => ?_⟩
  exact hasNZ4Flow_of_equiv eV eE hmap (fun _ => Iff.rfl) (hA' i)

/-! ### Explicit Petersen graph and its three 4-flows partition -/

def petersenEnds : Fin 15 → Sym2 (Fin 10)
  | 0 => s(0, 1)
  | 1 => s(0, 2)
  | 2 => s(0, 3)
  | 3 => s(1, 4)
  | 4 => s(1, 5)
  | 5 => s(2, 6)
  | 6 => s(2, 7)
  | 7 => s(3, 8)
  | 8 => s(3, 9)
  | 9 => s(4, 6)
  | 10 => s(4, 8)
  | 11 => s(5, 7)
  | 12 => s(5, 9)
  | 13 => s(6, 9)
  | 14 => s(7, 8)

def petersenA : Fin 15 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 2 | 4 => 0
  | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 1
  | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 2 | 14 => 0

def k4OfNat : Nat → K4
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)
  | _ => (0, 0)

def petersenF0 : Fin 15 → K4
  | 0 => k4OfNat 1 | 1 => k4OfNat 0 | 2 => k4OfNat 1 | 3 => k4OfNat 1 | 4 => k4OfNat 0
  | 5 => k4OfNat 0 | 6 => k4OfNat 0 | 7 => k4OfNat 0 | 8 => k4OfNat 1 | 9 => k4OfNat 1
  | 10 => k4OfNat 0 | 11 => k4OfNat 0 | 12 => k4OfNat 0 | 13 => k4OfNat 1 | 14 => k4OfNat 0

def petersenF1 : Fin 15 → K4
  | 0 => k4OfNat 0 | 1 => k4OfNat 1 | 2 => k4OfNat 1 | 3 => k4OfNat 2 | 4 => k4OfNat 2
  | 5 => k4OfNat 3 | 6 => k4OfNat 2 | 7 => k4OfNat 1 | 8 => k4OfNat 0 | 9 => k4OfNat 0
  | 10 => k4OfNat 2 | 11 => k4OfNat 1 | 12 => k4OfNat 3 | 13 => k4OfNat 3 | 14 => k4OfNat 3

def petersenF2 : Fin 15 → K4
  | 0 => k4OfNat 1 | 1 => k4OfNat 1 | 2 => k4OfNat 0 | 3 => k4OfNat 0 | 4 => k4OfNat 1
  | 5 => k4OfNat 2 | 6 => k4OfNat 3 | 7 => k4OfNat 3 | 8 => k4OfNat 3 | 9 => k4OfNat 2
  | 10 => k4OfNat 2 | 11 => k4OfNat 2 | 12 => k4OfNat 3 | 13 => k4OfNat 0 | 14 => k4OfNat 1

lemma petersen_three4flows : Three4Flows petersenEnds := by
  refine ⟨petersenA, fun i => ?_⟩
  fin_cases i
  · refine ⟨petersenF0, ?_, ?_⟩
    · intro e he
      have : ∀ e : Fin 15, petersenA e ≠ 0 → petersenF0 e ≠ 0 := by decide
      exact this e he
    · intro v
      have h : ∀ v : Fin 10,
          ∑ e ∈ Finset.univ.filter (fun e : Fin 15 => v ∈ petersenEnds e),
            (if petersenA e ≠ (0 : Fin 3) then petersenF0 e else 0) = 0 := by decide
      refine Eq.trans ?_ (h v)
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : petersenA e ≠ (0 : Fin 3) <;> simp [h1]
  · refine ⟨petersenF1, ?_, ?_⟩
    · intro e he
      have : ∀ e : Fin 15, petersenA e ≠ 1 → petersenF1 e ≠ 0 := by decide
      exact this e he
    · intro v
      have h : ∀ v : Fin 10,
          ∑ e ∈ Finset.univ.filter (fun e : Fin 15 => v ∈ petersenEnds e),
            (if petersenA e ≠ (1 : Fin 3) then petersenF1 e else 0) = 0 := by decide
      refine Eq.trans ?_ (h v)
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : petersenA e ≠ (1 : Fin 3) <;> simp [h1]
  · refine ⟨petersenF2, ?_, ?_⟩
    · intro e he
      have : ∀ e : Fin 15, petersenA e ≠ 2 → petersenF2 e ≠ 0 := by decide
      exact this e he
    · intro v
      have h : ∀ v : Fin 10,
          ∑ e ∈ Finset.univ.filter (fun e : Fin 15 => v ∈ petersenEnds e),
            (if petersenA e ≠ (2 : Fin 3) then petersenF2 e else 0) = 0 := by decide
      refine Eq.trans ?_ (h v)
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : petersenA e ≠ (2 : Fin 3) <;> simp [h1]

/-! ### Reachability and cut helpers -/

abbrev AdjAvoid {V E : Type} (ends : E → Sym2 V) (bad : E → Prop) (a b : V) : Prop :=
  ∃ e, ¬ bad e ∧ ends e = s(a, b)

lemma adjAvoid_symm {V E : Type} (ends : E → Sym2 V) (bad : E → Prop) {a b : V}
    (h : AdjAvoid ends bad a b) : AdjAvoid ends bad b a := by
  rcases h with ⟨e, hne, he⟩
  exact ⟨e, hne, he.trans Sym2.eq_swap⟩

lemma rtg_mono {α : Type} {R S : α → α → Prop} (hRS : ∀ {x y}, R x y → S x y) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (hRS hxy)

lemma rtg_symm {α : Type} {R : α → α → Prop} (hR : ∀ {x y}, R x y → R y x) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hR hstep) ih

lemma rtg_first_exit {α : Type} {R : α → α → Prop} {S : α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) (ha : S a) (hb : ¬ S b) :
    ∃ x y, S x ∧ ¬ S y ∧ R x y ∧
      Relation.ReflTransGen (fun u v => S u ∧ S v ∧ R u v) a x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hb ha).elim
  | @head a c hac hcb ih =>
    by_cases hc : S c
    · rcases ih hc with ⟨x, y, hx, hy, hxy, hpath⟩
      exact ⟨x, y, hx, hy, hxy, Relation.ReflTransGen.head ⟨ha, hc, hac⟩ hpath⟩
    · exact ⟨a, c, ha, hc, hac, .refl⟩

lemma rtg_inside_or_exit_enter {α : Type} {R : α → α → Prop} {S : α → Prop}
    (hR : ∀ {x y}, R x y → R y x) {a b : α} (h : Relation.ReflTransGen R a b)
    (ha : S a) (hb : S b) :
    Relation.ReflTransGen (fun u v => S u ∧ S v ∧ R u v) a b ∨
      ((∃ x₁ y₁, S x₁ ∧ ¬ S y₁ ∧ R x₁ y₁ ∧
          Relation.ReflTransGen (fun u v => S u ∧ S v ∧ R u v) a x₁) ∧
       (∃ x₂ y₂, S x₂ ∧ ¬ S y₂ ∧ R x₂ y₂ ∧
          Relation.ReflTransGen (fun u v => S u ∧ S v ∧ R u v) x₂ b)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl .refl
  | @head a c hac hcb ih =>
    by_cases hc : S c
    · rcases ih hc with h_in | ⟨⟨x₁, y₁, hx₁, hy₁, hxy₁, hp₁⟩, h₂⟩
      · exact Or.inl (Relation.ReflTransGen.head ⟨ha, hc, hac⟩ h_in)
      · exact Or.inr ⟨⟨x₁, y₁, hx₁, hy₁, hxy₁,
          Relation.ReflTransGen.head ⟨ha, hc, hac⟩ hp₁⟩, h₂⟩
    · refine Or.inr ⟨⟨a, c, ha, hc, hac, .refl⟩, ?_⟩
      have hbc : Relation.ReflTransGen R b c := rtg_symm hR hcb
      rcases rtg_first_exit hbc hb hc with ⟨x₂, y₂, hx₂, hy₂, hxy₂, hp₂⟩
      exact ⟨x₂, y₂, hx₂, hy₂, hxy₂,
        rtg_symm (fun ⟨hu, hv, huv⟩ => ⟨hv, hu, hR huv⟩) hp₂⟩

def incEdges {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => v ∈ ends e)

open Classical in
noncomputable def cutEdges {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V)
    (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (∃ u ∈ S, u ∈ ends e) ∧ (∃ v, v ∉ S ∧ v ∈ ends e))

lemma mem_cutEdges {V E : Type} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset V} {e : E} :
    e ∈ cutEdges ends S ↔ (∃ u ∈ S, u ∈ ends e) ∧ (∃ v, v ∉ S ∧ v ∈ ends e) := by
  classical
  simp [cutEdges]

lemma mem_cutEdges_iff_of_eq {V E : Type} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset V} {e : E} {a b : V} (he : ends e = s(a, b)) :
    e ∈ cutEdges ends S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  classical
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, he, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨u, huS, rfl | rfl⟩, ⟨v, hvS, rfl | rfl⟩⟩
    · exact (hvS huS).elim
    · exact Or.inl ⟨huS, hvS⟩
    · exact Or.inr ⟨huS, hvS⟩
    · exact (hvS huS).elim
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨⟨a, ha, Or.inl rfl⟩, ⟨b, hb, Or.inr rfl⟩⟩
    · exact ⟨⟨b, hb, Or.inr rfl⟩, ⟨a, ha, Or.inl rfl⟩⟩

lemma cutEdges_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (S : Finset V) :
    cutEdges ends (Finset.univ \ S) = cutEdges ends S := by
  classical
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  tauto

lemma bridge_gives_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hnot : ¬ Bridgeless ends) :
    ∃ (e : E) (S : Finset V), S.Nonempty ∧ (Finset.univ \ S).Nonempty ∧
      cutEdges ends S = {e} := by
  classical
  unfold Bridgeless at hnot
  push Not at hnot
  rcases hnot with ⟨e, u, v, he, hno⟩
  let S : Finset V := Finset.univ.filter (fun x => Relation.ReflTransGen (AdjAvoid ends (· = e)) u x)
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl⟩
  have hvS : v ∉ S := by
    intro h
    exact hno (Finset.mem_filter.mp h).2
  refine ⟨e, S, ⟨u, huS⟩, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩, ?_⟩
  ext e'
  simp only [Finset.mem_singleton]
  constructor
  · intro he'
    by_contra hne
    rcases (mem_cutEdges.mp he') with ⟨⟨a, haS, hae'⟩, ⟨b, hbS, hbe'⟩⟩
    have ha_reach : Relation.ReflTransGen (AdjAvoid ends (· = e)) u a :=
      (Finset.mem_filter.mp haS).2
    have hab : ends e' = s(a, b) := by
      generalize hEq : ends e' = p at hae' hbe'
      induction p using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hae' hbe'
        rcases hae' with rfl | rfl <;> rcases hbe' with rfl | rfl
        · exact (hbS haS).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hbS haS).elim
    have hb_reach : Relation.ReflTransGen (AdjAvoid ends (· = e)) u b :=
      ha_reach.tail ⟨e', hne, hab⟩
    exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_reach⟩)
  · rintro rfl
    exact (mem_cutEdges_iff_of_eq he).mpr (Or.inl ⟨huS, hvS⟩)

lemma bridgeless_cut_ne_one {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hbr : Bridgeless ends) (S : Finset V) :
    (cutEdges ends S).card ≠ 1 := by
  intro h1
  rcases Finset.card_eq_one.mp h1 with ⟨e, he_eq⟩
  have he_mem : e ∈ cutEdges ends S := by rw [he_eq]; simp
  rcases (mem_cutEdges.mp he_mem) with ⟨⟨u, huS, hue⟩, ⟨v, hvS, hve⟩⟩
  have he : ends e = s(u, v) := by
    generalize hEq : ends e = p at hue hve
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hue hve
      rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
      · exact (hvS huS).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hvS huS).elim
  have hpath := hbr e u v he
  rcases rtg_first_exit (S := fun x => x ∈ S) hpath huS hvS with ⟨x, y, hxS, hyS, ⟨e', hne', he'⟩, _⟩
  have he'_cut : e' ∈ cutEdges ends S := (mem_cutEdges_iff_of_eq he').mpr (Or.inl ⟨hxS, hyS⟩)
  rw [he_eq, Finset.mem_singleton] at he'_cut
  exact hne' he'_cut

lemma deg_ne_one_of_bridgeless {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends) (v : V) :
    (incEdges ends v).card ≠ 1 := by
  have hcut : cutEdges ends {v} = incEdges ends v := by
    ext e
    generalize hEq : ends e = p
    have hnd := hloop e
    rw [hEq] at hnd
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      rw [mem_cutEdges_iff_of_eq hEq]
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, hEq, Sym2.mem_iff,
        Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hab.symm⟩
        · exact Or.inr ⟨rfl, hab⟩
  rw [← hcut]
  exact bridgeless_cut_ne_one hbr {v}

/-! ### Subgraph restriction helper -/

open Classical in
noncomputable def restrictEnds {V E : Type} {P : V → Prop} (v0 : {v : V // P v})
    (ends : E → Sym2 V) (e : {e : E // ∀ w ∈ ends e, P w}) : Sym2 {v : V // P v} :=
  Sym2.map (fun v => if h : P v then ⟨v, h⟩ else v0) (ends e.1)

lemma restrictEnds_map {V E : Type} {P : V → Prop} (v0 : {v : V // P v})
    (ends : E → Sym2 V) (e : {e : E // ∀ w ∈ ends e, P w}) :
    Sym2.map Subtype.val (restrictEnds v0 ends e) = ends e.1 := by
  classical
  have h2 := e.2
  simp only [restrictEnds, Sym2.map_map]
  generalize hEq : ends e.1 = p at h2
  induction p using Sym2.ind with
  | _ a b =>
    have ha : P a := h2 a (by simp)
    have hb : P b := h2 b (by simp)
    simp [ha, hb]

lemma mem_restrictEnds {V E : Type} {P : V → Prop} (v0 : {v : V // P v})
    (ends : E → Sym2 V) (e : {e : E // ∀ w ∈ ends e, P w}) (v : {v : V // P v}) :
    v ∈ restrictEnds v0 ends e ↔ v.1 ∈ ends e.1 := by
  rw [← restrictEnds_map v0 ends e, Sym2.mem_map]
  constructor
  · intro hv; exact ⟨v, hv, rfl⟩
  · rintro ⟨u, hu, huv⟩; exact (Subtype.ext huv) ▸ hu

lemma restrictEnds_eq_iff {V E : Type} {P : V → Prop} (v0 : {v : V // P v})
    (ends : E → Sym2 V) (e : {e : E // ∀ w ∈ ends e, P w}) (u v : {v : V // P v}) :
    restrictEnds v0 ends e = s(u, v) ↔ ends e.1 = s(u.1, v.1) := by
  constructor
  · intro h; rw [← restrictEnds_map v0 ends e, h]; rfl
  · intro h
    apply Sym2.map.injective Subtype.val_injective
    rw [restrictEnds_map v0 ends e, h]; rfl

lemma not_isDiag_restrictEnds {V E : Type} {P : V → Prop} (v0 : {v : V // P v})
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (e : {e : E // ∀ w ∈ ends e, P w}) :
    ¬ (restrictEnds v0 ends e).IsDiag := by
  intro hd
  apply hloop e.1
  rw [← restrictEnds_map v0 ends e]
  exact Sym2.IsDiag.map (f := Subtype.val) hd

lemma card_subtype_lt_of_witness {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (a : α) (ha : ¬ P a) : Fintype.card {x : α // P x} < Fintype.card α := by
  rw [Fintype.card_subtype]
  calc (Finset.univ.filter P).card
      < Finset.univ.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h => ha (Finset.mem_filter.mp (h ▸ Finset.mem_univ a)).2⟩)
    _ = Fintype.card α := Finset.card_univ

/-! ### Reduction 1: Disconnected graphs -/

lemma reduce_disconnected {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (S : Finset V) (hS : S.Nonempty) (hSc : (Finset.univ \ S).Nonempty)
    (hcut : cutEdges ends S = ∅)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 9 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' → HasNZ4Flow ends' Set.univ)
    (hV10 : Fintype.card V ≤ 10) :
    HasNZ4Flow ends Set.univ := by
  classical
  have hno_cross : ∀ e u v, ends e = s(u, v) → (u ∈ S ↔ v ∈ S) := by
    intro e u v he
    by_contra hiff
    have hmem : e ∈ cutEdges ends S := by rw [mem_cutEdges_iff_of_eq he]; tauto
    rw [hcut] at hmem
    exact Finset.notMem_empty e hmem
  have hside : ∀ e : E, (∀ w ∈ ends e, w ∈ S) ∨ (∀ w ∈ ends e, w ∉ S) := by
    intro e
    generalize hEq : ends e = p
    induction p using Sym2.ind with
    | _ a b =>
      have hab := hno_cross e a b hEq
      by_cases ha : a ∈ S
      · left; intro w hw; simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact ha; exact hab.mp ha
      · right; intro w hw; simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact ha; exact mt hab.mpr ha
  rcases hS with ⟨w1, hw1⟩
  rcases hSc with ⟨w2, hw2⟩
  have hw2' : w2 ∉ S := (Finset.mem_sdiff.mp hw2).2
  let V1 := {v : V // v ∈ S}
  let E1 := {e : E // ∀ w ∈ ends e, w ∈ S}
  let V2 := {v : V // v ∉ S}
  let E2 := {e : E // ∀ w ∈ ends e, w ∉ S}
  let ends1 : E1 → Sym2 V1 := restrictEnds ⟨w1, hw1⟩ ends
  let ends2 : E2 → Sym2 V2 := restrictEnds ⟨w2, hw2'⟩ ends
  have hloop1 : ∀ e : E1, ¬ (ends1 e).IsDiag := not_isDiag_restrictEnds _ ends hloop
  have hloop2 : ∀ e : E2, ¬ (ends2 e).IsDiag := not_isDiag_restrictEnds _ ends hloop
  have hbr1 : Bridgeless ends1 := by
    intro e u v he
    have he0 : ends e.1 = s(u.1, v.1) := (restrictEnds_eq_iff _ _ _ _ _).mp he
    have hpath := hbr e.1 u.1 v.1 he0
    have hrec : ∀ a b : V, Relation.ReflTransGen (AdjAvoid ends (· = e.1)) a b →
        ∀ (ha : a ∈ S) (hb : b ∈ S),
          Relation.ReflTransGen (AdjAvoid ends1 (· = e)) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hp
      induction hp with
      | refl => intro ha hb; exact .refl
      | @tail x y _ hxy ihp =>
        intro ha hy
        rcases hxy with ⟨e', hne', he'⟩
        have hx : x ∈ S := (hno_cross e' x y he').mpr hy
        refine (ihp ha hx).tail ⟨⟨e', ?_⟩, ?_, (restrictEnds_eq_iff _ _ _ _ _).mpr he'⟩
        · intro w hw; rw [he', Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hx; exact hy
        · intro heq; exact hne' (congrArg Subtype.val heq)
    exact hrec u.1 v.1 hpath u.2 v.2
  have hbr2 : Bridgeless ends2 := by
    intro e u v he
    have he0 : ends e.1 = s(u.1, v.1) := (restrictEnds_eq_iff _ _ _ _ _).mp he
    have hpath := hbr e.1 u.1 v.1 he0
    have hrec : ∀ a b : V, Relation.ReflTransGen (AdjAvoid ends (· = e.1)) a b →
        ∀ (ha : a ∉ S) (hb : b ∉ S),
          Relation.ReflTransGen (AdjAvoid ends2 (· = e)) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hp
      induction hp with
      | refl => intro ha hb; exact .refl
      | @tail x y _ hxy ihp =>
        intro ha hy
        rcases hxy with ⟨e', hne', he'⟩
        have hx : x ∉ S := mt (hno_cross e' x y he').mp hy
        refine (ihp ha hx).tail ⟨⟨e', ?_⟩, ?_, (restrictEnds_eq_iff _ _ _ _ _).mpr he'⟩
        · intro w hw; rw [he', Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hx; exact hy
        · intro heq; exact hne' (congrArg Subtype.val heq)
    exact hrec u.1 v.1 hpath u.2 v.2
  have hV1_lt : Fintype.card V1 < Fintype.card V := by
    convert card_subtype_lt_of_witness (· ∈ S) w2 hw2'
  have hV2_lt : Fintype.card V2 < Fintype.card V :=
    card_subtype_lt_of_witness (· ∉ S) w1 (not_not.mpr hw1)
  have hE1_le : Fintype.card E1 ≤ Fintype.card E := Fintype.card_subtype_le _
  have hE2_le : Fintype.card E2 ≤ Fintype.card E := Fintype.card_subtype_le _
  obtain ⟨f1, hnz1, hsum1⟩ := ih V1 E1 ends1 (by omega) (by omega) hloop1 hbr1
  obtain ⟨f2, hnz2, hsum2⟩ := ih V2 E2 ends2 (by omega) (by omega) hloop2 hbr2
  refine ⟨fun e => if h : ∀ w ∈ ends e, w ∈ S then f1 ⟨e, h⟩
      else f2 ⟨e, (hside e).resolve_left h⟩, ?_, ?_⟩
  · intro e _
    by_cases h : ∀ w ∈ ends e, w ∈ S
    · simp only [dif_pos h]; exact hnz1 ⟨e, h⟩ trivial
    · simp only [dif_neg h]; exact hnz2 ⟨e, (hside e).resolve_left h⟩ trivial
  · intro v
    by_cases hv : v ∈ S
    · have h1 := hsum1 ⟨v, hv⟩
      rw [← h1]
      refine Finset.sum_bij (fun e he => ⟨e, (hside e).resolve_right (fun h => h v (Finset.mem_filter.mp he).2 hv)⟩)
        ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_restrictEnds _ _ _ ⟨v, hv⟩).mpr (Finset.mem_filter.mp he).2⟩
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro e1 he1
        have hve1 : v ∈ ends e1.1 := (mem_restrictEnds _ _ e1 ⟨v, hv⟩).mp (Finset.mem_filter.mp he1).2
        exact ⟨e1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve1⟩, Subtype.ext rfl⟩
      · intro e he
        have hS_e : ∀ w ∈ ends e, w ∈ S := (hside e).resolve_right (fun h => h v (Finset.mem_filter.mp he).2 hv)
        simp only [Set.mem_univ, ↓reduceIte, dif_pos hS_e]
    · have h2 := hsum2 ⟨v, hv⟩
      rw [← h2]
      refine Finset.sum_bij (fun e he => ⟨e, (hside e).resolve_left (fun h => hv (h v (Finset.mem_filter.mp he).2))⟩)
        ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_restrictEnds _ _ _ ⟨v, hv⟩).mpr (Finset.mem_filter.mp he).2⟩
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro e2 he2
        have hve2 : v ∈ ends e2.1 := (mem_restrictEnds _ _ e2 ⟨v, hv⟩).mp (Finset.mem_filter.mp he2).2
        exact ⟨e2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve2⟩, Subtype.ext rfl⟩
      · intro e he
        have hnotS : ¬ ∀ w ∈ ends e, w ∈ S := fun h => hv (h v (Finset.mem_filter.mp he).2)
        simp only [Set.mem_univ, ↓reduceIte, dif_neg hnotS]

/-! ### Reduction 2: Cut-vertex decomposition -/

lemma reduce_cut_vertex {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (v0 : V) (S : Finset V) (hv0 : v0 ∉ S) (hS : S.Nonempty)
    (hT : ((Finset.univ.erase v0) \ S).Nonempty)
    (hsep : ∀ e a b, ends e = s(a, b) → a ∈ S → b ∈ S ∨ b = v0)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 9 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' → HasNZ4Flow ends' Set.univ)
    (hV10 : Fintype.card V ≤ 10) :
    HasNZ4Flow ends Set.univ := by
  classical
  let V1 := {v : V // v ∈ S ∨ v = v0}
  let V2 := {v : V // v ∉ S}
  have hpart_e : ∀ e : E, (∀ w ∈ ends e, w ∈ S ∨ w = v0) ∨ (∀ w ∈ ends e, w ∉ S) := by
    intro e
    generalize hEq : ends e = p
    induction p using Sym2.ind with
    | _ a b =>
      by_cases ha : a ∈ S
      · left; intro w hw; simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | hwb
        · exact Or.inl ha
        · rw [hwb]; exact hsep e a b hEq ha
      · by_cases hb : b ∈ S
        · left; intro w hw; simp only [Sym2.mem_iff] at hw
          rcases hw with hwa | rfl
          · rw [hwa]; exact hsep e b a (hEq.trans Sym2.eq_swap) hb
          · exact Or.inl hb
        · right; intro w hw; simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl; exact ha; exact hb
  have hdisj_e : ∀ e : E, ¬ ((∀ w ∈ ends e, w ∈ S ∨ w = v0) ∧ (∀ w ∈ ends e, w ∉ S)) := by
    intro e ⟨h1, h2⟩
    have hnd := hloop e
    generalize hEq : ends e = p at h1 h2 hnd
    induction p using Sym2.ind with
    | _ x y =>
      have hab : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
      have ha : x = v0 := (h1 x (by simp)).resolve_left (h2 x (by simp))
      have hb : y = v0 := (h1 y (by simp)).resolve_left (h2 y (by simp))
      exact hab (ha.trans hb.symm)
  let E1 := {e : E // ∀ w ∈ ends e, w ∈ S ∨ w = v0}
  let E2 := {e : E // ∀ w ∈ ends e, w ∉ S}
  let ends1 : E1 → Sym2 V1 := restrictEnds ⟨v0, Or.inr rfl⟩ ends
  let ends2 : E2 → Sym2 V2 := restrictEnds ⟨v0, hv0⟩ ends
  have hloop1 : ∀ e : E1, ¬ (ends1 e).IsDiag := not_isDiag_restrictEnds _ ends hloop
  have hloop2 : ∀ e : E2, ¬ (ends2 e).IsDiag := not_isDiag_restrictEnds _ ends hloop
  have hbr1 : Bridgeless ends1 := by
    intro e u v he
    have he0 : ends e.1 = s(u.1, v.1) := (restrictEnds_eq_iff _ _ _ _ _).mp he
    have hpath := hbr e.1 u.1 v.1 he0
    have hlift : ∀ {a b : V} (ha : a ∈ S ∨ a = v0) (hb : b ∈ S ∨ b = v0),
        Relation.ReflTransGen (fun x y => (x ∈ S ∨ x = v0) ∧ (y ∈ S ∨ y = v0) ∧
          AdjAvoid ends (· = e.1) x y) a b →
        Relation.ReflTransGen (AdjAvoid ends1 (· = e)) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb hp
      induction hp with
      | refl => exact .refl
      | @tail x y _ hxy ihp =>
        rcases hxy with ⟨hx, hy, e', hne', he'⟩
        refine (ihp hx).tail ⟨⟨e', ?_⟩, ?_, (restrictEnds_eq_iff _ _ _ _ _).mpr he'⟩
        · intro w hw; rw [he', Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hx; exact hy
        · intro heq; exact hne' (congrArg Subtype.val heq)
    rcases rtg_inside_or_exit_enter (S := fun x => x ∈ S ∨ x = v0)
        (fun h => adjAvoid_symm ends (· = e.1) h) hpath u.2 v.2 with
      h_in | ⟨⟨x1, y1, hx1, hy1, ⟨e', _, he'⟩, hp1⟩, ⟨x2, y2, hx2, hy2, ⟨e'', _, he''⟩, hp2⟩⟩
    · exact hlift u.2 v.2 h_in
    · have hx1_eq : x1 = v0 := by
        rcases hx1 with hx1S | rfl
        · exact (hy1 (hsep e' x1 y1 he' hx1S)).elim
        · rfl
      have hx2_eq : x2 = v0 := by
        rcases hx2 with hx2S | rfl
        · exact (hy2 (hsep e'' x2 y2 he'' hx2S)).elim
        · rfl
      subst hx1_eq; subst hx2_eq
      exact (hlift u.2 (Or.inr rfl) hp1).trans (hlift (Or.inr rfl) v.2 hp2)
  have hbr2 : Bridgeless ends2 := by
    intro e u v he
    have he0 : ends e.1 = s(u.1, v.1) := (restrictEnds_eq_iff _ _ _ _ _).mp he
    have hpath := hbr e.1 u.1 v.1 he0
    have hlift : ∀ {a b : V} (ha : a ∉ S) (hb : b ∉ S),
        Relation.ReflTransGen (fun x y => x ∉ S ∧ y ∉ S ∧
          AdjAvoid ends (· = e.1) x y) a b →
        Relation.ReflTransGen (AdjAvoid ends2 (· = e)) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb hp
      induction hp with
      | refl => exact .refl
      | @tail x y _ hxy ihp =>
        rcases hxy with ⟨hx, hy, e', hne', he'⟩
        refine (ihp hx).tail ⟨⟨e', ?_⟩, ?_, (restrictEnds_eq_iff _ _ _ _ _).mpr he'⟩
        · intro w hw; rw [he', Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hx; exact hy
        · intro heq; exact hne' (congrArg Subtype.val heq)
    rcases rtg_inside_or_exit_enter (S := fun x => x ∉ S)
        (fun h => adjAvoid_symm ends (· = e.1) h) hpath u.2 v.2 with
      h_in | ⟨⟨x1, y1, hx1, hy1, ⟨e', _, he'⟩, hp1⟩, ⟨x2, y2, hx2, hy2, ⟨e'', _, he''⟩, hp2⟩⟩
    · exact hlift u.2 v.2 h_in
    · have hy1S : y1 ∈ S := not_not.mp hy1
      have hy2S : y2 ∈ S := not_not.mp hy2
      have hx1_eq : x1 = v0 := (hsep e' y1 x1 (he'.trans Sym2.eq_swap) hy1S).resolve_left hx1
      have hx2_eq : x2 = v0 := (hsep e'' y2 x2 (he''.trans Sym2.eq_swap) hy2S).resolve_left hx2
      subst hx1_eq; subst hx2_eq
      exact (hlift u.2 hv0 hp1).trans (hlift hv0 v.2 hp2)
  have hV1_lt : Fintype.card V1 < Fintype.card V := by
    rcases hT with ⟨w, hw⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hwS⟩
    have hw_ne : w ≠ v0 := (Finset.mem_erase.mp hw_er).1
    exact card_subtype_lt_of_witness (fun x => x ∈ S ∨ x = v0) w (by tauto)
  have hV2_lt : Fintype.card V2 < Fintype.card V := by
    rcases hS with ⟨w, hw⟩
    exact card_subtype_lt_of_witness (· ∉ S) w (not_not.mpr hw)
  have hE1_le : Fintype.card E1 ≤ Fintype.card E := Fintype.card_subtype_le _
  have hE2_le : Fintype.card E2 ≤ Fintype.card E := Fintype.card_subtype_le _
  obtain ⟨f1, hnz1, hsum1⟩ := ih V1 E1 ends1 (by omega) (by omega) hloop1 hbr1
  obtain ⟨f2, hnz2, hsum2⟩ := ih V2 E2 ends2 (by omega) (by omega) hloop2 hbr2
  let f : E → K4 := fun e =>
    if h : ∀ w ∈ ends e, w ∈ S ∨ w = v0 then f1 ⟨e, h⟩
    else f2 ⟨e, (hpart_e e).resolve_left h⟩
  refine ⟨f, ?_, ?_⟩
  · intro e _
    by_cases h : ∀ w ∈ ends e, w ∈ S ∨ w = v0
    · simp only [f, dif_pos h]; exact hnz1 ⟨e, h⟩ trivial
    · simp only [f, dif_neg h]; exact hnz2 ⟨e, (hpart_e e).resolve_left h⟩ trivial
  · intro v
    have hsum_part1 : ∀ (hv : v ∈ S ∨ v = v0),
        ∑ e ∈ (incEdges ends v).filter (fun e => ∀ w ∈ ends e, w ∈ S ∨ w = v0), f e = 0 := by
      intro hv
      rw [← hsum1 ⟨v, hv⟩]
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro e he
        have hve : v ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_restrictEnds _ _ _ ⟨v, hv⟩).mpr hve⟩
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro e1 he1
        have hve : v ∈ ends e1.1 := (mem_restrictEnds _ _ e1 ⟨v, hv⟩).mp (Finset.mem_filter.mp he1).2
        exact ⟨e1.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, e1.2⟩,
          Subtype.ext rfl⟩
      · intro e he
        have h1 : ∀ w ∈ ends e, w ∈ S ∨ w = v0 := (Finset.mem_filter.mp he).2
        simp only [f, dif_pos h1, Set.mem_univ, ↓reduceIte]
    have hsum_part2 : ∀ (hv : v ∉ S),
        ∑ e ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ S ∨ w = v0), f e = 0 := by
      intro hv
      rw [← hsum2 ⟨v, hv⟩]
      refine Finset.sum_bij (fun e he => ⟨e, (hpart_e e).resolve_left (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro e he
        have hve : v ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_restrictEnds _ _ _ ⟨v, hv⟩).mpr hve⟩
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro e2 he2
        have hve : v ∈ ends e2.1 := (mem_restrictEnds _ _ e2 ⟨v, hv⟩).mp (Finset.mem_filter.mp he2).2
        have hnot1 : ¬ ∀ w ∈ ends e2.1, w ∈ S ∨ w = v0 := fun h1 => hdisj_e e2.1 ⟨h1, e2.2⟩
        exact ⟨e2.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, hnot1⟩,
          Subtype.ext rfl⟩
      · intro e he
        have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S ∨ w = v0 := (Finset.mem_filter.mp he).2
        simp only [f, dif_neg hnot1, Set.mem_univ, ↓reduceIte]
    simp only [Set.mem_univ, ↓reduceIte]
    change ∑ e ∈ incEdges ends v, f e = 0
    rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends v)
      (fun e => ∀ w ∈ ends e, w ∈ S ∨ w = v0) f]
    by_cases hvS : v ∈ S
    · rw [hsum_part1 (Or.inl hvS), zero_add]
      refine Finset.sum_eq_zero fun e he => ?_
      have hve : v ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S ∨ w = v0 := (Finset.mem_filter.mp he).2
      exact ((hpart_e e).resolve_left hnot1 v hve hvS).elim
    · by_cases hvv0 : v = v0
      · rw [hsum_part1 (Or.inr hvv0), hsum_part2 hvS, add_zero]
      · rw [hsum_part2 hvS, add_zero]
        refine Finset.sum_eq_zero fun e he => ?_
        have hve : v ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have h1 : ∀ w ∈ ends e, w ∈ S ∨ w = v0 := (Finset.mem_filter.mp he).2
        rcases h1 v hve with h | h
        · exact (hvS h).elim
        · exact (hvv0 h).elim

/-! ### Reduction 3: Parallel edges -/

lemma lift_parallel_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {e1 e2 : E} (hne : e1 ≠ e2) (hpar : ends e1 = ends e2)
    {F : Set E} (hF : e1 ∈ F ↔ e2 ∈ F)
    (hflow : HasNZ4Flow (fun e : {e : E // e ≠ e1} => ends e.1)
      {e : {e : E // e ≠ e1} | e.1 ∈ F}) :
    HasNZ4Flow ends F := by
  classical
  rcases hflow with ⟨f', hnz', hsum'⟩
  by_cases he2F : e2 ∈ F
  · have hne2 : e2 ≠ e1 := hne.symm
    have hx : f' ⟨e2, hne2⟩ ≠ 0 := hnz' ⟨e2, hne2⟩ he2F
    rcases k4_split (f' ⟨e2, hne2⟩) hx with ⟨a, b, ha, hb, hab⟩
    let f : E → K4 := fun e =>
      if h1 : e = e1 then a
      else if e = e2 then b
      else f' ⟨e, h1⟩
    refine ⟨f, ?_, ?_⟩
    · intro e he
      by_cases h1 : e = e1
      · simp [f, h1, ha]
      · by_cases h2 : e = e2
        · subst h2; simp [f, hne.symm, hb]
        · simp only [f, dif_neg h1, if_neg h2]
          exact hnz' ⟨e, h1⟩ he
    · intro v
      have hv := hsum' v
      let g : E → K4 := fun e => if e ∈ F then f e else 0
      have hrest :
          ∑ e ∈ (incEdges ends v).filter (fun e => e ≠ e1),
            (if e = e2 then f' ⟨e2, hne2⟩ else g e) = 0 := by
        rw [← hv]
        refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
        · intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
        · intro x _ y _ hxy; exact congrArg Subtype.val hxy
        · intro e' he'
          exact ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp he').2⟩, e'.2⟩, Subtype.ext rfl⟩
        · intro e he
          have h1 : e ≠ e1 := (Finset.mem_filter.mp he).2
          by_cases h2 : e = e2
          · subst h2; simp [he2F]
          · simp [g, f, h1, h2]
      change ∑ e ∈ incEdges ends v, g e = 0
      by_cases hv2 : v ∈ ends e2
      · have hv1 : v ∈ ends e1 := hpar ▸ hv2
        have hmem1 : e1 ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
        have hmem2 : e2 ∈ (incEdges ends v).filter (fun e => e ≠ e1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, hne2⟩
        have hsplit1 : ∑ e ∈ incEdges ends v, g e =
            g e1 + ∑ e ∈ (incEdges ends v).filter (fun e => e ≠ e1), g e := by
          rw [← Finset.add_sum_erase _ _ hmem1]
          refine congrArg (g e1 + ·) (Finset.sum_congr ?_ fun _ _ => rfl)
          ext e; simp [Finset.mem_erase, and_comm]
        rw [hsplit1, ← Finset.add_sum_erase _ _ hmem2]
        rw [← Finset.add_sum_erase _ _ hmem2] at hrest
        have heq_rest :
            ∑ x ∈ ((incEdges ends v).filter (fun e => e ≠ e1)).erase e2, g x =
            ∑ x ∈ ((incEdges ends v).filter (fun e => e ≠ e1)).erase e2,
              (if x = e2 then f' ⟨e2, hne2⟩ else g x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [(Finset.mem_erase.mp hx).1]
        rw [heq_rest, ← add_assoc]
        have hge1 : g e1 = a := by simp [g, f, hF.mpr he2F]
        have hge2 : g e2 = b := by simp [g, f, he2F, hne2]
        rw [hge1, hge2, hab]
        simpa using hrest
      · have hv1 : v ∉ ends e1 := hpar ▸ hv2
        have hfilt : (incEdges ends v).filter (fun e => e ≠ e1) = incEdges ends v := by
          ext e; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro he h1; subst h1; exact hv1 (Finset.mem_filter.mp he).2
        rw [← hfilt, ← hrest]
        refine Finset.sum_congr rfl fun e he => ?_
        have h2 : e ≠ e2 := fun h2 => hv2 (h2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
        simp [h2]
  · have he1F : e1 ∉ F := mt hF.mp he2F
    let f : E → K4 := fun e => if h1 : e = e1 then 0 else f' ⟨e, h1⟩
    refine ⟨f, ?_, ?_⟩
    · intro e he
      have h1 : e ≠ e1 := fun h => he1F (h ▸ he)
      simp only [f, dif_neg h1]
      exact hnz' ⟨e, h1⟩ he
    · intro v
      have hv := hsum' v
      have hdrop :
          ∑ e ∈ incEdges ends v, (if e ∈ F then f e else 0) =
          ∑ e ∈ (incEdges ends v).filter (fun e => e ≠ e1), (if e ∈ F then f e else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends v) (fun e => e ≠ e1)]
        have h0 : ∑ e ∈ (incEdges ends v).filter (fun e => ¬ e ≠ e1),
            (if e ∈ F then f e else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have h1 : e = e1 := not_not.mp (Finset.mem_filter.mp he).2
          subst h1; simp [he1F]
        rw [h0, add_zero]
      change ∑ e ∈ incEdges ends v, (if e ∈ F then f e else 0) = 0
      rw [hdrop]
      refine Eq.trans ?_ hv
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
      · intro x _ y _ hxy; exact congrArg Subtype.val hxy
      · intro e' he'
        exact ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp he').2⟩, e'.2⟩, Subtype.ext rfl⟩
      · intro e he
        have h1 : e ≠ e1 := (Finset.mem_filter.mp he).2
        simp [f, h1]

lemma reduce_parallel {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    {e1 e2 : E} (hne : e1 ≠ e2) (hpar : ends e1 = ends e2)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 10 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' →
      (Fintype.card V' ≤ 9 → HasNZ4Flow ends' Set.univ) ∧ Three4Flows ends')
    (hV10 : Fintype.card V ≤ 10) :
    (Fintype.card V ≤ 9 → HasNZ4Flow ends Set.univ) ∧ Three4Flows ends := by
  classical
  let E' := {e : E // e ≠ e1}
  let ends' : E' → Sym2 V := fun e => ends e.1
  have hloop' : ∀ e : E', ¬ (ends' e).IsDiag := fun e => hloop e.1
  by_cases hbr' : Bridgeless ends'
  · have hE'_lt : Fintype.card E' < Fintype.card E :=
      card_subtype_lt_of_witness (fun e : E => e ≠ e1) e1 (not_not.mpr rfl)
    obtain ⟨hflow9, h3⟩ := ih V E' ends' (by omega) hV10 hloop' hbr'
    constructor
    · intro hV9
      have hf' := hflow9 hV9
      have hF' : {e : E' | e.1 ∈ (Set.univ : Set E)} = Set.univ := by ext; simp
      rw [← hF'] at hf'
      exact lift_parallel_flow hne hpar Iff.rfl hf'
    · rcases h3 with ⟨A', hA'⟩
      let A : E → Fin 3 := fun e => if h : e = e1 then A' ⟨e2, hne.symm⟩ else A' ⟨e, h⟩
      refine ⟨A, fun i => ?_⟩
      have hFi : e1 ∈ {e | A e ≠ i} ↔ e2 ∈ {e | A e ≠ i} := by
        simp [A, hne.symm]
      have hFi' : {e : E' | e.1 ∈ {e | A e ≠ i}} = {e : E' | A' e ≠ i} := by
        ext e; simp [A, e.2]
      have hf' := hA' i
      rw [← hFi'] at hf'
      exact lift_parallel_flow hne hpar hFi hf'
  · have hnd := hloop e1
    generalize hEq : ends e1 = p at hpar hnd
    induction p using Sym2.ind with
    | _ u v =>
      have he2_eq : ends e2 = s(u, v) := hpar.symm
      have hno_uv : ¬ Relation.ReflTransGen (AdjAvoid ends (fun e => e = e1 ∨ e = e2)) u v := by
        intro hconn
        apply hbr'
        intro e a b he
        by_cases he2 : e.1 = e2
        · have he_val : ends e.1 = s(a, b) := he
          have hab : s(a, b) = s(u, v) := by rw [← he_val, he2, he2_eq]
          have hlift : ∀ {x y : V},
              Relation.ReflTransGen (AdjAvoid ends (fun e => e = e1 ∨ e = e2)) x y →
              Relation.ReflTransGen (AdjAvoid ends' (· = e)) x y := by
            intro x y hp
            induction hp with
            | refl => exact .refl
            | @tail p q _ hpq ihp =>
              rcases hpq with ⟨e0, hne0, he0⟩
              push Not at hne0
              refine ihp.tail ⟨⟨e0, hne0.1⟩, ?_, he0⟩
              intro heq; exact hne0.2 ((congrArg Subtype.val heq).trans he2)
          rw [Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlift hconn
          · exact hlift (rtg_symm (fun h => adjAvoid_symm ends _ h) hconn)
        · have hpath := hbr e.1 a b he
          clear he
          induction hpath with
          | refl => exact .refl
          | @tail x y _ hxy ihp =>
            rcases hxy with ⟨e0, hne0, he0⟩
            by_cases h1 : e0 = e1
            · subst h1
              refine ihp.tail ⟨⟨e2, hne.symm⟩, ?_, he2_eq.trans (hEq.symm.trans he0)⟩
              intro heq; exact he2 (congrArg Subtype.val heq).symm
            · refine ihp.tail ⟨⟨e0, h1⟩, ?_, he0⟩
              intro heq; exact hne0 (congrArg Subtype.val heq)
      let S : Finset V := Finset.univ.filter
        (fun x => Relation.ReflTransGen (AdjAvoid ends (fun e => e = e1 ∨ e = e2)) u x)
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
      have hvS : v ∉ S := fun h => hno_uv (Finset.mem_filter.mp h).2
      have hcut_sub : ∀ e : E, e ∈ cutEdges ends S → e = e1 ∨ e = e2 := by
        intro e he
        by_contra hne12
        rcases mem_cutEdges.mp he with ⟨⟨a, haS, hae⟩, ⟨b, hbS, hbe⟩⟩
        have hab : ends e = s(a, b) := by
          generalize hE0 : ends e = q at hae hbe
          induction q using Sym2.ind with
          | _ x y =>
            simp only [Sym2.mem_iff] at hae hbe
            rcases hae with rfl | rfl <;> rcases hbe with rfl | rfl
            · exact (hbS haS).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hbS haS).elim
        have ha_r : Relation.ReflTransGen (AdjAvoid ends (fun e => e = e1 ∨ e = e2)) u a :=
          (Finset.mem_filter.mp haS).2
        have hb_r := ha_r.tail ⟨e, hne12, hab⟩
        exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_r⟩)
      have hpart_e : ∀ e : E, e ≠ e1 → e ≠ e2 →
          (∀ w ∈ ends e, w ∈ S) ∨ (∀ w ∈ ends e, w ∉ S) := by
        intro e h1 h2
        generalize hE0 : ends e = q
        induction q using Sym2.ind with
        | _ a b =>
          have hnc : e ∉ cutEdges ends S := fun hc => by
            rcases hcut_sub e hc with rfl | rfl; exact h1 rfl; exact h2 rfl
          rw [mem_cutEdges_iff_of_eq hE0] at hnc
          by_cases ha : a ∈ S
          · left; intro w hw; simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl; exact ha; by_contra hb; exact hnc (Or.inl ⟨ha, hb⟩)
          · right; intro w hw; simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl; exact ha; by_contra hb; exact hnc (Or.inr ⟨hb, ha⟩)
      let V1 := {x : V // x ∈ S}
      let V2 := {x : V // x ∉ S}
      let E1 := {e : E // ∀ w ∈ ends e, w ∈ S}
      let E2 := {e : E // ∀ w ∈ ends e, w ∉ S}
      let ends1 : E1 → Sym2 V1 := restrictEnds ⟨u, huS⟩ ends
      let ends2 : E2 → Sym2 V2 := restrictEnds ⟨v, hvS⟩ ends
      have hloop1 : ∀ e : E1, ¬ (ends1 e).IsDiag := not_isDiag_restrictEnds _ ends hloop
      have hloop2 : ∀ e : E2, ¬ (ends2 e).IsDiag := not_isDiag_restrictEnds _ ends hloop
      have hbr1 : Bridgeless ends1 := by
        intro e a b he
        have he0 : ends e.1 = s(a.1, b.1) := (restrictEnds_eq_iff _ _ _ _ _).mp he
        have hpath := hbr e.1 a.1 b.1 he0
        have hlift : ∀ {x y : V} (hx : x ∈ S) (hy : y ∈ S),
            Relation.ReflTransGen (fun p q => p ∈ S ∧ q ∈ S ∧ AdjAvoid ends (· = e.1) p q) x y →
            Relation.ReflTransGen (AdjAvoid ends1 (· = e)) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y hx hy hp
          induction hp with
          | refl => exact .refl
          | @tail p q _ hpq ihp =>
            rcases hpq with ⟨hpS, hqS, e0, hne0, he0⟩
            refine (ihp hpS).tail ⟨⟨e0, ?_⟩, ?_, (restrictEnds_eq_iff _ _ _ _ _).mpr he0⟩
            · intro w hw; rw [he0, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hpS; exact hqS
            · intro heq; exact hne0 (congrArg Subtype.val heq)
        rcases rtg_inside_or_exit_enter (S := fun x => x ∈ S)
            (fun h => adjAvoid_symm ends (· = e.1) h) hpath a.2 b.2 with
          h_in | ⟨⟨x1, y1, hx1, hy1, ⟨e', _, he'⟩, hp1⟩, ⟨x2, y2, hx2, hy2, ⟨e'', _, he''⟩, hp2⟩⟩
        · exact hlift a.2 b.2 h_in
        · have hx1_u : x1 = u := by
            have hc := hcut_sub e' ((mem_cutEdges_iff_of_eq he').mpr (Or.inl ⟨hx1, hy1⟩))
            have hEq' : s(x1, y1) = s(u, v) := by
              rcases hc with rfl | rfl; exact he'.symm.trans hEq; exact he'.symm.trans he2_eq
            rw [Sym2.eq_iff] at hEq'
            rcases hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact (hvS hx1).elim
          have hx2_u : x2 = u := by
            have hc := hcut_sub e'' ((mem_cutEdges_iff_of_eq he'').mpr (Or.inl ⟨hx2, hy2⟩))
            have hEq'' : s(x2, y2) = s(u, v) := by
              rcases hc with rfl | rfl; exact he''.symm.trans hEq; exact he''.symm.trans he2_eq
            rw [Sym2.eq_iff] at hEq''
            rcases hEq'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact (hvS hx2).elim
          subst hx1_u; subst hx2_u
          exact (hlift a.2 huS hp1).trans (hlift huS b.2 hp2)
      have hbr2 : Bridgeless ends2 := by
        intro e a b he
        have he0 : ends e.1 = s(a.1, b.1) := (restrictEnds_eq_iff _ _ _ _ _).mp he
        have hpath := hbr e.1 a.1 b.1 he0
        have hlift : ∀ {x y : V} (hx : x ∉ S) (hy : y ∉ S),
            Relation.ReflTransGen (fun p q => p ∉ S ∧ q ∉ S ∧ AdjAvoid ends (· = e.1) p q) x y →
            Relation.ReflTransGen (AdjAvoid ends2 (· = e)) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y hx hy hp
          induction hp with
          | refl => exact .refl
          | @tail p q _ hpq ihp =>
            rcases hpq with ⟨hpS, hqS, e0, hne0, he0⟩
            refine (ihp hpS).tail ⟨⟨e0, ?_⟩, ?_, (restrictEnds_eq_iff _ _ _ _ _).mpr he0⟩
            · intro w hw; rw [he0, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hpS; exact hqS
            · intro heq; exact hne0 (congrArg Subtype.val heq)
        rcases rtg_inside_or_exit_enter (S := fun x => x ∉ S)
            (fun h => adjAvoid_symm ends (· = e.1) h) hpath a.2 b.2 with
          h_in | ⟨⟨x1, y1, hx1, hy1, ⟨e', _, he'⟩, hp1⟩, ⟨x2, y2, hx2, hy2, ⟨e'', _, he''⟩, hp2⟩⟩
        · exact hlift a.2 b.2 h_in
        · have hy1S : y1 ∈ S := not_not.mp hy1
          have hy2S : y2 ∈ S := not_not.mp hy2
          have hx1_v : x1 = v := by
            have hc := hcut_sub e' ((mem_cutEdges_iff_of_eq he').mpr (Or.inr ⟨hy1S, hx1⟩))
            have hEq' : s(x1, y1) = s(u, v) := by
              rcases hc with rfl | rfl; exact he'.symm.trans hEq; exact he'.symm.trans he2_eq
            rw [Sym2.eq_iff] at hEq'
            rcases hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hx1 huS).elim; rfl
          have hx2_v : x2 = v := by
            have hc := hcut_sub e'' ((mem_cutEdges_iff_of_eq he'').mpr (Or.inr ⟨hy2S, hx2⟩))
            have hEq'' : s(x2, y2) = s(u, v) := by
              rcases hc with rfl | rfl; exact he''.symm.trans hEq; exact he''.symm.trans he2_eq
            rw [Sym2.eq_iff] at hEq''
            rcases hEq'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hx2 huS).elim; rfl
          subst hx1_v; subst hx2_v
          exact (hlift a.2 hvS hp1).trans (hlift hvS b.2 hp2)
      have hV1_lt : Fintype.card V1 < Fintype.card V := by
        convert card_subtype_lt_of_witness (· ∈ S) v hvS
      have hV2_lt : Fintype.card V2 < Fintype.card V :=
        card_subtype_lt_of_witness (· ∉ S) u (not_not.mpr huS)
      have hE1_le : Fintype.card E1 ≤ Fintype.card E := Fintype.card_subtype_le _
      have hE2_le : Fintype.card E2 ≤ Fintype.card E := Fintype.card_subtype_le _
      obtain ⟨f1, hnz1, hsum1⟩ := (ih V1 E1 ends1 (by omega) (by omega) hloop1 hbr1).1 (by omega)
      obtain ⟨f2, hnz2, hsum2⟩ := (ih V2 E2 ends2 (by omega) (by omega) hloop2 hbr2).1 (by omega)
      have hflow_all : HasNZ4Flow ends Set.univ := by
        let f' : E → K4 := fun e =>
          if h1 : ∀ w ∈ ends e, w ∈ S then f1 ⟨e, h1⟩
          else if h2 : ∀ w ∈ ends e, w ∉ S then f2 ⟨e, h2⟩
          else (1, 0)
        have he1_not1 : ¬ ∀ w ∈ ends e1, w ∈ S := fun h => hvS (h v (by rw [hEq]; simp))
        have he1_not2 : ¬ ∀ w ∈ ends e1, w ∉ S := fun h => h u (by rw [hEq]; simp) huS
        have he2_not1 : ¬ ∀ w ∈ ends e2, w ∈ S := fun h => hvS (h v (by rw [he2_eq]; simp))
        have he2_not2 : ¬ ∀ w ∈ ends e2, w ∉ S := fun h => h u (by rw [he2_eq]; simp) huS
        refine ⟨f', ?_, ?_⟩
        · intro e _
          by_cases h1 : ∀ w ∈ ends e, w ∈ S
          · simp only [f', dif_pos h1]; exact hnz1 ⟨e, h1⟩ trivial
          · by_cases h2 : ∀ w ∈ ends e, w ∉ S
            · simp only [f', dif_neg h1, dif_pos h2]; exact hnz2 ⟨e, h2⟩ trivial
            · simp only [f', dif_neg h1, dif_neg h2]; decide
        · intro x
          simp only [Set.mem_univ, ↓reduceIte]
          have hcross_only : ∀ e ∈ incEdges ends x,
              (¬ ∀ w ∈ ends e, w ∈ S) → (¬ ∀ w ∈ ends e, w ∉ S) → e = e1 ∨ e = e2 := by
            intro e _ h1 h2
            by_contra hne12
            push Not at hne12
            rcases hpart_e e hne12.1 hne12.2 with h | h; exact h1 h; exact h2 h
          by_cases hxS : x ∈ S
          · have hrest : ∑ e ∈ (incEdges ends x).filter (fun e => ∀ w ∈ ends e, w ∈ S), f' e = 0 := by
              rw [← hsum1 ⟨x, hxS⟩]
              refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
              · intro e he
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (mem_restrictEnds _ _ _ ⟨x, hxS⟩).mpr (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e0 he0
                exact ⟨e0.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (mem_restrictEnds _ _ e0 ⟨x, hxS⟩).mp (Finset.mem_filter.mp he0).2⟩, e0.2⟩, Subtype.ext rfl⟩
              · intro e he
                have h1 : ∀ w ∈ ends e, w ∈ S := (Finset.mem_filter.mp he).2
                simp only [f', dif_pos h1, Set.mem_univ, ↓reduceIte]
            change ∑ e ∈ incEdges ends x, f' e = 0
            rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends x) (fun e => ∀ w ∈ ends e, w ∈ S)]
            rw [hrest, zero_add]
            by_cases hxu : x = u
            · rw [hxu]
              have hfilt : (incEdges ends u).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ S) = {e1, e2} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨he_inc, hnot1⟩
                  have hnot2 : ¬ ∀ w ∈ ends e, w ∉ S := fun h2 => h2 u (Finset.mem_filter.mp he_inc).2 huS
                  exact hcross_only e (hxu ▸ he_inc) hnot1 hnot2
                · rintro (rfl | rfl)
                  · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hEq]; simp⟩, he1_not1⟩
                  · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he2_eq]; simp⟩, he2_not1⟩
              rw [hfilt, Finset.sum_pair hne]
              simp only [f', dif_neg he1_not1, dif_neg he1_not2, dif_neg he2_not1, dif_neg he2_not2]
              exact k4_add_self (1, 0)
            · refine Finset.sum_eq_zero fun e he => ?_
              rcases Finset.mem_filter.mp he with ⟨he_inc, hnot1⟩
              have hxe : x ∈ ends e := (Finset.mem_filter.mp he_inc).2
              have hnot2 : ¬ ∀ w ∈ ends e, w ∉ S := fun h2 => h2 x hxe hxS
              rcases hcross_only e he_inc hnot1 hnot2 with he_eq | he_eq
              · rw [he_eq, hEq, Sym2.mem_iff] at hxe
                rcases hxe with rfl | rfl; exact (hxu rfl).elim; exact (hvS hxS).elim
              · rw [he_eq, he2_eq, Sym2.mem_iff] at hxe
                rcases hxe with rfl | rfl; exact (hxu rfl).elim; exact (hvS hxS).elim
          · have hrest : ∑ e ∈ (incEdges ends x).filter (fun e => ∀ w ∈ ends e, w ∉ S), f' e = 0 := by
              rw [← hsum2 ⟨x, hxS⟩]
              refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
              · intro e he
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (mem_restrictEnds _ _ _ ⟨x, hxS⟩).mpr (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
              · intro a _ b _ hab; exact congrArg Subtype.val hab
              · intro e0 he0
                exact ⟨e0.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (mem_restrictEnds _ _ e0 ⟨x, hxS⟩).mp (Finset.mem_filter.mp he0).2⟩, e0.2⟩, Subtype.ext rfl⟩
              · intro e he
                have h2 : ∀ w ∈ ends e, w ∉ S := (Finset.mem_filter.mp he).2
                have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S := fun h1 =>
                  hxS (h1 x (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
                simp only [f', dif_neg hnot1, dif_pos h2, Set.mem_univ, ↓reduceIte]
            change ∑ e ∈ incEdges ends x, f' e = 0
            rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends x) (fun e => ∀ w ∈ ends e, w ∉ S)]
            rw [hrest, zero_add]
            by_cases hxv : x = v
            · rw [hxv]
              have hfilt : (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ S) = {e1, e2} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨he_inc, hnot2⟩
                  have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S := fun h1 => hvS (h1 v (Finset.mem_filter.mp he_inc).2)
                  exact hcross_only e (hxv ▸ he_inc) hnot1 hnot2
                · rintro (rfl | rfl)
                  · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hEq]; simp⟩, he1_not2⟩
                  · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he2_eq]; simp⟩, he2_not2⟩
              rw [hfilt, Finset.sum_pair hne]
              simp only [f', dif_neg he1_not1, dif_neg he1_not2, dif_neg he2_not1, dif_neg he2_not2]
              exact k4_add_self (1, 0)
            · refine Finset.sum_eq_zero fun e he => ?_
              rcases Finset.mem_filter.mp he with ⟨he_inc, hnot2⟩
              have hxe : x ∈ ends e := (Finset.mem_filter.mp he_inc).2
              have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S := fun h1 => hxS (h1 x hxe)
              rcases hcross_only e he_inc hnot1 hnot2 with he_eq | he_eq
              · rw [he_eq, hEq, Sym2.mem_iff] at hxe
                rcases hxe with rfl | rfl; exact (hxS huS).elim; exact (hxv rfl).elim
              · rw [he_eq, he2_eq, Sym2.mem_iff] at hxe
                rcases hxe with rfl | rfl; exact (hxS huS).elim; exact (hxv rfl).elim
      exact ⟨fun _ => hflow_all, three4Flows_of_hasNZ4Flow hflow_all⟩

/-! ### Shared edge-splitting flow lifter (used for deg = 2 and deg ≥ 4) -/

def splitEnds {V E : Type} (ends : E → Sym2 V) (e1 e2 : E) (x1 x2 : V) :
    Option {e : E // e ≠ e1 ∧ e ≠ e2} → Sym2 V
  | none => s(x1, x2)
  | some e => ends e.1

lemma mem_cutEdges_split_some {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (e1 e2 : E) (x1 x2 : V) (S : Finset V)
    (e : {e : E // e ≠ e1 ∧ e ≠ e2}) :
    some e ∈ cutEdges (splitEnds ends e1 e2 x1 x2) S ↔ e.1 ∈ cutEdges ends S := by
  simp only [mem_cutEdges, splitEnds]

lemma lift_split_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {v x1 x2 : V} {e1 e2 : E}
    (hne : e1 ≠ e2) (he1 : ends e1 = s(v, x1)) (he2 : ends e2 = s(v, x2))
    (hx1v : x1 ≠ v) (hx2v : x2 ≠ v) (hx12 : x1 ≠ x2)
    {F : Set E} {F' : Set (Option {e : E // e ≠ e1 ∧ e ≠ e2})}
    (hF1 : e1 ∈ F ↔ none ∈ F') (hF2 : e2 ∈ F ↔ none ∈ F')
    (hFrest : ∀ e : {e : E // e ≠ e1 ∧ e ≠ e2}, e.1 ∈ F ↔ some e ∈ F')
    (hflow : HasNZ4Flow (splitEnds ends e1 e2 x1 x2) F') :
    HasNZ4Flow ends F := by
  classical
  rcases hflow with ⟨f', hnz', hsum'⟩
  let f : E → K4 := fun e =>
    if h1 : e = e1 then f' none
    else if h2 : e = e2 then f' none
    else f' (some ⟨e, h1, h2⟩)
  refine ⟨f, ?_, ?_⟩
  · intro e he
    by_cases h1 : e = e1
    · subst h1; simp only [f, ↓reduceDIte]; exact hnz' none (hF1.mp he)
    · by_cases h2 : e = e2
      · subst h2; simp only [f, dif_neg h1, ↓reduceDIte]; exact hnz' none (hF2.mp he)
      · simp only [f, dif_neg h1, dif_neg h2]
        exact hnz' (some ⟨e, h1, h2⟩) ((hFrest ⟨e, h1, h2⟩).mp he)
  · intro u
    let g : E → K4 := fun e => if e ∈ F then f e else 0
    let g' : Option {e : E // e ≠ e1 ∧ e ≠ e2} → K4 := fun e => if e ∈ F' then f' e else 0
    have hrest_eq :
        ∑ e ∈ (incEdges ends u).filter (fun e => e ≠ e1 ∧ e ≠ e2), g e =
        ∑ e ∈ (incEdges (splitEnds ends e1 e2 x1 x2) u).filter (fun e => e ≠ none), g' e := by
      refine Finset.sum_bij (fun e he => some ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro e he
        have hue : u ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩,
          Option.some_ne_none _⟩
      · intro a _ b _ hab
        exact congrArg Subtype.val (Option.some.inj hab)
      · intro eo heo
        rcases Finset.mem_filter.mp heo with ⟨heo_inc, heo_ne⟩
        cases eo with
        | none => exact (heo_ne rfl).elim
        | some e =>
          have hue : u ∈ ends e.1 := (Finset.mem_filter.mp heo_inc).2
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩, e.2⟩,
            rfl⟩
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
        simp only [g, g', f, dif_neg h1, dif_neg h2, hFrest ⟨e, h1, h2⟩]
    have hsum_u : ∑ e ∈ incEdges (splitEnds ends e1 e2 x1 x2) u, g' e = 0 := hsum' u
    have hsplit' :
        ∑ e ∈ incEdges (splitEnds ends e1 e2 x1 x2) u, g' e =
        (∑ e ∈ (incEdges (splitEnds ends e1 e2 x1 x2) u).filter (fun e => e ≠ none), g' e) +
        (∑ e ∈ (incEdges (splitEnds ends e1 e2 x1 x2) u).filter (fun e => ¬ e ≠ none), g' e) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsplit :
        ∑ e ∈ incEdges ends u, g e =
        (∑ e ∈ (incEdges ends u).filter (fun e => e ≠ e1 ∧ e ≠ e2), g e) +
        (∑ e ∈ (incEdges ends u).filter (fun e => ¬ (e ≠ e1 ∧ e ≠ e2)), g e) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    change ∑ e ∈ incEdges ends u, g e = 0
    rw [hsplit, hrest_eq]
    rw [hsplit'] at hsum_u
    have hge1 : g e1 = g' none := by simp only [g, g', f, ↓reduceDIte, hF1]
    have hge2 : g e2 = g' none := by simp only [g, g', f, dif_neg hne.symm, ↓reduceDIte, hF2]
    by_cases huv : u = v
    · subst u
      have hbad : (incEdges ends v).filter (fun e => ¬ (e ≠ e1 ∧ e ≠ e2)) = {e1, e2} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_and_or,
          not_not]
        constructor
        · intro ⟨_, h⟩; exact h
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he1]; simp⟩, Or.inl rfl⟩
          · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he2]; simp⟩, Or.inr rfl⟩
      have hbad' : (incEdges (splitEnds ends e1 e2 x1 x2) v).filter (fun e => ¬ e ≠ none) = ∅ := by
        ext e; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false]
        rintro ⟨he_inc, rfl⟩
        have hv12 : v ∈ s(x1, x2) := (Finset.mem_filter.mp he_inc).2
        rw [Sym2.mem_iff] at hv12
        rcases hv12 with rfl | rfl; exact hx1v rfl; exact hx2v rfl
      rw [hbad, Finset.sum_pair hne, hge1, hge2, k4_add_self, add_zero]
      rw [hbad', Finset.sum_empty, add_zero] at hsum_u
      exact hsum_u
    · by_cases hux1 : u = x1
      · subst u
        have hbad : (incEdges ends x1).filter (fun e => ¬ (e ≠ e1 ∧ e ≠ e2)) = {e1} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, not_and_or, not_not]
          constructor
          · intro hmem
            rcases hmem with ⟨he_inc, he1_eq | he2_eq⟩
            · exact he1_eq
            · have hx1e2 : x1 ∈ ends e2 := he2_eq ▸ (Finset.mem_filter.mp he_inc).2
              rw [he2, Sym2.mem_iff] at hx1e2
              rcases hx1e2 with h1 | h2; exact (hx1v h1).elim; exact (hx12 h2).elim
          · rintro rfl
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he1]; simp⟩, Or.inl rfl⟩
        have hbad' : (incEdges (splitEnds ends e1 e2 x1 x2) x1).filter (fun e => ¬ e ≠ none) = {none} := by
          ext e; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp [splitEnds]⟩, h⟩⟩
        rw [hbad, Finset.sum_singleton, hge1]
        rw [hbad', Finset.sum_singleton] at hsum_u
        exact hsum_u
      · by_cases hux2 : u = x2
        · subst u
          have hbad : (incEdges ends x2).filter (fun e => ¬ (e ≠ e1 ∧ e ≠ e2)) = {e2} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton, not_and_or, not_not]
            constructor
            · intro hmem
              rcases hmem with ⟨he_inc, he1_eq | he2_eq⟩
              · have hx2e1 : x2 ∈ ends e1 := he1_eq ▸ (Finset.mem_filter.mp he_inc).2
                rw [he1, Sym2.mem_iff] at hx2e1
                rcases hx2e1 with h1 | h2; exact (hx2v h1).elim; exact (hx12.symm h2).elim
              · exact he2_eq
            · rintro rfl
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he2]; simp⟩, Or.inr rfl⟩
          have hbad' : (incEdges (splitEnds ends e1 e2 x1 x2) x2).filter (fun e => ¬ e ≠ none) = {none} := by
            ext e; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp [splitEnds]⟩, h⟩⟩
          rw [hbad, Finset.sum_singleton, hge2]
          rw [hbad', Finset.sum_singleton] at hsum_u
          exact hsum_u
        · have hbad : (incEdges ends u).filter (fun e => ¬ (e ≠ e1 ∧ e ≠ e2)) = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            intro hmem
            rcases Finset.mem_filter.mp hmem with ⟨he_inc, hnot⟩
            have hue : u ∈ ends e := (Finset.mem_filter.mp he_inc).2
            rw [not_and_or, not_not, not_not] at hnot
            rcases hnot with rfl | rfl
            · rw [he1, Sym2.mem_iff] at hue; rcases hue with rfl | rfl; exact huv rfl; exact hux1 rfl
            · rw [he2, Sym2.mem_iff] at hue; rcases hue with rfl | rfl; exact huv rfl; exact hux2 rfl
          have hbad' : (incEdges (splitEnds ends e1 e2 x1 x2) u).filter (fun e => ¬ e ≠ none) = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            intro hmem
            rcases Finset.mem_filter.mp hmem with ⟨he_inc, hnot⟩
            have hnone : e = none := not_not.mp hnot
            subst hnone
            have hu12 : u ∈ s(x1, x2) := (Finset.mem_filter.mp he_inc).2
            rw [Sym2.mem_iff] at hu12; rcases hu12 with rfl | rfl; exact hux1 rfl; exact hux2 rfl
          rw [hbad, Finset.sum_empty]
          rw [hbad', Finset.sum_empty] at hsum_u
          exact hsum_u

/-! ### Reduction 5: Degree-2 vertex suppression (in a simple graph) -/

lemma reduce_deg_two {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (hsimple : Function.Injective ends) (v : V) (hdeg2 : (incEdges ends v).card = 2)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 9 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' → HasNZ4Flow ends' Set.univ)
    (hV10 : Fintype.card V ≤ 10) :
    HasNZ4Flow ends Set.univ := by
  classical
  rcases Finset.card_eq_two.mp hdeg2 with ⟨e1, e2, hne, hinc_eq⟩
  have he1_in : e1 ∈ incEdges ends v := by rw [hinc_eq]; simp
  have he2_in : e2 ∈ incEdges ends v := by rw [hinc_eq]; simp
  have he1_mem : v ∈ ends e1 := (Finset.mem_filter.mp he1_in).2
  have he2_mem : v ∈ ends e2 := (Finset.mem_filter.mp he2_in).2
  obtain ⟨x1, he1⟩ := Sym2.mem_iff_exists.mp he1_mem
  obtain ⟨x2, he2⟩ := Sym2.mem_iff_exists.mp he2_mem
  have hx1v : x1 ≠ v := by intro h; subst h; exact hloop e1 (by rw [he1]; simp)
  have hx2v : x2 ≠ v := by intro h; subst h; exact hloop e2 (by rw [he2]; simp)
  have hx12 : x1 ≠ x2 := by intro h; subst h; exact hne (hsimple (he1.trans he2.symm))
  have hv_not_other : ∀ e : E, e ≠ e1 → e ≠ e2 → v ∉ ends e := by
    intro e h1 h2 hve
    have hmem : e ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩
    rw [hinc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl; exact h1 rfl; exact h2 rfl
  let V' := {u : V // u ≠ v}
  let E' := Option {e : E // e ≠ e1 ∧ e ≠ e2}
  let ends' : E' → Sym2 V' := fun eo =>
    match eo with
    | none => s(⟨x1, hx1v⟩, ⟨x2, hx2v⟩)
    | some e => Sym2.map (fun u => if h : u ≠ v then ⟨u, h⟩ else ⟨x1, hx1v⟩) (ends e.1)
  have hends'_map : ∀ eo : E', Sym2.map Subtype.val (ends' eo) = splitEnds ends e1 e2 x1 x2 eo := by
    intro eo
    cases eo with
    | none => rfl
    | some e =>
      simp only [ends', splitEnds, Sym2.map_map]
      have hnv : v ∉ ends e.1 := hv_not_other e.1 e.2.1 e.2.2
      generalize hEq : ends e.1 = p at hnv
      induction p using Sym2.ind with
      | _ a b =>
        have ha : a ≠ v := fun h => hnv (by rw [h]; simp)
        have hb : b ≠ v := fun h => hnv (by rw [h]; simp)
        simp [ha, hb]
  have hends'_eq : ∀ (eo : E') (a b : V'), ends' eo = s(a, b) ↔ splitEnds ends e1 e2 x1 x2 eo = s(a.1, b.1) := by
    intro eo a b
    constructor
    · intro h; rw [← hends'_map eo, h]; rfl
    · intro h; apply Sym2.map.injective Subtype.val_injective; rw [hends'_map eo, h]; rfl
  have hloop' : ∀ eo : E', ¬ (ends' eo).IsDiag := by
    intro eo hd
    have hd2 : (splitEnds ends e1 e2 x1 x2 eo).IsDiag := by
      rw [← hends'_map eo]; exact Sym2.IsDiag.map (f := Subtype.val) hd
    cases eo with
    | none => exact hx12 (by simpa [splitEnds, Sym2.mk_isDiag_iff] using hd2)
    | some e => exact hloop e.1 hd2
  have hbr' : Bridgeless ends' := by
    intro eo a b he
    have he_sp : splitEnds ends e1 e2 x1 x2 eo = s(a.1, b.1) := (hends'_eq eo a b).mp he
    cases eo with
    | none =>
      have hab : s(a.1, b.1) = s(x1, x2) := he_sp.symm
      have hpath := hbr e1 v x1 he1
      have hx2_to_x1 : Relation.ReflTransGen (fun u w => u ≠ v ∧ w ≠ v ∧
          AdjAvoid ends (· = e1) u w) x2 x1 := by
        rcases Relation.ReflTransGen.cases_head hpath with heqv | ⟨c, ⟨e0, hne0, he0⟩, hrest⟩
        · exact (hx1v heqv.symm).elim
        · have he0_eq : e0 = e2 := by
            have hv0 : v ∈ ends e0 := by rw [he0]; simp
            have hmem : e0 ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
            rw [hinc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem.resolve_left hne0
          subst e0
          have hc_eq : c = x2 := by
            have hEq' : s(v, c) = s(v, x2) := he0.symm.trans he2
            rw [Sym2.eq_iff] at hEq'
            rcases hEq' with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; exact (hx2v h1.symm).elim
          subst c
          rcases rtg_inside_or_exit_enter (S := fun u => u ≠ v)
              (fun h => adjAvoid_symm ends (· = e1) h) hrest hx2v hx1v with
            h_in | ⟨_, ⟨p, q, hp, hq, ⟨e', hne', he'⟩, hp2⟩⟩
          · exact h_in
          · have hqv : q = v := not_not.mp hq
            subst q
            have he'_eq : e' = e2 := by
              have hve' : v ∈ ends e' := by rw [he']; simp
              have hmem : e' ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve'⟩
              rw [hinc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
              exact hmem.resolve_left hne'
            subst e'
            have hp_eq : p = x2 := by
              have hEq' : s(p, v) = s(v, x2) := he'.symm.trans he2
              rw [Sym2.eq_iff] at hEq'
              rcases hEq' with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hp h1).elim; exact h1
            subst p
            exact hp2
      have hlift : ∀ {p q : V} (hp : p ≠ v) (hq : q ≠ v),
          Relation.ReflTransGen (fun u w => u ≠ v ∧ w ≠ v ∧ AdjAvoid ends (· = e1) u w) p q →
          Relation.ReflTransGen (AdjAvoid ends' (· = none)) ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro p q hp hq hrt
        induction hrt with
        | refl => exact .refl
        | @tail c d _ hcd ihp =>
          rcases hcd with ⟨hc, hd, e0, hne0, he0⟩
          have hne2 : e0 ≠ e2 := fun h => by
            subst h; rw [he2, Sym2.eq_iff] at he0
            rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hc h1.symm; exact hd h1.symm
          refine (ihp hc).tail ⟨some ⟨e0, hne0, hne2⟩, Option.some_ne_none _, ?_⟩
          exact (hends'_eq (some ⟨e0, hne0, hne2⟩) ⟨c, hc⟩ ⟨d, hd⟩).mpr he0
      have h21 := hlift hx2v hx1v hx2_to_x1
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · have ha' : a = ⟨x1, hx1v⟩ := Subtype.ext ha1
        have hb' : b = ⟨x2, hx2v⟩ := Subtype.ext hb2
        rw [ha', hb']; exact rtg_symm (fun h => adjAvoid_symm ends' _ h) h21
      · have ha' : a = ⟨x2, hx2v⟩ := Subtype.ext ha2
        have hb' : b = ⟨x1, hx1v⟩ := Subtype.ext hb1
        rw [ha', hb']; exact h21
    | some e =>
      have hpath := hbr e.1 a.1 b.1 he_sp
      have hlift : ∀ {p q : V} (hp : p ≠ v) (hq : q ≠ v),
          Relation.ReflTransGen (fun u w => u ≠ v ∧ w ≠ v ∧ AdjAvoid ends (· = e.1) u w) p q →
          Relation.ReflTransGen (AdjAvoid ends' (· = some e)) ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro p q hp hq hrt
        induction hrt with
        | refl => exact .refl
        | @tail c d _ hcd ihp =>
          rcases hcd with ⟨hc, hd, e0, hne0, he0⟩
          have hne1 : e0 ≠ e1 := fun h => by
            subst h; rw [he1, Sym2.eq_iff] at he0
            rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hc h1.symm; exact hd h1.symm
          have hne2 : e0 ≠ e2 := fun h => by
            subst h; rw [he2, Sym2.eq_iff] at he0
            rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hc h1.symm; exact hd h1.symm
          refine (ihp hc).tail ⟨some ⟨e0, hne1, hne2⟩, ?_,
            (hends'_eq (some ⟨e0, hne1, hne2⟩) ⟨c, hc⟩ ⟨d, hd⟩).mpr he0⟩
          intro heq; exact hne0 (congrArg Subtype.val (Option.some.inj heq))
      rcases rtg_inside_or_exit_enter (S := fun u => u ≠ v)
          (fun h => adjAvoid_symm ends (· = e.1) h) hpath a.2 b.2 with
        h_in | ⟨⟨p1, q1, hp1, hq1, ⟨e', _, he'⟩, hrt1⟩, ⟨p2, q2, hp2, hq2, ⟨e'', _, he''⟩, hrt2⟩⟩
      · exact hlift a.2 b.2 h_in
      · have hq1v : q1 = v := not_not.mp hq1
        have hq2v : q2 = v := not_not.mp hq2
        subst q1; subst q2
        have hp1_mem : p1 = x1 ∨ p1 = x2 := by
          have hmem : e' ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he']; simp⟩
          rw [hinc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with he'1 | he'2
          · left; have := (he'1 ▸ he').symm.trans he1; rw [Sym2.eq_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hp1 h1).elim; exact h1
          · right; have := (he'2 ▸ he').symm.trans he2; rw [Sym2.eq_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hp1 h1).elim; exact h1
        have hp2_mem : p2 = x1 ∨ p2 = x2 := by
          have hmem : e'' ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he'']; simp⟩
          rw [hinc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with he''1 | he''2
          · left; have := (he''1 ▸ he'').symm.trans he1; rw [Sym2.eq_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hp2 h1).elim; exact h1
          · right; have := (he''2 ▸ he'').symm.trans he2; rw [Sym2.eq_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hp2 h1).elim; exact h1
        have hmid : Relation.ReflTransGen (AdjAvoid ends' (· = some e)) ⟨p1, hp1⟩ ⟨p2, hp2⟩ := by
          rcases hp1_mem with rfl | rfl <;> rcases hp2_mem with rfl | rfl
          · exact .refl
          · exact Relation.ReflTransGen.single ⟨none, (Option.some_ne_none e).symm, rfl⟩
          · exact Relation.ReflTransGen.single ⟨none, (Option.some_ne_none e).symm, Sym2.eq_swap⟩
          · exact .refl
        exact ((hlift a.2 hp1 hrt1).trans hmid).trans (hlift hp2 b.2 hrt2)
  have hV'_lt : Fintype.card V' < Fintype.card V :=
    card_subtype_lt_of_witness (· ≠ v) v (not_not.mpr rfl)
  have hE'_le : Fintype.card E' ≤ Fintype.card E := by
    rw [Fintype.card_option, Fintype.card_subtype]
    have hsub : (Finset.univ.filter (fun e : E => e ≠ e1 ∧ e ≠ e2)) = (Finset.univ.erase e1).erase e2 := by
      ext e; simp [Finset.mem_erase, and_comm]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ]
    have hE2 : 2 ≤ Fintype.card E := by
      have hle := Finset.card_le_univ (incEdges ends v)
      omega
    omega
  obtain ⟨f', hnz', hsum'⟩ := ih V' E' ends' (by omega) (by omega) hloop' hbr'
  have hflow_sp : HasNZ4Flow (splitEnds ends e1 e2 x1 x2) Set.univ := by
    refine ⟨f', hnz', fun u => ?_⟩
    by_cases huv : u = v
    · subst u
      have hemp : Finset.univ.filter (fun eo : E' => v ∈ splitEnds ends e1 e2 x1 x2 eo) = ∅ := by
        ext eo; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        cases eo with
        | none =>
          simp only [splitEnds, Sym2.mem_iff]
          rintro (rfl | rfl); exact hx1v rfl; exact hx2v rfl
        | some e => exact hv_not_other e.1 e.2.1 e.2.2
      rw [hemp]; simp
    · have hu := hsum' ⟨u, huv⟩
      refine Eq.trans ?_ hu
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext eo
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hends'_map eo, Sym2.mem_map]
      exact ⟨fun ⟨w, hw, hwu⟩ => (show w = ⟨u, huv⟩ from Subtype.ext hwu) ▸ hw,
        fun h => ⟨⟨u, huv⟩, h, rfl⟩⟩
  exact lift_split_flow hne he1 he2 hx1v hx2v hx12 Iff.rfl Iff.rfl (fun _ => Iff.rfl) hflow_sp

/-! ### Reduction 6: Fleischner splitting at a vertex of degree ≥ 4 -/

lemma fleischner_exists_bridgeless_split {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (hsimple : Function.Injective ends) (v : V)
    (hconn_v : ∀ a b : V, a ≠ v → b ≠ v →
      Relation.ReflTransGen (fun x y => x ≠ v ∧ y ≠ v ∧ ∃ e, ends e = s(x, y)) a b)
    (hdeg4 : 4 ≤ (incEdges ends v).card) :
    ∃ (e1 e2 : E) (x1 x2 : V),
      e1 ≠ e2 ∧ ends e1 = s(v, x1) ∧ ends e2 = s(v, x2) ∧
      x1 ≠ v ∧ x2 ≠ v ∧ x1 ≠ x2 ∧ Bridgeless (splitEnds ends e1 e2 x1 x2) := by
  classical
  obtain ⟨s4, hs4_sub, hs4_card⟩ := Finset.exists_subset_card_eq hdeg4
  -- Extract 4 distinct incident edges e1, e2, e3, e4
  have hs4_ne : s4.Nonempty := Finset.card_pos.mp (by omega)
  rcases hs4_ne with ⟨e1, he1_s4⟩
  have hcard3 : (s4.erase e1).card = 3 := by rw [Finset.card_erase_of_mem he1_s4, hs4_card]
  rcases Finset.card_pos.mp (by omega : 0 < (s4.erase e1).card) with ⟨e2, he2_s4⟩
  have h12 : e1 ≠ e2 := (Finset.mem_erase.mp he2_s4).1.symm
  have hcard2 : ((s4.erase e1).erase e2).card = 2 := by
    rw [Finset.card_erase_of_mem he2_s4, hcard3]
  rcases Finset.card_eq_two.mp hcard2 with ⟨e3, e4, h34, hs2_eq⟩
  have he3_in : e3 ∈ (s4.erase e1).erase e2 := hs2_eq ▸ Finset.mem_insert_self e3 {e4}
  have he4_in : e4 ∈ (s4.erase e1).erase e2 := hs2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e4)
  have h23 : e2 ≠ e3 := (Finset.mem_erase.mp he3_in).1.symm
  have h13 : e1 ≠ e3 := (Finset.mem_erase.mp (Finset.mem_erase.mp he3_in).2).1.symm
  have h24 : e2 ≠ e4 := (Finset.mem_erase.mp he4_in).1.symm
  have h14 : e1 ≠ e4 := (Finset.mem_erase.mp (Finset.mem_erase.mp he4_in).2).1.symm
  have hv_e1 : v ∈ ends e1 := (Finset.mem_filter.mp (hs4_sub he1_s4)).2
  have hv_e2 : v ∈ ends e2 := (Finset.mem_filter.mp (hs4_sub (Finset.mem_erase.mp he2_s4).2)).2
  have hv_e3 : v ∈ ends e3 := (Finset.mem_filter.mp (hs4_sub (Finset.mem_erase.mp (Finset.mem_erase.mp he3_in).2).2)).2
  have hv_e4 : v ∈ ends e4 := (Finset.mem_filter.mp (hs4_sub (Finset.mem_erase.mp (Finset.mem_erase.mp he4_in).2).2)).2
  obtain ⟨x1, he1⟩ := Sym2.mem_iff_exists.mp hv_e1
  obtain ⟨x2, he2⟩ := Sym2.mem_iff_exists.mp hv_e2
  obtain ⟨x3, he3⟩ := Sym2.mem_iff_exists.mp hv_e3
  obtain ⟨x4, he4⟩ := Sym2.mem_iff_exists.mp hv_e4
  have hx1v : x1 ≠ v := fun h => hloop e1 (by rw [he1, h]; simp)
  have hx2v : x2 ≠ v := fun h => hloop e2 (by rw [he2, h]; simp)
  have hx3v : x3 ≠ v := fun h => hloop e3 (by rw [he3, h]; simp)
  have hx4v : x4 ≠ v := fun h => hloop e4 (by rw [he4, h]; simp)
  have hx12 : x1 ≠ x2 := fun h => h12 (hsimple (he1.trans (h ▸ he2.symm)))
  have hx13 : x1 ≠ x3 := fun h => h13 (hsimple (he1.trans (h ▸ he3.symm)))
  have hx14 : x1 ≠ x4 := fun h => h14 (hsimple (he1.trans (h ▸ he4.symm)))
  have hx23 : x2 ≠ x3 := fun h => h23 (hsimple (he2.trans (h ▸ he3.symm)))
  have hx24 : x2 ≠ x4 := fun h => h24 (hsimple (he2.trans (h ▸ he4.symm)))
  have hx34 : x3 ≠ x4 := fun h => h34 (hsimple (he3.trans (h ▸ he4.symm)))
  -- Helper: if splitting (ea, eb) fails, we get a bridge b0 of G - v separating {xa, xb} from other neighbors of v
  have hfail : ∀ {ea eb : E} {xa xb xc xd : V} {ec ed : E},
      ea ≠ eb → ea ≠ ec → ea ≠ ed → eb ≠ ec → eb ≠ ed → ec ≠ ed →
      ends ea = s(v, xa) → ends eb = s(v, xb) → ends ec = s(v, xc) → ends ed = s(v, xd) →
      xa ≠ v → xb ≠ v → xc ≠ v → xd ≠ v →
      ¬ Bridgeless (splitEnds ends ea eb xa xb) →
      ∃ (b0 : E) (S : Finset V), v ∉ S ∧ v ∉ ends b0 ∧
        xa ∈ S ∧ xb ∈ S ∧ xc ∉ S ∧ xd ∉ S ∧
        (∀ e : E, v ∉ ends e → (e ∈ cutEdges ends S ↔ e = b0)) := by
    intro ea eb xa xb xc xd ec ed hab hac had hbc hbd hcd hea heb hec hed hxav hxbv hxcv hxdv hnotbr
    rcases bridge_gives_cut hnotbr with ⟨b, S0, hS0_ne, hS0c_ne, hcut0⟩
    -- WLOG v ∉ S
    obtain ⟨S, hvS, hS_ne, hSc_ne, hcutS⟩ :
        ∃ S : Finset V, v ∉ S ∧ S.Nonempty ∧ (Finset.univ \ S).Nonempty ∧
          cutEdges (splitEnds ends ea eb xa xb) S = {b} := by
      by_cases hv0 : v ∈ S0
      · refine ⟨Finset.univ \ S0, by simp [hv0], hS0c_ne, ?_, by rw [cutEdges_compl, hcut0]⟩
        rcases hS0_ne with ⟨w, hw⟩
        exact ⟨w, by simp [hw]⟩
      · exact ⟨S0, hv0, hS0_ne, hS0c_ne, hcut0⟩
    -- Step 1: b ≠ none
    have hb_ne_none : b ≠ none := by
      intro hb_eq
      subst hb_eq
      have hnone_mem : (none : Option {e : E // e ≠ ea ∧ e ≠ eb}) ∈
          cutEdges (splitEnds ends ea eb xa xb) S := by rw [hcutS]; simp
      rw [mem_cutEdges_iff_of_eq (ends := splitEnds ends ea eb xa xb) (a := xa) (b := xb) rfl] at hnone_mem
      obtain ⟨p, q, hpv, hqv, hpS, hqS⟩ : ∃ p q, p ≠ v ∧ q ≠ v ∧ p ∈ S ∧ q ∉ S := by
        rcases hnone_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨xa, xb, hxav, hxbv, h1, h2⟩
        · exact ⟨xb, xa, hxbv, hxav, h1, h2⟩
      have hpath := hconn_v p q hpv hqv
      rcases rtg_first_exit (S := fun u => u ∈ S) hpath hpS hqS with
        ⟨x, y, hxS, hyS, ⟨hxv, hyv, e0, he0⟩, _⟩
      have hne_a : e0 ≠ ea := fun h => by
        subst h; rw [hea, Sym2.eq_iff] at he0; rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxv h1.symm; exact hyv h1.symm
      have hne_b : e0 ≠ eb := fun h => by
        subst h; rw [heb, Sym2.eq_iff] at he0; rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxv h1.symm; exact hyv h1.symm
      have hmem : some ⟨e0, hne_a, hne_b⟩ ∈ cutEdges (splitEnds ends ea eb xa xb) S :=
        (mem_cutEdges_split_some ends ea eb xa xb S ⟨e0, hne_a, hne_b⟩).mpr
          ((mem_cutEdges_iff_of_eq he0).mpr (Or.inl ⟨hxS, hyS⟩))
      rw [hcutS, Finset.mem_singleton] at hmem
      exact Option.some_ne_none _ hmem
    cases b with
    | none => exact (hb_ne_none rfl).elim
    | some b0 =>
      -- Step 2: v ∉ ends b0.1
      have hvb0 : v ∉ ends b0.1 := by
        intro hvb
        obtain ⟨z, hzb0⟩ := Sym2.mem_iff_exists.mp hvb
        have hzv : z ≠ v := fun h => hloop b0.1 (by rw [hzb0, h]; simp)
        have hb0_cut : some b0 ∈ cutEdges (splitEnds ends ea eb xa xb) S := by rw [hcutS]; simp
        rw [mem_cutEdges_split_some, mem_cutEdges_iff_of_eq hzb0] at hb0_cut
        have hzS : z ∈ S := by rcases hb0_cut with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hvS h1).elim; exact h1
        -- Pick ec or ed distinct from b0.1
        obtain ⟨e_other, y, hne_a, hne_b, hne_b0, he_other, hyv⟩ :
            ∃ (e_other : E) (y : V), e_other ≠ ea ∧ e_other ≠ eb ∧ e_other ≠ b0.1 ∧
              ends e_other = s(v, y) ∧ y ≠ v := by
          by_cases hcb : ec = b0.1
          · exact ⟨ed, xd, had.symm, hbd.symm, fun h => hcd (hcb.trans h.symm), hed, hxdv⟩
          · exact ⟨ec, xc, hac.symm, hbc.symm, hcb, hec, hxcv⟩
        have hy_notS : y ∉ S := by
          intro hyS
          have hmem : some ⟨e_other, hne_a, hne_b⟩ ∈ cutEdges (splitEnds ends ea eb xa xb) S :=
            (mem_cutEdges_split_some ends ea eb xa xb S ⟨e_other, hne_a, hne_b⟩).mpr
              ((mem_cutEdges_iff_of_eq he_other).mpr (Or.inr ⟨hyS, hvS⟩))
          rw [hcutS, Finset.mem_singleton] at hmem
          exact hne_b0 (congrArg Subtype.val (Option.some.inj hmem))
        have hpath := hconn_v z y hzv hyv
        rcases rtg_first_exit (S := fun u => u ∈ S) hpath hzS hy_notS with
          ⟨p, q, hpS, hqS, ⟨hpv, hqv, e0, he0⟩, _⟩
        have hne_a0 : e0 ≠ ea := fun h => by
          subst h; rw [hea, Sym2.eq_iff] at he0; rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hpv h1.symm; exact hqv h1.symm
        have hne_b0' : e0 ≠ eb := fun h => by
          subst h; rw [heb, Sym2.eq_iff] at he0; rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hpv h1.symm; exact hqv h1.symm
        have hmem : some ⟨e0, hne_a0, hne_b0'⟩ ∈ cutEdges (splitEnds ends ea eb xa xb) S :=
          (mem_cutEdges_split_some ends ea eb xa xb S ⟨e0, hne_a0, hne_b0'⟩).mpr
            ((mem_cutEdges_iff_of_eq he0).mpr (Or.inl ⟨hpS, hqS⟩))
        rw [hcutS, Finset.mem_singleton] at hmem
        have he0_eq : e0 = b0.1 := congrArg Subtype.val (Option.some.inj hmem)
        rw [he0_eq] at he0
        have : v ∈ s(p, q) := he0 ▸ hvb
        rw [Sym2.mem_iff] at this
        rcases this with rfl | rfl; exact hpv rfl; exact hqv rfl
      -- Step 3: xc ∉ S, xd ∉ S, xa ∈ S, xb ∈ S
      have hother_notS : ∀ (e0 : E) (y : V), e0 ≠ ea → e0 ≠ eb → ends e0 = s(v, y) → y ∉ S := by
        intro e0 y h1 h2 he0 hyS
        have hmem : some ⟨e0, h1, h2⟩ ∈ cutEdges (splitEnds ends ea eb xa xb) S :=
          (mem_cutEdges_split_some ends ea eb xa xb S ⟨e0, h1, h2⟩).mpr
            ((mem_cutEdges_iff_of_eq he0).mpr (Or.inr ⟨hyS, hvS⟩))
        rw [hcutS, Finset.mem_singleton] at hmem
        have heq : e0 = b0.1 := congrArg Subtype.val (Option.some.inj hmem)
        exact hvb0 (by rw [← heq, he0]; simp)
      have hxc_notS : xc ∉ S := hother_notS ec xc hac.symm hbc.symm hec
      have hxd_notS : xd ∉ S := hother_notS ed xd had.symm hbd.symm hed
      have hnone_not_cut : (none : Option {e : E // e ≠ ea ∧ e ≠ eb}) ∉
          cutEdges (splitEnds ends ea eb xa xb) S := by
        rw [hcutS, Finset.mem_singleton]; exact (Option.some_ne_none b0).symm
      rw [mem_cutEdges_iff_of_eq (ends := splitEnds ends ea eb xa xb) (a := xa) (b := xb) rfl] at hnone_not_cut
      have hxab_iff : xa ∈ S ↔ xb ∈ S := by tauto
      have hxaS : xa ∈ S := by
        by_contra hxa_notS
        have hxb_notS : xb ∉ S := mt hxab_iff.mpr hxa_notS
        have hcut_G : cutEdges ends S = {b0.1} := by
          ext e
          simp only [Finset.mem_singleton]
          constructor
          · intro he_cut
            by_cases h1 : e = ea
            · subst h1; rw [mem_cutEdges_iff_of_eq hea] at he_cut; tauto
            · by_cases h2 : e = eb
              · subst h2; rw [mem_cutEdges_iff_of_eq heb] at he_cut; tauto
              · have hmem : some ⟨e, h1, h2⟩ ∈ cutEdges (splitEnds ends ea eb xa xb) S :=
                  (mem_cutEdges_split_some ends ea eb xa xb S ⟨e, h1, h2⟩).mpr he_cut
                rw [hcutS, Finset.mem_singleton] at hmem
                exact congrArg Subtype.val (Option.some.inj hmem)
          · rintro rfl
            have hb_mem : some b0 ∈ cutEdges (splitEnds ends ea eb xa xb) S := by rw [hcutS]; simp
            exact (mem_cutEdges_split_some ends ea eb xa xb S b0).mp hb_mem
        exact bridgeless_cut_ne_one hbr S (by rw [hcut_G, Finset.card_singleton])
      have hxbS : xb ∈ S := hxab_iff.mp hxaS
      refine ⟨b0.1, S, hvS, hvb0, hxaS, hxbS, hxc_notS, hxd_notS, fun e hve => ?_⟩
      have h1 : e ≠ ea := fun h => hve (by rw [h, hea]; simp)
      have h2 : e ≠ eb := fun h => hve (by rw [h, heb]; simp)
      constructor
      · intro he_cut
        have hmem : some ⟨e, h1, h2⟩ ∈ cutEdges (splitEnds ends ea eb xa xb) S :=
          (mem_cutEdges_split_some ends ea eb xa xb S ⟨e, h1, h2⟩).mpr he_cut
        rw [hcutS, Finset.mem_singleton] at hmem
        exact congrArg Subtype.val (Option.some.inj hmem)
      · rintro rfl
        have hb_mem : some b0 ∈ cutEdges (splitEnds ends ea eb xa xb) S := by rw [hcutS]; simp
        exact (mem_cutEdges_split_some ends ea eb xa xb S b0).mp hb_mem
  -- Now try (e1, e2) vs (e1, e3)
  by_cases hbr12 : Bridgeless (splitEnds ends e1 e2 x1 x2)
  · exact ⟨e1, e2, x1, x2, h12, he1, he2, hx1v, hx2v, hx12, hbr12⟩
  · by_cases hbr13 : Bridgeless (splitEnds ends e1 e3 x1 x3)
    · exact ⟨e1, e3, x1, x3, h13, he1, he3, hx1v, hx3v, hx13, hbr13⟩
    · exfalso
      rcases hfail h12 h13 h14 h23 h24 h34 he1 he2 he3 he4 hx1v hx2v hx3v hx4v hbr12 with
        ⟨b1, S1, hvS1, hvb1, hx1S1, hx2S1, hx3S1, hx4S1, hb1_uniq⟩
      rcases hfail h13 h12 h14 h23.symm h34 h24 he1 he3 he2 he4 hx1v hx3v hx2v hx4v hbr13 with
        ⟨b2, S2, hvS2, hvb2, hx1S2, hx3S2, hx2S2, hx4S2, hb2_uniq⟩
      -- Helper: any two vertices on one side of S1 (either S1 or ¬S1) are connected inside that side avoiding b1
      have hconn_side : ∀ (P : V → Prop),
          (∀ x y e, x ≠ v → y ≠ v → ends e = s(x, y) → P x → ¬ P y → e = b1) →
          (∀ x y, ends b1 = s(x, y) → ¬ (P x ∧ P y)) →
          ∀ (p q : V), p ≠ v → q ≠ v → P p → P q →
          Relation.ReflTransGen (fun x y => P x ∧ P y ∧ x ≠ v ∧ y ≠ v ∧
            ∃ e, e ≠ b1 ∧ ends e = s(x, y)) p q := by
        intro P hP_b1 hP_nocross p q hpv hqv hPp hPq
        have hpath := hconn_v p q hpv hqv
        have hRsymm : ∀ {x y : V},
            (x ≠ v ∧ y ≠ v ∧ ∃ e, ends e = s(x, y)) → (y ≠ v ∧ x ≠ v ∧ ∃ e, ends e = s(y, x)) :=
          fun ⟨hx, hy, e, he⟩ => ⟨hy, hx, e, he.trans Sym2.eq_swap⟩
        have hdrop_b1 : ∀ {a b : V},
            Relation.ReflTransGen (fun x y => P x ∧ P y ∧ x ≠ v ∧ y ≠ v ∧ ∃ e, ends e = s(x, y)) a b →
            Relation.ReflTransGen (fun x y => P x ∧ P y ∧ x ≠ v ∧ y ≠ v ∧ ∃ e, e ≠ b1 ∧ ends e = s(x, y)) a b := by
          intro a b hrt
          induction hrt with
          | refl => exact .refl
          | @tail c d _ hcd ihp =>
            rcases hcd with ⟨hPc, hPd, hcv, hdv, e, he⟩
            have hne_b1 : e ≠ b1 := fun heq => hP_nocross c d (heq ▸ he) ⟨hPc, hPd⟩
            exact ihp.tail ⟨hPc, hPd, hcv, hdv, e, hne_b1, he⟩
        rcases rtg_inside_or_exit_enter (S := P) hRsymm hpath hPp hPq with
          h_in | ⟨⟨u1, w1, hPu1, hPw1, ⟨hu1v, hw1v, e', he'⟩, hrt1⟩,
                  ⟨u2, w2, hPu2, hPw2, ⟨hu2v, hw2v, e'', he''⟩, hrt2⟩⟩
        · exact hdrop_b1 h_in
        · have he'_eq : e' = b1 := hP_b1 u1 w1 e' hu1v hw1v he' hPu1 hPw1
          have he''_eq : e'' = b1 := hP_b1 u2 w2 e'' hu2v hw2v he'' hPu2 hPw2
          have hu12 : u1 = u2 := by
            have hEq : s(u1, w1) = s(u2, w2) := (he'_eq ▸ he').symm.trans (he''_eq ▸ he'')
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact (hPw2 hPu1).elim
          subst hu12
          exact (hdrop_b1 hrt1).trans (hdrop_b1 hrt2)
      -- Now derive contradiction from b2's position relative to S1
      have hS1_uniq : ∀ x y e, x ≠ v → y ≠ v → ends e = s(x, y) → x ∈ S1 → y ∉ S1 → e = b1 := by
        intro x y e hxv hyv he hx hy
        have hve : v ∉ ends e := by rw [he, Sym2.mem_iff]; rintro (rfl | rfl); exact hxv rfl; exact hyv rfl
        exact (hb1_uniq e hve).mp ((mem_cutEdges_iff_of_eq he).mpr (Or.inl ⟨hx, hy⟩))
      have hS1c_uniq : ∀ x y e, x ≠ v → y ≠ v → ends e = s(x, y) → x ∉ S1 → y ∈ S1 → e = b1 := by
        intro x y e hxv hyv he hx hy
        have hve : v ∉ ends e := by rw [he, Sym2.mem_iff]; rintro (rfl | rfl); exact hxv rfl; exact hyv rfl
        exact (hb1_uniq e hve).mp ((mem_cutEdges_iff_of_eq he).mpr (Or.inr ⟨hy, hx⟩))
      have hb1_cut : b1 ∈ cutEdges ends S1 := (hb1_uniq b1 hvb1).mpr rfl
      have hS1_nocross : ∀ x y, ends b1 = s(x, y) → ¬ (x ∈ S1 ∧ y ∈ S1) := by
        intro x y he ⟨hx, hy⟩
        rw [mem_cutEdges_iff_of_eq he] at hb1_cut; tauto
      have hS1c_nocross : ∀ x y, ends b1 = s(x, y) → ¬ (x ∉ S1 ∧ y ∉ S1) := by
        intro x y he ⟨hx, hy⟩
        rw [mem_cutEdges_iff_of_eq he] at hb1_cut; tauto
      -- No path in (G - v) - b2 can connect S2 to ¬S2
      have hno_cross_S2 : ∀ (p q : V), p ∈ S2 → q ∉ S2 →
          ¬ Relation.ReflTransGen (fun x y => x ≠ v ∧ y ≠ v ∧ ∃ e, e ≠ b2 ∧ ends e = s(x, y)) p q := by
        intro p q hp hq hrt
        rcases rtg_first_exit (S := fun u => u ∈ S2) hrt hp hq with
          ⟨x, y, hxS2, hyS2, ⟨hxv, hyv, e, hneb2, he⟩, _⟩
        have hve : v ∉ ends e := by rw [he, Sym2.mem_iff]; rintro (rfl | rfl); exact hxv rfl; exact hyv rfl
        exact hneb2 ((hb2_uniq e hve).mp ((mem_cutEdges_iff_of_eq he).mpr (Or.inl ⟨hxS2, hyS2⟩)))
      by_cases hb12 : b2 = b1
      · have h12_conn := hconn_side (· ∈ S1) hS1_uniq hS1_nocross x1 x2 hx1v hx2v hx1S1 hx2S1
        refine hno_cross_S2 x1 x2 hx1S2 hx2S2 ?_
        exact rtg_mono (fun ⟨_, _, hxv, hyv, e, hne1, he⟩ =>
          ⟨hxv, hyv, e, hb12 ▸ hne1, he⟩) h12_conn
      · have hb2_not_cut : b2 ∉ cutEdges ends S1 := fun h => hb12 ((hb1_uniq b2 hvb2).mp h)
        generalize hEq2 : ends b2 = p2 at hb2_not_cut
        induction p2 using Sym2.ind with
        | _ u2 w2 =>
          rw [mem_cutEdges_iff_of_eq hEq2] at hb2_not_cut
          by_cases hu2 : u2 ∈ S1
          · have hw2 : w2 ∈ S1 := by by_contra h; exact hb2_not_cut (Or.inl ⟨hu2, h⟩)
            have h34_conn := hconn_side (· ∉ S1) (fun x y e h1 h2 h3 h4 h5 => hS1c_uniq x y e h1 h2 h3 h4 (not_not.mp h5))
              hS1c_nocross x3 x4 hx3v hx4v hx3S1 hx4S1
            refine hno_cross_S2 x3 x4 hx3S2 hx4S2 ?_
            refine rtg_mono (fun {x y} ⟨hx, _, hxv, hyv, e, _, he⟩ =>
              ⟨hxv, hyv, e, ?_, he⟩) h34_conn
            intro heq; subst heq
            have : x ∈ s(u2, w2) := hEq2 ▸ (by rw [he]; simp)
            rw [Sym2.mem_iff] at this
            rcases this with rfl | rfl; exact hx hu2; exact hx hw2
          · have hw2 : w2 ∉ S1 := fun h => hb2_not_cut (Or.inr ⟨h, hu2⟩)
            have h12_conn := hconn_side (· ∈ S1) hS1_uniq hS1_nocross x1 x2 hx1v hx2v hx1S1 hx2S1
            refine hno_cross_S2 x1 x2 hx1S2 hx2S2 ?_
            refine rtg_mono (fun {x y} ⟨hx, _, hxv, hyv, e, _, he⟩ =>
              ⟨hxv, hyv, e, ?_, he⟩) h12_conn
            intro heq; subst heq
            have : x ∈ s(u2, w2) := hEq2 ▸ (by rw [he]; simp)
            rw [Sym2.mem_iff] at this
            rcases this with rfl | rfl; exact hu2 hx; exact hw2 hx

lemma reduce_deg_ge_four {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (hsimple : Function.Injective ends) (v : V)
    (hconn_v : ∀ a b : V, a ≠ v → b ≠ v →
      Relation.ReflTransGen (fun x y => x ≠ v ∧ y ≠ v ∧ ∃ e, ends e = s(x, y)) a b)
    (hdeg4 : 4 ≤ (incEdges ends v).card)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 10 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' →
      (Fintype.card V' ≤ 9 → HasNZ4Flow ends' Set.univ) ∧ Three4Flows ends')
    (hV10 : Fintype.card V ≤ 10) :
    (Fintype.card V ≤ 9 → HasNZ4Flow ends Set.univ) ∧ Three4Flows ends := by
  classical
  rcases fleischner_exists_bridgeless_split hloop hbr hsimple v hconn_v hdeg4 with
    ⟨e1, e2, x1, x2, h12, he1, he2, hx1v, hx2v, hx12, hbr'⟩
  let E' := Option {e : E // e ≠ e1 ∧ e ≠ e2}
  let ends' : E' → Sym2 V := splitEnds ends e1 e2 x1 x2
  have hloop' : ∀ eo : E', ¬ (ends' eo).IsDiag := by
    intro eo
    cases eo with
    | none => simpa [ends', splitEnds, Sym2.mk_isDiag_iff] using hx12
    | some e => exact hloop e.1
  have hE'_lt : Fintype.card E' < Fintype.card E := by
    rw [Fintype.card_option, Fintype.card_subtype]
    have hsub : Finset.univ.filter (fun e : E => e ≠ e1 ∧ e ≠ e2) = (Finset.univ.erase e1).erase e2 := by
      ext e; simp [Finset.mem_erase, and_comm]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ e2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ]
    have hE4 : 4 ≤ Fintype.card E := le_trans hdeg4 (Finset.card_le_univ _)
    omega
  obtain ⟨hflow9, h3⟩ := ih V E' ends' (by omega) hV10 hloop' hbr'
  constructor
  · intro hV9
    exact lift_split_flow h12 he1 he2 hx1v hx2v hx12 Iff.rfl Iff.rfl (fun _ => Iff.rfl) (hflow9 hV9)
  · rcases h3 with ⟨A', hA'⟩
    let A : E → Fin 3 := fun e =>
      if h1 : e = e1 then A' none
      else if h2 : e = e2 then A' none
      else A' (some ⟨e, h1, h2⟩)
    refine ⟨A, fun i => ?_⟩
    exact lift_split_flow h12 he1 he2 hx1v hx2v hx12
      (by change A e1 ≠ i ↔ A' none ≠ i; simp [A])
      (by change A e2 ≠ i ↔ A' none ≠ i; simp [A, h12.symm])
      (fun e => by change A e.1 ≠ i ↔ A' (some e) ≠ i; simp [A, e.2.1, e.2.2]) (hA' i)

/-! ### Reduction 7: 2-edge-cut decomposition in a cubic bridgeless graph -/

lemma two_edge_cut_side_ends_ne {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (hcubic : ∀ v : V, (incEdges ends v).card = 3)
    (S : Finset V) (e1 e2 : E) (h12 : e1 ≠ e2) (hcut : cutEdges ends S = {e1, e2})
    (s1 t1 s2 t2 : V) (hs1 : s1 ∈ S) (ht1 : t1 ∉ S) (hs2 : s2 ∈ S) (ht2 : t2 ∉ S)
    (he1 : ends e1 = s(s1, t1)) (he2 : ends e2 = s(s2, t2)) :
    s1 ≠ s2 ∧ 2 ≤ S.card := by
  classical
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    have hS1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨s1, hs1⟩
      omega
    rcases Finset.card_eq_one.mp hS1 with ⟨u, hSu⟩
    have hcut_u : cutEdges ends S = incEdges ends u := by
      rw [hSu]; ext e
      have hnd := hloop e
      generalize hEq : ends e = p at hnd
      induction p using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        rw [mem_cutEdges_iff_of_eq hEq]
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, hEq, Sym2.mem_iff,
          Finset.mem_singleton]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact Or.inl rfl; exact Or.inr rfl
        · rintro (rfl | rfl); exact Or.inl ⟨rfl, hab.symm⟩; exact Or.inr ⟨rfl, hab⟩
    have hcard := hcubic u
    rw [← hcut_u, hcut, Finset.card_pair h12] at hcard
    omega
  refine ⟨?_, hS2⟩
  intro hseq
  subst s2
  -- deg(s1) = 3 and e1, e2 are two distinct edges incident to s1 leaving S, so only 1 edge e3 leaves S \ {s1}
  have he1_inc : e1 ∈ incEdges ends s1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he1]; simp⟩
  have he2_inc : e2 ∈ incEdges ends s1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he2]; simp⟩
  have hrem_card : (((incEdges ends s1).erase e1).erase e2).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, he2_inc⟩),
      Finset.card_erase_of_mem he1_inc, hcubic s1]
  rcases Finset.card_eq_one.mp hrem_card with ⟨e3, he3_eq⟩
  have hcut_er : cutEdges ends (S.erase s1) = {e3} := by
    ext e
    simp only [Finset.mem_singleton]
    have hnd := hloop e
    generalize hEq : ends e = p at hnd
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      rw [mem_cutEdges_iff_of_eq hEq]
      have hne_cross : ∀ x y : V, ends e = s(x, y) → x ∈ S → x ≠ s1 → y ∉ S → False := by
        intro x y hxy hxS hxne hyS
        have hmem : e ∈ cutEdges ends S := (mem_cutEdges_iff_of_eq hxy).mpr (Or.inl ⟨hxS, hyS⟩)
        rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · have h1 := hxy.symm.trans he1; rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hxne rfl; exact ht1 hxS
        · have h2 := hxy.symm.trans he2; rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hxne rfl; exact ht2 hxS
      have hiff_er : e ∈ ((incEdges ends s1).erase e1).erase e2 ↔ e = e3 := by
        rw [he3_eq, Finset.mem_singleton]
      rw [← hiff_er]
      simp only [Finset.mem_erase, incEdges, Finset.mem_filter, Finset.mem_univ, true_and, hEq,
        Sym2.mem_iff]
      constructor
      · rintro (⟨⟨hane, haS⟩, hbn⟩ | ⟨⟨hbne, hbS⟩, han⟩)
        · have hb_eq : b = s1 := by
            by_contra hbne
            have hbS : b ∉ S := fun hbS => hbn ⟨hbne, hbS⟩
            exact hne_cross a b hEq haS hane hbS
          subst b
          have hne2 : e ≠ e2 := by
            intro h; subst e
            have h1 := hEq.symm.trans he2; rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h', _⟩ | ⟨h', _⟩; exact hane h'; exact ht2 (h' ▸ haS)
          have hne1 : e ≠ e1 := by
            intro h; subst e
            have h1 := hEq.symm.trans he1; rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h', _⟩ | ⟨h', _⟩; exact hane h'; exact ht1 (h' ▸ haS)
          exact ⟨hne2, hne1, Or.inr rfl⟩
        · have ha_eq : a = s1 := by
            by_contra hane
            have haS : a ∉ S := fun haS => han ⟨hane, haS⟩
            exact hne_cross b a (hEq.trans Sym2.eq_swap) hbS hbne haS
          subst a
          have hne2 : e ≠ e2 := by
            intro h; subst e
            have h1 := hEq.symm.trans he2; rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, h'⟩ | ⟨_, h'⟩; exact ht2 (h' ▸ hbS); exact hbne h'
          have hne1 : e ≠ e1 := by
            intro h; subst e
            have h1 := hEq.symm.trans he1; rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, h'⟩ | ⟨_, h'⟩; exact ht1 (h' ▸ hbS); exact hbne h'
          exact ⟨hne2, hne1, Or.inl rfl⟩
      · rintro ⟨hne2, hne1, rfl | rfl⟩
        · right
          have hbS : b ∈ S := by
            by_contra hbS
            have hmem : e ∈ cutEdges ends S := (mem_cutEdges_iff_of_eq hEq).mpr (Or.inl ⟨hs1, hbS⟩)
            rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl; exact hne1 rfl; exact hne2 rfl
          exact ⟨⟨hab.symm, hbS⟩, fun h => h.1 rfl⟩
        · left
          have haS : a ∈ S := by
            by_contra haS
            have hmem : e ∈ cutEdges ends S := (mem_cutEdges_iff_of_eq hEq).mpr (Or.inr ⟨hs1, haS⟩)
            rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl; exact hne1 rfl; exact hne2 rfl
          exact ⟨⟨hab, haS⟩, fun h => h.1 rfl⟩
  exact bridgeless_cut_ne_one hbr (S.erase s1) (by rw [hcut_er, Finset.card_singleton])

lemma two_edge_cut_half_bridgeless {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hbr : Bridgeless ends)
    (S : Finset V) (e1 e2 : E) (h12 : e1 ≠ e2) (hcut : cutEdges ends S = {e1, e2})
    (s1 t1 s2 t2 : V) (hs1 : s1 ∈ S) (ht1 : t1 ∉ S) (hs2 : s2 ∈ S) (ht2 : t2 ∉ S)
    (he1 : ends e1 = s(s1, t1)) (he2 : ends e2 = s(s2, t2)) :
    Bridgeless (fun eo : Option {e : E // ∀ w ∈ ends e, w ∈ S} =>
      match eo with
      | none => s(⟨s1, hs1⟩, ⟨s2, hs2⟩)
      | some e => restrictEnds ⟨s1, hs1⟩ ends e) := by
  classical
  let V1 := {x : V // x ∈ S}
  let E1 := Option {e : E // ∀ w ∈ ends e, w ∈ S}
  let ends1 : E1 → Sym2 V1 := fun eo =>
    match eo with
    | none => s(⟨s1, hs1⟩, ⟨s2, hs2⟩)
    | some e => restrictEnds ⟨s1, hs1⟩ ends e
  have hcross_end : ∀ (e : E) (x y : V), ends e = s(x, y) → x ∈ S → y ∉ S →
      (e = e1 ∧ x = s1) ∨ (e = e2 ∧ x = s2) := by
    intro e x y he hx hy
    have hmem : e ∈ cutEdges ends S := (mem_cutEdges_iff_of_eq he).mpr (Or.inl ⟨hx, hy⟩)
    rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have hEq := he.symm.trans he1; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; rfl; exact (ht1 hx).elim
    · right; refine ⟨rfl, ?_⟩
      have hEq := he.symm.trans he2; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; rfl; exact (ht2 hx).elim
  intro eo a b he
  cases eo with
  | none =>
    have hab : s(a.1, b.1) = s(s1, s2) := by
      have h := congrArg (Sym2.map Subtype.val) he
      exact h.symm
    have hpath := hbr e1 s1 t1 he1
    rcases rtg_first_exit (S := fun x => x ∈ S) hpath hs1 ht1 with
      ⟨x, y, hxS, hyS, ⟨e', hne', he'⟩, hrt⟩
    have hx_s2 : x = s2 := by
      rcases hcross_end e' x y he' hxS hyS with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hne' h1).elim
      · exact h2
    subst x
    have hlift : ∀ {p q : V} (hp : p ∈ S) (hq : q ∈ S),
        Relation.ReflTransGen (fun u w => u ∈ S ∧ w ∈ S ∧ AdjAvoid ends (· = e1) u w) p q →
        Relation.ReflTransGen (AdjAvoid ends1 (· = none)) ⟨p, hp⟩ ⟨q, hq⟩ := by
      intro p q hp hq hpq
      induction hpq with
      | refl => exact .refl
      | @tail c d _ hcd ihp =>
        rcases hcd with ⟨hcS, hdS, e0, _, he0⟩
        have hall : ∀ w ∈ ends e0, w ∈ S := by
          intro w hw; rw [he0, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hcS; exact hdS
        refine (ihp hcS).tail ⟨some ⟨e0, hall⟩, Option.some_ne_none _, ?_⟩
        exact (restrictEnds_eq_iff ⟨s1, hs1⟩ ends ⟨e0, hall⟩ ⟨c, hcS⟩ ⟨d, hdS⟩).mpr he0
    have h12_path := hlift hs1 hs2 hrt
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · have ha' : a = ⟨s1, hs1⟩ := Subtype.ext ha1
      have hb' : b = ⟨s2, hs2⟩ := Subtype.ext hb2
      rw [ha', hb']; exact h12_path
    · have ha' : a = ⟨s2, hs2⟩ := Subtype.ext ha2
      have hb' : b = ⟨s1, hs1⟩ := Subtype.ext hb1
      rw [ha', hb']; exact rtg_symm (fun h => adjAvoid_symm ends1 _ h) h12_path
  | some e =>
    have he0 : ends e.1 = s(a.1, b.1) := (restrictEnds_eq_iff _ _ _ _ _).mp he
    have hpath := hbr e.1 a.1 b.1 he0
    have hlift : ∀ {p q : V} (hp : p ∈ S) (hq : q ∈ S),
        Relation.ReflTransGen (fun u w => u ∈ S ∧ w ∈ S ∧ AdjAvoid ends (· = e.1) u w) p q →
        Relation.ReflTransGen (AdjAvoid ends1 (· = some e)) ⟨p, hp⟩ ⟨q, hq⟩ := by
      intro p q hp hq hpq
      induction hpq with
      | refl => exact .refl
      | @tail c d _ hcd ihp =>
        rcases hcd with ⟨hcS, hdS, e0, hne0, he0⟩
        have hall : ∀ w ∈ ends e0, w ∈ S := by
          intro w hw; rw [he0, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hcS; exact hdS
        refine (ihp hcS).tail ⟨some ⟨e0, hall⟩, ?_,
          (restrictEnds_eq_iff ⟨s1, hs1⟩ ends ⟨e0, hall⟩ ⟨c, hcS⟩ ⟨d, hdS⟩).mpr he0⟩
        intro heq; exact hne0 (congrArg Subtype.val (Option.some.inj heq))
    rcases rtg_inside_or_exit_enter (S := fun x => x ∈ S)
        (fun h => adjAvoid_symm ends (· = e.1) h) hpath a.2 b.2 with
      h_in | ⟨⟨x1, y1, hx1, hy1, ⟨e', _, he'⟩, hrt1⟩, ⟨x2, y2, hx2, hy2, ⟨e'', _, he''⟩, hrt2⟩⟩
    · exact hlift a.2 b.2 h_in
    · have hx1_mem : x1 = s1 ∨ x1 = s2 := by
        rcases hcross_end e' x1 y1 he' hx1 hy1 with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
      have hx2_mem : x2 = s1 ∨ x2 = s2 := by
        rcases hcross_end e'' x2 y2 he'' hx2 hy2 with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
      have hmid : Relation.ReflTransGen (AdjAvoid ends1 (· = some e)) ⟨x1, hx1⟩ ⟨x2, hx2⟩ := by
        rcases hx1_mem with rfl | rfl <;> rcases hx2_mem with rfl | rfl
        · exact .refl
        · exact Relation.ReflTransGen.single ⟨none, (Option.some_ne_none e).symm, rfl⟩
        · exact Relation.ReflTransGen.single ⟨none, (Option.some_ne_none e).symm, Sym2.eq_swap⟩
        · exact .refl
      exact ((hlift a.2 hx1 hrt1).trans hmid).trans (hlift hx2 b.2 hrt2)

lemma reduce_two_edge_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (hcubic : ∀ v : V, (incEdges ends v).card = 3)
    (S : Finset V) (hcut2 : (cutEdges ends S).card = 2)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 9 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' → HasNZ4Flow ends' Set.univ)
    (hV10 : Fintype.card V ≤ 10) :
    HasNZ4Flow ends Set.univ := by
  classical
  rcases Finset.card_eq_two.mp hcut2 with ⟨e1, e2, h12, hcut⟩
  have he1_cut : e1 ∈ cutEdges ends S := by rw [hcut]; simp
  have he2_cut : e2 ∈ cutEdges ends S := by rw [hcut]; simp
  rcases mem_cutEdges.mp he1_cut with ⟨⟨s1, hs1, hs1e⟩, ⟨t1, ht1, ht1e⟩⟩
  rcases mem_cutEdges.mp he2_cut with ⟨⟨s2, hs2, hs2e⟩, ⟨t2, ht2, ht2e⟩⟩
  have he1 : ends e1 = s(s1, t1) := by
    generalize hEq : ends e1 = p at hs1e ht1e
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hs1e ht1e
      rcases hs1e with rfl | rfl <;> rcases ht1e with rfl | rfl
      · exact (ht1 hs1).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (ht1 hs1).elim
  have he2 : ends e2 = s(s2, t2) := by
    generalize hEq : ends e2 = p at hs2e ht2e
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hs2e ht2e
      rcases hs2e with rfl | rfl <;> rcases ht2e with rfl | rfl
      · exact (ht2 hs2).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (ht2 hs2).elim
  obtain ⟨hs12, hS2⟩ := two_edge_cut_side_ends_ne hloop hbr hcubic S e1 e2 h12 hcut
    s1 t1 s2 t2 hs1 ht1 hs2 ht2 he1 he2
  let T := Finset.univ \ S
  have hcutT : cutEdges ends T = {e1, e2} := by rw [cutEdges_compl, hcut]
  have ht1T : t1 ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht1⟩
  have ht2T : t2 ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht2⟩
  have hs1T : s1 ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hs1
  have hs2T : s2 ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hs2
  obtain ⟨ht12, hT2⟩ := two_edge_cut_side_ends_ne hloop hbr hcubic T e1 e2 h12 hcutT
    t1 s1 t2 s2 ht1T hs1T ht2T hs2T (he1.trans Sym2.eq_swap) (he2.trans Sym2.eq_swap)
  let V1 := {x : V // x ∈ S}
  let E1 := Option {e : E // ∀ w ∈ ends e, w ∈ S}
  let ends1 : E1 → Sym2 V1 := fun eo =>
    match eo with
    | none => s(⟨s1, hs1⟩, ⟨s2, hs2⟩)
    | some e => restrictEnds ⟨s1, hs1⟩ ends e
  let V2 := {x : V // x ∈ T}
  let E2 := Option {e : E // ∀ w ∈ ends e, w ∈ T}
  let ends2 : E2 → Sym2 V2 := fun eo =>
    match eo with
    | none => s(⟨t1, ht1T⟩, ⟨t2, ht2T⟩)
    | some e => restrictEnds ⟨t1, ht1T⟩ ends e
  have hloop1 : ∀ eo : E1, ¬ (ends1 eo).IsDiag := by
    intro eo; cases eo with
    | none => intro hd; exact hs12 (congrArg Subtype.val (by simpa [ends1, Sym2.mk_isDiag_iff] using hd))
    | some e => exact not_isDiag_restrictEnds _ ends hloop e
  have hloop2 : ∀ eo : E2, ¬ (ends2 eo).IsDiag := by
    intro eo; cases eo with
    | none => intro hd; exact ht12 (congrArg Subtype.val (by simpa [ends2, Sym2.mk_isDiag_iff] using hd))
    | some e => exact not_isDiag_restrictEnds _ ends hloop e
  have hbr1 : Bridgeless ends1 :=
    two_edge_cut_half_bridgeless hbr S e1 e2 h12 hcut s1 t1 s2 t2 hs1 ht1 hs2 ht2 he1 he2
  have hbr2 : Bridgeless ends2 :=
    two_edge_cut_half_bridgeless hbr T e1 e2 h12 hcutT t1 s1 t2 s2 ht1T hs1T ht2T hs2T
      (he1.trans Sym2.eq_swap) (he2.trans Sym2.eq_swap)
  have hV1_card : Fintype.card V1 = S.card := Fintype.card_coe S
  have hV2_card : Fintype.card V2 = T.card := Fintype.card_coe T
  have hST_sum : S.card + T.card = Fintype.card V := by
    have hdisj : Disjoint S T := Finset.disjoint_sdiff
    have hunion : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have he1_not1 : ¬ ∀ w ∈ ends e1, w ∈ S := fun h => ht1 (h t1 (by rw [he1]; simp))
  have he2_not1 : ¬ ∀ w ∈ ends e2, w ∈ S := fun h => ht2 (h t2 (by rw [he2]; simp))
  have he1_not2 : ¬ ∀ w ∈ ends e1, w ∈ T := fun h => hs1T (h s1 (by rw [he1]; simp))
  have he2_not2 : ¬ ∀ w ∈ ends e2, w ∈ T := fun h => hs2T (h s2 (by rw [he2]; simp))
  have hE1_lt : Fintype.card E1 < Fintype.card E := by
    rw [Fintype.card_option, Fintype.card_subtype]
    have hsub : Finset.univ.filter (fun e : E => ∀ w ∈ ends e, w ∈ S) ⊆
        (Finset.univ.erase e1).erase e2 := by
      intro e he
      have hall := (Finset.mem_filter.mp he).2
      refine Finset.mem_erase.mpr ⟨fun h => he2_not1 (h ▸ hall),
        Finset.mem_erase.mpr ⟨fun h => he1_not1 (h ▸ hall), Finset.mem_univ e⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ e2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ] at hle
    have hE2 : 2 ≤ Fintype.card E := by
      have := Finset.card_le_univ (cutEdges ends S); omega
    omega
  have hE2_lt : Fintype.card E2 < Fintype.card E := by
    rw [Fintype.card_option, Fintype.card_subtype]
    have hsub : Finset.univ.filter (fun e : E => ∀ w ∈ ends e, w ∈ T) ⊆
        (Finset.univ.erase e1).erase e2 := by
      intro e he
      have hall := (Finset.mem_filter.mp he).2
      refine Finset.mem_erase.mpr ⟨fun h => he2_not2 (h ▸ hall),
        Finset.mem_erase.mpr ⟨fun h => he1_not2 (h ▸ hall), Finset.mem_univ e⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ e2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ] at hle
    have hE2 : 2 ≤ Fintype.card E := by
      have := Finset.card_le_univ (cutEdges ends S); omega
    omega
  obtain ⟨f1, hnz1, hsum1⟩ := ih V1 E1 ends1 (by omega) (by omega) hloop1 hbr1
  obtain ⟨f2, hnz2, hsum2⟩ := ih V2 E2 ends2 (by omega) (by omega) hloop2 hbr2
  obtain ⟨φ, hφ_zero, hφ_eq⟩ := k4_aut_trans (hnz2 none trivial) (hnz1 none trivial)
  have hpart_e : ∀ e : E, e ≠ e1 → e ≠ e2 →
      (∀ w ∈ ends e, w ∈ S) ∨ (∀ w ∈ ends e, w ∈ T) := by
    intro e h1 h2
    have hnc : e ∉ cutEdges ends S := by rw [hcut, Finset.mem_insert, Finset.mem_singleton]; tauto
    generalize hEq : ends e = p
    induction p using Sym2.ind with
    | _ a b =>
      rw [mem_cutEdges_iff_of_eq hEq] at hnc
      by_cases ha : a ∈ S
      · left; intro w hw; rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl; exact ha; by_contra hb; exact hnc (Or.inl ⟨ha, hb⟩)
      · right; intro w hw; rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb => hnc (Or.inr ⟨hb, ha⟩)⟩
  let f : E → K4 := fun e =>
    if h1 : ∀ w ∈ ends e, w ∈ S then f1 (some ⟨e, h1⟩)
    else if h2 : ∀ w ∈ ends e, w ∈ T then φ (f2 (some ⟨e, h2⟩))
    else f1 none
  refine ⟨f, ?_, ?_⟩
  · intro e _
    by_cases h1 : ∀ w ∈ ends e, w ∈ S
    · simp only [f, dif_pos h1]; exact hnz1 _ trivial
    · by_cases h2 : ∀ w ∈ ends e, w ∈ T
      · simp only [f, dif_neg h1, dif_pos h2]
        intro h0; exact hnz2 _ trivial ((hφ_zero _).mp h0)
      · simp only [f, dif_neg h1, dif_neg h2]; exact hnz1 none trivial
  · intro v
    simp only [Set.mem_univ, ↓reduceIte]
    change ∑ e ∈ incEdges ends v, f e = 0
    have hcross_only : ∀ e : E, (¬ ∀ w ∈ ends e, w ∈ S) → (¬ ∀ w ∈ ends e, w ∈ T) →
        e = e1 ∨ e = e2 := by
      intro e h1 h2; by_contra hne12; push Not at hne12
      rcases hpart_e e hne12.1 hne12.2 with h | h; exact h1 h; exact h2 h
    by_cases hvS : v ∈ S
    · have hv1 := hsum1 ⟨v, hvS⟩
      simp only [Set.mem_univ, ↓reduceIte] at hv1
      have hrest :
          ∑ e ∈ (incEdges ends v).filter (fun e => ∀ w ∈ ends e, w ∈ S), f e =
          ∑ eo ∈ (incEdges ends1 ⟨v, hvS⟩).filter (fun eo => eo ≠ none), f1 eo := by
        refine Finset.sum_bij (fun e he => some ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
        · intro e he
          have hve : v ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_restrictEnds _ _ _ ⟨v, hvS⟩).mpr hve⟩, Option.some_ne_none _⟩
        · intro a _ b _ hab; exact congrArg Subtype.val (Option.some.inj hab)
        · intro eo heo
          rcases Finset.mem_filter.mp heo with ⟨heo_inc, heo_ne⟩
          cases eo with
          | none => exact (heo_ne rfl).elim
          | some e =>
            have hve : v ∈ ends e.1 := (mem_restrictEnds _ _ e ⟨v, hvS⟩).mp (Finset.mem_filter.mp heo_inc).2
            exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, e.2⟩, rfl⟩
        · intro e he
          have h1 : ∀ w ∈ ends e, w ∈ S := (Finset.mem_filter.mp he).2
          simp only [f, dif_pos h1]
      rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends v) (fun e => ∀ w ∈ ends e, w ∈ S), hrest]
      change ∑ eo ∈ incEdges ends1 ⟨v, hvS⟩, f1 eo = 0 at hv1
      rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends1 ⟨v, hvS⟩) (fun eo => eo ≠ none)] at hv1
      rw [← hv1]
      congr 1
      by_cases hvs1 : v = s1
      · subst v
        have hbad : (incEdges ends s1).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ S) = {e1} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨he_inc, hnot1⟩
            have hnot2 : ¬ ∀ w ∈ ends e, w ∈ T := fun h2 => hs1T (h2 s1 (Finset.mem_filter.mp he_inc).2)
            rcases hcross_only e hnot1 hnot2 with he_eq | he_eq
            · exact he_eq
            · have hs1e2 : s1 ∈ ends e2 := he_eq ▸ (Finset.mem_filter.mp he_inc).2
              rw [he2, Sym2.mem_iff] at hs1e2
              rcases hs1e2 with h | h; exact (hs12 h).elim; exact (ht2 (h ▸ hs1)).elim
          · rintro rfl
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he1]; simp⟩, he1_not1⟩
        have hbad' : (incEdges ends1 ⟨s1, hs1⟩).filter (fun eo => ¬ eo ≠ none) = {none} := by
          ext eo; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp [ends1]⟩, h⟩⟩
        rw [hbad, hbad', Finset.sum_singleton, Finset.sum_singleton]
        simp only [f, dif_neg he1_not1, dif_neg he1_not2]
      · by_cases hvs2 : v = s2
        · subst v
          have hbad : (incEdges ends s2).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ S) = {e2} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro ⟨he_inc, hnot1⟩
              have hnot2 : ¬ ∀ w ∈ ends e, w ∈ T := fun h2 => hs2T (h2 s2 (Finset.mem_filter.mp he_inc).2)
              rcases hcross_only e hnot1 hnot2 with he_eq | he_eq
              · have hs2e1 : s2 ∈ ends e1 := he_eq ▸ (Finset.mem_filter.mp he_inc).2
                rw [he1, Sym2.mem_iff] at hs2e1
                rcases hs2e1 with h | h; exact (hs12.symm h).elim; exact (ht1 (h ▸ hs2)).elim
              · exact he_eq
            · rintro rfl
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he2]; simp⟩, he2_not1⟩
          have hbad' : (incEdges ends1 ⟨s2, hs2⟩).filter (fun eo => ¬ eo ≠ none) = {none} := by
            ext eo; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp [ends1]⟩, h⟩⟩
          rw [hbad, hbad', Finset.sum_singleton, Finset.sum_singleton]
          simp only [f, dif_neg he2_not1, dif_neg he2_not2]
        · have hbad : (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ S) = ∅ := by
            ext e; simp only [Finset.notMem_empty, iff_false]
            intro hm; rcases Finset.mem_filter.mp hm with ⟨he_inc, hnot1⟩
            have hve : v ∈ ends e := (Finset.mem_filter.mp he_inc).2
            have hnot2 : ¬ ∀ w ∈ ends e, w ∈ T := fun h2 => (Finset.mem_sdiff.mp (h2 v hve)).2 hvS
            rcases hcross_only e hnot1 hnot2 with rfl | rfl
            · rw [he1, Sym2.mem_iff] at hve; rcases hve with h | h; exact hvs1 h; exact ht1 (h ▸ hvS)
            · rw [he2, Sym2.mem_iff] at hve; rcases hve with h | h; exact hvs2 h; exact ht2 (h ▸ hvS)
          have hbad' : (incEdges ends1 ⟨v, hvS⟩).filter (fun eo => ¬ eo ≠ none) = ∅ := by
            ext eo; simp only [Finset.notMem_empty, iff_false]
            intro hm; rcases Finset.mem_filter.mp hm with ⟨heo_inc, hnot⟩
            have hnone : eo = none := not_not.mp hnot; subst hnone
            have hv12 : (⟨v, hvS⟩ : V1) ∈ s(⟨s1, hs1⟩, ⟨s2, hs2⟩) := (Finset.mem_filter.mp heo_inc).2
            rw [Sym2.mem_iff] at hv12
            rcases hv12 with h | h; exact hvs1 (congrArg Subtype.val h); exact hvs2 (congrArg Subtype.val h)
          rw [hbad, hbad', Finset.sum_empty, Finset.sum_empty]
    · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩
      have hv2_raw := hsum2 ⟨v, hvT⟩
      simp only [Set.mem_univ, ↓reduceIte] at hv2_raw
      change ∑ eo ∈ incEdges ends2 ⟨v, hvT⟩, f2 eo = 0 at hv2_raw
      have hv2 : ∑ eo ∈ incEdges ends2 ⟨v, hvT⟩, φ (f2 eo) = 0 := by
        rw [← map_sum, hv2_raw, map_zero]
      have hrest :
          ∑ e ∈ (incEdges ends v).filter (fun e => ∀ w ∈ ends e, w ∈ T), f e =
          ∑ eo ∈ (incEdges ends2 ⟨v, hvT⟩).filter (fun eo => eo ≠ none), φ (f2 eo) := by
        refine Finset.sum_bij (fun e he => some ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
        · intro e he
          have hve : v ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_restrictEnds _ _ _ ⟨v, hvT⟩).mpr hve⟩, Option.some_ne_none _⟩
        · intro a _ b _ hab; exact congrArg Subtype.val (Option.some.inj hab)
        · intro eo heo
          rcases Finset.mem_filter.mp heo with ⟨heo_inc, heo_ne⟩
          cases eo with
          | none => exact (heo_ne rfl).elim
          | some e =>
            have hve : v ∈ ends e.1 := (mem_restrictEnds _ _ e ⟨v, hvT⟩).mp (Finset.mem_filter.mp heo_inc).2
            exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, e.2⟩, rfl⟩
        · intro e he
          have h2 : ∀ w ∈ ends e, w ∈ T := (Finset.mem_filter.mp he).2
          have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S := fun h1 =>
            hvS (h1 v (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
          simp only [f, dif_neg hnot1, dif_pos h2]
      rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends v) (fun e => ∀ w ∈ ends e, w ∈ T), hrest]
      rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends2 ⟨v, hvT⟩) (fun eo => eo ≠ none)] at hv2
      rw [← hv2]
      congr 1
      by_cases hvt1 : v = t1
      · subst v
        have hbad : (incEdges ends t1).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ T) = {e1} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨he_inc, hnot2⟩
            have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S := fun h1 => ht1 (h1 t1 (Finset.mem_filter.mp he_inc).2)
            rcases hcross_only e hnot1 hnot2 with he_eq | he_eq
            · exact he_eq
            · have ht1e2 : t1 ∈ ends e2 := he_eq ▸ (Finset.mem_filter.mp he_inc).2
              rw [he2, Sym2.mem_iff] at ht1e2
              rcases ht1e2 with h | h; exact (ht1 (h ▸ hs2)).elim; exact (ht12 h).elim
          · rintro rfl
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he1]; simp⟩, he1_not2⟩
        have hbad' : (incEdges ends2 ⟨t1, ht1T⟩).filter (fun eo => ¬ eo ≠ none) = {none} := by
          ext eo; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp [ends2]⟩, h⟩⟩
        rw [hbad, hbad', Finset.sum_singleton, Finset.sum_singleton]
        simp only [f, dif_neg he1_not1, dif_neg he1_not2, hφ_eq]
      · by_cases hvt2 : v = t2
        · subst v
          have hbad : (incEdges ends t2).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ T) = {e2} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro ⟨he_inc, hnot2⟩
              have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S := fun h1 => ht2 (h1 t2 (Finset.mem_filter.mp he_inc).2)
              rcases hcross_only e hnot1 hnot2 with he_eq | he_eq
              · have ht2e1 : t2 ∈ ends e1 := he_eq ▸ (Finset.mem_filter.mp he_inc).2
                rw [he1, Sym2.mem_iff] at ht2e1
                rcases ht2e1 with h | h; exact (ht2 (h ▸ hs1)).elim; exact (ht12.symm h).elim
              · exact he_eq
            · rintro rfl
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he2]; simp⟩, he2_not2⟩
          have hbad' : (incEdges ends2 ⟨t2, ht2T⟩).filter (fun eo => ¬ eo ≠ none) = {none} := by
            ext eo; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp [ends2]⟩, h⟩⟩
          rw [hbad, hbad', Finset.sum_singleton, Finset.sum_singleton]
          simp only [f, dif_neg he2_not1, dif_neg he2_not2, hφ_eq]
        · have hbad : (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∈ T) = ∅ := by
            ext e; simp only [Finset.notMem_empty, iff_false]
            intro hm; rcases Finset.mem_filter.mp hm with ⟨he_inc, hnot2⟩
            have hve : v ∈ ends e := (Finset.mem_filter.mp he_inc).2
            have hnot1 : ¬ ∀ w ∈ ends e, w ∈ S := fun h1 => hvS (h1 v hve)
            rcases hcross_only e hnot1 hnot2 with rfl | rfl
            · rw [he1, Sym2.mem_iff] at hve; rcases hve with h | h; exact hvS (h ▸ hs1); exact hvt1 h
            · rw [he2, Sym2.mem_iff] at hve; rcases hve with h | h; exact hvS (h ▸ hs2); exact hvt2 h
          have hbad' : (incEdges ends2 ⟨v, hvT⟩).filter (fun eo => ¬ eo ≠ none) = ∅ := by
            ext eo; simp only [Finset.notMem_empty, iff_false]
            intro hm; rcases Finset.mem_filter.mp hm with ⟨heo_inc, hnot⟩
            have hnone : eo = none := not_not.mp hnot; subst hnone
            have hv12 : (⟨v, hvT⟩ : V2) ∈ s(⟨t1, ht1T⟩, ⟨t2, ht2T⟩) := (Finset.mem_filter.mp heo_inc).2
            rw [Sym2.mem_iff] at hv12
            rcases hv12 with h | h; exact hvt1 (congrArg Subtype.val h); exact hvt2 (congrArg Subtype.val h)
          rw [hbad, hbad', Finset.sum_empty, Finset.sum_empty]

/-! ### Reduction 8: Triangle contraction in a simple cubic bridgeless graph -/

lemma reduce_triangle {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (hsimple : Function.Injective ends) (hcubic : ∀ v : V, (incEdges ends v).card = 3)
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (euv evw ewu : E) (heuv : ends euv = s(u, v)) (hevw : ends evw = s(v, w))
    (hewu : ends ewu = s(w, u))
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 9 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' → HasNZ4Flow ends' Set.univ)
    (hV10 : Fintype.card V ≤ 10) :
    HasNZ4Flow ends Set.univ := by
  classical
  have hne_uv_vw : euv ≠ evw := fun h => by
    have := heuv.symm.trans (h ▸ hevw); rw [Sym2.eq_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩; exact huv h1; exact hwu h1.symm
  have hne_vw_wu : evw ≠ ewu := fun h => by
    have := hevw.symm.trans (h ▸ hewu); rw [Sym2.eq_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩; exact hvw h1; exact huv h1.symm
  have hne_wu_uv : ewu ≠ euv := fun h => by
    have := hewu.symm.trans (h ▸ heuv); rw [Sym2.eq_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwu h1; exact hvw h1.symm
  let T : Finset V := {u, v, w}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hvw]
  -- Extract unique external edges eu, ev, ew
  have extract_ext : ∀ (x y z : V) (exy exz : E),
      exy ≠ exz → ends exy = s(x, y) → ends exz = s(x, z) →
      ∃ ex : E, incEdges ends x = {ex, exy, exz} ∧ ex ≠ exy ∧ ex ≠ exz := by
    intro x y z exy exz hne h1 h2
    have hm1 : exy ∈ incEdges ends x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; simp⟩
    have hm2 : exz ∈ incEdges ends x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h2]; simp⟩
    have hc : (((incEdges ends x).erase exy).erase exz).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hm2⟩),
        Finset.card_erase_of_mem hm1, hcubic x]
    rcases Finset.card_eq_one.mp hc with ⟨ex, hex_eq⟩
    have hex_in : ex ∈ ((incEdges ends x).erase exy).erase exz := by rw [hex_eq]; simp
    have hne2 : ex ≠ exz := (Finset.mem_erase.mp hex_in).1
    have hne1 : ex ≠ exy := (Finset.mem_erase.mp (Finset.mem_erase.mp hex_in).2).1
    have hex_inc : ex ∈ incEdges ends x := (Finset.mem_erase.mp (Finset.mem_erase.mp hex_in).2).2
    refine ⟨ex, ?_, hne1, hne2⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      by_cases h1' : e = exy
      · exact Or.inr (Or.inl h1')
      · by_cases h2' : e = exz
        · exact Or.inr (Or.inr h2')
        · left
          have : e ∈ ((incEdges ends x).erase exy).erase exz :=
            Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', he⟩⟩
          rwa [hex_eq, Finset.mem_singleton] at this
    · rintro (rfl | rfl | rfl); exact hex_inc; exact hm1; exact hm2
  obtain ⟨eu, hinc_u, heu_uv, heu_wu⟩ := extract_ext u v w euv ewu hne_wu_uv.symm heuv (hewu.trans Sym2.eq_swap)
  obtain ⟨ev, hinc_v, hev_vw, hev_uv⟩ := extract_ext v w u evw euv hne_uv_vw.symm hevw (heuv.trans Sym2.eq_swap)
  obtain ⟨ew, hinc_w, hew_wu, hew_vw⟩ := extract_ext w u v ewu evw hne_vw_wu.symm hewu (hevw.trans Sym2.eq_swap)
  -- None of eu, ev, ew can have both ends in T (by simplicity)
  have hnot_both_T : ∀ e : E, e ≠ euv → e ≠ evw → e ≠ ewu → ¬ (∀ x ∈ ends e, x ∈ T) := by
    intro e h1 h2 h3 hall
    have hnd := hloop e
    generalize hEq : ends e = p at hall hnd
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      have ha : a = u ∨ a = v ∨ a = w := by simpa [T] using hall a (by simp)
      have hb : b = u ∨ b = v ∨ b = w := by simpa [T] using hall b (by simp)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact hab rfl
      · exact h1 (hsimple (hEq.trans heuv.symm))
      · exact h3 (hsimple (hEq.trans (hewu.trans Sym2.eq_swap).symm))
      · exact h1 (hsimple (hEq.trans (heuv.trans Sym2.eq_swap).symm))
      · exact hab rfl
      · exact h2 (hsimple (hEq.trans hevw.symm))
      · exact h3 (hsimple (hEq.trans hewu.symm))
      · exact h2 (hsimple (hEq.trans (hevw.trans Sym2.eq_swap).symm))
      · exact hab rfl
  have hu_eu : u ∈ ends eu := (Finset.mem_filter.mp (show eu ∈ incEdges ends u by rw [hinc_u]; simp)).2
  have hv_ev : v ∈ ends ev := (Finset.mem_filter.mp (show ev ∈ incEdges ends v by rw [hinc_v]; simp)).2
  have hw_ew : w ∈ ends ew := (Finset.mem_filter.mp (show ew ∈ incEdges ends w by rw [hinc_w]; simp)).2
  have heu_vw : eu ≠ evw := by
    intro h; have h1 : u ∈ ends evw := h ▸ hu_eu
    rw [hevw, Sym2.mem_iff] at h1; rcases h1 with h | h; exact huv h; exact hwu h.symm
  have hev_wu : ev ≠ ewu := by
    intro h; have h1 : v ∈ ends ewu := h ▸ hv_ev
    rw [hewu, Sym2.mem_iff] at h1; rcases h1 with h | h; exact hvw h; exact huv h.symm
  have hew_uv : ew ≠ euv := by
    intro h; have h1 : w ∈ ends euv := h ▸ hw_ew
    rw [heuv, Sym2.mem_iff] at h1; rcases h1 with h | h; exact hwu h; exact hvw h.symm
  have heu_ev : eu ≠ ev := by
    intro h
    apply hnot_both_T eu heu_uv heu_vw heu_wu
    have hv_eu : v ∈ ends eu := h ▸ hv_ev
    intro x hx
    generalize hEq : ends eu = p at hu_eu hv_eu hx
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hu_eu hv_eu hx
      rcases hu_eu with rfl | rfl <;> rcases hv_eu with rfl | rfl
      · exact (huv rfl).elim
      · rcases hx with rfl | rfl <;> simp [T]
      · rcases hx with rfl | rfl <;> simp [T]
      · exact (huv rfl).elim
  have hev_ew : ev ≠ ew := by
    intro h
    apply hnot_both_T ev hev_uv hev_vw hev_wu
    have hw_ev : w ∈ ends ev := h ▸ hw_ew
    intro x hx
    generalize hEq : ends ev = p at hv_ev hw_ev hx
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hv_ev hw_ev hx
      rcases hv_ev with rfl | rfl <;> rcases hw_ev with rfl | rfl
      · exact (hvw rfl).elim
      · rcases hx with rfl | rfl <;> simp [T]
      · rcases hx with rfl | rfl <;> simp [T]
      · exact (hvw rfl).elim
  have hew_eu : ew ≠ eu := by
    intro h
    apply hnot_both_T ew hew_uv hew_vw hew_wu
    have hu_ew : u ∈ ends ew := h ▸ hu_eu
    intro x hx
    generalize hEq : ends ew = p at hw_ew hu_ew hx
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hw_ew hu_ew hx
      rcases hw_ew with rfl | rfl <;> rcases hu_ew with rfl | rfl
      · exact (hwu rfl).elim
      · rcases hx with rfl | rfl <;> simp [T]
      · rcases hx with rfl | rfl <;> simp [T]
      · exact (hwu rfl).elim
  -- Build contracted graph G / T
  let V' := Option {x : V // x ∉ T}
  let E' := {e : E // e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu}
  let proj : V → V' := fun x => if hx : x ∉ T then some ⟨x, hx⟩ else none
  let ends' : E' → Sym2 V' := fun e => Sym2.map proj (ends e.1)
  have hloop' : ∀ e : E', ¬ (ends' e).IsDiag := by
    intro e hd
    have hnd := hloop e.1
    generalize hEq : ends e.1 = p at hd hnd
    have hd' : (Sym2.map proj p).IsDiag := by simpa [ends', hEq] using hd
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hpeq : proj a = proj b := by simpa [Sym2.mk_isDiag_iff] using hd'
      by_cases ha : a ∉ T <;> by_cases hb : b ∉ T
      · simp only [proj, dif_pos ha, dif_pos hb] at hpeq
        exact hab (congrArg Subtype.val (Option.some.inj hpeq))
      · simp only [proj, dif_pos ha, dif_neg hb] at hpeq; exact Option.some_ne_none _ hpeq
      · simp only [proj, dif_neg ha, dif_pos hb] at hpeq; exact Option.some_ne_none _ hpeq.symm
      · apply hnot_both_T e.1 e.2.1 e.2.2.1 e.2.2.2
        intro x hx; rw [hEq, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl; exact not_not.mp ha; exact not_not.mp hb
  have hbr' : Bridgeless ends' := by
    intro e p' q' he'
    have hmap_eq : Sym2.map proj (ends e.1) = s(p', q') := he'
    generalize hEq : ends e.1 = p at hmap_eq
    induction p using Sym2.ind with
    | _ a b =>
      have hpath := hbr e.1 a b hEq
      have hlift : ∀ {x y : V}, Relation.ReflTransGen (AdjAvoid ends (· = e.1)) x y →
          Relation.ReflTransGen (AdjAvoid ends' (· = e)) (proj x) (proj y) := by
        intro x y hp
        induction hp with
        | refl => exact .refl
        | @tail c d _ hcd ihp =>
          rcases hcd with ⟨e0, hne0, he0⟩
          by_cases hT0 : e0 = euv ∨ e0 = evw ∨ e0 = ewu
          · have hcd_eq : proj c = proj d := by
              have hboth : c ∈ T ∧ d ∈ T := by
                rcases hT0 with rfl | rfl | rfl
                · have := he0.symm.trans heuv; rw [Sym2.eq_iff] at this
                  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
                · have := he0.symm.trans hevw; rw [Sym2.eq_iff] at this
                  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
                · have := he0.symm.trans hewu; rw [Sym2.eq_iff] at this
                  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
              simp [proj, hboth.1, hboth.2]
            exact hcd_eq ▸ ihp
          · push Not at hT0
            refine ihp.tail ⟨⟨e0, hT0.1, hT0.2.1, hT0.2.2⟩, ?_, ?_⟩
            · intro heq; exact hne0 (congrArg Subtype.val heq)
            · simp only [ends', he0]; rfl
      have hproj_path := hlift hpath
      simp only [Sym2.map_mk, Sym2.eq_iff] at hmap_eq
      rcases hmap_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hproj_path
      · exact rtg_symm (fun h => adjAvoid_symm ends' _ h) hproj_path
  have hV'_card : Fintype.card V' + 2 = Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : V => x ∉ T) = Finset.univ \ T := by
      ext x; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT_card]
    have hV3 : 3 ≤ Fintype.card V := hT_card ▸ Finset.card_le_univ T
    omega
  have hE'_le : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
  obtain ⟨f', hnz', hsum'⟩ := ih V' E' ends' (by omega) (by omega) hloop' hbr'
  let eu' : E' := ⟨eu, heu_uv, heu_vw, heu_wu⟩
  let ev' : E' := ⟨ev, hev_uv, hev_vw, hev_wu⟩
  let ew' : E' := ⟨ew, hew_uv, hew_vw, hew_wu⟩
  have hinc_none : incEdges ends' none = {eu', ev', ew'} := by
    ext e
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hnone
      rcases Sym2.mem_map.mp hnone with ⟨x, hxe, hpx⟩
      have hxT : x ∈ T := by
        by_contra hnt; simp only [proj, dif_pos hnt] at hpx; exact Option.some_ne_none _ hpx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with hxu | hxv | hxw
      · have hm : e.1 ∈ incEdges ends u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu ▸ hxe⟩
        rw [hinc_u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact (e.2.1 h).elim
        · exact (e.2.2.2 h).elim
      · have hm : e.1 ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv ▸ hxe⟩
        rw [hinc_v, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact (e.2.2.1 h).elim
        · exact (e.2.1 h).elim
      · have hm : e.1 ∈ incEdges ends w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw ▸ hxe⟩
        rw [hinc_w, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inr (Or.inr (Subtype.ext h))
        · exact (e.2.2.2 h).elim
        · exact (e.2.2.1 h).elim
    · rintro (rfl | rfl | rfl)
      · exact Sym2.mem_map.mpr ⟨u, hu_eu, by simp [proj, T]⟩
      · exact Sym2.mem_map.mpr ⟨v, hv_ev, by simp [proj, T]⟩
      · exact Sym2.mem_map.mpr ⟨w, hw_ew, by simp [proj, T]⟩
  have habc : f' eu' + f' ev' + f' ew' = 0 := by
    have h0 := hsum' none
    simp only [Set.mem_univ, ↓reduceIte] at h0
    change ∑ e ∈ incEdges ends' none, f' e = 0 at h0
    have hne1 : eu' ≠ ev' := fun h => heu_ev (congrArg Subtype.val h)
    have hne2 : ev' ≠ ew' := fun h => hev_ew (congrArg Subtype.val h)
    have hne3 : ew' ≠ eu' := fun h => hew_eu (congrArg Subtype.val h)
    rw [hinc_none, Finset.sum_insert (by simp [hne1, hne3.symm]), Finset.sum_pair hne2] at h0
    simpa [add_assoc] using h0
  let f : E → K4 := fun e =>
    if h1 : e = euv then f' ew'
    else if h2 : e = evw then f' eu'
    else if h3 : e = ewu then f' ev'
    else f' ⟨e, h1, h2, h3⟩
  refine ⟨f, ?_, ?_⟩
  · intro e _
    by_cases h1 : e = euv
    · simp only [f, dif_pos h1]; exact hnz' ew' trivial
    · by_cases h2 : e = evw
      · simp only [f, dif_neg h1, dif_pos h2]; exact hnz' eu' trivial
      · by_cases h3 : e = ewu
        · simp only [f, dif_neg h1, dif_neg h2, dif_pos h3]; exact hnz' ev' trivial
        · simp only [f, dif_neg h1, dif_neg h2, dif_neg h3]; exact hnz' _ trivial
  · intro x
    simp only [Set.mem_univ, ↓reduceIte]
    change ∑ e ∈ incEdges ends x, f e = 0
    by_cases hxT : x ∈ T
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl
      · rw [hinc_u, Finset.sum_insert (by simp [heu_uv, heu_wu]), Finset.sum_pair hne_wu_uv.symm]
        simp only [f, dif_neg heu_uv, dif_neg heu_vw, dif_neg heu_wu, ↓reduceDIte,
          dif_neg hne_wu_uv, dif_neg hne_vw_wu.symm]
        change f' eu' + (f' ew' + f' ev') = 0
        simpa [add_assoc, add_comm, add_left_comm] using habc
      · rw [hinc_v, Finset.sum_insert (by simp [hev_vw, hev_uv]), Finset.sum_pair hne_uv_vw.symm]
        simp only [f, dif_neg hev_uv, dif_neg hev_vw, dif_neg hev_wu, ↓reduceDIte,
          dif_neg hne_uv_vw.symm]
        change f' ev' + (f' eu' + f' ew') = 0
        simpa [add_assoc, add_comm, add_left_comm] using habc
      · rw [hinc_w, Finset.sum_insert (by simp [hew_wu, hew_vw]), Finset.sum_pair hne_vw_wu.symm]
        simp only [f, dif_neg hew_uv, dif_neg hew_vw, dif_neg hew_wu, ↓reduceDIte,
          dif_neg hne_wu_uv, dif_neg hne_vw_wu.symm, dif_neg hne_uv_vw.symm]
        change f' ew' + (f' ev' + f' eu') = 0
        simpa [add_assoc, add_comm, add_left_comm] using habc
    · have hx' := hsum' (some ⟨x, hxT⟩)
      simp only [Set.mem_univ, ↓reduceIte] at hx'
      refine Eq.trans ?_ hx'
      refine Finset.sum_bij (fun e he => ⟨e, ?_, ?_, ?_⟩) ?_ ?_ ?_ ?_
      · intro h; subst h; have hxe := (Finset.mem_filter.mp he).2
        rw [heuv, Sym2.mem_iff] at hxe; rcases hxe with rfl | rfl <;> exact hxT (by simp [T])
      · intro h; subst h; have hxe := (Finset.mem_filter.mp he).2
        rw [hevw, Sym2.mem_iff] at hxe; rcases hxe with rfl | rfl <;> exact hxT (by simp [T])
      · intro h; subst h; have hxe := (Finset.mem_filter.mp he).2
        rw [hewu, Sym2.mem_iff] at hxe; rcases hxe with rfl | rfl <;> exact hxT (by simp [T])
      · intro e he
        have hxe := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Sym2.mem_map.mpr ⟨x, hxe, by simp [proj, hxT]⟩⟩
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro e' he'
        rcases Sym2.mem_map.mp (Finset.mem_filter.mp he').2 with ⟨y, hye, hpy⟩
        have hy_eq : y = x := by
          by_cases hyT : y ∉ T
          · simp only [proj, dif_pos hyT] at hpy; exact congrArg Subtype.val (Option.some.inj hpy)
          · simp only [proj, dif_neg hyT] at hpy; exact (Option.some_ne_none _ hpy.symm).elim
        subst y
        exact ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hye⟩, Subtype.ext rfl⟩
      · intro e he
        have h1 : e ≠ euv := fun h => hxT (by
          have hxe := (Finset.mem_filter.mp he).2; rw [h, heuv, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl <;> simp [T])
        have h2 : e ≠ evw := fun h => hxT (by
          have hxe := (Finset.mem_filter.mp he).2; rw [h, hevw, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl <;> simp [T])
        have h3 : e ≠ ewu := fun h => hxT (by
          have hxe := (Finset.mem_filter.mp he).2; rw [h, hewu, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl <;> simp [T])
        simp only [f, dif_neg h1, dif_neg h2, dif_neg h3]

/-! ### Reduction 9: 4-cycle reduction in a 3-edge-connected simple cubic triangle-free graph -/

open Classical in
noncomputable def c4Ends {V E : Type} [DecidableEq V] (ends : E → Sym2 V)
    (C4 : Finset V) (w1 w2 w3 w4 : V)
    (hw1 : w1 ∉ C4) (hw2 : w2 ∉ C4) (hw3 : w3 ∉ C4) (hw4 : w4 ∉ C4) :
    Bool ⊕ {e : E // ∀ x ∈ ends e, x ∉ C4} → Sym2 {x : V // x ∉ C4}
  | Sum.inl false => s(⟨w1, hw1⟩, ⟨w2, hw2⟩)
  | Sum.inl true  => s(⟨w3, hw3⟩, ⟨w4, hw4⟩)
  | Sum.inr e     => restrictEnds ⟨w1, hw1⟩ ends e

lemma sym2_exists_pair {α : Type} (p : Sym2 α) : ∃ a b, p = s(a, b) := by
  induction p using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

lemma c4_cut_analysis {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V}
    (h3ec : ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (cutEdges ends S).card)
    (u1 u2 u3 u4 w1 w2 w3 w4 : V)
    (C4 : Finset V) (hC4 : C4 = {u1, u2, u3, u4})
    (hw1 : w1 ∉ C4) (hw2 : w2 ∉ C4) (hw3 : w3 ∉ C4) (hw4 : w4 ∉ C4)
    (ew1 ew2 ew3 ew4 : E)
    (hew1 : ends ew1 = s(u1, w1)) (hew2 : ends ew2 = s(u2, w2))
    (hew3 : ends ew3 = s(u3, w3)) (hew4 : ends ew4 = s(u4, w4))
    (hcut_C4 : cutEdges ends C4 = {ew1, ew2, ew3, ew4})
    (hdisj_ew : ({ew1, ew2, ew3, ew4} : Finset E).card = 4)
    (hnotbr : ¬ Bridgeless (c4Ends ends C4 w1 w2 w3 w4 hw1 hw2 hw3 hw4)) :
    ∃ (e0 : E) (X : Finset V),
      (∀ x ∈ X, x ∉ C4) ∧ (∀ x ∈ ends e0, x ∉ C4) ∧
      w1 ∈ X ∧ w2 ∈ X ∧ w3 ∉ X ∧ w4 ∉ X ∧
      (∀ e : E, (∀ x ∈ ends e, x ∉ C4) → (e ∈ cutEdges ends X ↔ e = e0)) := by
  classical
  let V' := {x : V // x ∉ C4}
  let E' := Bool ⊕ {e : E // ∀ x ∈ ends e, x ∉ C4}
  let ends' := c4Ends ends C4 w1 w2 w3 w4 hw1 hw2 hw3 hw4
  rcases bridge_gives_cut hnotbr with ⟨b, X0, hX0_ne, hX0c_ne, hcut0⟩
  let X : Finset V := X0.map ⟨Subtype.val, Subtype.val_injective⟩
  let Y : Finset V := (Finset.univ \ C4) \ X
  have hX_sub : ∀ x ∈ X, x ∉ C4 := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  have hY_sub : ∀ x ∈ Y, x ∉ C4 := fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
  have hmem_X_iff : ∀ (v : V'), v.1 ∈ X ↔ v ∈ X0 := by
    intro v; simp [X]
  have hX_ne : X.Nonempty := by rcases hX0_ne with ⟨v, hv⟩; exact ⟨v.1, (hmem_X_iff v).mpr hv⟩
  have hY_ne : Y.Nonempty := by
    rcases hX0c_ne with ⟨v, hv⟩
    have hv' : v ∉ X0 := (Finset.mem_sdiff.mp hv).2
    refine ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩, ?_⟩⟩
    exact mt (hmem_X_iff v).mp hv'
  have hu1_C4 : u1 ∈ C4 := by rw [hC4]; simp
  have hXc_ne : (Finset.univ \ X).Nonempty :=
    ⟨u1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hX_sub u1 h hu1_C4⟩⟩
  have hYc_ne : (Finset.univ \ Y).Nonempty :=
    ⟨u1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hY_sub u1 h hu1_C4⟩⟩
  have hXY_iff : ∀ x : V, x ∉ C4 → (x ∈ Y ↔ x ∉ X) := by
    intro x hx; simp [Y, hx]
  let Hcut : Finset E := (cutEdges ends X).filter (fun e => ∀ x ∈ ends e, x ∉ C4)
  have hHcut_sub_b : ∀ e : E, (he : ∀ x ∈ ends e, x ∉ C4) →
      (e ∈ cutEdges ends X ↔ Sum.inr ⟨e, he⟩ ∈ cutEdges ends' X0) := by
    intro e he
    rcases sym2_exists_pair (ends e) with ⟨p1, p2, hEq⟩
    have hp1 : p1 ∉ C4 := he p1 (by rw [hEq]; simp)
    have hp2 : p2 ∉ C4 := he p2 (by rw [hEq]; simp)
    have he' : ends' (Sum.inr ⟨e, he⟩) = s(⟨p1, hp1⟩, ⟨p2, hp2⟩) :=
      (restrictEnds_eq_iff ⟨w1, hw1⟩ ends ⟨e, he⟩ ⟨p1, hp1⟩ ⟨p2, hp2⟩).mpr hEq
    rw [mem_cutEdges_iff_of_eq hEq, mem_cutEdges_iff_of_eq he',
      ← hmem_X_iff ⟨p1, hp1⟩, ← hmem_X_iff ⟨p2, hp2⟩]
  have hHcut_card_le : Hcut.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e1 he1 e2 he2 => ?_
    rcases Finset.mem_filter.mp he1 with ⟨hc1, hall1⟩
    rcases Finset.mem_filter.mp he2 with ⟨hc2, hall2⟩
    have hm1 : (Sum.inr ⟨e1, hall1⟩ : E') ∈ cutEdges ends' X0 := (hHcut_sub_b e1 hall1).mp hc1
    have hm2 : (Sum.inr ⟨e2, hall2⟩ : E') ∈ cutEdges ends' X0 := (hHcut_sub_b e2 hall2).mp hc2
    rw [hcut0, Finset.mem_singleton] at hm1 hm2
    exact congrArg Subtype.val (Sum.inr.inj (hm1.trans hm2.symm))
  -- Any edge in cutEdges ends X with an endpoint in C4 is in cutEdges ends C4 = {ew1, ew2, ew3, ew4}
  let EW : Finset E := {ew1, ew2, ew3, ew4}
  have hX_split : cutEdges ends X ⊆ Hcut ∪ (EW ∩ cutEdges ends X) := by
    intro e he
    by_cases hall : ∀ x ∈ ends e, x ∉ C4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hall⟩)
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, he⟩)
      change e ∈ ({ew1, ew2, ew3, ew4} : Finset E)
      rw [← hcut_C4]
      push Not at hall
      rcases hall with ⟨c, hce, hcC4⟩
      rcases mem_cutEdges.mp he with ⟨⟨a, haX, hae⟩, _⟩
      exact mem_cutEdges.mpr ⟨⟨c, hcC4, hce⟩, ⟨a, hX_sub a haX, hae⟩⟩
  have hY_split : cutEdges ends Y ⊆ Hcut ∪ (EW ∩ cutEdges ends Y) := by
    intro e he
    by_cases hall : ∀ x ∈ ends e, x ∉ C4
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hall⟩)
      rcases sym2_exists_pair (ends e) with ⟨p1, p2, hEq⟩
      have hp1 : p1 ∉ C4 := hall p1 (by rw [hEq]; simp)
      have hp2 : p2 ∉ C4 := hall p2 (by rw [hEq]; simp)
      rw [mem_cutEdges_iff_of_eq hEq] at he ⊢
      rw [hXY_iff p1 hp1, hXY_iff p2 hp2] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨not_not.mp h2, h1⟩
      · exact Or.inl ⟨not_not.mp h2, h1⟩
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, he⟩)
      change e ∈ ({ew1, ew2, ew3, ew4} : Finset E)
      rw [← hcut_C4]
      push Not at hall
      rcases hall with ⟨c, hce, hcC4⟩
      rcases mem_cutEdges.mp he with ⟨⟨a, haY, hae⟩, _⟩
      exact mem_cutEdges.mpr ⟨⟨c, hcC4, hce⟩, ⟨a, hY_sub a haY, hae⟩⟩
  have hEW_disj : Disjoint (EW ∩ cutEdges ends X) (EW ∩ cutEdges ends Y) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    have heEW : e ∈ EW := (Finset.mem_inter.mp h1).1
    have hX_e : e ∈ cutEdges ends X := (Finset.mem_inter.mp h1).2
    have hY_e : e ∈ cutEdges ends Y := (Finset.mem_inter.mp h2).2
    have hcheck : ∀ {u w : V}, u ∈ C4 → w ∉ C4 → ends e = s(u, w) → False := by
      intro u w huC hwC heq
      rw [mem_cutEdges_iff_of_eq heq] at hX_e hY_e
      have huX : u ∉ X := fun h => hX_sub u h huC
      have huY : u ∉ Y := fun h => hY_sub u h huC
      have hwX : w ∈ X := by rcases hX_e with ⟨h, _⟩ | ⟨h, _⟩; exact (huX h).elim; exact h
      have hwY : w ∈ Y := by rcases hY_e with ⟨h, _⟩ | ⟨h, _⟩; exact (huY h).elim; exact h
      exact (Finset.mem_sdiff.mp hwY).2 hwX
    simp only [EW, Finset.mem_insert, Finset.mem_singleton] at heEW
    rcases heEW with rfl | rfl | rfl | rfl
    · exact hcheck (by rw [hC4]; simp) hw1 hew1
    · exact hcheck (by rw [hC4]; simp) hw2 hew2
    · exact hcheck (by rw [hC4]; simp) hw3 hew3
    · exact hcheck (by rw [hC4]; simp) hw4 hew4
  have hEW_sum_le : (EW ∩ cutEdges ends X).card + (EW ∩ cutEdges ends Y).card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hEW_disj]
    have hsub : (EW ∩ cutEdges ends X) ∪ (EW ∩ cutEdges ends Y) ⊆ EW :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    exact (Finset.card_le_card hsub).trans (le_of_eq hdisj_ew)
  have h3X := h3ec X hX_ne hXc_ne
  have h3Y := h3ec Y hY_ne hYc_ne
  have hleX : (cutEdges ends X).card ≤ Hcut.card + (EW ∩ cutEdges ends X).card :=
    (Finset.card_le_card hX_split).trans (Finset.card_union_le _ _)
  have hleY : (cutEdges ends Y).card ≤ Hcut.card + (EW ∩ cutEdges ends Y).card :=
    (Finset.card_le_card hY_split).trans (Finset.card_union_le _ _)
  have hHcut1 : Hcut.card = 1 := by omega
  have hnX2 : (EW ∩ cutEdges ends X).card = 2 := by omega
  rcases Finset.card_eq_one.mp hHcut1 with ⟨e0, he0_eq⟩
  have he0_mem : e0 ∈ Hcut := by rw [he0_eq]; simp
  rcases Finset.mem_filter.mp he0_mem with ⟨he0_cutX, he0_out⟩
  have hb_eq : b = Sum.inr ⟨e0, he0_out⟩ := by
    have hm : (Sum.inr ⟨e0, he0_out⟩ : E') ∈ cutEdges ends' X0 := (hHcut_sub_b e0 he0_out).mp he0_cutX
    rw [hcut0, Finset.mem_singleton] at hm
    exact hm.symm
  -- Neither Sum.inl false nor Sum.inl true is in cutEdges ends' X0
  have h12_same : w1 ∈ X ↔ w2 ∈ X := by
    have hnot : (Sum.inl false : E') ∉ cutEdges ends' X0 := by
      rw [hcut0, hb_eq, Finset.mem_singleton]; exact Sum.inl_ne_inr
    rw [mem_cutEdges_iff_of_eq (ends := ends') (a := ⟨w1, hw1⟩) (b := ⟨w2, hw2⟩) rfl] at hnot
    rw [← hmem_X_iff ⟨w1, hw1⟩, ← hmem_X_iff ⟨w2, hw2⟩] at hnot
    exact ⟨fun h1 => by by_contra h2; exact hnot (Or.inl ⟨h1, h2⟩),
           fun h2 => by by_contra h1; exact hnot (Or.inr ⟨h2, h1⟩)⟩
  have h34_same : w3 ∈ X ↔ w4 ∈ X := by
    have hnot : (Sum.inl true : E') ∉ cutEdges ends' X0 := by
      rw [hcut0, hb_eq, Finset.mem_singleton]; exact Sum.inl_ne_inr
    rw [mem_cutEdges_iff_of_eq (ends := ends') (a := ⟨w3, hw3⟩) (b := ⟨w4, hw4⟩) rfl] at hnot
    rw [← hmem_X_iff ⟨w3, hw3⟩, ← hmem_X_iff ⟨w4, hw4⟩] at hnot
    exact ⟨fun h3 => by by_contra h4; exact hnot (Or.inl ⟨h3, h4⟩),
           fun h4 => by by_contra h3; exact hnot (Or.inr ⟨h4, h3⟩)⟩
  -- Membership of `ew1..ew4` in `cutEdges ends X` corresponds to `w1..w4 ∈ X`
  have hew_cutX : ∀ {e : E} {u w : V}, u ∈ C4 → ends e = s(u, w) → (e ∈ cutEdges ends X ↔ w ∈ X) := by
    intro e u w huC heq
    rw [mem_cutEdges_iff_of_eq heq]
    have huX : u ∉ X := fun h => hX_sub u h huC
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact (huX h).elim; exact h
    · intro hw; exact Or.inr ⟨hw, huX⟩
  have h1X := hew_cutX (u := u1) (w := w1) (by rw [hC4]; simp) hew1
  have h2X := hew_cutX (u := u2) (w := w2) (by rw [hC4]; simp) hew2
  have h3X' := hew_cutX (u := u3) (w := w3) (by rw [hC4]; simp) hew3
  have h4X := hew_cutX (u := u4) (w := w4) (by rw [hC4]; simp) hew4
  have hnot_all_same : ¬ (w1 ∈ X ↔ w3 ∈ X) := by
    intro h13
    by_cases hw1X : w1 ∈ X
    · have hw2X : w2 ∈ X := h12_same.mp hw1X
      have hw3X : w3 ∈ X := h13.mp hw1X
      have hw4X : w4 ∈ X := h34_same.mp hw3X
      have heq_EW : EW ∩ cutEdges ends X = EW := by
        refine Finset.inter_eq_left.mpr fun e he => ?_
        simp only [EW, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact h1X.mpr hw1X
        · exact h2X.mpr hw2X
        · exact h3X'.mpr hw3X
        · exact h4X.mpr hw4X
      rw [heq_EW, hdisj_ew] at hnX2; omega
    · have hw2X : w2 ∉ X := mt h12_same.mpr hw1X
      have hw3X : w3 ∉ X := mt h13.mpr hw1X
      have hw4X : w4 ∉ X := mt h34_same.mpr hw3X
      have hemp : EW ∩ cutEdges ends X = ∅ := by
        ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro he
        simp only [EW, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact mt h1X.mp hw1X
        · exact mt h2X.mp hw2X
        · exact mt h3X'.mp hw3X
        · exact mt h4X.mp hw4X
      rw [hemp, Finset.card_empty] at hnX2; omega
  have hX_uniq : ∀ e : E, (∀ x ∈ ends e, x ∉ C4) → (e ∈ cutEdges ends X ↔ e = e0) := by
    intro e hall
    have : e ∈ Hcut ↔ e = e0 := by rw [he0_eq, Finset.mem_singleton]
    rw [← this, Finset.mem_filter]
    exact ⟨fun h => ⟨h, hall⟩, fun h => h.1⟩
  by_cases hw1X : w1 ∈ X
  · have hw2X : w2 ∈ X := h12_same.mp hw1X
    have hw3X : w3 ∉ X := fun h => hnot_all_same ⟨fun _ => h, fun _ => hw1X⟩
    have hw4X : w4 ∉ X := mt h34_same.mpr hw3X
    exact ⟨e0, X, hX_sub, he0_out, hw1X, hw2X, hw3X, hw4X, hX_uniq⟩
  · have hw2X : w2 ∉ X := mt h12_same.mpr hw1X
    have hw3X : w3 ∈ X := by by_contra h; exact hnot_all_same ⟨fun h1 => (hw1X h1).elim, fun h3 => (h h3).elim⟩
    have hw4X : w4 ∈ X := h34_same.mp hw3X
    refine ⟨e0, Y, hY_sub, he0_out, (hXY_iff w1 hw1).mpr hw1X, (hXY_iff w2 hw2).mpr hw2X,
      fun h => ((hXY_iff w3 hw3).mp h) hw3X, fun h => ((hXY_iff w4 hw4).mp h) hw4X, ?_⟩
    intro e hall
    rw [← hX_uniq e hall]
    rcases sym2_exists_pair (ends e) with ⟨p1, p2, hEq⟩
    have hp1 : p1 ∉ C4 := hall p1 (by rw [hEq]; simp)
    have hp2 : p2 ∉ C4 := hall p2 (by rw [hEq]; simp)
    rw [mem_cutEdges_iff_of_eq hEq, mem_cutEdges_iff_of_eq hEq, hXY_iff p1 hp1, hXY_iff p2 hp2]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨not_not.mp h2, h1⟩
      · exact Or.inl ⟨not_not.mp h2, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨h2, not_not.mpr h1⟩
      · exact Or.inl ⟨h2, not_not.mpr h1⟩

lemma c4_lift_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V}
    (u1 u2 u3 u4 w1 w2 w3 w4 : V)
    (C4 : Finset V) (hC4 : C4 = {u1, u2, u3, u4})
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu14 : u1 ≠ u4)
    (hu23 : u2 ≠ u3) (hu24 : u2 ≠ u4) (hu34 : u3 ≠ u4)
    (hw1 : w1 ∉ C4) (hw2 : w2 ∉ C4) (hw3 : w3 ∉ C4) (hw4 : w4 ∉ C4)
    (hw12 : w1 ≠ w2) (hw34 : w3 ≠ w4)
    (e12 e23 e34 e41 ew1 ew2 ew3 ew4 : E)
    (he12 : ends e12 = s(u1, u2)) (he23 : ends e23 = s(u2, u3))
    (he34 : ends e34 = s(u3, u4)) (he41 : ends e41 = s(u4, u1))
    (hew1 : ends ew1 = s(u1, w1)) (hew2 : ends ew2 = s(u2, w2))
    (hew3 : ends ew3 = s(u3, w3)) (hew4 : ends ew4 = s(u4, w4))
    (hinc1 : incEdges ends u1 = {ew1, e12, e41})
    (hinc2 : incEdges ends u2 = {ew2, e12, e23})
    (hinc3 : incEdges ends u3 = {ew3, e23, e34})
    (hinc4 : incEdges ends u4 = {ew4, e34, e41})
    (hflow' : HasNZ4Flow (c4Ends ends C4 w1 w2 w3 w4 hw1 hw2 hw3 hw4) Set.univ) :
    HasNZ4Flow ends Set.univ := by
  classical
  let ends' := c4Ends ends C4 w1 w2 w3 w4 hw1 hw2 hw3 hw4
  rcases hflow' with ⟨f', hnz', hsum'⟩
  have ha : f' (Sum.inl false) ≠ 0 := hnz' (Sum.inl false) trivial
  have hb : f' (Sum.inl true) ≠ 0 := hnz' (Sum.inl true) trivial
  rcases k4_c4_fill (f' (Sum.inl false)) (f' (Sum.inl true)) ha hb with
    ⟨x, y, z, hx, hy, hz, haxy, hbyz⟩
  -- Helper: distinctness of the 8 edges from their endpoints
  have hsym_ne : ∀ {e a : E} {p q r t : V}, ends e = s(p, q) → ends a = s(r, t) →
      s(p, q) ≠ s(r, t) → e ≠ a := fun h1 h2 hne h => hne (h1.symm.trans (h ▸ h2))
  have h12_41 : e12 ≠ e41 := hsym_ne he12 he41 (by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hu14 h1; exact hu24 h2)
  have h12_23 : e12 ≠ e23 := hsym_ne he12 he23 (by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu12 h1; exact hu13 h1)
  have h23_34 : e23 ≠ e34 := hsym_ne he23 he34 (by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu23 h1; exact hu24 h1)
  have h34_41 : e34 ≠ e41 := hsym_ne he34 he41 (by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu34 h1; exact hu13 h1.symm)
  have h12_34 : e12 ≠ e34 := hsym_ne he12 he34 (by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu13 h1; exact hu14 h1)
  have h23_41 : e23 ≠ e41 := hsym_ne he23 he41 (by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu24 h1; exact hu12 h1.symm)
  have hne_ew_cyc : ∀ {ew ec : E} {u w p q : V}, ends ew = s(u, w) → ends ec = s(p, q) →
      w ∉ C4 → p ∈ C4 → q ∈ C4 → ew ≠ ec := by
    intro ew ec u w p q h1 h2 hw hp hq heq
    have hEq := h1.symm.trans (heq ▸ h2); rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hw hq; exact hw hp
  have hu1C : u1 ∈ C4 := by rw [hC4]; simp
  have hu2C : u2 ∈ C4 := by rw [hC4]; simp
  have hu3C : u3 ∈ C4 := by rw [hC4]; simp
  have hu4C : u4 ∈ C4 := by rw [hC4]; simp
  have hew_ne_ew : ∀ {ea eb : E} {ua ub wa wb : V}, ends ea = s(ua, wa) → ends eb = s(ub, wb) →
      ua ∈ C4 → ub ∈ C4 → wa ∉ C4 → wb ∉ C4 → ua ≠ ub → ea ≠ eb := by
    intro ea eb ua ub wa wb h1 h2 hua hub hwa hwb huab heq
    have hEq := h1.symm.trans (heq ▸ h2); rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact huab h; exact hwb (h ▸ hua)
  have hew1_2 : ew1 ≠ ew2 := hew_ne_ew hew1 hew2 hu1C hu2C hw1 hw2 hu12
  have hew1_3 : ew1 ≠ ew3 := hew_ne_ew hew1 hew3 hu1C hu3C hw1 hw3 hu13
  have hew1_4 : ew1 ≠ ew4 := hew_ne_ew hew1 hew4 hu1C hu4C hw1 hw4 hu14
  have hew2_3 : ew2 ≠ ew3 := hew_ne_ew hew2 hew3 hu2C hu3C hw2 hw3 hu23
  have hew2_4 : ew2 ≠ ew4 := hew_ne_ew hew2 hew4 hu2C hu4C hw2 hw4 hu24
  have hew3_4 : ew3 ≠ ew4 := hew_ne_ew hew3 hew4 hu3C hu4C hw3 hw4 hu34
  let f : E → K4 := fun e =>
    if h : ∀ v ∈ ends e, v ∉ C4 then f' (Sum.inr ⟨e, h⟩)
    else if e = ew1 ∨ e = ew2 then f' (Sum.inl false)
    else if e = ew3 ∨ e = ew4 then f' (Sum.inl true)
    else if e = e12 then x
    else if e = e23 ∨ e = e41 then y
    else z
  have hnotH : ∀ {e : E} {u : V}, u ∈ C4 → u ∈ ends e → ¬ ∀ v ∈ ends e, v ∉ C4 :=
    fun hu hmem hall => hall _ hmem hu
  have hf_ew1 : f ew1 = f' (Sum.inl false) := by
    simp only [f, dif_neg (hnotH hu1C (by rw [hew1]; simp)), true_or, ↓reduceIte]
  have hf_ew2 : f ew2 = f' (Sum.inl false) := by
    simp only [f, dif_neg (hnotH hu2C (by rw [hew2]; simp)), or_true, ↓reduceIte]
  have hf_ew3 : f ew3 = f' (Sum.inl true) := by
    simp only [f, dif_neg (hnotH hu3C (by rw [hew3]; simp)),
      if_neg (fun h => Or.elim h hew1_3.symm hew2_3.symm), true_or, ↓reduceIte]
  have hf_ew4 : f ew4 = f' (Sum.inl true) := by
    simp only [f, dif_neg (hnotH hu4C (by rw [hew4]; simp)),
      if_neg (fun h => Or.elim h hew1_4.symm hew2_4.symm), or_true, ↓reduceIte]
  have hf_e12 : f e12 = x := by
    have h1 : e12 ≠ ew1 := (hne_ew_cyc hew1 he12 hw1 hu1C hu2C).symm
    have h2 : e12 ≠ ew2 := (hne_ew_cyc hew2 he12 hw2 hu1C hu2C).symm
    have h3 : e12 ≠ ew3 := (hne_ew_cyc hew3 he12 hw3 hu1C hu2C).symm
    have h4 : e12 ≠ ew4 := (hne_ew_cyc hew4 he12 hw4 hu1C hu2C).symm
    simp only [f, dif_neg (hnotH hu1C (by rw [he12]; simp)),
      if_neg (fun h => Or.elim h h1 h2), if_neg (fun h => Or.elim h h3 h4), ↓reduceIte]
  have hf_e23 : f e23 = y := by
    have h1 : e23 ≠ ew1 := (hne_ew_cyc hew1 he23 hw1 hu2C hu3C).symm
    have h2 : e23 ≠ ew2 := (hne_ew_cyc hew2 he23 hw2 hu2C hu3C).symm
    have h3 : e23 ≠ ew3 := (hne_ew_cyc hew3 he23 hw3 hu2C hu3C).symm
    have h4 : e23 ≠ ew4 := (hne_ew_cyc hew4 he23 hw4 hu2C hu3C).symm
    simp only [f, dif_neg (hnotH hu2C (by rw [he23]; simp)),
      if_neg (fun h => Or.elim h h1 h2), if_neg (fun h => Or.elim h h3 h4),
      if_neg h12_23.symm, true_or, ↓reduceIte]
  have hf_e41 : f e41 = y := by
    have h1 : e41 ≠ ew1 := (hne_ew_cyc hew1 he41 hw1 hu4C hu1C).symm
    have h2 : e41 ≠ ew2 := (hne_ew_cyc hew2 he41 hw2 hu4C hu1C).symm
    have h3 : e41 ≠ ew3 := (hne_ew_cyc hew3 he41 hw3 hu4C hu1C).symm
    have h4 : e41 ≠ ew4 := (hne_ew_cyc hew4 he41 hw4 hu4C hu1C).symm
    simp only [f, dif_neg (hnotH hu4C (by rw [he41]; simp)),
      if_neg (fun h => Or.elim h h1 h2), if_neg (fun h => Or.elim h h3 h4),
      if_neg h12_41.symm, or_true, ↓reduceIte]
  have hf_e34 : f e34 = z := by
    have h1 : e34 ≠ ew1 := (hne_ew_cyc hew1 he34 hw1 hu3C hu4C).symm
    have h2 : e34 ≠ ew2 := (hne_ew_cyc hew2 he34 hw2 hu3C hu4C).symm
    have h3 : e34 ≠ ew3 := (hne_ew_cyc hew3 he34 hw3 hu3C hu4C).symm
    have h4 : e34 ≠ ew4 := (hne_ew_cyc hew4 he34 hw4 hu3C hu4C).symm
    simp only [f, dif_neg (hnotH hu3C (by rw [he34]; simp)),
      if_neg (fun h => Or.elim h h1 h2), if_neg (fun h => Or.elim h h3 h4),
      if_neg h12_34.symm, if_neg (fun h => Or.elim h h23_34.symm h34_41)]
  refine ⟨f, ?_, ?_⟩
  · intro e _
    by_cases h : ∀ v ∈ ends e, v ∉ C4
    · simp only [f, dif_pos h]; exact hnz' _ trivial
    · simp only [f, dif_neg h]
      split_ifs <;> assumption
  · intro v
    simp only [Set.mem_univ, ↓reduceIte]
    change ∑ e ∈ incEdges ends v, f e = 0
    by_cases hvC : v ∈ C4
    · rw [hC4] at hvC; simp only [Finset.mem_insert, Finset.mem_singleton] at hvC
      rcases hvC with rfl | rfl | rfl | rfl
      · rw [hinc1, Finset.sum_insert (by simp [hne_ew_cyc hew1 he12 hw1 hu1C hu2C,
          hne_ew_cyc hew1 he41 hw1 hu4C hu1C]), Finset.sum_pair h12_41, hf_ew1, hf_e12, hf_e41]
        simpa [add_assoc] using haxy
      · rw [hinc2, Finset.sum_insert (by simp [hne_ew_cyc hew2 he12 hw2 hu1C hu2C,
          hne_ew_cyc hew2 he23 hw2 hu2C hu3C]), Finset.sum_pair h12_23, hf_ew2, hf_e12, hf_e23]
        simpa [add_assoc] using haxy
      · rw [hinc3, Finset.sum_insert (by simp [hne_ew_cyc hew3 he23 hw3 hu2C hu3C,
          hne_ew_cyc hew3 he34 hw3 hu3C hu4C]), Finset.sum_pair h23_34, hf_ew3, hf_e23, hf_e34]
        simpa [add_assoc] using hbyz
      · rw [hinc4, Finset.sum_insert (by simp [hne_ew_cyc hew4 he34 hw4 hu3C hu4C,
          hne_ew_cyc hew4 he41 hw4 hu4C hu1C]), Finset.sum_pair h34_41, hf_ew4, hf_e34, hf_e41]
        simpa [add_assoc, add_comm, add_left_comm] using hbyz
    · have hv' := hsum' ⟨v, hvC⟩
      simp only [Set.mem_univ, ↓reduceIte] at hv'
      change ∑ eo ∈ incEdges ends' ⟨v, hvC⟩, f' eo = 0 at hv'
      have hrest :
          ∑ e ∈ (incEdges ends v).filter (fun e => ∀ w ∈ ends e, w ∉ C4), f e =
          ∑ eo ∈ (incEdges ends' ⟨v, hvC⟩).filter (fun eo => eo.isRight), f' eo := by
        refine Finset.sum_bij (fun e he => Sum.inr ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
        · intro e he
          have hve : v ∈ ends e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_restrictEnds _ _ _ ⟨v, hvC⟩).mpr hve⟩, rfl⟩
        · intro a _ b _ hab; exact congrArg Subtype.val (Sum.inr.inj hab)
        · intro eo heo
          rcases Finset.mem_filter.mp heo with ⟨heo_inc, heo_r⟩
          cases eo with
          | inl _ => simp at heo_r
          | inr e =>
            have hve : v ∈ ends e.1 := (mem_restrictEnds _ _ e ⟨v, hvC⟩).mp (Finset.mem_filter.mp heo_inc).2
            exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, e.2⟩, rfl⟩
        · intro e he
          simp only [f, dif_pos (Finset.mem_filter.mp he).2]
      rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends v) (fun e => ∀ w ∈ ends e, w ∉ C4), hrest]
      rw [← Finset.sum_filter_add_sum_filter_not (incEdges ends' ⟨v, hvC⟩) (fun eo => eo.isRight)] at hv'
      rw [← hv']
      congr 1
      -- Both remaining sums equal (if v = w1 ∨ v = w2 then f' (inl false) else 0) + (if v = w3 ∨ v = w4 then f' (inl true) else 0)
      have hnot_H_ew : ∀ e ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4),
          e = ew1 ∨ e = ew2 ∨ e = ew3 ∨ e = ew4 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨he_inc, hnotH'⟩
        have hve : v ∈ ends e := (Finset.mem_filter.mp he_inc).2
        push Not at hnotH'
        rcases hnotH' with ⟨c, hce, hcC4⟩
        rw [hC4] at hcC4; simp only [Finset.mem_insert, Finset.mem_singleton] at hcC4
        have hnot_cyc : ∀ ec p q, ends ec = s(p, q) → p ∈ C4 → q ∈ C4 → e ≠ ec := by
          intro ec p q hec hp hq heq
          have hv_in : v ∈ s(p, q) := hec ▸ (heq ▸ hve)
          rw [Sym2.mem_iff] at hv_in; rcases hv_in with rfl | rfl; exact hvC hp; exact hvC hq
        rcases hcC4 with hc1 | hc2 | hc3 | hc4
        · have hm : e ∈ incEdges ends u1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1 ▸ hce⟩
          rw [hinc1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact Or.inl h
          · exact (hnot_cyc e12 u1 u2 he12 hu1C hu2C h).elim
          · exact (hnot_cyc e41 u4 u1 he41 hu4C hu1C h).elim
        · have hm : e ∈ incEdges ends u2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2 ▸ hce⟩
          rw [hinc2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact Or.inr (Or.inl h)
          · exact (hnot_cyc e12 u1 u2 he12 hu1C hu2C h).elim
          · exact (hnot_cyc e23 u2 u3 he23 hu2C hu3C h).elim
        · have hm : e ∈ incEdges ends u3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3 ▸ hce⟩
          rw [hinc3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact (hnot_cyc e23 u2 u3 he23 hu2C hu3C h).elim
          · exact (hnot_cyc e34 u3 u4 he34 hu3C hu4C h).elim
        · have hm : e ∈ incEdges ends u4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc4 ▸ hce⟩
          rw [hinc4, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact (hnot_cyc e34 u3 u4 he34 hu3C hu4C h).elim
          · exact (hnot_cyc e41 u4 u1 he41 hu4C hu1C h).elim
      have hLHS :
          ∑ e ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4), f e =
          (if v = w1 ∨ v = w2 then f' (Sum.inl false) else 0) +
          (if v = w3 ∨ v = w4 then f' (Sum.inl true) else 0) := by
        have hsub : (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4) ⊆ {ew1, ew2, ew3, ew4} := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hnot_H_ew e he
        have hsum4 :
            ∑ e ∈ ({ew1, ew2, ew3, ew4} : Finset E),
              (if e ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4) then f e else 0) =
            (if ew1 ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4) then f ew1 else 0) +
            ((if ew2 ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4) then f ew2 else 0) +
            ((if ew3 ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4) then f ew3 else 0) +
             (if ew4 ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4) then f ew4 else 0))) := by
          rw [Finset.sum_insert (by simp [hew1_2, hew1_3, hew1_4]),
            Finset.sum_insert (by simp [hew2_3, hew2_4]),
            Finset.sum_pair hew3_4]
        -- Rewrite directly via `Finset.sum_filter` indicator
        have hmem_ew : ∀ {ew : E} {u w : V}, u ∈ C4 → ends ew = s(u, w) →
            (ew ∈ (incEdges ends v).filter (fun e => ¬ ∀ x ∈ ends e, x ∉ C4) ↔ v = w) := by
          intro ew u w huC hew
          simp only [Finset.mem_filter, incEdges, Finset.mem_univ, true_and, hew, Sym2.mem_iff]
          constructor
          · rintro ⟨rfl | rfl, _⟩; exact (hvC huC).elim; rfl
          · rintro rfl; exact ⟨Or.inr rfl, fun h => h u (Or.inl rfl) huC⟩
        have h1 := hmem_ew hu1C hew1
        have h2 := hmem_ew hu2C hew2
        have h3 := hmem_ew hu3C hew3
        have h4 := hmem_ew hu4C hew4
        have hgoal_eq :
            ∑ e ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4), f e =
            ∑ e ∈ ({ew1, ew2, ew3, ew4} : Finset E),
              (if e ∈ (incEdges ends v).filter (fun e => ¬ ∀ w ∈ ends e, w ∉ C4) then f e else 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e
          exact ⟨fun h => Finset.mem_filter.mpr ⟨hsub h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
        have hpair : ∀ (p q : V) (c : K4), p ≠ q →
            (if v = p then c else 0) + (if v = q then c else 0) =
            if v = p ∨ v = q then c else 0 := by
          intro p q c hpq
          by_cases h1 : v = p <;> by_cases h2 : v = q
          · exact (hpq (h1.symm.trans h2)).elim
          · rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), add_zero]
          · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add]
          · rw [if_neg h1, if_neg h2, if_neg (fun h => h.elim h1 h2), add_zero]
        rw [hgoal_eq, hsum4]
        simp only [h1, h2, h3, h4, hf_ew1, hf_ew2, hf_ew3, hf_ew4]
        rw [← add_assoc, hpair w1 w2 _ hw12, hpair w3 w4 _ hw34]
      have hRHS :
          ∑ eo ∈ (incEdges ends' ⟨v, hvC⟩).filter (fun eo => ¬ eo.isRight), f' eo =
          (if v = w1 ∨ v = w2 then f' (Sum.inl false) else 0) +
          (if v = w3 ∨ v = w4 then f' (Sum.inl true) else 0) := by
        have hsub' : (incEdges ends' ⟨v, hvC⟩).filter (fun eo => ¬ eo.isRight) ⊆
            {Sum.inl false, Sum.inl true} := by
          intro eo heo
          rcases Finset.mem_filter.mp heo with ⟨_, hnotr⟩
          cases eo with
          | inl b => cases b <;> simp
          | inr _ => simp at hnotr
        have hgoal_eq :
            ∑ eo ∈ (incEdges ends' ⟨v, hvC⟩).filter (fun eo => ¬ eo.isRight), f' eo =
            ∑ eo ∈ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ {e : E // ∀ x ∈ ends e, x ∉ C4})),
              (if eo ∈ (incEdges ends' ⟨v, hvC⟩).filter (fun eo => ¬ eo.isRight) then f' eo else 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext eo
          exact ⟨fun h => Finset.mem_filter.mpr ⟨hsub' h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
        rw [hgoal_eq, Finset.sum_pair (by simp)]
        have hf_iff : (Sum.inl false ∈ (incEdges ends' ⟨v, hvC⟩).filter (fun eo => ¬ eo.isRight)) ↔
            (v = w1 ∨ v = w2) := by
          rw [Finset.mem_filter, incEdges, Finset.mem_filter]
          simp [ends', c4Ends]
        have ht_iff : (Sum.inl true ∈ (incEdges ends' ⟨v, hvC⟩).filter (fun eo => ¬ eo.isRight)) ↔
            (v = w3 ∨ v = w4) := by
          rw [Finset.mem_filter, incEdges, Finset.mem_filter]
          simp [ends', c4Ends]
        simp only [hf_iff, ht_iff]
      rw [hLHS, hRHS]

lemma reduce_c4 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : Function.Injective ends) (hcubic : ∀ v : V, (incEdges ends v).card = 3)
    (h3ec : ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (cutEdges ends S).card)
    (htri : ∀ a b c : V, a ≠ b → b ≠ c → c ≠ a →
      ¬ ((∃ e, ends e = s(a, b)) ∧ (∃ e, ends e = s(b, c)) ∧ (∃ e, ends e = s(c, a))))
    (u1 u2 u3 u4 : V)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu14 : u1 ≠ u4)
    (hu23 : u2 ≠ u3) (hu24 : u2 ≠ u4) (hu34 : u3 ≠ u4)
    (e12 e23 e34 e41 : E)
    (he12 : ends e12 = s(u1, u2)) (he23 : ends e23 = s(u2, u3))
    (he34 : ends e34 = s(u3, u4)) (he41 : ends e41 = s(u4, u1))
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ 9 →
      (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' → HasNZ4Flow ends' Set.univ)
    (hV10 : Fintype.card V ≤ 10) :
    HasNZ4Flow ends Set.univ := by
  classical
  let C4 : Finset V := {u1, u2, u3, u4}
  have hC4_card : C4.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hu12, hu13, hu14]),
      Finset.card_insert_of_notMem (by simp [hu23, hu24]), Finset.card_pair hu34]
  -- Extract unique external edge and external neighbor for each vertex of `C4`
  have extract_ext : ∀ (u p q r : V) (ep eq epr : E),
      u ≠ p → u ≠ q → u ≠ r → p ≠ q → p ≠ r →
      C4 = {u, p, q, r} → ends ep = s(u, p) → ends eq = s(u, q) → ends epr = s(p, r) →
      ∃ (ew : E) (w : V), incEdges ends u = {ew, ep, eq} ∧ ends ew = s(u, w) ∧ w ∉ C4 := by
    intro u p q r ep eq epr hup huq hur hpq hpr hC4' hep heq hepr
    have hne : ep ≠ eq := fun h => by
      have := hep.symm.trans (h ▸ heq); rw [Sym2.eq_iff] at this
      rcases this with ⟨_, h1⟩ | ⟨h1, _⟩; exact hpq h1; exact huq h1
    have hmp : ep ∈ incEdges ends u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hep]; simp⟩
    have hmq : eq ∈ incEdges ends u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; simp⟩
    have hc : (((incEdges ends u).erase ep).erase eq).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hmq⟩),
        Finset.card_erase_of_mem hmp, hcubic u]
    rcases Finset.card_eq_one.mp hc with ⟨ew, hew_eq⟩
    have hew_in : ew ∈ ((incEdges ends u).erase ep).erase eq := by rw [hew_eq]; simp
    have hneq : ew ≠ eq := (Finset.mem_erase.mp hew_in).1
    have hnep : ew ≠ ep := (Finset.mem_erase.mp (Finset.mem_erase.mp hew_in).2).1
    have hew_inc : ew ∈ incEdges ends u := (Finset.mem_erase.mp (Finset.mem_erase.mp hew_in).2).2
    obtain ⟨w, hew⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hew_inc).2
    have hwu : w ≠ u := fun h => hloop ew (by rw [hew, h]; simp)
    have hinc_eq : incEdges ends u = {ew, ep, eq} := by
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        by_cases h1 : e = ep
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : e = eq
          · exact Or.inr (Or.inr h2)
          · left; have : e ∈ ((incEdges ends u).erase ep).erase eq :=
              Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩
            rwa [hew_eq, Finset.mem_singleton] at this
      · rintro (rfl | rfl | rfl); exact hew_inc; exact hmp; exact hmq
    refine ⟨ew, w, hinc_eq, hew, ?_⟩
    intro hwC
    have hwp : w ≠ p := fun h => hnep (hsimple (hew.trans (h ▸ hep.symm)))
    have hwq : w ≠ q := fun h => hneq (hsimple (hew.trans (h ▸ heq.symm)))
    rw [hC4'] at hwC; simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
    rcases hwC with rfl | rfl | rfl | rfl
    · exact hwu rfl
    · exact hwp rfl
    · exact hwq rfl
    · exact htri u p w hup hpr hur.symm ⟨⟨ep, hep⟩, ⟨epr, hepr⟩, ⟨ew, hew.trans Sym2.eq_swap⟩⟩
  have hC4_1 : C4 = {u1, u2, u4, u3} := by
    ext x; simp only [C4, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hC4_2 : C4 = {u2, u1, u3, u4} := by
    ext x; simp only [C4, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hC4_3 : C4 = {u3, u2, u4, u1} := by
    ext x; simp only [C4, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hC4_4 : C4 = {u4, u3, u1, u2} := by
    ext x; simp only [C4, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  obtain ⟨ew1, w1, hinc1, hew1, hw1⟩ := extract_ext u1 u2 u4 u3 e12 e41 e23
    hu12 hu14 hu13 hu24 hu23 hC4_1 he12 (he41.trans Sym2.eq_swap) he23
  obtain ⟨ew2, w2, hinc2, hew2, hw2⟩ := extract_ext u2 u1 u3 u4 e12 e23 e41
    hu12.symm hu23 hu24 hu13 hu14 hC4_2 (he12.trans Sym2.eq_swap) he23 (he41.trans Sym2.eq_swap)
  obtain ⟨ew3, w3, hinc3, hew3, hw3⟩ := extract_ext u3 u2 u4 u1 e23 e34 e12
    hu23.symm hu34 hu13.symm hu24 hu12.symm hC4_3 (he23.trans Sym2.eq_swap) he34 (he12.trans Sym2.eq_swap)
  obtain ⟨ew4, w4, hinc4, hew4, hw4⟩ := extract_ext u4 u3 u1 u2 e34 e41 e23
    hu34.symm hu14.symm hu24.symm hu13.symm hu23.symm hC4_4 (he34.trans Sym2.eq_swap) he41 (he23.trans Sym2.eq_swap)
  have hu1C : u1 ∈ C4 := by simp [C4]
  have hu2C : u2 ∈ C4 := by simp [C4]
  have hu3C : u3 ∈ C4 := by simp [C4]
  have hu4C : u4 ∈ C4 := by simp [C4]
  -- Adjacent external neighbors are distinct by triangle-freeness
  have hw12 : w1 ≠ w2 := fun h => htri u1 u2 w1 hu12 (fun h' => hw1 (h' ▸ hu2C))
    (fun h' => hw1 (h' ▸ hu1C)) ⟨⟨e12, he12⟩, ⟨ew2, h ▸ hew2⟩, ⟨ew1, hew1.trans Sym2.eq_swap⟩⟩
  have hw23 : w2 ≠ w3 := fun h => htri u2 u3 w2 hu23 (fun h' => hw2 (h' ▸ hu3C))
    (fun h' => hw2 (h' ▸ hu2C)) ⟨⟨e23, he23⟩, ⟨ew3, h ▸ hew3⟩, ⟨ew2, hew2.trans Sym2.eq_swap⟩⟩
  have hw34 : w3 ≠ w4 := fun h => htri u3 u4 w3 hu34 (fun h' => hw3 (h' ▸ hu4C))
    (fun h' => hw3 (h' ▸ hu3C)) ⟨⟨e34, he34⟩, ⟨ew4, h ▸ hew4⟩, ⟨ew3, hew3.trans Sym2.eq_swap⟩⟩
  have hw41 : w4 ≠ w1 := fun h => htri u4 u1 w4 hu14.symm (fun h' => hw4 (h' ▸ hu1C))
    (fun h' => hw4 (h' ▸ hu4C)) ⟨⟨e41, he41⟩, ⟨ew1, h ▸ hew1⟩, ⟨ew4, hew4.trans Sym2.eq_swap⟩⟩
  -- Distinctness of ew1, ew2, ew3, ew4
  have hew_ne_ew : ∀ {ea eb : E} {ua ub wa wb : V}, ends ea = s(ua, wa) → ends eb = s(ub, wb) →
      ua ∈ C4 → ub ∈ C4 → wa ∉ C4 → wb ∉ C4 → ua ≠ ub → ea ≠ eb := by
    intro ea eb ua ub wa wb h1 h2 hua hub hwa hwb huab heq
    have hEq := h1.symm.trans (heq ▸ h2); rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact huab h; exact hwb (h ▸ hua)
  have hew1_2 : ew1 ≠ ew2 := hew_ne_ew hew1 hew2 hu1C hu2C hw1 hw2 hu12
  have hew1_3 : ew1 ≠ ew3 := hew_ne_ew hew1 hew3 hu1C hu3C hw1 hw3 hu13
  have hew1_4 : ew1 ≠ ew4 := hew_ne_ew hew1 hew4 hu1C hu4C hw1 hw4 hu14
  have hew2_3 : ew2 ≠ ew3 := hew_ne_ew hew2 hew3 hu2C hu3C hw2 hw3 hu23
  have hew2_4 : ew2 ≠ ew4 := hew_ne_ew hew2 hew4 hu2C hu4C hw2 hw4 hu24
  have hew3_4 : ew3 ≠ ew4 := hew_ne_ew hew3 hew4 hu3C hu4C hw3 hw4 hu34
  have hdisj_ew : ({ew1, ew2, ew3, ew4} : Finset E).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hew1_2, hew1_3, hew1_4]),
      Finset.card_insert_of_notMem (by simp [hew2_3, hew2_4]), Finset.card_pair hew3_4]
  have hcut_C4 : cutEdges ends C4 = {ew1, ew2, ew3, ew4} := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      rcases mem_cutEdges.mp he with ⟨⟨u, huC, hue⟩, ⟨x, hxC, hxe⟩⟩
      simp only [C4, Finset.mem_insert, Finset.mem_singleton] at huC
      have hnot_cyc : ∀ ec p q, ends ec = s(p, q) → p ∈ C4 → q ∈ C4 → e ≠ ec := by
        intro ec p q hec hp hq heq
        have hx_in : x ∈ s(p, q) := hec ▸ (heq ▸ hxe)
        rw [Sym2.mem_iff] at hx_in; rcases hx_in with rfl | rfl; exact hxC hp; exact hxC hq
      rcases huC with hu1 | hu2 | hu3 | hu4
      · have hm : e ∈ incEdges ends u1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1 ▸ hue⟩
        rw [hinc1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl h
        · exact (hnot_cyc e12 u1 u2 he12 hu1C hu2C h).elim
        · exact (hnot_cyc e41 u4 u1 he41 hu4C hu1C h).elim
      · have hm : e ∈ incEdges ends u2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2 ▸ hue⟩
        rw [hinc2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inr (Or.inl h)
        · exact (hnot_cyc e12 u1 u2 he12 hu1C hu2C h).elim
        · exact (hnot_cyc e23 u2 u3 he23 hu2C hu3C h).elim
      · have hm : e ∈ incEdges ends u3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3 ▸ hue⟩
        rw [hinc3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact (hnot_cyc e23 u2 u3 he23 hu2C hu3C h).elim
        · exact (hnot_cyc e34 u3 u4 he34 hu3C hu4C h).elim
      · have hm : e ∈ incEdges ends u4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu4 ▸ hue⟩
        rw [hinc4, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact (hnot_cyc e34 u3 u4 he34 hu3C hu4C h).elim
        · exact (hnot_cyc e41 u4 u1 he41 hu4C hu1C h).elim
    · rintro (rfl | rfl | rfl | rfl)
      · exact (mem_cutEdges_iff_of_eq hew1).mpr (Or.inl ⟨hu1C, hw1⟩)
      · exact (mem_cutEdges_iff_of_eq hew2).mpr (Or.inl ⟨hu2C, hw2⟩)
      · exact (mem_cutEdges_iff_of_eq hew3).mpr (Or.inl ⟨hu3C, hw3⟩)
      · exact (mem_cutEdges_iff_of_eq hew4).mpr (Or.inl ⟨hu4C, hw4⟩)
  -- Sizes of V' and E'
  let V' := {x : V // x ∉ C4}
  let E' := Bool ⊕ {e : E // ∀ x ∈ ends e, x ∉ C4}
  have hV'_card : Fintype.card V' + 4 = Fintype.card V := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : V => x ∉ C4) = Finset.univ \ C4 := by ext x; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ C4), Finset.card_univ, hC4_card]
    have hV4 : 4 ≤ Fintype.card V := hC4_card ▸ Finset.card_le_univ C4
    omega
  have hE'_le : Fintype.card E' ≤ Fintype.card E := by
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_subtype]
    have hsub : Finset.univ.filter (fun e : E => ∀ x ∈ ends e, x ∉ C4) ⊆
        Finset.univ \ {ew1, ew2, ew3, ew4} := by
      intro e he
      have hall := (Finset.mem_filter.mp he).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      · exact hall u1 (by rw [hew1]; simp) hu1C
      · exact hall u2 (by rw [hew2]; simp) hu2C
      · exact hall u3 (by rw [hew3]; simp) hu3C
      · exact hall u4 (by rw [hew4]; simp) hu4C
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hdisj_ew] at hle
    have hE4 : 4 ≤ Fintype.card E := hdisj_ew ▸ Finset.card_le_univ _
    omega
  let endsA := c4Ends ends C4 w1 w2 w3 w4 hw1 hw2 hw3 hw4
  let endsB := c4Ends ends C4 w4 w1 w2 w3 hw4 hw1 hw2 hw3
  have hloopA : ∀ eo : E', ¬ (endsA eo).IsDiag := by
    intro eo
    rcases eo with b | e
    · cases b
      · intro hd; exact hw12 (by simpa [endsA, c4Ends, Sym2.mk_isDiag_iff] using hd)
      · intro hd; exact hw34 (by simpa [endsA, c4Ends, Sym2.mk_isDiag_iff] using hd)
    · exact not_isDiag_restrictEnds _ ends hloop e
  have hloopB : ∀ eo : E', ¬ (endsB eo).IsDiag := by
    intro eo
    rcases eo with b | e
    · cases b
      · intro hd; exact hw41 (by simpa [endsB, c4Ends, Sym2.mk_isDiag_iff] using hd)
      · intro hd; exact hw23 (by simpa [endsB, c4Ends, Sym2.mk_isDiag_iff] using hd)
    · exact not_isDiag_restrictEnds _ ends hloop e
  have hC4_rot : C4 = {u4, u1, u2, u3} := by
    ext x; simp only [C4, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  by_cases hbrA : Bridgeless endsA
  · have hflowA := ih V' E' endsA (by omega) (by omega) hloopA hbrA
    exact c4_lift_flow u1 u2 u3 u4 w1 w2 w3 w4 C4 rfl hu12 hu13 hu14 hu23 hu24 hu34
      hw1 hw2 hw3 hw4 hw12 hw34 e12 e23 e34 e41 ew1 ew2 ew3 ew4
      he12 he23 he34 he41 hew1 hew2 hew3 hew4 hinc1 hinc2 hinc3 hinc4 hflowA
  · by_cases hbrB : Bridgeless endsB
    · have hflowB := ih V' E' endsB (by omega) (by omega) hloopB hbrB
      have hinc4' : incEdges ends u4 = {ew4, e41, e34} := by
        rw [hinc4]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      have hinc1' : incEdges ends u1 = {ew1, e41, e12} := by
        rw [hinc1]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      exact c4_lift_flow u4 u1 u2 u3 w4 w1 w2 w3 C4 hC4_rot hu14.symm hu24.symm hu34.symm
        hu12 hu13 hu23 hw4 hw1 hw2 hw3 hw41 hw23 e41 e12 e23 e34 ew4 ew1 ew2 ew3
        he41 he12 he23 he34 hew4 hew1 hew2 hew3 hinc4' hinc1' hinc2 hinc3 hflowB
    · exfalso
      rcases c4_cut_analysis h3ec u1 u2 u3 u4 w1 w2 w3 w4 C4 rfl hw1 hw2 hw3 hw4
          ew1 ew2 ew3 ew4 hew1 hew2 hew3 hew4 hcut_C4 hdisj_ew hbrA with
        ⟨eA, XA, hXA_sub, heA_out, hw1A, hw2A, hw3A, hw4A, hXA_uniq⟩
      have hcut_rot_set : ({ew4, ew1, ew2, ew3} : Finset E) = {ew1, ew2, ew3, ew4} := by
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      have hcut_rot : cutEdges ends C4 = {ew4, ew1, ew2, ew3} := hcut_C4.trans hcut_rot_set.symm
      have hdisj_rot : ({ew4, ew1, ew2, ew3} : Finset E).card = 4 := hcut_rot_set ▸ hdisj_ew
      rcases c4_cut_analysis h3ec u4 u1 u2 u3 w4 w1 w2 w3 C4 hC4_rot hw4 hw1 hw2 hw3
          ew4 ew1 ew2 ew3 hew4 hew1 hew2 hew3 hcut_rot hdisj_rot hbrB with
        ⟨eB, XB, hXB_sub, heB_out, hw4B, hw1B, hw2B, hw3B, hXB_uniq⟩
      let Q1 : Finset V := XA ∩ XB
      let Q2 : Finset V := XA \ XB
      let Q3 : Finset V := XB \ XA
      -- Helper: any quadrant `Q ⊆ V \ C4` with at most one external neighbor and `eA ∉ cutEdges ends Q` gives `|cutEdges ends Q| ≤ 2`
      have hquad_bad : ∀ (Q : Finset V) (wi : V) (ewi : E),
          (∀ x ∈ Q, x ∉ C4) → wi ∈ Q →
          (∀ x y : V, x ∈ Q → y ∉ Q → x ∉ C4 → y ∉ C4 →
            ((x ∈ XA ∧ y ∉ XA) ∨ (y ∈ XA ∧ x ∉ XA)) ∨
            ((x ∈ XB ∧ y ∉ XB) ∨ (y ∈ XB ∧ x ∉ XB))) →
          (∀ e ∈ cutEdges ends C4, e ∈ cutEdges ends Q → e = ewi) →
          eA ∉ cutEdges ends Q → False := by
        intro Q wi ewi hQ_sub hwiQ hQ_cross hQ_ew heA_not
        have hQ_ne : Q.Nonempty := ⟨wi, hwiQ⟩
        have hQc_ne : (Finset.univ \ Q).Nonempty :=
          ⟨u1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hQ_sub u1 h hu1C⟩⟩
        have hsub_cut : cutEdges ends Q ⊆ {eB, ewi} := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hall : ∀ x ∈ ends e, x ∉ C4
          · left
            rcases sym2_exists_pair (ends e) with ⟨a, b, hEq⟩
            have haC : a ∉ C4 := hall a (by rw [hEq]; simp)
            have hbC : b ∉ C4 := hall b (by rw [hEq]; simp)
            rw [mem_cutEdges_iff_of_eq hEq] at he
            have hcross_AB :
                ((a ∈ XA ∧ b ∉ XA) ∨ (b ∈ XA ∧ a ∉ XA)) ∨
                ((a ∈ XB ∧ b ∉ XB) ∨ (b ∈ XB ∧ a ∉ XB)) := by
              rcases he with ⟨haQ, hbQ⟩ | ⟨hbQ, haQ⟩
              · exact hQ_cross a b haQ hbQ haC hbC
              · rcases hQ_cross b a hbQ haQ hbC haC with (h | h) | (h | h)
                · exact Or.inl (Or.inr h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)
            rcases hcross_AB with hA | hB
            · have heA : e = eA := (hXA_uniq e hall).mp ((mem_cutEdges_iff_of_eq hEq).mpr hA)
              exact (heA_not (heA ▸ (mem_cutEdges_iff_of_eq hEq).mpr he)).elim
            · exact (hXB_uniq e hall).mp ((mem_cutEdges_iff_of_eq hEq).mpr hB)
          · right
            apply hQ_ew e _ he
            push Not at hall
            rcases hall with ⟨c, hce, hcC⟩
            rcases mem_cutEdges.mp he with ⟨⟨a, haQ, hae⟩, _⟩
            exact mem_cutEdges.mpr ⟨⟨c, hcC, hce⟩, ⟨a, hQ_sub a haQ, hae⟩⟩
        have hcard_le : (cutEdges ends Q).card ≤ 2 :=
          (Finset.card_le_card hsub_cut).trans (Finset.card_le_two)
        have h3 := h3ec Q hQ_ne hQc_ne
        omega
      have hew_in_Q : ∀ {Q : Finset V} {e : E} {u w : V}, (∀ x ∈ Q, x ∉ C4) →
          u ∈ C4 → ends e = s(u, w) → e ∈ cutEdges ends Q → w ∈ Q := by
        intro Q e u w hQ_sub huC heq hcutQ
        rw [mem_cutEdges_iff_of_eq heq] at hcutQ
        rcases hcutQ with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hQ_sub u h huC).elim
        · exact h
      rcases sym2_exists_pair (ends eA) with ⟨a, b, hEqA⟩
      have hnot_eA : ∀ Q : Finset V, a ∉ Q → b ∉ Q → eA ∉ cutEdges ends Q := by
        intro Q haQ hbQ hc
        rw [mem_cutEdges_iff_of_eq hEqA] at hc
        rcases hc with ⟨h, _⟩ | ⟨h, _⟩; exact haQ h; exact hbQ h
      by_cases h1 : a ∉ Q1 ∧ b ∉ Q1
      · exact hquad_bad Q1 w1 ew1 (fun x hx => hXA_sub x (Finset.mem_inter.mp hx).1)
          (Finset.mem_inter.mpr ⟨hw1A, hw1B⟩)
          (fun x y hx hy _ _ => by
            rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
            by_cases hyA : y ∈ XA
            · exact Or.inr (Or.inl ⟨hxB, fun hyB => hy (Finset.mem_inter.mpr ⟨hyA, hyB⟩)⟩)
            · exact Or.inl (Or.inl ⟨hxA, hyA⟩))
          (fun e heC heQ => by
            rw [hcut_C4] at heC; simp only [Finset.mem_insert, Finset.mem_singleton] at heC
            rcases heC with rfl | rfl | rfl | rfl
            · rfl
            · have := hew_in_Q (fun x hx => hXA_sub x (Finset.mem_inter.mp hx).1) hu2C hew2 heQ
              exact (hw2B (Finset.mem_inter.mp this).2).elim
            · have := hew_in_Q (fun x hx => hXA_sub x (Finset.mem_inter.mp hx).1) hu3C hew3 heQ
              exact (hw3A (Finset.mem_inter.mp this).1).elim
            · have := hew_in_Q (fun x hx => hXA_sub x (Finset.mem_inter.mp hx).1) hu4C hew4 heQ
              exact (hw4A (Finset.mem_inter.mp this).1).elim)
          (hnot_eA Q1 h1.1 h1.2)
      · by_cases h2 : a ∉ Q2 ∧ b ∉ Q2
        · exact hquad_bad Q2 w2 ew2 (fun x hx => hXA_sub x (Finset.mem_sdiff.mp hx).1)
            (Finset.mem_sdiff.mpr ⟨hw2A, hw2B⟩)
            (fun x y hx hy _ _ => by
              rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxB⟩
              by_cases hyA : y ∈ XA
              · by_cases hyB : y ∈ XB
                · exact Or.inr (Or.inr ⟨hyB, hxB⟩)
                · exact (hy (Finset.mem_sdiff.mpr ⟨hyA, hyB⟩)).elim
              · exact Or.inl (Or.inl ⟨hxA, hyA⟩))
            (fun e heC heQ => by
              rw [hcut_C4] at heC; simp only [Finset.mem_insert, Finset.mem_singleton] at heC
              rcases heC with rfl | rfl | rfl | rfl
              · have := hew_in_Q (fun x hx => hXA_sub x (Finset.mem_sdiff.mp hx).1) hu1C hew1 heQ
                exact ((Finset.mem_sdiff.mp this).2 hw1B).elim
              · rfl
              · have := hew_in_Q (fun x hx => hXA_sub x (Finset.mem_sdiff.mp hx).1) hu3C hew3 heQ
                exact (hw3A (Finset.mem_sdiff.mp this).1).elim
              · have := hew_in_Q (fun x hx => hXA_sub x (Finset.mem_sdiff.mp hx).1) hu4C hew4 heQ
                exact (hw4A (Finset.mem_sdiff.mp this).1).elim)
            (hnot_eA Q2 h2.1 h2.2)
        · by_cases h3 : a ∉ Q3 ∧ b ∉ Q3
          · exact hquad_bad Q3 w4 ew4 (fun x hx => hXB_sub x (Finset.mem_sdiff.mp hx).1)
              (Finset.mem_sdiff.mpr ⟨hw4B, hw4A⟩)
              (fun x y hx hy _ _ => by
                rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxA⟩
                by_cases hyB : y ∈ XB
                · by_cases hyA : y ∈ XA
                  · exact Or.inl (Or.inr ⟨hyA, hxA⟩)
                  · exact (hy (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩)).elim
                · exact Or.inr (Or.inl ⟨hxB, hyB⟩))
              (fun e heC heQ => by
                rw [hcut_C4] at heC; simp only [Finset.mem_insert, Finset.mem_singleton] at heC
                rcases heC with rfl | rfl | rfl | rfl
                · have := hew_in_Q (fun x hx => hXB_sub x (Finset.mem_sdiff.mp hx).1) hu1C hew1 heQ
                  exact ((Finset.mem_sdiff.mp this).2 hw1A).elim
                · have := hew_in_Q (fun x hx => hXB_sub x (Finset.mem_sdiff.mp hx).1) hu2C hew2 heQ
                  exact (hw2B (Finset.mem_sdiff.mp this).1).elim
                · have := hew_in_Q (fun x hx => hXB_sub x (Finset.mem_sdiff.mp hx).1) hu3C hew3 heQ
                  exact (hw3B (Finset.mem_sdiff.mp this).1).elim
                · rfl)
              (hnot_eA Q3 h3.1 h3.2)
          · push Not at h1 h2 h3
            have hdisj12 : ∀ x, x ∈ Q1 → x ∉ Q2 := fun x h1' h2' => (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h1').2
            have hdisj13 : ∀ x, x ∈ Q1 → x ∉ Q3 := fun x h1' h3' => (Finset.mem_sdiff.mp h3').2 (Finset.mem_inter.mp h1').1
            have hdisj23 : ∀ x, x ∈ Q2 → x ∉ Q3 := fun x h2' h3' => (Finset.mem_sdiff.mp h3').2 (Finset.mem_sdiff.mp h2').1
            by_cases ha1 : a ∈ Q1
            · have hb2 : b ∈ Q2 := h2 (hdisj12 a ha1)
              have hb3 : b ∈ Q3 := h3 (hdisj13 a ha1)
              exact hdisj23 b hb2 hb3
            · have hb1 : b ∈ Q1 := h1 ha1
              have ha2 : a ∈ Q2 := by by_contra ha2; exact hdisj12 b hb1 (h2 ha2)
              have ha3 : a ∈ Q3 := by by_contra ha3; exact hdisj13 b hb1 (h3 ha3)
              exact hdisj23 a ha2 ha3

/-! ### Handshaking lemma and Petersen characterization -/

lemma sum_deg_eq_two_mul_card_edges {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) :
    ∑ v : V, (incEdges ends v).card = 2 * Fintype.card E := by
  classical
  have h1 : ∑ v : V, (incEdges ends v).card =
      ∑ v : V, ∑ e : E, if v ∈ ends e then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [incEdges]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ e : E, (∑ v : V, if v ∈ ends e then (1 : ℕ) else 0) = 2 := by
    intro e
    rcases sym2_exists_pair (ends e) with ⟨a, b, hEq⟩
    have hab : a ≠ b := by
      have hnd := hloop e; rw [hEq, Sym2.mk_isDiag_iff] at hnd; exact hnd
    have hfilt : (Finset.univ.filter (fun v : V => v ∈ ends e)) = {a, b} := by
      ext v; simp [hEq]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hab]
  simp [h2, mul_comm]

lemma petersen_case {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : Function.Injective ends) (hcubic : ∀ v : V, (incEdges ends v).card = 3)
    (htri : ∀ a b c : V, a ≠ b → b ≠ c → c ≠ a →
      ¬ ((∃ e, ends e = s(a, b)) ∧ (∃ e, ends e = s(b, c)) ∧ (∃ e, ends e = s(c, a))))
    (hc4 : ∀ u1 u2 u3 u4 : V,
      u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
      ¬ ((∃ e, ends e = s(u1, u2)) ∧ (∃ e, ends e = s(u2, u3)) ∧
         (∃ e, ends e = s(u3, u4)) ∧ (∃ e, ends e = s(u4, u1))))
    (hVne : Nonempty V) (hV10 : Fintype.card V ≤ 10) :
    (Fintype.card V ≤ 9 → HasNZ4Flow ends Set.univ) ∧ Three4Flows ends := by
  classical
  let Adj : V → V → Prop := fun x y => ∃ e : E, ends e = s(x, y)
  have hadj_symm : ∀ {x y : V}, Adj x y → Adj y x := fun ⟨e, he⟩ => ⟨e, he.trans Sym2.eq_swap⟩
  have hadj_ne : ∀ {x y : V}, Adj x y → x ≠ y := fun ⟨e, he⟩ h =>
    hloop e (by rw [he, h]; simp)
  -- Helper: every vertex has 3 distinct neighbors
  have get_3_nbrs : ∀ v : V, ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Adj v x ∧ Adj v y ∧ Adj v z ∧
      (∀ w : V, Adj v w → w = x ∨ w = y ∨ w = z) := by
    intro v
    rcases Finset.card_eq_three.mp (hcubic v) with ⟨e1, e2, e3, h12, h13, h23, hinc⟩
    have hm1 : v ∈ ends e1 := (Finset.mem_filter.mp (show e1 ∈ incEdges ends v by rw [hinc]; simp)).2
    have hm2 : v ∈ ends e2 := (Finset.mem_filter.mp (show e2 ∈ incEdges ends v by rw [hinc]; simp)).2
    have hm3 : v ∈ ends e3 := (Finset.mem_filter.mp (show e3 ∈ incEdges ends v by rw [hinc]; simp)).2
    obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hm1
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hm2
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hm3
    refine ⟨x, y, z,
      fun h => h12 (hsimple (hx.trans (h ▸ hy.symm))),
      fun h => h13 (hsimple (hx.trans (h ▸ hz.symm))),
      fun h => h23 (hsimple (hy.trans (h ▸ hz.symm))),
      ⟨e1, hx⟩, ⟨e2, hy⟩, ⟨e3, hz⟩, fun w ⟨ew, hew⟩ => ?_⟩
    have hew_in : ew ∈ incEdges ends v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hew]; simp⟩
    rw [hinc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hew_in
    have hother : ∀ {e0 : E} {u : V}, ends e0 = s(v, u) → ew = e0 → w = u := by
      intro e0 u he0 heq
      have hvw : v ≠ w := hadj_ne ⟨ew, hew⟩
      have hEq := (heq ▸ hew).symm.trans he0; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨_, h⟩; exact h; exact (hvw h.symm).elim
    rcases hew_in with h | h | h
    · exact Or.inl (hother hx h)
    · exact Or.inr (Or.inl (hother hy h))
    · exact Or.inr (Or.inr (hother hz h))
  -- Helper: given vertex v and one neighbor p, extract the 2 other distinct neighbors
  have get_2_other : ∀ {v p : V}, Adj v p → ∃ q r : V, q ≠ r ∧ q ≠ p ∧ r ≠ p ∧
      Adj v q ∧ Adj v r ∧ (∀ w : V, Adj v w → w = p ∨ w = q ∨ w = r) := by
    intro v p hvp
    rcases get_3_nbrs v with ⟨x, y, z, hxy, hxz, hyz, h1, h2, h3, hall⟩
    rcases hall p hvp with rfl | rfl | rfl
    · exact ⟨y, z, hyz, hxy.symm, hxz.symm, h2, h3, hall⟩
    · exact ⟨x, z, hxz, hxy, hyz.symm, h1, h3, fun w hw => by
        rcases hall w hw with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)⟩
    · exact ⟨x, y, hxy, hxz, hyz, h1, h2, fun w hw => by
        rcases hall w hw with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h⟩
  -- Pick root v0 and build the 10-vertex breadth-first tree
  obtain ⟨v0⟩ := hVne
  rcases get_3_nbrs v0 with ⟨a1, a2, a3, ha12, ha13, ha23, h0a1, h0a2, h0a3, hall0⟩
  have hv0a1 : v0 ≠ a1 := hadj_ne h0a1
  have hv0a2 : v0 ≠ a2 := hadj_ne h0a2
  have hv0a3 : v0 ≠ a3 := hadj_ne h0a3
  rcases get_2_other (hadj_symm h0a1) with ⟨b11, b12, hb11_12, hb11_0, hb12_0, ha1_b11, ha1_b12, hall1⟩
  rcases get_2_other (hadj_symm h0a2) with ⟨b21', b22', hb21'_22', hb21'_0, hb22'_0, ha2_b21', ha2_b22', hall2'⟩
  rcases get_2_other (hadj_symm h0a3) with ⟨b31', b32', hb31'_32', hb31'_0, hb32'_0, ha3_b31', ha3_b32', hall3'⟩
  -- No edges among {a1, a2, a3} (triangle-free)
  have hno_aa : ∀ {x y : V}, x ≠ y → Adj v0 x → Adj v0 y → ¬ Adj x y := fun {x y} hxy hx hy h =>
    htri v0 x y (hadj_ne hx) hxy (hadj_ne hy).symm ⟨hx, h, hadj_symm hy⟩
  -- Any second-layer vertex is distinct from `a1`, `a2`, `a3`
  have hb_ne_a : ∀ {ai aj b : V}, Adj v0 ai → Adj v0 aj → Adj ai b → b ≠ aj := by
    intro ai aj b hai haj hab rfl
    by_cases h : ai = b
    · exact hadj_ne hab h
    · exact hno_aa h hai haj hab
  -- Distinct first-layer neighbors cannot share a common neighbor other than `v0` (`C4`-free)
  have hno_common_b : ∀ {ai aj b : V}, ai ≠ aj → Adj v0 ai → Adj v0 aj → b ≠ v0 →
      Adj ai b → Adj aj b → False := fun {ai aj b} hij hai haj hbv h1 h2 =>
    hc4 v0 ai b aj (hadj_ne hai) hbv.symm (hadj_ne haj)
      (hadj_ne h1) hij (hadj_ne h2).symm ⟨hai, h1, hadj_symm h2, hadj_symm haj⟩
  -- Helper: build a Fin 10 listing from any ordering of (b21, b22) and (b31, b32)
  let mkF : V → V → V → V → Fin 10 → V := fun c21 c22 c31 c32 i =>
    match i with
    | 0 => v0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => b11 | 5 => b12 | 6 => c21 | 7 => c22 | 8 => c31 | 9 => c32
  have h10_distinct : ∀ (c21 c22 c31 c32 : V),
      c21 ≠ c22 → c21 ≠ v0 → c22 ≠ v0 → Adj a2 c21 → Adj a2 c22 →
      c31 ≠ c32 → c31 ≠ v0 → c32 ≠ v0 → Adj a3 c31 → Adj a3 c32 →
      Function.Injective (mkF c21 c22 c31 c32) := by
    intro c21 c22 c31 c32 hc212 hc210 hc220 ha21 ha22 hc312 hc310 hc320 ha31 ha32
    have h0 : ∀ i j : Fin 10, i < j → mkF c21 c22 c31 c32 i ≠ mkF c21 c22 c31 c32 j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [mkF]
      all_goals first
        | (exfalso; revert hij; decide)
        | exact hv0a1 | exact hv0a2 | exact hv0a3
        | exact hb11_0.symm | exact hb12_0.symm
        | exact hc210.symm | exact hc220.symm | exact hc310.symm | exact hc320.symm
        | exact ha12 | exact ha13 | exact ha23
        | exact hb11_12 | exact hc212 | exact hc312
        | exact (hb_ne_a h0a1 h0a1 ha1_b11).symm
        | exact (hb_ne_a h0a1 h0a1 ha1_b12).symm
        | exact (hb_ne_a h0a1 h0a2 ha1_b11).symm
        | exact (hb_ne_a h0a1 h0a2 ha1_b12).symm
        | exact (hb_ne_a h0a1 h0a3 ha1_b11).symm
        | exact (hb_ne_a h0a1 h0a3 ha1_b12).symm
        | exact (hb_ne_a h0a2 h0a1 ha21).symm
        | exact (hb_ne_a h0a2 h0a1 ha22).symm
        | exact (hb_ne_a h0a2 h0a2 ha21).symm
        | exact (hb_ne_a h0a2 h0a2 ha22).symm
        | exact (hb_ne_a h0a2 h0a3 ha21).symm
        | exact (hb_ne_a h0a2 h0a3 ha22).symm
        | exact (hb_ne_a h0a3 h0a1 ha31).symm
        | exact (hb_ne_a h0a3 h0a1 ha32).symm
        | exact (hb_ne_a h0a3 h0a2 ha31).symm
        | exact (hb_ne_a h0a3 h0a2 ha32).symm
        | exact (hb_ne_a h0a3 h0a3 ha31).symm
        | exact (hb_ne_a h0a3 h0a3 ha32).symm
        | exact (fun h => hno_common_b ha12 h0a1 h0a2 hb11_0 ha1_b11 (h ▸ ha21))
        | exact (fun h => hno_common_b ha12 h0a1 h0a2 hb11_0 ha1_b11 (h ▸ ha22))
        | exact (fun h => hno_common_b ha12 h0a1 h0a2 hb12_0 ha1_b12 (h ▸ ha21))
        | exact (fun h => hno_common_b ha12 h0a1 h0a2 hb12_0 ha1_b12 (h ▸ ha22))
        | exact (fun h => hno_common_b ha13 h0a1 h0a3 hb11_0 ha1_b11 (h ▸ ha31))
        | exact (fun h => hno_common_b ha13 h0a1 h0a3 hb11_0 ha1_b11 (h ▸ ha32))
        | exact (fun h => hno_common_b ha13 h0a1 h0a3 hb12_0 ha1_b12 (h ▸ ha31))
        | exact (fun h => hno_common_b ha13 h0a1 h0a3 hb12_0 ha1_b12 (h ▸ ha32))
        | exact (fun h => hno_common_b ha23 h0a2 h0a3 hc210 ha21 (h ▸ ha31))
        | exact (fun h => hno_common_b ha23 h0a2 h0a3 hc210 ha21 (h ▸ ha32))
        | exact (fun h => hno_common_b ha23 h0a2 h0a3 hc220 ha22 (h ▸ ha31))
        | exact (fun h => hno_common_b ha23 h0a2 h0a3 hc220 ha22 (h ▸ ha32))
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (h0 i j hlt hij).elim
    · exact heq
    · exact (h0 j i hgt hij.symm).elim
  have h10_le : 10 ≤ Fintype.card V := by
    have hinj := h10_distinct b21' b22' b31' b32' hb21'_22' hb21'_0 hb22'_0 ha2_b21' ha2_b22'
      hb31'_32' hb31'_0 hb32'_0 ha3_b31' ha3_b32'
    simpa using Fintype.card_le_of_injective _ hinj
  refine ⟨fun hV9 => by omega, ?_⟩
  have hV_eq10 : Fintype.card V = 10 := by omega
  -- Every vertex is one of the 10 vertices
  have hsurj_10 : ∀ (c21 c22 c31 c32 : V),
      c21 ≠ c22 → c21 ≠ v0 → c22 ≠ v0 → Adj a2 c21 → Adj a2 c22 →
      c31 ≠ c32 → c31 ≠ v0 → c32 ≠ v0 → Adj a3 c31 → Adj a3 c32 →
      ∀ x : V, x = v0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = b11 ∨ x = b12 ∨
        x = c21 ∨ x = c22 ∨ x = c31 ∨ x = c32 := by
    intro c21 c22 c31 c32 hc212 hc210 hc220 ha21 ha22 hc312 hc310 hc320 ha31 ha32 x
    let f : Fin 10 → V := mkF c21 c22 c31 c32
    have hinj := h10_distinct c21 c22 c31 c32 hc212 hc210 hc220 ha21 ha22 hc312 hc310 hc320 ha31 ha32
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [hV_eq10]⟩
    rcases hbij.2 x with ⟨i, rfl⟩
    fin_cases i <;> simp [f, mkF]
  -- Helper: any second-layer vertex cannot be adjacent to `v0`, other first-layer vertices, or its sibling
  -- Also no second-layer vertex can be adjacent to both children of another first-layer vertex (`C4`-free)
  have hb_nbr_split : ∀ {ai aj ak b b_sib x1 x2 y1 y2 : V},
      ai ≠ aj → ai ≠ ak → aj ≠ ak →
      Adj v0 ai → Adj v0 aj → Adj v0 ak →
      b ≠ b_sib → b ≠ v0 → b_sib ≠ v0 → Adj ai b → Adj ai b_sib →
      x1 ≠ x2 → x1 ≠ v0 → x2 ≠ v0 → Adj aj x1 → Adj aj x2 →
      y1 ≠ y2 → y1 ≠ v0 → y2 ≠ v0 → Adj ak y1 → Adj ak y2 →
      (∀ w, Adj v0 w → w = ai ∨ w = aj ∨ w = ak) →
      (∀ w, Adj aj w → w = v0 ∨ w = x1 ∨ w = x2) →
      (∀ w, Adj ak w → w = v0 ∨ w = y1 ∨ w = y2) →
      (∀ w : V, w = v0 ∨ w = ai ∨ w = aj ∨ w = ak ∨ w = b ∨ w = b_sib ∨
        w = x1 ∨ w = x2 ∨ w = y1 ∨ w = y2) →
      (Adj b x1 ∨ Adj b x2) ∧ (Adj b y1 ∨ Adj b y2) := by
    intro ai aj ak b b_sib x1 x2 y1 y2 hij hik hjk hai haj hak hbs hbv hbsv hab habs
      hx12 hx10 hx20 hax1 hax2 hy12 hy10 hy20 hay1 hay2 hall0' hallj hallk hallV
    rcases get_2_other (hadj_symm hab) with ⟨q, r, hqr, hqai, hrai, hbq, hbr', _⟩
    have hnot_bad : ∀ {w : V}, Adj b w → w ≠ ai → w = x1 ∨ w = x2 ∨ w = y1 ∨ w = y2 := by
      intro w hbw hwai
      rcases hallV w with rfl | rfl | rfl | rfl | rfl | hw_bs | rfl | rfl | rfl | rfl
      · exfalso; rcases hall0' b (hadj_symm hbw) with h | h | h
        · exact hadj_ne hab h.symm
        · exact hno_aa hij hai haj (h ▸ hab)
        · exact hno_aa hik hai hak (h ▸ hab)
      · exact (hwai rfl).elim
      · exfalso; rcases hallj b (hadj_symm hbw) with h | h | h
        · exact hbv h
        · exact hno_common_b hij hai haj hbv hab (h ▸ hax1)
        · exact hno_common_b hij hai haj hbv hab (h ▸ hax2)
      · exfalso; rcases hallk b (hadj_symm hbw) with h | h | h
        · exact hbv h
        · exact hno_common_b hik hai hak hbv hab (h ▸ hay1)
        · exact hno_common_b hik hai hak hbv hab (h ▸ hay2)
      · exact (hadj_ne hbw rfl).elim
      · exact (htri ai b b_sib (hadj_ne hab) hbs (hadj_ne habs).symm ⟨hab, hw_bs ▸ hbw, hadj_symm habs⟩).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hnot_both_x : ¬ (Adj b x1 ∧ Adj b x2) := fun ⟨h1, h2⟩ =>
      hc4 aj x1 b x2 (hadj_ne hax1) (hb_ne_a hai haj hab).symm (hadj_ne hax2)
        (hadj_ne h1).symm hx12 (hadj_ne h2) ⟨hax1, hadj_symm h1, h2, hadj_symm hax2⟩
    have hnot_both_y : ¬ (Adj b y1 ∧ Adj b y2) := fun ⟨h1, h2⟩ =>
      hc4 ak y1 b y2 (hadj_ne hay1) (hb_ne_a hai hak hab).symm (hadj_ne hay2)
        (hadj_ne h1).symm hy12 (hadj_ne h2) ⟨hay1, hadj_symm h1, h2, hadj_symm hay2⟩
    have hq_in := hnot_bad hbq hqai
    have hr_in := hnot_bad hbr' hrai
    rcases hq_in with rfl | rfl | rfl | rfl <;> rcases hr_in with rfl | rfl | rfl | rfl
    · exact (hqr rfl).elim
    · exact (hnot_both_x ⟨hbq, hbr'⟩).elim
    · exact ⟨Or.inl hbq, Or.inl hbr'⟩
    · exact ⟨Or.inl hbq, Or.inr hbr'⟩
    · exact (hnot_both_x ⟨hbr', hbq⟩).elim
    · exact (hqr rfl).elim
    · exact ⟨Or.inr hbq, Or.inl hbr'⟩
    · exact ⟨Or.inr hbq, Or.inr hbr'⟩
    · exact ⟨Or.inl hbr', Or.inl hbq⟩
    · exact ⟨Or.inr hbr', Or.inl hbq⟩
    · exact (hqr rfl).elim
    · exact (hnot_both_y ⟨hbq, hbr'⟩).elim
    · exact ⟨Or.inl hbr', Or.inr hbq⟩
    · exact ⟨Or.inr hbr', Or.inr hbq⟩
    · exact (hnot_both_y ⟨hbr', hbq⟩).elim
    · exact (hqr rfl).elim
  -- Step 1: Apply `hb_nbr_split` to `b11` to choose labels `(b21, b22)` and `(b31, b32)` with `Adj b11 b21` and `Adj b11 b31`
  have hallV' := hsurj_10 b21' b22' b31' b32' hb21'_22' hb21'_0 hb22'_0 ha2_b21' ha2_b22'
    hb31'_32' hb31'_0 hb32'_0 ha3_b31' ha3_b32'
  have hb11_nbrs := hb_nbr_split ha12 ha13 ha23 h0a1 h0a2 h0a3 hb11_12 hb11_0 hb12_0 ha1_b11 ha1_b12
    hb21'_22' hb21'_0 hb22'_0 ha2_b21' ha2_b22' hb31'_32' hb31'_0 hb32'_0 ha3_b31' ha3_b32'
    hall0 hall2' hall3' hallV'
  obtain ⟨b21, b22, hb21_22, hb21_0, hb22_0, ha2_b21, ha2_b22, hall2, hb11_21⟩ :
      ∃ b21 b22 : V, b21 ≠ b22 ∧ b21 ≠ v0 ∧ b22 ≠ v0 ∧ Adj a2 b21 ∧ Adj a2 b22 ∧
        (∀ w, Adj a2 w → w = v0 ∨ w = b21 ∨ w = b22) ∧ Adj b11 b21 := by
    rcases hb11_nbrs.1 with h | h
    · exact ⟨b21', b22', hb21'_22', hb21'_0, hb22'_0, ha2_b21', ha2_b22', hall2', h⟩
    · exact ⟨b22', b21', hb21'_22'.symm, hb22'_0, hb21'_0, ha2_b22', ha2_b21',
        fun w hw => by rcases hall2' w hw with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl), h⟩
  obtain ⟨b31, b32, hb31_32, hb31_0, hb32_0, ha3_b31, ha3_b32, hall3, hb11_31⟩ :
      ∃ b31 b32 : V, b31 ≠ b32 ∧ b31 ≠ v0 ∧ b32 ≠ v0 ∧ Adj a3 b31 ∧ Adj a3 b32 ∧
        (∀ w, Adj a3 w → w = v0 ∨ w = b31 ∨ w = b32) ∧ Adj b11 b31 := by
    rcases hb11_nbrs.2 with h | h
    · exact ⟨b31', b32', hb31'_32', hb31'_0, hb32'_0, ha3_b31', ha3_b32', hall3', h⟩
    · exact ⟨b32', b31', hb31'_32'.symm, hb32'_0, hb31'_0, ha3_b32', ha3_b31',
        fun w hw => by rcases hall3' w hw with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl), h⟩
  -- Step 2: Now b12, b21, b22 edges are all uniquely forced!
  let fV : Fin 10 → V := mkF b21 b22 b31 b32
  have hfV_inj : Function.Injective fV :=
    h10_distinct b21 b22 b31 b32 hb21_22 hb21_0 hb22_0 ha2_b21 ha2_b22 hb31_32 hb31_0 hb32_0 ha3_b31 ha3_b32
  have hallV := hsurj_10 b21 b22 b31 b32 hb21_22 hb21_0 hb22_0 ha2_b21 ha2_b22 hb31_32 hb31_0 hb32_0 ha3_b31 ha3_b32
  have hne_fV : ∀ i j : Fin 10, i ≠ j → fV i ≠ fV j := fun i j hij h => hij (hfV_inj h)
  -- b12 neighbors: must be b22 and b32
  have hb12_nbrs := hb_nbr_split ha12 ha13 ha23 h0a1 h0a2 h0a3 hb11_12.symm hb12_0 hb11_0 ha1_b12 ha1_b11
    hb21_22 hb21_0 hb22_0 ha2_b21 ha2_b22 hb31_32 hb31_0 hb32_0 ha3_b31 ha3_b32
    hall0 hall2 hall3 (fun w => by
      rcases hallV w with h|h|h|h|h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
  have hb12_22 : Adj b12 b22 := hb12_nbrs.1.resolve_left fun h12_21 =>
    hc4 a1 b11 b21 b12 (hne_fV 1 4 (by decide)) (hne_fV 1 6 (by decide)) (hne_fV 1 5 (by decide))
      (hne_fV 4 6 (by decide)) (hne_fV 4 5 (by decide)) (hne_fV 6 5 (by decide))
      ⟨ha1_b11, hb11_21, hadj_symm h12_21, hadj_symm ha1_b12⟩
  have hb12_32 : Adj b12 b32 := hb12_nbrs.2.resolve_left fun h12_31 =>
    hc4 a1 b11 b31 b12 (hne_fV 1 4 (by decide)) (hne_fV 1 8 (by decide)) (hne_fV 1 5 (by decide))
      (hne_fV 4 8 (by decide)) (hne_fV 4 5 (by decide)) (hne_fV 8 5 (by decide))
      ⟨ha1_b11, hb11_31, hadj_symm h12_31, hadj_symm ha1_b12⟩
  -- b21 neighbor in {b31, b32}: must be b32 (triangle b11-b21-b31 forbidden!)
  have hb21_nbrs := hb_nbr_split ha12.symm ha23 ha13 h0a2 h0a1 h0a3 hb21_22 hb21_0 hb22_0 ha2_b21 ha2_b22
    hb11_12 hb11_0 hb12_0 ha1_b11 ha1_b12 hb31_32 hb31_0 hb32_0 ha3_b31 ha3_b32
    (fun w hw => by rcases hall0 w hw with h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
    hall1 hall3 (fun w => by
      rcases hallV w with h|h|h|h|h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
  have hb21_32 : Adj b21 b32 := hb21_nbrs.2.resolve_left fun h21_31 =>
    htri b11 b21 b31 (hne_fV 4 6 (by decide)) (hne_fV 6 8 (by decide)) (hne_fV 8 4 (by decide))
      ⟨hb11_21, h21_31, hadj_symm hb11_31⟩
  -- b22 neighbor in {b31, b32}: must be b31 (triangle b12-b22-b32 forbidden!)
  have hb22_nbrs := hb_nbr_split ha12.symm ha23 ha13 h0a2 h0a1 h0a3 hb21_22.symm hb22_0 hb21_0 ha2_b22 ha2_b21
    hb11_12 hb11_0 hb12_0 ha1_b11 ha1_b12 hb31_32 hb31_0 hb32_0 ha3_b31 ha3_b32
    (fun w hw => by rcases hall0 w hw with h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
    hall1 hall3 (fun w => by
      rcases hallV w with h|h|h|h|h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
  have hb22_31 : Adj b22 b31 := hb22_nbrs.2.resolve_right fun h22_32 =>
    htri b12 b22 b32 (hne_fV 5 7 (by decide)) (hne_fV 7 9 (by decide)) (hne_fV 9 5 (by decide))
      ⟨hb12_22, h22_32, hadj_symm hb12_32⟩
  -- Build eV : V ≃ Fin 10 and eE : E ≃ Fin 15
  let eV : V ≃ Fin 10 := (Equiv.ofBijective fV
    ((Fintype.bijective_iff_injective_and_card fV).mpr ⟨hfV_inj, by simp [hV_eq10]⟩)).symm
  have heV_apply : ∀ i : Fin 10, eV (fV i) = i := fun i => eV.apply_symm_apply i
  have h15_edges : ∀ k : Fin 15, ∃ e : E, Sym2.map eV (ends e) = petersenEnds k := by
    intro k
    have mkE : ∀ {i j : Fin 10}, Adj (fV i) (fV j) →
        ∃ e : E, Sym2.map eV (ends e) = s(i, j) := by
      rintro i j ⟨e, he⟩
      exact ⟨e, by rw [he, Sym2.map_mk, heV_apply, heV_apply]⟩
    fin_cases k
    · exact mkE (i := 0) (j := 1) h0a1
    · exact mkE (i := 0) (j := 2) h0a2
    · exact mkE (i := 0) (j := 3) h0a3
    · exact mkE (i := 1) (j := 4) ha1_b11
    · exact mkE (i := 1) (j := 5) ha1_b12
    · exact mkE (i := 2) (j := 6) ha2_b21
    · exact mkE (i := 2) (j := 7) ha2_b22
    · exact mkE (i := 3) (j := 8) ha3_b31
    · exact mkE (i := 3) (j := 9) ha3_b32
    · exact mkE (i := 4) (j := 6) hb11_21
    · exact mkE (i := 4) (j := 8) hb11_31
    · exact mkE (i := 5) (j := 7) hb12_22
    · exact mkE (i := 5) (j := 9) hb12_32
    · exact mkE (i := 6) (j := 9) hb21_32
    · exact mkE (i := 7) (j := 8) hb22_31
  choose fE hfE using h15_edges
  have hpetersen_inj : Function.Injective petersenEnds := by decide
  have hfE_inj : Function.Injective fE := by
    intro k1 k2 heq
    apply hpetersen_inj
    rw [← hfE k1, ← hfE k2, heq]
  have hE_card : Fintype.card E = 15 := by
    have hs := sum_deg_eq_two_mul_card_edges ends hloop
    simp only [hcubic, Finset.sum_const, Finset.card_univ, smul_eq_mul, hV_eq10] at hs
    omega
  let eE : E ≃ Fin 15 := (Equiv.ofBijective fE
    ((Fintype.bijective_iff_injective_and_card fE).mpr ⟨hfE_inj, by simp [hE_card]⟩)).symm
  have hmap : ∀ e : E, Sym2.map eV (ends e) = petersenEnds (eE e) := by
    intro e
    have h1 : fE (eE e) = e := eE.symm_apply_apply e
    simpa [h1] using hfE (eE e)
  exact three4Flows_of_equiv eV eE hmap petersen_three4flows

/-! ### Main strong induction on |V| + |E| for |V| ≤ 10 -/

theorem main_ind :
    ∀ (m : ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
      Fintype.card V + Fintype.card E ≤ m →
      Fintype.card V ≤ 10 →
      (∀ e, ¬ (ends e).IsDiag) →
      Bridgeless ends →
      (Fintype.card V ≤ 9 → HasNZ4Flow ends Set.univ) ∧ Three4Flows ends := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih_m =>
    intro V E _ _ _ ends hle hV10 hloop hbr
    classical
    have ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
        Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
        Fintype.card V' ≤ 10 →
        (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' →
        (Fintype.card V' ≤ 9 → HasNZ4Flow ends' Set.univ) ∧ Three4Flows ends' :=
      fun V' E' _ _ _ ends' hlt hV' hloop' hbr' =>
        ih_m (Fintype.card V' + Fintype.card E') (by omega) V' E' ends' le_rfl hV' hloop' hbr'
    have ih9 : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V'),
        Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
        Fintype.card V' ≤ 9 →
        (∀ e, ¬ (ends' e).IsDiag) → Bridgeless ends' → HasNZ4Flow ends' Set.univ :=
      fun V' E' _ _ _ ends' hlt hV' hloop' hbr' =>
        (ih V' E' ends' hlt (by omega) hloop' hbr').1 hV'
    -- 0. Empty edge set
    by_cases hE_emp : IsEmpty E
    · have hf := hasNZ4Flow_of_isEmpty ends
      exact ⟨fun _ => hf, three4Flows_of_hasNZ4Flow hf⟩
    have hE_ne : Nonempty E := not_isEmpty_iff.mp hE_emp
    have hV_ne : Nonempty V := by
      rcases hE_ne with ⟨e0⟩
      rcases sym2_exists_pair (ends e0) with ⟨a, _, _⟩
      exact ⟨a⟩
    -- 1. Parallel edges
    by_cases hpar : ∃ e1 e2 : E, e1 ≠ e2 ∧ ends e1 = ends e2
    · rcases hpar with ⟨e1, e2, hne, heq⟩
      exact reduce_parallel hloop hbr hne heq ih hV10
    have hsimple : Function.Injective ends := by
      intro e1 e2 heq; by_contra hne; exact hpar ⟨e1, e2, hne, heq⟩
    -- 2. Disconnected graph
    by_cases hdisc : ∃ S : Finset V, S.Nonempty ∧ (Finset.univ \ S).Nonempty ∧ cutEdges ends S = ∅
    · rcases hdisc with ⟨S, hS, hSc, hcut⟩
      have hf := reduce_disconnected hloop hbr S hS hSc hcut ih9 hV10
      exact ⟨fun _ => hf, three4Flows_of_hasNZ4Flow hf⟩
    have hcut_pos : ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty →
        (cutEdges ends S).Nonempty := by
      intro S hS hSc
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; exact hdisc ⟨S, hS, hSc, hemp⟩
    -- Connectedness implies every vertex has degree ≥ 2 (since |V| ≥ 2 and bridgeless)
    have hV2 : 2 ≤ Fintype.card V := by
      rcases hE_ne with ⟨e0⟩
      rcases sym2_exists_pair (ends e0) with ⟨a, b, hEq⟩
      have hab : a ≠ b := by have h := hloop e0; rw [hEq, Sym2.mk_isDiag_iff] at h; exact h
      have hle' := Finset.card_le_univ ({a, b} : Finset V)
      rwa [Finset.card_pair hab] at hle'
    have hdeg_ge2 : ∀ v : V, 2 ≤ (incEdges ends v).card := by
      intro v
      have hne1 := deg_ne_one_of_bridgeless hloop hbr v
      have hpos : 0 < (incEdges ends v).card := by
        have hSc : (Finset.univ \ ({v} : Finset V)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Finset.card_singleton]
          omega
        rcases hcut_pos {v} (Finset.singleton_nonempty v) hSc with ⟨e, he⟩
        refine Finset.card_pos.mpr ⟨e, ?_⟩
        rcases mem_cutEdges.mp he with ⟨⟨u, hu, hue⟩, _⟩
        rw [Finset.mem_singleton] at hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hue⟩
      omega
    -- 3. Degree-2 vertex
    by_cases hdeg2 : ∃ v : V, (incEdges ends v).card = 2
    · rcases hdeg2 with ⟨v, hv2⟩
      have hf := reduce_deg_two hloop hbr hsimple v hv2 ih9 hV10
      exact ⟨fun _ => hf, three4Flows_of_hasNZ4Flow hf⟩
    -- 4. Cut-vertex (G - v disconnected)
    by_cases hcutv : ∃ v a b : V, a ≠ v ∧ b ≠ v ∧
        ¬ Relation.ReflTransGen (fun x y => x ≠ v ∧ y ≠ v ∧ ∃ e, ends e = s(x, y)) a b
    · rcases hcutv with ⟨v0, a, b, hav, hbv, hno_ab⟩
      let S : Finset V := Finset.univ.filter
        (fun x => x ≠ v0 ∧ Relation.ReflTransGen (fun p q => p ≠ v0 ∧ q ≠ v0 ∧ ∃ e, ends e = s(p, q)) a x)
      have hv0S : v0 ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have hS_ne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, .refl⟩⟩
      have hT_ne : ((Finset.univ.erase v0) \ S).Nonempty :=
        ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ _⟩,
          fun h => hno_ab (Finset.mem_filter.mp h).2.2⟩⟩
      have hsep : ∀ e p q, ends e = s(p, q) → p ∈ S → q ∈ S ∨ q = v0 := by
        intro e p q he hpS
        by_cases hqv : q = v0
        · exact Or.inr hqv
        · left
          rcases (Finset.mem_filter.mp hpS).2 with ⟨hpv, hp_rt⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv, hp_rt.tail ⟨hpv, hqv, e, he⟩⟩
      have hf := reduce_cut_vertex hloop hbr v0 S hv0S hS_ne hT_ne hsep ih9 hV10
      exact ⟨fun _ => hf, three4Flows_of_hasNZ4Flow hf⟩
    have h2conn : ∀ v a b : V, a ≠ v → b ≠ v →
        Relation.ReflTransGen (fun x y => x ≠ v ∧ y ≠ v ∧ ∃ e, ends e = s(x, y)) a b := by
      intro v a b hav hbv
      by_contra hno; exact hcutv ⟨v, a, b, hav, hbv, hno⟩
    -- 5. Degree ≥ 4 vertex (Fleischner splitting)
    by_cases hdeg4 : ∃ v : V, 4 ≤ (incEdges ends v).card
    · rcases hdeg4 with ⟨v, hv4⟩
      exact reduce_deg_ge_four hloop hbr hsimple v (h2conn v) hv4 ih hV10
    have hcubic : ∀ v : V, (incEdges ends v).card = 3 := by
      intro v
      have h2 := hdeg_ge2 v
      have hne2 : (incEdges ends v).card ≠ 2 := fun h => hdeg2 ⟨v, h⟩
      have hlt4 : ¬ 4 ≤ (incEdges ends v).card := fun h => hdeg4 ⟨v, h⟩
      omega
    -- 6. 2-edge cut
    by_cases h2cut : ∃ S : Finset V, (cutEdges ends S).card = 2
    · rcases h2cut with ⟨S, hS2⟩
      have hf := reduce_two_edge_cut hloop hbr hcubic S hS2 ih9 hV10
      exact ⟨fun _ => hf, three4Flows_of_hasNZ4Flow hf⟩
    have h3ec : ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty →
        3 ≤ (cutEdges ends S).card := by
      intro S hS hSc
      have hpos : 0 < (cutEdges ends S).card := Finset.card_pos.mpr (hcut_pos S hS hSc)
      have hne1 : (cutEdges ends S).card ≠ 1 := bridgeless_cut_ne_one hbr S
      have hne2 : (cutEdges ends S).card ≠ 2 := fun h => h2cut ⟨S, h⟩
      omega
    -- 7. Triangle (C3)
    by_cases htri : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        (∃ e, ends e = s(a, b)) ∧ (∃ e, ends e = s(b, c)) ∧ (∃ e, ends e = s(c, a))
    · rcases htri with ⟨u, v, w, huv, hvw, hwu, ⟨euv, heuv⟩, ⟨evw, hevw⟩, ⟨ewu, hewu⟩⟩
      have hf := reduce_triangle hloop hbr hsimple hcubic u v w huv hvw hwu euv evw ewu
        heuv hevw hewu ih9 hV10
      exact ⟨fun _ => hf, three4Flows_of_hasNZ4Flow hf⟩
    have htri_free : ∀ a b c : V, a ≠ b → b ≠ c → c ≠ a →
        ¬ ((∃ e, ends e = s(a, b)) ∧ (∃ e, ends e = s(b, c)) ∧ (∃ e, ends e = s(c, a))) := by
      intro a b c hab hbc hca ⟨h1, h2, h3⟩; exact htri ⟨a, b, c, hab, hbc, hca, h1, h2, h3⟩
    -- 8. 4-cycle (C4)
    by_cases hc4 : ∃ u1 u2 u3 u4 : V,
        u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4 ∧
        (∃ e, ends e = s(u1, u2)) ∧ (∃ e, ends e = s(u2, u3)) ∧
        (∃ e, ends e = s(u3, u4)) ∧ (∃ e, ends e = s(u4, u1))
    · rcases hc4 with ⟨u1, u2, u3, u4, h12, h13, h14, h23, h24, h34,
        ⟨e12, he12⟩, ⟨e23, he23⟩, ⟨e34, he34⟩, ⟨e41, he41⟩⟩
      have hf := reduce_c4 hloop hsimple hcubic h3ec htri_free u1 u2 u3 u4
        h12 h13 h14 h23 h24 h34 e12 e23 e34 e41 he12 he23 he34 he41 ih9 hV10
      exact ⟨fun _ => hf, three4Flows_of_hasNZ4Flow hf⟩
    have hc4_free : ∀ u1 u2 u3 u4 : V,
        u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
        ¬ ((∃ e, ends e = s(u1, u2)) ∧ (∃ e, ends e = s(u2, u3)) ∧
           (∃ e, ends e = s(u3, u4)) ∧ (∃ e, ends e = s(u4, u1))) := by
      intro u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 ⟨h1, h2, h3, h4⟩
      exact hc4 ⟨u1, u2, u3, u4, h12, h13, h14, h23, h24, h34, h1, h2, h3, h4⟩
    -- 9. Simple 3-edge-connected cubic girth ≥ 5 graph on ≤ 10 vertices -> Petersen!
    exact petersen_case hloop hsimple hcubic htri_free hc4_free hV_ne hV10

end OMA.SmallThree4Flows

theorem OMA.solution : OMA.R_opg_three_4_flows_conjecture_R1_H2_R1.H1 := by
  intro V E _ _ _ ends _ hV10 _ _ hloop hbr _
  exact (OMA.SmallThree4Flows.main_ind (Fintype.card V + Fintype.card E) V E ends le_rfl hV10 hloop hbr).2

import OMAStatements.S_opg_4_flow_conjecture
import Mathlib

/-!
# 4-flow conjecture: graphs with a spanning connected even subgraph

We prove inline Jaeger's theorem: every finite multigraph that has a spanning connected
even subgraph (a connected subgraph through all vertices with every degree even; for
instance a Hamilton cycle) has a nowhere-zero `4`-flow. No Petersen-minor hypothesis is
needed for this class.

Proof outline.
* Parity join: inside a connected edge set `C`, every vertex parity defect of even total
  can be repaired by a `ZMod 2` edge vector supported on `C` (paths from a fixed root).
* Hence the complement `F` of `C` extends to an even edge set `A ⊇ F` with `A \ F ⊆ C`.
* Splitting-off induction: every even edge set carries a `±1` integer circulation
  supported exactly on it.
* With `±1` circulations `g₁` on `A` and `g₂` on `C`, `f = g₁ + 2 g₂` is a nowhere-zero
  `4`-flow, because `A ∪ C` is the whole edge set.

What remains of the conjecture is the class of bridgeless graphs with no Petersen minor and
no spanning connected even subgraph, split into
* `H1`: cubic graphs (every vertex has degree `3`, loops counted twice);
* `H2`: graphs with a vertex of degree other than `3`.
-/

namespace OMA.R_opg_4_flow_conjecture_R3

open Finset OMA.S_opg_4_flow_conjecture

/-- Cubic bridgeless graphs with no Petersen minor and no spanning connected even subgraph
have a nowhere-zero `4`-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head → ¬ HasMinor tail head petersen →
    (¬ ∃ C : Finset E,
      (∀ v, Even ((C.filter (fun e => tail e = v)).card +
        (C.filter (fun e => head e = v)).card)) ∧
      ∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ C, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) →
    (∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
      (Finset.univ.filter (fun e => head e = v)).card = 3) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

/-- Non-cubic bridgeless graphs with no Petersen minor and no spanning connected even
subgraph have a nowhere-zero `4`-flow. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head → ¬ HasMinor tail head petersen →
    (¬ ∃ C : Finset E,
      (∀ v, Even ((C.filter (fun e => tail e = v)).card +
        (C.filter (fun e => head e = v)).card)) ∧
      ∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ C, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) →
    (∃ v, (Finset.univ.filter (fun e => tail e = v)).card +
      (Finset.univ.filter (fun e => head e = v)).card ≠ 3) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

section Basic

/-- Splitting-off induction: an edge set of even degree at every vertex carries a `±1`
circulation supported exactly on it. Only `src` changes along the induction. -/
private theorem orient {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] (tgt : E → V) :
    ∀ (n : ℕ) (src : E → V) (A : Finset E), A.card = n →
    (∀ x, Even (∑ e ∈ A, ((if src e = x then 1 else 0) + (if tgt e = x then 1 else 0) : ℤ))) →
    ∃ g : E → ℤ, (∀ e ∈ A, g e = 1 ∨ g e = -1) ∧ (∀ e, e ∉ A → g e = 0) ∧
      ∀ x, ∑ e, g e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro src A hA _
    rw [Finset.card_eq_zero] at hA
    subst hA
    exact ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e), fun _ _ => rfl,
      fun x => by simp⟩
  | succ m ih =>
    intro src A hA hev
    by_cases hloop : ∃ e ∈ A, src e = tgt e
    · obtain ⟨e, he, hl⟩ := hloop
      obtain ⟨g, h1, h2, h3⟩ := ih src (A.erase e)
        (by rw [Finset.card_erase_of_mem he, hA]; rfl) (by
          intro x
          have hx := hev x
          rw [← Finset.add_sum_erase _ _ he] at hx
          obtain ⟨r, hr⟩ := hx
          refine ⟨r - (if src e = x then 1 else 0), ?_⟩
          rw [← hl] at hr
          linarith)
      refine ⟨Function.update g e 1, ?_, ?_, ?_⟩
      · intro e' he'
        by_cases h : e' = e
        · subst h; simp
        · rw [Function.update_of_ne h]; exact h1 e' (Finset.mem_erase.2 ⟨h, he'⟩)
      · intro e' he'
        have h : e' ≠ e := fun h => he' (h ▸ he)
        rw [Function.update_of_ne h]
        exact h2 e' (fun h' => he' (Finset.mem_of_mem_erase h'))
      · intro x
        refine (Finset.sum_congr rfl (fun e' _ => ?_)).trans (h3 x)
        by_cases h : e' = e
        · subst h; simp [hl]
        · rw [Function.update_of_ne h]
    · push Not at hloop
      have hne : A.Nonempty := by rw [← Finset.card_pos, hA]; omega
      obtain ⟨e, he⟩ := hne
      have hle := hloop e he
      have hex : ∃ e2 ∈ A, e2 ≠ e ∧ (src e2 = src e ∨ tgt e2 = src e) := by
        by_contra hno
        push Not at hno
        have hx := hev (src e)
        rw [← Finset.add_sum_erase _ _ he, Finset.sum_eq_zero] at hx
        · have h' : ¬ tgt e = src e := fun h => hle h.symm
          simp [h'] at hx
        · intro e' he'
          obtain ⟨hne', hA'⟩ := Finset.mem_erase.1 he'
          have := hno e' hA' hne'
          simp [this.1, this.2]
      obtain ⟨e2, he2, hne2, hinc⟩ := hex
      have hl2 := hloop e2 he2
      set v := src e with hv
      set u := tgt e with hu
      set w := if src e2 = v then tgt e2 else src e2 with hw
      set s : ℤ := if src e2 = v then -1 else 1 with hs
      have hends : ∀ x, ((if src e2 = x then 1 else 0) + (if tgt e2 = x then 1 else 0) : ℤ) =
          (if v = x then 1 else 0) + (if w = x then 1 else 0) := by
        intro x
        by_cases h : src e2 = v
        · simp only [hw, h, if_true]
        · have ht : tgt e2 = v := hinc.resolve_left h
          simp only [hw, h, if_false, ht]
          ring
      have hcut : ∀ x, s * ((if tgt e2 = x then 1 else 0) - (if src e2 = x then 1 else 0) : ℤ) =
          (if v = x then 1 else 0) - (if w = x then 1 else 0) := by
        intro x
        by_cases h : src e2 = v
        · simp only [hs, hw, h, if_true]
          ring
        · have ht : tgt e2 = v := hinc.resolve_left h
          simp only [hs, hw, h, if_false, ht]
          ring
      let src' := Function.update src e w
      have hsrc' : ∀ e', e' ≠ e → src' e' = src e' := fun e' h => Function.update_of_ne h _ _
      have heA : e ∈ A.erase e2 := Finset.mem_erase.2 ⟨hne2.symm, he⟩
      obtain ⟨g, h1, h2, h3⟩ := ih src' (A.erase e2)
        (by rw [Finset.card_erase_of_mem he2, hA]; rfl) (by
          intro x
          have hx := hev x
          rw [← Finset.add_sum_erase _ _ he2, ← Finset.add_sum_erase _ _ heA] at hx
          rw [← Finset.add_sum_erase _ _ heA]
          have hrest : ∑ e' ∈ (A.erase e2).erase e,
              ((if src e' = x then 1 else 0) + (if tgt e' = x then 1 else 0) : ℤ) =
              ∑ e' ∈ (A.erase e2).erase e,
              ((if src' e' = x then 1 else 0) + (if tgt e' = x then 1 else 0) : ℤ) := by
            refine Finset.sum_congr rfl (fun e' he' => ?_)
            rw [hsrc' e' (Finset.ne_of_mem_erase he')]
          rw [hrest, hends x] at hx
          have hse : src' e = w := Function.update_self _ _ _
          rw [hse]
          obtain ⟨r, hr⟩ := hx
          refine ⟨r - (if v = x then 1 else 0), ?_⟩
          linarith)
      have hg2 : g e2 = 0 := h2 e2 (by simp)
      refine ⟨Function.update g e2 (s * g e), ?_, ?_, ?_⟩
      · intro e' he'
        by_cases h : e' = e2
        · subst h
          simp only [Function.update_self]
          rcases h1 e heA with h | h <;> rw [h] <;> by_cases hc : src e' = v <;> simp [hs, hc]
        · rw [Function.update_of_ne h]; exact h1 e' (Finset.mem_erase.2 ⟨h, he'⟩)
      · intro e' he'
        have h : e' ≠ e2 := fun h => he' (h ▸ he2)
        rw [Function.update_of_ne h]
        exact h2 e' (fun h' => he' (Finset.mem_of_mem_erase h'))
      · intro x
        have key : ∑ e', (Function.update g e2 (s * g e) e' *
              ((if tgt e' = x then 1 else 0) - (if src e' = x then 1 else 0)) -
            g e' * ((if tgt e' = x then 1 else 0) - (if src' e' = x then 1 else 0))) = 0 := by
          rw [Finset.sum_eq_add_of_mem e e2 (Finset.mem_univ _) (Finset.mem_univ _) hne2.symm]
          · have hse : src' e = w := Function.update_self _ _ _
            rw [Function.update_of_ne hne2.symm, Function.update_self, hse, hg2,
              hsrc' e2 hne2]
            have := hcut x
            rw [← hv, ← hu]
            linear_combination (g e) * this
          · intro c _ hc
            rw [Function.update_of_ne hc.2, hsrc' c hc.1]
            ring
        rw [Finset.sum_sub_distrib, h3 x, sub_zero] at key
        exact key

/-- Single-sum form of the conservation law. -/
private theorem cons_iff {V E : Type} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (f : E → ℤ) (x : V) :
    ∑ e, f e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) =
      ∑ e ∈ univ.filter (fun e => tgt e = x), f e -
        ∑ e ∈ univ.filter (fun e => src e = x), f e := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs <;> ring


/-- Mod-2 incidence of an edge with a vertex (a loop counts twice, i.e. zero). -/
private def inc {V E : Type} [DecidableEq V] (tail head : E → V) (e : E) (v : V) : ZMod 2 :=
  (if tail e = v then 1 else 0) + (if head e = v then 1 else 0)

/-- Parity join along walks: if `w` is reachable from `u` inside `C`, some `ZMod 2` edge
vector supported on `C` has odd degree exactly at `u` and `w` (none if `u = w`). -/
private theorem join {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (C : Finset E) (u : V) :
    ∀ w, Relation.ReflTransGen
        (fun x y => ∃ e ∈ C, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w →
    ∃ z : E → ZMod 2, (∀ e, e ∉ C → z e = 0) ∧ ∀ v,
      ∑ e, z e * inc tail head e v = (if u = v then 1 else 0) + (if w = v then 1 else 0) := by
  classical
  intro w hw
  induction hw with
  | refl =>
    refine ⟨0, fun _ _ => rfl, fun v => ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    split_ifs <;> decide
  | tail _ hbc ih =>
    obtain ⟨z, hz0, hz⟩ := ih
    obtain ⟨e, heC, hor⟩ := hbc
    refine ⟨z + Pi.single e (1 : ZMod 2), fun e' he' => ?_, fun v => ?_⟩
    · have hne : e' ≠ e := fun h => he' (h ▸ heC)
      simp [hz0 e' he', hne]
    · have hs : ∑ e', (z + Pi.single e (1 : ZMod 2) : E → ZMod 2) e' * inc tail head e' v =
          ∑ e', z e' * inc tail head e' v + inc tail head e v := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hs, hz v, inc]
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> split_ifs <;> decide

/-- Jaeger: a multigraph with a spanning connected even subgraph has a nowhere-zero
`4`-flow. -/
private theorem four_flow_of_spanning {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (C : Finset E)
    (hev : ∀ v, Even ((C.filter (fun e => tail e = v)).card +
      (C.filter (fun e => head e = v)).card))
    (hcon : ∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ C, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  classical
  rcases isEmpty_or_nonempty V with hV | hVne
  · have : IsEmpty E := ⟨fun e => hV.false (tail e)⟩
    exact ⟨0, fun e => isEmptyElim e, fun v => isEmptyElim v⟩
  obtain ⟨r⟩ := hVne
  choose Z hZ0 hZ using fun v => join tail head C r v (hcon r v)
  let c : E → ZMod 2 := fun e => if e ∈ C then 0 else 1
  let d : V → ZMod 2 := fun v => ∑ e, c e * inc tail head e v
  let x : E → ZMod 2 := fun e => ∑ v, d v * Z v e
  let y : E → ZMod 2 := fun e => if e ∈ C then x e else 1
  have hsum_inc : ∀ e, ∑ v, inc tail head e v = 0 := by
    intro e
    simp only [inc, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    decide
  have hd_sum : ∑ v, d v = 0 := by
    simp only [d]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun e _ => ?_)
    rw [← Finset.mul_sum, hsum_inc e, mul_zero]
  have hx : ∀ w, ∑ e, x e * inc tail head e w = d w := by
    intro w
    have h1 : ∀ v, ∑ e, d v * Z v e * inc tail head e w =
        d v * ((if r = w then 1 else 0) + (if v = w then 1 else 0)) := by
      intro v
      rw [← hZ v w, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    simp only [x, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun v _ => h1 v)]
    have h2 : ∀ v, d v * ((if r = w then 1 else 0) + (if v = w then 1 else 0)) =
        d v * (if r = w then 1 else 0) + (if v = w then d v else 0) := fun v => by
      rw [mul_add]
      congr 1
      rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl (fun v _ => h2 v), Finset.sum_add_distrib, ← Finset.sum_mul,
      hd_sum, zero_mul, zero_add, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hy_eq : ∀ e, y e = x e + c e := by
    intro e
    by_cases he : e ∈ C
    · simp [y, c, he]
    · have : x e = 0 := Finset.sum_eq_zero (fun v _ => by rw [hZ0 v e he, mul_zero])
      simp [y, c, he, this]
  have hy : ∀ w, ∑ e, y e * inc tail head e w = 0 := by
    intro w
    simp only [hy_eq, add_mul, Finset.sum_add_distrib, hx w]
    show d w + d w = 0
    generalize d w = a
    revert a
    decide
  have hy01 : ∀ e, y e = 0 ∨ y e = 1 := by
    intro e
    generalize y e = a
    revert a
    decide
  let A : Finset E := Finset.univ.filter (fun e => y e = 1)
  have hEA : ∀ w, Even (∑ e ∈ A,
      ((if tail e = w then 1 else 0) + (if head e = w then 1 else 0) : ℤ)) := by
    intro w
    rw [even_iff_two_dvd]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    rw [← hy w]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rcases hy01 e with h | h
    · rw [h, zero_mul, if_neg (by decide)]
    · rw [h, one_mul, if_pos rfl, inc]
  have hEC : ∀ w, Even (∑ e ∈ C,
      ((if tail e = w then 1 else 0) + (if head e = w then 1 else 0) : ℤ)) := by
    intro w
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    exact_mod_cast hev w
  obtain ⟨g1, hg1A, hg10, hg1c⟩ := orient head _ tail A rfl hEA
  obtain ⟨g2, hg2C, hg20, hg2c⟩ := orient head _ tail C rfl hEC
  refine ⟨fun e => g1 e + 2 * g2 e, fun e => ?_, fun v => ?_⟩
  · by_cases he : e ∈ C
    · by_cases heA : e ∈ A
      · rcases hg1A e heA with h1 | h1 <;> rcases hg2C e he with h2 | h2 <;>
          simp only [h1, h2] <;> norm_num
      · rcases hg2C e he with h2 | h2 <;> simp only [hg10 e heA, h2] <;> norm_num
    · have heA : e ∈ A := by simp [A, y, he]
      rcases hg1A e heA with h1 | h1 <;> simp only [h1, hg20 e he] <;> norm_num
  · have key : ∑ e, (g1 e + 2 * g2 e) *
        ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0)) =
        ∑ e, g1 e * ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0)) +
          2 * ∑ e, g2 e * ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    have hc := cons_iff tail head (fun e => g1 e + 2 * g2 e) v
    rw [key, hg1c v, hg2c v] at hc
    linarith

end Basic

theorem main : H1 → H2 → type_of% @OMA.S_opg_4_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ tail head hbr hno
  by_cases hsp : ∃ C : Finset E,
      (∀ v, Even ((C.filter (fun e => tail e = v)).card +
        (C.filter (fun e => head e = v)).card)) ∧
      ∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ C, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w
  · obtain ⟨C, hev, hcon⟩ := hsp
    exact four_flow_of_spanning tail head C hev hcon
  · by_cases hcub : ∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
        (Finset.univ.filter (fun e => head e = v)).card = 3
    · exact h1 V E tail head hbr hno hsp hcub
    · push Not at hcub
      exact h2 V E tail head hbr hno hsp hcub

end OMA.R_opg_4_flow_conjecture_R3

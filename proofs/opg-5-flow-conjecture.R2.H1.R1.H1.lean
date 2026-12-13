import OMAReductions.R_opg_5_flow_conjecture_R2_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of Jaeger's Two-Spanning-Subgraphs → Nowhere-Zero 4-Flow Theorem for Multigraphs

Proves `OMA.R_opg_5_flow_conjecture_R2_H1_R1.H1`: if a finite multigraph `(V, E, tail, head)`
admits two edge-disjoint spanning connected subgraphs `T₁, T₂`, then it admits a nowhere-zero
4-flow `f : E → ℤ`.

Proof overview:
1. Using the spanning connectivity of `T₁`, every edge outside `T₁` closes a fundamental
   `ZMod 2`-circulation supported in `{e} ∪ T₁`. Summing over `E \ T₁` gives a `ZMod 2`-circulation
   `φ₁` equal to `1` on `E \ T₁`.
2. Similarly, using `T₂` and `Disjoint T₁ T₂`, summing fundamental circulations over `T₁` gives a
   `ZMod 2`-circulation `φ₂` equal to `1` on `T₁`. Hence every edge satisfies `φ₁ e = 1 ∨ φ₂ e = 1`.
3. Every `ZMod 2`-circulation `φ` lifts to a `{-1, 0, 1}`-valued integer flow `g : E → ℤ` with
   `g e ≠ 0 ↔ φ e ≠ 0`, proved by strong induction on `|supp φ|` via peeling a maximal
   edge-simple oriented trail (whose endpoints must coincide by `ZMod 2`-parity).
4. Combining the lifted flows as `f e := 2 * g₁ e + g₂ e` gives an integer flow with
   `0 < |f e| ≤ 3 < 4` on every edge.
-/

namespace OMA.OpG5FlowR2H1R1H1

open Finset BigOperators
open OMA.S_opg_5_flow_conjecture

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private def divMod2 {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (φ : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e : E, ((if head e = v then φ e else 0) + (if tail e = v then φ e else 0))

private lemma divMod2_zero {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V) (v : V) :
    divMod2 tail head (fun _ => 0) v = 0 := by
  simp [divMod2]

private lemma divMod2_add {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (φ ψ : E → ZMod 2) (v : V) :
    divMod2 tail head (fun e => φ e + ψ e) v = divMod2 tail head φ v + divMod2 tail head ψ v := by
  unfold divMod2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

private lemma divMod2_sum {V E ι : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (s : Finset ι) (Φ : ι → E → ZMod 2) (v : V) :
    divMod2 tail head (fun e => ∑ i ∈ s, Φ i e) v = ∑ i ∈ s, divMod2 tail head (Φ i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divMod2_zero]
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [divMod2_add, ih]

private def singleMod2 {E : Type} [DecidableEq E] (e₀ : E) : E → ZMod 2 :=
  fun e => if e = e₀ then 1 else 0

private lemma divMod2_single {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (e₀ : E) (v : V) :
    divMod2 tail head (singleMod2 e₀) v =
      (if v = tail e₀ then 1 else 0) + (if v = head e₀ then 1 else 0) := by
  unfold divMod2 singleMod2
  rw [Finset.sum_eq_single e₀]
  · simp [eq_comm, add_comm]
  · intro e _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ e₀) h

private lemma exists_path_mod2 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (T : Finset E) {u w : V}
    (h : Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) :
    ∃ π : E → ZMod 2, (∀ e, π e ≠ 0 → e ∈ T) ∧
      ∀ v : V, divMod2 tail head π v = (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  induction h with
  | refl =>
    refine ⟨fun _ => 0, fun _ h0 => absurd rfl h0, fun v => ?_⟩
    rw [divMod2_zero, zmod2_add_self]
  | @tail x y _ hxy ih =>
    obtain ⟨π, hsupp, hdiv⟩ := ih
    obtain ⟨e₀, he₀T, hdir⟩ := hxy
    refine ⟨fun e => π e + singleMod2 e₀ e, ?_, ?_⟩
    · intro e hne
      by_cases he : e = e₀
      · exact he ▸ he₀T
      · apply hsupp
        simpa [singleMod2, he] using hne
    · intro v
      rw [divMod2_add, hdiv v, divMod2_single]
      have hedge : (if v = tail e₀ then (1 : ZMod 2) else 0) + (if v = head e₀ then 1 else 0) =
          (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
        rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh]
        · rw [ht, hh, add_comm]
      rw [hedge]
      calc
        ((if v = u then (1 : ZMod 2) else 0) + (if v = x then 1 else 0)) +
            ((if v = x then 1 else 0) + (if v = y then 1 else 0))
            = (if v = u then 1 else 0) +
                (((if v = x then 1 else 0) + (if v = x then 1 else 0)) +
                  (if v = y then 1 else 0)) := by ring
        _ = (if v = u then 1 else 0) + (if v = y then 1 else 0) := by
              rw [zmod2_add_self, zero_add]

private lemma exists_circ_on_compl {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (T A : Finset E) (hdisj : Disjoint A T)
    (hconn : ∀ u w : V, Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) :
    ∃ φ : E → ZMod 2, (∀ v : V, divMod2 tail head φ v = 0) ∧ ∀ e ∈ A, φ e = 1 := by
  have hfund : ∀ a : E, ∃ ψ : E → ZMod 2,
      (∀ v : V, divMod2 tail head ψ v = 0) ∧
      (∀ e : E, e ≠ a → ψ e ≠ 0 → e ∈ T) ∧
      (a ∉ T → ψ a = 1) := by
    intro a
    obtain ⟨π, hsupp, hdiv⟩ := exists_path_mod2 tail head T (hconn (tail a) (head a))
    refine ⟨fun e => singleMod2 a e + π e, ?_, ?_, ?_⟩
    · intro v
      rw [divMod2_add, divMod2_single, hdiv v, zmod2_add_self]
    · intro e hne hψ
      apply hsupp
      simpa [singleMod2, hne] using hψ
    · intro haT
      have hπ0 : π a = 0 := by
        by_contra hne
        exact haT (hsupp a hne)
      simp [singleMod2, hπ0]
  choose Ψ hΨdiv hΨsupp hΨval using hfund
  refine ⟨fun e => ∑ a ∈ A, Ψ a e, ?_, ?_⟩
  · intro v
    rw [divMod2_sum]
    exact Finset.sum_eq_zero fun a _ => hΨdiv a v
  · intro e heA
    have heT : e ∉ T := Finset.disjoint_left.mp hdisj heA
    dsimp only
    rw [Finset.sum_eq_single e]
    · exact hΨval e heT
    · intro a _ hne
      by_contra hnz
      exact heT (hΨsupp a e (Ne.symm hne) hnz)
    · intro h
      exact absurd heA h

private def src {V E : Type} (tail head : E → V) (p : E × Bool) : V :=
  if p.2 then tail p.1 else head p.1

private def dst {V E : Type} (tail head : E → V) (p : E × Bool) : V :=
  if p.2 then head p.1 else tail p.1

private def sgn (p : E × Bool) : ℤ :=
  if p.2 then 1 else -1

private def IsChain {V E : Type} (tail head : E → V) : V → V → List (E × Bool) → Prop
  | u, w, [] => u = w
  | u, w, p :: rest => src tail head p = u ∧ IsChain tail head (dst tail head p) w rest

private lemma isChain_append_singleton {V E : Type} (tail head : E → V)
    {u w : V} {L : List (E × Bool)} (h : IsChain tail head u w L)
    (p : E × Bool) (hp : src tail head p = w) :
    IsChain tail head u (dst tail head p) (L ++ [p]) := by
  induction L generalizing u with
  | nil =>
    simp only [IsChain] at h
    subst h
    exact ⟨hp, rfl⟩
  | cons q rest ih =>
    exact ⟨h.1, ih h.2⟩

private def Trail {V E : Type} (tail head : E → V) (S : Finset E) (u w : V)
    (L : List (E × Bool)) : Prop :=
  (L.map Prod.fst).Nodup ∧ (∀ p ∈ L, p.1 ∈ S) ∧ IsChain tail head u w L

private lemma trail_append_singleton {V E : Type} (tail head : E → V) {S : Finset E}
    {u w : V} {L : List (E × Bool)} (h : Trail tail head S u w L)
    (p : E × Bool) (hpS : p.1 ∈ S) (hp_not : p.1 ∉ L.map Prod.fst)
    (hp_src : src tail head p = w) :
    Trail tail head S u (dst tail head p) (L ++ [p]) := by
  refine ⟨?_, ?_, isChain_append_singleton tail head h.2.2 p hp_src⟩
  · rw [List.map_append, List.map_singleton]
    exact List.nodup_append'.2 ⟨h.1, List.nodup_singleton _, fun a ha hb =>
      hp_not (List.mem_singleton.mp hb ▸ ha)⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.2.1 q hq
    · rw [List.mem_singleton.mp hq]
      exact hpS

private lemma trail_length_le {V E : Type} [DecidableEq E] (tail head : E → V) {S : Finset E}
    {u w : V} {L : List (E × Bool)} (h : Trail tail head S u w L) :
    L.length ≤ S.card := by
  have hsub : (L.map Prod.fst).toFinset ⊆ S := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact h.2.1 p hp
  calc
    L.length = (L.map Prod.fst).length := by simp
    _ = (L.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma divMod2_trail {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {u w : V} {L : List (E × Bool)}
    (hnd : (L.map Prod.fst).Nodup) (hch : IsChain tail head u w L) (v : V) :
    divMod2 tail head (fun e => if e ∈ L.map Prod.fst then 1 else 0) v =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  induction L generalizing u with
  | nil =>
    simp only [IsChain] at hch
    subst hch
    simp [divMod2_zero, zmod2_add_self]
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hp_not, hnd_rest⟩
    rcases hch with ⟨hsrc, hch_rest⟩
    have hsplit : (fun e : E => if e ∈ (p :: rest).map Prod.fst then (1 : ZMod 2) else 0) =
        fun e => singleMod2 p.1 e + (if e ∈ rest.map Prod.fst then 1 else 0) := by
      funext e
      by_cases he : e = p.1
      · subst he
        simp [singleMod2, hp_not]
      · simp [singleMod2, he]
    rw [hsplit, divMod2_add, divMod2_single, ih hnd_rest hch_rest]
    have hp_end : (if v = tail p.1 then (1 : ZMod 2) else 0) + (if v = head p.1 then 1 else 0) =
        (if v = src tail head p then 1 else 0) + (if v = dst tail head p then 1 else 0) := by
      rcases p with ⟨e, b⟩
      cases b <;> simp [src, dst, add_comm]
    rw [hp_end, hsrc]
    calc
      ((if v = u then (1 : ZMod 2) else 0) + (if v = dst tail head p then 1 else 0)) +
          ((if v = dst tail head p then 1 else 0) + (if v = w then 1 else 0))
          = (if v = u then 1 else 0) +
              (((if v = dst tail head p then 1 else 0) + (if v = dst tail head p then 1 else 0)) +
                (if v = w then 1 else 0)) := by ring
      _ = (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
            rw [zmod2_add_self, zero_add]

private def flowOfTrail {E : Type} [DecidableEq E] : List (E × Bool) → E → ℤ
  | [], _ => 0
  | p :: rest, e => (if e = p.1 then sgn p else 0) + flowOfTrail rest e

private lemma flowOfTrail_notMem {E : Type} [DecidableEq E] {L : List (E × Bool)} {e : E}
    (he : e ∉ L.map Prod.fst) : flowOfTrail L e = 0 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at he
    simp [flowOfTrail, he.1, ih he.2]

private lemma flowOfTrail_mem {E : Type} [DecidableEq E] {L : List (E × Bool)}
    (hnd : (L.map Prod.fst).Nodup) {e : E} (he : e ∈ L.map Prod.fst) :
    flowOfTrail L e = 1 ∨ flowOfTrail L e = -1 := by
  induction L with
  | nil => simp at he
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hp_not, hnd_rest⟩
    simp only [List.map_cons, List.mem_cons] at he
    by_cases hpe : e = p.1
    · subst hpe
      rw [flowOfTrail, if_pos rfl, flowOfTrail_notMem hp_not, add_zero]
      rcases p with ⟨e₀, b⟩
      cases b <;> simp [sgn]
    · rw [flowOfTrail, if_neg hpe, zero_add]
      exact ih hnd_rest (he.resolve_left hpe)

private def netFlow {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (f : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))

private lemma netFlow_zero_iff {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (f : E → ℤ) :
    (∀ v : V, netFlow tail head f v = 0) ↔
      ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  constructor <;> intro h v
  · have hv := h v
    unfold netFlow at hv
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero] at hv
    exact hv
  · unfold netFlow
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]
    exact h v

private lemma netFlow_add {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (f g : E → ℤ) (v : V) :
    netFlow tail head (fun e => f e + g e) v = netFlow tail head f v + netFlow tail head g v := by
  unfold netFlow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

private lemma netFlow_flowOfTrail {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {u w : V} {L : List (E × Bool)} (hch : IsChain tail head u w L) (v : V) :
    netFlow tail head (flowOfTrail L) v = (if v = w then 1 else 0) - (if v = u then 1 else 0) := by
  induction L generalizing u with
  | nil =>
    simp only [IsChain] at hch
    subst hch
    simp [netFlow, flowOfTrail]
  | cons p rest ih =>
    rcases hch with ⟨hsrc, hch_rest⟩
    have hstep : netFlow tail head (fun e => if e = p.1 then sgn p else 0) v =
        (if v = dst tail head p then 1 else 0) - (if v = src tail head p then 1 else 0) := by
      unfold netFlow
      rw [Finset.sum_eq_single p.1]
      · rcases p with ⟨e₀, b⟩
        cases b
        · simp [src, dst, sgn, eq_comm]
          split_ifs <;> ring
        · simp [src, dst, sgn, eq_comm]
      · intro e _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ p.1) h
    have hfun : flowOfTrail (p :: rest) =
        fun e => (if e = p.1 then sgn p else 0) + flowOfTrail rest e := by
      funext e; rfl
    rw [hfun, netFlow_add, hstep, hsrc, ih hch_rest]
    ring

private lemma exists_closed_trail {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (φ : E → ZMod 2) (hdiv : ∀ v : V, divMod2 tail head φ v = 0)
    (e₀ : E) (he₀ : φ e₀ ≠ 0) :
    ∃ (u : V) (L : List (E × Bool)),
      Trail tail head (Finset.univ.filter (fun e => φ e ≠ 0)) u u L ∧ 1 ≤ L.length := by
  classical
  let S : Finset E := Finset.univ.filter (fun e => φ e ≠ 0)
  have he₀S : e₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩
  let K : Finset ℕ := (Finset.range (S.card + 1)).filter fun k =>
    ∃ (u w : V) (L : List (E × Bool)), Trail tail head S u w L ∧ L.length = k ∧ 1 ≤ L.length
  have h1K : 1 ∈ K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e₀, he₀S⟩
      omega
    · refine ⟨tail e₀, head e₀, [(e₀, true)], ?_, rfl, le_rfl⟩
      refine ⟨by simp, fun p hp => ?_, ?_⟩
      · rw [List.mem_singleton.mp hp]
        exact he₀S
      · exact ⟨rfl, rfl⟩
  let kmax : ℕ := K.max' ⟨1, h1K⟩
  have hkmax_mem : kmax ∈ K := Finset.max'_mem K ⟨1, h1K⟩
  obtain ⟨u, w, L, hLtrail, hLlen, hLpos⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have huw : u = w := by
    by_contra hne
    let ψ : E → ZMod 2 := fun e => if e ∈ L.map Prod.fst then 1 else 0
    have hψw : divMod2 tail head ψ w = 1 := by
      have hd := divMod2_trail tail head hLtrail.1 hLtrail.2.2 w
      simp only [Ne.symm hne, ↓reduceIte, zero_add] at hd
      exact hd
    have hsum_ne : divMod2 tail head (fun e => φ e + ψ e) w ≠ 0 := by
      rw [divMod2_add, hdiv w, hψw, zero_add]
      decide
    have hex : ∃ e₁ : E,
        (if head e₁ = w then φ e₁ + ψ e₁ else 0) +
          (if tail e₁ = w then φ e₁ + ψ e₁ else 0) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsum_ne (Finset.sum_eq_zero fun e _ => hall e)
    obtain ⟨e₁, he₁⟩ := hex
    have hφψ_ne : φ e₁ + ψ e₁ ≠ 0 := by
      intro h0
      simp [h0] at he₁
    have hinc : head e₁ = w ∨ tail e₁ = w := by
      by_contra hno
      push Not at hno
      simp [hno.1, hno.2] at he₁
    have he₁_notMem : e₁ ∉ L.map Prod.fst := by
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      have hφ1 : φ p.1 = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp (hLtrail.2.1 p hp)).2
      have hψ1 : ψ p.1 = 1 := if_pos hmem
      rw [hφ1, hψ1] at hφψ_ne
      exact hφψ_ne (zmod2_add_self 1)
    have he₁S : e₁ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, ?_⟩
      have hψ0 : ψ e₁ = 0 := if_neg he₁_notMem
      simpa [hψ0] using hφψ_ne
    let p₁ : E × Bool := if tail e₁ = w then (e₁, true) else (e₁, false)
    have hp₁_fst : p₁.1 = e₁ := by
      dsimp [p₁]
      split_ifs <;> rfl
    have hp₁_src : src tail head p₁ = w := by
      dsimp [p₁]
      split_ifs with ht
      · simpa [src] using ht
      · have hh : head e₁ = w := hinc.resolve_right ht
        simpa [src] using hh
    have hL'_trail : Trail tail head S u (dst tail head p₁) (L ++ [p₁]) :=
      trail_append_singleton tail head hLtrail p₁ (hp₁_fst.symm ▸ he₁S)
        (hp₁_fst.symm ▸ he₁_notMem) hp₁_src
    have hL'_len : (L ++ [p₁]).length = kmax + 1 := by
      simp [hLlen]
    have hL'_le : kmax + 1 ≤ S.card := by
      rw [← hL'_len]
      exact trail_length_le tail head hL'_trail
    have hksucc_mem : kmax + 1 ∈ K :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨u, dst tail head p₁, L ++ [p₁], hL'_trail, hL'_len, by omega⟩⟩
    have hle : kmax + 1 ≤ kmax := Finset.le_max' K (kmax + 1) hksucc_mem
    omega
  subst huw
  exact ⟨u, L, hLtrail, hLpos⟩

private lemma lift_mod2_circ {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) :
    ∀ (n : ℕ) (φ : E → ZMod 2),
      (Finset.univ.filter (fun e => φ e ≠ 0)).card = n →
      (∀ v : V, divMod2 tail head φ v = 0) →
      ∃ g : E → ℤ,
        (∀ v : V, netFlow tail head g v = 0) ∧
        ∀ e : E, (φ e = 0 → g e = 0) ∧ (φ e ≠ 0 → g e = 1 ∨ g e = -1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro φ hcard hdiv
    let S : Finset E := Finset.univ.filter (fun e => φ e ≠ 0)
    by_cases hS : S.Nonempty
    · obtain ⟨e₀, he₀S⟩ := hS
      have he₀ : φ e₀ ≠ 0 := (Finset.mem_filter.mp he₀S).2
      obtain ⟨u, L, hLtrail, hLpos⟩ := exists_closed_trail tail head φ hdiv e₀ he₀
      let ψ : E → ZMod 2 := fun e => if e ∈ L.map Prod.fst then 1 else 0
      let φ' : E → ZMod 2 := fun e => φ e + ψ e
      have hψdiv : ∀ v : V, divMod2 tail head ψ v = 0 := by
        intro v
        rw [divMod2_trail tail head hLtrail.1 hLtrail.2.2 v, zmod2_add_self]
      have hφ'div : ∀ v : V, divMod2 tail head φ' v = 0 := by
        intro v
        rw [divMod2_add, hdiv v, hψdiv v, add_zero]
      let S' : Finset E := Finset.univ.filter (fun e => φ' e ≠ 0)
      have hS'_ssub : S' ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          have he' : φ' e ≠ 0 := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
          by_contra hφ0
          have he_not : e ∉ L.map Prod.fst := by
            intro hmem
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
            exact (Finset.mem_filter.mp (hLtrail.2.1 p hp)).2 hφ0
          have hψ0 : ψ e = 0 := if_neg he_not
          exact he' (by simp [φ', hφ0, hψ0])
        · intro heq
          have hLne : L ≠ [] := by
            intro hnil
            rw [hnil] at hLpos
            simp at hLpos
          obtain ⟨p, rest, hLcons⟩ := List.exists_cons_of_ne_nil hLne
          have hpL : p ∈ L := by rw [hLcons]; simp
          have hpS : p.1 ∈ S := hLtrail.2.1 p hpL
          have hpS' : p.1 ∈ S' := heq.symm ▸ hpS
          have hp_ne : φ' p.1 ≠ 0 := (Finset.mem_filter.mp hpS').2
          have hφ1 : φ p.1 = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hpS).2
          have hψ1 : ψ p.1 = 1 := if_pos (List.mem_map.mpr ⟨p, hpL, rfl⟩)
          exact hp_ne (by simp [φ', hφ1, hψ1, zmod2_add_self])
      have hcard_lt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hS'_ssub
      obtain ⟨g', hg'flow, hg'val⟩ := ih S'.card hcard_lt φ' rfl hφ'div
      refine ⟨fun e => flowOfTrail L e + g' e, ?_, ?_⟩
      · intro v
        rw [netFlow_add, netFlow_flowOfTrail tail head hLtrail.2.2 v, sub_self, zero_add, hg'flow v]
      · intro e
        by_cases heL : e ∈ L.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp heL
          have hpS : p.1 ∈ S := hLtrail.2.1 p hp
          have hφ1 : φ p.1 = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hpS).2
          have hψ1 : ψ p.1 = 1 := if_pos heL
          have hφ'0 : φ' p.1 = 0 := by simp [φ', hφ1, hψ1, zmod2_add_self]
          have hg'0 : g' p.1 = 0 := (hg'val p.1).1 hφ'0
          refine ⟨fun h0 => absurd h0 (Finset.mem_filter.mp hpS).2, fun _ => ?_⟩
          dsimp only
          rw [hg'0, add_zero]
          exact flowOfTrail_mem hLtrail.1 heL
        · have hflow0 : flowOfTrail L e = 0 := flowOfTrail_notMem heL
          have hψ0 : ψ e = 0 := if_neg heL
          have hφ'eq : φ' e = φ e := by simp [φ', hψ0]
          dsimp only
          rw [hflow0, zero_add, ← hφ'eq]
          exact hg'val e
    · refine ⟨fun _ => 0, fun _ => by simp [netFlow], fun e => ⟨fun _ => rfl, fun hne => ?_⟩⟩
      exact absurd ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩⟩ hS

end OMA.OpG5FlowR2H1R1H1

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R2_H1_R1.H1 := by
  classical
  intro V E _ _ _ tail head ⟨T₁, T₂, hdisj, hconn₁, hconn₂⟩
  obtain ⟨φ₁, hdiv₁, hval₁⟩ :=
    OMA.OpG5FlowR2H1R1H1.exists_circ_on_compl tail head T₁ (Finset.univ \ T₁)
      Finset.sdiff_disjoint hconn₁
  obtain ⟨φ₂, hdiv₂, hval₂⟩ :=
    OMA.OpG5FlowR2H1R1H1.exists_circ_on_compl tail head T₂ T₁ hdisj hconn₂
  obtain ⟨g₁, hg₁flow, hg₁val⟩ :=
    OMA.OpG5FlowR2H1R1H1.lift_mod2_circ tail head _ φ₁ rfl hdiv₁
  obtain ⟨g₂, hg₂flow, hg₂val⟩ :=
    OMA.OpG5FlowR2H1R1H1.lift_mod2_circ tail head _ φ₂ rfl hdiv₂
  refine ⟨fun e => 2 * g₁ e + g₂ e, ?_, ?_⟩
  · intro e
    have hcov : φ₁ e ≠ 0 ∨ φ₂ e ≠ 0 := by
      by_cases he : e ∈ T₁
      · right
        rw [hval₂ e he]
        decide
      · left
        rw [hval₁ e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩)]
        decide
    have h1 : g₁ e = 0 ∨ g₁ e = 1 ∨ g₁ e = -1 := by
      by_cases h0 : φ₁ e = 0
      · exact Or.inl ((hg₁val e).1 h0)
      · exact Or.inr ((hg₁val e).2 h0)
    have h2 : g₂ e = 0 ∨ g₂ e = 1 ∨ g₂ e = -1 := by
      by_cases h0 : φ₂ e = 0
      · exact Or.inl ((hg₂val e).1 h0)
      · exact Or.inr ((hg₂val e).2 h0)
    rcases hcov with hne1 | hne2
    · rcases (hg₁val e).2 hne1 with hg1 | hg1 <;>
      rcases h2 with hg2 | hg2 | hg2 <;>
      · dsimp only; rw [hg1, hg2]; norm_num
    · rcases (hg₂val e).2 hne2 with hg2 | hg2 <;>
      rcases h1 with hg1 | hg1 | hg1 <;>
      · dsimp only; rw [hg1, hg2]; norm_num
  · rw [← OMA.OpG5FlowR2H1R1H1.netFlow_zero_iff]
    intro v
    have h2g1 : OMA.OpG5FlowR2H1R1H1.netFlow tail head (fun e => 2 * g₁ e) v = 0 := by
      have h := OMA.OpG5FlowR2H1R1H1.netFlow_add tail head g₁ g₁ v
      have hfun : (fun e => 2 * g₁ e) = fun e => g₁ e + g₁ e := by funext e; ring
      rw [hfun, h, hg₁flow v, add_zero]
    rw [OMA.OpG5FlowR2H1R1H1.netFlow_add, h2g1, hg₂flow v, add_zero]

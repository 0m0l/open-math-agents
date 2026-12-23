import OMAReductions.R_opg_5_flow_conjecture_R1_H2_R1
import Mathlib

/-!
# Tutte 5-flow for bridgeless multigraphs on at most 9 vertices

Proves `OMA.R_opg_5_flow_conjecture_R1_H2_R1.H1`: every bridgeless finite multigraph on
`4 ≤ |V| ≤ 9` vertices (in fact any finite multigraph with `|V| ≤ 9`) admits a nowhere-zero
integer `5`-flow.

The proof has two self-contained parts:
1. **Tutte lifting (`ZMod 5`-flow to integer `5`-flow)**: given a nowhere-zero `ZMod 5`-flow `g`,
   each edge admits two integer representatives in `(-5, 5)` congruent to `g e (mod 5)`.
   Choosing signs minimizing the total vertex excess `∑ v, |netFlow v|`, any nonzero excess
   yields a residual reachability cut whose crossing flows force a contradiction.
2. **Structural induction on `|V| + |E|`** for nowhere-zero `ZMod 5`-flows when `|V| ≤ 9`:
   - loops are removed and assigned flow `1`;
   - any edge `e₀` whose deletion creates a bridge yields an exact 2-edge-cut `{e₀, e₁}`
     between `A` and `B`: if `|A|, |B| ≥ 2`, contracting each side gives smaller bridgeless
     multigraphs whose `ZMod 5`-flows rescale (in the field `ZMod 5`) and glue; if `|A| = 1`
     or `|B| = 1`, the degree-2 vertex is eliminated (deleted if its two edges are parallel,
     or one edge contracted if their other endpoints are distinct);
   - if deleting every edge leaves a bridgeless multigraph, then any 2-, 3-, or 4-cycle
     allows extending a `ZMod 5`-flow of `G - e₀` by adding a scalar multiple `c • h` of a
     cycle circulation (`|ZMod 5| = 5 > 1 + 3`);
   - otherwise the graph is simple, has no 3- or 4-cycles, and every non-isolated vertex has
     degree at least 3, forcing at least `1 + 3 + 2 + 2 + 2 = 10` vertices, contradicting `|V| ≤ 9`.
-/

namespace OMA.P_opg_5_flow_conjecture_R1_H2_R1_H1

open OMA.S_opg_5_flow_conjecture

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Section 1: Net flows, `ZMod 5`-flows, and short-cycle extension

private def netFlow {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) (v : V) : M :=
  ∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))

private lemma netFlow_eq_zero_iff {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) (v : V) :
    netFlow tail head f v = 0 ↔
      (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  unfold netFlow
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [Finset.sum_filter]

private lemma sum_netFlow {V E M : Type} [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) :
    (∑ v : V, netFlow tail head f v) = 0 := by
  unfold netFlow
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp

private lemma netFlow_add {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f g : E → M) (v : V) :
    netFlow tail head (fun e => f e + g e) v = netFlow tail head f v + netFlow tail head g v := by
  unfold netFlow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> (simp [hh, ht]; try abel)

private lemma netFlow_mul_left {V E R : Type} [Fintype E] [DecidableEq V] [Ring R]
    (tail head : E → V) (c : R) (f : E → R) (v : V) :
    netFlow tail head (fun e => c * f e) v = c * netFlow tail head f v := by
  unfold netFlow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> simp [hh, ht]

private lemma netFlow_cast_zmod5 {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (v : V) :
    ((netFlow tail head f v : ℤ) : ZMod 5) =
      netFlow tail head (fun e => (f e : ZMod 5)) v := by
  unfold netFlow
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> simp [hh, ht]

private def IsNZMod5Flow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ZMod 5) : Prop :=
  (∀ e : E, g e ≠ 0) ∧ ∀ v : V, netFlow tail head g v = 0

private def edgeDir {V E : Type} [DecidableEq V] (tail head : E → V) (e : E) (a b : V) : ZMod 5 :=
  if tail e = a ∧ head e = b then 1 else -1

private def edgeFlow {V E : Type} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (e : E) (a b : V) : E → ZMod 5 :=
  fun e' => if e' = e then edgeDir tail head e a b else 0

private lemma edgeDir_ne_zero {V E : Type} [DecidableEq V]
    (tail head : E → V) (e : E) (a b : V) : edgeDir tail head e a b ≠ 0 := by
  unfold edgeDir
  split_ifs <;> decide

private lemma netFlow_edgeFlow {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {e : E} {a b : V}
    (he : (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)) (v : V) :
    netFlow tail head (edgeFlow tail head e a b) v =
      (if v = b then (1 : ZMod 5) else 0) - (if v = a then (1 : ZMod 5) else 0) := by
  unfold netFlow edgeFlow
  rw [Finset.sum_eq_single e]
  · simp only [ite_true]
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hd : edgeDir tail head e a b = 1 := if_pos ⟨ht, hh⟩
      rw [hd, ht, hh]
      by_cases hvb : v = b <;> by_cases hva : v = a
      · rw [if_pos hvb.symm, if_pos hva.symm, if_pos hvb, if_pos hva]
      · rw [if_pos hvb.symm, if_neg (Ne.symm hva), if_pos hvb, if_neg hva]
      · rw [if_neg (Ne.symm hvb), if_pos hva.symm, if_neg hvb, if_pos hva]
      · rw [if_neg (Ne.symm hvb), if_neg (Ne.symm hva), if_neg hvb, if_neg hva]
    · by_cases hab : a = b
      · subst hab
        have hd : edgeDir tail head e a a = 1 := if_pos ⟨ht, hh⟩
        rw [hd, ht, hh]
        simp
      · have hnot : ¬ (tail e = a ∧ head e = b) := by
          intro h; exact hab (h.1.symm.trans ht)
        have hd : edgeDir tail head e a b = -1 := if_neg hnot
        rw [hd, ht, hh]
        by_cases hvb : v = b <;> by_cases hva : v = a
        · exact absurd (hva.symm.trans hvb) hab
        · rw [if_neg (Ne.symm hva), if_pos hvb.symm, if_pos hvb, if_neg hva]; ring
        · rw [if_pos hva.symm, if_neg (Ne.symm hvb), if_neg hvb, if_pos hva]; ring
        · rw [if_neg (Ne.symm hva), if_neg (Ne.symm hvb), if_neg hvb, if_neg hva]
  · intro e' _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ e) h

private lemma extend_flow_by_short_cycle {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (e₀ : E) (g₀ h : E → ZMod 5)
    (hg₀_cons : ∀ v : V, netFlow tail head g₀ v = 0)
    (hg₀_e0 : g₀ e₀ = 0)
    (hg₀_nz : ∀ e : E, e ≠ e₀ → g₀ e ≠ 0)
    (hh_cons : ∀ v : V, netFlow tail head h v = 0)
    (hh_e0 : h e₀ ≠ 0)
    (hh_supp : (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card ≤ 3) :
    ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  let S : Finset E := Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)
  let Bad : Finset (ZMod 5) := insert 0 (S.image (fun e => -(g₀ e) * (h e)⁻¹))
  have hBad_card : Bad.card ≤ 4 := by
    calc Bad.card
        ≤ (S.image (fun e => -(g₀ e) * (h e)⁻¹)).card + 1 := Finset.card_insert_le _ _
      _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 4 := by dsimp only [S]; omega
  have hlt : Bad.card < (Finset.univ : Finset (ZMod 5)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hc0 : c ≠ 0 := fun h0 => hc_not (by rw [h0]; exact Finset.mem_insert_self _ _)
  refine ⟨fun e => g₀ e + c * h e, ?_, ?_⟩
  · intro e
    dsimp only
    by_cases he0 : e = e₀
    · subst he0
      rw [hg₀_e0, zero_add]
      exact mul_ne_zero hc0 hh_e0
    · by_cases hhe : h e = 0
      · rw [hhe, mul_zero, add_zero]
        exact hg₀_nz e he0
      · intro hsum
        have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he0, hhe⟩
        have hc_eq : c = -(g₀ e) * (h e)⁻¹ := by
          have h1 : c * h e = -(g₀ e) := eq_neg_of_add_eq_zero_right hsum
          calc c = c * h e * (h e)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hhe, mul_one]
            _ = -(g₀ e) * (h e)⁻¹ := by rw [h1]
        exact hc_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, heS, hc_eq.symm⟩))
  · intro v
    rw [netFlow_add, netFlow_mul_left, hg₀_cons v, hh_cons v, mul_zero, add_zero]

-- Section 2: Tutte lifting from a nowhere-zero `ZMod 5`-flow to an integer `5`-flow

private def resSrc {V E : Type} (tail head : E → V) (s : E → Bool) (e : E) : V :=
  if s e then head e else tail e

private def resDst {V E : Type} (tail head : E → V) (s : E → Bool) (e : E) : V :=
  if s e then tail e else head e

private def ResAdj {V E : Type} (tail head : E → V) (s : E → Bool) (u w : V) : Prop :=
  ∃ e : E, resSrc tail head s e = u ∧ resDst tail head s e = w

private def IsResTrail {V E : Type} (tail head : E → V) (s : E → Bool) : List E → V → V → Prop
  | [], u, w => u = w
  | e :: es, u, w => resSrc tail head s e = u ∧ IsResTrail tail head s es (resDst tail head s e) w

private lemma isResTrail_append {V E : Type} (tail head : E → V) (s : E → Bool) :
    ∀ (L₁ L₂ : List E) (u w : V),
      IsResTrail tail head s (L₁ ++ L₂) u w →
      ∃ z : V, IsResTrail tail head s L₁ u z ∧ IsResTrail tail head s L₂ z w
  | [], L₂, u, w, h => ⟨u, rfl, h⟩
  | e :: es, L₂, u, w, ⟨hsrc, hrest⟩ => by
      obtain ⟨z, h1, h2⟩ := isResTrail_append tail head s es L₂ (resDst tail head s e) w hrest
      exact ⟨z, ⟨hsrc, h1⟩, h2⟩

private lemma exists_nodup_resTrail {V E : Type} [DecidableEq E]
    (tail head : E → V) (s : E → Bool) {u w : V}
    (hreach : Relation.ReflTransGen (ResAdj tail head s) u w) :
    ∃ L : List E, L.Nodup ∧ IsResTrail tail head s L u w := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_nil, rfl⟩
  | @head a b hab _ ih =>
      obtain ⟨e, he_src, he_dst⟩ := hab
      obtain ⟨L, hnd, htr⟩ := ih
      by_cases hmem : e ∈ L
      · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hmem
        obtain ⟨z, _, h2⟩ := isResTrail_append tail head s L₁ (e :: L₂) b w htr
        have hnd2 : (e :: L₂).Nodup := (List.nodup_append.mp hnd).2.1
        have hze : resSrc tail head s e = z := h2.1
        rw [he_src] at hze
        subst hze
        exact ⟨e :: L₂, hnd2, h2⟩
      · refine ⟨e :: L, List.nodup_cons.mpr ⟨hmem, hnd⟩, he_src, ?_⟩
        rw [he_dst]
        exact htr

private def flipOnList {E : Type} [DecidableEq E] (s : E → Bool) (L : List E) : E → Bool :=
  fun e => if e ∈ L then !s e else s e

private def liftVal {E : Type} (g : E → ZMod 5) (s : E → Bool) (e : E) : ℤ :=
  if s e then ((g e).val : ℤ) else ((g e).val : ℤ) - 5

private lemma liftVal_flip {E : Type} [DecidableEq E] (g : E → ZMod 5) (s : E → Bool) (e : E) :
    liftVal g (fun e' => if e' = e then !s e' else s e') e - liftVal g s e =
      if s e then -5 else 5 := by
  unfold liftVal
  cases hs : s e <;> simp [hs]

private lemma netFlow_flip_single {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g : E → ZMod 5) (s : E → Bool) (e₀ : E) (v : V) :
    netFlow tail head (liftVal g (fun e => if e = e₀ then !s e else s e)) v =
      netFlow tail head (liftVal g s) v +
        (if resDst tail head s e₀ = v then (5 : ℤ) else 0) -
        (if resSrc tail head s e₀ = v then (5 : ℤ) else 0) := by
  let s' : E → Bool := fun e => if e = e₀ then !s e else s e
  have hdiff : netFlow tail head (liftVal g s') v - netFlow tail head (liftVal g s) v =
      (if resDst tail head s e₀ = v then (5 : ℤ) else 0) -
      (if resSrc tail head s e₀ = v then (5 : ℤ) else 0) := by
    unfold netFlow
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e₀]
    · have hfl := liftVal_flip g s e₀
      unfold resSrc resDst
      cases hs : s e₀
      · simp only [hs, Bool.false_eq_true, ite_false] at hfl ⊢
        have hval : liftVal g s' e₀ = liftVal g s e₀ + 5 := by linarith
        rw [hval]
        by_cases hh : head e₀ = v <;> by_cases ht : tail e₀ = v <;> simp [hh, ht]
      · simp only [hs, ite_true] at hfl ⊢
        have hval : liftVal g s' e₀ = liftVal g s e₀ - 5 := by linarith
        rw [hval]
        by_cases hh : head e₀ = v <;> by_cases ht : tail e₀ = v <;> simp [hh, ht]
    · intro e _ hne
      have heq : liftVal g s' e = liftVal g s e := by simp [liftVal, s', hne]
      rw [heq, sub_self]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  linarith

private lemma netFlow_flipOnList {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g : E → ZMod 5) :
    ∀ (L : List E) (s : E → Bool) (u w : V),
      L.Nodup → IsResTrail tail head s L u w →
      ∀ v : V,
        netFlow tail head (liftVal g (flipOnList s L)) v =
          netFlow tail head (liftVal g s) v +
            (if w = v then (5 : ℤ) else 0) -
            (if u = v then (5 : ℤ) else 0)
  | [], s, u, w, _, htr, v => by
      have huw : u = w := htr
      subst huw
      have hfl : flipOnList s [] = s := by ext e; simp [flipOnList]
      rw [hfl]
      ring
  | e₀ :: es, s, u, w, hnd, ⟨hsrc, htr⟩, v => by
      rw [List.nodup_cons] at hnd
      obtain ⟨he_not, hes_nd⟩ := hnd
      let s₁ : E → Bool := fun e => if e = e₀ then !s e else s e
      have hflip_eq : flipOnList s (e₀ :: es) = flipOnList s₁ es := by
        ext e
        unfold flipOnList s₁
        by_cases h1 : e = e₀
        · subst h1; simp [he_not]
        · simp [h1]
      have htr₁ : IsResTrail tail head s₁ es (resDst tail head s e₀) w := by
        have hgen : ∀ (M : List E) (a b : V), e₀ ∉ M →
            IsResTrail tail head s M a b → IsResTrail tail head s₁ M a b := by
          intro M
          induction M with
          | nil => intro a b _ h; exact h
          | cons e' ms ih =>
              intro a b hnm ⟨hs', hm'⟩
              have hne : e' ≠ e₀ := fun h => hnm (by rw [h]; exact List.mem_cons_self ..)
              have hnm' : e₀ ∉ ms := fun h => hnm (List.mem_cons_of_mem _ h)
              have hse : s₁ e' = s e' := by simp [s₁, hne]
              refine ⟨?_, ?_⟩
              · unfold resSrc at hs' ⊢; rwa [hse]
              · have hd : resDst tail head s₁ e' = resDst tail head s e' := by
                  unfold resDst; rw [hse]
                rw [hd]
                exact ih _ _ hnm' hm'
        exact hgen es (resDst tail head s e₀) w he_not htr
      rw [hflip_eq]
      have ih := netFlow_flipOnList tail head g es s₁ (resDst tail head s e₀) w hes_nd htr₁ v
      have hstep := netFlow_flip_single tail head g s e₀ v
      rw [ih, hstep, hsrc]
      ring

private lemma exists_int5Flow_of_mod5Flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ZMod 5) (hg : IsNZMod5Flow tail head g) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  classical
  let excess : (E → Bool) → ℕ := fun s => ∑ v : V, (netFlow tail head (liftVal g s) v).natAbs
  have hne : (Finset.univ : Finset (E → Bool)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image Finset.univ excess hne
  have hbd : ∀ e : E, 0 < |liftVal g s e| ∧ |liftVal g s e| < 5 := by
    intro e
    have hval_pos : 0 < (g e).val := by
      have hne0 : (g e).val ≠ 0 := by
        intro h0
        apply hg.1 e
        have := ZMod.natCast_zmod_val (g e)
        rw [h0, Nat.cast_zero] at this
        exact this.symm
      omega
    have hval_lt : (g e).val < 5 := ZMod.val_lt (g e)
    unfold liftVal
    cases s e
    · simp only [Bool.false_eq_true, ite_false]
      rw [abs_of_neg (by omega)]
      omega
    · simp only [ite_true]
      rw [abs_of_pos (by omega)]
      omega
  have hmod5 : ∀ v : V, (5 : ℤ) ∣ netFlow tail head (liftVal g s) v := by
    intro v
    change ((5 : ℕ) : ℤ) ∣ netFlow tail head (liftVal g s) v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, netFlow_cast_zmod5]
    have hcast : (fun e => (liftVal g s e : ZMod 5)) = g := by
      ext e
      unfold liftVal
      cases s e
      · simp only [Bool.false_eq_true, ite_false, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
        rw [h5, sub_zero]
      · simp only [ite_true, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast]
    exact hg.2 v
  have hzero : ∀ v : V, netFlow tail head (liftVal g s) v = 0 := by
    by_contra hnot
    push Not at hnot
    have hex_pos : ∃ v₀ : V, 0 < netFlow tail head (liftVal g s) v₀ := by
      by_contra hle
      push Not at hle
      obtain ⟨v₁, hv₁⟩ := hnot
      have hlt₁ : netFlow tail head (liftVal g s) v₁ < 0 := lt_of_le_of_ne (hle v₁) hv₁
      have hsum_neg : (∑ v : V, netFlow tail head (liftVal g s) v) < 0 := by
        have hsub := Finset.sum_lt_sum (fun v _ => hle v) ⟨v₁, Finset.mem_univ v₁, hlt₁⟩
        simpa using hsub
      rw [sum_netFlow] at hsum_neg
      exact lt_irrefl 0 hsum_neg
    obtain ⟨v₀, hv₀⟩ := hex_pos
    have hv₀_ge5 : 5 ≤ netFlow tail head (liftVal g s) v₀ := by
      obtain ⟨k, hk⟩ := hmod5 v₀
      omega
    let A : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen (ResAdj tail head s) v₀ w)
    have hv₀A : v₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hA_nonneg : ∀ w ∈ A, 0 ≤ netFlow tail head (liftVal g s) w := by
      intro w hw
      by_contra hneg
      push Not at hneg
      have hw_le : netFlow tail head (liftVal g s) w ≤ -5 := by
        obtain ⟨k, hk⟩ := hmod5 w
        omega
      have hv₀w : v₀ ≠ w := fun h => by rw [h] at hv₀; omega
      have hreach : Relation.ReflTransGen (ResAdj tail head s) v₀ w := (Finset.mem_filter.mp hw).2
      obtain ⟨L, hnd, htr⟩ := exists_nodup_resTrail tail head s hreach
      let s' := flipOnList s L
      have hfl := netFlow_flipOnList tail head g L s v₀ w hnd htr
      have hlt_ex : excess s' < excess s := by
        unfold excess
        refine Finset.sum_lt_sum ?_ ⟨v₀, Finset.mem_univ v₀, ?_⟩
        · intro v _
          rw [hfl v]
          by_cases hv1 : v = v₀
          · subst hv1
            rw [if_neg hv₀w.symm, if_pos rfl]
            omega
          · by_cases hv2 : v = w
            · subst hv2
              rw [if_pos rfl, if_neg hv₀w]
              omega
            · rw [if_neg (Ne.symm hv2), if_neg (Ne.symm hv1)]
              simp
        · rw [hfl v₀, if_neg hv₀w.symm, if_pos rfl]
          omega
      have hmin := hs_min s' (Finset.mem_univ s')
      omega
    have hsum_pos : 0 < ∑ v ∈ A, netFlow tail head (liftVal g s) v := by
      have h := Finset.sum_lt_sum (fun v hv => hA_nonneg v hv) ⟨v₀, hv₀A, hv₀⟩
      simpa using h
    have hsum_le : (∑ v ∈ A, netFlow tail head (liftVal g s) v) ≤ 0 := by
      unfold netFlow
      rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun e _ => ?_
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ v ∈ A, if head e = v then liftVal g s e else 0) =
          if head e ∈ A then liftVal g s e else 0 := by
        by_cases hmem : head e ∈ A
        · rw [if_pos hmem, Finset.sum_eq_single (head e)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hmem h
        · rw [if_neg hmem]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : head e ≠ b := fun h => hmem (h ▸ hb)
          simp [hne]
      have h2 : (∑ v ∈ A, if tail e = v then liftVal g s e else 0) =
          if tail e ∈ A then liftVal g s e else 0 := by
        by_cases hmem : tail e ∈ A
        · rw [if_pos hmem, Finset.sum_eq_single (tail e)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hmem h
        · rw [if_neg hmem]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : tail e ≠ b := fun h => hmem (h ▸ hb)
          simp [hne]
      rw [h1, h2]
      by_cases hh : head e ∈ A <;> by_cases ht : tail e ∈ A
      · simp [hh, ht]
      · rw [if_pos hh, if_neg ht, sub_zero]
        have hsf : s e = false := by
          cases hs : s e
          · rfl
          · exfalso
            have hr1 : Relation.ReflTransGen (ResAdj tail head s) v₀ (head e) :=
              (Finset.mem_filter.mp hh).2
            have hadj : ResAdj tail head s (head e) (tail e) :=
              ⟨e, by simp [resSrc, hs], by simp [resDst, hs]⟩
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.tail hadj⟩)
        have hlt5 : (g e).val < 5 := ZMod.val_lt (g e)
        unfold liftVal
        rw [hsf]
        simp only [Bool.false_eq_true, ite_false]
        omega
      · rw [if_neg hh, if_pos ht, zero_sub, neg_nonpos]
        have hst : s e = true := by
          cases hs : s e
          · exfalso
            have hr1 : Relation.ReflTransGen (ResAdj tail head s) v₀ (tail e) :=
              (Finset.mem_filter.mp ht).2
            have hadj : ResAdj tail head s (tail e) (head e) :=
              ⟨e, by simp [resSrc, hs], by simp [resDst, hs]⟩
            exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.tail hadj⟩)
          · rfl
        unfold liftVal
        rw [hst]
        simp only [ite_true]
        omega
      · simp [hh, ht]
    omega
  refine ⟨liftVal g s, hbd, fun v => ?_⟩
  exact (netFlow_eq_zero_iff tail head (liftVal g s) v).mp (hzero v)

-- Section 3: Bridgeless-preserving multigraph reductions and 2-edge-cut gluing

private lemma reflTransGen_map_drop {V W : Type} {R : V → V → Prop} {S : W → W → Prop}
    (φ : V → W) (hstep : ∀ u w, R u w → φ u = φ w ∨ S (φ u) (φ w)) :
    ∀ {a b : V}, Relation.ReflTransGen R a b → Relation.ReflTransGen S (φ a) (φ b) := by
  intro a b hab
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head u w huw _ ih =>
      rcases hstep u w huw with heq | hs
      · rwa [heq]
      · exact Relation.ReflTransGen.head hs ih

private lemma bridgeless_map {V W E : Type} (tail head : E → V) (φ : V → W)
    (hbr : Bridgeless tail head) :
    Bridgeless (fun e => φ (tail e)) (fun e => φ (head e)) := by
  intro e
  refine reflTransGen_map_drop φ (fun u w hadj => Or.inr ?_) (hbr e)
  rcases hadj with ⟨e', hne, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
  · exact ⟨e', hne, Or.inl ⟨congrArg φ ht, congrArg φ hh⟩⟩
  · exact ⟨e', hne, Or.inr ⟨congrArg φ ht, congrArg φ hh⟩⟩

private lemma bridgeless_delete_loop {V E : Type} (tail head : E → V)
    (hbr : Bridgeless tail head) (e₀ : E) (hloop : tail e₀ = head e₀) :
    Bridgeless (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e : {e : E // e ≠ e₀} => head e.1) := by
  intro ⟨e, he⟩
  refine reflTransGen_map_drop id (fun a b hab => ?_) (hbr e)
  rcases hab with ⟨e', hne, hdir⟩
  by_cases he0 : e' = e₀
  · subst he0
    left
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ht.symm.trans (hloop.trans hh)
    · exact hh.symm.trans (hloop.symm.trans ht)
  · right
    exact ⟨⟨e', he0⟩, fun hsub => hne (congrArg Subtype.val hsub), hdir⟩

private lemma bridgeless_contract_edge {V E : Type} [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (v u₀ : V) (hv_ne : v ≠ u₀) (e₀ : E)
    (he₀ : (tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) :
    let φ : V → {x : V // x ≠ v} := fun x =>
      if hx : x = v then ⟨u₀, hv_ne.symm⟩ else ⟨x, hx⟩
    Bridgeless (fun e : {e : E // e ≠ e₀} => φ (tail e.1))
      (fun e : {e : E // e ≠ e₀} => φ (head e.1)) := by
  intro φ ⟨e, he⟩
  have hφ_vu : φ v = φ u₀ := by
    simp [φ, hv_ne.symm]
  refine reflTransGen_map_drop φ (fun a b hab => ?_) (hbr e)
  rcases hab with ⟨e', hne, hdir⟩
  by_cases he0 : e' = e₀
  · subst he0
    left
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases he₀ with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
    · rw [← ht, ← hh, ht0, hh0, hφ_vu]
    · rw [← ht, ← hh, ht0, hh0, hφ_vu]
    · rw [← hh, ← ht, ht0, hh0, hφ_vu]
    · rw [← hh, ← ht, ht0, hh0, hφ_vu]
  · right
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨⟨e', he0⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inl ⟨congrArg φ ht, congrArg φ hh⟩⟩
    · exact ⟨⟨e', he0⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inr ⟨congrArg φ ht, congrArg φ hh⟩⟩

private lemma bridgeless_delete_parallel_deg2 {V E : Type} [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (v u₀ : V) (hv_ne : v ≠ u₀) (e₀ e₁ : E)
    (he₀ : (tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v))
    (he₁ : (tail e₁ = v ∧ head e₁ = u₀) ∨ (tail e₁ = u₀ ∧ head e₁ = v))
    (hinc : ∀ e : E, (tail e = v ∨ head e = v) → e = e₀ ∨ e = e₁) :
    let E' := {e : E // e ≠ e₀ ∧ e ≠ e₁}
    let V' := {x : V // x ≠ v}
    let φ : V → V' := fun x => if hx : x = v then ⟨u₀, hv_ne.symm⟩ else ⟨x, hx⟩
    Bridgeless (fun e : E' => φ (tail e.1)) (fun e : E' => φ (head e.1)) := by
  intro E' V' φ ⟨e, he0, he1⟩
  have hφ_vu : φ v = φ u₀ := by simp [φ, hv_ne.symm]
  refine reflTransGen_map_drop φ (fun a b hab => ?_) (hbr e)
  rcases hab with ⟨e', hne, hdir⟩
  by_cases h01 : e' = e₀ ∨ e' = e₁
  · left
    rcases h01 with rfl | rfl
    · rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases he₀ with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
      · rw [← ht, ← hh, ht0, hh0, hφ_vu]
      · rw [← ht, ← hh, ht0, hh0, hφ_vu]
      · rw [← hh, ← ht, ht0, hh0, hφ_vu]
      · rw [← hh, ← ht, ht0, hh0, hφ_vu]
    · rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases he₁ with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
      · rw [← ht, ← hh, ht1, hh1, hφ_vu]
      · rw [← ht, ← hh, ht1, hh1, hφ_vu]
      · rw [← hh, ← ht, ht1, hh1, hφ_vu]
      · rw [← hh, ← ht, ht1, hh1, hφ_vu]
  · push Not at h01
    right
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨⟨e', h01⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inl ⟨congrArg φ ht, congrArg φ hh⟩⟩
    · exact ⟨⟨e', h01⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inr ⟨congrArg φ ht, congrArg φ hh⟩⟩

private lemma two_edge_cut_of_not_bridgeless_delete {V E : Type} [Fintype V] [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head) (e₀ : E)
    (hnb : ¬ Bridgeless (fun e : {e : E // e ≠ e₀} => tail e.1)
      (fun e : {e : E // e ≠ e₀} => head e.1)) :
    ∃ (e₁ : E) (A : Finset V),
      e₁ ≠ e₀ ∧
      tail e₁ ∈ A ∧ head e₁ ∉ A ∧
      ((tail e₀ ∈ A ∧ head e₀ ∉ A) ∨ (tail e₀ ∉ A ∧ head e₀ ∈ A)) ∧
      ∀ e : E, e ≠ e₀ → e ≠ e₁ → (tail e ∈ A ↔ head e ∈ A) := by
  classical
  unfold Bridgeless at hnb
  push Not at hnb
  obtain ⟨⟨e₁, he10⟩, hnot⟩ := hnb
  let R : V → V → Prop := fun u w =>
    ∃ e : E, e ≠ e₀ ∧ e ≠ e₁ ∧ ((tail e = u ∧ head e = w) ∨ (tail e = w ∧ head e = u))
  let A : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen R (tail e₁) v)
  have hR_to_adj : ∀ u w, R u w →
      AdjWithout (fun e : {e : E // e ≠ e₀} => tail e.1)
        (fun e : {e : E // e ≠ e₀} => head e.1) ⟨e₁, he10⟩ u w := by
    intro u w ⟨e, he0, he1, hdir⟩
    exact ⟨⟨e, he0⟩, fun h => he1 (congrArg Subtype.val h), hdir⟩
  have ht1A : tail e₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hh1A : head e₁ ∉ A := by
    intro hmem
    have hr : Relation.ReflTransGen R (tail e₁) (head e₁) := (Finset.mem_filter.mp hmem).2
    exact hnot (reflTransGen_map_drop id (fun u w h => Or.inr (hR_to_adj u w h)) hr)
  have hother : ∀ e : E, e ≠ e₀ → e ≠ e₁ → (tail e ∈ A ↔ head e ∈ A) := by
    intro e he0 he1
    constructor
    · intro htA
      have hr := (Finset.mem_filter.mp htA).2
      have hstep : R (tail e) (head e) := ⟨e, he0, he1, Or.inl ⟨rfl, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.tail hstep⟩
    · intro hhA
      have hr := (Finset.mem_filter.mp hhA).2
      have hstep : R (head e) (tail e) := ⟨e, he0, he1, Or.inr ⟨rfl, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.tail hstep⟩
  have he0_cross : (tail e₀ ∈ A ∧ head e₀ ∉ A) ∨ (tail e₀ ∉ A ∧ head e₀ ∈ A) := by
    by_contra hsame
    have hiff : tail e₀ ∈ A ↔ head e₀ ∈ A := by
      by_cases ht0 : tail e₀ ∈ A <;> by_cases hh0 : head e₀ ∈ A <;> simp_all
    have hreach := hbr e₁
    have hstay : ∀ x y, Relation.ReflTransGen (AdjWithout tail head e₁) x y → x ∈ A → y ∈ A := by
      intro x y hxy hxA
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact hxA
      | @head a b hab _ ih =>
          apply ih
          rcases hab with ⟨e, hne1, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
          · by_cases he0' : e = e₀
            · subst he0'; exact hiff.mp (ht ▸ hxA) |> fun h => hh ▸ h
            · exact (hother e he0' hne1).mp (ht ▸ hxA) |> fun h => hh ▸ h
          · by_cases he0' : e = e₀
            · subst he0'; exact hiff.mpr (hh ▸ hxA) |> fun h => ht ▸ h
            · exact (hother e he0' hne1).mpr (hh ▸ hxA) |> fun h => ht ▸ h
    exact hh1A (hstay _ _ hreach ht1A)
  exact ⟨e₁, A, he10, ht1A, hh1A, he0_cross, hother⟩

private lemma glue_two_edge_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (e₀ e₁ : E) (he10 : e₁ ≠ e₀) (A : Finset V)
    (ht1 : tail e₁ ∈ A) (hh1 : head e₁ ∉ A)
    (he0_cross : (tail e₀ ∈ A ∧ head e₀ ∉ A) ∨ (tail e₀ ∉ A ∧ head e₀ ∈ A))
    (hother : ∀ e : E, e ≠ e₀ → e ≠ e₁ → (tail e ∈ A ↔ head e ∈ A))
    (g₁ : E → ZMod 5)
    (hg₁ : IsNZMod5Flow
      (fun e => if h : tail e ∈ A then some (⟨tail e, h⟩ : {x : V // x ∈ A}) else none)
      (fun e => if h : head e ∈ A then some (⟨head e, h⟩ : {x : V // x ∈ A}) else none) g₁)
    (g₂ : E → ZMod 5)
    (hg₂ : IsNZMod5Flow
      (fun e => if h : tail e ∉ A then some (⟨tail e, h⟩ : {x : V // x ∉ A}) else none)
      (fun e => if h : head e ∉ A then some (⟨head e, h⟩ : {x : V // x ∉ A}) else none) g₂) :
    ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  classical
  let φA : V → Option {x : V // x ∈ A} := fun x => if h : x ∈ A then some ⟨x, h⟩ else none
  let φB : V → Option {x : V // x ∉ A} := fun x => if h : x ∉ A then some ⟨x, h⟩ else none
  let σ : E → ZMod 5 := fun e => (if head e ∉ A then 1 else 0) - (if tail e ∉ A then 1 else 0)
  have hσ_noneA : ∀ f : E → ZMod 5,
      netFlow (fun e => φA (tail e)) (fun e => φA (head e)) f none =
        σ e₀ * f e₀ + σ e₁ * f e₁ := by
    intro f
    unfold netFlow
    have hterm : ∀ e : E,
        ((if φA (head e) = none then f e else 0) - (if φA (tail e) = none then f e else 0)) =
          σ e * f e := by
      intro e
      unfold φA σ
      by_cases hh : head e ∈ A <;> by_cases ht : tail e ∈ A <;> simp [hh, ht]
    simp_rw [hterm]
    rw [Finset.sum_eq_add e₀ e₁ he10.symm]
    · rintro e _ ⟨hne0, hne1⟩
      have hiff := hother e hne0 hne1
      unfold σ
      by_cases ht : tail e ∈ A
      · have hh : head e ∈ A := hiff.mp ht
        simp [ht, hh]
      · have hh : head e ∉ A := fun h => ht (hiff.mpr h)
        simp [ht, hh]
    · intro h; exact absurd (Finset.mem_univ e₀) h
    · intro h; exact absurd (Finset.mem_univ e₁) h
  have hσ_noneB : ∀ f : E → ZMod 5,
      netFlow (fun e => φB (tail e)) (fun e => φB (head e)) f none =
        -(σ e₀ * f e₀ + σ e₁ * f e₁) := by
    intro f
    unfold netFlow
    have hterm : ∀ e : E,
        ((if φB (head e) = none then f e else 0) - (if φB (tail e) = none then f e else 0)) =
          -(σ e * f e) := by
      intro e
      unfold φB σ
      by_cases hh : head e ∈ A <;> by_cases ht : tail e ∈ A <;> simp [hh, ht]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_eq_add e₀ e₁ he10.symm]
    · rintro e _ ⟨hne0, hne1⟩
      have hiff := hother e hne0 hne1
      unfold σ
      by_cases ht : tail e ∈ A
      · have hh : head e ∈ A := hiff.mp ht
        simp [ht, hh]
      · have hh : head e ∉ A := fun h => ht (hiff.mpr h)
        simp [ht, hh]
    · intro h; exact absurd (Finset.mem_univ e₀) h
    · intro h; exact absurd (Finset.mem_univ e₁) h
  have hbal₁ : σ e₀ * g₁ e₀ + σ e₁ * g₁ e₁ = 0 := by
    rw [← hσ_noneA g₁]
    exact hg₁.2 none
  have hbal₂ : σ e₀ * g₂ e₀ + σ e₁ * g₂ e₁ = 0 := by
    have h := hg₂.2 none
    rw [hσ_noneB g₂, neg_eq_zero] at h
    exact h
  have hσe1 : σ e₁ = 1 := by simp [σ, ht1, hh1]
  have hσe0_nz : σ e₀ ≠ 0 := by
    unfold σ
    rcases he0_cross with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
    · simp [ht0, hh0]
    · simp [ht0, hh0]
  let c : ZMod 5 := g₁ e₁ * (g₂ e₁)⁻¹
  have hc_nz : c ≠ 0 := mul_ne_zero (hg₁.1 e₁) (inv_ne_zero (hg₂.1 e₁))
  have hc_e1 : c * g₂ e₁ = g₁ e₁ := by
    dsimp only [c]
    rw [mul_assoc, inv_mul_cancel₀ (hg₂.1 e₁), mul_one]
  have hc_e0 : c * g₂ e₀ = g₁ e₀ := by
    have hmul : σ e₀ * (c * g₂ e₀) = σ e₀ * g₁ e₀ := by
      have h1 : σ e₀ * g₁ e₀ = -(σ e₁ * g₁ e₁) := eq_neg_of_add_eq_zero_left hbal₁
      have h2 : σ e₀ * g₂ e₀ = -(σ e₁ * g₂ e₁) := eq_neg_of_add_eq_zero_left hbal₂
      calc σ e₀ * (c * g₂ e₀)
          = c * (σ e₀ * g₂ e₀) := by ring
        _ = c * (-(σ e₁ * g₂ e₁)) := by rw [h2]
        _ = -(σ e₁ * (c * g₂ e₁)) := by ring
        _ = -(σ e₁ * g₁ e₁) := by rw [hc_e1]
        _ = σ e₀ * g₁ e₀ := h1.symm
    exact mul_left_cancel₀ hσe0_nz hmul
  let g : E → ZMod 5 := fun e => if tail e ∈ A ∨ head e ∈ A then g₁ e else c * g₂ e
  refine ⟨g, ?_, ?_⟩
  · intro e
    dsimp only [g]
    split_ifs
    · exact hg₁.1 e
    · exact mul_ne_zero hc_nz (hg₂.1 e)
  · intro v
    by_cases hvA : v ∈ A
    · have hcons := hg₁.2 (some ⟨v, hvA⟩)
      rw [← hcons]
      unfold netFlow
      refine Finset.sum_congr rfl fun e _ => ?_
      have hh_iff : head e = v ↔ φA (head e) = some ⟨v, hvA⟩ := by
        unfold φA
        by_cases hh : head e ∈ A
        · simp [hh]
        · simp only [hh, dite_false, reduceCtorEq, iff_false]
          intro heq; exact hh (heq ▸ hvA)
      have ht_iff : tail e = v ↔ φA (tail e) = some ⟨v, hvA⟩ := by
        unfold φA
        by_cases ht : tail e ∈ A
        · simp [ht]
        · simp only [ht, dite_false, reduceCtorEq, iff_false]
          intro heq; exact ht (heq ▸ hvA)
      rw [if_congr hh_iff.symm rfl rfl, if_congr ht_iff.symm rfl rfl]
      by_cases hh : head e = v <;> by_cases ht : tail e = v
      · have hge : g e = g₁ e := by simp [g, ht ▸ hvA]
        simp [hh, ht, hge]
      · have hge : g e = g₁ e := by simp [g, hh ▸ hvA]
        simp [hh, ht, hge]
      · have hge : g e = g₁ e := by simp [g, ht ▸ hvA]
        simp [hh, ht, hge]
      · simp [hh, ht]
    · have hcons := hg₂.2 (some ⟨v, hvA⟩)
      have hmul0 : c * netFlow (fun e => φB (tail e)) (fun e => φB (head e)) g₂ (some ⟨v, hvA⟩) = 0 := by
        rw [hcons, mul_zero]
      rw [← netFlow_mul_left] at hmul0
      rw [← hmul0]
      unfold netFlow
      refine Finset.sum_congr rfl fun e _ => ?_
      have hh_iff : head e = v ↔ φB (head e) = some ⟨v, hvA⟩ := by
        unfold φB
        by_cases hh : head e ∉ A
        · simp [hh]
        · simp only [hh, dite_false, reduceCtorEq, iff_false]
          intro heq; exact hh (heq ▸ hvA)
      have ht_iff : tail e = v ↔ φB (tail e) = some ⟨v, hvA⟩ := by
        unfold φB
        by_cases ht : tail e ∉ A
        · simp [ht]
        · simp only [ht, dite_false, reduceCtorEq, iff_false]
          intro heq; exact ht (heq ▸ hvA)
      have hge_of_inc : (tail e = v ∨ head e = v) → g e = c * g₂ e := by
        intro hinc
        by_cases h0 : e = e₀
        · subst e
          have hmem : tail e₀ ∈ A ∨ head e₀ ∈ A := by
            rcases he0_cross with ⟨h, _⟩ | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr h
          dsimp only [g]
          rw [if_pos hmem, hc_e0]
        · by_cases h1 : e = e₁
          · subst e
            dsimp only [g]
            rw [if_pos (Or.inl ht1), hc_e1]
          · have hiff := hother e h0 h1
            have hnotA : ¬ (tail e ∈ A ∨ head e ∈ A) := by
              rcases hinc with ht | hh
              · have ht' : tail e ∉ A := ht ▸ hvA
                exact fun h => ht' (h.elim id hiff.mpr)
              · have hh' : head e ∉ A := hh ▸ hvA
                exact fun h => hh' (h.elim hiff.mp id)
            dsimp only [g]
            rw [if_neg hnotA]
      rw [if_congr hh_iff.symm rfl rfl, if_congr ht_iff.symm rfl rfl]
      by_cases hh : head e = v <;> by_cases ht : tail e = v
      · simp [hh, ht, hge_of_inc (Or.inl ht)]
      · simp [hh, ht, hge_of_inc (Or.inr hh)]
      · simp [hh, ht, hge_of_inc (Or.inl ht)]
      · simp [hh, ht]

-- Section 4: Induction on `|V| + |E|` for `|V| ≤ 9`

private lemma card_subtype_ne {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have h1 : Fintype.card {x : α // ¬ x = a} = Fintype.card α - Fintype.card {x : α // x = a} :=
    Fintype.card_subtype_compl (fun x : α => x = a)
  have h2 : Fintype.card {x : α // x = a} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  change Fintype.card {x : α // ¬ x = a} + 1 = Fintype.card α
  omega

private lemma exists_nzMod5Flow_of_card_le_nine :
    ∀ (n : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (tail head : E → V),
      Fintype.card V + Fintype.card E = n →
      Fintype.card V ≤ 9 →
      Bridgeless tail head →
      ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ tail head hcard hV9 hbr
    classical
    by_cases hE_empty : IsEmpty E
    · exact ⟨fun e => hE_empty.elim e, fun e => hE_empty.elim e, fun v => by simp [netFlow]⟩
    · rw [not_isEmpty_iff] at hE_empty
      by_cases hloop : ∃ e₀ : E, tail e₀ = head e₀
      · obtain ⟨e₀, he₀⟩ := hloop
        let E' := {e : E // e ≠ e₀}
        have hbr' := bridgeless_delete_loop tail head hbr e₀ he₀
        have hE'_card : Fintype.card E' + 1 = Fintype.card E := card_subtype_ne e₀
        obtain ⟨g', hg'⟩ := ih (Fintype.card V + Fintype.card E') (by omega) V E'
          (fun e => tail e.1) (fun e => head e.1) rfl hV9 hbr'
        let g : E → ZMod 5 := fun e => if h : e = e₀ then 1 else g' ⟨e, h⟩
        refine ⟨g, ?_, ?_⟩
        · intro e
          dsimp only [g]
          split_ifs with h
          · decide
          · exact hg'.1 ⟨e, h⟩
        · intro v
          have hcons := hg'.2 v
          rw [← hcons]
          unfold netFlow
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
          have hloop_term : ((if head e₀ = v then g e₀ else 0) -
              (if tail e₀ = v then g e₀ else 0)) = 0 := by
            rw [he₀, sub_self]
          rw [hloop_term, zero_add]
          let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
            { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
              invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Finset.sum_coe_sort (Finset.univ.erase e₀)]
          refine (Fintype.sum_equiv eSub _ _ (fun x => ?_)).symm
          simp [g, eSub, x.2]
      · push Not at hloop
        by_cases hcut : ∃ e₀ : E,
            ¬ Bridgeless (fun e : {e : E // e ≠ e₀} => tail e.1)
              (fun e : {e : E // e ≠ e₀} => head e.1)
        · obtain ⟨e₀, hnb⟩ := hcut
          obtain ⟨e₁, A, he10, ht1, hh1, he0_cross, hother⟩ :=
            two_edge_cut_of_not_bridgeless_delete tail head hbr e₀ hnb
          let B : Finset V := Finset.univ \ A
          have hAB_card : A.card + B.card = Fintype.card V := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
            simp only [Finset.card_univ] at this
            change A.card + (Finset.univ \ A).card = Fintype.card V
            omega
          have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨tail e₁, ht1⟩
          have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr
            ⟨head e₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh1⟩⟩
          by_cases hboth : 2 ≤ A.card ∧ 2 ≤ B.card
          · let VA := Option {x : V // x ∈ A}
            let VB := Option {x : V // x ∉ A}
            let φA : V → VA := fun x => if h : x ∈ A then some ⟨x, h⟩ else none
            let φB : V → VB := fun x => if h : x ∉ A then some ⟨x, h⟩ else none
            have hVA_card : Fintype.card VA = A.card + 1 := by
              rw [Fintype.card_option, Fintype.card_coe]
            have hVB_card : Fintype.card VB = B.card + 1 := by
              have hsub : Fintype.card {x : V // x ∉ A} = B.card := by
                rw [← Fintype.card_coe]
                refine Fintype.card_congr
                  { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                    invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              rw [Fintype.card_option, hsub]
            obtain ⟨g₁, hg₁⟩ := ih (Fintype.card VA + Fintype.card E) (by omega) VA E
              (fun e => φA (tail e)) (fun e => φA (head e)) rfl (by omega)
              (bridgeless_map tail head φA hbr)
            obtain ⟨g₂, hg₂⟩ := ih (Fintype.card VB + Fintype.card E) (by omega) VB E
              (fun e => φB (tail e)) (fun e => φB (head e)) rfl (by omega)
              (bridgeless_map tail head φB hbr)
            exact glue_two_edge_cut tail head e₀ e₁ he10 A ht1 hh1 he0_cross hother g₁ hg₁ g₂ hg₂
          · have hdeg2 : ∃ (v u₀ u₁ : V), v ≠ u₀ ∧ v ≠ u₁ ∧
                ((tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) ∧
                ((tail e₁ = v ∧ head e₁ = u₁) ∨ (tail e₁ = u₁ ∧ head e₁ = v)) ∧
                ∀ e : E, (tail e = v ∨ head e = v) → e = e₀ ∨ e = e₁ := by
              by_cases hA1 : A.card = 1
              · obtain ⟨v, hvA⟩ := Finset.card_eq_one.mp hA1
                have htv : tail e₁ = v := by
                  rw [hvA, Finset.mem_singleton] at ht1; exact ht1
                have hhv : head e₁ ≠ v := fun h => hh1 (by rw [hvA, h]; exact Finset.mem_singleton_self v)
                have he0_v : ∃ u₀ : V, v ≠ u₀ ∧
                    ((tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) := by
                  rcases he0_cross with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
                  · have ht0v : tail e₀ = v := by rw [hvA, Finset.mem_singleton] at ht0; exact ht0
                    have hh0v : head e₀ ≠ v := fun h => hh0 (by rw [hvA, h]; exact Finset.mem_singleton_self v)
                    exact ⟨head e₀, hh0v.symm, Or.inl ⟨ht0v, rfl⟩⟩
                  · have hh0v : head e₀ = v := by rw [hvA, Finset.mem_singleton] at hh0; exact hh0
                    have ht0v : tail e₀ ≠ v := fun h => ht0 (by rw [hvA, h]; exact Finset.mem_singleton_self v)
                    exact ⟨tail e₀, ht0v.symm, Or.inr ⟨rfl, hh0v⟩⟩
                obtain ⟨u₀, hvu₀, he₀_end⟩ := he0_v
                refine ⟨v, u₀, head e₁, hvu₀, hhv.symm, he₀_end, Or.inl ⟨htv, rfl⟩, ?_⟩
                intro e hinc
                by_contra hnot
                push Not at hnot
                have hiff := hother e hnot.1 hnot.2
                have hv_in : v ∈ A := by rw [hvA]; exact Finset.mem_singleton_self v
                rcases hinc with ht | hh
                · have hh_in : head e ∈ A := hiff.mp (ht ▸ hv_in)
                  rw [hvA, Finset.mem_singleton] at hh_in
                  exact hloop e (ht.trans hh_in.symm)
                · have ht_in : tail e ∈ A := hiff.mpr (hh ▸ hv_in)
                  rw [hvA, Finset.mem_singleton] at ht_in
                  exact hloop e (ht_in.trans hh.symm)
              · have hB1 : B.card = 1 := by omega
                obtain ⟨v, hvB⟩ := Finset.card_eq_one.mp hB1
                have hv_notA : ∀ x : V, x ∉ A ↔ x = v := by
                  intro x
                  have : x ∈ B ↔ x = v := by rw [hvB, Finset.mem_singleton]
                  simpa [B] using this
                have hhv : head e₁ = v := (hv_notA _).mp hh1
                have htv : tail e₁ ≠ v := fun h => ((hv_notA _).mpr h) ht1
                have he0_v : ∃ u₀ : V, v ≠ u₀ ∧
                    ((tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) := by
                  rcases he0_cross with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
                  · have hh0v : head e₀ = v := (hv_notA _).mp hh0
                    have ht0v : tail e₀ ≠ v := fun h => ((hv_notA _).mpr h) ht0
                    exact ⟨tail e₀, ht0v.symm, Or.inr ⟨rfl, hh0v⟩⟩
                  · have ht0v : tail e₀ = v := (hv_notA _).mp ht0
                    have hh0v : head e₀ ≠ v := fun h => ((hv_notA _).mpr h) hh0
                    exact ⟨head e₀, hh0v.symm, Or.inl ⟨ht0v, rfl⟩⟩
                obtain ⟨u₀, hvu₀, he₀_end⟩ := he0_v
                refine ⟨v, u₀, tail e₁, hvu₀, htv.symm, he₀_end, Or.inr ⟨rfl, hhv⟩, ?_⟩
                intro e hinc
                by_contra hnot
                push Not at hnot
                have hiff := hother e hnot.1 hnot.2
                rcases hinc with ht | hh
                · have ht' : tail e ∉ A := (hv_notA _).mpr ht
                  have hh' : head e ∉ A := fun h => ht' (hiff.mpr h)
                  exact hloop e (ht.trans ((hv_notA _).mp hh').symm)
                · have hh' : head e ∉ A := (hv_notA _).mpr hh
                  have ht' : tail e ∉ A := fun h => hh' (hiff.mp h)
                  exact hloop e (((hv_notA _).mp ht').trans hh.symm)
            obtain ⟨v, u₀, u₁, hvu₀, hvu₁, he₀_end, he₁_end, hinc_v⟩ := hdeg2
            let V' := {x : V // x ≠ v}
            let φ : V → V' := fun x => if hx : x = v then ⟨u₀, hvu₀.symm⟩ else ⟨x, hx⟩
            have hV'_card : Fintype.card V' + 1 = Fintype.card V := card_subtype_ne v
            by_cases hu01 : u₀ = u₁
            · subst hu01
              let E' := {e : E // e ≠ e₀ ∧ e ≠ e₁}
              have hbr' := bridgeless_delete_parallel_deg2 tail head hbr v u₀ hvu₀ e₀ e₁
                he₀_end he₁_end hinc_v
              have hE'_le : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
              obtain ⟨g', hg'⟩ := ih (Fintype.card V' + Fintype.card E') (by omega) V' E'
                (fun e => φ (tail e.1)) (fun e => φ (head e.1)) rfl (by omega) hbr'
              let d₀ : ZMod 5 := edgeDir tail head e₀ v u₀
              let d₁ : ZMod 5 := edgeDir tail head e₁ u₀ v
              let g : E → ZMod 5 := fun e =>
                if h0 : e = e₀ then d₀
                else if h1 : e = e₁ then d₁
                else g' ⟨e, h0, h1⟩
              have he₁_swap : (tail e₁ = u₀ ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u₀) :=
                he₁_end.symm
              refine ⟨g, ?_, ?_⟩
              · intro e
                dsimp only [g]
                split_ifs with h0 h1
                · exact edgeDir_ne_zero tail head e₀ v u₀
                · exact edgeDir_ne_zero tail head e₁ u₀ v
                · exact hg'.1 ⟨e, h0, h1⟩
              · intro x
                let g_base : E → ZMod 5 := fun e =>
                  if h : e ≠ e₀ ∧ e ≠ e₁ then g' ⟨e, h⟩ else 0
                have hg_decomp : g = fun e =>
                    g_base e + edgeFlow tail head e₀ v u₀ e + edgeFlow tail head e₁ u₀ v e := by
                  ext e
                  dsimp only [g, g_base, edgeFlow, d₀, d₁]
                  by_cases h0 : e = e₀
                  · subst h0; simp [he10.symm]
                  · by_cases h1 : e = e₁
                    · subst h1; simp [h0]
                    · simp [h0, h1]
                rw [hg_decomp, netFlow_add, netFlow_add,
                  netFlow_edgeFlow tail head he₀_end x,
                  netFlow_edgeFlow tail head he₁_swap x]
                have hbase0 : netFlow tail head g_base x = 0 := by
                  by_cases hxv : x = v
                  · subst x
                    unfold netFlow
                    refine Finset.sum_eq_zero fun e _ => ?_
                    by_cases hinc : tail e = v ∨ head e = v
                    · rcases hinc_v e hinc with rfl | rfl <;> simp [g_base]
                    · push Not at hinc; simp [hinc.1, hinc.2]
                  · have hcons := hg'.2 ⟨x, hxv⟩
                    rw [← hcons]
                    unfold netFlow
                    let S : Finset E := Finset.univ.filter (fun e => e ≠ e₀ ∧ e ≠ e₁)
                    have hsum_eq : (∑ e : E, ((if head e = x then g_base e else 0) -
                          (if tail e = x then g_base e else 0))) =
                        ∑ e ∈ S, ((if head e = x then g_base e else 0) -
                          (if tail e = x then g_base e else 0)) := by
                      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
                      have hzero_out : (∑ e ∈ Finset.univ \ S,
                          ((if head e = x then g_base e else 0) -
                            (if tail e = x then g_base e else 0))) = 0 := by
                        refine Finset.sum_eq_zero fun e he => ?_
                        have hnotS : ¬ (e ≠ e₀ ∧ e ≠ e₁) := by
                          simpa [S] using (Finset.mem_sdiff.mp he).2
                        simp [g_base, hnotS]
                      rw [hzero_out, zero_add]
                    rw [hsum_eq, ← Finset.sum_coe_sort S]
                    let eSub : E' ≃ S :=
                      { toFun := fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
                        invFun := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
                        left_inv := fun _ => rfl
                        right_inv := fun _ => rfl }
                    refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
                    have hne_v : tail e.1 ≠ v ∧ head e.1 ≠ v := by
                      constructor <;> intro h
                      · exact (hinc_v e.1 (Or.inl h)).elim e.2.1 e.2.2
                      · exact (hinc_v e.1 (Or.inr h)).elim e.2.1 e.2.2
                    have hh_iff : φ (head e.1) = ⟨x, hxv⟩ ↔ head e.1 = x := by
                      unfold φ
                      rw [dif_neg hne_v.2]
                      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    have ht_iff : φ (tail e.1) = ⟨x, hxv⟩ ↔ tail e.1 = x := by
                      unfold φ
                      rw [dif_neg hne_v.1]
                      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    simp [g_base, eSub, e.2, hh_iff, ht_iff]
                rw [hbase0, zero_add]
                ring
            · let E' := {e : E // e ≠ e₀}
              have hbr' := bridgeless_contract_edge tail head hbr v u₀ hvu₀ e₀ he₀_end
              have hE'_le : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
              obtain ⟨g', hg'⟩ := ih (Fintype.card V' + Fintype.card E') (by omega) V' E'
                (fun e => φ (tail e.1)) (fun e => φ (head e.1)) rfl (by omega) hbr'
              let s₀ : ZMod 5 := (if head e₀ = v then 1 else 0) - (if tail e₀ = v then 1 else 0)
              let s₁ : ZMod 5 := (if head e₁ = v then 1 else 0) - (if tail e₁ = v then 1 else 0)
              have hs₀_sq : s₀ * s₀ = 1 := by
                dsimp only [s₀]
                rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₀.symm]
              have hs₁_nz : s₁ ≠ 0 := by
                dsimp only [s₁]
                rcases he₁_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₁.symm]
              have hs₀_nz : s₀ ≠ 0 := by
                intro h0; rw [h0, zero_mul] at hs₀_sq; exact zero_ne_one hs₀_sq
              let c₀ : ZMod 5 := -(s₀ * s₁ * g' ⟨e₁, he10⟩)
              have hc₀_nz : c₀ ≠ 0 :=
                neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs₀_nz hs₁_nz) (hg'.1 ⟨e₁, he10⟩))
              let g : E → ZMod 5 := fun e => if h : e = e₀ then c₀ else g' ⟨e, h⟩
              have hnet_v : netFlow tail head g v = 0 := by
                unfold netFlow
                rw [Finset.sum_eq_add e₀ e₁ he10.symm]
                · have h0 : ((if head e₀ = v then g e₀ else 0) -
                      (if tail e₀ = v then g e₀ else 0)) = s₀ * c₀ := by
                    dsimp only [g, s₀]
                    rw [dif_pos rfl]
                    rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₀.symm]
                  have h1 : ((if head e₁ = v then g e₁ else 0) -
                      (if tail e₁ = v then g e₁ else 0)) = s₁ * g' ⟨e₁, he10⟩ := by
                    dsimp only [g, s₁]
                    rw [dif_neg he10]
                    rcases he₁_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₁.symm]
                  rw [h0, h1]
                  dsimp only [c₀]
                  calc s₀ * -(s₀ * s₁ * g' ⟨e₁, he10⟩) + s₁ * g' ⟨e₁, he10⟩
                      = -(s₀ * s₀) * (s₁ * g' ⟨e₁, he10⟩) + s₁ * g' ⟨e₁, he10⟩ := by ring
                    _ = 0 := by rw [hs₀_sq]; ring
                · rintro e _ ⟨hne0, hne1⟩
                  have hni : ¬ (tail e = v ∨ head e = v) := fun h =>
                    (hinc_v e h).elim hne0 hne1
                  push Not at hni
                  simp [hni.1, hni.2]
                · intro h; exact absurd (Finset.mem_univ e₀) h
                · intro h; exact absurd (Finset.mem_univ e₁) h
              refine ⟨g, ?_, ?_⟩
              · intro e
                dsimp only [g]
                split_ifs with h
                · exact hc₀_nz
                · exact hg'.1 ⟨e, h⟩
              · intro x
                by_cases hxv : x = v
                · subst hxv; exact hnet_v
                · by_cases hxu : x = u₀
                  · subst x
                    have hsum_vu : netFlow tail head g u₀ + netFlow tail head g v =
                        netFlow (fun e : E' => φ (tail e.1)) (fun e : E' => φ (head e.1)) g'
                          ⟨u₀, hvu₀.symm⟩ := by
                      unfold netFlow
                      rw [← Finset.sum_add_distrib]
                      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
                      have he0_zero :
                          (((if head e₀ = u₀ then g e₀ else 0) - (if tail e₀ = u₀ then g e₀ else 0)) +
                           ((if head e₀ = v then g e₀ else 0) - (if tail e₀ = v then g e₀ else 0))) = 0 := by
                        rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
                          simp [ht, hh, hvu₀, hvu₀.symm]
                      rw [he0_zero, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
                      let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
                        { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩⟩
                          invFun := fun e => ⟨e.1, (Finset.mem_erase.mp e.2).1⟩
                          left_inv := fun _ => rfl
                          right_inv := fun _ => rfl }
                      refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
                      have hge : g e.1 = g' e := by simp [g, e.2]
                      have hh_iff : φ (head e.1) = ⟨u₀, hvu₀.symm⟩ ↔ head e.1 = u₀ ∨ head e.1 = v := by
                        unfold φ
                        by_cases hv' : head e.1 = v
                        · rw [dif_pos hv']; exact ⟨fun _ => Or.inr hv', fun _ => rfl⟩
                        · rw [dif_neg hv']
                          exact ⟨fun h => Or.inl (congrArg Subtype.val h),
                            fun h => Subtype.ext (h.resolve_right hv')⟩
                      have ht_iff : φ (tail e.1) = ⟨u₀, hvu₀.symm⟩ ↔ tail e.1 = u₀ ∨ tail e.1 = v := by
                        unfold φ
                        by_cases hv' : tail e.1 = v
                        · rw [dif_pos hv']; exact ⟨fun _ => Or.inr hv', fun _ => rfl⟩
                        · rw [dif_neg hv']
                          exact ⟨fun h => Or.inl (congrArg Subtype.val h),
                            fun h => Subtype.ext (h.resolve_right hv')⟩
                      simp only [eSub, Equiv.coe_fn_mk, hge]
                      rw [if_congr hh_iff rfl rfl, if_congr ht_iff rfl rfl]
                      by_cases hhu : head e.1 = u₀ <;> by_cases hhv : head e.1 = v <;>
                        by_cases htu : tail e.1 = u₀ <;> by_cases htv : tail e.1 = v
                      all_goals
                        try exact absurd (hhu.symm.trans hhv) hvu₀.symm
                        try exact absurd (htu.symm.trans htv) hvu₀.symm
                      all_goals
                        simp [hhu, hhv, htu, htv, hvu₀, hvu₀.symm]
                    rw [hnet_v, add_zero, hg'.2 ⟨u₀, hvu₀.symm⟩] at hsum_vu
                    exact hsum_vu
                  · have hcons := hg'.2 ⟨x, hxv⟩
                    rw [← hcons]
                    unfold netFlow
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
                    have he0_zero : ((if head e₀ = x then g e₀ else 0) -
                        (if tail e₀ = x then g e₀ else 0)) = 0 := by
                      rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
                        simp [ht, hh, Ne.symm hxv, Ne.symm hxu]
                    rw [he0_zero, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
                    let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
                      { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩⟩
                        invFun := fun e => ⟨e.1, (Finset.mem_erase.mp e.2).1⟩
                        left_inv := fun _ => rfl
                        right_inv := fun _ => rfl }
                    refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
                    have hh_iff : φ (head e.1) = ⟨x, hxv⟩ ↔ head e.1 = x := by
                      unfold φ
                      by_cases hv' : head e.1 = v
                      · rw [dif_pos hv']
                        exact ⟨fun h => absurd (congrArg Subtype.val h) (Ne.symm hxu),
                          fun h => absurd (hv'.symm.trans h) (Ne.symm hxv)⟩
                      · rw [dif_neg hv']
                        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    have ht_iff : φ (tail e.1) = ⟨x, hxv⟩ ↔ tail e.1 = x := by
                      unfold φ
                      by_cases hv' : tail e.1 = v
                      · rw [dif_pos hv']
                        exact ⟨fun h => absurd (congrArg Subtype.val h) (Ne.symm hxu),
                          fun h => absurd (hv'.symm.trans h) (Ne.symm hxv)⟩
                      · rw [dif_neg hv']
                        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    simp [g, eSub, e.2, hh_iff, ht_iff]
        · push Not at hcut
          have hdel_flow : ∀ e₀ : E, ∃ g₀ : E → ZMod 5,
              (∀ v : V, netFlow tail head g₀ v = 0) ∧
              g₀ e₀ = 0 ∧ ∀ e : E, e ≠ e₀ → g₀ e ≠ 0 := by
            intro e₀
            let E' := {e : E // e ≠ e₀}
            have hE'_card : Fintype.card E' + 1 = Fintype.card E := card_subtype_ne e₀
            obtain ⟨g', hg'⟩ := ih (Fintype.card V + Fintype.card E') (by omega) V E'
              (fun e => tail e.1) (fun e => head e.1) rfl hV9 (hcut e₀)
            let g₀ : E → ZMod 5 := fun e => if h : e = e₀ then 0 else g' ⟨e, h⟩
            refine ⟨g₀, ?_, dif_pos rfl, fun e he => by simp [g₀, he, hg'.1 ⟨e, he⟩]⟩
            intro v
            have hcons := hg'.2 v
            rw [← hcons]
            unfold netFlow
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
            have h0 : ((if head e₀ = v then g₀ e₀ else 0) -
                (if tail e₀ = v then g₀ e₀ else 0)) = 0 := by
              simp [g₀]
            rw [h0, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
            let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
              { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩⟩
                invFun := fun e => ⟨e.1, (Finset.mem_erase.mp e.2).1⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
            simp [g₀, eSub, e.2]
          by_cases hpar : ∃ e₀ e₁ : E, e₀ ≠ e₁ ∧
              ((tail e₁ = tail e₀ ∧ head e₁ = head e₀) ∨
               (tail e₁ = head e₀ ∧ head e₁ = tail e₀))
          · obtain ⟨e₀, e₁, hne01, hpar_end⟩ := hpar
            obtain ⟨g₀, hg₀_c, hg₀_0, hg₀_nz⟩ := hdel_flow e₀
            let h : E → ZMod 5 := fun e =>
              edgeFlow tail head e₀ (tail e₀) (head e₀) e +
              edgeFlow tail head e₁ (head e₀) (tail e₀) e
            refine extend_flow_by_short_cycle tail head e₀ g₀ h hg₀_c hg₀_0 hg₀_nz ?_ ?_ ?_
            · intro v
              rw [netFlow_add,
                netFlow_edgeFlow tail head (Or.inl ⟨rfl, rfl⟩) v,
                netFlow_edgeFlow tail head hpar_end.symm v]
              ring
            · dsimp only [h, edgeFlow]
              rw [if_pos rfl, if_neg hne01, add_zero]
              exact edgeDir_ne_zero tail head e₀ (tail e₀) (head e₀)
            · have hsub : Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0) ⊆ ({e₁} : Finset E) := by
                intro e he
                obtain ⟨he0, hne⟩ := (Finset.mem_filter.mp he).2
                rw [Finset.mem_singleton]
                by_contra he1
                apply hne
                simp [h, edgeFlow, he0, he1]
              calc (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card
                  ≤ ({e₁} : Finset E).card := Finset.card_le_card hsub
                _ = 1 := Finset.card_singleton e₁
                _ ≤ 3 := by omega
          · push Not at hpar
            let Adj : V → V → Prop := fun a b =>
              ∃ e : E, (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)
            have hAdj_symm : ∀ {a b : V}, Adj a b → Adj b a := by
              intro a b ⟨e, h⟩; exact ⟨e, h.symm⟩
            have hAdj_irrefl : ∀ {a : V}, ¬ Adj a a := by
              intro a ⟨e, h⟩
              rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> exact hloop e (ht.trans hh.symm)
            by_cases htri : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ Adj a b ∧ Adj b c ∧ Adj c a
            · obtain ⟨a, b, c, hab_ne, hbc_ne, hca_ne, ⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := htri
              have hne01 : e₀ ≠ e₁ := by
                rintro rfl
                rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₁ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact hab_ne (h1.symm.trans h3)
                · exact hca_ne (h3.symm.trans h1)
                · exact hca_ne (h4.symm.trans h2)
                · exact hab_ne (h2.symm.trans h4)
              have hne02 : e₀ ≠ e₂ := by
                rintro rfl
                rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact hca_ne (h3.symm.trans h1)
                · exact hbc_ne (h2.symm.trans h4)
                · exact hbc_ne (h1.symm.trans h3)
                · exact hca_ne (h4.symm.trans h2)
              obtain ⟨g₀, hg₀_c, hg₀_0, hg₀_nz⟩ := hdel_flow e₀
              let h : E → ZMod 5 := fun e =>
                edgeFlow tail head e₀ a b e +
                edgeFlow tail head e₁ b c e +
                edgeFlow tail head e₂ c a e
              refine extend_flow_by_short_cycle tail head e₀ g₀ h hg₀_c hg₀_0 hg₀_nz ?_ ?_ ?_
              · intro v
                rw [netFlow_add, netFlow_add,
                  netFlow_edgeFlow tail head he₀ v,
                  netFlow_edgeFlow tail head he₁ v,
                  netFlow_edgeFlow tail head he₂ v]
                ring
              · dsimp only [h, edgeFlow]
                rw [if_pos rfl, if_neg hne01, if_neg hne02, add_zero, add_zero]
                exact edgeDir_ne_zero tail head e₀ a b
              · have hsub : Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0) ⊆
                    ({e₁, e₂} : Finset E) := by
                  intro e he
                  obtain ⟨he0, hne⟩ := (Finset.mem_filter.mp he).2
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  by_contra hnot
                  push Not at hnot
                  apply hne
                  simp [h, edgeFlow, he0, hnot.1, hnot.2]
                calc (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card
                    ≤ ({e₁, e₂} : Finset E).card := Finset.card_le_card hsub
                  _ ≤ 2 := Finset.card_le_two
                  _ ≤ 3 := by omega
            · by_cases hquad : ∃ a b c d : V,
                  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
                  Adj a b ∧ Adj b c ∧ Adj c d ∧ Adj d a
              · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
                    ⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩⟩ := hquad
                have hne01 : e₀ ≠ e₁ := by
                  rintro rfl
                  rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₁ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact hab (h1.symm.trans h3)
                  · exact hac (h1.symm.trans h3)
                  · exact hac (h2.symm.trans h4)
                  · exact hab (h2.symm.trans h4)
                have hne02 : e₀ ≠ e₂ := by
                  rintro rfl
                  rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact hac (h1.symm.trans h3)
                  · exact had (h1.symm.trans h3)
                  · exact hbc (h1.symm.trans h3)
                  · exact hbd (h1.symm.trans h3)
                have hne03 : e₀ ≠ e₃ := by
                  rintro rfl
                  rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₃ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact had (h1.symm.trans h3)
                  · exact hbd (h2.symm.trans h4)
                  · exact hbd (h1.symm.trans h3)
                  · exact had (h2.symm.trans h4)
                obtain ⟨g₀, hg₀_c, hg₀_0, hg₀_nz⟩ := hdel_flow e₀
                let h : E → ZMod 5 := fun e =>
                  edgeFlow tail head e₀ a b e +
                  edgeFlow tail head e₁ b c e +
                  edgeFlow tail head e₂ c d e +
                  edgeFlow tail head e₃ d a e
                refine extend_flow_by_short_cycle tail head e₀ g₀ h hg₀_c hg₀_0 hg₀_nz ?_ ?_ ?_
                · intro v
                  rw [netFlow_add, netFlow_add, netFlow_add,
                    netFlow_edgeFlow tail head he₀ v,
                    netFlow_edgeFlow tail head he₁ v,
                    netFlow_edgeFlow tail head he₂ v,
                    netFlow_edgeFlow tail head he₃ v]
                  ring
                · dsimp only [h, edgeFlow]
                  rw [if_pos rfl, if_neg hne01, if_neg hne02, if_neg hne03,
                    add_zero, add_zero, add_zero]
                  exact edgeDir_ne_zero tail head e₀ a b
                · have hsub : Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0) ⊆
                      ({e₁, e₂, e₃} : Finset E) := by
                    intro e he
                    obtain ⟨he0, hne⟩ := (Finset.mem_filter.mp he).2
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    by_contra hnot
                    push Not at hnot
                    apply hne
                    simp [h, edgeFlow, he0, hnot.1, hnot.2.1, hnot.2.2]
                  calc (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card
                      ≤ ({e₁, e₂, e₃} : Finset E).card := Finset.card_le_card hsub
                    _ ≤ 3 := Finset.card_le_three
              · exfalso
                let N : V → Finset V := fun x => Finset.univ.filter (fun y => Adj x y)
                have hdeg_ge3 : ∀ x : V, (∃ e : E, tail e = x ∨ head e = x) → 3 ≤ (N x).card := by
                  intro x ⟨e₁, he₁⟩
                  let Inc : Finset E := Finset.univ.filter (fun e => tail e = x ∨ head e = x)
                  have hInc_ge3 : 3 ≤ Inc.card := by
                    have h1 : e₁ ∈ Inc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩
                    have hInc_ge2 : ∃ e₂ ∈ Inc, e₂ ≠ e₁ := by
                      have hr := hbr e₁
                      have hne_end : tail e₁ ≠ head e₁ := hloop e₁
                      by_contra huniq
                      push Not at huniq
                      have hstay : ∀ a b, Relation.ReflTransGen (AdjWithout tail head e₁) a b →
                          a = x → b = x := by
                        intro a b hab hax
                        induction hab using Relation.ReflTransGen.head_induction_on with
                        | refl => exact hax
                        | @head u w huw _ ih =>
                            apply ih
                            rcases huw with ⟨e', hne', ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
                            · have hm : e' ∈ Inc :=
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (ht.trans hax)⟩
                              exact absurd (huniq e' hm) hne'
                            · have hm : e' ∈ Inc :=
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hh.trans hax)⟩
                              exact absurd (huniq e' hm) hne'
                      rcases he₁ with ht | hh
                      · exact hne_end (ht.trans (hstay _ _ hr ht).symm)
                      · have hsymm : ∀ a b, Relation.ReflTransGen (AdjWithout tail head e₁) a b →
                            Relation.ReflTransGen (AdjWithout tail head e₁) b a := by
                          intro a b hab
                          induction hab using Relation.ReflTransGen.head_induction_on with
                          | refl => exact Relation.ReflTransGen.refl
                          | @head u w huw _ ih =>
                              rcases huw with ⟨e', hne', hdir⟩
                              exact ih.tail ⟨e', hne', hdir.symm⟩
                        exact hne_end ((hstay _ _ (hsymm _ _ hr) hh).trans hh.symm)
                    obtain ⟨e₂, h2, hne21⟩ := hInc_ge2
                    have hInc_ge3' : ∃ e₃ ∈ Inc, e₃ ≠ e₁ ∧ e₃ ≠ e₂ := by
                      by_contra huniq
                      push Not at huniq
                      have hbr2 := hcut e₁ ⟨e₂, hne21⟩
                      have hne_end2 : tail e₂ ≠ head e₂ := hloop e₂
                      have he₂_inc : tail e₂ = x ∨ head e₂ = x := (Finset.mem_filter.mp h2).2
                      have hstay2 : ∀ a b,
                          Relation.ReflTransGen
                            (AdjWithout (fun e : {e : E // e ≠ e₁} => tail e.1)
                              (fun e : {e : E // e ≠ e₁} => head e.1) ⟨e₂, hne21⟩) a b →
                          a = x → b = x := by
                        intro a b hab hax
                        induction hab using Relation.ReflTransGen.head_induction_on with
                        | refl => exact hax
                        | @head u w huw _ ih =>
                            apply ih
                            rcases huw with ⟨⟨e', he'1⟩, hne'2, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
                            · have hm : e' ∈ Inc :=
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (ht.trans hax)⟩
                              have he'2 : e' ≠ e₂ := fun h => hne'2 (Subtype.ext h)
                              exact absurd (huniq e' hm he'1) he'2
                            · have hm : e' ∈ Inc :=
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hh.trans hax)⟩
                              have he'2 : e' ≠ e₂ := fun h => hne'2 (Subtype.ext h)
                              exact absurd (huniq e' hm he'1) he'2
                      rcases he₂_inc with ht | hh
                      · exact hne_end2 (ht.trans (hstay2 _ _ hbr2 ht).symm)
                      · have hsymm2 : ∀ a b,
                            Relation.ReflTransGen
                              (AdjWithout (fun e : {e : E // e ≠ e₁} => tail e.1)
                                (fun e : {e : E // e ≠ e₁} => head e.1) ⟨e₂, hne21⟩) a b →
                            Relation.ReflTransGen
                              (AdjWithout (fun e : {e : E // e ≠ e₁} => tail e.1)
                                (fun e : {e : E // e ≠ e₁} => head e.1) ⟨e₂, hne21⟩) b a := by
                          intro a b hab
                          induction hab using Relation.ReflTransGen.head_induction_on with
                          | refl => exact Relation.ReflTransGen.refl
                          | @head u w huw _ ih =>
                              rcases huw with ⟨e', hne', hdir⟩
                              exact ih.tail ⟨e', hne', hdir.symm⟩
                        exact hne_end2 ((hstay2 _ _ (hsymm2 _ _ hbr2) hh).trans hh.symm)
                    obtain ⟨e₃, h3, hne31, hne32⟩ := hInc_ge3'
                    have hsub : ({e₁, e₂, e₃} : Finset E) ⊆ Inc := by
                      intro e he
                      simp only [Finset.mem_insert, Finset.mem_singleton] at he
                      rcases he with rfl | rfl | rfl <;> assumption
                    have hcard3 : ({e₁, e₂, e₃} : Finset E).card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                        Finset.card_singleton]
                      · simp [hne32.symm]
                      · simp [hne21.symm, hne31.symm]
                    have := Finset.card_le_card hsub
                    omega
                  let other : E → V := fun e => if tail e = x then head e else tail e
                  have hinj : Set.InjOn other (Inc : Set E) := by
                    intro e₁' h1' e₂' h2' heq
                    by_contra hne'
                    have hi1 := (Finset.mem_filter.mp h1').2
                    have hi2 := (Finset.mem_filter.mp h2').2
                    have hnp := hpar e₁' e₂' hne'
                    dsimp only [other] at heq
                    by_cases ht1' : tail e₁' = x <;> by_cases ht2' : tail e₂' = x
                    · rw [if_pos ht1', if_pos ht2'] at heq
                      exact hnp.1 (ht2'.trans ht1'.symm) heq.symm
                    · rw [if_pos ht1', if_neg ht2'] at heq
                      have hh2' : head e₂' = x := hi2.resolve_left ht2'
                      exact hnp.2 heq.symm (hh2'.trans ht1'.symm)
                    · rw [if_neg ht1', if_pos ht2'] at heq
                      have hh1' : head e₁' = x := hi1.resolve_left ht1'
                      exact hnp.2 (ht2'.trans hh1'.symm) heq.symm
                    · rw [if_neg ht1', if_neg ht2'] at heq
                      have hh1' : head e₁' = x := hi1.resolve_left ht1'
                      have hh2' : head e₂' = x := hi2.resolve_left ht2'
                      exact hnp.1 heq.symm (hh2'.trans hh1'.symm)
                  have hsubN : Inc.image other ⊆ N x := by
                    intro y hy
                    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
                    have hi := (Finset.mem_filter.mp he).2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ?_⟩
                    dsimp only [other]
                    by_cases ht : tail e = x
                    · rw [if_pos ht]; exact Or.inl ⟨ht, rfl⟩
                    · rw [if_neg ht]; exact Or.inr ⟨rfl, hi.resolve_left ht⟩
                  have hcard_eq : (Inc.image other).card = Inc.card :=
                    Finset.card_image_of_injOn hinj
                  have hleN := Finset.card_le_card hsubN
                  omega
                obtain ⟨eStar⟩ := hE_empty
                let v₀ : V := tail eStar
                have hv₀_deg : 3 ≤ (N v₀).card := hdeg_ge3 v₀ ⟨eStar, Or.inl rfl⟩
                obtain ⟨u₁, hu₁, u₂, hu₂, h12, hsub2⟩ :
                    ∃ u₁ ∈ N v₀, ∃ u₂ ∈ N v₀, u₁ ≠ u₂ ∧ 1 ≤ ((N v₀).erase u₁ |>.erase u₂).card := by
                  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (N v₀).card)
                  have hcard1 : 2 ≤ ((N v₀).erase u₁).card := by
                    rw [Finset.card_erase_of_mem hu₁]; omega
                  obtain ⟨u₂, hu₂'⟩ := Finset.card_pos.mp (by omega : 0 < ((N v₀).erase u₁).card)
                  have hne12 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂').1
                  have hu₂ : u₂ ∈ N v₀ := (Finset.mem_erase.mp hu₂').2
                  have hcard2 : 1 ≤ (((N v₀).erase u₁).erase u₂).card := by
                    rw [Finset.card_erase_of_mem hu₂']; omega
                  exact ⟨u₁, hu₁, u₂, hu₂, hne12.symm, hcard2⟩
                obtain ⟨u₃, hu₃'⟩ := Finset.card_pos.mp (by omega : 0 < (((N v₀).erase u₁).erase u₂).card)
                have h32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃').1
                have hu₃'' := (Finset.mem_erase.mp hu₃').2
                have h31 : u₃ ≠ u₁ := (Finset.mem_erase.mp hu₃'').1
                have hu₃ : u₃ ∈ N v₀ := (Finset.mem_erase.mp hu₃'').2
                have hadj1 : Adj v₀ u₁ := (Finset.mem_filter.mp hu₁).2
                have hadj2 : Adj v₀ u₂ := (Finset.mem_filter.mp hu₂).2
                have hadj3 : Adj v₀ u₃ := (Finset.mem_filter.mp hu₃).2
                have hv1 : v₀ ≠ u₁ := fun h => hAdj_irrefl (h ▸ hadj1)
                have hv2 : v₀ ≠ u₂ := fun h => hAdj_irrefl (h ▸ hadj2)
                have hv3 : v₀ ≠ u₃ := fun h => hAdj_irrefl (h ▸ hadj3)
                let S0 : Finset V := {v₀, u₁, u₂, u₃}
                let S1 : Finset V := (N u₁).erase v₀
                let S2 : Finset V := (N u₂).erase v₀
                let S3 : Finset V := (N u₃).erase v₀
                have hS0_card : S0.card = 4 := by
                  dsimp only [S0]
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp [h32.symm]
                  · simp [h12, h31.symm]
                  · simp [hv1, hv2, hv3]
                have hSi_card : ∀ u : V, Adj v₀ u → 2 ≤ ((N u).erase v₀).card := by
                  intro u ⟨e, he⟩
                  have hinc : ∃ e' : E, tail e' = u ∨ head e' = u :=
                    ⟨e, he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩
                  have h3 := hdeg_ge3 u hinc
                  have hv_mem : v₀ ∈ N u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdj_symm ⟨e, he⟩⟩
                  rw [Finset.card_erase_of_mem hv_mem]
                  omega
                have hS1_card : 2 ≤ S1.card := hSi_card u₁ hadj1
                have hS2_card : 2 ≤ S2.card := hSi_card u₂ hadj2
                have hS3_card : 2 ≤ S3.card := hSi_card u₃ hadj3
                have hdisj_S0 : ∀ u : V, Adj v₀ u → Disjoint S0 ((N u).erase v₀) := by
                  intro u hadju
                  rw [Finset.disjoint_left]
                  intro w hw0 hwu
                  have hwv : w ≠ v₀ := (Finset.mem_erase.mp hwu).1
                  have hadj_uw : Adj u w := (Finset.mem_filter.mp (Finset.mem_erase.mp hwu).2).2
                  have hwu_ne : u ≠ w := fun h => hAdj_irrefl (h ▸ hadj_uw)
                  have hvu_ne : v₀ ≠ u := fun h => hAdj_irrefl (h ▸ hadju)
                  dsimp only [S0] at hw0
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw0
                  rcases hw0 with rfl | rfl | rfl | rfl
                  · exact hwv rfl
                  · exact htri ⟨v₀, u, w, hvu_ne, hwu_ne, hwv, hadju, hadj_uw, hAdj_symm hadj1⟩
                  · exact htri ⟨v₀, u, w, hvu_ne, hwu_ne, hwv, hadju, hadj_uw, hAdj_symm hadj2⟩
                  · exact htri ⟨v₀, u, w, hvu_ne, hwu_ne, hwv, hadju, hadj_uw, hAdj_symm hadj3⟩
                have hdisj_SS : ∀ {ua ub : V}, ua ≠ ub → Adj v₀ ua → Adj v₀ ub →
                    Disjoint ((N ua).erase v₀) ((N ub).erase v₀) := by
                  intro ua ub hab hadja hadjb
                  rw [Finset.disjoint_left]
                  intro w hwa hwb
                  have hwv : w ≠ v₀ := (Finset.mem_erase.mp hwa).1
                  have hadj_aw : Adj ua w := (Finset.mem_filter.mp (Finset.mem_erase.mp hwa).2).2
                  have hadj_bw : Adj ub w := (Finset.mem_filter.mp (Finset.mem_erase.mp hwb).2).2
                  have hwa_ne : ua ≠ w := fun h => hAdj_irrefl (h ▸ hadj_aw)
                  have hwb_ne : ub ≠ w := fun h => hAdj_irrefl (h ▸ hadj_bw)
                  have hva_ne : v₀ ≠ ua := fun h => hAdj_irrefl (h ▸ hadja)
                  have hvb_ne : v₀ ≠ ub := fun h => hAdj_irrefl (h ▸ hadjb)
                  exact hquad ⟨v₀, ua, w, ub, hva_ne, hwv.symm, hvb_ne, hwa_ne, hab, hwb_ne.symm,
                    hadja, hadj_aw, hAdj_symm hadj_bw, hAdj_symm hadjb⟩
                have hd01 : Disjoint S0 S1 := hdisj_S0 u₁ hadj1
                have hd02 : Disjoint S0 S2 := hdisj_S0 u₂ hadj2
                have hd03 : Disjoint S0 S3 := hdisj_S0 u₃ hadj3
                have hd12 : Disjoint S1 S2 := hdisj_SS h12 hadj1 hadj2
                have hd13 : Disjoint S1 S3 := hdisj_SS h31.symm hadj1 hadj3
                have hd23 : Disjoint S2 S3 := hdisj_SS h32.symm hadj2 hadj3
                have hcard_union : (S0 ∪ S1 ∪ S2 ∪ S3).card =
                    S0.card + S1.card + S2.card + S3.card := by
                  rw [Finset.card_union_of_disjoint
                      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
                    Finset.card_union_of_disjoint
                      (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
                    Finset.card_union_of_disjoint hd01]
                have hle_V : (S0 ∪ S1 ∪ S2 ∪ S3).card ≤ Fintype.card V :=
                  Finset.card_le_univ _
                omega

end OMA.P_opg_5_flow_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R1_H2_R1.H1 := by
  intro V E _ _ _ tail head _ hV9 hbr _ _
  obtain ⟨g, hg⟩ :=
    OMA.P_opg_5_flow_conjecture_R1_H2_R1_H1.exists_nzMod5Flow_of_card_le_nine
      (Fintype.card V + Fintype.card E) V E tail head rfl hV9 hbr
  exact OMA.P_opg_5_flow_conjecture_R1_H2_R1_H1.exists_int5Flow_of_mod5Flow tail head g hg

import OMAStatements.S_opg_unit_vector_flows
import Mathlib

/-!
# Unit vector flows: graphs with a nowhere-zero 4-flow

This reduction proves Jain's conjecture for every finite multigraph that has a nowhere-zero
integer `4`-flow, and splits the remaining graphs (those with no nowhere-zero `4`-flow) by
whether they are cubic.

Proof of the `4`-flow case, carried out below.
* *Orientation lemma.* If every vertex meets an even number of ends of edges of a set `A`
  (loops count twice), then `A` carries an integer circulation with values `±1` on `A` and `0`
  off `A`. Induction on `|A|` by splitting off: a loop is removed and given value `1`; otherwise
  take an edge `e` of `A` with tail `v` and a second edge `e₂` of `A` at `v` with other end
  `w`, move the tail of `e` from `v` to `w`, delete `e₂`, and lift the circulation back by
  sending along `e₂` (from `w` to `v`) the value carried by `e`.
* *Lift.* Hence the edges of odd value of any integer circulation `f` carry a `±1`
  circulation `h` (the parity of `f` at each vertex makes the odd edges an even set).
* *Three circulations.* For a nowhere-zero `4`-flow `f`, let `h₁` lift `f`,
  `f₂ = (f - h₁) / 2` (an integer circulation, odd wherever `f = ±2`), `h₂` lift `f₂`, and
  `h₃` lift `h₁ + h₂`. Every edge lies in exactly two of the supports of `h₁, h₂, h₃`.
* *Unit vectors.* `φ = (h₁ • b₀ + h₂ • b₁ + h₃ • b₂) / √2` for the standard basis
  `b₀, b₁, b₂` of `ℝ³` is a flow (a linear combination of circulations) with
  `‖φ e‖² = (h₁² + h₂² + h₃²) / 2 = 1`.

In particular the conjecture holds for all bridgeless graphs with a nowhere-zero `4`-flow
(e.g. all Eulerian graphs and all `3`-edge-colourable cubic graphs).

What remains are the bridgeless graphs with no nowhere-zero `4`-flow:
* `H1`: those in which every vertex has degree `3` (the cubic case, i.e. snarks);
* `H2`: those having a vertex of degree different from `3`.
-/

namespace OMA.R_opg_unit_vector_flows_R2

open Finset OMA.S_opg_unit_vector_flows

/-- Cubic bridgeless graphs without a nowhere-zero `4`-flow have an `S²`-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    Bridgeless src tgt →
    (¬ ∃ f : E → ℤ, (∀ e, f e ≠ 0 ∧ |f e| < 4) ∧
        ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e =
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e) →
    (∀ v : V, (Finset.univ.filter (fun e => src e = v)).card +
        (Finset.univ.filter (fun e => tgt e = v)).card = 3) →
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e

/-- Non-cubic bridgeless graphs without a nowhere-zero `4`-flow have an `S²`-flow. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    Bridgeless src tgt →
    (¬ ∃ f : E → ℤ, (∀ e, f e ≠ 0 ∧ |f e| < 4) ∧
        ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e =
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e) →
    (¬ ∀ v : V, (Finset.univ.filter (fun e => src e = v)).card +
        (Finset.univ.filter (fun e => tgt e = v)).card = 3) →
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e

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

/-- The odd part of an integer circulation carries a `±1` circulation. -/
private theorem lift {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] (src tgt : E → V)
    (f : E → ℤ)
    (hf : ∀ x, ∑ e, f e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) = 0) :
    ∃ g : E → ℤ, (∀ e, Odd (f e) → g e = 1 ∨ g e = -1) ∧ (∀ e, ¬ Odd (f e) → g e = 0) ∧
      ∀ x, ∑ e, g e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) = 0 := by
  obtain ⟨g, h1, h2, h3⟩ := orient tgt _ src (univ.filter fun e => Odd (f e)) rfl (by
    intro x
    have hE : Even (∑ e, (f e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) -
        if Odd (f e) then ((if src e = x then 1 else 0) + (if tgt e = x then 1 else 0) : ℤ)
          else 0)) := by
      apply Finset.even_sum
      intro e _
      by_cases ho : Odd (f e)
      · obtain ⟨k, hk⟩ := ho
        rw [if_pos (show Odd (f e) from ⟨k, hk⟩), Int.even_iff]
        by_cases ht : tgt e = x <;> by_cases hs : src e = x <;>
          simp only [ht, hs, if_true, if_false] <;> omega
      · rw [if_neg ho, Int.even_iff]
        obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp ho
        by_cases ht : tgt e = x <;> by_cases hs : src e = x <;>
          simp only [ht, hs, if_true, if_false] <;> omega
    rw [Finset.sum_sub_distrib, hf x, zero_sub, even_neg, ← Finset.sum_filter] at hE
    exact hE)
  refine ⟨g, fun e he => h1 e (by simpa using he), fun e he => h2 e (by simpa using he), h3⟩

/-- Single-sum form of the conservation law. -/
private theorem cons_iff {V E : Type} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (f : E → ℤ) (x : V) :
    ∑ e, f e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) =
      ∑ e ∈ univ.filter (fun e => tgt e = x), f e -
        ∑ e ∈ univ.filter (fun e => src e = x), f e := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs <;> ring

/-- Three orthogonal vectors of norm `1/√2`: a combination with coefficients whose squares sum
to `2` is a unit vector. -/
private theorem norm_combo (a b d : ℝ) (h : a ^ 2 + b ^ 2 + d ^ 2 = 2) :
    ‖(1 / Real.sqrt 2) • (a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        d • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ = 1 := by
  have hsq : ‖(1 / Real.sqrt 2) • (a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        d • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    simp only [mul_pow, inv_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [h]
  have hn := norm_nonneg ((1 / Real.sqrt 2) • (a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        d • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  nlinarith [hsq, hn]

/-- A nowhere-zero integer `4`-flow yields an `S²`-flow. -/
private theorem s2_of_four {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (f : E → ℤ) (hnz : ∀ e, f e ≠ 0 ∧ |f e| < 4)
    (hcons : ∀ v : V, ∑ e ∈ univ.filter (fun e => tgt e = v), f e =
          ∑ e ∈ univ.filter (fun e => src e = v), f e) :
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ univ.filter (fun e => src e = v), φ e := by
  classical
  have hf : ∀ x, ∑ e, f e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) = 0 :=
    fun x => by rw [cons_iff, hcons x, sub_self]
  obtain ⟨h1, h1o, h1e, h1c⟩ := lift src tgt f hf
  have hdiv : ∀ e, 2 ∣ f e - h1 e := by
    intro e
    by_cases ho : Odd (f e)
    · rcases h1o e ho with h | h <;> rw [h] <;> obtain ⟨k, hk⟩ := ho <;> rw [hk]
      · exact ⟨k, by ring⟩
      · exact ⟨k + 1, by ring⟩
    · rw [h1e e ho]
      obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp ho
      exact ⟨k, by rw [hk]; ring⟩
  let f2 : E → ℤ := fun e => (f e - h1 e) / 2
  have hf2 : ∀ e, 2 * f2 e = f e - h1 e := fun e => Int.mul_ediv_cancel' (hdiv e)
  have hf2c : ∀ x, ∑ e, f2 e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) = 0 := by
    intro x
    have h' : ∑ e, 2 * (f2 e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0))) =
        ∑ e, (f e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) -
          h1 e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0))) := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← mul_assoc, hf2 e]
      ring
    rw [Finset.sum_sub_distrib, hf x, h1c x, sub_zero, ← Finset.mul_sum] at h'
    linarith
  obtain ⟨h2, h2o, h2e, h2c⟩ := lift src tgt f2 hf2c
  have hf3c : ∀ x, ∑ e, (h1 e + h2 e) *
      ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) = 0 := by
    intro x
    simp only [add_mul, Finset.sum_add_distrib, h1c x, h2c x, add_zero]
  obtain ⟨h3, h3o, h3e, h3c⟩ := lift src tgt (fun e => h1 e + h2 e) hf3c
  -- every edge lies in exactly two of the three supports
  have htwo : ∀ e, (h1 e : ℝ) ^ 2 + (h2 e : ℝ) ^ 2 + (h3 e : ℝ) ^ 2 = 2 := by
    intro e
    have key : h1 e ^ 2 + h2 e ^ 2 + h3 e ^ 2 = 2 := by
      by_cases ho : Odd (f e)
      · have ha := h1o e ho
        by_cases ho2 : Odd (f2 e)
        · have hb := h2o e ho2
          have hc : h3 e = 0 := h3e e (by
            rw [Int.not_odd_iff_even]
            rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h'] <;> decide)
          rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h', hc] <;> norm_num
        · have hb := h2e e ho2
          have hc := h3o e (by rw [hb, add_zero]; rcases ha with h | h <;> rw [h] <;> decide)
          rcases ha with h | h <;> rcases hc with h' | h' <;> rw [h, hb, h'] <;> norm_num
      · have ha := h1e e ho
        have hev : f e = 2 ∨ f e = -2 := by
          obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp ho
          have h0 := (hnz e).1
          have h4 := (hnz e).2
          rw [abs_lt] at h4
          omega
        have ho2 : Odd (f2 e) := by
          have := hf2 e
          rw [ha, sub_zero] at this
          rcases hev with h | h
          · exact ⟨0, by omega⟩
          · exact ⟨-1, by omega⟩
        have hb := h2o e ho2
        have hc := h3o e (by rw [ha, zero_add]; rcases hb with h | h <;> rw [h] <;> decide)
        rcases hb with h | h <;> rcases hc with h' | h' <;> rw [ha, h, h'] <;> norm_num
    exact_mod_cast key
  let b : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  let c : ℝ := 1 / Real.sqrt 2
  let φ : E → EuclideanSpace ℝ (Fin 3) := fun e =>
    c • ((h1 e : ℝ) • b 0 + (h2 e : ℝ) • b 1 + (h3 e : ℝ) • b 2)
  refine ⟨φ, ?_, ?_⟩
  · intro e
    exact norm_combo _ _ _ (htwo e)
  · intro v
    have hsum : ∀ s : Finset E, ∑ e ∈ s, φ e = c • ((∑ e ∈ s, (h1 e : ℝ)) • b 0 +
        (∑ e ∈ s, (h2 e : ℝ)) • b 1 + (∑ e ∈ s, (h3 e : ℝ)) • b 2) := by
      intro s
      simp only [φ, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_smul]
    have hk : ∀ g : E → ℤ, (∀ x, ∑ e, g e * ((if tgt e = x then 1 else 0) -
        (if src e = x then 1 else 0)) = 0) →
        ∑ e ∈ univ.filter (fun e => tgt e = v), (g e : ℝ) =
          ∑ e ∈ univ.filter (fun e => src e = v), (g e : ℝ) := by
      intro g hg
      have := hg v
      rw [cons_iff, sub_eq_zero] at this
      exact_mod_cast this
    rw [hsum, hsum, hk h1 h1c, hk h2 h2c, hk h3 h3c]

end Basic

theorem main : H1 → H2 → type_of% @OMA.S_opg_unit_vector_flows.main := by
  intro h1 h2 V E _ _ _ src tgt hb
  by_cases h4 : ∃ f : E → ℤ, (∀ e, f e ≠ 0 ∧ |f e| < 4) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e
  · obtain ⟨f, hnz, hc⟩ := h4
    exact s2_of_four src tgt f hnz hc
  · by_cases hcub : ∀ v : V, (Finset.univ.filter (fun e => src e = v)).card +
        (Finset.univ.filter (fun e => tgt e = v)).card = 3
    · exact h1 V E src tgt hb h4 hcub
    · exact h2 V E src tgt hb h4 hcub

end OMA.R_opg_unit_vector_flows_R2

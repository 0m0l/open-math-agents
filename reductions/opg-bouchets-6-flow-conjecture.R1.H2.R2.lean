import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1
import Mathlib

-- Reduction opg-bouchets-6-flow-conjecture.R1.H2.R2 of step opg-bouchets-6-flow-conjecture.R1.H2
-- Credit: @TexanJimBo

/-!
Bouchet via paired differences on cycles

Give each edge end a separate port, and join ports over each old vertex by
permutation cycles. Integrating the signed weights and translating the result
gives a nowhere-zero flow on the resulting cubic graph. Apply the preprint
8-flow bound (H1) there. The only remaining task (H2) has no arbitrary
incidence maps, unbounded witnesses or sums. It asks to recolour cycles with
paired jumps, using a fixed finite palette. A solution on the expanded graph
contracts by cancellation. The proof works without the restrictions on the
original vertex count, signs or starting bound.

Neither hypothesis is proved here. In particular the recolouring problem
carries the open difficulty of the conjecture.
-/

namespace OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R2

open OMA.S_opg_bouchets_6_flow_conjecture

/- Integrate an integer function of total zero on each fibre. When inserting z
   into the cycle after t, charge t with the combined increment until the
   induction returns. Points outside the current set remain fixed. -/
lemma insert_ports {P V : Type} [DecidableEq V] (v : P → V)
    (s : Finset P) (a : P → ℤ)
    (ha : ∀ x, (∑ u ∈ s, if v u = x then a u else 0) = 0) :
    ∃ (σ : Equiv.Perm P) (h : P → ℤ), (∀ u, v (σ u) = v u) ∧
      (∀ u ∉ s, σ u = u) ∧ ∀ u ∈ s, h (σ u) = h u + a u := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => exact ⟨Equiv.refl P, fun _ => 0, fun _ => rfl, fun _ _ => rfl, by simp⟩
  | @insert z s hz ih =>
    simp only [Finset.sum_insert hz] at ha
    by_cases hs : ∃ t ∈ s, v t = v z
    · obtain ⟨t, ht, htz⟩ := hs
      have hne : t ≠ z := fun h => hz (h ▸ ht)
      let b : P → ℤ := fun u => a u + if u = t then a z else 0
      have hb : ∀ x, (∑ u ∈ s, if v u = x then b u else 0) = 0 := by
        intro x
        have aux (u : P) : (if v u = x then b u else 0) =
            (if v u = x then a u else 0) + (if u = t then (if v z = x then a z else 0) else 0) := by
          by_cases hu : u = t
          · subst u
            by_cases hx : v z = x <;> simp [b, htz, hx]
          · simp [b, hu]
        simp only [aux, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ht]
        rw [add_comm]
        exact ha x
      obtain ⟨σ, h, hv, hf, he⟩ := ih b hb
      have hz' : σ z = z := hf z hz
      have skip (u : P) (hu : u ≠ z) : σ u ≠ z := fun e => hu (σ.injective (e.trans hz'.symm))
      refine ⟨(Equiv.swap z t).trans σ, fun u => if u = z then h t + a t else h u, ?_, ?_, ?_⟩
      · intro u
        rw [Equiv.trans_apply, hv]
        by_cases h1 : u = z
        · simpa [h1] using htz
        by_cases h2 : u = t
        · simpa [h2] using htz.symm
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · intro u hu
        simp only [Finset.mem_insert, not_or] at hu
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hu.1
          (show u ≠ t from fun e => hu.2 (e.symm ▸ ht)), hf u hu.2]
      · intro u hu
        simp only [Equiv.trans_apply]
        rcases Finset.mem_insert.mp hu with rfl | hus
        · simp only [Equiv.swap_apply_left, if_neg (skip t hne), he t ht]
          simp [b, add_assoc]
        have h1 : u ≠ z := fun e => hz (e ▸ hus)
        by_cases h2 : u = t
        · subst u
          simp [hz', hne]
        simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg (skip u h1), if_neg h1, he u hus]
        simp [b, h2]
    · have hzero : a z = 0 := by
        have hzsum : (∑ u ∈ s, if v u = v z then a u else 0) = 0 :=
          Finset.sum_eq_zero fun u hu => if_neg (fun e => hs ⟨u, hu, e⟩)
        simpa [hzsum] using ha (v z)
      obtain ⟨σ, h, hv, hf, he⟩ := ih a (fun x => by simpa [hzero] using ha x)
      refine ⟨σ, h, hv, fun u hu => hf u (fun e => hu (Finset.mem_insert_of_mem e)), ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · simp [hf _ hz, hzero]
      exact he _ hus

lemma port_cycle (P V : Type) [Fintype P] [DecidableEq V] (v : P → V)
    (a : P → ℤ) (ha : ∀ x, (∑ z ∈ Finset.univ.filter (fun z => v z = x), a z) = 0) :
    ∃ σ : Equiv.Perm P, (∀ z, v (σ z) = v z) ∧ ∃ h : P → ℤ, ∀ z, h (σ z) = h z + a z := by
  simp only [Finset.sum_filter] at ha
  obtain ⟨σ, h, hv, _, he⟩ := insert_ports v Finset.univ a ha
  exact ⟨σ, hv, h, fun z => he z (Finset.mem_univ z)⟩

lemma port_contract (P V : Type) [Fintype P] [DecidableEq V] (v : P → V) (a h : P → ℤ)
    (σ : Equiv.Perm P) (hv : ∀ z, v (σ z) = v z) (ha : ∀ z, h (σ z) = h z + a z) :
    ∀ x, (∑ z ∈ Finset.univ.filter (fun z => v z = x), a z) = 0 := by
  intro x
  have e := Equiv.sum_comp σ (fun z => if v z = x then h z else 0)
  simp only [hv, ha, ← Finset.sum_filter, Finset.sum_add_distrib] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

lemma sum_ends {E V : Type} [Fintype E] [DecidableEq V] (s t : E → V) (a b : E → ℤ)
    (x : V) :
    (∑ z ∈ Finset.univ.filter (fun z => Sum.elim s t z = x), Sum.elim a b z) =
    (∑ e ∈ Finset.univ.filter (fun e => s e = x), a e) +
    (∑ e ∈ Finset.univ.filter (fun e => t e = x), b e) := by
  simp only [Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/- Each new vertex has exactly one old end and two cycle ends. Even the two
   ends of a loop use distinct ports. The connector labelled z runs from z
   to the predecessor of z. -/
lemma cubic_sum {E : Type} [Fintype E] [DecidableEq E]
    (σ : Equiv.Perm (E ⊕ E)) (s t : E → Bool) (f : E ⊕ (E ⊕ E) → ℤ)
    (z : E ⊕ E) :
    (∑ u ∈ Finset.univ.filter (fun u => Sum.elim Sum.inl id u = z),
        sgn (Sum.elim s (fun _ => true) u) * f u) +
    (∑ u ∈ Finset.univ.filter (fun u => Sum.elim Sum.inr σ.symm u = z),
        sgn (Sum.elim t (fun _ => false) u) * f u) =
    Sum.elim (fun e => sgn (s e) * f (.inl e)) (fun e => sgn (t e) * f (.inl e)) z +
        f (.inr z) - f (.inr (σ z)) := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have st : sgn true = 1 := by simp [sgn]
  have sf : sgn false = -1 := by simp [sgn]
  cases z <;> simp [Equiv.symm_apply_eq, st, sf] <;> ring

lemma shift_positive {P : Type} [Fintype P] (h : P → ℤ) :
    ∃ c : ℤ, ∀ z, h z + c ≠ 0 := by
  classical
  refine ⟨(∑ u, |h u|) + 1, ?_⟩
  intro z
  have hz : |h z| ≤ ∑ u, |h u| :=
    Finset.single_le_sum (f := fun u => |h u|) (fun u _ => abs_nonneg _) (Finset.mem_univ z)
  have := neg_le_abs (h z)
  omega

lemma finite_bound {P : Type} [Fintype P] (h : P → ℤ) : ∃ n : ℕ, ∀ z, |h z| < n := by
  classical
  refine ⟨(∑ u, |h u|).toNat + 1, ?_⟩
  intro z
  have hz : |h z| ≤ ∑ u, |h u| :=
    Finset.single_le_sum (f := fun u => |h u|) (fun u _ => abs_nonneg _) (Finset.mem_univ z)
  omega

/-- The 8-flow theorem of Echeverría and Henderschedt (arXiv:2612.06685),
   in the conventions of this problem. Their signs are globally reversed,
   which leaves conservation invariant. This is an input to the reduction. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (s t : E → Bool),
    (∃ (k : ℕ) (f : E → ℤ), IsNowhereZeroFlow src tgt s t k f) →
      ∃ f : E → ℤ, IsNowhereZeroFlow src tgt s t 8 f

/-- Recolour finite permutation cycles from 14 colours to 10, respecting
   paired differences. Each colour is a nonzero integer. Successive colours
   differ by 1 through 7 before recolouring, 1 through 5 afterwards.
   The differences of a matched pair must stay equal or stay opposite,
   respectively. This is the open step. -/
def H2 : Prop :=
  ∀ (E : Type) [Fintype E] (σ : Equiv.Perm (E ⊕ E)) (h : E ⊕ E → ℤ),
    let d := fun z => h (σ z) - h z
    (∀ z, h z ≠ 0 ∧ |h z| < 8 ∧ d z ≠ 0 ∧ |d z| < 8) →
    (∀ e : E, |d (.inl e)| = |d (.inr e)|) →
    ∃ g : E ⊕ E → ℤ,
      let r := fun z => g (σ z) - g z
      (∀ z, g z ≠ 0 ∧ |g z| < 6 ∧ r z ≠ 0 ∧ |r z| < 6) ∧
      ∀ e : E, (d (.inl e) = d (.inr e) ∧ r (.inl e) = r (.inr e)) ∨
        (d (.inl e) = -d (.inr e) ∧ r (.inl e) = -r (.inr e))

lemma sign_abs (s : Bool) (a : ℤ) : |sgn s * a| = |a| := by
  cases s <;> simp [sgn]

lemma restore_pair (s t : Bool) (a b c : ℤ) (ha : a ≠ 0)
    (h : (sgn s * a = sgn t * a ∧ b = c) ∨ (sgn s * a = -(sgn t * a) ∧ b = -c)) :
    sgn t * (sgn s * b) = c := by
  cases s <;> cases t <;> simp [sgn] at * <;> omega

/- Apply the 8-flow theorem to the expanded graph. Only the matching
   carries the input signs. The connector values are the initial colouring. -/
lemma cubic_eight (eight : H1) {E : Type} [Fintype E]
    (σ : Equiv.Perm (E ⊕ E)) (s t : E → Bool) (f : E → ℤ)
    (hf : ∀ e, f e ≠ 0) (h : E ⊕ E → ℤ)
    (he : ∀ z, h (σ z) = h z +
      Sum.elim (fun e => sgn (s e) * f e) (fun e => sgn (t e) * f e) z) :
    ∃ (a : E → ℤ) (b : E ⊕ E → ℤ),
      (∀ e, a e ≠ 0 ∧ |a e| < 8) ∧ (∀ z, b z ≠ 0 ∧ |b z| < 8) ∧
      ∀ z, b (σ z) - b z =
        Sum.elim (fun e => sgn (s e) * a e) (fun e => sgn (t e) * a e) z := by
  classical
  obtain ⟨c, hc⟩ := shift_positive h
  let F : E ⊕ (E ⊕ E) → ℤ := Sum.elim f (fun z => h z + c)
  obtain ⟨k, hk⟩ := finite_bound F
  have flow : IsNowhereZeroFlow (Sum.elim Sum.inl (@id (E ⊕ E)))
      (Sum.elim Sum.inr σ.symm) (Sum.elim s (fun _ => true)) (Sum.elim t (fun _ => false)) k F := by
    constructor
    · intro u
      refine ⟨?_, hk u⟩
      cases u with
      | inl e => exact hf e
      | inr z => exact hc z
    · intro z
      rw [cubic_sum]
      simp only [F, Sum.elim_inl, Sum.elim_inr, he z]
      ring
  obtain ⟨G, hG, cons⟩ := eight _ _ _ _ _ _ ⟨k, F, flow⟩
  refine ⟨fun e => G (.inl e), fun z => G (.inr z), ?_, ?_, ?_⟩
  · intro e
    simpa using hG (.inl e)
  · intro z
    simpa using hG (.inr z)
  · intro z
    have hz := cons z
    rw [cubic_sum] at hz
    exact sub_eq_iff_eq_add.mpr (sub_eq_zero.mp hz).symm

lemma recolour (colour : H2) {E : Type} [Fintype E]
    (σ : Equiv.Perm (E ⊕ E)) (s t : E → Bool)
    (a : E → ℤ) (h : E ⊕ E → ℤ)
    (ha : ∀ e, a e ≠ 0 ∧ |a e| < 8) (hh : ∀ z, h z ≠ 0 ∧ |h z| < 8)
    (hd : ∀ z, h (σ z) - h z =
      Sum.elim (fun e => sgn (s e) * a e) (fun e => sgn (t e) * a e) z) :
    ∃ (f : E → ℤ) (g : E ⊕ E → ℤ), (∀ e, f e ≠ 0 ∧ |f e| < 6) ∧
      ∀ z, g (σ z) = g z +
        Sum.elim (fun e => sgn (s e) * f e) (fun e => sgn (t e) * f e) z := by
  have jump : ∀ z, h (σ z) - h z ≠ 0 ∧ |h (σ z) - h z| < 8 := by
    intro z
    rw [hd]
    cases z with
    | inl e =>
      have hs : sgn (s e) ≠ 0 := by cases s e <;> simp [sgn]
      exact ⟨mul_ne_zero hs (ha e).1, (sign_abs _ _).trans_lt (ha e).2⟩
    | inr e =>
      have ht : sgn (t e) ≠ 0 := by cases t e <;> simp [sgn]
      exact ⟨mul_ne_zero ht (ha e).1, (sign_abs _ _).trans_lt (ha e).2⟩
  have pairs (e : E) : |h (σ (.inl e)) - h (.inl e)| = |h (σ (.inr e)) - h (.inr e)| := by
    simp only [hd, Sum.elim_inl, Sum.elim_inr, sign_abs]
  obtain ⟨g, hg, hp⟩ := colour E σ h (fun z => ⟨(hh z).1, (hh z).2, jump z⟩) pairs
  let r := fun z => g (σ z) - g z
  refine ⟨fun e => sgn (s e) * r (.inl e), g, ?_, ?_⟩
  · intro e
    have hs : sgn (s e) ≠ 0 := by cases s e <;> simp [sgn]
    exact ⟨mul_ne_zero hs (hg (.inl e)).2.2.1, (sign_abs _ _).trans_lt (hg (.inl e)).2.2.2⟩
  · intro z
    suffices ht : Sum.elim (fun e => sgn (s e) * (sgn (s e) * r (.inl e)))
        (fun e => sgn (t e) * (sgn (s e) * r (.inl e))) z = r z by
      rw [ht]
      dsimp [r]
      ring
    cases z with
    | inl e => simp only [Sum.elim_inl]; cases s e <;> simp [sgn]
    | inr e =>
      have hp' := hp e
      simp only [hd, Sum.elim_inl, Sum.elim_inr] at hp'
      exact restore_pair (s e) (t e) (a e) _ _ (ha e).1 hp'

theorem main : H1 → H2 → OMA.R_opg_bouchets_6_flow_conjecture_R1.H2 := by
  intro eight colour V E _ _ _ src tgt s t _ _ h
  obtain ⟨k, f, _, hf, hc⟩ := h
  let v := Sum.elim src tgt
  let a := Sum.elim (fun e => sgn (s e) * f e) (fun e => sgn (t e) * f e)
  have ha : ∀ x, (∑ z ∈ Finset.univ.filter (fun z => v z = x), a z) = 0 := by
    intro x
    exact (sum_ends src tgt _ _ x).trans (hc x)
  obtain ⟨σ, hv, h, he⟩ := port_cycle _ _ v a ha
  obtain ⟨b, c, hb, hcl, hd⟩ := cubic_eight eight σ s t f (fun e => (hf e).1) h he
  obtain ⟨φ, g, hφ, hg⟩ := recolour colour σ s t b c hb hcl hd
  refine ⟨φ, ?_, ?_⟩
  · simpa using hφ
  · intro x
    rw [← sum_ends src tgt]
    exact port_contract _ _ v _ g σ hv hg x

end OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R2

import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 states the same proposition as OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1,
-- solved in proofs/Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1.lean (LTS 2cf8b1c). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2cf8b1c710dbd07cddf0d262109b132401d4630a/proofs/Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1.lean (via LTS Wiki)

/-!
# Brooks theorem for intersection graphs of linear hypergraphs

Proves `Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1`: for every `3 ≤ n` and every
finite family `K` of subsets of `Fin n` whose intersection graph has maximum degree at most `n`
and clique number at most `n`, the intersection graph of `K` is properly `n`-colorable.

We establish Brooks theorem for arbitrary finite simple graphs on `Finset α` with `3 ≤ d`
via strong induction on `|S|`: disconnecting, splitting at a cut vertex, greedy peeling on
a vertex of degree `< d`, and Lovasz cherry peeling (`S \ {x, y}` connected) using
minimum-cardinality components of `H.erase w` in the non-3-connected case.
-/

namespace E19Brooks

open Finset
open scoped Classical

section Graph

variable {α : Type*} (adj : α → α → Prop)

/-- `ball adj Q v k` is the set of vertices in `Q` at distance at most `k` from `v` inside `Q`. -/
noncomputable def ball (Q : Finset α) (v : α) : ℕ → Finset α
  | 0 => if v ∈ Q then {v} else ∅
  | k + 1 => ball Q v k ∪ Q.filter (fun w => ∃ x ∈ ball Q v k, adj x w)

lemma ball_subset (Q : Finset α) (v : α) : ∀ k, ball adj Q v k ⊆ Q
  | 0 => by
      dsimp [ball]
      split_ifs with hv
      · exact Finset.singleton_subset_iff.mpr hv
      · exact Finset.empty_subset _
  | k + 1 => Finset.union_subset (ball_subset Q v k) (Finset.filter_subset _ _)

lemma ball_mono (Q : Finset α) (v : α) (k : ℕ) : ball adj Q v k ⊆ ball adj Q v (k + 1) :=
  Finset.subset_union_left

lemma ball_mono_le (Q : Finset α) (v : α) {j k : ℕ} (h : j ≤ k) :
    ball adj Q v j ⊆ ball adj Q v k := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (ball_mono adj Q v _)

lemma mem_ball_zero {Q : Finset α} {v : α} (hv : v ∈ Q) : v ∈ ball adj Q v 0 := by
  simp [ball, hv]

lemma mem_ball_of_mem {Q : Finset α} {v : α} (hv : v ∈ Q) (k : ℕ) : v ∈ ball adj Q v k :=
  ball_mono_le adj Q v (Nat.zero_le k) (mem_ball_zero adj hv)

lemma ball_subset_of_subset {Q₁ Q₂ : Finset α} (hsub : Q₁ ⊆ Q₂) (v : α) :
    ∀ k, ball adj Q₁ v k ⊆ ball adj Q₂ v k
  | 0 => by
      dsimp [ball]
      split_ifs with h1 h2
      · exact Finset.Subset.rfl
      · exact (h2 (hsub h1)).elim
      · exact Finset.empty_subset _
      · exact Finset.Subset.rfl
  | k + 1 => by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ (ball_subset_of_subset hsub v k h)
      · obtain ⟨hw1, x, hx, hxw⟩ := Finset.mem_filter.mp h
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hsub hw1, x, ball_subset_of_subset hsub v k hx, hxw⟩)

lemma ball_eq_of_stabilize {Q : Finset α} {v : α} {k : ℕ}
    (hst : ball adj Q v (k + 1) = ball adj Q v k) :
    ∀ m, k ≤ m → ball adj Q v m = ball adj Q v k := by
  intro m hm
  induction hm with
  | refl => rfl
  | @step m' _ ih =>
      show ball adj Q v m' ∪ Q.filter (fun w => ∃ x ∈ ball adj Q v m', adj x w) = ball adj Q v k
      rw [ih]
      exact hst

lemma ball_stabilizes (Q : Finset α) (v : α) :
    ball adj Q v (Q.card + 1) = ball adj Q v Q.card := by
  by_contra hne
  have hlt : ∀ j ≤ Q.card, (ball adj Q v j).card < (ball adj Q v (j + 1)).card := by
    intro j hj
    have hsub := ball_mono adj Q v j
    by_contra hnot
    have heq : ball adj Q v (j + 1) = ball adj Q v j :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have h1 := ball_eq_of_stabilize adj heq (Q.card + 1) (by omega)
    have h2 := ball_eq_of_stabilize adj heq Q.card (by omega)
    exact hne (h1.trans h2.symm)
  have hgrow : ∀ j ≤ Q.card + 1, j ≤ (ball adj Q v j).card := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
        have h1 := ih (by omega)
        have h2 := hlt j (by omega)
        omega
  have hbig := hgrow (Q.card + 1) le_rfl
  have hle := Finset.card_le_card (ball_subset adj Q v (Q.card + 1))
  omega

/-- Connected component of `v` in `Q`. -/
noncomputable def comp (Q : Finset α) (v : α) : Finset α := ball adj Q v Q.card

lemma comp_subset (Q : Finset α) (v : α) : comp adj Q v ⊆ Q :=
  ball_subset adj Q v Q.card

lemma mem_comp_self {Q : Finset α} {v : α} (hv : v ∈ Q) : v ∈ comp adj Q v :=
  mem_ball_of_mem adj hv Q.card

lemma comp_closed {Q : Finset α} {v a b : α} (ha : a ∈ comp adj Q v) (hb : b ∈ Q)
    (hab : adj a b) : b ∈ comp adj Q v := by
  rw [comp, ← ball_stabilizes adj Q v]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, a, ha, hab⟩)

lemma ball_subset_comp (Q : Finset α) (v : α) (k : ℕ) : ball adj Q v k ⊆ comp adj Q v := by
  by_cases h : k ≤ Q.card
  · exact ball_mono_le adj Q v h
  · rw [comp, ← ball_eq_of_stabilize adj (ball_stabilizes adj Q v) k (by omega)]

lemma ball_subset_of_closed {Q C : Finset α} {v : α} (hv : v ∈ C)
    (hcl : ∀ a ∈ C, ∀ b ∈ Q, adj a b → b ∈ C) : ∀ k, ball adj Q v k ⊆ C
  | 0 => by
      intro w hw
      dsimp [ball] at hw
      split_ifs at hw with hvQ
      · rw [Finset.mem_singleton.mp hw]; exact hv
      · exact False.elim (Finset.notMem_empty w hw)
  | k + 1 => by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · exact ball_subset_of_closed hv hcl k h
      · obtain ⟨hwQ, x, hx, hxw⟩ := Finset.mem_filter.mp h
        exact hcl x (ball_subset_of_closed hv hcl k hx) w hwQ hxw

lemma comp_subset_of_closed {Q C : Finset α} {v : α} (hv : v ∈ C)
    (hcl : ∀ a ∈ C, ∀ b ∈ Q, adj a b → b ∈ C) : comp adj Q v ⊆ C :=
  ball_subset_of_closed adj hv hcl Q.card

lemma comp_symm (hsym : ∀ x y, adj x y → adj y x) {Q : Finset α} {u v : α}
    (hv : v ∈ comp adj Q u) : u ∈ comp adj Q v := by
  have huQ : u ∈ Q := by
    by_contra hnu
    have : ∀ k, ball adj Q u k = ∅ := by
      intro k
      induction k with
      | zero => simp [ball, hnu]
      | succ k ih =>
          show ball adj Q u k ∪ Q.filter (fun w => ∃ x ∈ ball adj Q u k, adj x w) = ∅
          simp [ih]
    have h := this Q.card
    rw [comp, h] at hv
    exact Finset.notMem_empty v hv
  have haux : ∀ k, ∀ w ∈ ball adj Q u k, u ∈ comp adj Q w := by
    intro k
    induction k with
    | zero =>
        intro w hw
        have hw' : w = u := by
          dsimp [ball] at hw
          rw [if_pos huQ] at hw
          exact Finset.mem_singleton.mp hw
        subst hw'
        exact mem_comp_self adj huQ
    | succ k ih =>
        intro w hw
        rcases Finset.mem_union.mp hw with h | h
        · exact ih w h
        · obtain ⟨hwQ, x, hx, hxw⟩ := Finset.mem_filter.mp h
          have hx_in : x ∈ comp adj Q w := comp_closed adj (mem_comp_self adj hwQ)
            (ball_subset adj Q u k hx) (hsym x w hxw)
          have hsub : comp adj Q x ⊆ comp adj Q w :=
            comp_subset_of_closed adj hx_in (fun a ha b hb hab => comp_closed adj ha hb hab)
          exact hsub (ih x hx)
  exact haux Q.card v hv

lemma comp_eq_of_mem (hsym : ∀ x y, adj x y → adj y x) {Q : Finset α} {u v : α}
    (hv : v ∈ comp adj Q u) : comp adj Q v = comp adj Q u := by
  apply Finset.Subset.antisymm
  · exact comp_subset_of_closed adj hv (fun a ha b hb hab => comp_closed adj ha hb hab)
  · exact comp_subset_of_closed adj (comp_symm adj hsym hv)
      (fun a ha b hb hab => comp_closed adj ha hb hab)

/-- `IsConn adj Q` means `Q` is connected (any two vertices are in the same component). -/
def IsConn (Q : Finset α) : Prop :=
  ∀ u ∈ Q, comp adj Q u = Q

lemma isConn_of_comp_eq (hsym : ∀ x y, adj x y → adj y x) {Q : Finset α} {v : α}
    (h : comp adj Q v = Q) : IsConn adj Q := by
  intro u hu
  rw [← h] at hu
  rw [comp_eq_of_mem adj hsym hu, h]

lemma comp_isConn (hsym : ∀ x y, adj x y → adj y x) (Q : Finset α) (v : α) :
    IsConn adj (comp adj Q v) := by
  intro u hu
  apply Finset.Subset.antisymm (comp_subset adj _ u)
  have hcu : comp adj Q u = comp adj Q v := comp_eq_of_mem adj hsym hu
  have hsub : comp adj Q u ⊆ comp adj (comp adj Q v) u := by
    apply comp_subset_of_closed adj (mem_comp_self adj hu)
    intro a ha b hb hab
    have hbC : b ∈ comp adj Q v := comp_closed adj (comp_subset adj _ u ha) hb hab
    exact comp_closed adj ha hbC hab
  rwa [hcu] at hsub

lemma ball_erase_eq_of_not_mem {Q : Finset α} {v u : α} :
    ∀ k, u ∉ ball adj Q v k → ball adj (Q.erase u) v k = ball adj Q v k
  | 0, hnu => by
      dsimp [ball] at hnu ⊢
      by_cases h2 : v ∈ Q
      · have hvne : v ≠ u := fun heq => hnu (by rw [if_pos h2, heq]; exact Finset.mem_singleton_self _)
        have h1 : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨hvne, h2⟩
        simp [h1, h2]
      · have h1 : v ∉ Q.erase u := fun h => h2 (Finset.mem_of_mem_erase h)
        simp [h1, h2]
  | k + 1, hnu => by
      have hnu_k : u ∉ ball adj Q v k := fun h => hnu (ball_mono adj Q v k h)
      have ih := ball_erase_eq_of_not_mem k hnu_k
      show ball adj (Q.erase u) v k ∪
          (Q.erase u).filter (fun w => ∃ x ∈ ball adj (Q.erase u) v k, adj x w) =
        ball adj Q v k ∪ Q.filter (fun w => ∃ x ∈ ball adj Q v k, adj x w)
      rw [ih]
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (h | ⟨⟨_, hwQ⟩, hex⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hwQ, hex⟩
      · rintro (h | ⟨hwQ, hex⟩)
        · exact Or.inl h
        · have hwne : w ≠ u := fun heq => by
            subst heq
            exact hnu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwQ, hex⟩))
          exact Or.inr ⟨⟨hwne, hwQ⟩, hex⟩

/-- Proper `d`-coloring of `T`. -/
def IsProper (d : ℕ) (T : Finset α) (c : α → Fin d) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, adj u v → c u ≠ c v

/-- Greedy peeling lemma: if `Q ⊆ T` is connected with root `v₀ ∈ Q`, every `u ∈ Q.erase v₀`
has degree `≤ d` in `T`, and `c` is a proper `d`-coloring of `T \ Q`, then `c` extends
(agreeing on `T \ Q`) to a proper `d`-coloring of `T.erase v₀`. -/
lemma greedy_peel (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {d : ℕ} {T : Finset α} :
    ∀ (k : ℕ) (Q : Finset α) (v₀ : α) (c : α → Fin d),
      Q.card = k → Q ⊆ T → v₀ ∈ Q → IsConn adj Q →
      (∀ u ∈ Q.erase v₀, (T.filter (adj u)).card ≤ d) →
      IsProper adj d (T \ Q) c →
      ∃ c' : α → Fin d, (∀ w ∈ T \ Q, c' w = c w) ∧ IsProper adj d (T.erase v₀) c' := by
  intro k
  induction k with
  | zero =>
      intro Q v₀ _ hcard _ hv₀ _ _ _
      exact False.elim (by have := Finset.card_pos.mpr ⟨v₀, hv₀⟩; omega)
  | succ k ih =>
      intro Q v₀ c hcard hQT hv₀ hconn hdeg hprop
      by_cases hsing : Q = {v₀}
      · refine ⟨c, fun _ _ => rfl, ?_⟩
        have heq : T.erase v₀ = T \ Q := by
          rw [hsing]
          ext w
          simp [and_comm]
        rw [heq]
        exact hprop
      · -- Find least m >= 1 with ball adj Q v₀ m = Q
        have hex : ∃ m, ball adj Q v₀ m = Q := ⟨Q.card, hconn v₀ hv₀⟩
        let m := Nat.find hex
        have hm : ball adj Q v₀ m = Q := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          rw [hm0'] at hm
          dsimp [ball] at hm
          rw [if_pos hv₀] at hm
          exact hsing hm.symm
        have hprev_ne : ball adj Q v₀ (m - 1) ≠ Q := Nat.find_min hex (by omega)
        have hprev_sub : ball adj Q v₀ (m - 1) ⊆ Q := ball_subset adj Q v₀ (m - 1)
        have hdiff_ne : (Q \ ball adj Q v₀ (m - 1)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hprev_ne (Finset.Subset.antisymm hprev_sub hempty)
        obtain ⟨u, hu_diff⟩ := hdiff_ne
        obtain ⟨huQ, hu_not_prev⟩ := Finset.mem_sdiff.mp hu_diff
        have hune : u ≠ v₀ := fun heq =>
          hu_not_prev (heq ▸ mem_ball_of_mem adj hv₀ (m - 1))
        -- u has a neighbor x in ball adj Q v₀ (m - 1) ⊆ Q.erase u
        have hu_in_m : u ∈ ball adj Q v₀ ((m - 1) + 1) := by
          have : (m - 1) + 1 = m := by omega
          rw [this, hm]
          exact huQ
        have hxu : ∃ x ∈ ball adj Q v₀ (m - 1), adj x u := by
          rcases Finset.mem_union.mp hu_in_m with h | h
          · exact (hu_not_prev h).elim
          · exact (Finset.mem_filter.mp h).2
        obtain ⟨x, hx_prev, hxu_adj⟩ := hxu
        have hxQ : x ∈ Q := hprev_sub hx_prev
        have hxT : x ∈ T := hQT hxQ
        -- Neighbors of u in T \ Q have card < d since x ∈ (T.filter (adj u)) \ (T \ Q)
        have hnbr_sub : ((T \ Q).filter (adj u)) ⊆ (T.filter (adj u)).erase x := by
          intro w hw
          obtain ⟨hwTQ, huw⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwT, hw_notQ⟩ := Finset.mem_sdiff.mp hwTQ
          refine Finset.mem_erase.mpr ⟨fun heq => hw_notQ (heq ▸ hxQ),
            Finset.mem_filter.mpr ⟨hwT, huw⟩⟩
        have hx_mem : x ∈ T.filter (adj u) := Finset.mem_filter.mpr ⟨hxT, hsym x u hxu_adj⟩
        have hdu : (T.filter (adj u)).card ≤ d := hdeg u (Finset.mem_erase.mpr ⟨hune, huQ⟩)
        have hcard_lt : (((T \ Q).filter (adj u)).image c).card < d := by
          have h1 := Finset.card_image_le (f := c) (s := (T \ Q).filter (adj u))
          have h2 := Finset.card_le_card hnbr_sub
          have h3 := Finset.card_erase_of_mem hx_mem
          have h4 := Finset.card_pos.mpr ⟨x, hx_mem⟩
          omega
        -- Pick a free color col : Fin d not used on neighbors of u in T \ Q
        have hcol_ex : ∃ col : Fin d, col ∉ ((T \ Q).filter (adj u)).image c := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin d)) ⊆ ((T \ Q).filter (adj u)).image c :=
            fun col _ => hall col
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        obtain ⟨col, hcol_free⟩ := hcol_ex
        let c₁ := Function.update c u col
        -- Verify c₁ is proper on T \ (Q.erase u)
        have hdiff_eq : T \ (Q.erase u) = insert u (T \ Q) := by
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hwu : w = u
          · subst hwu; simp [hQT huQ]
          · simp [hwu]
        have hprop₁ : IsProper adj d (T \ Q.erase u) c₁ := by
          rw [hdiff_eq]
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hau | ha' <;>
            rcases Finset.mem_insert.mp hb with hbu | hb'
          · rw [hau, hbu] at hab; exact (hirr u hab).elim
          · rw [hau] at hab ⊢
            have hne : b ≠ u := fun h => (Finset.mem_sdiff.mp hb').2 (h ▸ huQ)
            simp only [c₁, Function.update_self, Function.update_of_ne hne]
            intro heq
            exact hcol_free (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb', hab⟩, heq.symm⟩)
          · rw [hbu] at hab ⊢
            have hne : a ≠ u := fun h => (Finset.mem_sdiff.mp ha').2 (h ▸ huQ)
            simp only [c₁, Function.update_self, Function.update_of_ne hne]
            intro heq
            exact hcol_free (Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨ha', hsym a u hab⟩, heq⟩)
          · have hna : a ≠ u := fun h => (Finset.mem_sdiff.mp ha').2 (h ▸ huQ)
            have hnb : b ≠ u := fun h => (Finset.mem_sdiff.mp hb').2 (h ▸ huQ)
            simp only [c₁, Function.update_of_ne hna, Function.update_of_ne hnb]
            exact hprop a ha' b hb' hab
        -- Verify Q.erase u is still connected
        have hball_prev : ball adj (Q.erase u) v₀ (m - 1) = ball adj Q v₀ (m - 1) :=
          ball_erase_eq_of_not_mem adj (m - 1) hu_not_prev
        have hball_m : ball adj (Q.erase u) v₀ m = Q.erase u := by
          apply Finset.Subset.antisymm (ball_subset adj (Q.erase u) v₀ m)
          intro w hw
          have hm_eq : m = (m - 1) + 1 := by omega
          rw [hm_eq]
          have hwQ : w ∈ Q := Finset.mem_of_mem_erase hw
          have hw_in : w ∈ ball adj Q v₀ ((m - 1) + 1) := by rw [← hm_eq, hm]; exact hwQ
          rcases Finset.mem_union.mp hw_in with h | h
          · exact Finset.mem_union_left _ (hball_prev.symm ▸ h)
          · obtain ⟨_, y, hy, hyw⟩ := Finset.mem_filter.mp h
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hw, y, hball_prev.symm ▸ hy, hyw⟩)
        have hconn₁ : IsConn adj (Q.erase u) := by
          apply isConn_of_comp_eq adj hsym (v := v₀)
          apply Finset.Subset.antisymm (comp_subset adj _ v₀)
          exact hball_m.symm.subset.trans (ball_subset_comp adj (Q.erase u) v₀ m)
        have hcard₁ : (Q.erase u).card = k := by
          rw [Finset.card_erase_of_mem huQ, hcard]; omega
        obtain ⟨c', hagree', hprop'⟩ := ih (Q.erase u) v₀ c₁ hcard₁
          ((Finset.erase_subset u Q).trans hQT)
          (Finset.mem_erase.mpr ⟨hune.symm, hv₀⟩) hconn₁
          (fun w hw => hdeg w (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hw).1, Finset.mem_of_mem_erase (Finset.mem_erase.mp hw).2⟩))
          hprop₁
        refine ⟨c', ?_, hprop'⟩
        intro w hw
        have hwne : w ≠ u := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ huQ)
        have hw' : w ∈ T \ Q.erase u := by
          rw [hdiff_eq]; exact Finset.mem_insert_of_mem hw
        rw [hagree' w hw']
        simp [c₁, Function.update_of_ne hwne]

/-- Extend a proper coloring of `T.erase v₀` to `T` when fewer than `d` colors appear on `N_T(v₀)`. -/
lemma extend_at_root (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {d : ℕ} {T : Finset α} {v₀ : α} {c : α → Fin d}
    (hprop : IsProper adj d (T.erase v₀) c)
    (hlt : ((T.filter (adj v₀)).image c).card < d) :
    ∃ c' : α → Fin d, IsProper adj d T c' := by
  have hcol_ex : ∃ col : Fin d, col ∉ (T.filter (adj v₀)).image c := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (s := (Finset.univ : Finset (Fin d)))
      (t := (T.filter (adj v₀)).image c) (fun col _ => hall col)
    simp at hle
    omega
  obtain ⟨col, hcol⟩ := hcol_ex
  refine ⟨Function.update c v₀ col, ?_⟩
  intro a ha b hb hab
  by_cases hau : a = v₀ <;> by_cases hbu : b = v₀
  · rw [hau, hbu] at hab; exact (hirr v₀ hab).elim
  · subst hau
    simp only [Function.update_self, Function.update_of_ne hbu]
    intro heq
    exact hcol (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, heq.symm⟩)
  · subst hbu
    simp only [Function.update_self, Function.update_of_ne hau]
    intro heq
    exact hcol (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hsym a b hab⟩, heq⟩)
  · simp only [Function.update_of_ne hau, Function.update_of_ne hbu]
    exact hprop a (Finset.mem_erase.mpr ⟨hau, ha⟩) b (Finset.mem_erase.mpr ⟨hbu, hb⟩) hab

/-- Use A: connected graph with a vertex of degree `< d` is `d`-colorable. -/
lemma color_of_lt_deg (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {d : ℕ} {S : Finset α} (hconn : IsConn adj S)
    (hdeg : ∀ u ∈ S, (S.filter (adj u)).card ≤ d)
    {v₀ : α} (hv₀ : v₀ ∈ S) (hlt : (S.filter (adj v₀)).card < d) :
    ∃ c : α → Fin d, IsProper adj d S c := by
  have hd : 0 < d := by omega
  let c0 : α → Fin d := fun _ => ⟨0, hd⟩
  obtain ⟨c', _, hprop'⟩ := greedy_peel adj hsym hirr S.card S v₀ c0 rfl Finset.Subset.rfl
    hv₀ hconn (fun u hu => hdeg u (Finset.mem_of_mem_erase hu))
    (by simp [IsProper])
  refine extend_at_root adj hsym hirr hprop' ?_
  have hle := Finset.card_image_le (f := c') (s := S.filter (adj v₀))
  omega

/-- Use B: cherry `(v₀, x, y)` with `S \ {x, y}` connected gives a `d`-coloring. -/
lemma color_of_cherry (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {d : ℕ} (hd : 0 < d) {S : Finset α}
    (hdeg : ∀ u ∈ S, (S.filter (adj u)).card ≤ d)
    {v₀ x y : α} (hv₀ : v₀ ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hvx : adj v₀ x) (hvy : adj v₀ y) (hnxy : ¬ adj x y)
    (hconn : IsConn adj ((S.erase x).erase y)) :
    ∃ c : α → Fin d, IsProper adj d S c := by
  let Q := (S.erase x).erase y
  have hxv : x ≠ v₀ := fun h => hirr v₀ (h ▸ hvx)
  have hyv : y ≠ v₀ := fun h => hirr v₀ (h ▸ hvy)
  have hv₀Q : v₀ ∈ Q := Finset.mem_erase.mpr ⟨hyv.symm, Finset.mem_erase.mpr ⟨hxv.symm, hv₀⟩⟩
  have hQS : Q ⊆ S := (Finset.erase_subset y _).trans (Finset.erase_subset x S)
  have hSQ : S \ Q = {x, y} := by
    ext w
    simp only [Q, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases hwx : w = x
    · subst hwx; simp [hx]
    · by_cases hwy : w = y
      · subst hwy; simp [hy]
      · simp [hwx, hwy]
  let c0 : α → Fin d := fun _ => ⟨0, hd⟩
  have hprop0 : IsProper adj d (S \ Q) c0 := by
    rw [hSQ]
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hax | ha' <;>
      rcases Finset.mem_insert.mp hb with hbx | hb'
    · rw [hax, hbx] at hab; exact (hirr x hab).elim
    · rw [hax, Finset.mem_singleton.mp hb'] at hab; exact (hnxy hab).elim
    · rw [Finset.mem_singleton.mp ha', hbx] at hab; exact (hnxy (hsym y x hab)).elim
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact (hirr y hab).elim
  obtain ⟨c', hagree, hprop'⟩ := greedy_peel adj hsym hirr Q.card Q v₀ c0 rfl hQS hv₀Q hconn
    (fun u hu => hdeg u (hQS (Finset.mem_of_mem_erase hu))) hprop0
  have hcx : c' x = ⟨0, hd⟩ := hagree x (by rw [hSQ]; simp)
  have hcy : c' y = ⟨0, hd⟩ := hagree y (by rw [hSQ]; simp)
  have hNx : x ∈ S.filter (adj v₀) := Finset.mem_filter.mpr ⟨hx, hvx⟩
  have hNy : y ∈ S.filter (adj v₀) := Finset.mem_filter.mpr ⟨hy, hvy⟩
  have himg_eq : (S.filter (adj v₀)).image c' = ((S.filter (adj v₀)).erase y).image c' := by
    apply Finset.Subset.antisymm
    · intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      by_cases hwy : w = y
      · subst hwy
        exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxy, hNx⟩, hcx.trans hcy.symm⟩
      · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwy, hw⟩, rfl⟩
    · exact Finset.image_subset_image (Finset.erase_subset y _)
  refine extend_at_root adj hsym hirr hprop' ?_
  rw [himg_eq]
  have h1 := Finset.card_image_le (f := c') (s := (S.filter (adj v₀)).erase y)
  have h2 := Finset.card_erase_of_mem hNy
  have h3 := Finset.card_pos.mpr ⟨y, hNy⟩
  have h4 := hdeg v₀ hv₀
  omega

/-- Minimal-component helper: if `(w, B)` minimizes `B.card` among proper components of `H.erase w`
contained in a subset `A ⊆ H`, then `(insert w B).erase x` is connected for every `x ∈ B`. -/
lemma minimal_block_minus_vertex_conn (hsym : ∀ x y, adj x y → adj y x)
    {H A : Finset α} {w : α} {B : Finset α}
    (hwH : w ∈ H) (hBA : B ⊆ A) (hBH : B ⊆ H.erase w) (hBne : B.Nonempty)
    (hBclosed : ∀ a ∈ B, ∀ b ∈ H, adj a b → b ∈ insert w B)
    (hmin : ∀ w' ∈ H, ∀ B' ⊆ A, B' ⊆ H.erase w' → B'.Nonempty → B' ≠ H.erase w' →
      (∀ a ∈ B', ∀ b ∈ H, adj a b → b ∈ insert w' B') → B.card ≤ B'.card)
    {x : α} (hxB : x ∈ B) :
    IsConn adj ((insert w B).erase x) := by
  have hxw : x ≠ w := (Finset.mem_erase.mp (hBH hxB)).1
  have hxH : x ∈ H := Finset.mem_of_mem_erase (hBH hxB)
  have hw_in : w ∈ (insert w B).erase x :=
    Finset.mem_erase.mpr ⟨hxw.symm, Finset.mem_insert_self w B⟩
  apply isConn_of_comp_eq adj hsym (v := w)
  apply Finset.Subset.antisymm (comp_subset adj _ w)
  intro z hz
  by_contra hz_not
  let B' := comp adj ((insert w B).erase x) z
  have hzB' : z ∈ B' := mem_comp_self adj hz
  have hw_not_B' : w ∉ B' := fun hwB' => hz_not (comp_symm adj hsym hwB')
  have hB'sub_Bx : B' ⊆ B.erase x := by
    intro u hu
    have hu1 := comp_subset adj _ z hu
    obtain ⟨hux, hu_ins⟩ := Finset.mem_erase.mp hu1
    rcases Finset.mem_insert.mp hu_ins with rfl | huB
    · exact (hw_not_B' hu).elim
    · exact Finset.mem_erase.mpr ⟨hux, huB⟩
  have hB'A : B' ⊆ A := hB'sub_Bx.trans ((Finset.erase_subset x B).trans hBA)
  have hB'H : B' ⊆ H.erase x := fun u hu =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hB'sub_Bx hu)).1,
      Finset.mem_of_mem_erase (hBH (Finset.mem_of_mem_erase (hB'sub_Bx hu)))⟩
  have hB'ne_all : B' ≠ H.erase x := fun heq =>
    hw_not_B' (heq ▸ Finset.mem_erase.mpr ⟨hxw.symm, hwH⟩)
  have hB'closed : ∀ a ∈ B', ∀ b ∈ H, adj a b → b ∈ insert x B' := by
    intro a ha b hb hab
    by_cases hbx : b = x
    · exact hbx ▸ Finset.mem_insert_self x B'
    · have haB : a ∈ B := Finset.mem_of_mem_erase (hB'sub_Bx ha)
      have hb_ins : b ∈ insert w B := hBclosed a haB b hb hab
      have hb_mem : b ∈ (insert w B).erase x := Finset.mem_erase.mpr ⟨hbx, hb_ins⟩
      exact Finset.mem_insert_of_mem (comp_closed adj ha hb_mem hab)
  have hle := hmin x hxH B' hB'A hB'H ⟨z, hzB'⟩ hB'ne_all hB'closed
  have hlt : B'.card < B.card := by
    have h1 := Finset.card_le_card hB'sub_Bx
    have h2 := Finset.card_erase_of_mem hxB
    have h3 := Finset.card_pos.mpr hBne
    omega
  omega

/-- Existence of a minimum-cardinality closed proper nonempty subset (component) inside `A`. -/
lemma exists_min_component
    {H A : Finset α}
    (hex : ∃ w ∈ H, ∃ B, B ⊆ A ∧ B ⊆ H.erase w ∧ B.Nonempty ∧ B ≠ H.erase w ∧
      ∀ a ∈ B, ∀ b ∈ H, adj a b → b ∈ insert w B) :
    ∃ w ∈ H, ∃ B, B ⊆ A ∧ B ⊆ H.erase w ∧ B.Nonempty ∧ B ≠ H.erase w ∧
      (∀ a ∈ B, ∀ b ∈ H, adj a b → b ∈ insert w B) ∧
      (∀ w' ∈ H, ∀ B' ⊆ A, B' ⊆ H.erase w' → B'.Nonempty → B' ≠ H.erase w' →
        (∀ a ∈ B', ∀ b ∈ H, adj a b → b ∈ insert w' B') → B.card ≤ B'.card) := by
  let P : ℕ → Prop := fun m => ∃ w ∈ H, ∃ B, B.card = m ∧ B ⊆ A ∧ B ⊆ H.erase w ∧
    B.Nonempty ∧ B ≠ H.erase w ∧ ∀ a ∈ B, ∀ b ∈ H, adj a b → b ∈ insert w B
  have hP : ∃ m, P m := by
    obtain ⟨w, hw, B, hBA, hBH, hne, hneq, hcl⟩ := hex
    exact ⟨B.card, w, hw, B, rfl, hBA, hBH, hne, hneq, hcl⟩
  obtain ⟨w, hw, B, hcard, hBA, hBH, hne, hneq, hcl⟩ := Nat.find_spec hP
  refine ⟨w, hw, B, hBA, hBH, hne, hneq, hcl, ?_⟩
  intro w' hw' B' hB'A hB'H hB'ne hB'neq hB'cl
  rw [hcard]
  exact Nat.find_min' hP ⟨w', hw', B', rfl, hB'A, hB'H, hB'ne, hB'neq, hB'cl⟩

/-- In a connected graph `H`, every nonempty subset `B ⊂ H` has an edge to `H \ B`. -/
lemma exists_edge_out {H B : Finset α}
    (hconn : IsConn adj H) (hBH : B ⊆ H) (hBne : B.Nonempty) (hBneq : B ≠ H) :
    ∃ a ∈ B, ∃ b ∈ H \ B, adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨a₀, ha₀⟩ := hBne
  have hsub : comp adj H a₀ ⊆ B := by
    apply comp_subset_of_closed adj ha₀
    intro a ha b hb hab
    by_contra hbB
    exact hno a ha b (Finset.mem_sdiff.mpr ⟨hb, hbB⟩) hab
  rw [hconn a₀ (hBH ha₀)] at hsub
  exact hBneq (Finset.Subset.antisymm hBH hsub)

/-- Brooks' Theorem for arbitrary finite simple graphs on `Finset α` with `3 ≤ d`. -/
theorem brooks_finset (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {d : ℕ} (hd : 3 ≤ d) :
    ∀ (k : ℕ) (S : Finset α), S.card = k →
      (∀ u ∈ S, (S.filter (adj u)).card ≤ d) →
      (∀ C ⊆ S, (∀ u ∈ C, ∀ v ∈ C, u ≠ v → adj u v) → C.card ≤ d) →
      ∃ c : α → Fin d, IsProper adj d S c := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro S hcard hdeg hcliq
      -- Step 1: |S| <= d -> injective coloring
      by_cases hsmall : S.card ≤ d
      · let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
        let c : α → Fin d := fun v =>
          if hv : v ∈ S then Fin.castLE hsmall (e ⟨v, hv⟩) else ⟨0, by omega⟩
        refine ⟨c, ?_⟩
        intro u hu v hv huv heq
        simp only [c, dif_pos hu, dif_pos hv] at heq
        have hval : (e ⟨u, hu⟩).val = (e ⟨v, hv⟩).val := by
          simpa using congrArg Fin.val heq
        have hsub : (⟨u, hu⟩ : ↥S) = ⟨v, hv⟩ := e.injective (Fin.ext hval)
        have huv_eq : u = v := congrArg Subtype.val hsub
        rw [huv_eq] at huv
        exact hirr v huv
      · -- Now d < S.card (so S.card >= 4)
        have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
        -- Step 2: Disconnected -> color components separately
        by_cases hconn : IsConn adj S
        · -- Step 3: Not d-regular -> Use A
          by_cases hreg : ∀ u ∈ S, (S.filter (adj u)).card = d
          · -- Step 4: Has a cut vertex -> split on cut vertex
            by_cases h2conn : ∀ w ∈ S, IsConn adj (S.erase w)
            · -- Step 5: 2-connected, d-regular (d >= 3), |S| > d, omega <= d
              -- Case 5a: 3-connected
              by_cases h3conn : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsConn adj ((S.erase u).erase v)
              · -- Find two non-adjacent distinct vertices (since S is not a clique)
                have hnot_cliq : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ adj a b := by
                  by_contra hall
                  push Not at hall
                  have := hcliq S Finset.Subset.rfl hall
                  omega
                obtain ⟨a, haS, b, hbS, hab_ne, hnab⟩ := hnot_cliq
                -- b ∉ ball adj S a 1
                have hb_not1 : b ∉ ball adj S a 1 := by
                  intro hmem
                  rcases Finset.mem_union.mp hmem with h0 | h1
                  · dsimp [ball] at h0
                    rw [if_pos haS] at h0
                    exact hab_ne (Finset.mem_singleton.mp h0).symm
                  · obtain ⟨_, x, hx0, hxb⟩ := Finset.mem_filter.mp h1
                    dsimp [ball] at hx0
                    rw [if_pos haS] at hx0
                    rw [Finset.mem_singleton.mp hx0] at hxb
                    exact hnab hxb
                -- ball adj S a 1 ≠ S, and S is connected -> exists y ∈ ball adj S a 2 \ ball adj S a 1
                have hball1_ne : ball adj S a 1 ≠ S := fun heq => hb_not1 (by rw [heq]; exact hbS)
                have hball2_diff : (ball adj S a 2 \ ball adj S a 1).Nonempty := by
                  by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
                  have hst : ball adj S a 2 = ball adj S a 1 :=
                    Finset.Subset.antisymm hempty (ball_mono adj S a 1)
                  have heq_all : comp adj S a = ball adj S a 1 :=
                    ball_eq_of_stabilize adj hst S.card (by omega)
                  rw [hconn a haS] at heq_all
                  exact hball1_ne heq_all.symm
                obtain ⟨y, hy_diff⟩ := hball2_diff
                obtain ⟨hy2, hy_not1⟩ := Finset.mem_sdiff.mp hy_diff
                have hyS : y ∈ S := ball_subset adj S a 2 hy2
                have hv0_ex : ∃ v₀ ∈ ball adj S a 1, adj v₀ y := by
                  rcases Finset.mem_union.mp hy2 with h | h
                  · exact (hy_not1 h).elim
                  · exact (Finset.mem_filter.mp h).2
                obtain ⟨v₀, hv₀1, hv₀y⟩ := hv0_ex
                have hv₀S : v₀ ∈ S := ball_subset adj S a 1 hv₀1
                have hav₀ : adj a v₀ := by
                  rcases Finset.mem_union.mp hv₀1 with h0 | h1
                  · dsimp [ball] at h0
                    rw [if_pos haS] at h0
                    have hv₀a : v₀ = a := Finset.mem_singleton.mp h0
                    subst hv₀a
                    exact (hy_not1 (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hyS, v₀, mem_ball_zero adj haS, hv₀y⟩))).elim
                  · obtain ⟨_, x, hx0, hxv₀⟩ := Finset.mem_filter.mp h1
                    dsimp [ball] at hx0
                    rw [if_pos haS] at hx0
                    rwa [Finset.mem_singleton.mp hx0] at hxv₀
                have hay_ne : a ≠ y := fun h => hy_not1 (h ▸ mem_ball_of_mem adj haS 1)
                have hnay : ¬ adj a y := fun hay =>
                  hy_not1 (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hyS, a, mem_ball_zero adj haS, hay⟩))
                exact color_of_cherry adj hsym hirr (by omega) hdeg hv₀S haS hyS hay_ne
                  (hsym a v₀ hav₀) hv₀y hnay (h3conn a haS y hyS hay_ne)
              · -- Case 5b: Not 3-connected -> 2-vertex cut {v₀, w}
                push Not at h3conn
                obtain ⟨v₀, hv₀S, w₀, hw₀S, hv₀w₀, hdis⟩ := h3conn
                let H := S.erase v₀
                have hHconn : IsConn adj H := h2conn v₀ hv₀S
                have hw₀H : w₀ ∈ H := Finset.mem_erase.mpr ⟨hv₀w₀.symm, hw₀S⟩
                -- H.erase w₀ is disconnected, so it has a proper component
                have hex1 : ∃ w ∈ H, ∃ B, B ⊆ H ∧ B ⊆ H.erase w ∧ B.Nonempty ∧ B ≠ H.erase w ∧
                    ∀ a ∈ B, ∀ b ∈ H, adj a b → b ∈ insert w B := by
                  have hnot : ¬ IsConn adj (H.erase w₀) := hdis
                  unfold IsConn at hnot
                  push Not at hnot
                  obtain ⟨u₀, hu₀, hneq⟩ := hnot
                  refine ⟨w₀, hw₀H, comp adj (H.erase w₀) u₀,
                    (comp_subset adj _ u₀).trans (Finset.erase_subset w₀ H),
                    comp_subset adj _ u₀, ⟨u₀, mem_comp_self adj hu₀⟩, hneq, ?_⟩
                  intro a ha b hb hab
                  by_cases hbw : b = w₀
                  · rw [hbw]; exact Finset.mem_insert_self w₀ _
                  · exact Finset.mem_insert_of_mem
                      (comp_closed adj ha (Finset.mem_erase.mpr ⟨hbw, hb⟩) hab)
                obtain ⟨w₁, hw₁H, B₁, _, hB₁H, hB₁ne, hB₁neq, hB₁cl, hB₁min⟩ :=
                  exists_min_component adj hex1
                let R := (H.erase w₁) \ B₁
                have hRne : R.Nonempty := by
                  by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
                  exact hB₁neq (Finset.Subset.antisymm hB₁H hempty)
                have hex2 : ∃ w ∈ H, ∃ B, B ⊆ R ∧ B ⊆ H.erase w ∧ B.Nonempty ∧ B ≠ H.erase w ∧
                    ∀ a ∈ B, ∀ b ∈ H, adj a b → b ∈ insert w B := by
                  obtain ⟨r₀, hr₀⟩ := hRne
                  have hr₀H : r₀ ∈ H.erase w₁ := (Finset.mem_sdiff.mp hr₀).1
                  let B₀ := comp adj (H.erase w₁) r₀
                  have hB₀subR : B₀ ⊆ R := by
                    intro u hu
                    refine Finset.mem_sdiff.mpr ⟨comp_subset adj _ r₀ hu, fun huB₁ => ?_⟩
                    have hsub : comp adj (H.erase w₁) u ⊆ B₁ := by
                      apply comp_subset_of_closed adj huB₁
                      intro a ha b hb hab
                      rcases Finset.mem_insert.mp (hB₁cl a ha b (Finset.mem_of_mem_erase hb) hab) with hbw | hbB₁
                      · exact ((Finset.mem_erase.mp hb).1 hbw).elim
                      · exact hbB₁
                    rw [comp_eq_of_mem adj hsym hu] at hsub
                    exact (Finset.mem_sdiff.mp hr₀).2 (hsub (mem_comp_self adj hr₀H))
                  have hB₀neq : B₀ ≠ H.erase w₁ := by
                    intro heq
                    obtain ⟨b₁, hb₁⟩ := hB₁ne
                    have hb₁R : b₁ ∈ R := hB₀subR (heq ▸ hB₁H hb₁)
                    exact (Finset.mem_sdiff.mp hb₁R).2 hb₁
                  refine ⟨w₁, hw₁H, B₀, hB₀subR, comp_subset adj _ r₀,
                    ⟨r₀, mem_comp_self adj hr₀H⟩, hB₀neq, ?_⟩
                  intro a ha b hb hab
                  by_cases hbw : b = w₁
                  · rw [hbw]; exact Finset.mem_insert_self w₁ _
                  · exact Finset.mem_insert_of_mem
                      (comp_closed adj ha (Finset.mem_erase.mpr ⟨hbw, hb⟩) hab)
                obtain ⟨w₂, hw₂H, B₂, hB₂R, hB₂H, hB₂ne, hB₂neq, hB₂cl, hB₂min⟩ :=
                  exists_min_component adj hex2
                -- Disjointness & non-adjacency between B₁ and B₂
                have hdisj12 : Disjoint B₁ B₂ := by
                  rw [Finset.disjoint_left]
                  intro u hu1 hu2
                  exact (Finset.mem_sdiff.mp (hB₂R hu2)).2 hu1
                have hw₁_not_B₂ : w₁ ∉ B₂ := fun h =>
                  (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB₂R h)).1).1 rfl
                have hw₂_not_B₁ : w₂ ∉ B₁ := by
                  intro hw₂B₁
                  have hB₂neqH : B₂ ≠ H := fun heq =>
                    (Finset.mem_erase.mp (hB₂H (heq ▸ hw₂H))).1 rfl
                  obtain ⟨a, haB₂, b, hb_sdiff, hab⟩ :=
                    exists_edge_out adj hHconn (hB₂H.trans (Finset.erase_subset w₂ H)) hB₂ne hB₂neqH
                  obtain ⟨hbH, hb_notB₂⟩ := Finset.mem_sdiff.mp hb_sdiff
                  have hbw₂ : b = w₂ := by
                    rcases Finset.mem_insert.mp (hB₂cl a haB₂ b hbH hab) with rfl | hb2
                    · rfl
                    · exact (hb_notB₂ hb2).elim
                  rw [hbw₂] at hab
                  have ha_in : a ∈ insert w₁ B₁ :=
                    hB₁cl w₂ hw₂B₁ a (Finset.mem_of_mem_erase (hB₂H haB₂)) (hsym a w₂ hab)
                  rcases Finset.mem_insert.mp ha_in with rfl | haB₁
                  · exact hw₁_not_B₂ haB₂
                  · exact Finset.disjoint_left.mp hdisj12 haB₁ haB₂
                have hno_edge12 : ∀ a ∈ B₁, ∀ b ∈ B₂, ¬ adj a b := by
                  intro a ha b hb hab
                  have hb_in : b ∈ insert w₁ B₁ :=
                    hB₁cl a ha b (Finset.mem_of_mem_erase (hB₂H hb)) hab
                  rcases Finset.mem_insert.mp hb_in with rfl | hbB₁
                  · exact hw₁_not_B₂ hb
                  · exact Finset.disjoint_left.mp hdisj12 hbB₁ hb
                -- Find x ∈ B₁ adjacent to v₀ (since S.erase w₁ is connected!)
                have hw₁S : w₁ ∈ S := Finset.mem_of_mem_erase hw₁H
                have hB₁_in_Sw1 : B₁ ⊆ S.erase w₁ := fun u hu =>
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hB₁H hu)).1,
                    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB₁H hu))⟩
                have hB₁_neq_Sw1 : B₁ ≠ S.erase w₁ := by
                  intro heq
                  have hv₀_in : v₀ ∈ B₁ := heq ▸ Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp hw₁H).1.symm, hv₀S⟩
                  exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hB₁H hv₀_in))).1 rfl
                obtain ⟨x, hxB₁, b₁, hb₁_sdiff, hxb₁⟩ :=
                  exists_edge_out adj (h2conn w₁ hw₁S) hB₁_in_Sw1 hB₁ne hB₁_neq_Sw1
                have hb₁_eq_v₀ : b₁ = v₀ := by
                  obtain ⟨hb₁Sw1, hb₁_notB₁⟩ := Finset.mem_sdiff.mp hb₁_sdiff
                  by_contra hne
                  have hb₁H : b₁ ∈ H := Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase hb₁Sw1⟩
                  rcases Finset.mem_insert.mp (hB₁cl x hxB₁ b₁ hb₁H hxb₁) with rfl | hb₁B₁
                  · exact (Finset.mem_erase.mp hb₁Sw1).1 rfl
                  · exact hb₁_notB₁ hb₁B₁
                have hv₀x : adj v₀ x := hb₁_eq_v₀ ▸ hsym x b₁ hxb₁
                -- Find y ∈ B₂ adjacent to v₀ (since S.erase w₂ is connected!)
                have hw₂S : w₂ ∈ S := Finset.mem_of_mem_erase hw₂H
                have hB₂_in_Sw2 : B₂ ⊆ S.erase w₂ := fun u hu =>
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hB₂H hu)).1,
                    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB₂H hu))⟩
                have hB₂_neq_Sw2 : B₂ ≠ S.erase w₂ := by
                  intro heq
                  have hv₀_in : v₀ ∈ B₂ := heq ▸ Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp hw₂H).1.symm, hv₀S⟩
                  exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hB₂H hv₀_in))).1 rfl
                obtain ⟨y, hyB₂, b₂, hb₂_sdiff, hyb₂⟩ :=
                  exists_edge_out adj (h2conn w₂ hw₂S) hB₂_in_Sw2 hB₂ne hB₂_neq_Sw2
                have hb₂_eq_v₀ : b₂ = v₀ := by
                  obtain ⟨hb₂Sw2, hb₂_notB₂⟩ := Finset.mem_sdiff.mp hb₂_sdiff
                  by_contra hne
                  have hb₂H : b₂ ∈ H := Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase hb₂Sw2⟩
                  rcases Finset.mem_insert.mp (hB₂cl y hyB₂ b₂ hb₂H hyb₂) with rfl | hb₂B₂
                  · exact (Finset.mem_erase.mp hb₂Sw2).1 rfl
                  · exact hb₂_notB₂ hb₂B₂
                have hv₀y : adj v₀ y := hb₂_eq_v₀ ▸ hsym y b₂ hyb₂
                -- Now prove M = H \ (B₁ ∪ B₂) is connected!
                let M := H \ (B₁ ∪ B₂)
                have hw₁M : w₁ ∈ M := Finset.mem_sdiff.mpr ⟨hw₁H, fun h => by
                  rcases Finset.mem_union.mp h with h1 | h2
                  · exact (Finset.mem_erase.mp (hB₁H h1)).1 rfl
                  · exact hw₁_not_B₂ h2⟩
                have hw₂M : w₂ ∈ M := Finset.mem_sdiff.mpr ⟨hw₂H, fun h => by
                  rcases Finset.mem_union.mp h with h1 | h2
                  · exact hw₂_not_B₁ h1
                  · exact (Finset.mem_erase.mp (hB₂H h2)).1 rfl⟩
                have hMconn : IsConn adj M := by
                  let C := comp adj M w₁
                  let Cext := C ∪ B₁ ∪ (if w₂ ∈ C then B₂ else ∅)
                  have hCext_cl : ∀ a ∈ Cext, ∀ b ∈ H, adj a b → b ∈ Cext := by
                    intro a ha b hb hab
                    rcases Finset.mem_union.mp ha with ha1 | ha2
                    · rcases Finset.mem_union.mp ha1 with haC | haB₁
                      · by_cases hb1 : b ∈ B₁
                        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb1)
                        · by_cases hb2 : b ∈ B₂
                          · have haM : a ∈ M := comp_subset adj M w₁ haC
                            have ha_notB₂ : a ∉ B₂ := fun h =>
                              (Finset.mem_sdiff.mp haM).2 (Finset.mem_union_right _ h)
                            have haw₂ : a = w₂ := by
                              rcases Finset.mem_insert.mp
                                (hB₂cl b hb2 a (Finset.mem_sdiff.mp haM).1 (hsym a b hab)) with rfl | ha'
                              · rfl
                              · exact (ha_notB₂ ha').elim
                            have hw₂C : w₂ ∈ C := haw₂ ▸ haC
                            exact Finset.mem_union_right _ (by rw [if_pos hw₂C]; exact hb2)
                          · have hbM : b ∈ M := Finset.mem_sdiff.mpr
                              ⟨hb, fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩
                            exact Finset.mem_union_left _ (Finset.mem_union_left _
                              (comp_closed adj haC hbM hab))
                      · rcases Finset.mem_insert.mp (hB₁cl a haB₁ b hb hab) with rfl | hbB₁
                        · exact Finset.mem_union_left _ (Finset.mem_union_left _
                            (mem_comp_self adj hw₁M))
                        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hbB₁)
                    · split_ifs at ha2 with hw₂C
                      · rcases Finset.mem_insert.mp (hB₂cl a ha2 b hb hab) with rfl | hbB₂
                        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hw₂C)
                        · exact Finset.mem_union_right _ (by rw [if_pos hw₂C]; exact hbB₂)
                      · exact (Finset.notMem_empty a ha2).elim
                  have hHsub : H ⊆ Cext := by
                    rw [← hHconn w₁ hw₁H]
                    exact comp_subset_of_closed adj
                      (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_comp_self adj hw₁M)))
                      hCext_cl
                  apply isConn_of_comp_eq adj hsym (v := w₁)
                  apply Finset.Subset.antisymm (comp_subset adj M w₁)
                  intro z hzM
                  have hzExt := hHsub (Finset.mem_sdiff.mp hzM).1
                  have hz_not12 := (Finset.mem_sdiff.mp hzM).2
                  rcases Finset.mem_union.mp hzExt with hz1 | hz2
                  · rcases Finset.mem_union.mp hz1 with hzC | hzB₁
                    · exact hzC
                    · exact (hz_not12 (Finset.mem_union_left _ hzB₁)).elim
                  · split_ifs at hz2 with hw₂C
                    · exact (hz_not12 (Finset.mem_union_right _ hz2)).elim
                    · exact (Finset.notMem_empty z hz2).elim
                -- Now prove S \ {x, y} is connected!
                have hB₁x_conn : IsConn adj ((insert w₁ B₁).erase x) :=
                  minimal_block_minus_vertex_conn adj hsym hw₁H
                    (hB₁H.trans (Finset.erase_subset w₁ H)) hB₁H hB₁ne hB₁cl hB₁min hxB₁
                have hB₂y_conn : IsConn adj ((insert w₂ B₂).erase y) :=
                  minimal_block_minus_vertex_conn adj hsym hw₂H hB₂R hB₂H hB₂ne hB₂cl hB₂min hyB₂
                let Q := (S.erase x).erase y
                have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB₁H hxB₁))
                have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB₂H hyB₂))
                have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj12 hxB₁ (h ▸ hyB₂)
                have hM_sub_Q : M ⊆ Q := by
                  intro u hu
                  obtain ⟨huH, hu_not12⟩ := Finset.mem_sdiff.mp hu
                  refine Finset.mem_erase.mpr ⟨fun h => hu_not12 (Finset.mem_union_right _ (h ▸ hyB₂)),
                    Finset.mem_erase.mpr ⟨fun h => hu_not12 (Finset.mem_union_left _ (h ▸ hxB₁)),
                      Finset.mem_of_mem_erase huH⟩⟩
                have hB₁x_sub_Q : (insert w₁ B₁).erase x ⊆ Q := by
                  intro u hu
                  obtain ⟨hux, hu_ins⟩ := Finset.mem_erase.mp hu
                  have huy : u ≠ y := by
                    intro h; subst h
                    rcases Finset.mem_insert.mp hu_ins with rfl | hy1
                    · exact hw₁_not_B₂ hyB₂
                    · exact Finset.disjoint_left.mp hdisj12 hy1 hyB₂
                  have huS : u ∈ S := by
                    rcases Finset.mem_insert.mp hu_ins with rfl | hu1
                    · exact hw₁S
                    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB₁H hu1))
                  exact Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, huS⟩⟩
                have hB₂y_sub_Q : (insert w₂ B₂).erase y ⊆ Q := by
                  intro u hu
                  obtain ⟨huy, hu_ins⟩ := Finset.mem_erase.mp hu
                  have hux : u ≠ x := by
                    intro h; subst h
                    rcases Finset.mem_insert.mp hu_ins with rfl | hx2
                    · exact hw₂_not_B₁ hxB₁
                    · exact Finset.disjoint_left.mp hdisj12 hxB₁ hx2
                  have huS : u ∈ S := by
                    rcases Finset.mem_insert.mp hu_ins with rfl | hu2
                    · exact hw₂S
                    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB₂H hu2))
                  exact Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, huS⟩⟩
                have hQconn : IsConn adj Q := by
                  apply isConn_of_comp_eq adj hsym (v := w₁)
                  apply Finset.Subset.antisymm (comp_subset adj Q w₁)
                  have hM_in : M ⊆ comp adj Q w₁ := by
                    rw [← hMconn w₁ hw₁M]
                    exact (ball_subset_of_subset adj hM_sub_Q w₁ M.card).trans
                      (ball_subset_comp adj Q w₁ M.card)
                  have hw₂_in : w₂ ∈ comp adj Q w₁ := hM_in hw₂M
                  have hB₁x_in : (insert w₁ B₁).erase x ⊆ comp adj Q w₁ := by
                    have h1 : comp adj ((insert w₁ B₁).erase x) w₁ = (insert w₁ B₁).erase x :=
                      hB₁x_conn w₁ (Finset.mem_erase.mpr
                        ⟨(Finset.mem_erase.mp (hB₁H hxB₁)).1.symm, Finset.mem_insert_self w₁ B₁⟩)
                    rw [← h1]
                    exact (ball_subset_of_subset adj hB₁x_sub_Q w₁ _).trans
                      (ball_subset_comp adj Q w₁ _)
                  have hB₂y_in : (insert w₂ B₂).erase y ⊆ comp adj Q w₁ := by
                    have h2 : comp adj ((insert w₂ B₂).erase y) w₂ = (insert w₂ B₂).erase y :=
                      hB₂y_conn w₂ (Finset.mem_erase.mpr
                        ⟨(Finset.mem_erase.mp (hB₂H hyB₂)).1.symm, Finset.mem_insert_self w₂ B₂⟩)
                    rw [← h2, ← comp_eq_of_mem adj hsym hw₂_in]
                    exact (ball_subset_of_subset adj hB₂y_sub_Q w₂ _).trans
                      (ball_subset_comp adj Q w₂ _)
                  -- Also v₀ has a third neighbor z₀ ∈ Q \ {v₀} since deg_S(v₀) = d >= 3
                  have hv₀_in_Q : v₀ ∈ Q := Finset.mem_erase.mpr
                    ⟨fun h => hirr v₀ (h ▸ hv₀y), Finset.mem_erase.mpr
                      ⟨fun h => hirr v₀ (h ▸ hv₀x), hv₀S⟩⟩
                  have hthird : (((S.filter (adj v₀)).erase x).erase y).Nonempty := by
                    apply Finset.card_pos.mp
                    have h1 := Finset.card_erase_le (s := (S.filter (adj v₀)).erase x) (a := y)
                    have h2 := Finset.card_erase_le (s := S.filter (adj v₀)) (a := x)
                    have h3 : (S.filter (adj v₀)).card = d := hreg v₀ hv₀S
                    have h4 : ((S.filter (adj v₀)).erase x).card ≥ d - 1 := by
                      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hxS, hv₀x⟩), h3]
                    have h5 : (((S.filter (adj v₀)).erase x).erase y).card ≥ d - 2 := by
                      rw [Finset.card_erase_of_mem
                        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_filter.mpr ⟨hyS, hv₀y⟩⟩)]
                      omega
                    omega
                  obtain ⟨z₀, hz₀⟩ := hthird
                  have hz₀y : z₀ ≠ y := (Finset.mem_erase.mp hz₀).1
                  have hz₀x : z₀ ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).1
                  have hz₀f := Finset.mem_filter.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).2
                  have hz₀H : z₀ ∈ H := Finset.mem_erase.mpr
                    ⟨fun h => hirr v₀ (h ▸ hz₀f.2), hz₀f.1⟩
                  have hH_in : ∀ u ∈ Q, u ≠ v₀ → u ∈ comp adj Q w₁ := by
                    intro u huQ huv₀
                    obtain ⟨huy, hu1⟩ := Finset.mem_erase.mp huQ
                    obtain ⟨hux, huS⟩ := Finset.mem_erase.mp hu1
                    have huH : u ∈ H := Finset.mem_erase.mpr ⟨huv₀, huS⟩
                    by_cases huB₁ : u ∈ B₁
                    · exact hB₁x_in (Finset.mem_erase.mpr ⟨hux, Finset.mem_insert_of_mem huB₁⟩)
                    · by_cases huB₂ : u ∈ B₂
                      · exact hB₂y_in (Finset.mem_erase.mpr ⟨huy, Finset.mem_insert_of_mem huB₂⟩)
                      · exact hM_in (Finset.mem_sdiff.mpr
                          ⟨huH, fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩)
                  have hz₀_comp : z₀ ∈ comp adj Q w₁ :=
                    hH_in z₀ (Finset.mem_erase.mpr ⟨hz₀y, Finset.mem_erase.mpr ⟨hz₀x, hz₀f.1⟩⟩)
                      (Finset.mem_erase.mp hz₀H).1
                  have hv₀_comp : v₀ ∈ comp adj Q w₁ :=
                    comp_closed adj hz₀_comp hv₀_in_Q (hsym v₀ z₀ hz₀f.2)
                  intro u huQ
                  by_cases huv₀ : u = v₀
                  · exact huv₀ ▸ hv₀_comp
                  · exact hH_in u huQ huv₀
                exact color_of_cherry adj hsym hirr (by omega) hdeg hv₀S hxS hyS hxy
                  hv₀x hv₀y (hno_edge12 x hxB₁ y hyB₂) hQconn
            · -- Step 4: Has a cut vertex w ∈ S
              push Not at h2conn
              obtain ⟨w, hwS, hdis⟩ := h2conn
              unfold IsConn at hdis
              push Not at hdis
              obtain ⟨u₀, hu₀, hC1_neq⟩ := hdis
              let C₁ := comp adj (S.erase w) u₀
              let C₂ := (S.erase w) \ C₁
              have hC1_sub : C₁ ⊆ S.erase w := comp_subset adj _ u₀
              have hC1_ne : C₁.Nonempty := ⟨u₀, mem_comp_self adj hu₀⟩
              have hC2_ne : C₂.Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
                exact hC1_neq (Finset.Subset.antisymm hC1_sub hempty)
              let S₁ := insert w C₁
              let S₂ := insert w C₂
              have hS1_sub : S₁ ⊆ S := Finset.insert_subset hwS (hC1_sub.trans (Finset.erase_subset w S))
              have hS2_sub : S₂ ⊆ S :=
                Finset.insert_subset hwS ((Finset.sdiff_subset).trans (Finset.erase_subset w S))
              have hS1_lt : S₁.card < k := by
                obtain ⟨v₂, hv₂⟩ := hC2_ne
                have hv₂S : v₂ ∈ S := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv₂).1
                have hv₂_not : v₂ ∉ S₁ := by
                  intro h
                  rcases Finset.mem_insert.mp h with rfl | hv₂C1
                  · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv₂).1).1 rfl
                  · exact (Finset.mem_sdiff.mp hv₂).2 hv₂C1
                have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hS1_sub, fun heq => hv₂_not (heq ▸ hv₂S)⟩)
                omega
              have hS2_lt : S₂.card < k := by
                obtain ⟨v₁, hv₁⟩ := hC1_ne
                have hv₁S : v₁ ∈ S := Finset.mem_of_mem_erase (hC1_sub hv₁)
                have hv₁_not : v₁ ∉ S₂ := by
                  intro h
                  rcases Finset.mem_insert.mp h with rfl | hv₁C2
                  · exact (Finset.mem_erase.mp (hC1_sub hv₁)).1 rfl
                  · exact (Finset.mem_sdiff.mp hv₁C2).2 hv₁
                have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hS2_sub, fun heq => hv₁_not (heq ▸ hv₁S)⟩)
                omega
              obtain ⟨c₁, hc₁⟩ := ih S₁.card hS1_lt S₁ rfl
                (fun u hu => (Finset.card_le_card (Finset.filter_subset_filter _ hS1_sub)).trans
                  (hdeg u (hS1_sub hu)))
                (fun C hC => hcliq C (hC.trans hS1_sub))
              obtain ⟨c₂, hc₂⟩ := ih S₂.card hS2_lt S₂ rfl
                (fun u hu => (Finset.card_le_card (Finset.filter_subset_filter _ hS2_sub)).trans
                  (hdeg u (hS2_sub hu)))
                (fun C hC => hcliq C (hC.trans hS2_sub))
              let σ := Equiv.swap (c₂ w) (c₁ w)
              let c₂' : α → Fin d := fun v => σ (c₂ v)
              have hc₂'w : c₂' w = c₁ w := by simp [c₂', σ]
              have hc₂' : IsProper adj d S₂ c₂' := fun u hu v hv huv heq =>
                hc₂ u hu v hv huv (σ.injective heq)
              refine ⟨fun v => if v ∈ S₁ then c₁ v else c₂' v, ?_⟩
              intro a ha b hb hab
              have hmem_S2 : ∀ v ∈ S, v ∉ S₁ → v ∈ C₂ := fun v hvS hv1 =>
                Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨fun h => hv1 (h ▸ Finset.mem_insert_self w C₁), hvS⟩,
                    fun h => hv1 (Finset.mem_insert_of_mem h)⟩
              by_cases ha1 : a ∈ S₁ <;> by_cases hb1 : b ∈ S₁
              · simp only [if_pos ha1, if_pos hb1]
                exact hc₁ a ha1 b hb1 hab
              · simp only [if_pos ha1, if_neg hb1]
                have hbC₂ : b ∈ C₂ := hmem_S2 b hb hb1
                rcases Finset.mem_insert.mp ha1 with rfl | haC₁
                · rw [← hc₂'w]
                  exact hc₂' a (Finset.mem_insert_self a C₂) b (Finset.mem_insert_of_mem hbC₂) hab
                · exact ((Finset.mem_sdiff.mp hbC₂).2
                    (comp_closed adj haC₁ (Finset.mem_sdiff.mp hbC₂).1 hab)).elim
              · simp only [if_neg ha1, if_pos hb1]
                have haC₂ : a ∈ C₂ := hmem_S2 a ha ha1
                rcases Finset.mem_insert.mp hb1 with rfl | hbC₁
                · rw [← hc₂'w]
                  exact hc₂' a (Finset.mem_insert_of_mem haC₂) b (Finset.mem_insert_self b C₂) hab
                · exact ((Finset.mem_sdiff.mp haC₂).2
                    (comp_closed adj hbC₁ (Finset.mem_sdiff.mp haC₂).1 (hsym a b hab))).elim
              · simp only [if_neg ha1, if_neg hb1]
                exact hc₂' a (Finset.mem_insert_of_mem (hmem_S2 a ha ha1))
                  b (Finset.mem_insert_of_mem (hmem_S2 b hb hb1)) hab
          · -- Step 3: Not d-regular -> exists v₀ with deg < d -> Use A
            push Not at hreg
            obtain ⟨v₀, hv₀, hne⟩ := hreg
            have hle := hdeg v₀ hv₀
            exact color_of_lt_deg adj hsym hirr hconn hdeg hv₀ (by omega)
        · -- Step 2: Disconnected -> split into C and S \ C
          unfold IsConn at hconn
          push Not at hconn
          obtain ⟨a, haS, hC_neq⟩ := hconn
          let C := comp adj S a
          let D := S \ C
          have hCS : C ⊆ S := comp_subset adj S a
          have hCne : C.Nonempty := ⟨a, mem_comp_self adj haS⟩
          have hDne : D.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact hC_neq (Finset.Subset.antisymm hCS hempty)
          have hClt : C.card < k := by
            have h1 := Finset.card_sdiff_add_card_eq_card hCS
            have h2 : 0 < (S \ C).card := Finset.card_pos.mpr hDne
            omega
          have hDlt : D.card < k := by
            have h1 := Finset.card_sdiff_add_card_eq_card hCS
            have h2 := Finset.card_pos.mpr hCne
            have h3 : D.card = (S \ C).card := rfl
            omega
          obtain ⟨c₁, hc₁⟩ := ih C.card hClt C rfl
            (fun u hu => (Finset.card_le_card (Finset.filter_subset_filter _ hCS)).trans
              (hdeg u (hCS hu)))
            (fun K hK => hcliq K (hK.trans hCS))
          obtain ⟨c₂, hc₂⟩ := ih D.card hDlt D rfl
            (fun u hu => (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
              (hdeg u (Finset.sdiff_subset hu)))
            (fun K hK => hcliq K (hK.trans Finset.sdiff_subset))
          refine ⟨fun v => if v ∈ C then c₁ v else c₂ v, ?_⟩
          intro u hu v hv huv
          by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
          · simp only [if_pos huC, if_pos hvC]; exact hc₁ u huC v hvC huv
          · exact (hvC (comp_closed adj huC hv huv)).elim
          · exact (huC (comp_closed adj hvC hu (hsym u v huv))).elim
          · simp only [if_neg huC, if_neg hvC]
            exact hc₂ u (Finset.mem_sdiff.mpr ⟨hu, huC⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩) huv

end Graph

theorem brooks_hypergraph :
    ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
      3 ≤ n →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ K, ((K.erase A).filter fun B => (A ∩ B).Nonempty).card ≤ n) →
      (∀ C ⊆ K, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) → C.card ≤ n) →
      ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  intro n K hn _ hdeg hcliq
  let adj : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun A B => A ≠ B ∧ (A ∩ B).Nonempty
  have hsym : ∀ A B, adj A B → adj B A := fun A B ⟨hne, hi⟩ =>
    ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hirr : ∀ A, ¬ adj A A := fun A ⟨hne, _⟩ => hne rfl
  have hdeg' : ∀ A ∈ K, (K.filter (adj A)).card ≤ n := by
    intro A hA
    have heq : K.filter (adj A) = (K.erase A).filter (fun B => (A ∩ B).Nonempty) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase, adj]
      tauto
    rw [heq]
    exact hdeg A hA
  have hcliq' : ∀ C ⊆ K, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → adj A B) → C.card ≤ n :=
    fun C hC hc => hcliq C hC (fun A hA B hB hne => (hc A hA B hB hne).2)
  obtain ⟨c, hc⟩ := brooks_finset adj hsym hirr hn K.card K rfl
    (by intro A hA; convert hdeg' A hA using 2; ext B; simp) hcliq'
  exact ⟨fun A => c A.val, fun A B hne hi =>
    hc A.val A.property B.val B.property ⟨fun h => hne (Subtype.ext h), hi⟩⟩

end E19Brooks

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 :=
  E19Brooks.brooks_hypergraph

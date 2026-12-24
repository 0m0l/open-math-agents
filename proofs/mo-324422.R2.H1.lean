import OMAReductions.R_mo_324422_R2
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace OMA_mo_324422_R2_H1

open SimpleGraph Finset

section Vizing

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Δ : ℕ}

private abbrev Col (Δ : ℕ) := Fin (Δ + 1)

private def Valid (G : SimpleGraph V) (c : Sym2 V → Option (Col Δ)) : Prop :=
  (∀ e, (c e).isSome → e ∈ G.edgeSet) ∧
  (∀ u v w col, c s(u, v) = some col → c s(u, w) = some col → v = w)

private def Free (c : Sym2 V → Option (Col Δ)) (u : V) (a : Col Δ) : Prop :=
  ∀ w, c s(u, w) ≠ some a

private lemma valid_none : Valid G (fun _ => (none : Option (Col Δ))) :=
  ⟨by intro _ h; simp at h, by intro _ _ _ _ h; simp at h⟩

private lemma valid_adj_of_some {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u v : V} {a : Col Δ} (h : c s(u, v) = some a) : G.Adj u v := by
  have hmem : s(u, v) ∈ G.edgeSet := hc.1 _ (by rw [h]; rfl)
  simpa [SimpleGraph.mem_edgeSet] using hmem

private lemma valid_ne_of_some {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u v : V} {a : Col Δ} (h : c s(u, v) = some a) : u ≠ v :=
  (valid_adj_of_some hc h).ne

private lemma exists_free (hreg : G.IsRegularOfDegree Δ) {c : Sym2 V → Option (Col Δ)}
    (hc : Valid G c) (u : V) : ∃ a : Col Δ, Free c u a := by
  classical
  let used : Finset (Col Δ) :=
    (G.neighborFinset u).biUnion (fun w => (c s(u, w)).toFinset)
  have hcard_le : used.card ≤ (G.neighborFinset u).card := by
    calc used.card
        ≤ ∑ w ∈ G.neighborFinset u, ((c s(u, w)).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset u, 1 := by
          apply Finset.sum_le_sum
          intro w _
          cases c s(u, w) <;> simp
      _ = (G.neighborFinset u).card := by simp
  have hlt : used.card < (Finset.univ : Finset (Col Δ)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hdeg : (G.neighborFinset u).card = Δ := hreg u
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun w hw => ?_⟩
  apply ha
  rw [Finset.mem_biUnion]
  refine ⟨w, ?_, ?_⟩
  · rw [SimpleGraph.mem_neighborFinset]
    exact valid_adj_of_some hc hw
  · simp [hw]

private def swapCol (a b : Col Δ) : Option (Col Δ) → Option (Col Δ)
  | some x => if x = a then some b else if x = b then some a else some x
  | none => none

private lemma swapCol_isSome (a b : Col Δ) (o : Option (Col Δ)) :
    (swapCol a b o).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some x => simp only [swapCol]; split_ifs <;> rfl

private lemma swapCol_inj (a b : Col Δ) : Function.Injective (swapCol a b) := by
  intro o1 o2 h
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some y => simp only [swapCol] at h; split_ifs at h <;> simp at h
  | some x =>
    cases o2 with
    | none => simp only [swapCol] at h; split_ifs at h <;> simp at h
    | some y =>
      simp only [swapCol] at h
      split_ifs at h <;> simp_all

private lemma swapCol_of_ne (a b : Col Δ) {x : Col Δ} (hxa : x ≠ a) (hxb : x ≠ b) :
    swapCol a b (some x) = some x := by
  simp [swapCol, hxa, hxb]

private def kempeGraph {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    (a b : Col Δ) : SimpleGraph V where
  Adj x y := c s(x, y) = some a ∨ c s(x, y) = some b
  symm := ⟨fun _ _ h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h
    · exact valid_ne_of_some hc h rfl
    · exact valid_ne_of_some hc h rfl⟩

private noncomputable def kempeSwap {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    (u : V) (a b : Col Δ) : Sym2 V → Option (Col Δ) := fun e =>
  letI := Classical.propDecidable (∃ y ∈ e, (kempeGraph hc a b).Reachable u y)
  if ∃ y ∈ e, (kempeGraph hc a b).Reachable u y then swapCol a b (c e) else c e

private lemma kempeSwap_eq_of_mem {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u x y : V} {a b : Col Δ} (hx : (kempeGraph hc a b).Reachable u x) :
    kempeSwap hc u a b s(x, y) = swapCol a b (c s(x, y)) := by
  unfold kempeSwap
  rw [if_pos ⟨x, Sym2.mem_mk_left x y, hx⟩]

private lemma kempeSwap_eq_of_not_mem {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u x y : V} {a b : Col Δ} (hx : ¬ (kempeGraph hc a b).Reachable u x) :
    kempeSwap hc u a b s(x, y) = c s(x, y) := by
  unfold kempeSwap
  by_cases h : ∃ z ∈ s(x, y), (kempeGraph hc a b).Reachable u z
  · rw [if_pos h]
    obtain ⟨z, hz, hrz⟩ := h
    have hy : (kempeGraph hc a b).Reachable u y := by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact False.elim (hx hrz)
      · exact hrz
    cases hxy : c s(x, y) with
    | none => rfl
    | some col =>
      have hca : col ≠ a := by
        intro rfl
        exact hx (hy.trans (SimpleGraph.Adj.reachable (Or.inl (by simpa [Sym2.eq_swap] using hxy))))
      have hcb : col ≠ b := by
        intro rfl
        exact hx (hy.trans (SimpleGraph.Adj.reachable (Or.inr (by simpa [Sym2.eq_swap] using hxy))))
      exact swapCol_of_ne a b hca hcb
  · rw [if_neg h]

private lemma kempeSwap_isSome {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    (u : V) (a b : Col Δ) (e : Sym2 V) :
    (kempeSwap hc u a b e).isSome = (c e).isSome := by
  unfold kempeSwap
  split_ifs
  · exact swapCol_isSome a b (c e)
  · rfl

private lemma kempeSwap_valid {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    (u : V) (a b : Col Δ) : Valid G (kempeSwap hc u a b) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rw [kempeSwap_isSome] at he
    exact hc.1 e he
  · intro x v w col hv hw
    by_cases hx : (kempeGraph hc a b).Reachable u x
    · rw [kempeSwap_eq_of_mem hc hx] at hv hw
      have heq : c s(x, v) = c s(x, w) := swapCol_inj a b (hv.trans hw.symm)
      cases hcv : c s(x, v) with
      | none => simp [swapCol, hcv] at hv
      | some col' => exact hc.2 x v w col' hcv (heq.symm.trans hcv)
    · rw [kempeSwap_eq_of_not_mem hc hx] at hv hw
      exact hc.2 x v w col hv hw

private lemma kempeSwap_free_of_mem {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u x : V} {a b : Col Δ} (hab : a ≠ b) (hx : (kempeGraph hc a b).Reachable u x)
    (hfree : Free c x a) : Free (kempeSwap hc u a b) x b := by
  intro w hw
  rw [kempeSwap_eq_of_mem hc hx] at hw
  cases hcw : c s(x, w) with
  | none => simp [swapCol, hcw] at hw
  | some col =>
    rw [hcw] at hw
    simp only [swapCol] at hw
    split_ifs at hw with h1 h2
    · subst h1; exact hfree w hcw
    · exact hab (Option.some.inj hw)
    · exact h2 (Option.some.inj hw)

private lemma kempeSwap_free_of_mem_symm {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u x : V} {a b : Col Δ} (hab : a ≠ b) (hx : (kempeGraph hc a b).Reachable u x)
    (hfree : Free c x b) : Free (kempeSwap hc u a b) x a := by
  intro w hw
  rw [kempeSwap_eq_of_mem hc hx] at hw
  cases hcw : c s(x, w) with
  | none => simp [swapCol, hcw] at hw
  | some col =>
    rw [hcw] at hw
    simp only [swapCol] at hw
    split_ifs at hw with h1 h2
    · exact hab.symm (Option.some.inj hw)
    · subst h2; exact hfree w hcw
    · exact h1 (Option.some.inj hw)

private lemma kempeSwap_free_of_not_mem {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u x : V} {a b : Col Δ} (hx : ¬ (kempeGraph hc a b).Reachable u x)
    {d : Col Δ} (hfree : Free c x d) : Free (kempeSwap hc u a b) x d := by
  intro w hw
  rw [kempeSwap_eq_of_not_mem hc hx] at hw
  exact hfree w hw

private lemma kempeSwap_free_other {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u x : V} {a b d : Col Δ} (hda : d ≠ a) (hdb : d ≠ b)
    (hfree : Free c x d) : Free (kempeSwap hc u a b) x d := by
  intro w hw
  by_cases hx : (kempeGraph hc a b).Reachable u x
  · rw [kempeSwap_eq_of_mem hc hx] at hw
    cases hcw : c s(x, w) with
    | none => simp [swapCol, hcw] at hw
    | some col =>
      rw [hcw] at hw
      simp only [swapCol] at hw
      split_ifs at hw with h1 h2
      · exact hdb (Option.some.inj hw).symm
      · exact hda (Option.some.inj hw).symm
      · exact hfree w (hcw.trans hw)
  · rw [kempeSwap_eq_of_not_mem hc hx] at hw
    exact hfree w hw

private lemma kempeSwap_eq_other {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u : V} {a b d : Col Δ} (hda : d ≠ a) (hdb : d ≠ b) {e : Sym2 V}
    (he : c e = some d) : kempeSwap hc u a b e = some d := by
  dsimp only [kempeSwap]
  split_ifs
  · rw [he]; exact swapCol_of_ne a b hda hdb
  · exact he

private lemma kempe_paths_aux {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {a b : Col Δ} (hab : a ≠ b) :
    ∀ {w y₁ : V} (q₁ : (kempeGraph hc a b).Walk w y₁),
      q₁.IsPath →
      ∀ {x y₂ : V} (q₂ : (kempeGraph hc a b).Walk w y₂),
        q₂.IsPath →
        x ∉ q₁.support → x ∉ q₂.support →
        ∀ {col : Col Δ}, (col = a ∨ col = b) → c s(w, x) = some col →
        y₁ = y₂ ∨
        (∃ z₁ z₂, c s(y₁, z₁) = some a ∧ c s(y₁, z₂) = some b) ∨
        (∃ z₁ z₂, c s(y₂, z₁) = some a ∧ c s(y₂, z₂) = some b) := by
  intro w y₁ q₁
  induction q₁ with
  | @nil w =>
    intro _ x y₂ q₂ _ _ hx₂ col hcol hwx
    cases q₂ with
    | nil => exact Or.inl rfl
    | @cons _ w₂ _ h₂ q₂' =>
      have hw₂x : w₂ ≠ x := by
        intro rfl
        exact hx₂ (by simp)
      have hother : c s(w, w₂) ≠ some col := fun h => hw₂x (hc.2 w w₂ x col h hwx)
      rcases hcol with rfl | rfl
      · rcases h₂ with h2a | h2b
        · exact False.elim (hother h2a)
        · exact Or.inr (Or.inl ⟨x, w₂, hwx, h2b⟩)
      · rcases h₂ with h2a | h2b
        · exact Or.inr (Or.inl ⟨w₂, x, h2a, hwx⟩)
        · exact False.elim (hother h2b)
  | @cons w w₁ y₁ h₁ q₁' ih =>
    intro hp₁ x y₂ q₂ hp₂ hx₁ hx₂ col hcol hwx
    have hw₁x : w₁ ≠ x := by
      intro rfl
      exact hx₁ (by simp)
    have hother₁ : c s(w, w₁) ≠ some col := fun h => hw₁x (hc.2 w w₁ x col h hwx)
    cases q₂ with
    | nil =>
      rcases hcol with rfl | rfl
      · rcases h₁ with h1a | h1b
        · exact False.elim (hother₁ h1a)
        · exact Or.inr (Or.inr ⟨x, w₁, hwx, h1b⟩)
      · rcases h₁ with h1a | h1b
        · exact Or.inr (Or.inr ⟨w₁, x, h1a, hwx⟩)
        · exact False.elim (hother₁ h1b)
    | @cons _ w₂ _ h₂ q₂' =>
      have hw₂x : w₂ ≠ x := by
        intro rfl
        exact hx₂ (by simp)
      have hother₂ : c s(w, w₂) ≠ some col := fun h => hw₂x (hc.2 w w₂ x col h hwx)
      have hsame : ∃ col', (col' = a ∨ col' = b) ∧ c s(w, w₁) = some col' ∧ c s(w, w₂) = some col' := by
        rcases hcol with rfl | rfl
        · rcases h₁ with h1a | h1b
          · exact False.elim (hother₁ h1a)
          · rcases h₂ with h2a | h2b
            · exact False.elim (hother₂ h2a)
            · exact ⟨b, Or.inr rfl, h1b, h2b⟩
        · rcases h₁ with h1a | h1b
          · rcases h₂ with h2a | h2b
            · exact ⟨a, Or.inl rfl, h1a, h2a⟩
            · exact False.elim (hother₂ h2b)
          · exact False.elim (hother₁ h1b)
      obtain ⟨col', hcol', hcw₁, hcw₂⟩ := hsame
      have hw12 : w₁ = w₂ := hc.2 w w₁ w₂ col' hcw₁ hcw₂
      subst hw12
      have hp₁' : q₁'.IsPath := (SimpleGraph.Walk.cons_isPath_iff h₁ q₁').mp hp₁ |>.1
      have hw_not_q₁' : w ∉ q₁'.support := (SimpleGraph.Walk.cons_isPath_iff h₁ q₁').mp hp₁ |>.2
      have hp₂' : q₂'.IsPath := (SimpleGraph.Walk.cons_isPath_iff h₂ q₂').mp hp₂ |>.1
      have hw_not_q₂' : w ∉ q₂'.support := (SimpleGraph.Walk.cons_isPath_iff h₂ q₂').mp hp₂ |>.2
      exact ih hp₁' q₂' hp₂' hw_not_q₁' hw_not_q₂' hcol' (by simpa [Sym2.eq_swap] using hcw₁)

private lemma kempe_not_both_reachable {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u y₁ y₂ : V} {a b : Col Δ} (hab : a ≠ b)
    (hy₁u : y₁ ≠ u) (hy₂u : y₂ ≠ u) (hy12 : y₁ ≠ y₂)
    (hfu : Free c u a) (hf₁ : Free c y₁ b) (hf₂ : Free c y₂ b) :
    ¬ ((kempeGraph hc a b).Reachable u y₁ ∧ (kempeGraph hc a b).Reachable u y₂) := by
  rintro ⟨hr₁, hr₂⟩
  obtain ⟨p₁⟩ := hr₁
  obtain ⟨p₂⟩ := hr₂
  let q₁ := p₁.toPath
  let q₂ := p₂.toPath
  have hq₁ : q₁.1.IsPath := q₁.2
  have hq₂ : q₂.1.IsPath := q₂.2
  cases h1 : q₁.1 with
  | nil => exact hy₁u rfl
  | cons e₁ r₁ =>
    rename_i w₁
    cases h2 : q₂.1 with
    | nil => exact hy₂u rfl
    | cons e₂ r₂ =>
      rename_i w₂
      rw [h1] at hq₁
      rw [h2] at hq₂
      have he₁ : c s(u, w₁) = some b := by
        rcases e₁ with ha | hb
        · exact False.elim (hfu w₁ ha)
        · exact hb
      have he₂ : c s(u, w₂) = some b := by
        rcases e₂ with ha | hb
        · exact False.elim (hfu w₂ ha)
        · exact hb
      have hw12 : w₁ = w₂ := hc.2 u w₁ w₂ b he₁ he₂
      subst hw12
      have hr₁p : r₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff e₁ r₁).mp hq₁ |>.1
      have hu₁ : u ∉ r₁.support := (SimpleGraph.Walk.cons_isPath_iff e₁ r₁).mp hq₁ |>.2
      have hr₂p : r₂.IsPath := (SimpleGraph.Walk.cons_isPath_iff e₂ r₂).mp hq₂ |>.1
      have hu₂ : u ∉ r₂.support := (SimpleGraph.Walk.cons_isPath_iff e₂ r₂).mp hq₂ |>.2
      have hres := kempe_paths_aux hc hab r₁ hr₁p r₂ hr₂p hu₁ hu₂ (Or.inr rfl)
        (by simpa [Sym2.eq_swap] using he₁)
      rcases hres with heq | ⟨_, z₂, _, hz₂⟩ | ⟨_, z₂, _, hz₂⟩
      · exact hy12 heq
      · exact hf₁ z₂ hz₂
      · exact hf₂ z₂ hz₂

-- Fan definitions and shift operation
private def IsFan (G : SimpleGraph V) (c : Sym2 V → Option (Col Δ)) (u : V) (F : List V) : Prop :=
  F ≠ [] ∧ F.Nodup ∧ (∀ v ∈ F, G.Adj u v) ∧
  (∀ h0 : 0 < F.length, c s(u, F[0]'h0) = none) ∧
  (∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ a : Col Δ, c s(u, F[i + 1]'hi) = some a ∧ Free c (F[i]'(Nat.lt_of_succ_lt hi)) a)

private def setEdge (c : Sym2 V → Option (Col Δ)) (e : Sym2 V) (val : Option (Col Δ)) :
    Sym2 V → Option (Col Δ) := fun x => if x = e then val else c x

private abbrev coloredFinset (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Option (Col Δ)) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (c e).isSome)

private lemma setEdge_valid_of_free {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u v : V} {a : Col Δ} (hadj : G.Adj u v) (hfu : Free c u a) (hfv : Free c v a) :
    Valid G (setEdge c s(u, v) (some a)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    unfold setEdge at he
    split_ifs at he with h
    · subst h; simpa [SimpleGraph.mem_edgeSet] using hadj
    · exact hc.1 e he
  · intro x y z col hy hz
    unfold setEdge at hy hz
    by_cases hxy : s(x, y) = s(u, v)
    · rw [if_pos hxy] at hy
      have hcol : a = col := Option.some.inj hy
      subst hcol
      by_cases hxz : s(x, z) = s(u, v)
      · rw [Sym2.eq_iff] at hxy hxz
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2.symm
        · exact False.elim (hadj.ne h1)
        · exact False.elim (hadj.ne h1.symm)
        · exact h2.symm
      · rw [if_neg hxz] at hz
        rw [Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (hfu z hz)
        · exact False.elim (hfv z hz)
    · rw [if_neg hxy] at hy
      by_cases hxz : s(x, z) = s(u, v)
      · rw [if_pos hxz] at hz
        have hcol : a = col := Option.some.inj hz
        subst hcol
        rw [Sym2.eq_iff] at hxz
        rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (hfu y hy)
        · exact False.elim (hfv y hy)
      · rw [if_neg hxz] at hz
        exact hc.2 x y z col hy hz

private lemma setEdge_card_succ {c : Sym2 V → Option (Col Δ)}
    {u v : V} {a : Col Δ} (hadj : G.Adj u v) (hnone : c s(u, v) = none) :
    (coloredFinset G (setEdge c s(u, v) (some a))).card = (coloredFinset G c).card + 1 := by
  have heq : coloredFinset G (setEdge c s(u, v) (some a)) = insert s(u, v) (coloredFinset G c) := by
    ext e
    simp only [coloredFinset, Finset.mem_insert, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    by_cases h : e = s(u, v)
    · subst h
      have hm : s(u, v) ∈ G.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hadj
      simp [setEdge, hm]
    · simp [setEdge, h]
  rw [heq, Finset.card_insert_of_notMem]
  simp [coloredFinset, hnone]

-- Rotate one step at the front of a fan: uncolor s(u, v1) and move its color to s(u, v0).
private def shiftStep (c : Sym2 V → Option (Col Δ)) (u v0 v1 : V) : Sym2 V → Option (Col Δ) :=
  setEdge (setEdge c s(u, v1) none) s(u, v0) (c s(u, v1))

private lemma shiftStep_valid {c : Sym2 V → Option (Col Δ)} (hc : Valid G c)
    {u v0 v1 : V} {a : Col Δ} (hv01 : v0 ≠ v1) (hadj0 : G.Adj u v0)
    (h1 : c s(u, v1) = some a) (hf0 : Free c v0 a) :
    Valid G (shiftStep c u v0 v1) := by
  have h1valid : Valid G (setEdge c s(u, v1) none) := by
    refine ⟨?_, ?_⟩
    · intro e he
      unfold setEdge at he
      split_ifs at he with h
      · simp at he
      · exact hc.1 e he
    · intro x y z col hy hz
      unfold setEdge at hy hz
      by_cases hxy : s(x, y) = s(u, v1)
      · rw [if_pos hxy] at hy; cases hy
      · rw [if_neg hxy] at hy
        by_cases hxz : s(x, z) = s(u, v1)
        · rw [if_pos hxz] at hz; cases hz
        · rw [if_neg hxz] at hz
          exact hc.2 x y z col hy hz
  have hfu : Free (setEdge c s(u, v1) none) u a := by
    intro w hw
    unfold setEdge at hw
    by_cases h : s(u, w) = s(u, v1)
    · rw [if_pos h] at hw; cases hw
    · rw [if_neg h] at hw
      have hweq : w = v1 := hc.2 u w v1 a hw h1
      subst hweq
      exact h rfl
  have hfv0 : Free (setEdge c s(u, v1) none) v0 a := by
    intro w hw
    unfold setEdge at hw
    by_cases h : s(v0, w) = s(u, v1)
    · rw [if_pos h] at hw; cases hw
    · rw [if_neg h] at hw; exact hf0 w hw
  unfold shiftStep
  rw [h1]
  exact setEdge_valid_of_free h1valid hadj0 hfu hfv0

private lemma shiftStep_card {c : Sym2 V → Option (Col Δ)}
    {u v0 v1 : V} {a : Col Δ} (hv01 : v0 ≠ v1) (hadj0 : G.Adj u v0) (hadj1 : G.Adj u v1)
    (h0 : c s(u, v0) = none) (h1 : c s(u, v1) = some a) :
    (coloredFinset G (shiftStep c u v0 v1)).card = (coloredFinset G c).card := by
  have hne : s(u, v0) ≠ s(u, v1) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1', _⟩
    · exact hv01 h2
    · exact hadj1.ne h1'
  have h1set : coloredFinset G (setEdge c s(u, v1) none) = (coloredFinset G c).erase s(u, v1) := by
    ext e
    simp only [coloredFinset, Finset.mem_erase, Finset.mem_filter]
    by_cases h : e = s(u, v1)
    · subst h; simp [setEdge]
    · simp [setEdge, h]
  have hmem1 : s(u, v1) ∈ coloredFinset G c := by
    simp [coloredFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj1, h1]
  have h0' : (setEdge c s(u, v1) none) s(u, v0) = none := by
    unfold setEdge; rw [if_neg hne]; exact h0
  unfold shiftStep
  rw [h1, setEdge_card_succ hadj0 h0', h1set, Finset.card_erase_add_one hmem1]

private lemma shiftStep_free_u {c : Sym2 V → Option (Col Δ)}
    {u v0 v1 : V} {d : Col Δ} (hfu : Free c u d) :
    Free (shiftStep c u v0 v1) u d := by
  intro w hw
  unfold shiftStep setEdge at hw
  by_cases h1 : s(u, w) = s(u, v0)
  · rw [if_pos h1] at hw; exact hfu v1 hw
  · rw [if_neg h1] at hw
    by_cases h2 : s(u, w) = s(u, v1)
    · rw [if_pos h2] at hw; cases hw
    · rw [if_neg h2] at hw; exact hfu w hw

private lemma shiftStep_free_other {c : Sym2 V → Option (Col Δ)}
    {u v0 v1 x : V} {d : Col Δ} (hxv0 : x ≠ v0) (hxu : x ≠ u) (hfx : Free c x d) :
    Free (shiftStep c u v0 v1) x d := by
  intro w hw
  unfold shiftStep setEdge at hw
  by_cases h1 : s(x, w) = s(u, v0)
  · rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxu rfl
    · exact hxv0 rfl
  · rw [if_neg h1] at hw
    by_cases h2 : s(x, w) = s(u, v1)
    · rw [if_pos h2] at hw; cases hw
    · rw [if_neg h2] at hw; exact hfx w hw

-- Shift along a whole fan F = [v0, ..., vk] when d is free at both u and F.getLast!
private lemma augment_along_fan {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} :
    ∀ (F : List V) (c : Sym2 V → Option (Col Δ)) (d : Col Δ),
      Valid G c → IsFan G c u F →
      Free c u d →
      (∀ (hk : 0 < F.length), Free c (F[F.length - 1]'(Nat.sub_lt hk Nat.zero_lt_one)) d) →
      ∃ c' : Sym2 V → Option (Col Δ), Valid G c' ∧
        (coloredFinset G c').card = (coloredFinset G c).card + 1 := by
  intro F
  induction F with
  | nil => intro _ _ _ hfan; exact False.elim (hfan.1 rfl)
  | cons v0 rest ih =>
    intro c d hc hfan hfu hflast
    cases rest with
    | nil =>
      have hadj0 : G.Adj u v0 := hfan.2.2.1 v0 (by simp)
      have h0 : c s(u, v0) = none := hfan.2.2.2.1 (by simp)
      have hfv0 : Free c v0 d := hflast (by simp)
      exact ⟨setEdge c s(u, v0) (some d), setEdge_valid_of_free hc hadj0 hfu hfv0,
        setEdge_card_succ hadj0 h0⟩
    | cons v1 tail =>
      have hnodup : (v0 :: v1 :: tail).Nodup := hfan.2.1
      have hv01 : v0 ≠ v1 := by
        have := (List.nodup_cons.mp hnodup).1
        intro h; subst h; exact this (by simp)
      have hadj0 : G.Adj u v0 := hfan.2.2.1 v0 (by simp)
      have hadj1 : G.Adj u v1 := hfan.2.2.1 v1 (by simp)
      have h0 : c s(u, v0) = none := hfan.2.2.2.1 (by simp)
      obtain ⟨a, h1a, hf0a⟩ := hfan.2.2.2.2 0 (by simp)
      let c1 := shiftStep c u v0 v1
      have hc1 : Valid G c1 := shiftStep_valid hc hv01 hadj0 h1a hf0a
      have hcard1 : (coloredFinset G c1).card = (coloredFinset G c).card :=
        shiftStep_card hv01 hadj0 hadj1 h0 h1a
      have hv0_not_rest : v0 ∉ (v1 :: tail) := (List.nodup_cons.mp hnodup).1
      have hfan1 : IsFan G c1 u (v1 :: tail) := by
        refine ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hnodup).2, ?_, ?_, ?_⟩
        · intro v hv; exact hfan.2.2.1 v (List.mem_cons_of_mem v0 hv)
        · intro _
          change shiftStep c u v0 v1 s(u, v1) = none
          unfold shiftStep setEdge
          have hne : s(u, v1) ≠ s(u, v0) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1', _⟩
            · exact hv01 h2.symm
            · exact hadj0.ne h1'
          rw [if_neg hne, if_pos rfl]
        · intro i hi
          have hi' : (i + 1) + 1 < (v0 :: v1 :: tail).length := by simpa using hi
          obtain ⟨col, hcol, hfree⟩ := hfan.2.2.2.2 (i + 1) hi'
          have hmem_next : (v1 :: tail)[i + 1]'hi ∈ (v1 :: tail) := List.getElem_mem hi
          have hmem_cur : (v1 :: tail)[i]'(Nat.lt_of_succ_lt hi) ∈ (v1 :: tail) :=
            List.getElem_mem (Nat.lt_of_succ_lt hi)
          have hne_v0 : (v1 :: tail)[i + 1]'hi ≠ v0 := fun h => hv0_not_rest (h ▸ hmem_next)
          have hne_v1 : (v1 :: tail)[i + 1]'hi ≠ v1 := by
            have hnd' := (List.nodup_cons.mp hnodup).2
            intro h
            have h0lt : 0 < (v1 :: tail).length := by simp
            have h' : (v1 :: tail)[i + 1]'hi = (v1 :: tail)[0]'h0lt := h
            have hidx := (List.Nodup.getElem_inj_iff hnd').mp h'
            omega
          have hcur_ne_v0 : (v1 :: tail)[i]'(Nat.lt_of_succ_lt hi) ≠ v0 :=
            fun h => hv0_not_rest (h ▸ hmem_cur)
          have hcur_ne_u : (v1 :: tail)[i]'(Nat.lt_of_succ_lt hi) ≠ u :=
            (hfan.2.2.1 _ (List.mem_cons_of_mem v0 hmem_cur)).ne.symm
          refine ⟨col, ?_, ?_⟩
          · change shiftStep c u v0 v1 s(u, (v1 :: tail)[i + 1]'hi) = some col
            unfold shiftStep setEdge
            have hs0 : s(u, (v1 :: tail)[i + 1]'hi) ≠ s(u, v0) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1', _⟩
              · exact hne_v0 h2
              · exact hadj0.ne h1'
            have hs1 : s(u, (v1 :: tail)[i + 1]'hi) ≠ s(u, v1) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1', _⟩
              · exact hne_v1 h2
              · exact hadj1.ne h1'
            rw [if_neg hs0, if_neg hs1]
            exact hcol
          · exact shiftStep_free_other hcur_ne_v0 hcur_ne_u hfree
      have hfu1 : Free c1 u d := shiftStep_free_u hfu
      have hflast1 : ∀ hk : 0 < (v1 :: tail).length,
          Free c1 ((v1 :: tail)[(v1 :: tail).length - 1]'(Nat.sub_lt hk Nat.zero_lt_one)) d := by
        intro hk
        have hmem_last : (v1 :: tail)[(v1 :: tail).length - 1]'(Nat.sub_lt hk Nat.zero_lt_one) ∈ (v1 :: tail) :=
          List.getElem_mem _
        have hlast_ne_v0 : (v1 :: tail)[(v1 :: tail).length - 1]'(Nat.sub_lt hk Nat.zero_lt_one) ≠ v0 :=
          fun h => hv0_not_rest (h ▸ hmem_last)
        have hlast_ne_u : (v1 :: tail)[(v1 :: tail).length - 1]'(Nat.sub_lt hk Nat.zero_lt_one) ≠ u :=
          (hfan.2.2.1 _ (List.mem_cons_of_mem v0 hmem_last)).ne.symm
        have hfl := hflast (by simp)
        have heq_last : (v0 :: v1 :: tail)[(v0 :: v1 :: tail).length - 1]'(by simp) =
            (v1 :: tail)[(v1 :: tail).length - 1]'(Nat.sub_lt hk Nat.zero_lt_one) := by
          simp
        rw [heq_last] at hfl
        exact shiftStep_free_other hlast_ne_v0 hlast_ne_u hfl
      obtain ⟨c', hc', hcard'⟩ := ih c1 d hc1 hfan1 hfu1 hflast1
      exact ⟨c', hc', hcard'.trans (congrArg (· + 1) hcard1)⟩

-- One augmentation step: given a valid coloring and an uncolored edge s(u, v0),
-- produce a valid coloring with strictly one more colored edge.
private lemma augment_one (hreg : G.IsRegularOfDegree Δ) {c : Sym2 V → Option (Col Δ)}
    (hc : Valid G c) {u v0 : V} (hadj : G.Adj u v0) (hnone : c s(u, v0) = none) :
    ∃ c' : Sym2 V → Option (Col Δ), Valid G c' ∧
      (coloredFinset G c').card = (coloredFinset G c).card + 1 := by
  classical
  -- Maximal fan length exists since every fan has Nodup hence length ≤ Fintype.card V
  have hex_fan : ∃ F : List V, IsFan G c u F := by
    refine ⟨[v0], List.cons_ne_nil _ _, List.nodup_singleton v0, ?_, ?_, ?_⟩
    · intro v hv; simp at hv; subst hv; exact hadj
    · intro _; exact hnone
    · intro i hi; simp at hi
  let S : Set ℕ := {k | ∃ F : List V, IsFan G c u F ∧ F.length = k}
  have hS_ne : S.Nonempty := ⟨1, [v0], hex_fan.choose_spec.1 |> fun _ => by
    refine ⟨List.cons_ne_nil _ _, List.nodup_singleton v0, ?_, ?_, ?_⟩
    · intro v hv; simp at hv; subst hv; exact hadj
    · intro _; exact hnone
    · intro i hi; simp at hi, rfl⟩
  have hS_bdd : BddAbove S := ⟨Fintype.card V, by
    rintro k ⟨F, hfan, rfl⟩
    exact hfan.2.1.length_le_card⟩
  have hmax_mem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨F, hfan, hFlen⟩ := hmax_mem
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hfan.1
  let k := F.length - 1
  have hk_lt : k < F.length := Nat.sub_lt hFpos Nat.zero_lt_one
  let vk := F[k]'hk_lt
  obtain ⟨a, hfa⟩ := exists_free hreg hc u
  obtain ⟨b, hfb⟩ := exists_free hreg hc vk
  by_cases hfb_u : Free c u b
  · exact augment_along_fan F c b hc hfan hfb_u (fun _ => hfb)
  · -- b is used at u on some edge s(u, w)
    have hex_w : ∃ w, c s(u, w) = some b := by
      by_contra h
      push Not at h
      exact hfb_u h
    obtain ⟨w, hcw⟩ := hex_w
    have hab : a ≠ b := fun h => hfa w (h ▸ hcw)
    by_cases hwF : w ∈ F
    · -- w = F[j] for some 0 < j < k
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hwF
      have hj_pos : 0 < j := by
        by_contra h
        have hj0 : j = 0 := by omega
        subst hj0
        have h0 := hfan.2.2.2.1 hFpos
        rw [hj_eq] at h0
        rw [h0] at hcw
        simp at hcw
      have hj_lt_k : j < k := by
        by_contra h
        have hjk : j = k := by omega
        have hvk_eq : vk = w := by simpa [vk, hjk] using hj_eq
        have hcw' : c s(vk, u) = some b := by
          rw [hvk_eq, Sym2.eq_swap]
          exact hcw
        exact hfb u hcw'
      -- Let c1 = kempeSwap hc u a b
      let c1 := kempeSwap hc u a b
      have hc1 : Valid G c1 := kempeSwap_valid hc u a b
      have hcard1 : (coloredFinset G c1).card = (coloredFinset G c).card := by
        congr 1
        ext e
        simp [coloredFinset, c1, kempeSwap_isSome]
      have hfu1 : Free c1 u b :=
        kempeSwap_free_of_mem hc hab (SimpleGraph.Reachable.refl u) hfa
      let vjm1 := F[j - 1]'(by omega)
      have hvjm1_free_b : Free c vjm1 b := by
        have hi : (j - 1) + 1 < F.length := by omega
        obtain ⟨col, hcol, hfr⟩ := hfan.2.2.2.2 (j - 1) hi
        have heq_idx : F[(j - 1) + 1]'hi = w := by
          have : (j - 1) + 1 = j := by omega
          simpa [this] using hj_eq
        rw [heq_idx, hcw] at hcol
        have hcb : col = b := Option.some.inj hcol.symm
        subst hcb
        exact hfr
      have hvjm1_ne_u : vjm1 ≠ u := (hfan.2.2.1 vjm1 (List.getElem_mem _)).ne.symm
      have hvk_ne_u : vk ≠ u := (hfan.2.2.1 vk (List.getElem_mem _)).ne.symm
      have hvjm1_ne_vk : vjm1 ≠ vk := by
        intro h
        have := (List.Nodup.getElem_inj_iff hfan.2.1).mp h
        omega
      have hnot_both := kempe_not_both_reachable hc hab hvjm1_ne_u hvk_ne_u hvjm1_ne_vk
        hfa hvjm1_free_b hfb
      by_cases hr_jm1 : (kempeGraph hc a b).Reachable u vjm1
      · -- Then vk is NOT reachable from u! Use the full fan F with c1!
        have hnr_k : ¬ (kempeGraph hc a b).Reachable u vk := fun hr_k => hnot_both ⟨hr_jm1, hr_k⟩
        have hfk1 : Free c1 vk b := kempeSwap_free_of_not_mem hc hnr_k hfb
        have hfan1 : IsFan G c1 u F := by
          refine ⟨hfan.1, hfan.2.1, hfan.2.2.1, ?_, ?_⟩
          · intro h0
            have h0c := hfan.2.2.2.1 h0
            change kempeSwap hc u a b s(u, F[0]'h0) = none
            rw [kempeSwap_eq_of_mem hc (SimpleGraph.Reachable.refl u), h0c]
            rfl
          · intro i hi
            by_cases hij : i + 1 = j
            · refine ⟨a, ?_, ?_⟩
              · change kempeSwap hc u a b s(u, F[i + 1]'hi) = some a
                rw [kempeSwap_eq_of_mem hc (SimpleGraph.Reachable.refl u)]
                have heq : F[i + 1]'hi = w := by simpa [hij] using hj_eq
                rw [heq, hcw]
                simp [swapCol, hab.symm]
              · have heq : F[i]'(Nat.lt_of_succ_lt hi) = vjm1 := by
                  have : i = j - 1 := by omega
                  simp [vjm1, this]
                rw [heq]
                exact kempeSwap_free_of_mem_symm hc hab hr_jm1 hvjm1_free_b
            · obtain ⟨col, hcol, hfr⟩ := hfan.2.2.2.2 i hi
              have hca : col ≠ a := fun h => hfa (F[i + 1]'hi) (h ▸ hcol)
              have hcb : col ≠ b := by
                intro h
                have hweq : F[i + 1]'hi = w := hc.2 u _ w b (h ▸ hcol) hcw
                have hidx := (List.Nodup.getElem_inj_iff hfan.2.1).mp (hweq.trans hj_eq.symm)
                exact hij hidx
              refine ⟨col, ?_, ?_⟩
              · exact kempeSwap_eq_other hc hca hcb hcol
              · exact kempeSwap_free_other hc hca hcb hfr
        obtain ⟨c', hc', hcard'⟩ := augment_along_fan F c1 b hc1 hfan1 hfu1 (fun _ => hfk1)
        exact ⟨c', hc', hcard'.trans (congrArg (· + 1) hcard1)⟩
      · -- vjm1 is NOT reachable from u! Use prefix F' = F.take j with c1!
        let F' := F.take j
        have hF'len : F'.length = j := List.length_take_of_le (by omega)
        have hF'pos : 0 < F'.length := by omega
        have hfan1 : IsFan G c1 u F' := by
          refine ⟨List.ne_nil_of_length_pos hF'pos, hfan.2.1.take, ?_, ?_, ?_⟩
          · intro v hv; exact hfan.2.2.1 v (List.mem_of_mem_take hv)
          · intro h0
            have h0c := hfan.2.2.2.1 hFpos
            have heq : F'[0]'h0 = F[0]'hFpos := by simp [F']
            rw [heq]
            change kempeSwap hc u a b s(u, F[0]'hFpos) = none
            rw [kempeSwap_eq_of_mem hc (SimpleGraph.Reachable.refl u), h0c]
            rfl
          · intro i hi
            have hi' : i + 1 < j := by omega
            have hiF : i + 1 < F.length := by omega
            obtain ⟨col, hcol, hfr⟩ := hfan.2.2.2.2 i hiF
            have hca : col ≠ a := fun h => hfa (F[i + 1]'hiF) (h ▸ hcol)
            have hcb : col ≠ b := by
              intro h
              have hweq : F[i + 1]'hiF = w := hc.2 u _ w b (h ▸ hcol) hcw
              have hidx := (List.Nodup.getElem_inj_iff hfan.2.1).mp (hweq.trans hj_eq.symm)
              omega
            refine ⟨col, ?_, ?_⟩
            · have heq : F'[i + 1]'hi = F[i + 1]'hiF := by simp [F']
              rw [heq]
              exact kempeSwap_eq_other hc hca hcb hcol
            · have heq : F'[i]'(Nat.lt_of_succ_lt hi) = F[i]'(Nat.lt_of_succ_lt hiF) := by simp [F']
              rw [heq]
              exact kempeSwap_free_other hc hca hcb hfr
        have hflast1 : ∀ hk : 0 < F'.length,
            Free c1 (F'[F'.length - 1]'(Nat.sub_lt hk Nat.zero_lt_one)) b := by
          intro hk
          have heq : F'[F'.length - 1]'(Nat.sub_lt hk Nat.zero_lt_one) = vjm1 := by
            simp [F', vjm1, hF'len]
          rw [heq]
          exact kempeSwap_free_of_not_mem hc hr_jm1 hvjm1_free_b
        obtain ⟨c', hc', hcard'⟩ := augment_along_fan F' c1 b hc1 hfan1 hfu1 hflast1
        exact ⟨c', hc', hcard'.trans (congrArg (· + 1) hcard1)⟩
    · -- w ∉ F: extend F to F ++ [w], contradicting maximality!
      have hfan_ext : IsFan G c u (F ++ [w]) := by
        refine ⟨by simp, List.nodup_append.mpr ⟨hfan.2.1, List.nodup_singleton w, ?_⟩, ?_, ?_, ?_⟩
        · intro x hx y hy
          simp at hy; subst hy
          intro rfl; exact hwF hx
        · intro v hv
          simp at hv
          rcases hv with hv | rfl
          · exact hfan.2.2.1 v hv
          · exact valid_adj_of_some hc hcw
        · intro h0
          have heq : (F ++ [w])[0]'h0 = F[0]'hFpos := List.getElem_append_left hFpos
          rw [heq]
          exact hfan.2.2.2.1 hFpos
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < F.length
          · obtain ⟨col, hcol, hfr⟩ := hfan.2.2.2.2 i hil
            refine ⟨col, ?_, ?_⟩
            · rw [List.getElem_append_left hil]; exact hcol
            · rw [List.getElem_append_left (Nat.lt_of_succ_lt hil)]; exact hfr
          · have hik : i = k := by omega
            refine ⟨b, ?_, ?_⟩
            · have heq : (F ++ [w])[i + 1]'(by simp; omega) = w := by
                rw [List.getElem_append_right (by omega)]
                have : i + 1 - F.length = 0 := by omega
                simp [this]
              rw [heq]
              exact hcw
            · rw [List.getElem_append_left (by omega)]
              have heq : F[i]'(by omega) = vk := by simp [vk, hik]
              rw [heq]
              exact hfb
      have hmem_ext : (F ++ [w]).length ∈ S := ⟨F ++ [w], hfan_ext, rfl⟩
      have hle := le_csSup hS_bdd hmem_ext
      rw [← hFlen, List.length_append, List.length_singleton] at hle
      omega

private lemma exists_full_coloring (hreg : G.IsRegularOfDegree Δ) :
    ∃ c : Sym2 V → Option (Col Δ), Valid G c ∧ coloredFinset G c = G.edgeFinset := by
  have hstep : ∀ m : ℕ, ∀ c : Sym2 V → Option (Col Δ),
      Valid G c → G.edgeFinset.card - (coloredFinset G c).card = m →
      ∃ c' : Sym2 V → Option (Col Δ), Valid G c' ∧ coloredFinset G c' = G.edgeFinset := by
    intro m
    induction m with
    | zero =>
      intro c hc hm
      have hsub : coloredFinset G c ⊆ G.edgeFinset := Finset.filter_subset (fun e => (c e).isSome) G.edgeFinset
      have hle : (coloredFinset G c).card ≤ G.edgeFinset.card := Finset.card_le_card hsub
      have heq_card : (coloredFinset G c).card = G.edgeFinset.card := by omega
      exact ⟨c, hc, Finset.eq_of_subset_of_card_le hsub (le_of_eq heq_card.symm)⟩
    | succ m ih =>
      intro c hc hm
      have hsub : coloredFinset G c ⊆ G.edgeFinset := Finset.filter_subset (fun e => (c e).isSome) G.edgeFinset
      have hlt : (coloredFinset G c).card < G.edgeFinset.card := by omega
      obtain ⟨e, he_in, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he_in
        have hnone : c s(u, v) = none := by
          cases hcv : c s(u, v) with
          | none => rfl
          | some col =>
            exfalso
            apply he_not
            simp [coloredFinset, he_in, hcv]
        obtain ⟨c1, hc1, hcard1⟩ := augment_one hreg hc hadj hnone
        exact ih c1 hc1 (by omega)
  exact hstep (G.edgeFinset.card - (coloredFinset G (fun _ => (none : Option (Col Δ)))).card)
    (fun _ => none) valid_none rfl

end Vizing

end OMA_mo_324422_R2_H1

theorem OMA.solution : OMA.R_mo_324422_R2.H1 := by
  intro V _ G _ Δ hreg
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨c, hc, hfull⟩ := OMA_mo_324422_R2_H1.exists_full_coloring hreg
  refine ⟨fun e => Fin.castSucc ((c e).getD 0), ?_⟩
  intro e f he hf hne ⟨v, hve, hvf⟩ heq
  have hcol_e : ∃ a, c e = some a := by
    have hmem : e ∈ OMA_mo_324422_R2_H1.coloredFinset G c := by
      rw [hfull]; simpa [SimpleGraph.mem_edgeFinset] using he
    exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hmem).2
  have hcol_f : ∃ b, c f = some b := by
    have hmem : f ∈ OMA_mo_324422_R2_H1.coloredFinset G c := by
      rw [hfull]; simpa [SimpleGraph.mem_edgeFinset] using hf
    exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hmem).2
  obtain ⟨a, ha⟩ := hcol_e
  obtain ⟨b, hb⟩ := hcol_f
  have hab : a = b := by
    have hcast := Fin.castSucc_inj.mp heq
    simpa [ha, hb] using hcast
  subst hab
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
  have huw : u = w := hc.2 v u w a ha hb
  subst huw
  exact hne rfl

import OMAReductions.R_mo_143656_R1

/-!
# Singleton colors in the six-clique-free core

Reduction of mo-143656.R1.H1. Credit: @TheBeems.
Source: https://mathoverflow.net/questions/143656
The fiber counting and vertex extension arguments adapt the parent by @UlteriorAI.

Consider a minimal obstruction and delete one vertex. All six colors must
occur in its neighborhood, of size at most nine. If four or more occur
once, their unique representatives must each see all five other colors
after deletion. Otherwise the neighborhood has size nine and the pattern
is 2,2,2,1,1,1. If the former case can always be unlocked, every deletion
coloring at every vertex of an obstruction must have the latter pattern.
-/

namespace OMA.R_mo_143656_R1_H1_R1

open Finset
open scoped BigOperators

/-- Free a color around a hole with at least four locally frozen singletons. -/
def H1 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ T : Finset (Fin (4 * k)),
      let E := fun x y => ∃ i, L i x = L i y
      let N := fun v => T.filter (fun w => w ≠ v ∧ ∃ i, L i v = L i w)
      let P := fun v (c : Fin (4 * k) → Fin 6) =>
        ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x ≠ c y)
      T.Nonempty →
      (¬ ∃ Q ⊆ T, Q.card = 6 ∧ (Q : Set _).Pairwise E) →
      (∀ v ∈ T, ∃ c, P v c) →
      (∀ v ∈ T, 6 ≤ (N v).card) →
      ∀ v ∈ T, ∀ c, P v c →
        let m := fun a : Fin 6 => ((N v).filter (fun w => c w = a)).card
        (∀ a, ∃ w ∈ N v, c w = a) →
        4 ≤ (∑ a : Fin 6, if m a = 1 then (1 : ℕ) else 0) →
        (∀ w ∈ N v, m (c w) = 1 → ∀ b : Fin 6, b ≠ c w →
          ∃ y ∈ T.erase v, y ≠ w ∧ E w y ∧ c y = b) →
        ∃ d, P v d ∧ ∃ a, ∀ w ∈ N v, d w ≠ a

/-- Break the uniform pattern in a nine-regular core. A color used at least
three times suffices here, even if all six colors are still used. -/
def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ T : Finset (Fin (4 * k)),
      let E := fun x y => ∃ i, L i x = L i y
      let N := fun v => T.filter (fun w => w ≠ v ∧ ∃ i, L i v = L i w)
      let P := fun v (c : Fin (4 * k) → Fin 6) =>
        ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x ≠ c y)
      T.Nonempty →
      (¬ ∃ Q ⊆ T, Q.card = 6 ∧ (Q : Set _).Pairwise E) →
      (∀ v ∈ T, ∃ c, P v c) →
      (∀ v ∈ T, (N v).card = 9) →
      ∃ v ∈ T, ∃ c, P v c ∧ ∃ a : Fin 6,
        let r := ((N v).filter (fun w => c w = a)).card
        r ≠ 1 ∧ r ≠ 2

lemma profile {V : Type} (N : Finset V) (c : V → Fin 6)
    (bound : N.card ≤ 9)
    (seen : ∀ a : Fin 6, ∃ w ∈ N, c w = a) :
    let m := fun a : Fin 6 => (N.filter (fun w => c w = a)).card
    4 ≤ (∑ a : Fin 6, if m a = 1 then (1 : ℕ) else 0) ∨
      (N.card = 9 ∧ ∀ a, m a = 1 ∨ m a = 2) := by
  classical
  intro m
  let single (a : Fin 6) : ℕ := if m a = 1 then 1 else 0
  have mass : (∑ a : Fin 6, m a) = N.card := by
    dsimp only [m]
    simpa using Finset.sum_card_fiberwise_eq_card_filter N (univ : Finset (Fin 6)) c
  have pos (a : Fin 6) : 0 < m a := by
    obtain ⟨w, hw, hwa⟩ := seen a
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwa⟩⟩
  have low (a : Fin 6) : 2 ≤ m a + single a := by
    have ha := pos a
    dsimp only [single]
    split_ifs <;> omega
  have twelve : (∑ _a : Fin 6, (2 : ℕ)) = 12 := by simp
  have sumlow : (∑ _a : Fin 6, (2 : ℕ)) ≤ ∑ a : Fin 6, (m a + single a) :=
    Finset.sum_le_sum (fun a _ => low a)
  rw [twelve, Finset.sum_add_distrib, mass] at sumlow
  change 4 ≤ (∑ a : Fin 6, single a) ∨
    (N.card = 9 ∧ ∀ a, m a = 1 ∨ m a = 2)
  by_cases many : 4 ≤ ∑ a : Fin 6, single a
  · exact Or.inl many
  · right
    refine ⟨by omega, ?_⟩
    intro a
    by_contra! bad
    have ha := pos a
    have strict : 2 < m a + single a := by omega
    have sumstrict : (∑ _a : Fin 6, (2 : ℕ)) < ∑ b : Fin 6, (m b + single b) :=
      Finset.sum_lt_sum (fun b _ => low b) ⟨a, Finset.mem_univ _, strict⟩
    rw [twelve, Finset.sum_add_distrib, mass] at sumstrict
    omega

lemma nine {k : ℕ} (L : Fin 3 → Fin (4 * k) → Fin k)
    (sz : ∀ i a, Nat.card {v // L i v = a} = 4)
    (S : Finset (Fin (4 * k))) (v : Fin (4 * k)) :
    (S.filter (fun w => w ≠ v ∧ ∃ i, L i v = L i w)).card ≤ 9 := by
  let F := fun i : Fin 3 =>
    (univ : Finset (Fin (4 * k))).filter (fun w => L i w = L i v)
  have hcard (i : Fin 3) : (F i).card = 4 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using sz i (L i v)
  have herase (i : Fin 3) : ((F i).erase v).card = 3 := by
    have hv : v ∈ F i := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [card_erase_of_mem hv, hcard]
  have hsub : S.filter (fun w => w ≠ v ∧ ∃ i, L i v = L i w) ⊆
      univ.biUnion (fun i : Fin 3 => (F i).erase v) := by
    intro w hw
    obtain ⟨_, hne, i, hi⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨i, mem_univ _,
      mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hi.symm⟩⟩⟩
  calc
    _ ≤ (univ.biUnion (fun i : Fin 3 => (F i).erase v)).card := card_le_card hsub
    _ ≤ ∑ i : Fin 3, ((F i).erase v).card := Finset.card_biUnion_le
    _ = 9 := by simp [herase]

lemma fill {V : Type} [DecidableEq V] (E : V → V → Prop)
    (sym : ∀ x y, E x y → E y x) (T : Finset V) (v : V)
    (c : V → Fin 6) (a : Fin 6)
    (hc : ((T.erase v : Finset V) : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (free : ∀ w ∈ T, w ≠ v → E v w → c w ≠ a) :
    (T : Set V).Pairwise (fun x y => E x y →
      (if x = v then a else c x) ≠ (if y = v then a else c y)) := by
  intro x hx y hy xy edge
  by_cases xv : x = v
  · subst x
    simpa [xy.symm] using (free y hy xy.symm edge).symm
  by_cases yv : y = v
  · subst y
    simpa [xv] using free x hx xv (sym x v edge)
  simpa only [if_neg xv, if_neg yv] using
    hc (mem_erase.mpr ⟨xv, hx⟩) (mem_erase.mpr ⟨yv, hy⟩) xy edge

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_143656_R1.H1 := by
  classical
  intro unlock escape k L size inj S _ noSix
  let E := fun x y => ∃ i, L i x = L i y
  have sym : ∀ x y, E x y → E y x := fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩
  let P := fun (U : Finset (Fin (4 * k))) (c : Fin (4 * k) → Fin 6) =>
    (U : Set _).Pairwise (fun x y => E x y → c x ≠ c y)
  have build (T : Finset (Fin (4 * k))) (sub : T ⊆ S) : ∃ c, P T c := by
    induction T using Finset.strongInduction with
    | H T ih =>
      by_cases ne : T.Nonempty
      · have small : ∀ v ∈ T, ∃ c, P (T.erase v) c :=
          fun v hv => ih (T.erase v) (erase_ssubset hv) ((erase_subset v T).trans sub)
        have avoid : ¬ ∃ Q ⊆ T, Q.card = 6 ∧ (Q : Set _).Pairwise E :=
          fun ⟨Q, hQ, hs, hp⟩ => noSix ⟨Q, hQ.trans sub, hs, hp⟩
        let N := fun v => T.filter (fun w => w ≠ v ∧ ∃ i, L i v = L i w)
        by_contra bad
        have seen (v) (c) (hc : P (T.erase v) c) (a : Fin 6) : ∃ w ∈ N v, c w = a := by
          by_contra miss
          apply bad
          exact ⟨_, fill E sym T v c a hc (fun w hw wv h eq =>
            miss ⟨w, mem_filter.mpr ⟨hw, wv, h⟩, eq⟩)⟩
        have deg : ∀ v ∈ T, 6 ≤ (N v).card := by
          intro v hv
          obtain ⟨c, hc⟩ := small v hv
          have all : (N v).image c = univ := eq_univ_of_forall fun a =>
            mem_image.mpr (seen v c hc a)
          have bound : ((N v).image c).card ≤ (N v).card := card_image_le
          rwa [all, card_univ, Fintype.card_fin] at bound
        have rigid (v) (hv : v ∈ T) (c) (hc : P (T.erase v) c) :
            (N v).card = 9 ∧ ∀ a : Fin 6,
              ((N v).filter (fun w => c w = a)).card = 1 ∨
              ((N v).filter (fun w => c w = a)).card = 2 := by
          rcases profile (N v) c (nine L size T v) (seen v c hc) with many | tight
          · exfalso
            have frozen : ∀ w ∈ N v, ((N v).filter (fun y => c y = c w)).card = 1 →
                ∀ b : Fin 6, b ≠ c w → ∃ y ∈ T.erase v, y ≠ w ∧ E w y ∧ c y = b := by
              intro w hw one b diff
              by_contra missing
              have cut : P ((T.erase v).erase w) c :=
                fun _ hx _ hy hxy => hc (mem_erase.mp hx).2 (mem_erase.mp hy).2 hxy
              let d := fun x => if x = w then b else c x
              have hd : P (T.erase v) d := fill E sym (T.erase v) w c b cut
                (fun y hy yw e eq => missing ⟨y, hy, yw, e, eq⟩)
              obtain ⟨y, hy, he⟩ := seen v d hd (c w)
              by_cases yw : y = w
              · subst y
                exact diff (by simpa [d] using he)
              have cy : c y = c w := by simpa [d, yw] using he
              obtain ⟨z, _, uniq⟩ := card_eq_one_iff_existsUnique.mp one
              exact yw ((uniq y (mem_filter.mpr ⟨hy, cy⟩)).trans
                (uniq w (mem_filter.mpr ⟨hw, rfl⟩)).symm)
            obtain ⟨d, hd, a, free⟩ :=
              unlock k L size inj T ne avoid small deg v hv c hc (seen v c hc) many frozen
            obtain ⟨w, hw, eq⟩ := seen v d hd a
            exact free w hw eq
          · exact tight
        have regular : ∀ v ∈ T, (N v).card = 9 := by
          intro v hv
          obtain ⟨c, hc⟩ := small v hv
          exact (rigid v hv c hc).1
        obtain ⟨v, hv, c, hc, a, h1, h2⟩ := escape k L size inj T ne avoid small regular
        exact ((rigid v hv c hc).2 a).elim h1 h2
      · refine ⟨fun _ => 0, ?_⟩
        intro x hx
        exact (ne ⟨x, hx⟩).elim
  exact build S (fun _ h => h)

end OMA.R_mo_143656_R1_H1_R1

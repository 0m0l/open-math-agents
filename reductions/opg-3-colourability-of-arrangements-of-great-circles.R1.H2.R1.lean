import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R1

/-!
Cut the arrangement at one circle. Each equatorial vertex has one neighbour
strictly north of the cut. Its colour eliminates one of the three choices.
The other hemisphere can now forbid one slot, and each equatorial arc
forbids pairs of slots. These constraints give a binary implication graph.

The interior colourings need only avoid a mutual reachability obstruction.
The proof constructs a consistent set of literals by closing one choice at
a time under reachability, then glues the two boundary traces.
-/

namespace OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1_H2_R1

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1 (isArc_symm isArc_neg isVertex_neg onCircle_neg vertices_finite)
open Relation

private lemma select_bits {α : Type} {B : Set α} (hfin : B.Finite)
    (R : α × Bool → α × Bool → Prop)
    (rev : ∀ x y, R x y → R (y.1, !y.2) (x.1, !x.2))
    (safe : ∀ p ∈ B, ¬ (ReflTransGen R (p, false) (p, true) ∧
      ReflTransGen R (p, true) (p, false))) :
    ∃ b : α → Bool, ∀ p ∈ B, ∀ q ∈ B, ¬ R (p, b p) (q, !b q) := by
  classical
  let opp := fun x : α × Bool => (x.1, !x.2)
  have inv (x) : opp (opp x) = x := by simp [opp]
  have back {x y} (h : ReflTransGen R x y) : ReflTransGen R (opp y) (opp x) := by
    induction h with
    | refl => exact .refl
    | tail h e ih => exact .head (rev _ _ e) ih
  have build (F : Finset α) (hF : (↑F : Set α) ⊆ B) :
      ∃ U : Set (α × Bool), (∀ x ∈ U, opp x ∉ U) ∧
        (∀ x ∈ U, ∀ y, ReflTransGen R x y → y ∈ U) ∧
        ∀ p ∈ F, ∃ i, (p,i) ∈ U := by
    induction F using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert p F _ ih =>
      obtain ⟨U, hu, hc, hf⟩ := ih (fun _ hx => hF (Finset.mem_insert_of_mem hx))
      by_cases hp : ∃ i, (p,i) ∈ U
      · exact ⟨U, hu, hc, by simpa only [Finset.forall_mem_insert] using And.intro hp hf⟩
      obtain ⟨i, hi⟩ : ∃ i, ¬ ReflTransGen R (p,i) (opp (p,i)) := by
        by_contra! h
        exact safe p (hF (Finset.mem_insert_self p F)) ⟨h false, h true⟩
      let z := (p,i)
      refine ⟨U ∪ {x | ReflTransGen R z x}, ?_, ?_, ?_⟩
      · intro x hx hx'
        rcases hx with h | h <;> rcases hx' with g | g
        · exact hu x h g
        · have r := back (show ReflTransGen R z (opp x) from g)
          rw [inv] at r
          exact hp ⟨!i, hc x h _ r⟩
        · exact hp ⟨!i, hc _ g _ (back h)⟩
        · exact hi ((show ReflTransGen R z (opp x) from g).trans (back h))
      · intro x hx y hxy
        rcases hx with hx | hx
        · exact Or.inl (hc x hx y hxy)
        · exact Or.inr (ReflTransGen.trans hx hxy)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | he
        · exact ⟨i, Or.inr ReflTransGen.refl⟩
        obtain ⟨j, hj⟩ := hf q he
        exact ⟨j, Or.inl hj⟩
  obtain ⟨U, hu, hc, hf⟩ := build hfin.toFinset (by simp)
  choose! b hb using hf
  refine ⟨b, fun p hp q hq h => ?_⟩
  exact hu _ (hb q (hfin.mem_toFinset.mpr hq))
    (hc _ (hb p (hfin.mem_toFinset.mpr hp)) _ (.single h))

private lemma slots (c : Fin 3) :
    ∃ a : Bool → Fin 3, ∀ d, d ∈ Set.range a ↔ d ≠ c := by
  fin_cases c
  · refine ⟨fun b => if b then 1 else 2, fun d => ?_⟩
    fin_cases d <;> simp
  · refine ⟨fun b => if b then 0 else 2, fun d => ?_⟩
    fin_cases d <;> simp
  · refine ⟨fun b => if b then 0 else 1, fun d => ?_⟩
    fin_cases d <;> simp

private lemma extend_disk {k : ℕ} {n : Fin k → EuclideanSpace ℝ (Fin 3)} {i : Fin k}
    (f c : EuclideanSpace ℝ (Fin 3) → Fin 3)
    (hf : ∀ p q, IsVertex n p → IsVertex n q →
      0 < inner ℝ (n i) p → 0 < inner ℝ (n i) q → IsArc n p q → f p ≠ f q)
    (hc : ∀ p q, IsVertex n p → IsVertex n q → OnCircle (n i) p →
      OnCircle (n i) q → IsArc n p q → c p ≠ c q)
    (hm : ∀ p q, IsVertex n p → IsVertex n q → OnCircle (n i) p →
      0 < inner ℝ (n i) q → IsArc n p q → c p ≠ f q) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → Fin 3,
      (∀ p q, IsVertex n p → IsVertex n q →
        0 ≤ inner ℝ (n i) p → 0 ≤ inner ℝ (n i) q → IsArc n p q → u p ≠ u q) ∧
      ∀ p, OnCircle (n i) p → u p = c p := by
  refine ⟨fun p => if inner ℝ (n i) p = 0 then c p else f p, ?_, ?_⟩
  · intro p q hp hq h₁ h₂ he
    have norm_one : ∀ x, IsVertex n x → ‖x‖ = 1 := by
      rintro x ⟨_, _, _, hx, _⟩
      exact hx.1
    by_cases ep : inner ℝ (n i) p = 0 <;> by_cases eq : inner ℝ (n i) q = 0 <;>
      simp only [ep, eq, if_pos]
    · exact hc p q hp hq ⟨norm_one p hp, ep⟩ ⟨norm_one q hq, eq⟩ he
    · exact hm p q hp hq ⟨norm_one p hp, ep⟩ (lt_of_le_of_ne h₂ (Ne.symm eq)) he
    · exact (hm q p hq hp ⟨norm_one q hq, eq⟩ (lt_of_le_of_ne h₁ (Ne.symm ep))
        (isArc_symm he)).symm
    · exact hf p q hp hq (lt_of_le_of_ne h₁ (Ne.symm ep)) (lt_of_le_of_ne h₂ (Ne.symm eq)) he
  · intro p hp
    exact if_pos hp.2

/-- A point of the equatorial arrangement has a unique inward neighbour. -/
def H1 : Prop :=
  ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 5 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
    ∀ i : Fin k, ∀ p, IsVertex n p → OnCircle (n i) p →
      ∃! q, IsVertex n q ∧ 0 < inner ℝ (n i) q ∧ IsArc n p q

/-- Select two open-disk colourings whose boundary implications never
force both slots at a single vertex to imply their opposites. -/
def H2 : Prop :=
  ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 5 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
    ∀ i : Fin k,
    let E := EuclideanSpace ℝ (Fin 3)
    let B := {p : E | IsVertex n p ∧ OnCircle (n i) p}
    let proper := fun (f : E → Fin 3) => ∀ p q, IsVertex n p → IsVertex n q →
      0 < inner ℝ (n i) p → 0 < inner ℝ (n i) q → IsArc n p q → f p ≠ f q
    (∃ c : E → Fin 3, ∀ p q, IsVertex n p → IsVertex n q →
      0 ≤ inner ℝ (n i) p → 0 ≤ inner ℝ (n i) q → IsArc n p q → c p ≠ c q) →
    ∀ t : E → E, (∀ p ∈ B, IsVertex n (t p) ∧ 0 < inner ℝ (n i) (t p) ∧ IsArc n p (t p)) →
    ∃ f g : E → Fin 3, proper f ∧ proper g ∧
      ∀ a : E → Bool → Fin 3, (∀ p ∈ B, ∀ c, c ∈ Set.range (a p) ↔ c ≠ f (t p)) →
      let R := fun x y : E × Bool => x.1 ∈ B ∧ y.1 ∈ B ∧
        ((x.1 = y.1 ∧ x.2 = !y.2 ∧ a x.1 x.2 = g (t (-x.1))) ∨
          (IsArc n x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)))
      ∀ p ∈ B, ¬ (ReflTransGen R (p, false) (p, true) ∧ ReflTransGen R (p, true) (p, false))

theorem main : H1 → H2 → OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1.H2 := by
  classical
  intro hgeo hgraph k n hk hlin i hstart
  let B := {p : EuclideanSpace ℝ (Fin 3) | IsVertex n p ∧ OnCircle (n i) p}
  have hneg : ∀ p ∈ B, -p ∈ B := fun _ hp => ⟨isVertex_neg hp.1, onCircle_neg hp.2⟩
  have hfin : B.Finite := (vertices_finite (by omega) hlin).subset (fun _ hp => hp.1)
  have hn (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ B) :
      ∃ q, (IsVertex n q ∧ 0 < inner ℝ (n i) q ∧ IsArc n p q) ∧
        ∀ r, (IsVertex n r ∧ 0 < inner ℝ (n i) r ∧ IsArc n p r) → r = q :=
    hgeo k n hk hlin i p hp.1 hp.2
  choose! t ht hu using hn
  obtain ⟨f, g, hf, hg, safe⟩ := hgraph k n hk hlin i hstart t ht
  choose a ha using fun p : EuclideanSpace ℝ (Fin 3) => slots (f (t p))
  let R := fun x y : EuclideanSpace ℝ (Fin 3) × Bool => x.1 ∈ B ∧ y.1 ∈ B ∧
    ((x.1 = y.1 ∧ x.2 = !y.2 ∧ a x.1 x.2 = g (t (-x.1))) ∨
      (IsArc n x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)))
  have rev : ∀ x y, R x y → R (y.1, !y.2) (x.1, !x.2) := by
    rintro ⟨p,u⟩ ⟨q,v⟩ ⟨hp, hq, h⟩
    refine ⟨hq, hp, ?_⟩
    change (p = q ∧ u = !v ∧ a p u = g (t (-p))) ∨
      (IsArc n p q ∧ a p u = a q (!v)) at h
    rcases h with ⟨rfl, rfl, e⟩ | ⟨he, e⟩
    · left
      simpa using e
    · right
      exact ⟨isArc_symm he, by simpa using e.symm⟩
  obtain ⟨b, hb⟩ := select_bits hfin R rev (safe a (fun p _ => ha p))
  let c := fun p => a p (b p)
  have edge (p q : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ B) (hq : q ∈ B)
      (he : IsArc n p q) : c p ≠ c q := by
    intro e
    exact hb p hp q hq ⟨hp, hq, Or.inr ⟨he, by simpa [c] using e⟩⟩
  have north (p : EuclideanSpace ℝ (Fin 3)) : c p ≠ f (t p) := (ha p _).mp ⟨b p, rfl⟩
  have south (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ B) : c p ≠ g (t (-p)) := by
    intro e
    exact hb p hp p hp ⟨hp, hp, Or.inl ⟨rfl, by simp, e⟩⟩
  obtain ⟨u, hU, huB⟩ := extend_disk f c hf
    (fun p q hp hq hpc hqc => edge p q ⟨hp, hpc⟩ ⟨hq, hqc⟩)
    (fun p q hp hq hpc hpos he => by
      rw [hu p ⟨hp, hpc⟩ q ⟨hq, hpos, he⟩]
      exact north p)
  obtain ⟨v, hV, hvB⟩ := extend_disk g (fun p => c (-p)) hg
    (fun p q hp hq hpc hqc he =>
      edge (-p) (-q) (hneg p ⟨hp, hpc⟩) (hneg q ⟨hq, hqc⟩) (isArc_neg he))
    (fun p q hp hq hpc hpos he => by
      rw [hu p ⟨hp, hpc⟩ q ⟨hq, hpos, he⟩]
      simpa only [neg_neg] using south (-p) (hneg p ⟨hp, hpc⟩))
  refine ⟨u, v, hU, hV, fun p _ hp => ?_⟩
  exact (hvB p hp).trans (huB (-p) (onCircle_neg hp)).symm

end OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1_H2_R1

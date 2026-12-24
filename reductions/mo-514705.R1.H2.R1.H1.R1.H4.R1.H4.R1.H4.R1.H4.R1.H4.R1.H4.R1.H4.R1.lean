import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Elimination of ground sets with at most twelve elements, and of intersection-closed families, for
the union-closed core mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

* H1, H2, H3: the twelve-element theorem of Vuckovic and Zivkovic (The 12-Element Case of Frankl's
  Conjecture, 2017), split by the smallest size 3, 4 or 5 of a nonempty member. These are known
  results. They are already formalized in this repository as the steps of
  UnionClosed.union_closed.variants.univ_card.R1.
* H4: the remaining core, now with at least 13 points (previously at least 10) and with a family
  that is not closed under intersections.

Proved here: the passage from m ≤ 12 to exactly twelve points by repeating coordinates, the cases
with at most one five-element member or with smallest size at least six, and the intersection-closed
case. The first two follow reductions/UnionClosed.union_closed.variants.univ_card.R1.lean. The last
one follows proofs/wp-frankl-conjecture.R1.H2.R1.H1.lean by @Oceanswave.

H4 is still open. A counterexample to Frankl's conjecture produces a counterexample to H4, so H4 is
equivalent to that conjecture. This file is not progress towards a full proof.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 12)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → ∅ ∈ F → Finset.univ ∈ F →
    (∃ S ∈ F, S.card = 3) →
    (∀ S ∈ F, S.Nonempty → 3 ≤ S.card) →
    ∃ k : Fin 12, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 12)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → ∅ ∈ F → Finset.univ ∈ F →
    (∃ S ∈ F, S.card = 4) →
    (∀ S ∈ F, S.Nonempty → 4 ≤ S.card) →
    ∃ k : Fin 12, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ F : Finset (Finset (Fin 12)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → ∅ ∈ F → Finset.univ ∈ F →
    (∃ S ∈ F, ∃ T ∈ F, S ≠ T ∧ S.card = 5 ∧ T.card = 5) →
    (∀ S ∈ F, S.Nonempty → 5 ≤ S.card) →
    ∃ k : Fin 12, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H4 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
  13 ≤ m → 2 * m - 1 ≤ r → F.card + 2 ^ (m / 2 + 1) < 2 ^ m →
  (∀ C : Finset (Fin m), C.Nonempty → 2 ^ m ≤ F.card + 2 ^ C.card → C ∈ F) →
  ∅ ∈ F → Finset.univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
  (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
  (m = 13 → 6 ≤ ((F.filter (fun A => A.card + 7 ≤ m)).biUnion id).card) →
  Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
  Function.Injective (fun i : Fin m => (F.filter (i ∉ ·)).biUnion id) →
  F.card = 2 * r + 1 →
  (∀ S ∈ F, S.card = 3 →
    3 ≤ (F.filter (fun B => Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card ∧
    (F.filter (fun A => (A ∩ S).card = 2)).card + 3 ≤ (F.filter (fun A => (A ∩ S).card = 1)).card) →
  (∀ S ∈ F, S.card = 4 →
    2 ≤ ((F ×ˢ S).filter (fun p => Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card) →
  (∀ S ∈ F, (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card ∧
    (3 ≤ S.card → S.card ≤ (S.card - 2) * (F.filter (fun X =>
      1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card)) →
  (∀ i j : Fin m, i ≠ j →
    (F.filter (fun A => i ∈ A ∧ j ∈ A)).card < (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
    ∃ M ∈ F, M = (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∧ 3 ≤ M.card) →
  (∀ i : Fin m, ∃ M ∈ F, M = (F.filter (i ∉ ·)).biUnion id ∧
    F.card + 2 * M.card + 2 * M.card.choose 2 < 2 ^ (M.card + 1)) →
  (∀ T ⊆ F, (∀ A ∈ T, A.card = 3) → (T.card = 3 → 6 ≤ (T.biUnion id).card) ∧
    (T.card = 4 → 8 ≤ (T.biUnion id).card) ∧ (T.card = 5 → 9 ≤ (T.biUnion id).card)) →
  (∀ U : Finset (Fin m), U.card = 5 → (∃ i ∈ U, U.erase i ∉ F) ∧
    (∀ S ∈ F, S.card = 3 → S ⊆ U → ∃ a ∈ S, U.erase a ∉ F) ∧
    (∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → A ≠ B → A ⊆ U → B ⊆ U →
      ∀ x ∈ A ∩ B, U.erase x ∉ F)) →
  2 * (∑ A ∈ F, A.card) < m * F.card →
  (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
  ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

section Helpers
open Finset

lemma incidence (F : Finset (Finset (Fin 12))) (w : Fin 12 → ℕ) :
    (∑ S ∈ F, ∑ i ∈ S, w i) = ∑ i, w i*(F.filter (i ∈ ·)).card := by
  calc
    _ = ∑ S ∈ F, ∑ i : Fin 12, if i ∈ S then w i else 0 := by simp
    _ = ∑ i : Fin 12, ∑ S ∈ F, if i ∈ S then w i else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [←sum_filter]
      simp [Nat.mul_comm]

lemma witness (F : Finset (Finset (Fin 12))) (w : Fin 12 → ℕ) (wp : 0 < ∑ i, w i)
    (hw : F.card * (∑ i, w i) ≤ 2 * (∑ S ∈ F, ∑ i ∈ S, w i)) :
    ∃ i, F.card ≤ 2*(F.filter (i ∈ ·)).card := by
  by_contra! fail
  have h := sum_le_sum (s:=univ) (fun (i : Fin 12) _ =>
    Nat.mul_le_mul_left (w i) (show 2*(F.filter (i ∈ ·)).card + 1 ≤ F.card from fail i))
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul] at h
  rw [incidence] at hw
  have twice : (∑ i, w i*(2*(F.filter (i ∈ ·)).card)) =
      2*(∑ i, w i*(F.filter (i ∈ ·)).card) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [twice,mul_comm (∑ i, w i) F.card] at h
  omega

lemma large_members (F : Finset (Finset (Fin 12))) (empty : ∅ ∈ F) (full : univ ∈ F)
    (hl : ∀ S ∈ F, S.Nonempty → 6 ≤ S.card) : ∃ i, F.card ≤ 2*(F.filter (i ∈ ·)).card := by
  let M := (F.erase ∅).erase univ
  have ef : (univ : Finset (Fin 12)) ≠ ∅ := univ_nonempty.ne_empty
  have nu : univ ∉ M := notMem_erase _ _
  have ne : ∅ ∉ M := fun h => (notMem_erase ∅ F) (mem_of_mem_erase h)
  have hsplit : F = insert ∅ (insert univ M) := by
    dsimp [M]; rw [insert_erase (mem_erase.mpr ⟨ef,full⟩), insert_erase empty]
  have sum : 6*M.card ≤ ∑ S ∈ M, S.card := by
    have h := sum_le_sum (s:=M) (f:=fun _ => 6) (g:=Finset.card) (fun S hS =>
      hl S (mem_of_mem_erase (mem_of_mem_erase hS)) (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_of_mem_erase hS)).1))
    simpa [Nat.mul_comm] using h
  apply witness F (fun _ => 1) (by simp)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin,mul_one]
  have n0 : (∅ : Finset (Fin 12)) ∉ insert univ M := by simp [ef.symm,ne]
  rw [hsplit,card_insert_of_notMem n0,card_insert_of_notMem nu,sum_insert n0,sum_insert nu]
  simp only [card_empty,card_univ,Fintype.card_fin,zero_add]
  omega

-- With a unique five-set, one proper member of size at least seven
-- balances its one-unit deficit. Without such a member every nonempty
-- set contains the five-set: a six-set missing it would make a union
-- of size between seven and eleven.
lemma unique_five (F : Finset (Finset (Fin 12))) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (empty : ∅∈F) (full : univ∈F) (low : ∀ X ∈ F, X.Nonempty → 5 ≤ X.card)
    (S : Finset (Fin 12)) (sf : S∈F) (sc : S.card=5)
    (only : ∀ X ∈ F, X.card=5 → X=S) : ∃ i, F.card ≤ 2*(F.filter (i ∈ ·)).card := by
  have se : S ≠ ∅ := by intro h; simp [h] at sc
  have su : S ≠ univ := by intro h; simp [h] at sc
  have ue : (univ : Finset (Fin 12)) ≠ ∅ := univ_nonempty.ne_empty
  by_cases big : ∃ Y ∈ F, Y≠univ ∧ 7≤Y.card
  · obtain ⟨Y,yf,yu,yc⟩ := big
    have ye : Y≠∅ := by intro e; simp [e] at yc
    have ys : Y≠S := by intro e; rw [e,sc] at yc; omega
    let P := (((F.erase ∅).erase univ).erase S).erase Y
    have sm : S ∈ (F.erase ∅).erase univ := mem_erase.mpr ⟨su,mem_erase.mpr ⟨se,sf⟩⟩
    have ym : Y ∈ ((F.erase ∅).erase univ).erase S := mem_erase.mpr ⟨ys,mem_erase.mpr ⟨yu,mem_erase.mpr ⟨ye,yf⟩⟩⟩
    have allp : 6*P.card ≤ ∑ X ∈ P, X.card := by
      have bound (X) (h : X ∈ P) : 6 ≤ X.card := by
        simp only [P,mem_erase] at h
        have l := low X h.2.2.2.2 (nonempty_iff_ne_empty.mpr h.2.2.2.1)
        have ne := h.2.1
        by_contra! no
        exact ne (only X h.2.2.2.2 (by omega))
      have := sum_le_sum (s:=P) (f:=fun _ => 6) (g:=Finset.card) bound
      simpa [Nat.mul_comm] using this
    have pe : ∅∉P := by simp [P]
    have pu : univ∉P := by simp [P]
    have ps : S∉P := by simp [P]
    have py : Y∉P := notMem_erase _ _
    have split : F=insert ∅ (insert univ (insert S (insert Y P))) := by
      dsimp [P]; rw [insert_erase ym,insert_erase sm,insert_erase (mem_erase.mpr ⟨ue,full⟩),insert_erase empty]
    apply witness F (fun _ => 1) (by simp)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin,mul_one]
    rw [split]
    simp [pe,pu,ps,py,se.symm,su.symm,ue.symm,ye.symm,yu.symm,ys.symm,sc]
    omega
  · have all (X) (hX : X∈F) (ne : X.Nonempty) : S⊆X := by
      by_cases whole : X=univ
      · simp [whole]
      by_cases five : X.card=5
      · rw [only X hX five]
      have c := low X hX ne
      have upper : X.card<7 := by by_contra! no; exact big ⟨X,hX,whole,no⟩
      have six : X.card=6 := by omega
      by_contra no
      have sub : X ⊂ X∪S := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,fun eq => by
        have h : S ⊆ X∪S := subset_union_right
        rw [←eq] at h
        exact no h⟩
      have high := card_lt_card sub
      have cap := card_union_le X S
      have proper : X∪S≠univ := by intro eq; rw [eq] at cap; simp [six,sc] at cap
      exact big ⟨X∪S,closed _ hX _ sf,proper,by omega⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr se
    have subset : F.erase ∅ ⊆ F.filter (i∈·) := by
      intro X hX
      exact mem_filter.mpr ⟨mem_of_mem_erase hX,all X (mem_of_mem_erase hX) (nonempty_iff_ne_empty.mpr (mem_erase.mp hX).1) hi⟩
    have h := card_le_card subset
    have p : 0 < (F.erase ∅).card := card_pos.mpr ⟨S,mem_erase.mpr ⟨se,sf⟩⟩
    have eq := card_erase_add_one empty
    exact ⟨i,by omega⟩

lemma twelve (h₃ : H1) (h₄ : H2) (h₅ : H3) (F : Finset (Finset (Fin 12)))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (empty : ∅ ∈ F) (full : univ ∈ F)
    (at3 : ∀ S ∈ F, S.Nonempty → 3 ≤ S.card) : ∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  have bump (k : ℕ) (bound : ∀ S ∈ F, S.Nonempty → k ≤ S.card)
      (no : ¬ ∃ S ∈ F, S.card = k) (S) (hS : S ∈ F) (hne : S.Nonempty) : k + 1 ≤ S.card := by
    have := bound S hS hne
    have diff : S.card ≠ k := fun eq => no ⟨S, hS, eq⟩
    omega
  by_cases three : ∃ S ∈ F, S.card = 3
  · exact h₃ F closed empty full three at3
  have at4 := bump 3 at3 three
  by_cases four : ∃ S ∈ F, S.card = 4
  · exact h₄ F closed empty full four at4
  have at5 := bump 4 at4 four
  by_cases five : ∃ S ∈ F, S.card = 5
  · obtain ⟨S, sf, sc⟩ := five
    by_cases another : ∃ T ∈ F, T.card = 5 ∧ T ≠ S
    · obtain ⟨T, tf, tc, ts⟩ := another
      exact h₅ F closed empty full ⟨S, sf, T, tf, ts.symm, sc, tc⟩ at5
    · exact unique_five F closed empty full at5 S sf sc (fun X hX c => by
        by_contra h
        exact another ⟨X, hX, c, h⟩)
  exact large_members F empty full (bump 5 at5 five)

/-- At most twelve points: repeat coordinates through `i ↦ i % m`. -/
lemma up_to_twelve (h₃ : H1) (h₄ : H2) (h₅ : H3) {m : ℕ} (hm : 0 < m) (hm12 : m ≤ 12)
    (F : Finset (Finset (Fin m))) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (empty : ∅ ∈ F)
    (full : univ ∈ F) (at3 : ∀ S ∈ F, S.Nonempty → 3 ≤ S.card) :
    ∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  let f (i : Fin 12) : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
  let g (j : Fin m) : Fin 12 := ⟨j.val, j.isLt.trans_le hm12⟩
  have fg (j : Fin m) : f (g j) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have ginj : Function.Injective g := fun a b h => by rw [← fg a, ← fg b, h]
  let pull (S : Finset (Fin m)) := univ.filter (fun i : Fin 12 => f i ∈ S)
  have pmem (S : Finset (Fin m)) (i : Fin 12) : i ∈ pull S ↔ f i ∈ S := by simp [pull]
  have inj : Function.Injective pull := by
    intro X Y eq
    ext j
    rw [← fg j, ← pmem X, ← pmem Y, eq]
  obtain ⟨i, hi⟩ := twelve h₃ h₄ h₅ (F.image pull)
    (by
      intro U hU V hV
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hV
      refine mem_image.mpr ⟨X ∪ Y, closed X hX Y hY, ?_⟩
      ext i; simp [pull])
    (mem_image.mpr ⟨∅, empty, by simp [pull]⟩)
    (mem_image.mpr ⟨univ, full, by simp [pull]⟩)
    (by
      intro U hU hne
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨i, hi⟩ := hne
      refine (at3 X hX ⟨f i, (pmem X i).mp hi⟩).trans ?_
      exact card_le_card_of_injOn g
        (fun j hj => mem_coe.mpr ((pmem X (g j)).mpr (by rw [fg]; exact mem_coe.mp hj))) ginj.injOn)
  refine ⟨f i, ?_⟩
  have e : (F.image pull).filter (i ∈ ·) = (F.filter (f i ∈ ·)).image pull := by
    rw [filter_image]
    congr 1
    exact filter_congr (fun X _ => pmem X i)
  rwa [e, card_image_of_injective _ inj, card_image_of_injective _ inj] at hi

/-- A family closed under unions and intersections has an abundant coordinate. -/
lemma inter_closed {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hI : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) : ∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  obtain ⟨A₀, hA₀, n₀⟩ := hne
  obtain ⟨M, hMG, hmin⟩ := exists_min_image (F.filter Finset.Nonempty) card
    ⟨A₀, mem_filter.mpr ⟨hA₀, n₀⟩⟩
  obtain ⟨hMF, a, haM⟩ := mem_filter.mp hMG
  have disj (A) (hA : A ∈ F) (ha : a ∉ A) : Disjoint A M := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hn
    have h := hmin (A ∩ M) (mem_filter.mpr ⟨hI A hA M hMF, nonempty_iff_ne_empty.mpr hn⟩)
    have e := eq_of_subset_of_card_le inter_subset_right h
    exact ha (mem_inter.mp (e.symm ▸ haM : a ∈ A ∩ M)).1
  have le : (F.filter (a ∉ ·)).card ≤ (F.filter (a ∈ ·)).card := by
    apply card_le_card_of_injOn (fun A => A ∪ M)
    · intro A hA
      obtain ⟨hAF, _⟩ := mem_filter.mp (mem_coe.mp hA)
      exact mem_coe.mpr (mem_filter.mpr ⟨hU A hAF M hMF, mem_union_right _ haM⟩)
    · intro A hA B hB eq
      obtain ⟨hAF, haA⟩ := mem_filter.mp (mem_coe.mp hA)
      obtain ⟨hBF, haB⟩ := mem_filter.mp (mem_coe.mp hB)
      have h : (A ∪ M) \ M = (B ∪ M) \ M := congrArg (· \ M) eq
      rwa [union_sdiff_cancel_right (disj A hAF haA), union_sdiff_cancel_right (disj B hBF haB)] at h
  have s := card_filter_add_card_filter_not (s := F) (a ∈ ·)
  exact ⟨a, by omega⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m r F hm10 hr hcap hupper hempty huniv huc hmin3 hsubhalf hsup hsep hinjM hodd
    htriples hquads hrefl hpair henv ht hfc avg
  by_cases hm12 : m ≤ 12
  · exact up_to_twelve h1 h2 h3 (by omega) hm12 F huc hempty huniv hmin3
  by_cases hI : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  · exact inter_closed F huc hI ⟨Finset.univ, huniv, ⟨⟨0, by omega⟩, Finset.mem_univ _⟩⟩
  have hnI : ∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F := by
    by_contra h
    exact hI (fun A hA B hB => by
      by_contra hAB
      exact h ⟨A, hA, B, hB, hAB⟩)
  exact h4 m r F (by omega) hr hcap hupper hempty huniv huc hmin3 hsubhalf
    (fun hm => hsup (by omega)) hsep hinjM hodd htriples hquads hrefl hpair henv ht hfc avg hnI

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

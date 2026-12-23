import OMAStatements.S_opg_splitting_a_digraph_with_minimum_outdegree_constraints
import Mathlib

/-!
# Splitting a digraph: `d ≤ 1` proved, reduction to out-regular digraphs for `d ≥ 2`

Alon's problem asks, for every `d`, for some `f(d)` such that every loopless digraph of minimum
outdegree at least `f(d)` splits into two nonempty classes, each inducing minimum outdegree at
least `d`. This reduction proves the cases `d ≤ 1` outright and, for `d ≥ 2`, reduces the
problem to digraphs in which every vertex has outdegree exactly `f`.

* `d = 0`: take `f = 1` and a single vertex as one class.
* `d = 1` (Thomassen's theorem, `f(1) = 3`), proved here in full. Pass to an exactly-3-out
  subdigraph and show by strong induction on the number of vertices that it has two disjoint
  nonempty *closed* vertex sets (every vertex of the set has an out-neighbour inside it). The
  induction step follows Thomassen's argument in the form of Bucić's Lemma 2.1: a digon and the
  rest of the vertex set are both closed; an arc `u → v` whose ends have no common in-neighbour
  is contracted and closed sets lift back; a source is deleted; otherwise every in-degree is 3,
  and the children of a vertex and its three parents give two disjoint closed sets. A maximal
  closed set containing one of them and avoiding the other yields the partition.
* `d ≥ 2`: out-regularisation. If `f` works for digraphs whose outdegrees all equal `f`, it
  works for minimum outdegree at least `f`: keep exactly `f` out-arcs at every vertex, split the
  resulting spanning subdigraph, and note that induced outdegrees only grow when the deleted
  arcs are restored.

Hypotheses (out-regular form, the only open part):
* `H1`: the case `d = 2`.
* `H2`: the cases `d ≥ 3`.
-/

open Finset

namespace OMA.SplitThomassen

variable {V : Type} [DecidableEq V]

/-- `X` is closed for the out-neighbourhood map `T`: every vertex of `X` has an
out-neighbour in `X`. -/
private def Closed (T : V → Finset V) (X : Finset V) : Prop := ∀ x ∈ X, ∃ y ∈ X, y ∈ T x

/-- `T` is an exactly-3-out loopless digraph on the vertex set `S`. -/
private def Good (S : Finset V) (T : V → Finset V) : Prop :=
  ∀ x ∈ S, T x ⊆ S ∧ x ∉ T x ∧ (T x).card = 3

/-- Two disjoint nonempty closed vertex sets inside `S`. -/
private def Two (S : Finset V) (T : V → Finset V) : Prop :=
  ∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
    Closed T X ∧ Closed T Y

/-- A digon together with the rest of the vertex set. -/
lemma two_of_digon {S : Finset V} {T : V → Finset V} (hG : Good S T) {x y : V}
    (hx : x ∈ S) (hxy : y ∈ T x) (hyx : x ∈ T y) : Two S T := by
  obtain ⟨hTx, -, -⟩ := hG x hx
  have hy : y ∈ S := hTx hxy
  have key : ∀ z ∈ S, (T z \ {x, y}).Nonempty := by
    intro z hz
    obtain ⟨-, -, hcz⟩ := hG z hz
    have h1 : (T z).card - ({x, y} : Finset V).card ≤ (T z \ {x, y}).card :=
      Finset.le_card_sdiff _ _
    have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [← Finset.card_pos]
    omega
  refine ⟨{x, y}, S \ {x, y}, ?_, Finset.sdiff_subset, Finset.disjoint_sdiff, ⟨x, by simp⟩,
    ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h
    · rw [h]; exact hx
    · rw [h]; exact hy
  · obtain ⟨w, hw⟩ := key x hx
    rw [Finset.mem_sdiff] at hw
    exact ⟨w, Finset.mem_sdiff.2 ⟨hTx hw.1, hw.2⟩⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h
    · exact ⟨y, by simp, by rw [h]; exact hxy⟩
    · exact ⟨x, by simp, by rw [h]; exact hyx⟩
  · intro z hz
    have hzS := (Finset.mem_sdiff.1 hz).1
    obtain ⟨w, hw⟩ := key z hzS
    rw [Finset.mem_sdiff] at hw
    exact ⟨w, Finset.mem_sdiff.2 ⟨(hG z hzS).1 hw.1, hw.2⟩, hw.1⟩

/-- Deleting a vertex of in-degree zero. -/
lemma two_of_delete {S : Finset V} {T : V → Finset V} (hG : Good S T) {v : V} (hv : v ∈ S)
    (hnot : ∀ x ∈ S, v ∉ T x)
    (ih : ∀ S' : Finset V, S'.card < S.card → S'.Nonempty → Good S' T → Two S' T) :
    Two S T := by
  have hG' : Good (S.erase v) T := by
    intro x hx
    have hxS := Finset.mem_of_mem_erase hx
    obtain ⟨h1, h2, h3⟩ := hG x hxS
    refine ⟨fun z hz => Finset.mem_erase.2 ⟨?_, h1 hz⟩, h2, h3⟩
    rintro rfl
    exact hnot x hxS hz
  have hne : (S.erase v).Nonempty := by
    obtain ⟨h1, h2, h3⟩ := hG v hv
    have : (T v).Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨w, hw⟩ := this
    refine ⟨w, Finset.mem_erase.2 ⟨?_, h1 hw⟩⟩
    rintro rfl
    exact h2 hw
  obtain ⟨X, Y, hX, hY, hd, hXn, hYn, hXc, hYc⟩ :=
    ih _ (Finset.card_erase_lt_of_mem hv) hne hG'
  exact ⟨X, Y, hX.trans (Finset.erase_subset _ _), hY.trans (Finset.erase_subset _ _), hd, hXn,
    hYn, hXc, hYc⟩

/-- Contracting an arc `u → v` that has no witness (no common in-neighbour of `u` and `v`). -/
lemma two_of_contract {S : Finset V} {T : V → Finset V} (hG : Good S T)
    (hnd : ∀ x ∈ S, ∀ y ∈ T x, x ∉ T y)
    {u v : V} (hu : u ∈ S) (huv : v ∈ T u) (hw : ∀ w ∈ S, ¬ (u ∈ T w ∧ v ∈ T w))
    (ih : ∀ (S' : Finset V) (T' : V → Finset V), S'.card < S.card → S'.Nonempty →
      Good S' T' → Two S' T') :
    Two S T := by
  obtain ⟨hTu, huu, -⟩ := hG u hu
  have hvS : v ∈ S := hTu huv
  have hvu : v ≠ u := by
    rintro rfl
    exact huu huv
  have hvTv : u ∉ T v := hnd u hu v huv
  obtain ⟨f, hf⟩ : ∃ f : V → V, ∀ a, f a = if a = u then v else a := ⟨_, fun a => rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : V → Finset V, ∀ y, T' y = if y = v then T v else (T y).image f :=
    ⟨_, fun y => rfl⟩
  have hG' : Good (S.erase u) T' := by
    intro y hy
    have hyS := Finset.mem_of_mem_erase hy
    obtain ⟨h1, h2, h3⟩ := hG y hyS
    by_cases hyv : y = v
    · rw [hT', if_pos hyv, hyv]
      obtain ⟨g1, g2, g3⟩ := hG v hvS
      refine ⟨fun z hz => Finset.mem_erase.2 ⟨?_, g1 hz⟩, g2, g3⟩
      rintro rfl
      exact hvTv hz
    · rw [hT', if_neg hyv]
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
        rw [hf]
        by_cases hau : a = u
        · rw [if_pos hau]; exact Finset.mem_erase.2 ⟨hvu, hvS⟩
        · rw [if_neg hau]; exact Finset.mem_erase.2 ⟨hau, h1 ha⟩
      · intro hz
        obtain ⟨a, ha, hfa⟩ := Finset.mem_image.1 hz
        rw [hf] at hfa
        by_cases hau : a = u
        · rw [if_pos hau] at hfa; exact hyv hfa.symm
        · rw [if_neg hau] at hfa; rw [hfa] at ha; exact h2 ha
      · rw [Finset.card_image_of_injOn]
        · exact h3
        · intro a ha b hb hab
          simp only [Finset.mem_coe] at ha hb
          rw [hf, hf] at hab
          by_cases hau : a = u
          · by_cases hbu : b = u
            · rw [hau, hbu]
            · rw [if_pos hau, if_neg hbu] at hab
              exfalso
              rw [hau] at ha
              rw [← hab] at hb
              exact hw y hyS ⟨ha, hb⟩
          · by_cases hbu : b = u
            · rw [if_neg hau, if_pos hbu] at hab
              exfalso
              rw [hbu] at hb
              rw [hab] at ha
              exact hw y hyS ⟨hb, ha⟩
            · rw [if_neg hau, if_neg hbu] at hab
              exact hab
  have hne : (S.erase u).Nonempty := ⟨v, Finset.mem_erase.2 ⟨hvu, hvS⟩⟩
  obtain ⟨X, Y, hX, hY, hd, hXn, hYn, hXc, hYc⟩ :=
    ih _ T' (Finset.card_erase_lt_of_mem hu) hne hG'
  have lift : ∀ Z : Finset V, Z ⊆ S.erase u → Closed T' Z →
      Closed T (if v ∈ Z then insert u Z else Z) := by
    intro Z _ hZc
    by_cases hvZ : v ∈ Z
    · rw [if_pos hvZ]
      intro x hx
      rcases Finset.mem_insert.1 hx with hxu | hx
      · rw [hxu]; exact ⟨v, Finset.mem_insert_of_mem hvZ, huv⟩
      · obtain ⟨y, hyZ, hy⟩ := hZc x hx
        by_cases hxv : x = v
        · rw [hT', if_pos hxv] at hy
          exact ⟨y, Finset.mem_insert_of_mem hyZ, by rw [hxv]; exact hy⟩
        · rw [hT', if_neg hxv] at hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          rw [hf] at hyZ
          by_cases hzu : z = u
          · exact ⟨z, by rw [hzu]; exact Finset.mem_insert_self _ _, hz⟩
          · rw [if_neg hzu] at hyZ
            exact ⟨z, Finset.mem_insert_of_mem hyZ, hz⟩
    · rw [if_neg hvZ]
      intro x hx
      obtain ⟨y, hyZ, hy⟩ := hZc x hx
      have hxv : x ≠ v := by
        rintro rfl
        exact hvZ hx
      rw [hT', if_neg hxv] at hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rw [hf] at hyZ
      by_cases hzu : z = u
      · rw [if_pos hzu] at hyZ; exact absurd hyZ hvZ
      · rw [if_neg hzu] at hyZ; exact ⟨z, hyZ, hz⟩
  have sub : ∀ Z : Finset V, Z ⊆ S.erase u → (if v ∈ Z then insert u Z else Z) ⊆ S := by
    intro Z hZ
    by_cases hvZ : v ∈ Z
    · rw [if_pos hvZ]
      exact Finset.insert_subset hu (hZ.trans (Finset.erase_subset _ _))
    · rw [if_neg hvZ]
      exact hZ.trans (Finset.erase_subset _ _)
  have nonemp : ∀ Z : Finset V, Z.Nonempty → (if v ∈ Z then insert u Z else Z).Nonempty := by
    intro Z hZ
    by_cases hvZ : v ∈ Z
    · rw [if_pos hvZ]; exact Finset.insert_nonempty _ _
    · rw [if_neg hvZ]; exact hZ
  have huX : u ∉ X := fun h => (Finset.mem_erase.1 (hX h)).1 rfl
  have huY : u ∉ Y := fun h => (Finset.mem_erase.1 (hY h)).1 rfl
  refine ⟨_, _, sub X hX, sub Y hY, ?_, nonemp X hXn, nonemp Y hYn, lift X hX hXc,
    lift Y hY hYc⟩
  by_cases hvX : v ∈ X
  · by_cases hvY : v ∈ Y
    · exact absurd hvY (Finset.disjoint_left.1 hd hvX)
    · rw [if_pos hvX, if_neg hvY]
      exact Finset.disjoint_insert_left.2 ⟨huY, hd⟩
  · by_cases hvY : v ∈ Y
    · rw [if_neg hvX, if_pos hvY]
      exact Finset.disjoint_insert_right.2 ⟨huX, hd⟩
    · rw [if_neg hvX, if_neg hvY]
      exact hd

/-- A finite nonempty set in which every vertex has an in-neighbour contains a nonempty
closed set. -/
lemma conv_closed (T : V → Finset V) : ∀ (n : ℕ) (X : Finset V), X.card = n → X.Nonempty →
    (∀ x ∈ X, ∃ y ∈ X, x ∈ T y) → (∀ x ∈ X, x ∉ T x) →
    ∃ Z ⊆ X, Z.Nonempty ∧ Closed T Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hcard hne hrev hirr
    by_cases hc : Closed T X
    · exact ⟨X, Finset.Subset.refl _, hne, hc⟩
    · unfold Closed at hc
      push Not at hc
      obtain ⟨x, hx, hno⟩ := hc
      obtain ⟨p, hp, hxp⟩ := hrev x hx
      have hpx : p ≠ x := by
        rintro rfl
        exact hirr p hx hxp
      have hr : ∀ y ∈ X.erase x, ∃ q ∈ X.erase x, y ∈ T q := by
        intro y hy
        obtain ⟨q, hq, hyq⟩ := hrev y (Finset.mem_of_mem_erase hy)
        refine ⟨q, Finset.mem_erase.2 ⟨?_, hq⟩, hyq⟩
        rintro rfl
        exact hno y (Finset.mem_of_mem_erase hy) hyq
      have hi : ∀ y ∈ X.erase x, y ∉ T y := fun y hy => hirr y (Finset.mem_of_mem_erase hy)
      obtain ⟨Z, hZ, hZn, hZc⟩ := ih _ (hcard ▸ Finset.card_erase_lt_of_mem hx) (X.erase x) rfl
        ⟨p, Finset.mem_erase.2 ⟨hpx, hp⟩⟩ hr hi
      exact ⟨Z, hZ.trans (Finset.erase_subset _ _), hZn, hZc⟩

/-- Three vertices, each with an in-neighbour among them and no digon: they form a closed
set (a directed triangle). -/
lemma three_closed (T : V → Finset V) (P : Finset V) (h3 : P.card = 3)
    (par : ∀ q ∈ P, ∃ w ∈ P, q ∈ T w) (irr : ∀ q ∈ P, q ∉ T q)
    (nd : ∀ q ∈ P, ∀ w ∈ P, w ∈ T q → q ∉ T w) : Closed T P := by
  intro p hp
  by_contra hcon
  push Not at hcon
  have hQ : (P.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, h3]
  obtain ⟨b, c, hbc, hQe⟩ := Finset.card_eq_two.1 hQ
  have hb : b ∈ P.erase p := by rw [hQe]; simp
  have hc : c ∈ P.erase p := by rw [hQe]; simp
  have hall : ∀ w ∈ P.erase p, w = b ∨ w = c := by
    intro w hw
    rw [hQe] at hw
    simpa using hw
  have key : ∀ y ∈ P.erase p, ∀ z ∈ P.erase p, (∀ w ∈ P.erase p, w = y ∨ w = z) →
      y ∈ T z := by
    intro y hy z _ hyz
    obtain ⟨w, hw, hyw⟩ := par y (Finset.mem_of_mem_erase hy)
    have hwp : w ≠ p := by
      rintro rfl
      exact hcon y (Finset.mem_of_mem_erase hy) hyw
    rcases hyz w (Finset.mem_erase.2 ⟨hwp, hw⟩) with h | h
    · rw [h] at hyw
      exact absurd hyw (irr y (Finset.mem_of_mem_erase hy))
    · rw [h] at hyw
      exact hyw
  have h1 := key b hb c hc hall
  have h2 := key c hc b hb (fun w hw => (hall w hw).symm)
  exact nd c (Finset.mem_of_mem_erase hc) b (Finset.mem_of_mem_erase hb) h1 h2

/-- Thomassen's theorem in the closed-set form: an exactly-3-out loopless digraph on a
nonempty finite vertex set has two disjoint nonempty closed sets. -/
theorem two_main : ∀ (n : ℕ) (S : Finset V) (T : V → Finset V), S.card = n → S.Nonempty →
    Good S T → Two S T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S T hcard hne hG
  have ih' : ∀ (S' : Finset V) (T' : V → Finset V), S'.card < S.card → S'.Nonempty →
      Good S' T' → Two S' T' :=
    fun S' T' hlt hne' hG' => ih _ (hcard ▸ hlt) S' T' rfl hne' hG'
  by_cases hdig : ∃ x ∈ S, ∃ y ∈ T x, x ∈ T y
  · obtain ⟨x, hx, y, hxy, hyx⟩ := hdig
    exact two_of_digon hG hx hxy hyx
  push Not at hdig
  by_cases hwit : ∃ u ∈ S, ∃ v ∈ T u, ∀ w ∈ S, ¬ (u ∈ T w ∧ v ∈ T w)
  · obtain ⟨u, hu, v, huv, hw⟩ := hwit
    exact two_of_contract hG hdig hu huv hw ih'
  push Not at hwit
  by_cases hsrc : ∃ v ∈ S, ∀ x ∈ S, v ∉ T x
  · obtain ⟨v, hv, hnot⟩ := hsrc
    exact two_of_delete hG hv hnot (fun S' hlt hne' hG' => ih' S' T hlt hne' hG')
  push Not at hsrc
  obtain ⟨R, hR⟩ : ∃ R : V → Finset V, ∀ y, R y = S.filter (fun x => y ∈ T x) :=
    ⟨_, fun y => rfl⟩
  have hmemR : ∀ x y, x ∈ R y ↔ x ∈ S ∧ y ∈ T x := fun x y => by
    rw [hR, Finset.mem_filter]
  have hR3 : ∀ y ∈ S, 3 ≤ (R y).card := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := hsrc y hy
    obtain ⟨b, hb, hab, hyb⟩ := hwit a ha y hya
    obtain ⟨c, hc, hbc, hyc⟩ := hwit b hb y hyb
    have hab' : a ≠ b := by
      intro h
      rw [h] at hab
      exact (hG b hb).2.1 hab
    have hbc' : b ≠ c := by
      intro h
      rw [h] at hbc
      exact (hG c hc).2.1 hbc
    have hac' : a ≠ c := by
      intro h
      rw [← h] at hbc
      exact hdig a ha b hbc hab
    have hsub : ({a, b, c} : Finset V) ⊆ R y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h, hmemR]; exact ⟨ha, hya⟩
      · rw [h, hmemR]; exact ⟨hb, hyb⟩
      · rw [h, hmemR]; exact ⟨hc, hyc⟩
    have h3 : ({a, b, c} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, c, hab', hac', hbc', rfl⟩
    calc 3 = ({a, b, c} : Finset V).card := h3.symm
      _ ≤ (R y).card := Finset.card_le_card hsub
  have hsum : ∑ y ∈ S, (R y).card = ∑ x ∈ S, (T x).card := by
    have e1 : ∀ y, (R y).card = ∑ x ∈ S, if y ∈ T x then 1 else 0 := by
      intro y
      rw [hR, Finset.card_filter]
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hG x hx).1]
  have hT3sum : ∑ x ∈ S, (T x).card = ∑ _x ∈ S, 3 :=
    Finset.sum_congr rfl (fun x hx => (hG x hx).2.2)
  have hR3eq : ∀ y ∈ S, (R y).card = 3 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hne3⟩ := hcon
    have hlt : ∑ _z ∈ S, 3 < ∑ z ∈ S, (R z).card :=
      Finset.sum_lt_sum (fun z hz => hR3 z hz) ⟨y, hy, lt_of_le_of_ne (hR3 y hy) (Ne.symm hne3)⟩
    rw [hsum, hT3sum] at hlt
    exact lt_irrefl _ hlt
  have hGR : Good S R := by
    intro y hy
    refine ⟨?_, ?_, hR3eq y hy⟩
    · rw [hR]; exact Finset.filter_subset _ _
    · rw [hmemR]; exact fun h => (hG y hy).2.1 h.2
  have hdigR : ∀ x ∈ S, ∀ y ∈ R x, x ∉ R y := by
    intro x _ y hy h
    rw [hmemR] at hy h
    exact hdig y hy.1 x hy.2 h.2
  by_cases hwitR : ∃ u ∈ S, ∃ v ∈ R u, ∀ w ∈ S, ¬ (u ∈ R w ∧ v ∈ R w)
  · obtain ⟨u, hu, v, huv, hw⟩ := hwitR
    obtain ⟨X, Y, hX, hY, hd, hXn, hYn, hXc, hYc⟩ := two_of_contract hGR hdigR hu huv hw ih'
    have rc : ∀ Z : Finset V, Closed R Z → ∀ x ∈ Z, ∃ y ∈ Z, x ∈ T y := by
      intro Z hZc x hx
      obtain ⟨y, hy, hyx⟩ := hZc x hx
      exact ⟨y, hy, ((hmemR y x).1 hyx).2⟩
    have irr : ∀ Z : Finset V, Z ⊆ S → ∀ x ∈ Z, x ∉ T x :=
      fun Z hZ x hx => (hG x (hZ hx)).2.1
    obtain ⟨X', hX', hX'n, hX'c⟩ := conv_closed T _ X rfl hXn (rc X hXc) (irr X hX)
    obtain ⟨Y', hY', hY'n, hY'c⟩ := conv_closed T _ Y rfl hYn (rc Y hYc) (irr Y hY)
    exact ⟨X', Y', hX'.trans hX, hY'.trans hY,
      Finset.disjoint_of_subset_left hX' (Finset.disjoint_of_subset_right hY' hd),
      hX'n, hY'n, hX'c, hY'c⟩
  push Not at hwitR
  obtain ⟨x, hx⟩ := hne
  refine ⟨R x, T x, (hGR x hx).1, (hG x hx).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hy hy'
    rw [hmemR] at hy
    exact hdig x hx y hy' hy.2
  · rw [← Finset.card_pos, hR3eq x hx]; omega
  · rw [← Finset.card_pos, (hG x hx).2.2]; omega
  · apply three_closed T (R x) (hR3eq x hx)
    · intro q hq
      have hq' := (hmemR q x).1 hq
      obtain ⟨w, hwS, hqw, hxw⟩ := hwit q hq'.1 x hq'.2
      exact ⟨w, (hmemR w x).2 ⟨hwS, hxw⟩, hqw⟩
    · intro q hq
      exact (hG q ((hmemR q x).1 hq).1).2.1
    · intro q hq w _ hwq
      exact hdig q ((hmemR q x).1 hq).1 w hwq
  · intro c hc
    obtain ⟨w, _, hcw, hxw⟩ := hwitR c ((hG x hx).1 hc) x ((hmemR x c).2 ⟨hx, hc⟩)
    exact ⟨w, ((hmemR x w).1 hxw).2, ((hmemR c w).1 hcw).2⟩

/-- Thomassen's theorem `f(1) = 3`: the splitting statement. -/
theorem split_three (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (D : Digraph W) [DecidableRel D.Adj]
    (hl : ∀ v, ¬ D.Adj v v) (hd : ∀ v, 3 ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) :
    ∃ A : Finset W, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, 1 ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, 1 ≤ (Aᶜ.filter (fun w => D.Adj v w)).card) := by
  have hT : ∀ v, ∃ t ⊆ Finset.univ.filter (fun w => D.Adj v w), t.card = 3 :=
    fun v => Finset.exists_subset_card_eq (hd v)
  choose T hTsub hTcard using hT
  have hTadj : ∀ v w, w ∈ T v → D.Adj v w := fun v w h => (Finset.mem_filter.1 (hTsub v h)).2
  have hG : Good Finset.univ T :=
    fun x _ => ⟨Finset.subset_univ _, fun h => hl x (hTadj x x h), hTcard x⟩
  obtain ⟨X, Y, -, -, hXY, hXn, hYn, hXc, hYc⟩ :=
    two_main _ Finset.univ T rfl Finset.univ_nonempty hG
  have hYmem : Y ∈ (Finset.univ : Finset (Finset W)).filter
      (fun B => Y ⊆ B ∧ Disjoint B X ∧ ∀ x ∈ B, ∃ y ∈ B, D.Adj x y) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.Subset.refl _, hXY.symm, ?_⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hYc x hx
    exact ⟨y, hy, hTadj x y hxy⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨Y, hYmem⟩
  obtain ⟨-, hYB, hBX, hBc⟩ := Finset.mem_filter.1 hB
  refine ⟨Bᶜ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hXn
    exact ⟨x, Finset.mem_compl.2 (fun h => Finset.disjoint_left.1 hBX h hx)⟩
  · rw [compl_compl]
    obtain ⟨y, hy⟩ := hYn
    exact ⟨y, hYB hy⟩
  · intro v hv
    by_contra hcon
    push Not at hcon
    have h0 : ∀ w, D.Adj v w → w ∈ B := by
      intro w hvw
      by_contra hwB
      have : w ∈ Bᶜ.filter (fun w => D.Adj v w) :=
        Finset.mem_filter.2 ⟨Finset.mem_compl.2 hwB, hvw⟩
      have := Finset.card_pos.2 ⟨w, this⟩
      omega
    have hvB : v ∉ B := Finset.mem_compl.1 hv
    have hvX : v ∉ X := by
      intro hvX
      obtain ⟨y, hyX, hy⟩ := hXc v hvX
      exact Finset.disjoint_left.1 hBX (h0 y (hTadj v y hy)) hyX
    have hins : insert v B ∈ (Finset.univ : Finset (Finset W)).filter
        (fun B => Y ⊆ B ∧ Disjoint B X ∧ ∀ x ∈ B, ∃ y ∈ B, D.Adj x y) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hYB.trans (Finset.subset_insert _ _),
        Finset.disjoint_insert_left.2 ⟨hvX, hBX⟩, ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with hxv | hxB
      · have hpos : 0 < (Finset.univ.filter (fun w => D.Adj v w)).card := by
          have := hd v; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
        have hvw : D.Adj v w := (Finset.mem_filter.1 hw).2
        exact ⟨w, Finset.mem_insert_of_mem (h0 w hvw), by rw [hxv]; exact hvw⟩
      · obtain ⟨y, hy, hxy⟩ := hBc x hxB
        exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hvB] at this
    omega
  · intro v hv
    rw [compl_compl] at hv ⊢
    obtain ⟨y, hy, hvy⟩ := hBc v hv
    exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hvy⟩⟩

end OMA.SplitThomassen

namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R4

/-- The case `d = 2`, for digraphs in which every outdegree equals `f`. -/
def H1 : Prop :=
  ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => D.Adj v w)).card = f) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, 2 ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, 2 ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

/-- The cases `d ≥ 3`, for digraphs in which every outdegree equals `f`. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => D.Adj v w)).card = f) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

section Basic

/-- Out-regularisation: a value of `f` that works for out-regular digraphs works in general. -/
theorem regularise (d f : ℕ)
    (hreg : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      (∀ v, (Finset.univ.filter (fun w => D.Adj v w)).card = f) →
      ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
        (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
        (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      (∀ v, f ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) →
      ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
        (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
        (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card) := by
  intro V _ _ _ D _ hl hf
  have hT : ∀ v, ∃ t ⊆ Finset.univ.filter (fun w => D.Adj v w), t.card = f :=
    fun v => Finset.exists_subset_card_eq (hf v)
  choose T hTsub hTcard using hT
  have hTadj : ∀ v w, w ∈ T v → D.Adj v w := fun v w h => (Finset.mem_filter.1 (hTsub v h)).2
  let E : Digraph V := ⟨fun v w => w ∈ T v⟩
  have : DecidableRel E.Adj := fun v w => inferInstanceAs (Decidable (w ∈ T v))
  have hEl : ∀ v, ¬ E.Adj v v := fun v h => hl v (hTadj v v h)
  have hEc : ∀ v, (Finset.univ.filter (fun w => E.Adj v w)).card = f := by
    intro v
    have : Finset.univ.filter (fun w => E.Adj v w) = T v := by
      ext w; simp [E]
    rw [this, hTcard v]
  obtain ⟨A, hA, hAc, h1, h2⟩ := hreg V E hEl hEc
  have hmono : ∀ (B : Finset V) (v : V),
      (B.filter (fun w => E.Adj v w)).card ≤ (B.filter (fun w => D.Adj v w)).card := by
    intro B v
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hTadj v w hw.2⟩
  exact ⟨A, hA, hAc, fun v hv => (h1 v hv).trans (hmono A v),
    fun v hv => (h2 v hv).trans (hmono Aᶜ v)⟩

end Basic

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_splitting_a_digraph_with_minimum_outdegree_constraints.main := by
  intro h1 h2 d
  rcases d with _ | _ | _ | d
  · refine ⟨1, ?_⟩
    intro V _ _ hne D _ hl hf
    obtain ⟨v⟩ := hne
    have hpos : 0 < (Finset.univ.filter (fun w => D.Adj v w)).card := hf v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hvw : D.Adj v w := (Finset.mem_filter.mp hw).2
    refine ⟨{v}, Finset.singleton_nonempty v, ⟨w, ?_⟩, fun _ _ => Nat.zero_le _,
      fun _ _ => Nat.zero_le _⟩
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    subst h
    exact hl _ hvw
  · exact ⟨3, fun V _ _ _ D _ hl hd => OMA.SplitThomassen.split_three V D hl hd⟩
  · obtain ⟨f, hf⟩ := h1
    exact ⟨f, regularise 2 f hf⟩
  · obtain ⟨f, hf⟩ := h2 (d + 3) (by omega)
    exact ⟨f, regularise (d + 3) f hf⟩

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R4

import OMAStatements.S_mo_382345
import Mathlib

/-!
# Two convex prototiles: a reduction to a disk census and the sparse case

Credit: @damred

Source: https://mathoverflow.net/questions/382345 . The registered problem concerns
infinitely many tiles, not positive density. The two remaining hypotheses below
are explicitly separated; this file does not prove a side bound unconditionally.

The geometric census H1 asks for corner multiplicities at vertices in a Euclidean
disk, with only linear boundary error. Under that census, our core argument proves
that once the first polygon has sufficiently many sides, the number of its copies
meeting a radius-R disk is O(R+1). H2 isolates exactly the remaining sparse case.

The finite-signature argument controls *all* shapes and allows arbitrarily sharp
corners. Dickson's and Higman's lemmas give the reverse-inclusion well-quasi-order
on upper sets in N^m (a form of Maclagan's theorem). Finitely many replacements
of the second polygon's angle vector then suffice to retain all full-vertex and
one-corner inequalities and create a uniform positive margin. At a vertex with
two or more large-polygon corners the nonnegative companion angles automatically
give a margin. If the companion has at least six sides, regularized angles suffice.
Summing the resulting charges and retaining the boundary error gives linear growth.

Related public groundwork: the 2026-12-07 and 2026-12-08 notes by @jdnsjxhbsjdhj
on the mo-382345 problem board give a positive-density obstruction for regular
and near-regular large polygons via corner credits. The finite-signature step
here replaces that near-regularity assumption.
-/

namespace MO382345AngleCensus

private theorem finite_dominating {α : Type*} [PartialOrder α] [WellQuasiOrderedLE α]
    (s : Set α) : ∃ t : Finset α, (↑t : Set α) ⊆ s ∧ ∀ x ∈ s, ∃ y ∈ t, y ≤ x := by
  classical
  have hp := Set.isPWO_of_wellQuasiOrderedLE s
  have hf := (setOfPred_minimal_antichain (· ∈ s)).finite_of_partiallyWellOrderedOn
    (hp.mono (setOfPred_minimal_subset _))
  refine ⟨hf.toFinset, ?_, ?_⟩
  · intro x hx
    exact (hf.mem_toFinset.mp hx).1
  · intro x hx
    obtain ⟨y, hy, hm⟩ := hp.exists_le_minimal hx
    exact ⟨y, hf.mem_toFinset.mpr hm, hy⟩

private theorem boxes {m : ℕ} (g : Finset (Fin m → ℕ)) :
    ∃ B : Finset (Fin m → WithTop ℕ), ∀ x : (Fin m → ℕ), (∀ a ∈ g, ¬ a ≤ x) ↔ ∃ b ∈ B, (∀ j, (x j : WithTop ℕ) < b j) := by
  classical
  induction g using Finset.induction_on with
  | empty => exact ⟨{⊤}, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨B,hB⟩ := ih
    let cut (b : (Fin m → WithTop ℕ)) (j : Fin m) : (Fin m → WithTop ℕ) :=
      Function.update b j (min (b j) (a j : WithTop ℕ))
    refine ⟨(B ×ˢ Finset.univ).image (fun z => cut z.1 z.2), ?_⟩
    intro x
    simp only [Finset.forall_mem_insert, hB, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hna, b, hb, hx⟩
      obtain ⟨j,hj⟩ : ∃ j, x j < a j := by simpa [Pi.le_def] using hna
      refine ⟨cut b j, ⟨(b,j),hb,rfl⟩, fun i => ?_⟩
      by_cases h : i = j
      · subst i; simpa [cut] using lt_min (hx j) (WithTop.coe_lt_coe.mpr hj)
      · simpa [cut, Function.update_of_ne h] using hx i
    · rintro ⟨_,⟨⟨b,j⟩,hb,rfl⟩,h⟩
      have hj := h j
      simp [cut] at hj
      refine ⟨fun hle => (not_lt_of_ge (hle j)) hj.2, b, hb, fun i => ?_⟩
      by_cases he : i = j
      · subst i; exact hj.1
      · simpa [cut,Function.update_of_ne he] using h i

theorem upper_compl_boxes {m : ℕ} (s : Set (Fin m → ℕ)) (hs : IsUpperSet s) :
    ∃ B : Finset (Fin m → WithTop ℕ), ∀ x : (Fin m → ℕ), x ∉ s ↔ ∃ b ∈ B, (∀ j, (x j : WithTop ℕ) < b j) := by
  classical
  obtain ⟨g,hg,hcover⟩ := finite_dominating s
  obtain ⟨B,hB⟩ := boxes g
  refine ⟨B,fun x => Iff.trans ?_ (hB x)⟩
  constructor
  · intro hx a ha hle
    exact hx (hs hle (hg ha))
  · intro h hx
    obtain ⟨a,ha,hle⟩ := hcover _ hx
    exact h a ha hle

private theorem sublist_dom {α : Type*} {r : α → α → Prop} {l l' : List α}
    (h : List.SublistForall₂ r l l') : ∀ a ∈ l, ∃ b ∈ l', r a b := by
  induction h with
  | nil => simp
  | @cons a b xs ys hab h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b,List.mem_cons_self,hab⟩
    · obtain ⟨y,hy,hxy⟩ := ih _ hx
      exact ⟨y,List.mem_cons_of_mem _ hy,hxy⟩
  | @cons_right b xs ys h ih =>
    intro x hx
    obtain ⟨y,hy,hxy⟩ := ih _ hx
    exact ⟨y,List.mem_cons_of_mem _ hy,hxy⟩

theorem upper_reverse_wqo (m : ℕ) :
    WellQuasiOrdered (fun s t : UpperSet (Fin m → ℕ) => (t : Set (Fin m → ℕ)) ⊆ s) := by
  classical
  intro F
  choose B hB using fun i => upper_compl_boxes (F i : Set (Fin m → ℕ)) (F i).upper
  have hu := Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set (Fin m → WithTop ℕ))
  have hl := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·) hu
  obtain ⟨i,j,hij,he⟩ := hl (fun i => ⟨(B i).toList, by simp⟩)
  refine ⟨i,j,hij, fun x hx => by
    by_contra hn
    obtain ⟨b,hb,hxb⟩ := (hB i x).mp hn
    obtain ⟨c,hc,hbc⟩ := sublist_dom he b (by simpa using hb)
    exact (hB j x).mpr ⟨c, by simpa using hc, fun t => (hxb t).trans_le (hbc t)⟩ hx⟩


theorem finite_samples {m k : ℕ} {X : Type*} (sig : X → Fin k → UpperSet (Fin m → ℕ)) :
    ∃ t : Finset X, ∀ x, ∃ y ∈ t, ∀ j, (sig x j : Set (Fin m → ℕ)) ⊆ sig y j := by
  classical
  let _ : WellQuasiOrderedLE (UpperSet (Fin m → ℕ)) := ⟨upper_reverse_wqo m⟩
  obtain ⟨s,hs,hh⟩ := finite_dominating (Set.range sig)
  choose g hg using fun i : s => hs i.property
  refine ⟨s.attach.image g, fun x => ?_⟩
  obtain ⟨z,hz,hzx⟩ := hh _ ⟨x,rfl⟩
  let i : s := ⟨z,hz⟩
  refine ⟨g i, Finset.mem_image_of_mem _ (s.mem_attach i), ?_⟩
  rw [hg i]
  exact hzx

theorem uniform_relabel (m : ℕ) :
  let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m:ℝ)-2}
  let mass {m : ℕ} (u : Tile m) (b : Fin m → ℕ) : ℝ := ∑ j, (b j : ℝ)*u.1 j
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ u : Tile m, ∃ v : Tile m, ∀ b : (Fin m → ℕ),
        (2 ≤ mass u b → 2 ≤ mass v b) ∧ (1 ≤ mass u b → 1 ≤ mass v b) ∧
        (1 < mass u b → 1+ε ≤ mass v b) ∧ (0 < mass u b → ε ≤ mass v b) := by
  classical
  let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m:ℝ)-2}
  let mass {m : ℕ} (u : Tile m) (b : Fin m → ℕ) : ℝ := ∑ j, (b j : ℝ)*u.1 j
  change ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ u : Tile m, ∃ v : Tile m, ∀ b : (Fin m → ℕ),
      (2 ≤ mass u b → 2 ≤ mass v b) ∧ (1 ≤ mass u b → 1 ≤ mass v b) ∧
      (1 < mass u b → 1+ε ≤ mass v b) ∧ (0 < mass u b → ε ≤ mass v b)
  have mass_mono {m : ℕ} (u : Tile m) : Monotone (mass u) := by
    intro b c hbc
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hbc i) (u.2.1 i).le

  let massGE {m : ℕ} (u : Tile m) (r : ℝ) : UpperSet (Fin m → ℕ) :=
    ⟨{b | r ≤ mass u b},fun _ _ h h' => le_trans h' (mass_mono u h)⟩
  let massGT {m : ℕ} (u : Tile m) (r : ℝ) : UpperSet (Fin m → ℕ) :=
    ⟨{b | r < mass u b},fun _ _ h h' => lt_of_lt_of_le h' (mass_mono u h)⟩

  have finite_below {m : ℕ} (u : Tile m) (b : (Fin m → ℕ)) (h : mass u b ≤ 3) :
      b ≤ fun i => ⌈3/u.1 i⌉₊ := by
    intro i
    have hp (j : Fin m) : 0 ≤ (b j : ℝ) * u.1 j := mul_nonneg (by positivity) (u.2.1 _).le
    have hs : (b i : ℝ)*u.1 i ≤ mass u b :=
      Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    have hc := (le_div_iff₀ (u.2.1 i)).mpr (hs.trans h)
    exact_mod_cast hc.trans (Nat.le_ceil _)

  have local_gap {m : ℕ} (u : Tile m) :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ b : (Fin m → ℕ),
        (0 < mass u b → ε ≤ mass u b) ∧ (1 < mass u b → 1+ε ≤ mass u b) := by
    classical
    let box : Finset (Fin m → ℕ) := Finset.Iic (fun i => ⌈3/u.1 i⌉₊)
    let a := (box.image (mass u)).filter (0 < ·)
    let c := (box.image (fun b => mass u b - 1)).filter (0 < ·)
    let s : Finset ℝ := insert 1 (a ∪ c)
    have hs : s.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
    let ε := s.min' hs
    have hm := Finset.min'_mem s hs
    have hpos : 0 < ε := by
      change 0 < s.min' hs
      rcases Finset.mem_insert.mp hm with hx|hx
      · rw [hx]; norm_num
      · rcases Finset.mem_union.mp hx with h|h <;> exact (Finset.mem_filter.mp h).2
    have h1 : ε ≤ 1 := Finset.min'_le s 1 (Finset.mem_insert_self ..)
    refine ⟨ε,hpos,h1,fun b => ?_⟩
    by_cases small : mass u b ≤ 3
    · have hb : b ∈ box := Finset.mem_Iic.mpr (finite_below u b small)
      constructor
      · intro h
        exact Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ <|
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb,h⟩))
      · intro h
        have hh : ε ≤ mass u b - 1 := Finset.min'_le s _ (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ <| Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb,by linarith⟩))
        linarith
    · constructor <;> intro _ <;> linarith
  classical
  let sig (u : Tile m) : Fin 4 → UpperSet (Fin m → ℕ) :=
    ![massGE u 2,massGE u 1,massGT u 1,massGT u 0]
  obtain ⟨s,h⟩ := finite_samples sig
  choose e he using fun u : Tile m => local_gap u
  let t := insert 1 (s.image e)
  have ht : t.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let ε := t.min' ht
  have hε : 0 < ε := by
    rcases Finset.mem_insert.mp (Finset.min'_mem t ht) with hh|hh
    · change 0 < t.min' ht; rw [hh]; norm_num
    · obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hh
      change 0 < t.min' ht
      rw [← hu]; exact (he u).1
  refine ⟨ε,hε,Finset.min'_le _ _ (Finset.mem_insert_self ..), fun u => ?_⟩
  obtain ⟨v,hv,hv'⟩ := h u
  have hle : ε ≤ e v := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
  refine ⟨v,fun b => ⟨fun h₁ => hv' 0 (a := b) h₁, fun h₁ => hv' 1 (a := b) h₁, fun h₁ => ?_, fun h₀ => ?_⟩⟩
  · have h' : 1 < mass v b := hv' 2 (a := b) h₁
    linarith [((he v).2.2 b).2 h']
  · exact hle.trans (((he v).2.2 b).1 (by exact hv' 3 (a := b) h₀))

theorem all_weights :
  let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m:ℝ)-2}
  let mass {m : ℕ} (u : Tile m) (b : Fin m → ℕ) : ℝ := ∑ j, (b j : ℝ)*u.1 j
  let Site (m : ℕ) := ℕ × ℕ × (Fin m → ℕ)
  let fit {m : ℕ} (u : Tile m) (z : Site m) : Prop :=
    z.2.1 ≤ 1 ∧ 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j ∧
    (z.1 = 0 → (z.2.1 : ℝ) + mass u z.2.2 = 2) ∧
    (0 < z.1 → 2 < (z.1 : ℝ) + z.2.1 + mass u z.2.2)
  let weight {m : ℕ} (v : Tile m) (z : Site m) : ℝ :=
    (z.1 : ℝ)-2+z.2.1+mass v z.2.2
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : ℕ, ∀ u : Tile m,
      ∃ v : Tile m, ∀ z : Site m, fit u z → ε*z.1 ≤ 3*weight v z := by
  classical
  let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m:ℝ)-2}
  let mass {m : ℕ} (u : Tile m) (b : Fin m → ℕ) : ℝ := ∑ j, (b j : ℝ)*u.1 j
  let Site (m : ℕ) := ℕ × ℕ × (Fin m → ℕ)
  let fit {m : ℕ} (u : Tile m) (z : Site m) : Prop :=
    z.2.1 ≤ 1 ∧ 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j ∧
    (z.1 = 0 → (z.2.1 : ℝ) + mass u z.2.2 = 2) ∧
    (0 < z.1 → 2 < (z.1 : ℝ) + z.2.1 + mass u z.2.2)
  let weight {m : ℕ} (v : Tile m) (z : Site m) : ℝ :=
    (z.1 : ℝ)-2+z.2.1+mass v z.2.2
  change ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : ℕ, ∀ u : Tile m,
    ∃ v : Tile m, ∀ z : Site m, fit u z → ε*z.1 ≤ 3*weight v z
  have mass_nonneg {m : ℕ} (v : Tile m) (b : (Fin m → ℕ)) : 0 ≤ mass v b :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (v.2.1 _).le

  have small_weight (m : ℕ) :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ u : Tile m, ∃ v : Tile m,
        ∀ z : Site m, fit u z → ε*z.1 ≤ 3*weight v z := by
    obtain ⟨ε,hε,h₁,h⟩ := uniform_relabel m
    refine ⟨ε,hε,h₁,fun u => ?_⟩
    obtain ⟨v,hv⟩ := h u
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨hf,_,hzero,hpos⟩ := hz
    obtain ⟨h2,h1,hgt,hp⟩ := hv z.2.2
    have hn := mass_nonneg v z.2.2
    unfold weight
    by_cases ha0 : z.1=0
    · have H := hzero ha0
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with h|h
      · simp [ha0,h] at H ⊢
        linarith [h2 H.ge]
      · simp [ha0,h] at H ⊢
        linarith [h1 (by linarith)]
    have H := hpos (Nat.pos_of_ne_zero ha0)
    by_cases ha1 : z.1=1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with h|h
      · simp [ha1,h] at H ⊢
        linarith [hgt (by linarith)]
      · simp [ha1,h] at H ⊢
        linarith [hp (by linarith)]
    by_cases ha2 : z.1=2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with h|h
      · simp [ha2,h] at H ⊢
        linarith [hp (by linarith)]
      · simp [ha2,h] at H ⊢
        linarith
    have hz3 : 3 ≤ z.1 := by omega
    have hcast : 3 ≤ (z.1 : ℝ) := by exact_mod_cast hz3
    have hprod := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (z.1:ℝ) by positivity)
    have hf0 : 0 ≤ (z.2.1:ℝ) := by positivity
    linarith

  let regular (m : ℕ) (hm : 6 ≤ m) : Tile m := by
    refine ⟨fun _ => 1-2/(m:ℝ), ?_, ?_⟩
    ·
      intro i
      have H : (6:ℝ) ≤ m := by exact_mod_cast hm
      have hp : (0:ℝ) < m := by linarith
      have : 2/(m:ℝ)<1 := (div_lt_iff₀ hp).mpr (by linarith)
      linarith
    ·
      have hp : (m:ℝ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
      simp; field_simp

  have large_weight {m : ℕ} (hm : 6 ≤ m) (u : Tile m) (z : Site m) (hz : fit u z) :
      (z.1:ℝ) ≤ 3*weight (regular m hm) z := by
    have H : (6:ℝ) ≤ m := by exact_mod_cast hm
    have hm' : (0:ℝ) < m := by linarith
    have hreg : (2:ℝ)/3 ≤ 1-2/(m:ℝ) := by
      rw [le_sub_comm]; apply (div_le_iff₀ hm').mpr; linarith
    have H' := hz.2.1
    have hcount : (3:ℝ) ≤ (z.1:ℝ)+z.2.1+∑ j,(z.2.2 j : ℝ) := by exact_mod_cast H'
    have hf : 0 ≤ (z.2.1:ℝ) := by positivity
    have hs : (∑ j, (z.2.2 j:ℝ))*(2/3:ℝ) ≤ mass (regular m hm) z.2.2 := by
      rw [Finset.sum_mul]; apply Finset.sum_le_sum
      intro j _; exact mul_le_mul_of_nonneg_left hreg (by positivity)
    unfold weight; linarith
  classical
  choose e he using small_weight
  let c : ℝ := ((Finset.range 6).image e).min' (by simp)
  have hc : 0<c := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem ((Finset.range 6).image e) (by simp))
    change 0 < ((Finset.range 6).image e).min' _
    rw [← hi]; exact (he i).1
  have hci (i : ℕ) (hi : i<6) : c ≤ e i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
  have hc1 : c≤1 := (hci 0 (by decide)).trans (he 0).2.1
  refine ⟨c,hc,hc1,fun m u => ?_⟩
  by_cases hm : m<6
  · obtain ⟨v,hv⟩ := (he m).2.2 u
    exact ⟨v,fun z hz => (mul_le_mul_of_nonneg_right (hci m hm) (show (0:ℝ) ≤ z.1 by positivity)).trans (hv z hz)⟩
  · refine ⟨regular m (by omega),fun z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right hc1 (show 0≤(z.1:ℝ) by positivity)).trans
      (by simpa using large_weight (Nat.le_of_not_gt hm) u z hz)

theorem census_sparse :
  let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m:ℝ)-2}
  let mass {m : ℕ} (u : Tile m) (b : Fin m → ℕ) : ℝ := ∑ j, (b j : ℝ)*u.1 j
  let Site (m : ℕ) := ℕ × ℕ × (Fin m → ℕ)
  let fit {m : ℕ} (u : Tile m) (z : Site m) : Prop :=
    z.2.1 ≤ 1 ∧ 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j ∧
    (z.1 = 0 → (z.2.1 : ℝ) + mass u z.2.2 = 2) ∧
    (0 < z.1 → 2 < (z.1 : ℝ) + z.2.1 + mass u z.2.2)
  let weight {m : ℕ} (v : Tile m) (z : Site m) : ℝ :=
    (z.1 : ℝ)-2+z.2.1+mass v z.2.2
  let DiskCensus (n m : ℕ) (A : ℕ → ℕ) : Prop :=
    ∃ (u : Tile m) (C : ℝ), 0 ≤ C ∧ ∀ R : ℕ, ∃ (k B : ℕ) (z : Fin k → Site m),
      (∀ i, fit u (z i)) ∧
      (n:ℝ)*(A R) ≤ (∑ i, ((z i).1:ℝ)) + C*(R+1) ∧
      (∑ i, weight u (z i)) ≤ 2*(A R)+C*(R+1) ∧
      ∀ j, |(∑ i, ((z i).2.2 j:ℝ)) - B| ≤ C*(R+1)
  let Sparse (A : ℕ → ℕ) : Prop := ∃ C : ℝ, ∀ R : ℕ, (A R:ℝ) ≤ C*(R+1)
  ∃ N : ℕ, ∀ n m : ℕ, N < n → ∀ A : ℕ → ℕ,
      DiskCensus n m A → Sparse A := by
  classical
  let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m:ℝ)-2}
  let mass {m : ℕ} (u : Tile m) (b : Fin m → ℕ) : ℝ := ∑ j, (b j : ℝ)*u.1 j
  let Site (m : ℕ) := ℕ × ℕ × (Fin m → ℕ)
  let fit {m : ℕ} (u : Tile m) (z : Site m) : Prop :=
    z.2.1 ≤ 1 ∧ 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j ∧
    (z.1 = 0 → (z.2.1 : ℝ) + mass u z.2.2 = 2) ∧
    (0 < z.1 → 2 < (z.1 : ℝ) + z.2.1 + mass u z.2.2)
  let weight {m : ℕ} (v : Tile m) (z : Site m) : ℝ :=
    (z.1 : ℝ)-2+z.2.1+mass v z.2.2
  let DiskCensus (n m : ℕ) (A : ℕ → ℕ) : Prop :=
    ∃ (u : Tile m) (C : ℝ), 0 ≤ C ∧ ∀ R : ℕ, ∃ (k B : ℕ) (z : Fin k → Site m),
      (∀ i, fit u (z i)) ∧
      (n:ℝ)*(A R) ≤ (∑ i, ((z i).1:ℝ)) + C*(R+1) ∧
      (∑ i, weight u (z i)) ≤ 2*(A R)+C*(R+1) ∧
      ∀ j, |(∑ i, ((z i).2.2 j:ℝ)) - B| ≤ C*(R+1)
  let Sparse (A : ℕ → ℕ) : Prop := ∃ C : ℝ, ∀ R : ℕ, (A R:ℝ) ≤ C*(R+1)
  change ∃ N : ℕ, ∀ n m : ℕ, N < n → ∀ A : ℕ → ℕ,
    DiskCensus n m A → Sparse A
  have weight_change {k m : ℕ} (u v : Tile m) (z : Fin k → Site m) (B : ℕ) :
      (∑ i, weight v (z i)) - ∑ i, weight u (z i) =
        ∑ j, ((∑ i, ((z i).2.2 j:ℝ)) - B) * (v.1 j-u.1 j) := by
    have he : ∑ j, ((B:ℝ) * (v.1 j-u.1 j)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib,v.2.2,u.2.2,sub_self,mul_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,he,sub_zero]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, ∑ j, ((z i).2.2 j:ℝ)*(v.1 j-u.1 j) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [weight, mass, mul_sub, Finset.sum_sub_distrib]
      _ = _ := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
  obtain ⟨ε,hε,hε1,h⟩ := all_weights
  refine ⟨⌈7/ε⌉₊,fun n m hn A hh => ?_⟩
  have h7 : 7 ≤ ε*(n:ℝ) := by
    have H := (Nat.le_ceil (7/ε)).trans (show (⌈7/ε⌉₊:ℝ) ≤ n by exact_mod_cast hn.le)
    simpa [mul_comm] using (div_le_iff₀ hε).mp H
  obtain ⟨u,C,hC,hc⟩ := hh
  obtain ⟨v,hv⟩ := h m u
  let L : ℝ := ∑ j, |v.1 j - u.1 j|
  refine ⟨C*(ε+3+3*L), fun R => ?_⟩
  obtain ⟨k,B,z,hfit,hcnt,hw,hb⟩ := hc R
  have hw' : ∑ i, weight v (z i) ≤ (∑ i, weight u (z i)) + C*(R+1)*L := by
    rw [← sub_le_iff_le_add']
    rw [weight_change u v z B]
    change _ ≤ C*((R:ℝ)+1)*(∑ j, |v.1 j-u.1 j|)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ |((∑ i, ((z i).2.2 j:ℝ))-B) * (v.1 j-u.1 j)| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)
  have hc' : ε*(∑ i, ((z i).1:ℝ)) ≤ 3*(∑ i, weight v (z i)) := by
    simpa only [Finset.mul_sum] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv (z i) (hfit i))
  have hcount' := mul_le_mul_of_nonneg_left hcnt hε.le
  have hlast := mul_le_mul_of_nonneg_right h7 (show (0:ℝ) ≤ A R by positivity)
  linarith only [hcount',hc',hw',hw,hlast]

end MO382345AngleCensus

namespace OMA.R_mo_382345_R2
open MO382345AngleCensus OMA.S_mo_382345


/-- Derive the local angular census and the disk boundary error from Euclidean geometry.
At a vertex, the sectors are true polygon corners and at most one flat sector. Whole
small tiles contribute one of each corner label; only boundary tiles cause discrepancies. -/
def H1 : Prop :=
  let Plane := EuclideanSpace ℝ (Fin 2)
  let Copies := ℕ → Plane ≃ᵢ Plane
  let hits (P : Set Plane) (b : ℕ → Bool) (f : Copies) (R : ℕ) : ℕ :=
    { i : ℕ | b i = true ∧ ((f i '' P) ∩ Metric.closedBall 0 (R:ℝ)).Nonempty }.ncard
  let IsTiling (P Q : Set Plane) (b : ℕ → Bool) (f : Copies) : Prop :=
    (⋃ i, f i '' cond (b i) P Q) = Set.univ ∧
    (∀ i j, i ≠ j →
      Disjoint (interior (f i '' cond (b i) P Q)) (interior (f j '' cond (b j) P Q))) ∧
    {i | b i = true}.Infinite ∧ {i | b i = false}.Infinite
  let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m:ℝ)-2}
  let mass {m : ℕ} (u : Tile m) (b : Fin m → ℕ) : ℝ := ∑ j, (b j : ℝ)*u.1 j
  let Site (m : ℕ) := ℕ × ℕ × (Fin m → ℕ)
  let fit {m : ℕ} (u : Tile m) (z : Site m) : Prop :=
    z.2.1 ≤ 1 ∧ 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j ∧
    (z.1 = 0 → (z.2.1 : ℝ) + mass u z.2.2 = 2) ∧
    (0 < z.1 → 2 < (z.1 : ℝ) + z.2.1 + mass u z.2.2)
  let weight {m : ℕ} (v : Tile m) (z : Site m) : ℝ :=
    (z.1 : ℝ)-2+z.2.1+mass v z.2.2
  let DiskCensus (n m : ℕ) (A : ℕ → ℕ) : Prop :=
    ∃ (u : Tile m) (C : ℝ), 0 ≤ C ∧ ∀ R : ℕ, ∃ (k B : ℕ) (z : Fin k → Site m),
      (∀ i, fit u (z i)) ∧
      (n:ℝ)*(A R) ≤ (∑ i, ((z i).1:ℝ)) + C*(R+1) ∧
      (∑ i, weight u (z i)) ≤ 2*(A R)+C*(R+1) ∧
      ∀ j, |(∑ i, ((z i).2.2 j:ℝ)) - B| ≤ C*(R+1)
  ∀ (n m : ℕ) (P Q : Set Plane) (b : ℕ → Bool) (f : Copies),
    IsConvexPolygon n P → IsConvexPolygon m Q → IsTiling P Q b f →
    DiskCensus n m (hits P b f)

/-- The remaining sparse case, including nonperiodic tilings with arbitrarily large
gaps: large tiles still occur infinitely often but their count in a radius-R disk
is O(R+1). The constant in that estimate may depend on the tiling. -/
def H2 : Prop :=
  let Plane := EuclideanSpace ℝ (Fin 2)
  let Copies := ℕ → Plane ≃ᵢ Plane
  let hits (P : Set Plane) (b : ℕ → Bool) (f : Copies) (R : ℕ) : ℕ :=
    { i : ℕ | b i = true ∧ ((f i '' P) ∩ Metric.closedBall 0 (R:ℝ)).Nonempty }.ncard
  let IsTiling (P Q : Set Plane) (b : ℕ → Bool) (f : Copies) : Prop :=
    (⋃ i, f i '' cond (b i) P Q) = Set.univ ∧
    (∀ i j, i ≠ j →
      Disjoint (interior (f i '' cond (b i) P Q)) (interior (f j '' cond (b j) P Q))) ∧
    {i | b i = true}.Infinite ∧ {i | b i = false}.Infinite
  let Sparse (A : ℕ → ℕ) : Prop := ∃ C : ℝ, ∀ R : ℕ, (A R:ℝ) ≤ C*(R+1)
  ∃ K : ℕ, ∀ (n m : ℕ) (P Q : Set Plane) (b : ℕ → Bool) (f : Copies),
    IsConvexPolygon n P → IsConvexPolygon m Q → IsTiling P Q b f →
    Sparse (hits P b f) → n ≤ K

theorem main : H1 → H2 → type_of% @OMA.S_mo_382345.main := by
  intro hc hs
  obtain ⟨K,hK⟩ := hs
  obtain ⟨N,hN⟩ := census_sparse
  refine ⟨max N K,fun n m P Q hP hQ hT => ?_⟩
  rcases hT with ⟨b,f,hf⟩
  by_cases hn : N < n
  · have H := hN n m hn _ (hc n m P Q b f hP hQ hf)
    exact (hK n m P Q b f hP hQ hf H).trans (Nat.le_max_right ..)
  · exact (Nat.le_of_not_gt hn).trans (Nat.le_max_left ..)
end OMA.R_mo_382345_R2


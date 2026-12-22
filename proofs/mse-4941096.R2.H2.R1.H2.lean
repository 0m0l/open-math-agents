import OMAReductions.R_mse_4941096_R2_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264604 (proofs/mse-4941096.lean, @Halldon)
-- Credit: @Halldon
/-!
# Strict second-neighborhood growth

In an infinite strongly connected oriented graph of finite outdegrees there
is a vertex with strictly more strict second out-neighbors than out-neighbors.
Thus Archr's digraph cannot exist. The proof does not need the bandwidth bound
or the ordering on the vertices.

We start with the finite theorem (OpenAI, September 2026) in the formalization
of @AkiRA-COM-FP, PR 6468. We derive the weighted assertions of Seacrest by
replication and separation. The minimum-boundary idea for the non-strict
infinite statement appears in Daniel Felix's answer to MathOverflow 436620.

For strictness, examine the equality case within a finite set of minimum
boundary. A weighted argument forces the next sink component to lie wholly
outside the old set. A second minimization then gives a nonempty forward
closed set avoiding an initial vertex, contradicting strong connectivity.

The graph argument is in Expansion, leading to Outward.strict.
https://math.stackexchange.com/questions/4941096
https://mathoverflow.net/questions/436620
-/

namespace Outward

variable {V : Type} [DecidableEq V]

def two (F : V → Finset V) (v : V) : Finset V := (F v).biUnion F \ F v

def Admiss (S : Finset V) (F : V → Finset V) : Prop :=
  (∀ x ∈ S, F x ⊆ S) ∧ (∀ x ∈ S, ∀ y ∈ F x, x ∉ F y)

noncomputable def firstMass (S : Finset V) (F : V → Finset V) (w : V → ℝ) (y : V) : ℝ :=
  ∑ x ∈ S, if y ∈ F x then w x else 0

noncomputable def secondMass (S : Finset V) (F : V → Finset V) (w : V → ℝ) (y : V) : ℝ :=
  ∑ x ∈ S, if y ∈ two F x then w x else 0

def Weighted : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : Finset V) (F : V → Finset V),
    S.Nonempty → Admiss S F →
    (∃ w : V → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧ (∃ x ∈ S, 0 < w x) ∧
      ∀ y ∈ S, firstMass S F w y ≤ secondMass S F w y) ∧
    ∀ w : V → ℝ, (∀ x ∈ S, 0 ≤ w x) → ∃ y ∈ S, firstMass S F w y ≤ secondMass S F w y
/-
The finite unweighted input is the merged Lean proof of Seymour’s theorem by
@AkiRA-COM-FP in PR 6468 (Apache-2.0). The core through no_bad is unchanged.
The bridge below uses the relation and strict second sets of this problem.
https://github.com/lefttosolve2/open-math-agents/pull/6468
-/
namespace SNCProof

open Finset
open scoped BigOperators Classical

private abbrev Rows (V : Type) := V → Finset V

variable {V : Type}

private def Oriented (H : Rows V) : Prop :=
  (∀ v, v ∈ H v) ∧ (∀ ⦃u v⦄, v ∈ H u → u ∈ H v → u = v)

private noncomputable def close (H : Rows V) (X : Finset V) : Finset V := X.biUnion H

private noncomputable def bd (H : Rows V) (X : Finset V) : Finset V := close H X \ X

private noncomputable def b (H : Rows V) (X : Finset V) : ℕ := (bd H X).card

private def bad (H : Rows V) : Prop := ∀ v, b H (H v) < (H v).card - 1

private theorem minimize {α : Type} (f : α → ℕ) (p : α → Prop) (h : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → f x ≤ f y := by
  have e : ∃ n, ∃ x, p x ∧ f x = n := by
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec e
  exact ⟨x, hx, fun y hy => he ▸ Nat.find_min' e ⟨y, hy, rfl⟩⟩

@[local simp] private theorem mem_close {H : Rows V} {X : Finset V} {w : V} :
    w ∈ close H X ↔ ∃ u ∈ X, w ∈ H u := mem_biUnion

private theorem close_mono {H K : Rows V} {X Y : Finset V} (h : H ≤ K) (hXY : X ⊆ Y) :
    close H X ⊆ close K Y :=
  (biUnion_mono fun u _ => h u).trans (biUnion_subset_biUnion_of_subset_left K hXY)

private theorem close_extensive {H : Rows V} (hH : Oriented H) (X : Finset V) :
    X ⊆ close H X := fun w hw => mem_close.mpr ⟨w, hw, hH.1 w⟩

private theorem close_union (H : Rows V) (X Y : Finset V) :
    close H (X ∪ Y) = close H X ∪ close H Y := union_biUnion

private theorem close_card {G : Rows V} (hg : Oriented G) (X : Finset V) :
    b G X + X.card = (close G X).card := card_sdiff_add_card_eq_card (close_extensive hg X)

private theorem submodular {G : Rows V} (hg : Oriented G) (X Y : Finset V) :
    b G (X ∩ Y) + b G (X ∪ Y) ≤ b G X + b G Y := by
  have hi : close G (X ∩ Y) ⊆ close G X ∩ close G Y := fun _ hw =>
    mem_inter.mpr ⟨close_mono le_rfl inter_subset_left hw,
      close_mono le_rfl inter_subset_right hw⟩
  have hc := card_le_card hi
  have hu := card_union_add_card_inter X Y
  have hv := card_union_add_card_inter (close G X) (close G Y)
  rw [← close_union, ← close_card hg (X ∪ Y), ← close_card hg X, ← close_card hg Y] at hv
  rw [← close_card hg (X ∩ Y)] at hc
  omega

private theorem sdiff_bound (P Q B C : Finset V) (h₁ : P \ Q ⊆ B) (h₂ : C ⊆ Q \ P) :
    P.card + C.card ≤ Q.card + B.card := by
  have hp := card_le_card h₁
  have hq := card_le_card h₂
  rw [card_sdiff, inter_comm Q P] at hp
  rw [card_sdiff] at hq
  have h : (P ∩ Q).card ≤ P.card := card_le_card inter_subset_left
  have h' : (P ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
  omega

private noncomputable def size [Fintype V] (H : Rows V) : ℕ := ∑ v, (H v).card

private theorem contracts [Fintype V] {G : Rows V} (hg : Oriented G) (hb : bad G)
    (hm : ∀ (K : Rows V), Oriented K → bad K → size G ≤ size K)
    (X : Finset V) (hx : (bd G X).Nonempty) : b G (close G X) < b G X := by
  let E := bd G X
  let outside (T : Finset V) := close G T \ (X ∪ T)
  have hcover : close G X = X ∪ E := (union_sdiff_of_subset (close_extensive hg X)).symm
  obtain ⟨T, ⟨hTE, hT⟩, hmin⟩ :=
    minimize (fun S : Finset V => (E \ S).card)
      (fun S => S ⊆ E ∧ (S = ∅ ∨ (outside S).card < S.card))
      ⟨∅, empty_subset _, Or.inl rfl⟩
  have hfull : T = E := by
    by_contra hne
    let D := E \ T
    have hDT : ∀ {w}, w ∈ D → w ∈ E ∧ w ∉ T := fun hw => mem_sdiff.mp hw
    have hDX : ∀ {w}, w ∈ D → w ∉ X := fun hw => (mem_sdiff.mp (hDT hw).1).2
    have hD : D.Nonempty := sdiff_nonempty.mpr fun h => hne (Subset.antisymm hTE h)
    let K : Rows V := fun u => if u ∈ X then G u \ D else G u
    have hK : K ≤ G := by
      intro u w hw
      by_cases hu : u ∈ X <;> simp [K, hu] at hw
      · exact hw.1
      · exact hw
    have hKo : Oriented K := by
      refine ⟨fun u => ?_, fun {_ _} huv hvu => hg.2 (hK _ huv) (hK _ hvu)⟩
      by_cases hu : u ∈ X
      · simpa [K, hu] using mem_sdiff.mpr ⟨hg.1 u, fun hd => hDX hd hu⟩
      · simpa [K, hu] using hg.1 u
    have hsmall : size K < size G := by
      obtain ⟨w, hw⟩ := hD
      obtain ⟨u, hu, huw⟩ := mem_close.mp (mem_sdiff.mp (hDT hw).1).1
      apply sum_lt_sum (fun u _ => card_le_card (hK u))
      exact ⟨u, mem_univ _, card_lt_card ((ssubset_iff_of_subset (hK u)).mpr
        ⟨w, huw, by simp [K, hu, hw]⟩)⟩
    have hn : ¬ bad K := fun h => (not_le_of_gt hsmall) (hm K hKo h)
    obtain ⟨v, hv⟩ := not_forall.mp hn
    have hv' : (K v).card - 1 ≤ b K (K v) := Nat.le_of_not_lt hv
    have hvne : K v ≠ G v := by
      intro he
      rw [he] at hv'
      have hle : b K (G v) ≤ b G (G v) := card_le_card (fun _ hw =>
        mem_sdiff.mpr ⟨close_mono hK (Subset.refl _) (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩)
      exact not_lt_of_ge (hv'.trans hle) (hb v)
    have hvX : v ∈ X := by
      by_contra h
      exact hvne (if_neg h)
    have hrow : ∀ {u}, u ∈ X → K u ⊆ X ∪ T := by
      intro u hu w hw
      have hs : w ∈ X ∪ E := hcover ▸ mem_close.mpr ⟨u, hu, hK u hw⟩
      simp only [K, hu, if_true, D, mem_sdiff] at hw
      simp only [mem_union] at hs ⊢
      clear * - hw hs
      tauto
    let L := G v ∩ D
    let J := L ∩ bd K (K v)
    let C := close G L \ (X ∪ T ∪ (close G T ∪ L))
    have hKL : K v = G v \ L := by
      ext w
      simp only [K, hvX, if_true, L, mem_sdiff, mem_inter]
      tauto
    have hL : L.Nonempty := nonempty_iff_ne_empty.mpr fun he => hvne (by simp [hKL, he])
    have hLE : L ⊆ E := fun _ hw => (hDT (mem_inter.mp hw).2).1
    have hTL : Disjoint T L := disjoint_left.mpr fun _ hw hl =>
      (hDT (mem_inter.mp hl).2).2 hw
    have hJ : J ⊆ outside T := by
      intro w hw
      obtain ⟨hl, hs⟩ := mem_inter.mp hw
      have hd := (mem_inter.mp hl).2
      have hnXT : w ∉ X ∪ T := fun h => (mem_union.mp h).elim (hDX hd) (hDT hd).2
      obtain ⟨u, hu, huw⟩ := mem_close.mp (mem_sdiff.mp hs).1
      have huT := (mem_union.mp (hrow hvX hu)).resolve_left (fun h => hnXT (hrow h huw))
      exact mem_sdiff.mpr ⟨mem_close.mpr ⟨u, huT, hK u huw⟩, hnXT⟩
    have hnew : bd K (K v) \ bd G (G v) ⊆ J := by
      intro w hw
      obtain ⟨hp, hq⟩ := mem_sdiff.mp hw
      have hc := close_mono hK (hK v) (mem_sdiff.mp hp).1
      have hG : w ∈ G v := by
        by_contra hn
        exact hq (mem_sdiff.mpr ⟨hc, hn⟩)
      have hN := (mem_sdiff.mp hp).2
      rw [hKL] at hN
      exact mem_inter.mpr ⟨by by_contra hl; exact hN (mem_sdiff.mpr ⟨hG, hl⟩), hp⟩
    have ho : G v ⊆ X ∪ T ∪ L := by
      intro w hw
      have h : w ∈ X ∪ E := hcover ▸ mem_close.mpr ⟨v, hvX, hw⟩
      simp only [L, D, mem_union, mem_inter, mem_sdiff] at h ⊢
      clear * - h hw
      tauto
    have hlost : C ⊆ bd G (G v) \ bd K (K v) := by
      intro w hw
      obtain ⟨hc, hn⟩ := mem_sdiff.mp hw
      obtain ⟨u, hu, huw⟩ := mem_close.mp hc
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_close.mpr
        ⟨u, (mem_inter.mp hu).1, huw⟩, fun h => ?_⟩, fun h => ?_⟩
      · apply hn
        rcases mem_union.mp (ho h) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_union_right _ h)
      · obtain ⟨a, ha, haw⟩ := mem_close.mp (mem_sdiff.mp h).1
        rcases mem_union.mp (hrow hvX ha) with haX | haT
        · exact hn (mem_union_left _ (hrow haX haw))
        · exact hn (mem_union_right _ (mem_union_left _
            (mem_close.mpr ⟨a, haT, hK a haw⟩)))
    have hdrop := card_sdiff_add_card_eq_card (show L ⊆ G v from inter_subset_left)
    rw [← hKL] at hdrop
    have hgain := sdiff_bound _ _ _ _ hnew hlost
    change b K (K v) + C.card ≤ b G (G v) + J.card at hgain
    have hcontr := hb v
    have hCL : C.card < L.card + J.card := by omega
    have hbound : (outside (T ∪ L)).card + J.card ≤ (outside T).card + C.card := by
      have hs : outside (T ∪ L) ⊆ (outside T \ J) ∪ C := by
        intro w hw
        have hj : w ∈ J → w ∈ L := fun hj => (mem_inter.mp hj).1
        simp only [outside, C, close_union, mem_sdiff, mem_union] at hw ⊢
        clear * - hw hj
        tauto
      have ha := card_le_card hs
      have hb := card_union_le (s := outside T \ J) (t := C)
      have hc := card_sdiff_add_card_eq_card hJ
      omega
    have hTle : (outside T).card ≤ T.card := by
      rcases hT with rfl | h
      · simp [outside, close]
      · exact Nat.le_of_lt h
    have htcard := card_union_of_disjoint hTL
    have hbetter : (outside (T ∪ L)).card < (T ∪ L).card := by omega
    have hsub : T ∪ L ⊆ E := union_subset hTE hLE
    have hm' := hmin (T ∪ L) ⟨hsub, Or.inr hbetter⟩
    have h₁ := card_sdiff_add_card_eq_card hTE
    have h₂ := card_sdiff_add_card_eq_card hsub
    have h₃ := card_pos.mpr hL
    omega
  have he : bd G (close G X) = outside E := by
    rw [bd, hcover, close_union, union_sdiff_distrib,
      sdiff_eq_empty_iff_subset.mpr hcover.le, empty_union]
  change (bd G (close G X)).card < E.card
  rw [he, ← hfull]
  exact hT.resolve_left (fun he => hx.ne_empty (hfull.symm.trans he))

private noncomputable def residual [Fintype V] (G H : Rows V) (v : V) : Finset V :=
  univ.filter fun w => ∀ u, v ∈ G u → w ∈ H u

@[local simp] private theorem mem_residual [Fintype V] {G H : Rows V} {v w : V} :
    w ∈ residual G H v ↔ ∀ u, v ∈ G u → w ∈ H u := by simp [residual]

private theorem residual_le [Fintype V] {G H : Rows V} (hg : Oriented G) :
    residual G H ≤ H := fun v _ hw => mem_residual.mp hw v (hg.1 v)

private theorem residual_mono [Fintype V] {G H K : Rows V} (h : H ≤ K) :
    residual G H ≤ residual G K :=
  fun _ _ hw => mem_residual.mpr fun u hu => h u (mem_residual.mp hw u hu)

private theorem residual_self [Fintype V] {G H : Rows V} (h : G ≤ H) (v : V) :
    v ∈ residual G H v := mem_residual.mpr fun u hu => h u hu

private theorem residual_close [Fintype V] {G H : Rows V}
    (hg : Oriented G) (hh : Oriented H) (h : G ≤ H) :
    Oriented (fun v => close G (residual G H v)) ∧ G ≤ (fun v => close G (residual G H v)) := by
  refine ⟨⟨fun v => close_extensive hg _ (residual_self h v), ?_⟩, ?_⟩
  · intro u v huv hvu
    obtain ⟨x, hxu, hxv⟩ := mem_close.mp huv
    obtain ⟨y, hyv, hyu⟩ := mem_close.mp hvu
    have he : x = y := hh.2 (mem_residual.mp hyv x hxv) (mem_residual.mp hxu y hyu)
    subst y
    have h₁ : u = x := hh.2 (residual_le hg u hxu) (h x hyu)
    have h₂ : v = x := hh.2 (residual_le hg v hyv) (h x hxv)
    exact h₁.trans h₂.symm
  · exact fun u w hw => mem_close.mpr ⟨u, residual_self h u, hw⟩

private noncomputable def total [Fintype V] (G H : Rows V) : ℕ := ∑ v, b G (H v)

private def saturated [Fintype V] (G H : Rows V) : Prop :=
  ∀ (K : Rows V), Oriented K → H ≤ K → total G H ≤ total G K

private theorem orient_between {H K L : Rows V} (hh : Oriented H) (hk : Oriented K)
    (hl : H ≤ L) (hu : L ≤ K) : Oriented L :=
  ⟨fun v => hl v (hh.1 v), fun {_ _} h₁ h₂ => hk.2 (hu _ h₁) (hu _ h₂)⟩

private theorem row_cmp [Fintype V] (G H K : Rows V) (v : V) (h : ∀ w, w ≠ v → H w = K w)
    (ht : total G H ≤ total G K) : b G (H v) ≤ b G (K v) := by
  have he : ∑ i ∈ univ.erase v, b G (H i) = ∑ i ∈ univ.erase v, b G (K i) :=
    sum_congr rfl fun w hw => congrArg (b G) (h w (mem_erase.mp hw).1)
  unfold total at ht
  rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ _ (mem_univ v), he] at ht
  omega

private theorem sat_row [Fintype V] {G H : Rows V} (hh : Oriented H) (hs : saturated G H)
    (v : V) (W : Finset V) (hw : H v ⊆ W) (ha : ∀ w ∈ W, v ∈ H w → w = v) :
    b G (H v) ≤ b G W := by
  let K := Function.update H v W
  have hk : H ≤ K := le_update_self_iff.mpr hw
  have ho : Oriented K := by
    refine ⟨fun u => hk u (hh.1 u), ?_⟩
    have hm (x y : V) (h : y ∈ K x) : y ∈ H x ∨ x = v ∧ y ∈ W := by
      by_cases hx : x = v
      · exact Or.inr ⟨hx, by simpa [K, hx] using h⟩
      · exact Or.inl (by simpa [K, hx] using h)
    intro x y hxy hyx
    rcases hm x y hxy with h | ⟨rfl, h⟩ <;> rcases hm y x hyx with h' | ⟨rfl, h'⟩
    · exact hh.2 h h'
    · exact ha x h' h
    · exact (ha y h h').symm
    · rfl
  have hc := row_cmp G H K v (fun w hn => by simp [K, hn]) (hs K ho hk)
  simpa [K] using hc

private theorem sat_superrow [Fintype V] {G H K : Rows V} (hh : Oriented H)
    (hk : Oriented K) (hs : saturated G H) (h : H ≤ K) (v : V)
    (W : Finset V) (h₁ : H v ⊆ W) (h₂ : W ⊆ K v) : b G (H v) ≤ b G W :=
  sat_row hh hs v W h₁ fun w hw hv => (hk.2 (h₂ hw) (h w hv)).symm

private theorem tournament [Fintype V] {G H : Rows V} (hg : Oriented G) (hh : Oriented H)
    (h : G ≤ H) (ht : ∀ v w, w ∈ H v ∨ v ∈ H w) :
    total G (residual G H) ≤ total G H := by
  let P := univ.sigma (fun v => bd G (residual G H v))
  let Q := univ.sigma (fun v => bd G (H v))
  rw [total, total, ← show P.card = ∑ v, b G (residual G H v) from card_sigma _ _,
    ← show Q.card = ∑ v, b G (H v) from card_sigma _ _]
  change P.card ≤ Q.card
  let swap (p : Σ _ : V, V) : Σ _ : V, V := ⟨p.2, p.1⟩
  let f (p : Σ _ : V, V) := if p.1 ∈ H p.2 then p else swap p
  have hP : ∀ {p : Σ _ : V, V}, p ∈ P → p.2 ∈ bd G (residual G H p.1) :=
    fun hp => (mem_sigma.mp hp).2
  have hi : ∀ {p : Σ _ : V, V}, p ∈ P → p.2 ≠ p.1 := by
    intro p hp he
    apply (mem_sdiff.mp (hP hp)).2
    rw [he]
    exact residual_self h p.1
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨v, w⟩ hp
    have hp' : (⟨v,w⟩ : Σ _ : V, V) ∈ P := hp
    obtain ⟨hc, hn⟩ := mem_sdiff.mp (hP hp')
    have hwv : w ≠ v := hi hp'
    change f ⟨v,w⟩ ∈ Q
    by_cases ha : v ∈ H w
    · rw [show f ⟨v,w⟩ = ⟨v,w⟩ from if_pos ha]
      exact mem_sigma.mpr ⟨mem_univ _, mem_sdiff.mpr
        ⟨close_mono le_rfl (residual_le hg v) hc, fun hw => hwv (hh.2 hw ha).symm⟩⟩
    · rw [mem_residual] at hn
      obtain ⟨u, hu⟩ := not_forall.mp hn
      obtain ⟨hu, huw⟩ := Classical.not_imp.mp hu
      have hwu := (ht w u).resolve_right huw
      rw [show f ⟨v,w⟩ = ⟨w,v⟩ from if_neg ha]
      exact mem_sigma.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨mem_close.mpr ⟨u, hwu, hu⟩, ha⟩⟩
  · intro p hp q hq he
    have hp' : p ∈ P := hp
    have hq' : q ∈ P := hq
    have cross : ∀ {a d : Σ _ : V, V}, a ∈ P → d ∈ P → a = swap d → False := by
      intro a d ha hd e
      subst a
      have h₁ := (mem_sdiff.mp (hP ha)).1
      have h₂ := (mem_sdiff.mp (hP hd)).1
      exact hi hd ((residual_close hg hh h).1.2 h₂ h₁).symm
    change f p = f q at he
    by_cases ha : p.1 ∈ H p.2 <;> by_cases hd : q.1 ∈ H q.2
    · simpa [f, ha, hd] using he
    · exact (cross hp' hq' (by simpa [f, ha, hd] using he)).elim
    · exact (cross hq' hp' (by simpa [f, ha, hd] using he.symm)).elim
    · have he' : swap p = swap q := by simpa [f, ha, hd] using he
      have invol : ∀ a, swap (swap a) = a := by rintro ⟨a, d⟩; rfl
      simpa only [invol] using congrArg swap he'

private noncomputable def missing [Fintype V] (H : Rows V) : Finset (V × V) :=
  univ.filter fun p => p.2 ∉ H p.1 ∧ p.1 ∉ H p.2

private theorem interval [Fintype V] {G H K : Rows V} (hg : Oriented G) (hh : Oriented H)
    (hk : Oriented K) (hs : saturated G H) (h : H ≤ K) (v : V) (T : Finset V)
    (h₁ : residual G H v ⊆ T) (h₂ : T ⊆ residual G K v) : b G (residual G H v) ≤ b G T := by
  obtain ⟨S, ⟨hs₁, hs₂, hs₃⟩, hm⟩ :=
    minimize card (fun S => residual G H v ⊆ S ∧ S ⊆ residual G K v ∧ b G S ≤ b G T)
      ⟨T, h₁, h₂, le_rfl⟩
  have he : S ⊆ residual G H v := by
    intro w hw
    apply mem_residual.mpr
    intro u hu
    have hi : residual G H v ⊆ S ∩ H u := fun _ ha =>
      mem_inter.mpr ⟨hs₁ ha, mem_residual.mp ha u hu⟩
    have hj : S ∪ H u ⊆ K u := union_subset
      (fun _ ha => mem_residual.mp (hs₂ ha) u hu) (h u)
    have hc := sat_superrow hh hk hs h u _ subset_union_right hj
    have hb := submodular hg S (H u)
    have ha : b G (S ∩ H u) ≤ b G T := by omega
    have hd := hm _ ⟨hi, Subset.trans inter_subset_left hs₂, ha⟩
    have eq : S ∩ H u = S := eq_of_subset_of_card_le inter_subset_left hd
    exact (mem_inter.mp (eq.symm ▸ hw)).2
  rwa [Subset.antisymm he hs₁] at hs₃

private theorem hall [Fintype V] {G H : Rows V} (hg : Oriented G) (hh : Oriented H)
    (hs : saturated G H) (z : V) (U : Finset V)
    (hU : ∀ u ∈ U, u ∉ H z ∧ z ∉ H u) :
    ∃ x : U → V, Function.Injective x ∧ ∀ u : U, x u ∈ G u \ close G (H z) := by
  let F : U → Finset V := fun u => G u \ close G (H z)
  apply (all_card_le_biUnion_card_iff_exists_injective F).mp
  intro s
  let S := s.image (fun u : U => (u : V))
  have hsU : S ⊆ U := fun _ hw => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hw
    exact u.property
  have hd : Disjoint (H z) S := disjoint_left.mpr fun _ hw ht => (hU _ (hsU ht)).1 hw
  have hc := sat_row hh hs z (H z ∪ S) subset_union_left
    (fun w hw hz => (mem_union.mp hw).elim
      (fun h => (hh.2 h hz).symm) (fun h => ((hU w (hsU h)).2 hz).elim))
  have hh₁ := close_card hg (H z)
  have hh₂ := close_card hg (H z ∪ S)
  have hd' := card_union_of_disjoint hd
  have hsub : close G (H z) ⊆ close G (H z ∪ S) := close_mono le_rfl subset_union_left
  have hcard := card_sdiff_add_card_eq_card hsub
  have he : close G (H z ∪ S) \ close G (H z) = s.biUnion F := by
    rw [close_union, union_sdiff_left]
    unfold close
    rw [image_biUnion]
    ext w
    simp only [mem_sdiff, mem_biUnion, F, mem_close]
    constructor
    · rintro ⟨⟨u, hu, hw⟩, hn⟩
      exact ⟨u, hu, hw, hn⟩
    · rintro ⟨u, hu, hw, hn⟩
      exact ⟨⟨u, hu, hw⟩, hn⟩
  have hm : S.card = s.card := card_image_of_injective _ Subtype.val_injective
  rw [he] at hcard
  omega

private theorem residual_bound [Fintype V] {G : Rows V} (hg : Oriented G)
    (H : Rows V) (hh : Oriented H) (h : G ≤ H) (hs : saturated G H) :
    total G (residual G H) ≤ total G H := by
  suffices main : ∀ (n : ℕ) (K : Rows V), (missing K).card = n → Oriented K → G ≤ K →
      saturated G K → total G (residual G K) ≤ total G K by
    exact main _ H rfl hh h hs
  clear H hh h hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hn hh h hs
    by_cases ht : ∀ v w, w ∈ H v ∨ v ∈ H w
    · exact tournament hg hh h ht
    obtain ⟨z, u₀, hz₀, hu₀⟩ : ∃ v w, w ∉ H v ∧ v ∉ H w := by
      simpa only [not_forall, not_or] using ht
    let U := univ.filter fun u => u ∉ H z ∧ z ∉ H u
    have hU : ∀ u, u ∈ U ↔ u ∉ H z ∧ z ∉ H u := by intro u; simp [U]
    have hU₀ : u₀ ∈ U := (hU _).mpr ⟨hz₀, hu₀⟩
    have hzU : z ∉ U := fun hz => ((hU _).mp hz).1 (hh.1 z)
    let family (K : Rows V) : Prop :=
      Oriented K ∧ H ≤ K ∧ (∀ u, u ∉ U → K u = H u) ∧ (∀ u ∈ U, z ∈ K u)
    have hex : ∃ K, family K := by
      let K : Rows V := fun v => if v ∈ U then insert z (H v) else H v
      have hm : ∀ v w, w ∈ K v ↔ w ∈ H v ∨ v ∈ U ∧ w = z := by
        intro v w
        by_cases hv : v ∈ U <;> simp [K, hv, or_comm]
      refine ⟨K, ⟨fun v => (hm _ _).mpr (Or.inl (hh.1 v)), ?_⟩,
        fun v _ hw => (hm _ _).mpr (Or.inl hw), fun v hv => if_neg hv,
        fun v hv => (hm _ _).mpr (Or.inr ⟨hv, rfl⟩)⟩
      intro v w hv hw
      rcases (hm _ _).mp hv with hv | ⟨hv, rfl⟩
      · rcases (hm _ _).mp hw with hw | ⟨hw, hvz⟩
        · exact hh.2 hv hw
        · exact (((hU _).mp hw).1 (hvz ▸ hv)).elim
      · rcases (hm _ _).mp hw with hw | ⟨hw, _⟩
        · exact (((hU _).mp hv).1 hw).elim
        · exact (hzU hw).elim
    obtain ⟨K, ⟨hk, hHK, hfixed, hnew⟩, hm⟩ := minimize (total G) family hex
    have hless : (missing K).card < n := by
      rw [← hn]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro p hp
        simp only [missing, mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨fun ha => hp.1 (hHK _ ha), fun ha => hp.2 (hHK _ ha)⟩
      · intro he
        have hp : (z, u₀) ∈ missing H := by simp [missing, hz₀, hu₀]
        have hp' : (z, u₀) ∈ missing K := he.symm ▸ hp
        simp [missing, hnew u₀ hU₀] at hp'
    have hsatK : saturated G K := by
      intro L hl hKL
      have hHL : H ≤ L := le_trans hHK hKL
      let M : Rows V := fun v => if v ∈ U then L v else H v
      have ha : H ≤ M := by
        intro v
        by_cases hv : v ∈ U <;> simp [M, hv, hHL v]
      have hb : M ≤ L := by
        intro v
        by_cases hv : v ∈ U <;> simp [M, hv, hHL v]
      apply le_trans (hm M ⟨orient_between hh hl ha hb, ha, fun _ hv => if_neg hv,
        fun v hv => by simpa [M, hv] using hKL v (hnew v hv)⟩)
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ U
      · simp [M, hv]
      · simp only [M, if_neg hv]
        exact sat_superrow hh hl hs hHL v _ (hHL v) (Subset.refl _)
    have hrec := ih _ hless K rfl hk (le_trans h hHK) hsatK
    obtain ⟨x, hxi, hx⟩ := hall hg hh hs z U (fun u hu => (hU u).mp hu)
    let R := residual G H
    let R' := residual G K
    have hRR : R ≤ R' := residual_mono hHK
    have hI : ∀ v (W : Finset V), R v ⊆ W → W ⊆ R' v → b G (R v) ≤ b G W :=
      interval hg hh hk hs hHK
    have hcmp : ∀ u : U, b G (R (x u)) + b G (K u) ≤ b G (R' (x u)) + b G (H u) := by
      intro u
      obtain ⟨hxu, hxn⟩ := mem_sdiff.mp (hx u)
      have hzR : z ∈ R' (x u) := by
        apply mem_residual.mpr
        intro y hy
        have hyz : y ∉ H z := fun hyz => hxn (mem_close.mpr ⟨y, hyz, hy⟩)
        by_cases hz : z ∈ H y
        · exact hHK y hz
        · exact hnew y ((hU y).mpr ⟨hyz, hz⟩)
      have hr : R (x u) ⊆ H u := fun _ hw => mem_residual.mp hw u hxu
      have hr' : R' (x u) ⊆ K u := fun _ hw => mem_residual.mp hw u hxu
      have hb₁ := hI (x u) (R' (x u) ∩ H u)
        (fun _ hw => mem_inter.mpr ⟨hRR _ hw, hr hw⟩) inter_subset_left
      let L := Function.update K (u : V) (R' (x u) ∪ H u)
      have hle : H ≤ L := le_update_iff.mpr ⟨subset_union_right, fun v _ => hHK v⟩
      have hge : L ≤ K := by
        intro v
        by_cases hv : v = (u : V)
        · subst v
          simpa [L] using union_subset hr' (hHK u)
        · simp [L, hv]
      have hf : family L := by
        refine ⟨orient_between hh hk hle hge, hle, ?_, ?_⟩
        · intro v hv
          have hv' : v ≠ (u : V) := fun e => hv (e.symm ▸ u.property)
          simp [L, hv', hfixed v hv]
        · intro v hv
          by_cases hv' : v = (u : V)
          · subst v
            simpa [L] using mem_union_left (H u) hzR
          · simpa [L, hv'] using hnew v hv
      have hb₂ := row_cmp G K L u (fun v hv => by simp [L, hv]) (hm L hf)
      have hb₃ := submodular hg (R' (x u)) (H u)
      simp only [L, Function.update_self] at hb₂
      omega
    let dH (v : V) := b G (K v) - b G (H v)
    let dR (v : V) := b G (R' v) - b G (R v)
    have hH : ∀ v, b G (H v) + dH v = b G (K v) := by
      intro v
      have := sat_superrow hh hk hs hHK v (K v) (hHK v) (Subset.refl _)
      dsimp [dH]
      omega
    have hR : ∀ v, b G (R v) + dR v = b G (R' v) := by
      intro v
      have := hI v (R' v) (hRR v) (Subset.refl _)
      dsimp [dR]
      omega
    have htH : total G H + ∑ v, dH v = total G K := by
      unfold total
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => hH v
    have htR : total G R + ∑ v, dR v = total G R' := by
      unfold total
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => hR v
    have hsumH : ∑ v, dH v = ∑ u : U, dH u := by
      rw [← sum_subtype U (fun _ => Iff.rfl) dH]
      exact (sum_subset (subset_univ _) (fun v _ hv => by simp [dH, hfixed v hv])).symm
    have hsumR : ∑ u : U, dR (x u) ≤ ∑ v, dR v := by
      rw [← sum_image hxi.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hsum : ∑ u : U, dH u ≤ ∑ u : U, dR (x u) := by
      apply sum_le_sum
      intro u _
      have := hcmp u
      have := hH (u : V)
      have := hR (x u)
      omega
    change total G R' ≤ total G K at hrec
    change total G R ≤ total G H
    omega

private theorem restrict_bad {G : Rows V} (hg : Oriented G) (hb : bad G)
    (X : Finset V) (hs : close G X ⊆ X) :
    ∃ K : Rows X, Oriented K ∧ bad K := by
  let K : Rows X := fun v => (G v).subtype (· ∈ X)
  have hm (v w : X) : w ∈ K v ↔ (w : V) ∈ G v := mem_subtype
  have hrow (v : X) : G v ⊆ X := fun w hw => hs (mem_close.mpr ⟨v, v.property, hw⟩)
  have hcard (S : Finset V) (hS : S ⊆ X) : (S.subtype (· ∈ X)).card = S.card := by
    rw [← card_map (Function.Embedding.subtype (· ∈ X)), subtype_map, filter_eq_self.mpr hS]
  refine ⟨K, ⟨fun v => (hm v v).mpr (hg.1 v),
    fun {v w} hvw hwv => Subtype.ext (hg.2 ((hm v w).mp hvw) ((hm w v).mp hwv))⟩, ?_⟩
  intro v
  have hr : (K v).card = (G v).card := hcard (G v) (hrow v)
  have he : bd K (K v) = (bd G (G v)).subtype (· ∈ X) := by
    ext w
    simp only [bd, mem_subtype, mem_sdiff, mem_close, hm]
    constructor
    · rintro ⟨⟨u, hu, huw⟩, hn⟩
      exact ⟨⟨u, hu, huw⟩, hn⟩
    · rintro ⟨⟨u, hu, huw⟩, hn⟩
      exact ⟨⟨⟨u, hrow v hu⟩, hu, huw⟩, hn⟩
  have hs' : bd G (G v) ⊆ X :=
    fun _ hw => hs (close_mono le_rfl (hrow v) (mem_sdiff.mp hw).1)
  simpa only [b, he, hcard _ hs', hr] using hb (v : V)

private def counterexample (n : ℕ) : Prop :=
  ∃ (W : Type) (f : Fintype W) (_ : Nonempty W) (H : Rows W),
    @Fintype.card W f = n ∧ Oriented H ∧ bad H

private theorem no_bad [Fintype V] [Nonempty V] (A : Rows V) (ha : Oriented A) : ¬ bad A := by
  intro hb
  obtain ⟨n, ⟨W, f, c, A', hn, ha', hb'⟩, hnmin⟩ :=
    minimize id counterexample ⟨Fintype.card V, V, inferInstance, inferInstance, A, rfl, ha, hb⟩
  let _ : Fintype W := f
  let _ : Nonempty W := c
  obtain ⟨G, ⟨hg, hbG⟩, hm⟩ := minimize size
    (fun (G : Rows W) => Oriented G ∧ bad G) ⟨A', ha', hb'⟩
  have hcut (X : Finset W) (hx : X.Nonempty) (hx' : X ≠ univ) : (bd G X).Nonempty := by
    apply sdiff_nonempty.mpr
    intro hs
    obtain ⟨K, hk, hbK⟩ := restrict_bad hg hbG X hs
    have _ : Nonempty X := by
      obtain ⟨v, hv⟩ := hx
      exact ⟨⟨v, hv⟩⟩
    have hv := hnmin (Fintype.card X) ⟨X, inferInstance, inferInstance, K, rfl, hk, hbK⟩
    have hc : X.card < Fintype.card W := by
      rw [← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hx'⟩)
    have hn' : Fintype.card W = n := hn
    simp [Fintype.card_coe, ← hn', not_le_of_gt hc] at hv
  have hin (v : W) : ∃ u, u ≠ v ∧ v ∈ G u := by
    have hlt : ({v} : Finset W).card < (G v).card := by
      have := hbG v
      simp only [card_singleton]
      omega
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
    let X := univ.erase v
    have hne : X ≠ univ := by
      intro he
      have hv : v ∈ X := he.symm ▸ mem_univ _
      simp [X] at hv
    obtain ⟨x, hx⟩ := hcut X ⟨w, by simpa [X] using hw⟩ hne
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hx
    have hxv : x = v := by simpa [X] using hn
    obtain ⟨u, hu, hv⟩ := mem_close.mp hc
    exact ⟨u, (mem_erase.mp hu).1, hxv ▸ hv⟩
  obtain ⟨H, ⟨hh, hGH⟩, hmin⟩ := minimize (total G)
    (fun H => Oriented H ∧ G ≤ H) ⟨G, hg, le_rfl⟩
  have hs : saturated G H := fun K hk hHK => hmin K ⟨hk, le_trans hGH hHK⟩
  let R := residual G H
  let K := fun v => close G (R v)
  have hr : total G R ≤ total G H := residual_bound hg H hh hGH hs
  obtain ⟨hc, hle⟩ := residual_close hg hh hGH
  have hstrict (v : W) : b G (K v) < b G (R v) := by
    apply contracts hg hbG (fun K hk hbK => hm K ⟨hk, hbK⟩)
    apply hcut _ ⟨v, residual_self hGH v⟩
    obtain ⟨u, hu, huv⟩ := hin v
    intro he
    have huR : u ∈ residual G H v := he.symm ▸ mem_univ _
    exact hu (hh.2 (hGH _ huv) (residual_le hg v huR))
  have hsum : total G K < total G R := by
    apply sum_lt_sum (fun v _ => (hstrict v).le)
    obtain ⟨v⟩ := c
    exact ⟨v, mem_univ _, hstrict v⟩
  exact (not_lt_of_ge (hmin _ ⟨hc, hle⟩)) (hsum.trans_le hr)

end SNCProof

open SNCProof Finset in
theorem base (V : Type) [Fintype V] [Nonempty V] (E : V → V → Prop)
    [DecidableRel E] (h : ∀ x y, E x y → ¬ E y x) :
    ∃ x, (Finset.univ.filter (fun y => E x y)).card ≤
      (Finset.univ.filter (fun y => ¬ E x y ∧ ∃ z, E x z ∧ E z y)).card := by
  classical
  let H : Rows V := fun v => insert v (univ.filter fun w => E v w)
  have hmem (u v : V) : v ∈ H u ↔ v = u ∨ E u v := by simp [H]
  have ho : Oriented H := by
    refine ⟨fun v => (hmem v v).mpr (Or.inl rfl), ?_⟩
    intro u v huv hvu
    rcases (hmem u v).mp huv with h0 | h0
    · exact h0.symm
    · exact ((hmem v u).mp hvu).resolve_right (h _ _ h0)
  have h₁ (v : V) : (univ.filter (fun w => E v w)).card = (H v).card - 1 := by
    have hn : v ∉ univ.filter (fun w => E v w) := by
      simpa using (fun hh : E v v => h v v hh hh)
    simp [H, card_insert_of_notMem hn]
  have h₂ (v : V) : (univ.filter (fun w => ¬ E v w ∧ ∃ z, E v z ∧ E z w)).card = b H (H v) := by
    unfold b
    apply congrArg Finset.card
    ext w
    simp only [bd, mem_sdiff, mem_close, hmem, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hd, u, hu, huw⟩
      have hn : w ≠ v := fun he => h v u hu (he ▸ huw)
      exact ⟨⟨u, Or.inr hu, Or.inr huw⟩, fun h => h.elim hn hd⟩
    · rintro ⟨⟨u, hu, huw⟩, hn⟩
      obtain ⟨hne, hnd⟩ := not_or.mp hn
      exact ⟨hnd, u, hu.resolve_left (fun e => hn (e ▸ huw)),
        huw.resolve_left (fun e => hn (e.symm ▸ hu))⟩
  obtain ⟨v, hv⟩ := not_forall.mp (no_bad H ho)
  exact ⟨v, by rw [h₁, h₂]; exact Nat.le_of_not_lt hv⟩

namespace Replicate
open Finset

variable {S : Finset V} {E D : V → V → Prop} [DecidableRel E] [DecidableRel D]

omit [DecidableEq V] in
lemma copies (hS : S.Nonempty)
    (ha : ∀ x ∈ S, ∀ y ∈ S, E x y → ¬ E y x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ E x y → E x z → E z y → D x y)
    (w : V → ℕ) :
    ∃ x ∈ S, (∑ y ∈ S, if E x y then (w y : ℝ) + 1 else 0) ≤
      ∑ y ∈ S, if D x y then (w y : ℝ) + 1 else 0 := by
  let A : Finset (Σ _ : V, ℕ) := S.sigma fun y => range (w y+1)
  let u (x : A) : V := x.val.fst
  have hu (x : A) : u x ∈ S := (mem_sigma.mp x.property).1
  have : Nonempty A := by
    obtain ⟨x,hx⟩ := hS
    exact ⟨⟨⟨x,0⟩,mem_sigma.mpr ⟨hx,mem_range.mpr (Nat.succ_pos _)⟩⟩⟩
  have count (p : V → Prop) [DecidablePred p] :
      ((univ.filter fun y : A => p (u y)).card : ℝ) =
      ∑ y ∈ S, if p y then (w y : ℝ)+1 else 0 := by
    rw [← sum_boole]
    change (∑ y : A, (fun z : (Σ _ : V, ℕ) => if p z.fst then (1 : ℝ) else 0) y.val) = _
    rw [sum_coe_sort A (fun z : (Σ _ : V, ℕ) => if p z.fst then (1 : ℝ) else 0)]
    dsimp only [A]
    rw [sum_sigma]
    exact sum_congr rfl fun y _ => by by_cases h : p y <;> simp [h]
  obtain ⟨x,hx⟩ := base A (fun y z => E (u y) (u z)) fun y z => ha _ (hu y) _ (hu z)
  refine ⟨u x,hu x,?_⟩
  rw [← count (E (u x)),← count (D (u x))]
  apply Nat.cast_le.mpr
  refine hx.trans (card_le_card fun y hy => ?_)
  obtain ⟨hy₁,hy₂,z,hz,hz'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy₁,hd _ (hu x) _ (hu y) _ (hu z) hy₂ hz hz'⟩

omit [DecidableEq V] in
lemma outgoing (hS : S.Nonempty)
    (ha : ∀ x ∈ S, ∀ y ∈ S, E x y → ¬ E y x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ E x y → E x z → E z y → D x y)
    (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∃ x ∈ S, (∑ y ∈ S, if E x y then w y else 0) ≤
      ∑ y ∈ S, if D x y then w y else 0 := by
  by_contra! h
  let g (x : V) := (∑ y ∈ S, if E x y then w y else 0) -
    ∑ y ∈ S, if D x y then w y else 0
  obtain ⟨v,hv,hm⟩ := S.exists_min_image g hS
  have hg : 0 < g v := sub_pos.mpr (h v hv)
  obtain ⟨n,hn⟩ := exists_nat_gt (S.card / g v)
  let u (y : V) := ⌊(n:ℝ)*w y⌋₊
  obtain ⟨x,hx,he⟩ := copies hS ha hd u
  have hgt : (S.card : ℝ) < (n:ℝ)*g x :=
    ((div_lt_iff₀ hg).mp hn).trans_le (mul_le_mul_of_nonneg_left (hm x hx) (Nat.cast_nonneg _))
  have hle : (n:ℝ)*g x ≤ (S.card:ℝ) := by
    unfold g
    rw [mul_sub, sub_le_iff_le_add',mul_sum,mul_sum]
    have hc : (S.card : ℝ) = ∑ _y ∈ S, (1 : ℝ) := by simp
    rw [hc,← sum_add_distrib]
    refine le_trans (sum_le_sum ?_) (he.trans (sum_le_sum ?_))
    · intro y _
      by_cases hxy : E x y
      · simpa only [if_pos hxy] using (Nat.lt_floor_add_one ((n:ℝ)*w y)).le
      · simp [hxy]
    · intro y hy
      by_cases hxy : D x y
      · simp only [if_pos hxy,u]
        linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hw y hy))]
      · simp [hxy]
  exact hgt.not_ge hle

lemma hull {r : V → V → ℝ} {z : V → ℝ}
    (hz : z ∈ convexHull ℝ (r '' (S : Set V))) :
    ∃ w : V → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧ ∑ x ∈ S, w x = 1 ∧
      (∑ x ∈ S, w x • r x) = z := by
  let T : Set (V → ℝ) := {u | ∃ w : V → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧ ∑ x ∈ S, w x = 1 ∧
    (∑ x ∈ S, w x • r x) = u}
  have sub : r '' (S : Set V) ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ S at hx
    refine ⟨fun y => if y=x then 1 else 0,fun y _ => by by_cases h : y=x <;> simp [h],?_,?_⟩
    · simp [hx]
    · simp [ite_smul,hx]
  have cv : Convex ℝ T := by
    rintro _ ⟨u,hu,hu',rfl⟩ _ ⟨v,hv,hv',rfl⟩ a b ha hb hab
    refine ⟨fun x => a*u x+b*v x,fun x hx =>
      add_nonneg (mul_nonneg ha (hu x hx)) (mul_nonneg hb (hv x hx)),?_,?_⟩
    · rw [sum_add_distrib,← mul_sum,← mul_sum,hu',hv',mul_one,mul_one,hab]
    · simp only [add_smul,mul_smul,sum_add_distrib,smul_sum]
  exact convexHull_min sub cv hz

lemma nonneg_hull (r : V → V → ℝ)
    (h : ∀ L : (V → ℝ) →L[ℝ] ℝ, (∀ z : V → ℝ, 0 ≤ z → 0 ≤ L z) →
      ∃ x ∈ S, 0 ≤ L (r x)) :
    ∃ w : V → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧ ∑ x ∈ S, w x = 1 ∧ 0 ≤ ∑ x ∈ S, w x • r x := by
  let C := convexHull ℝ (r '' (S : Set V))
  by_cases d : Disjoint C (Set.Ici 0)
  · obtain ⟨L,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) ((S.finite_toSet.image r).isCompact_convexHull ℝ)
      (convex_Ici 0) isClosed_Ici d
    have negv : v < 0 := by simpa using hv 0 Set.self_mem_Ici
    have hp (z : V → ℝ) (hz : 0 ≤ z) : 0 ≤ L z := by
      by_contra! hL
      have lt := hv ((v/L z) • z) (Set.mem_Ici.mpr (smul_nonneg
        (div_nonneg_of_nonpos negv.le hL.le) hz))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hL.ne] at lt
      exact (lt_irrefl _ lt).elim
    obtain ⟨x,hx,hx'⟩ := h L hp
    have lt := hu (r x) (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)
    exact (hx'.not_gt (lt.trans (huv.trans negv))).elim
  · obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp d
    obtain ⟨w,hw,hw',hwz⟩ := hull hz
    exact ⟨w,hw,hw',hwz.symm ▸ (Set.mem_Ici.mp hz')⟩

variable {F : V → Finset V}

lemma witnesses (hS : S.Nonempty) (ha : Admiss S F) :
    ∃ w : V → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧ (∃ x ∈ S, 0 < w x) ∧
      ∀ y ∈ S, firstMass S F w y ≤ secondMass S F w y := by
  let basis (y : V) : V → ℝ := Pi.single y 1
  let weight (T : Finset V) : V → ℝ := ∑ y ∈ S, if y ∈ T then basis y else 0
  let r (x : V) := weight (two F x) - weight (F x)
  have test (L : (V → ℝ) →L[ℝ] ℝ) (hL : ∀ z : V → ℝ, 0 ≤ z → 0 ≤ L z) :
      ∃ x ∈ S, 0 ≤ L (r x) := by
    obtain ⟨x,hx,h⟩ := outgoing (E := fun x y => y ∈ F x)
      (D := fun x y => y ∈ two F x) hS
      (fun x hx y _ h => ha.2 x hx y h)
      (fun _ _ _ _ z _ hn h₁ h₂ => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,h₁,h₂⟩,hn⟩)
      (fun y => L (basis y)) (fun _ _ => hL _ (Pi.single_nonneg.mpr zero_le_one))
    refine ⟨x,hx,?_⟩
    simpa only [r,weight,map_sub,map_sum,apply_ite L,map_zero,sub_nonneg] using h
  obtain ⟨w,hw,hn,hr⟩ := nonneg_hull r test
  have hp : ∃ x ∈ S, 0 < w x := by
    by_contra! h
    have h' := sum_nonpos h
    linarith
  have ew (T : Finset V) (y : V) (hy : y ∈ S) :
      weight T y = if y ∈ T then 1 else 0 := by
    unfold weight
    rw [Finset.sum_apply, sum_eq_single_of_mem y hy]
    · simp [basis,ite_apply]
    · intro x _ hx
      simp [basis,ite_apply,Ne.symm hx]
  refine ⟨w,hw,hp,fun y hy => sub_nonneg.mp ?_⟩
  refine (show (0:ℝ) ≤ (∑ x ∈ S, w x • r x) y from hr y).trans_eq ?_
  unfold firstMass secondMass
  rw [Finset.sum_apply,← sum_sub_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Pi.smul_apply,r,Pi.sub_apply,ew _ y hy,smul_eq_mul,mul_sub,mul_ite,
    mul_one,mul_zero]

end Replicate

theorem weighted : Weighted := by
  intro V _ S F hS ha
  refine ⟨Replicate.witnesses hS ha,fun w hw => ?_⟩
  exact Replicate.outgoing (E := fun y x => y ∈ F x)
    (D := fun y x => y ∈ two F x) hS
    (fun y _ x hx h => ha.2 x hx y h)
    (fun _ _ _ _ z _ hn h₁ h₂ => Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨z,h₂,h₁⟩,hn⟩)
    w hw


/-!
In an infinite strongly connected oriented graph of finite outdegrees,
some vertex has strictly more strict second than first out-neighbours.
Only the finite weighted forms of Seymour's theorem are used.
-/

namespace Expansion

open Finset

variable {F : V → Finset V} {D U X : Finset V}

lemma two_closed (hF : ∀ x ∈ U, F x ⊆ U) : ∀ x ∈ U, two F x ⊆ U := by
  intro x hx y hy
  obtain ⟨z, hz, hzy⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
  exact hF z (hF x hx hz) hzy

lemma sum_mass (hF : ∀ x ∈ U, F x ⊆ U) (w : V → ℝ) :
    ∑ y ∈ U, firstMass U F w y = ∑ x ∈ U, (F x).card * w x := by
  unfold firstMass
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_ite_mem, inter_eq_right.mpr (hF x hx), sum_const, nsmul_eq_mul]

structure Balance (U : Finset V) (F : V → Finset V) (w : V → ℝ) : Prop where
  nonneg : ∀ x ∈ U, 0 ≤ w x
  pos : ∃ x ∈ U, 0 < w x
  col : ∀ y ∈ U, firstMass U F w y = secondMass U F w y
  row : ∀ x ∈ U, 0 < w x → (two F x).card = (F x).card

lemma balance (snc : Weighted) (hU : U.Nonempty) (hf : Admiss U F)
    (hle : ∀ x ∈ U, (two F x).card ≤ (F x).card) :
    ∃ w, Balance U F w := by
  obtain ⟨w, hw, hp, hcol⟩ := (snc V U F hU hf).1
  have hrow : ∀ x ∈ U, ((two F x).card : ℝ) * w x ≤ (F x).card * w x := by
    intro x hx
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle x hx)) (hw x hx)
  have hsum := sum_le_sum hcol
  have hsum' := sum_le_sum hrow
  have ht : (∑ y ∈ U, secondMass U F w y) = ∑ x ∈ U, (two F x).card * w x :=
    sum_mass (two_closed hf.1) w
  rw [sum_mass hf.1 w, ht] at hsum
  have req := le_antisymm hsum' hsum
  have ceq : (∑ y ∈ U, firstMass U F w y) = ∑ y ∈ U, secondMass U F w y := by
    rw [sum_mass hf.1 w, ht, req]
  refine ⟨w, hw, hp, ?_, ?_⟩
  · exact (sum_eq_sum_iff_of_le hcol).mp ceq
  · intro x hx hpos
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hpos.ne'
      ((sum_eq_sum_iff_of_le hrow).mp req x hx))

lemma least {A : Type} (P : A → Prop) (f : A → ℕ) (hp : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have h : ∃ m, ∃ a, P a ∧ f a = m := by
    obtain ⟨a, ha⟩ := hp
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec h
  exact ⟨a, ha, fun b hb => he.le.trans (Nat.find_min' h ⟨b, hb, rfl⟩)⟩

structure Component (U : Finset V) (F : V → Finset V) : Prop where
  ne : U.Nonempty
  closed : ∀ x ∈ U, F x ⊆ U
  minimal : ∀ T ⊆ U, T.Nonempty → (∀ x ∈ T, F x ⊆ T) → U ⊆ T

omit [DecidableEq V] in
lemma sink (hU : U.Nonempty) (hc : ∀ x ∈ U, F x ⊆ U) :
    ∃ T ⊆ U, Component T F := by
  obtain ⟨T, ⟨hTU,hT,hcT⟩,hmin⟩ := least
    (fun T : Finset V => T ⊆ U ∧ T.Nonempty ∧ ∀ x ∈ T, F x ⊆ T)
    card ⟨U, Subset.rfl, hU, hc⟩
  refine ⟨T, hTU, hT, hcT, ?_⟩
  intro W hWT hW hcW
  exact (eq_of_subset_of_card_le hWT
    (hmin W ⟨hWT.trans hTU, hW, hcW⟩)).ge

lemma predecessors {w : V → ℝ} (hU : Component U F) (hw : Balance U F w) :
    (∀ y ∈ U, ∃ x ∈ U, 0 < w x ∧ y ∈ F x) ∨
    (∀ y ∈ U, 0 < w y ∧ F y = ∅) := by
  classical
  let T := (U.filter (fun x => 0 < w x)).biUnion F
  have hT : T ⊆ U := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
    exact hU.closed x (mem_filter.mp hx).1 hxy
  by_cases ht : T.Nonempty
  · left
    have hclose : ∀ y ∈ T, F y ⊆ T := by
      intro y hy z hz
      have hzu := hU.closed y (hT hy) hz
      obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
      have ⟨hxu,hxw⟩ := mem_filter.mp hx
      by_cases hxz : z ∈ F x
      · exact mem_biUnion.mpr ⟨x,hx,hxz⟩
      have hz₂ : z ∈ two F x := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,hxy,hz⟩,hxz⟩
      have hpos : 0 < secondMass U F w z := by
        refine lt_of_lt_of_le hxw ?_
        unfold secondMass
        have he := single_le_sum (f := fun i => if z ∈ two F i then w i else 0)
          (fun i hi => by split_ifs; exact hw.nonneg i hi; exact le_rfl) hxu
        simpa only [if_pos hz₂] using he
      rw [← hw.col z hzu] at hpos
      by_contra hnot
      refine hpos.ne' (sum_eq_zero fun i hi => ?_)
      by_cases hiz : z ∈ F i
      · rw [if_pos hiz]
        exact le_antisymm (le_of_not_gt (fun h =>
          hnot (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,hiz⟩))) (hw.nonneg i hi)
      · exact if_neg hiz
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp (hU.minimal T hT ht hclose hy)
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, hxy⟩
  · right
    obtain ⟨x,hx,hpos⟩ := hw.pos
    have hem : F x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ht ⟨y, mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,hpos⟩,hy⟩⟩
    have hsing : U ⊆ {x} := hU.minimal {x} (singleton_subset_iff.mpr hx)
      (singleton_nonempty _) (by simp [hem])
    intro y hy
    rw [mem_singleton.mp (hsing hy)]
    exact ⟨hpos,hem⟩

def cut (F : V → Finset V) (D : Finset V) (x : V) : Finset V := F x ∩ D

lemma cut_two (F : V → Finset V) (D : Finset V) (x : V) :
    two (cut F D) x ⊆ two F x ∩ D := by
  intro y hy
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp ha
  obtain ⟨hzy',hyd⟩ := mem_inter.mp hzy
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,(mem_inter.mp hz).1,hzy'⟩,
    fun h => hb (mem_inter.mpr ⟨h,hyd⟩)⟩, hyd⟩

/-- All positive external predecessors lost in a restriction, with none lost
at distance one, contradict the universal weighted form on that restriction. -/
lemma leakage (snc : Weighted) {w : V → ℝ} (hf : Admiss U F)
    (hw : Balance U F w) (hq : X.Nonempty) (hqu : X ⊆ U)
    (hfirst : ∀ i ∈ U, i ∉ X → ∀ y ∈ X, y ∈ F i → w i = 0)
    (hsecond : ∃ x ∈ U, x ∉ X ∧ 0 < w x ∧ X ⊆ two F x) : False := by
  have hgood : Admiss X (cut F X) := by
    refine ⟨fun _ _ => inter_subset_right, ?_⟩
    intro x hx y hy h
    exact hf.2 x (hqu hx) y (mem_inter.mp hy).1 (mem_inter.mp h).1
  obtain ⟨y,hy,h⟩ := (snc V X (cut F X) hq hgood).2 w
    (fun i hi => hw.nonneg i (hqu hi))
  have he : firstMass X (cut F X) w y = firstMass U F w y := by
    unfold firstMass
    simp only [cut, mem_inter, hy, and_true]
    refine sum_subset hqu fun i hi hn => ?_
    split_ifs with he
    · exact hfirst i hi hn y hy he
    · exact rfl
  rw [he,hw.col y (hqu hy)] at h
  apply not_lt_of_ge h
  unfold secondMass
  rw [← inter_eq_right.mpr hqu, ← sum_ite_mem, inter_eq_right.mpr hqu]
  refine sum_lt_sum ?_ ?_
  · intro i hi
    by_cases hi₂ : y ∈ two (cut F X) i
    · rw [if_pos hi₂,if_pos (show y ∈ two F i from
        (mem_inter.mp (cut_two F X i hi₂)).1)]
      split_ifs
      · exact le_rfl
      · exact hw.nonneg i hi
    · rw [if_neg hi₂,ite_self]
      split_ifs
      · exact hw.nonneg i hi
      · exact le_rfl
  · obtain ⟨x,hx,hn,hp,h2⟩ := hsecond
    exact ⟨x,hx,by rw [if_neg hn, if_pos (h2 hy)]; exact hp⟩

structure Assumptions (F : V → Finset V) : Prop where
  snc : Weighted
  orient : ∀ x, ∀ y ∈ F x, x ∉ F y
  conn : ∀ x y, Relation.ReflTransGen (fun i j => j ∈ F i) x y
  small : ∀ x, (two F x).card ≤ (F x).card

lemma Assumptions.admiss (h : Assumptions F) (hc : Component U (cut F D)) :
    Admiss U (cut F D) := by
  refine ⟨hc.closed, ?_⟩
  intro x _ y hy hxy
  exact h.orient x y (mem_inter.mp hy).1 (mem_inter.mp hxy).1

lemma Assumptions.close (h : Assumptions F) {P : V → Prop} {x : V}
    (hx : P x) (hc : ∀ i, P i → ∀ j ∈ F i, P j) (y : V) : P y := by
  have hxy := h.conn x y
  induction hxy with
  | refl => exact hx
  | tail _ h ih => exact hc _ ih _ h

def boundary (F : V → Finset V) (D : Finset V) : Finset V := D.biUnion F \ D

def extra (F : V → Finset V) (D X : Finset V) : Finset V :=
  X.biUnion F \ (D ∪ boundary F D)

structure Optimal (F : V → Finset V) (D : Finset V) : Prop where
  ne : D.Nonempty
  min : ∀ E : Finset V, E.Nonempty → (boundary F D).card ≤ (boundary F E).card

lemma boundary_add (hq : X ⊆ boundary F D) :
    (boundary F (D ∪ X)).card = (boundary F D \ X).card + (extra F D X).card := by
  have he : boundary F (D ∪ X) = (boundary F D \ X) ∪ extra F D X := by
    ext x
    simp only [boundary, extra, union_biUnion, mem_sdiff, mem_union]
    have h : x ∈ X → x ∈ D.biUnion F ∧ x ∉ D := fun hx => mem_sdiff.mp (hq hx)
    tauto
  have hd : Disjoint (boundary F D \ X) (extra F D X) := by
    refine disjoint_left.mpr fun _ hx hy => ?_
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp hx).1)
  exact he ▸ card_union_of_disjoint hd

lemma Optimal.grow (hd : Optimal F D) (hq : X ⊆ boundary F D) :
    X.card ≤ (extra F D X).card := by
  have h := hd.min (D ∪ X) (hd.ne.mono subset_union_left)
  rw [boundary_add hq, ← card_sdiff_add_card_eq_card hq] at h
  exact Nat.le_of_add_le_add_left h

lemma Optimal.extend (hd : Optimal F D) (hq : X ⊆ boundary F D)
    (he : (extra F D X).card = X.card) : Optimal F (D ∪ X) := by
  refine ⟨hd.ne.mono subset_union_left, fun E hE => ?_⟩
  rw [boundary_add hq, he, card_sdiff_add_card_eq_card hq]
  exact hd.min E hE

lemma to_boundary {x : V} (hx : x ∈ D) : F x \ D ⊆ boundary F D := by
  intro y hy
  obtain ⟨hy',hn⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy'⟩, hn⟩

lemma losses {E : Finset V} {x : V} (hx : x ∈ D) (he : E ⊆ D ∪ boundary F D) :
    (two (cut F E) x).card + (extra F D (F x \ D)).card ≤ (two F x).card ∧
    two (cut F E) x ∪ extra F D (F x \ D) ⊆ two F x := by
  have hd : Disjoint (two (cut F E) x) (extra F D (F x \ D)) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    exact (mem_sdiff.mp hy').2 (he (mem_inter.mp (cut_two F E x hy)).2)
  have hs : two (cut F E) x ∪ extra F D (F x \ D) ⊆ two F x := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · exact (mem_inter.mp (cut_two F E x h)).1
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp ha
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,(mem_sdiff.mp hz).1,hzy⟩, ?_⟩
    intro hxy
    have hyD : y ∉ D := fun hi => hb (mem_union_left _ hi)
    exact hb (mem_union_right _ (to_boundary hx (mem_sdiff.mpr ⟨hxy,hyD⟩)))
  rw [← card_union_of_disjoint hd]
  exact ⟨card_le_card hs,hs⟩

lemma Optimal.row {E : Finset V} {x : V} (hd : Optimal F D) (h : Assumptions F)
    (hx : x ∈ D) (he : E ⊆ D ∪ boundary F D) :
    (two (cut F E) x).card ≤ (cut F D x).card := by
  have hq := hd.grow (to_boundary (F := F) hx)
  have h₂ := (losses hx he).1
  have h₁ := h.small x
  have hcard := card_sdiff_add_card_inter (F x) D
  unfold cut
  unfold cut at h₂
  omega

lemma Optimal.saturate {x : V} (hd : Optimal F D) (h : Assumptions F)
    (hx : x ∈ D) (ht : (two (cut F D) x).card = (cut F D x).card) :
    (extra F D (F x \ D)).card = (F x \ D).card ∧
    two F x = two (cut F D) x ∪ extra F D (F x \ D) := by
  have hq := hd.grow (to_boundary (F := F) hx)
  obtain ⟨hl,hs⟩ := losses (F := F) hx (E := D) subset_union_left
  have h₁ := h.small x
  have hcard : (F x \ D).card + (cut F D x).card = (F x).card :=
    card_sdiff_add_card_inter (F x) D
  have he : (extra F D (F x \ D)).card = (F x \ D).card := by omega
  refine ⟨he, (eq_of_subset_of_card_le hs ?_).symm⟩
  have hdis : Disjoint (two (cut F D) x) (extra F D (F x \ D)) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    exact (mem_sdiff.mp hy').2 (mem_union_left _ (mem_inter.mp (cut_two F D x hy)).2)
  rw [card_union_of_disjoint hdis]
  omega

lemma Optimal.balance (hd : Optimal F D) (h : Assumptions F)
    (hu : U ⊆ D) (hc : Component U (cut F D)) : ∃ w, Balance U (cut F D) w :=
  Expansion.balance h.snc hc.ne (h.admiss hc) fun _ hx => hd.row h (hu hx) subset_union_left

/-- In a sink of an optimal set, some tight row goes outside the set. -/
lemma active [Infinite V] (h : Assumptions F) (hd : Optimal F D)
    (hu : U ⊆ D) (hc : Component U (cut F D)) :
    ∃ x ∈ U, (F x \ D).Nonempty ∧ (two (cut F D) x).card = (cut F D x).card := by
  obtain ⟨w,hw⟩ := hd.balance h hu hc
  by_contra hno
  have hkeep : ∀ x ∈ U, 0 < w x → F x ⊆ D ∧ two F x ⊆ D := by
    intro x hx hwx
    have ht := hw.row x hx hwx
    have he : F x \ D = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hh => hno ⟨x,hx,hh,ht⟩)
    refine ⟨sdiff_eq_empty_iff_subset.mp he, ?_⟩
    have hs := (hd.saturate h (hu hx) ht).2
    simp [he,extra] at hs
    rw [hs]
    exact (cut_two F D x).trans inter_subset_right
  have hfull : ∀ y, y ∈ U → ∀ z ∈ F y, z ∈ U := by
    intro y hy z hz
    refine hc.closed y hy (mem_inter.mpr ⟨hz,?_⟩)
    rcases predecessors hc hw with hp | hp
    · obtain ⟨x,hx,hwx,hxy⟩ := hp y hy
      obtain ⟨h₁,h₂⟩ := hkeep x hx hwx
      by_cases hxx : z ∈ F x
      · exact h₁ hxx
      exact h₂ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,(mem_inter.mp hxy).1,hz⟩, hxx⟩)
    · exact (hkeep y hy (hp y hy).1).1 hz
  obtain ⟨x,hx⟩ := hc.ne
  obtain ⟨z,hz⟩ := U.finite_toSet.exists_notMem
  exact hz (h.close (P := fun i => i ∈ U) hx hfull z)

structure Stage (F : V → Finset V) where
  D : Finset V
  U : Finset V
  v : V
  opt : Optimal F D
  inside : U ⊆ D
  sink : Component U (cut F D)
  member : v ∈ U
  exits : (F v \ D).Nonempty
  tight : (two (cut F D) v).card = (cut F D v).card

lemma stage_exists [Infinite V] (h : Assumptions F) : Nonempty (Stage F) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  obtain ⟨D,hn,hm⟩ := least Finset.Nonempty (fun D => (boundary F D).card)
    ⟨{i}, singleton_nonempty i⟩
  have hd : Optimal F D := ⟨hn,hm⟩
  obtain ⟨U,hu,hc⟩ := sink (F := cut F D) hn (fun _ _ => inter_subset_right)
  obtain ⟨v,hv,he,ht⟩ := active h hd hu hc
  exact ⟨D,U,v,hd,hu,hc,hv,he,ht⟩

namespace Stage

variable (A : Stage F)

def Q := F A.v \ A.D
def R := extra F A.D A.Q

lemma edge : A.Q ⊆ boundary F A.D := to_boundary (A.inside A.member)

lemma size (h : Assumptions F) : A.R.card = A.Q.card :=
  (A.opt.saturate h (A.inside A.member) A.tight).1

lemma outgoing (h : Assumptions F) : ∀ x ∈ A.Q, F x ⊆ A.U ∪ A.Q ∪ A.R := by
  intro x hx y hy
  by_cases hv : y ∈ F A.v
  · refine mem_union_left _ ?_
    by_cases hd : y ∈ A.D
    · exact mem_union_left _ (A.sink.closed A.v A.member (mem_inter.mpr ⟨hv,hd⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hd⟩)
  have h₂ : y ∈ two F A.v :=
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,(mem_sdiff.mp hx).1,hy⟩,hv⟩
  rw [(A.opt.saturate h (A.inside A.member) A.tight).2] at h₂
  rcases mem_union.mp h₂ with hl | hr
  · exact mem_union_left _ (mem_union_left _ (two_closed A.sink.closed A.v A.member hl))
  · exact mem_union_right _ hr

lemma closed (h : Assumptions F) :
    ∀ x ∈ A.U ∪ A.Q, cut F (A.D ∪ A.Q) x ⊆ A.U ∪ A.Q := by
  intro x hx y hy
  obtain ⟨hyF,hyD⟩ := mem_inter.mp hy
  rcases mem_union.mp hx with h₁ | h₂
  · rcases mem_union.mp hyD with ha | hb
    · exact mem_union_left _ (A.sink.closed x h₁ (mem_inter.mpr ⟨hyF,ha⟩))
    · exact mem_union_right _ hb
  rcases mem_union.mp (A.outgoing h x h₂ hyF) with ha | hb
  · exact ha
  · exact False.elim ((mem_sdiff.mp hb).2 (union_subset_union (Subset.refl _) A.edge hyD))

lemma extend_opt (h : Assumptions F) : Optimal F (A.D ∪ A.Q) :=
  A.opt.extend A.edge (A.size h)

/-- No closed component of the enlarged domain contains the old exit. -/
lemma exclusion (h : Assumptions F) {T : Finset V} (ht : T ⊆ A.D ∪ A.Q)
    (hc : Component T (cut F (A.D ∪ A.Q))) (hv : A.v ∈ T) : False := by
  let G := cut F (A.D ∪ A.Q)
  obtain ⟨w,hw⟩ := (A.extend_opt h).balance h ht hc
  have hvq : A.Q ⊆ G A.v := by
    intro z hz
    exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1,mem_union_right _ hz⟩
  have hqt : A.Q ⊆ T := hvq.trans (hc.closed A.v hv)
  have hfirst : ∀ i ∈ T, i ∉ A.Q → ∀ y ∈ A.Q, y ∈ G i → w i = 0 := by
    intro i hi hn y hy hiy
    have hid : i ∈ A.D := (mem_union.mp (ht hi)).resolve_right hn
    have h₂ : (two G i).card ≤ (cut F A.D i).card :=
      A.opt.row h hid (union_subset_union (Subset.refl _) A.edge)
    have h₁ : (cut F A.D i).card < (G i).card := by
      apply card_lt_card
      refine ⟨inter_subset_inter (Subset.refl _) subset_union_left, fun hm => ?_⟩
      exact (mem_sdiff.mp hy).2 (mem_inter.mp (hm hiy)).2
    exact le_antisymm (le_of_not_gt (fun hp =>
      (lt_of_le_of_lt h₂ h₁).ne (hw.row i hi hp))) (hw.nonneg i hi)
  refine leakage h.snc (h.admiss hc) hw A.exits hqt hfirst ?_
  rcases predecessors hc hw with hp | hp
  · obtain ⟨i,hi,hwi,hiv⟩ := hp A.v hv
    have hn : i ∉ A.Q := fun hiq =>
      h.orient i A.v (mem_inter.mp hiv).1 (mem_sdiff.mp hiq).1
    refine ⟨i,hi,hn,hwi,?_⟩
    intro z hz
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨A.v,hiv,hvq hz⟩,
      fun hiz => hwi.ne' (hfirst i hi hn z hz hiz)⟩
  · exact False.elim ((A.exits.mono hvq).ne_empty (hp A.v hv).2)

/-- A new component lies wholly in the newly added vertices. -/
lemma advance [Infinite V] (h : Assumptions F) :
    ∃ B : Stage F, B.D = A.D ∪ A.Q ∧ B.U ⊆ A.Q := by
  obtain ⟨T,ht,hc⟩ := Expansion.sink (A.sink.ne.mono subset_union_left) (A.closed h)
  have htd : T ⊆ A.D ∪ A.Q := ht.trans (union_subset_union A.inside (Subset.refl _))
  have htq : T ⊆ A.Q := by
    intro x hx
    rcases mem_union.mp (ht hx) with hl | hr
    · exfalso
      have hmin : A.U ⊆ A.U ∩ T := by
        refine A.sink.minimal _ inter_subset_left ⟨x,mem_inter.mpr ⟨hl,hx⟩⟩ ?_
        intro i hi j hj
        have hij : j ∈ cut F (A.D ∪ A.Q) i :=
          mem_inter.mpr ⟨(mem_inter.mp hj).1,mem_union_left _ (mem_inter.mp hj).2⟩
        exact mem_inter.mpr ⟨A.sink.closed i (mem_inter.mp hi).1 hj,
          hc.closed i (mem_inter.mp hi).2 hij⟩
      exact A.exclusion h htd hc (mem_inter.mp (hmin A.member)).2
    · exact hr
  obtain ⟨v,hv,he,htight⟩ := active h (A.extend_opt h) htd hc
  exact ⟨⟨_,T,v,A.extend_opt h,htd,hc,hv,he,htight⟩,rfl,htq⟩

/-- At minimum exit size, a successor takes the whole extra boundary.
It consequently has no exits other than its chosen ones. -/
structure Stable (O B : Stage F) : Prop where
  extendsD : O.D ⊆ B.D
  same : B.Q.card = O.Q.card
  avoids : Disjoint B.U O.D
  control : ∀ x ∈ B.U, F x ⊆ B.U ∪ B.Q

lemma stable_next [Infinite V] (h : Assumptions F) (O : Stage F)
    (hmin : ∀ B : Stage F, O.Q.card ≤ B.Q.card)
    (hd : O.D ⊆ A.D) (hs : A.Q.card = O.Q.card) :
    ∃ B : Stage F, Stable O B ∧ A.R = B.Q := by
  obtain ⟨B,hbd,hbu⟩ := A.advance h
  have hQ : B.Q ⊆ A.R := by
    intro y hy
    obtain ⟨hyF,hyn⟩ := mem_sdiff.mp hy
    rw [hbd] at hyn
    exact (mem_union.mp (A.outgoing h B.v (hbu B.member) hyF)).resolve_left
      (fun hi => hyn (union_subset_union A.inside (Subset.refl _) hi))
  have he : A.R = B.Q := by
    apply Eq.symm
    apply eq_of_subset_of_card_le hQ
    rw [A.size h,hs]
    exact hmin B
  refine ⟨B,⟨?_,?_,?_,?_⟩,he⟩
  · rw [hbd]
    exact hd.trans subset_union_left
  · rw [← he,A.size h,hs]
  · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hbu hx)).2 (hd hy)
  · intro x hx y hy
    rcases mem_union.mp (A.outgoing h x (hbu hx) hy) with hl | hr
    · have hyd : y ∈ B.D := by
        rw [hbd]
        exact union_subset_union A.inside (Subset.refl _) hl
      exact mem_union_left _ (B.sink.closed x hx (mem_inter.mpr ⟨hy,hyd⟩))
    · exact mem_union_right _ (he ▸ hr)

lemma impossible [Infinite V] (h : Assumptions F) : False := by
  obtain ⟨A⟩ := stage_exists h
  obtain ⟨O,_,hm⟩ := least (fun _ : Stage F => True) (fun B => B.Q.card) ⟨A,trivial⟩
  have hmin : ∀ B : Stage F, O.Q.card ≤ B.Q.card := fun B => hm B trivial
  let P (x : V) := ∃ B : Stage F, Stable O B ∧ x ∈ B.U ∪ B.Q
  obtain ⟨C,hc,_⟩ := O.stable_next h O hmin (Subset.refl _) rfl
  have hn : P C.v := ⟨C,hc,mem_union_left _ C.member⟩
  have hclose : ∀ x, P x → ∀ y ∈ F x, P y := by
    rintro x ⟨B,hb,hx⟩ y hy
    rcases mem_union.mp hx with hl | hr
    · exact ⟨B,hb,hb.control x hl hy⟩
    rcases mem_union.mp (B.outgoing h x hr hy) with hl | hr
    · exact ⟨B,hb,hl⟩
    obtain ⟨C,hc,he⟩ := B.stable_next h O hmin hb.extendsD hb.same
    exact ⟨C,hc,mem_union_right _ (he ▸ hr)⟩
  obtain ⟨B,hb,hy⟩ := h.close hn hclose O.v
  have hov := O.inside O.member
  rcases mem_union.mp hy with hl | hr
  · exact disjoint_left.mp hb.avoids hl hov
  · exact (mem_sdiff.mp hr).2 (hb.extendsD hov)

end Stage
end Expansion

theorem infinite_strict (snc : Weighted) [Infinite V] (F : V → Finset V)
    (ha : ∀ x, ∀ y ∈ F x, x ∉ F y)
    (hc : ∀ x y, Relation.ReflTransGen (fun i j => j ∈ F i) x y) :
    ∃ x, (F x).card < (two F x).card := by
  by_contra h
  exact Expansion.Stage.impossible (F := F)
    ⟨snc,ha,hc,fun x => le_of_not_gt (fun hx => h ⟨x,hx⟩)⟩

theorem strict [Infinite V] (F : V → Finset V)
    (ha : ∀ x, ∀ y ∈ F x, x ∉ F y)
    (hc : ∀ x y, Relation.ReflTransGen (fun i j => j ∈ F i) x y) :
    ∃ x, (F x).card < (two F x).card := infinite_strict weighted F ha hc

end Outward


-- The strict inequality already contradicts tightness at every vertex.
theorem oma_aux_3d389cadaa : OMA.R_mse_4941096_R2.H2 := by
  rintro out ⟨_, ha, hc, _, he⟩
  obtain ⟨v, hv⟩ := Outward.strict out ha hc
  exact (hv.ne (he v)).elim

theorem OMA.solution : OMA.R_mse_4941096_R2_H2_R1.H2 := by
  dsimp only [OMA.R_mse_4941096_R2_H2_R1.H2]
  intros
  have aux2 := oma_aux_3d389cadaa
  dsimp only [OMA.R_mse_4941096_R2.H2] at aux2
  apply aux2
  all_goals assumption

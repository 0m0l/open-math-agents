import OMAStatements.S_mse_4941096
import Mathlib

/-!
The finite Seymour theorem below reuses the checked combinatorial proof of
opg-seymours-second-neighbourhood-conjecture from Left to Solve PR #6468.
The weighted version uses finite blowups and a separation argument.

For the infinite graph, minimize the out-boundary over nonempty finite sets.
Equality of first and strict second outdegrees forces the minimizer and its
closed out-neighborhood to have equally sized boundaries. A second use of the
finite theorem on the reversed graph within the boundary gives a contradiction.
-/


/-!
The combinatorial core comes from Left to Solve's accepted finite Seymour proof
(https://github.com/lefttosolve2/open-math-agents/pull/6468).
Its exact source blob is 4aead73b35734a653125a264617856fb314eafea.
The finite graph definitions are copied from its registered statement.
-/

namespace FiniteSNC

/-- An oriented graph: no two opposite arcs (so also no loops). -/
def IsOriented {V : Type} (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- The outdegree of `v`: the number of out-neighbours. -/
def outdegree {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj v w)).card

/-- The second outdegree of `v`: the number of vertices at directed distance exactly `2`. -/
def secondOutdegree {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)).card


end FiniteSNC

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

open FiniteSNC

theorem prove_snc (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hg : IsOriented G) :
    ∃ v, outdegree G v ≤ secondOutdegree G v := by
  let H : Rows V := fun v => insert v (univ.filter fun w => G.Adj v w)
  have hmem (u v : V) : v ∈ H u ↔ v = u ∨ G.Adj u v := by simp [H]
  have ho : Oriented H := by
    refine ⟨fun v => (hmem v v).mpr (Or.inl rfl), ?_⟩
    intro u v huv hvu
    rcases (hmem u v).mp huv with h | h
    · exact h.symm
    · exact ((hmem v u).mp hvu).resolve_right (hg _ _ h)
  have h₁ (v : V) : outdegree G v = (H v).card - 1 := by
    have hn : v ∉ univ.filter (fun w => G.Adj v w) := by
      simpa using (fun h : G.Adj v v => hg v v h h)
    simp [H, outdegree, card_insert_of_notMem hn]
  have h₂ (v : V) : secondOutdegree G v = b H (H v) := by
    unfold secondOutdegree b
    apply congrArg Finset.card
    ext w
    simp only [bd, mem_sdiff, mem_close, hmem, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hn, hd, u, hu, huw⟩
      exact ⟨⟨u, Or.inr hu, Or.inr huw⟩, fun h => h.elim hn hd⟩
    · rintro ⟨⟨u, hu, huw⟩, hn⟩
      obtain ⟨hne, hnd⟩ := not_or.mp hn
      exact ⟨hne, hnd, u, hu.resolve_left (fun e => hn (e ▸ huw)),
        huw.resolve_left (fun e => hn (e.symm ▸ hu))⟩
  obtain ⟨v, hv⟩ := not_forall.mp (no_bad H ho)
  exact ⟨v, by rw [h₁, h₂]; exact Nat.le_of_not_lt hv⟩

end SNCProof

open Finset

namespace SNCBridge

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : Finset V :=
  open Classical in univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : Finset V :=
  open Classical in univ.filter (fun w => w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

theorem mem_firstNeighbors {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ firstNeighbors r v ↔ r v w := by
  classical
  simp [firstNeighbors]

theorem mem_secondNeighbors {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  simp [secondNeighbors]

def Unweighted : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (r : V → V → Prop),
    (∀ v, ¬ r v v) → (∀ v u, r v u → ¬ r u v) →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card

def second (out : ℤ → Finset ℤ) (v : ℤ) : Finset ℤ :=
  (out v).biUnion out \ out v

def NatWSNC : Prop :=
  ∀ (out : ℤ → Finset ℤ), (∀ x, x ∉ out x) → (∀ x y, y ∈ out x → x ∉ out y) →
  ∀ (A : Finset ℤ), A.Nonempty → ∀ w : ℤ → ℕ,
    ∃ v ∈ A, ∑ x ∈ out v ∩ A, w x ≤ ∑ x ∈ second out v ∩ A, w x

def WSNC : Prop :=
  ∀ (out : ℤ → Finset ℤ), (∀ x, x ∉ out x) → (∀ x y, y ∈ out x → x ∉ out y) →
  ∀ (A : Finset ℤ), A.Nonempty → ∀ w : ℤ → ℝ, (∀ v, 0 ≤ w v) →
    ∃ v ∈ A, ∑ x ∈ out v ∩ A, w x ≤ ∑ x ∈ second out v ∩ A, w x

theorem nat_weighted (h : Unweighted) : NatWSNC := by
  classical
  intro out hl ha A hA w
  let clones (S : Finset ℤ) : Finset (Σ _ : ℤ, ℕ) := S.sigma (fun x => range (w x))
  have hc (S : Finset ℤ) : (clones S).card = ∑ x ∈ S, w x := by
    simp [clones, card_sigma]
  let K := clones A
  let V := ↥K
  by_cases hn : K.Nonempty
  · let _ : Nonempty V := hn.to_subtype
    let r (u v : V) : Prop := v.val.1 ∈ out u.val.1
    obtain ⟨base, hbase⟩ := h V r (fun x => hl x.val.1) (fun x y => ha x.val.1 y.val.1)
    let v := base.val.1
    have a_mem (x : V) : x.val.1 ∈ A := (mem_sigma.mp x.property).1
    let sub : V ↪ (Σ _ : ℤ, ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
    have hf : (firstNeighbors r base).map sub = clones (out v ∩ A) := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, hq, hqp⟩ := mem_map.mp hp
        change q.val = p at hqp
        subst p
        have he : q.val.1 ∈ out v := mem_firstNeighbors.mp hq
        exact mem_sigma.mpr ⟨mem_inter.mpr ⟨he, a_mem q⟩, (mem_sigma.mp q.property).2⟩
      · intro hp
        obtain ⟨hpa, hpr⟩ := mem_sigma.mp hp
        have hpn : p ∈ K := mem_sigma.mpr ⟨(mem_inter.mp hpa).2, hpr⟩
        exact mem_map.mpr ⟨⟨p, hpn⟩, mem_firstNeighbors.mpr (mem_inter.mp hpa).1, rfl⟩
    have hs : (secondNeighbors r base).map sub ⊆ clones (second out v ∩ A) := by
      intro p hp
      obtain ⟨q, hq, hqp⟩ := mem_map.mp hp
      change q.val = p at hqp
      subst p
      obtain ⟨_, hnot, t, ht, hqt⟩ := mem_secondNeighbors.mp hq
      have hsec : q.val.1 ∈ second out v :=
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t.val.1, ht, hqt⟩, hnot⟩
      exact mem_sigma.mpr ⟨mem_inter.mpr ⟨hsec, a_mem q⟩, (mem_sigma.mp q.property).2⟩
    have hb := card_le_card hs
    rw [card_map] at hb
    have hfirst : (firstNeighbors r base).card = ∑ x ∈ out v ∩ A, w x := by
      rw [← hc, ← hf, card_map]
    exact ⟨v, a_mem base, hfirst ▸ (hbase.trans (hb.trans_eq (hc _)))⟩
  · obtain ⟨v, hv⟩ := hA
    have hz (x : ℤ) (hx : x ∈ A) : w x = 0 := by
      by_contra hzero
      exact hn ⟨⟨x, 0⟩, mem_sigma.mpr ⟨hx, mem_range.mpr (Nat.pos_of_ne_zero hzero)⟩⟩
    refine ⟨v, hv, ?_⟩
    rw [sum_eq_zero (fun x h => hz x (mem_inter.mp h).2)]
    exact Nat.zero_le _

theorem real_weighted (h : NatWSNC) : WSNC := by
  classical
  intro out hl ha A hA w hw
  by_contra! negative
  let d (v : ℤ) := (∑ x ∈ out v ∩ A, w x) - ∑ x ∈ second out v ∩ A, w x
  have hd (v : ℤ) (hv : v ∈ A) : 0 < d v := sub_pos.mpr (negative v hv)
  obtain ⟨u, hu, hu_min⟩ := exists_min_image A d hA
  let k : ℝ := ((A.card : ℝ) + 1) / d u
  have hk : 0 < k := div_pos (by positivity) (hd u hu)
  let a (v : ℤ) : ℕ := ⌊k * w v⌋₊
  obtain ⟨v, hv, hle⟩ := h out hl ha A hA a
  have hlo : k * d u ≤ k * d v := mul_le_mul_of_nonneg_left (hu_min v hv) hk.le
  have hkdu : k * d u = (A.card : ℝ) + 1 := by
    dsimp [k]
    exact div_mul_cancel₀ _ (hd u hu).ne'
  rw [hkdu] at hlo
  have first_bound :
      k * (∑ x ∈ out v ∩ A, w x) ≤ (∑ x ∈ out v ∩ A, (a x : ℝ)) + ((out v ∩ A).card : ℝ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ x ∈ out v ∩ A, ((a x : ℝ) + 1) :=
        sum_le_sum (fun x _ => (Nat.lt_floor_add_one (k * w x)).le)
      _ = _ := by simp [sum_add_distrib]
  have second_bound : (∑ x ∈ second out v ∩ A, (a x : ℝ)) ≤ k * ∑ x ∈ second out v ∩ A, w x := by
    rw [mul_sum]
    exact sum_le_sum (fun x _ => Nat.floor_le (mul_nonneg hk.le (hw x)))
  have hle' : (∑ x ∈ out v ∩ A, (a x : ℝ)) ≤ ∑ x ∈ second out v ∩ A, (a x : ℝ) := by
    exact_mod_cast hle
  have hcard : ((out v ∩ A).card : ℝ) ≤ A.card := by
    exact_mod_cast card_le_card (inter_subset_right (s₁ := out v) (s₂ := A))
  dsimp [d] at hlo
  rw [mul_sub] at hlo
  linarith

def Dual : Prop :=
  ∀ (A : Finset ℤ), A.Nonempty → ∀ (a b : ℤ → Finset ℤ),
    (∀ w : ℤ → ℝ, (∀ v, 0 ≤ w v) →
      ∃ v ∈ A, ∑ x ∈ a v ∩ A, w x ≤ ∑ x ∈ b v ∩ A, w x) →
    ∃ p : ℤ → ℝ, (∀ v, 0 ≤ p v) ∧ (∃ v ∈ A, 0 < p v) ∧
      ∀ x ∈ A, ∑ v ∈ A.filter (fun v => x ∈ a v), p v ≤ ∑ v ∈ A.filter (fun v => x ∈ b v), p v

/-- If every nonnegative weight has a nonpositive row, a probability mixture of
rows is coordinatewise nonpositive. -/
theorem row_mixture {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∃ i, ∑ j, d i j * w j ≤ 0) :
    ∃ p : stdSimplex ℝ ι, ∀ j, ∑ i, p i * d i j ≤ 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := ∑ i, (LinearMap.proj i).smulRight (d i)
  have evalT (p : ι → ℝ) (j : ι) : T p j = ∑ i, p i * d i j := by
    simp [T, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let C : Set (ι → ℝ) := {x | ∀ i, x i ≤ 0}
  let K : Set (ι → ℝ) := T '' stdSimplex ℝ ι
  have convexC : Convex ℝ C := by
    intro x hx y hy a b ha hb _ i
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))
  have closedC : IsClosed C := by
    have he : C = ⋂ i, {x : ι → ℝ | x i ≤ 0} := by ext x; simp [C]
    rw [he]
    exact isClosed_iInter (fun i => isClosed_le (continuous_apply i) continuous_const)
  have convexK : Convex ℝ K := (convex_stdSimplex ℝ ι).linear_image T
  have compactK : IsCompact K := (isCompact_stdSimplex ℝ ι).image T.continuous_of_finiteDimensional
  by_cases separate : Disjoint C K
  · obtain ⟨F, u, v, lo, huv, hi⟩ :=
      geometric_hahn_banach_closed_compact convexC closedC convexK compactK separate
    have hu : 0 < u := by simpa using lo (0 : ι → ℝ) (fun i => le_rfl)
    let w (j : ι) : ℝ := F (Pi.single j 1)
    have hn (j : ι) : 0 ≤ w j := by
      by_contra! neg
      let m := (u + 1) / (-w j)
      have hm : 0 ≤ m := div_nonneg (by linarith) (neg_nonneg.mpr neg.le)
      have hm_eq : m * (-w j) = u + 1 := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
      have inC : -(m • Pi.single j (1 : ℝ)) ∈ C := by
        intro i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Left.neg_nonpos_iff]
        exact mul_nonneg hm (by simp [Pi.single_apply]; split <;> norm_num)
      have lower := lo _ inC
      simp only [map_neg, map_smul, smul_eq_mul] at lower
      change -(m * w j) < u at lower
      rw [mul_neg] at hm_eq
      linarith
    obtain ⟨i, hrow⟩ := h w hn
    have inK : d i ∈ K := by
      refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
      ext j
      simp [evalT, Pi.single_apply, ite_mul, Finset.sum_ite_eq']
    have linear : (∑ j, d i j • Pi.single j (1 : ℝ)) = d i := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, Finset.sum_ite_eq]
    have hF : F (d i) = ∑ j, d i j * w j := by
      calc
        _ = F (∑ j, d i j • Pi.single j (1 : ℝ)) := congrArg (fun x => F x) linear.symm
        _ = _ := by simp [w]
    linarith [hi (d i) inK]
  · obtain ⟨x, hxC, p, hp, rfl⟩ := Set.not_disjoint_iff.mp separate
    exact ⟨⟨p, hp⟩, fun j => evalT p j ▸ hxC j⟩

private theorem sum_subtype_filter (A : Finset ℤ) (f : ℤ → ℝ) (P : ℤ → Prop)
    [DecidablePred P] :
    (∑ v : ↥A, if P v.val then f v.val else 0) = ∑ v ∈ A.filter P, f v := by
  rw [sum_filter, univ_eq_attach]
  exact sum_attach A (fun v => if P v then f v else 0)

theorem dual : Dual := by
  classical
  intro A hA a b h
  let ι := ↥A
  let d (v x : ι) := (if x.val ∈ a v.val then (1 : ℝ) else 0) - if x.val ∈ b v.val then 1 else 0
  have extended (p : ι → ℝ) : ∃ q : ℤ → ℝ, (∀ v : ι, q v.val = p v) ∧
      ((∀ v, 0 ≤ p v) → ∀ v, 0 ≤ q v) := by
    refine ⟨fun v => if hv : v ∈ A then p ⟨v, hv⟩ else 0, ?_, ?_⟩
    · intro v
      simp [v.property]
    · intro hp v
      dsimp only
      split
      · exact hp _
      · exact le_rfl
  have hh (p : ι → ℝ) (hp : ∀ v, 0 ≤ p v) : ∃ v, ∑ x, d v x * p x ≤ 0 := by
    obtain ⟨q, hq, hqn⟩ := extended p
    obtain ⟨v, hv, hle⟩ := h q (hqn hp)
    refine ⟨⟨v, hv⟩, ?_⟩
    have step (B : Finset ℤ) :
        (∑ x : ι, if x.val ∈ B then p x else 0) = ∑ x ∈ B ∩ A, q x := by
      simp_rw [← hq]
      rw [sum_subtype_filter]
      congr 1
      ext x
      simp [and_comm]
    simpa only [d, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, step, sub_nonpos] using hle
  obtain ⟨p, hp⟩ := row_mixture d hh
  obtain ⟨q, hq, hqn⟩ := extended (fun v => p v)
  refine ⟨q, hqn p.property.1, ?_, ?_⟩
  · by_contra! hn
    have impossible : (∑ v : ι, p v) ≤ 0 :=
      sum_nonpos (fun v _ => by rw [← hq]; exact hn v v.property)
    have hone : (∑ v : ι, p v) = 1 := p.property.2
    rw [hone] at impossible
    norm_num at impossible
  · intro x hx
    have hle := hp ⟨x, hx⟩
    simp only [d, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sub_nonpos] at hle
    have step (P : ℤ → Prop) [DecidablePred P] :
        (∑ v : ι, if P v.val then p v else 0) = ∑ v ∈ A.filter P, q v := by
      simp_rw [← hq]
      exact sum_subtype_filter _ _ _
    rw [step (fun v => x ∈ a v), step (fun v => x ∈ b v)] at hle
    exact hle

end SNCBridge

theorem checkedFiniteSNC : SNCBridge.Unweighted := by
  classical
  intro V _ _ _ r _ asymmetric
  let graph : Digraph V := ⟨r⟩
  have oriented : FiniteSNC.IsOriented graph := asymmetric
  obtain ⟨v, good⟩ := SNCProof.prove_snc V graph oriented
  have first : FiniteSNC.outdegree graph v = (SNCBridge.firstNeighbors r v).card := by
    unfold FiniteSNC.outdegree SNCBridge.firstNeighbors
    apply congrArg Finset.card
    ext w
    simp [graph]
  have second : FiniteSNC.secondOutdegree graph v =
      (SNCBridge.secondNeighbors r v).card := by
    unfold FiniteSNC.secondOutdegree SNCBridge.secondNeighbors
    apply congrArg Finset.card
    ext w
    simp [graph]
  exact ⟨v, first ▸ second ▸ good⟩

namespace Frontier
open Finset OMA.S_mse_4941096

def WSNC : Prop := ∀ (out : ℤ → Finset ℤ), (∀ x, x ∉ out x) →
    (∀ x y, y ∈ out x → x ∉ out y) → ∀ (A : Finset ℤ), A.Nonempty →
    ∀ w : ℤ → ℝ, (∀ v, 0 ≤ w v) → ∃ v ∈ A,
      ∑ x ∈ out v ∩ A, w x ≤ ∑ x ∈ second out v ∩ A, w x

def Dual : Prop := ∀ (A : Finset ℤ), A.Nonempty → ∀ (a b : ℤ → Finset ℤ),
    (∀ w : ℤ → ℝ, (∀ v, 0 ≤ w v) → ∃ v ∈ A,
      ∑ x ∈ a v ∩ A, w x ≤ ∑ x ∈ b v ∩ A, w x) →
    ∃ p : ℤ → ℝ, (∀ v, 0 ≤ p v) ∧ (∃ v ∈ A, 0 < p v) ∧ ∀ x ∈ A,
      ∑ v ∈ A.filter (fun v => x ∈ a v), p v ≤ ∑ v ∈ A.filter (fun v => x ∈ b v), p v

abbrev Graph := ℤ → Finset ℤ
abbrev Block := Finset ℤ
def bd (g : Graph) (A : Block) := A.biUnion g \ A
def step (g : Graph) (A : Block) := A ∪ bd g A
def mark (g : Graph) (A : Block) (x : ℤ) := g x \ A
def forward (g : Graph) (A Y : Block) := Y.biUnion g \ step g A
def Least (g : Graph) (A : Block) := A.Nonempty ∧
    ∀ T : Block, T.Nonempty → (bd g A).card ≤ (bd g T).card

variable {g : Graph} {A T X Y : Block} {v x y z : ℤ}

lemma step_left (h : x ∈ A) : x ∈ step g A := mem_union_left _ h
lemma step_right (h : x ∈ bd g A) : x ∈ step g A := mem_union_right _ h
lemma mark_sub (h : x ∈ A) : mark g A x ⊆ bd g A := by
  intro y hy
  obtain ⟨e,n⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,h,e⟩,n⟩
lemma in_step (h : x ∈ A) (e : y ∈ g x) : y ∈ step g A := by
  by_cases a : y ∈ A
  · exact step_left a
  exact step_right (mark_sub h (mem_sdiff.mpr ⟨e,a⟩))

lemma expand (m : Least g A) (ys : Y ⊆ bd g A) :
    Y.card ≤ (forward g A Y).card := by
  have sub : bd g (A ∪ Y) ⊆ (bd g A \ Y) ∪ forward g A Y := by
    intro w hw
    obtain ⟨e,n⟩ := mem_sdiff.mp hw
    have na : w ∉ A := fun h => n (mem_union_left _ h)
    have ny : w ∉ Y := fun h => n (mem_union_right _ h)
    by_cases b : w ∈ bd g A
    · exact mem_union_left _ (mem_sdiff.mpr ⟨b,ny⟩)
    obtain ⟨u,hu,uw⟩ := mem_biUnion.mp e
    have uy : u ∈ Y := (mem_union.mp hu).resolve_left fun h =>
      b (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,h,uw⟩,na⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,uy,uw⟩,
      fun h => b ((mem_union.mp h).resolve_left na)⟩)
  have le := ((m.2 _ (m.1.mono (subset_union_left (s₂ := Y)))).trans
    (card_le_card sub)).trans (card_union_le _ _)
  have cp := card_sdiff_add_card_eq_card ys
  omega

lemma forward_sub (h : x ∈ A) : forward g A (mark g A x) ⊆ second g x \ A := by
  intro y hy
  obtain ⟨e,n⟩ := mem_sdiff.mp hy
  obtain ⟨u,hu,uy⟩ := mem_biUnion.mp e
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,(mem_sdiff.mp hu).1,uy⟩,
    fun a => n (in_step h a)⟩,fun a => n (step_left a)⟩

lemma row_le (hg : exampleGraph g) (m : Least g A) (h : x ∈ A) :
    (second g x ∩ A).card ≤ (g x ∩ A).card := by
  have l := (expand m (mark_sub h)).trans (card_le_card (forward_sub h))
  unfold mark at l
  have := hg.2.2.2.2 x
  have := card_sdiff_add_card_inter (g x) A
  have := card_sdiff_add_card_inter (second g x) A
  omega

lemma transpose_count (A : Block) (a : Graph) (p : ℤ → ℝ) :
    ∑ x ∈ A, ∑ v ∈ A.filter (fun v => x ∈ a v), p v =
      ∑ v ∈ A, p v * (a v ∩ A).card := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter, show A.filter (fun x => x ∈ a v) = a v ∩ A by ext; simp [and_comm]]
  simp [mul_comm]

structure Witness (g : Graph) (A : Block) (p : ℤ → ℝ) : Prop where
  pos : ∀ v, 0 ≤ p v
  active : ∃ v ∈ A, 0 < p v
  balanced : ∀ x ∈ A, ∑ v ∈ A.filter (fun v => x ∈ g v), p v =
    ∑ v ∈ A.filter (fun v => x ∈ second g v), p v
  tight : ∀ v ∈ A, 0 < p v → (second g v ∩ A).card = (g v ∩ A).card

lemma witness (ws : WSNC) (du : Dual) (hg : exampleGraph g) (m : Least g A) :
    ∃ p, Witness g A p := by
  obtain ⟨p,hp,act,le⟩ := du A m.1 g (second g) (ws g hg.1 hg.2.1 A m.1)
  have rows (v : ℤ) (h : v ∈ A) :
      p v * (second g v ∩ A).card ≤ p v * (g v ∩ A).card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast row_le hg m h) (hp v)
  have cols := sum_le_sum le
  rw [transpose_count, transpose_count] at cols
  refine ⟨p,hp,act,?_,?_⟩
  · intro x hx
    apply le_antisymm (le x hx)
    by_contra! h
    have k := sum_lt_sum le ⟨x,hx,h⟩
    rw [transpose_count, transpose_count] at k
    exact (not_lt.mpr (sum_le_sum rows)) k
  · intro x hx px
    apply le_antisymm (row_le hg m hx)
    by_contra! h
    have lt := mul_lt_mul_of_pos_left (show ((second g x ∩ A).card : ℝ) <
        (g x ∩ A).card by exact_mod_cast h) px
    exact (not_lt.mpr cols) (sum_lt_sum rows ⟨x,hx,lt⟩)


variable {p : ℤ → ℝ}

noncomputable def supp (A : Block) (p : ℤ → ℝ) := A.filter fun x => 0 < p x
noncomputable def covered (g : Graph) (A : Block) (p : ℤ → ℝ) := (supp A p).biUnion g ∩ A

lemma from_second (h : Witness g A p) (s : x ∈ supp A p)
    (a : z ∈ A) (e : z ∈ second g x) : z ∈ covered g A p := by
  have ps : 0 < ∑ v ∈ A.filter (fun v => z ∈ second g v), p v :=
    sum_pos' (fun v _ => h.pos v) ⟨x,mem_filter.mpr ⟨(mem_filter.mp s).1,e⟩,(mem_filter.mp s).2⟩
  rw [← h.balanced z a] at ps
  obtain ⟨v,hv,pv⟩ := (sum_pos_iff_of_nonneg (fun v _ => h.pos v)).mp ps
  obtain ⟨va,vz⟩ := mem_filter.mp hv
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨va,pv⟩,vz⟩,a⟩

lemma covered_closed (h : Witness g A p) (c : x ∈ covered g A p) (a : y ∈ A)
    (e : y ∈ g x) : y ∈ covered g A p := by
  obtain ⟨s,hs,sx⟩ := mem_biUnion.mp (mem_inter.mp c).1
  by_cases sy : y ∈ g s
  · exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨s,hs,sy⟩,a⟩
  exact from_second h hs a (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,sx,e⟩,sy⟩)

lemma good (hg : exampleGraph g) (m : Least g A) (h : Witness g A p)
    (s : x ∈ supp A p) : forward g A (mark g A x) = second g x \ A ∧
    (forward g A (mark g A x)).card = (mark g A x).card := by
  obtain ⟨a,w⟩ := mem_filter.mp s
  have l := expand m (mark_sub (g := g) a)
  have r := h.tight x a w
  have t : (second g x \ A).card = (mark g A x).card := by
    unfold mark
    have := hg.2.2.2.2 x
    have := card_sdiff_add_card_inter (g x) A
    have := card_sdiff_add_card_inter (second g x) A
    omega
  have eq := eq_of_subset_of_card_le (forward_sub (g := g) a) (t.le.trans l)
  exact ⟨eq, (congrArg card eq).trans t⟩

lemma inherit_mark (hg : exampleGraph g) (m : Least g A) (h : Witness g A p)
    (s : x ∈ supp A p) (a : y ∈ A) (e : y ∈ g x) : mark g A y ⊆ mark g A x := by
  intro w hw
  obtain ⟨yw,n⟩ := mem_sdiff.mp hw
  refine mem_sdiff.mpr ⟨?_,n⟩
  by_contra nw
  have f : w ∈ second g x \ A :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,e,yw⟩,nw⟩,n⟩
  rw [← (good hg m h s).1] at f
  exact (mem_sdiff.mp f).2 (in_step a yw)

lemma bd_closed (m : Least g A) (t : T.Nonempty) (sub : T ⊆ A)
    (cl : ∀ x ∈ T, ∀ y ∈ A, y ∈ g x → y ∈ T) : bd g T = bd g A := by
  apply eq_of_subset_of_card_le _ (m.2 _ t)
  intro y hy
  obtain ⟨e,n⟩ := mem_sdiff.mp hy
  obtain ⟨x,hx,xy⟩ := mem_biUnion.mp e
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,sub hx,xy⟩,fun a => n (cl x hx y a xy)⟩

lemma all_marks (hg : exampleGraph g) (m : Least g A) (h : Witness g A p) :
    (supp A p).biUnion (mark g A) = bd g A := by
  apply Subset.antisymm (biUnion_subset.mpr fun _ hx => mark_sub (mem_filter.mp hx).1)
  intro y hy
  by_cases t : (covered g A p).Nonempty
  · have eq := bd_closed m t (inter_subset_right) (fun _ hx _ a => covered_closed h hx a)
    rw [← eq] at hy
    obtain ⟨v,hv,vy⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    obtain ⟨s,hs,sv⟩ := mem_biUnion.mp (mem_inter.mp hv).1
    have n : y ∉ A := fun a => (mem_sdiff.mp hy).2 (covered_closed h hv a vy)
    exact mem_biUnion.mpr ⟨s,hs,inherit_mark hg m h hs (mem_inter.mp hv).2 sv
      (mem_sdiff.mpr ⟨vy,n⟩)⟩
  · obtain ⟨s,sa,ps⟩ := h.active
    have hs : s ∈ supp A p := mem_filter.mpr ⟨sa,ps⟩
    have eq := bd_closed m (singleton_nonempty s) (singleton_subset_iff.mpr sa) (by
      intro x hx z a e
      obtain rfl := mem_singleton.mp hx
      exact (t ⟨z, mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hs,e⟩,a⟩⟩).elim)
    have e : y ∈ bd g {s} := eq.symm ▸ hy
    obtain ⟨v,hv,vy⟩ := mem_biUnion.mp (mem_sdiff.mp e).1
    obtain rfl := mem_singleton.mp hv
    exact mem_biUnion.mpr ⟨v,hs,mem_sdiff.mpr ⟨vy,(mem_sdiff.mp hy).2⟩⟩

lemma forward_mono (s : X ⊆ Y) : forward g A X ⊆ forward g A Y := by
  intro w hw
  obtain ⟨e,n⟩ := mem_sdiff.mp hw
  obtain ⟨x,hx,xw⟩ := mem_biUnion.mp e
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,s hx,xw⟩,n⟩

lemma tight_union (m : Least g A) (xs : X ⊆ bd g A) (ys : Y ⊆ bd g A)
    (hx : (forward g A X).card = X.card) (hy : (forward g A Y).card = Y.card) :
    (forward g A (X ∪ Y)).card = (X ∪ Y).card := by
  have eq : forward g A (X ∪ Y) = forward g A X ∪ forward g A Y := by
    unfold forward
    rw [union_biUnion]
    ext; simp only [mem_sdiff, mem_union, or_and_right]
  have sub : forward g A (X ∩ Y) ⊆ forward g A X ∩ forward g A Y :=
    subset_inter (forward_mono inter_subset_left) (forward_mono inter_subset_right)
  have low := (expand m (inter_subset_left.trans xs)).trans (card_le_card sub)
  have l := expand m (union_subset xs ys)
  rw [eq] at l ⊢
  have := card_union_add_card_inter X Y
  have := card_union_add_card_inter (forward g A X) (forward g A Y)
  omega

lemma advance (ws : WSNC) (du : Dual) (hg : exampleGraph g) (m : Least g A) :
    (bd g (step g A)).card = (bd g A).card := by
  obtain ⟨p,h⟩ := witness ws du hg m
  have all (S : Block) (s : S ⊆ supp A p) :
      (forward g A (S.biUnion (mark g A))).card = (S.biUnion (mark g A)).card := by
    induction S using Finset.induction_on with
    | empty => simp [forward]
    | @insert x S n ih =>
      obtain ⟨hx,ss⟩ := insert_subset_iff.mp s
      rw [biUnion_insert]
      exact tight_union m (mark_sub (mem_filter.mp hx).1)
        (biUnion_subset.mpr fun _ hv => mark_sub (mem_filter.mp (ss hv)).1)
        (good hg m h hx).2 (ih ss)
  have b := all _ (Subset.refl _)
  rw [all_marks hg m h] at b
  suffices bd g (step g A) = forward g A (bd g A) by rwa [this]
  apply Subset.antisymm
  · intro y hy
    obtain ⟨e,n⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,xy⟩ := mem_biUnion.mp e
    have xb := (mem_union.mp hx).resolve_left (fun a => n (in_step a xy))
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,xb,xy⟩,n⟩
  · intro y hy
    obtain ⟨e,n⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,xy⟩ := mem_biUnion.mp e
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,step_right hx,xy⟩,n⟩


lemma next_least (ws : WSNC) (du : Dual) (hg : exampleGraph g) (m : Least g A) :
    Least g (step g A) := by
  refine ⟨m.1.mono (fun _ => step_left), fun T t => ?_⟩
  rw [advance ws du hg m]
  exact m.2 T t

lemma next_nested (ws : WSNC) (du : Dual) (hg : exampleGraph g) (m : Least g A)
    (t : T.Nonempty) (sub : T ⊆ A) (same : bd g T = bd g A) :
    bd g (step g T) = bd g (step g A) := by
  have mt : Least g T := ⟨t,by rw [same]; exact m.2⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [advance ws du hg m, advance ws du hg mt, same])
  intro y hy
  obtain ⟨e,n⟩ := mem_sdiff.mp hy
  obtain ⟨x,hx,xy⟩ := mem_biUnion.mp e
  have xb : x ∈ bd g T := by
    rw [same]
    exact (mem_union.mp hx).resolve_left (fun a => n (in_step a xy))
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,step_right xb,xy⟩,?_⟩
  intro k
  rw [step,same] at k
  exact n (union_subset_union sub (Subset.refl _) k)

lemma no_smaller (ws : WSNC) (du : Dual) (hg : exampleGraph g) (m : Least g A)
    (t : T.Nonempty) (sub : T ⊆ A) (same : bd g T = bd g A) : A ⊆ T := by
  intro z za
  by_contra zt
  obtain ⟨v,hv⟩ := t
  let P (x : ℤ) := ∃ U V : Block, Least g U ∧ V.Nonempty ∧ V ⊆ U ∧
    bd g V = bd g U ∧ z ∈ U ∧ z ∉ V ∧ x ∈ V
  have base : P v := ⟨A,T,m,⟨v,hv⟩,sub,same,za,zt,hv⟩
  have next (x y : ℤ) (h : P x) (e : y ∈ g x) : P y := by
    obtain ⟨U,V,mu,nv,s,eq,zu,zv,vx⟩ := h
    refine ⟨step g U, step g V, next_least ws du hg mu, nv.mono (fun _ => step_left),
      ?_, next_nested ws du hg mu nv s eq, step_left zu, ?_, in_step vx e⟩
    · rw [step,step,eq]
      exact union_subset_union s (Subset.refl _)
    · intro hz
      have b := (mem_union.mp hz).resolve_left zv
      rw [eq] at b
      exact (mem_sdiff.mp b).2 zu
  have reach (y : ℤ) (r : Relation.ReflTransGen (fun i j => j ∈ g i) v y) : P y := by
    induction r with
    | refl => exact base
    | tail _ e ih => exact next _ _ ih e
  obtain ⟨U,V,_,_,_,_,_,n,e⟩ := reach z (hg.2.2.1 v z)
  exact n e

lemma full_cover (ws : WSNC) (du : Dual) (hg : exampleGraph g) (m : Least g A)
    (h : Witness g A p) (two : ∃ x ∈ A, ∃ y ∈ A, x ≠ y) (za : z ∈ A) :
    ∃ v ∈ supp A p, z ∈ g v := by
  have t : (covered g A p).Nonempty := by
    by_contra n
    obtain ⟨s,sa,ps⟩ := h.active
    have hs : s ∈ supp A p := mem_filter.mpr ⟨sa,ps⟩
    have sub := singleton_subset_iff.mpr sa
    have eq := bd_closed m (singleton_nonempty s) sub (by
      intro x hx y a e
      obtain rfl := mem_singleton.mp hx
      exact (n ⟨y, mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hs,e⟩,a⟩⟩).elim)
    have one := no_smaller ws du hg m (singleton_nonempty s) sub eq
    obtain ⟨x,hx,y,hy,xy⟩ := two
    exact xy ((mem_singleton.mp (one hx)).trans (mem_singleton.mp (one hy)).symm)
  have eq := bd_closed m t (inter_subset_right) (fun _ hx _ a => covered_closed h hx a)
  have c := no_smaller ws du hg m t inter_subset_right eq za
  exact mem_biUnion.mp (mem_inter.mp c).1

lemma next_exit (m : Least g A) (b : x ∈ bd g A) : (mark g (step g A) x).Nonempty := by
  have l := expand m (singleton_subset_iff.mpr b)
  simpa [forward,mark,← card_pos] using l

lemma minimal_mark (m : Least g A) (hx : X ⊆ bd g A)
    (eq : (forward g A X).card = X.card) (b : z ∈ bd g A)
    (s : mark g (step g A) z ⊆ forward g A X) : z ∈ X := by
  by_contra miss
  have sub : forward g A (insert z X) ⊆ forward g A X := by
    intro y hy
    obtain ⟨e,n⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,xy⟩ := mem_biUnion.mp e
    rcases mem_insert.mp hx with rfl|a
    · exact s (mem_sdiff.mpr ⟨xy,n⟩)
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,a,xy⟩,n⟩
  have l := (expand m (insert_subset b hx)).trans (card_le_card sub)
  rw [eq, card_insert_of_notMem miss] at l
  omega


/-- A set closed under supported predecessors cannot have a supported vertex outside
it reaching every member by a strict two-step path. Apply the weighted finite theorem
to the reversed orientation on that set. -/
lemma reverse_obstruction (ws : WSNC) (hg : exampleGraph g) (h : Witness g A p)
    (ys : Y ⊆ A) (yn : Y.Nonempty)
    (closed : ∀ y ∈ Y, ∀ s ∈ supp A p, y ∈ g s → s ∈ Y)
    (sv : v ∈ supp A p) (outside : v ∉ Y)
    (all : ∀ y ∈ Y, y ∈ second g v) : False := by
  let rev : Graph := fun y => Y.filter fun s => y ∈ g s
  have loop (x : ℤ) : x ∉ rev x := fun e => hg.1 _ (mem_filter.mp e).2
  have no (x y : ℤ) (e : y ∈ rev x) : x ∉ rev y :=
    fun f => hg.2.1 y x (mem_filter.mp e).2 (mem_filter.mp f).2
  obtain ⟨z,hz,le⟩ := ws rev loop no Y yn p h.pos
  let F := A.filter fun s => z ∈ g s
  let D := A.filter fun s => z ∈ second g s
  have first : ∑ s ∈ rev z ∩ Y, p s = ∑ s ∈ F, p s := by
    apply sum_subset
    · intro s hs
      obtain ⟨a,b⟩ := mem_inter.mp hs
      exact mem_filter.mpr ⟨ys b,(mem_filter.mp a).2⟩
    · intro s hs n
      apply le_antisymm _ (h.pos s)
      by_contra! pos
      obtain ⟨a,e⟩ := mem_filter.mp hs
      have y := closed z hz s (mem_filter.mpr ⟨a,pos⟩) e
      exact n (mem_inter.mpr ⟨mem_filter.mpr ⟨y,e⟩,y⟩)
  have sub : insert v (second rev z ∩ Y) ⊆ D := by
    refine insert_subset (mem_filter.mpr ⟨(mem_filter.mp sv).1,all z hz⟩) ?_
    intro s hs
    obtain ⟨q,sy⟩ := mem_inter.mp hs
    obtain ⟨e,n⟩ := mem_sdiff.mp q
    obtain ⟨x,zx,xs⟩ := mem_biUnion.mp e
    exact mem_filter.mpr ⟨ys sy,mem_sdiff.mpr ⟨mem_biUnion.mpr
      ⟨x,(mem_filter.mp xs).2,(mem_filter.mp zx).2⟩,
      fun sz => n (mem_filter.mpr ⟨sy,sz⟩)⟩⟩
  have hi := sum_le_sum_of_subset_of_nonneg sub (f := p) (fun x _ _ => h.pos x)
  rw [sum_insert (show v ∉ second rev z ∩ Y from fun e => outside (mem_inter.mp e).2)] at hi
  have bal : ∑ s ∈ F, p s = ∑ s ∈ D, p s := h.balanced z (ys hz)
  rw [first,bal] at le
  exact (not_lt.mpr (hi.trans le)) (lt_add_of_pos_left _ (mem_filter.mp sv).2)

variable {q : ℤ → ℝ}

lemma lift_predecessor (hg : exampleGraph g) (m : Least g A) (m' : Least g (step g A))
    (h : Witness g A p) (h' : Witness g (step g A) q)
    (s : v ∈ supp (step g A) q) (b : z ∈ bd g A) (e : z ∈ g v) :
    v ∈ bd g A ∧ ∀ x ∈ supp A p, v ∈ g x → z ∈ g x := by
  have incl := inherit_mark hg m' h' s (step_right b) e
  have vb : v ∈ bd g A := by
    apply (mem_union.mp (mem_filter.mp s).1).resolve_left
    intro a
    obtain ⟨y,hy⟩ := next_exit m b
    obtain ⟨vy,n⟩ := mem_sdiff.mp (incl hy)
    exact n (in_step a vy)
  refine ⟨vb,?_⟩
  intro x sx xv
  have sub : mark g (step g A) v ⊆ forward g A (mark g A x) := by
    intro y hy
    obtain ⟨vy,n⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr
      ⟨v,mem_sdiff.mpr ⟨xv,(mem_sdiff.mp vb).2⟩,vy⟩,n⟩
  have hz := minimal_mark m (mark_sub (mem_filter.mp sx).1) (good hg m h sx).2 b
    (incl.trans sub)
  exact (mem_sdiff.mp hz).1

lemma bd_nonempty (hg : exampleGraph g) (a : A.Nonempty) : (bd g A).Nonempty := by
  by_contra n
  obtain ⟨v,hv⟩ := a
  obtain ⟨upper,h⟩ := A.finite_toSet.bddAbove
  have reach (y : ℤ) (r : Relation.ReflTransGen (fun i j => j ∈ g i) v y) : y ∈ A := by
    induction r with
    | refl => exact hv
    | tail _ e ih =>
      exact (mem_union.mp (in_step ih e)).resolve_right (fun b => n ⟨_,b⟩)
  have bad : upper+1 ≤ upper := h (reach _ (hg.2.2.1 v (upper+1)))
  omega

lemma contradiction (ws : WSNC) (du : Dual) (hg : exampleGraph g) (m : Least g A) : False := by
  obtain ⟨p,h⟩ := witness ws du hg m
  have m' := next_least ws du hg m
  obtain ⟨q,h'⟩ := witness ws du hg m'
  let P := fun z => (supp A p).filter fun s => z ∈ g s
  obtain ⟨z,zb,minimal⟩ := exists_min_image (bd g A) (fun z => (P z).card)
    (bd_nonempty hg m.1)
  let Y := (bd g A).filter fun y => P y = P z
  have closed (y : ℤ) (yY : y ∈ Y) (s : ℤ) (hs : s ∈ supp (step g A) q)
      (sy : y ∈ g s) : s ∈ Y := by
    obtain ⟨yb,eq⟩ := mem_filter.mp yY
    obtain ⟨sb,inc⟩ := lift_predecessor hg m m' h h' hs yb sy
    refine mem_filter.mpr ⟨sb,eq_of_subset_of_card_le ?_ (minimal s sb)⟩
    rw [← eq]
    intro u hu
    obtain ⟨us,e⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨us,inc u us e⟩
  have zz : z ∈ (supp A p).biUnion (mark g A) := by rw [all_marks hg m h]; exact zb
  obtain ⟨x,hx,xz⟩ := mem_biUnion.mp zz
  have xa := (mem_filter.mp hx).1
  have xy (y : ℤ) (hy : y ∈ Y) : y ∈ g x := by
    have e : x ∈ P y := by
      rw [(mem_filter.mp hy).2]
      exact mem_filter.mpr ⟨hx,(mem_sdiff.mp xz).1⟩
    exact (mem_filter.mp e).2
  have two : ∃ i ∈ step g A, ∃ j ∈ step g A, i ≠ j :=
    ⟨z,step_right zb,x,step_left xa,fun e => (mem_sdiff.mp zb).2 (e.symm ▸ xa)⟩
  obtain ⟨v,hv,vx⟩ := full_cover ws du hg m' h' two (step_left xa)
  have outside : v ∉ Y := fun e => hg.2.1 v x vx (xy v e)
  refine reverse_obstruction ws hg h' (Y := Y)
    (fun _ a => step_right (mem_filter.mp a).1) ⟨z,mem_filter.mpr ⟨zb,rfl⟩⟩
    closed hv outside ?_
  intro y hy
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,vx,xy y hy⟩,
    fun e => outside (closed y hy v hv e)⟩

theorem impossible (ws : WSNC) (du : Dual) : ¬ ∃ g, exampleGraph g := by
  classical
  rintro ⟨g,hg⟩
  have ex : ∃ n : ℕ, ∃ A : Block, A.Nonempty ∧ (bd g A).card = n :=
    ⟨_,{0},singleton_nonempty _,rfl⟩
  obtain ⟨A,a,e⟩ := Nat.find_spec ex
  apply contradiction ws du hg (A := A)
  refine ⟨a,fun T t => ?_⟩
  rw [e]
  exact Nat.find_min' ex ⟨T,t,rfl⟩

end Frontier

theorem OMA.solution : type_of% @OMA.S_mse_4941096.main :=
  Frontier.impossible
    (SNCBridge.real_weighted (SNCBridge.nat_weighted checkedFiniteSNC))
    SNCBridge.dual

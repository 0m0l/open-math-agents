import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1

/-!
The full degree distribution determines how many vertices of each card degree
were adjacent to the deleted vertex. If every mixed pair in one card consists
of twins, the effect of any incorrect reattachment can be corrected by swapping
one missing neighbor with one surplus neighbor of the same degree. Each swap
preserves the card graph and decreases the number of incorrect attachments.
The residuals require a non-twin pair in every card and split by class sizes.
-/

namespace TwinReattachment

open Classical Finset SimpleGraph

theorem attachment_filter_card {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q (f x)) :
    (univ.filter p).card = (univ.filter q).card := by
  rw [← Fintype.card_subtype p, ← Fintype.card_subtype q]
  exact Fintype.card_congr (Equiv.subtypeEquiv f h)

/-- Swapping two vertices with the same external neighbors is an automorphism. -/
private theorem adjacent_swap {X : Type*} (A : SimpleGraph X) {x y : X}
    (ht : ∀ z, z ≠ x → z ≠ y → (A.Adj x z ↔ A.Adj y z)) :
    ∀ a b, A.Adj (Equiv.swap x y a) (Equiv.swap x y b) ↔ A.Adj a b := by
    intro a b
    by_cases ha : a = x
    · subst a
      by_cases hb : b = x
      · subst b; simp
      by_cases hc : b = y
      · subst b; simpa [Equiv.swap_apply_left,Equiv.swap_apply_right] using (A.adj_comm (u := y) (v := x))
      · rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hb hc]
        exact (ht b hb hc).symm
    · by_cases ha' : a = y
      · subst a
        by_cases hb : b = x
        · subst b; simpa [Equiv.swap_apply_left,Equiv.swap_apply_right] using (A.adj_comm (u := x) (v := y))
        by_cases hc : b = y
        · subst b; simp
        · rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hb hc]
          exact ht b hb hc
      · rw [Equiv.swap_apply_of_ne_of_ne ha ha']
        by_cases hb : b = x
        · subst b
          rw [Equiv.swap_apply_left,A.adj_comm (u := a) (v := y),A.adj_comm (u := a) (v := x)]
          exact (ht a ha ha').symm
        by_cases hc : b = y
        · subst b
          rw [Equiv.swap_apply_right,A.adj_comm (u := a) (v := x),A.adj_comm (u := a) (v := y)]
          exact ht a ha ha'
        · rw [Equiv.swap_apply_of_ne_of_ne hb hc]

theorem match_by_twins {X : Type*} [Fintype X] (A : SimpleGraph X)
    (d : X → ℕ) (p q : X → Prop)
    (hc : ∀ t, (univ.filter (fun x => d x = t ∧ p x)).card =
      (univ.filter (fun x => d x = t ∧ q x)).card)
    (ht : ∀ x y, d x = d y → p x → ¬ p y →
      ∀ z, z ≠ x → z ≠ y → (A.Adj x z ↔ A.Adj y z)) :
    ∃ e : A ≃g A, ∀ x, p x ↔ q (e x) := by
  let P (t : ℕ) := univ.filter (fun x : X => d x = t ∧ p x)
  let Q (q : X → Prop) (t : ℕ) := univ.filter (fun x : X => d x = t ∧ q x)
  let Bad (q : X → Prop) := univ.filter (fun x : X => p x ∧ ¬ q x)
  have Aux (n : ℕ) : ∀ q : X → Prop, (Bad q).card = n →
      (∀ t, (P t).card = (Q q t).card) → ∃ e : A ≃g A, ∀ x, p x ↔ q (e x) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hcard hcount
      by_cases bad : (Bad q).Nonempty
      · obtain ⟨x,hx⟩ := bad
        have ⟨hpx,hnqx⟩ := (mem_filter.mp hx).2
        let t := d x
        have hPx : x ∈ P t := by simp [P,t,hpx]
        have hQx : x ∉ Q q t := by simp [Q,hnqx]
        have hy : ∃ y ∈ Q q t, y ∉ P t := by
          by_contra! h
          have eq := eq_of_subset_of_card_le h (hcount t).le
          exact hQx (eq ▸ hPx)
        obtain ⟨y,hyQ,hyP⟩ := hy
        have ⟨hdy,hqy⟩ := (mem_filter.mp hyQ).2
        have hnpy : ¬ p y := fun h => hyP (mem_filter.mpr ⟨mem_univ _,hdy,h⟩)
        let S : A ≃g A := ⟨Equiv.swap x y, adjacent_swap A (ht x y hdy.symm hpx hnpy) _ _⟩
        let q' : X → Prop := fun z => q (S z)
        have swapd (z : X) : d (S z) = d z := by
          change d (Equiv.swap x y z) = d z
          by_cases hzx : z = x
          · subst z; simpa [Equiv.swap_apply_left] using hdy
          by_cases hzy : z = y
          · subst z; simpa [Equiv.swap_apply_right] using hdy.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        have hcount' (s : ℕ) : (P s).card = (Q q' s).card := by
          rw [hcount s]
          symm
          unfold Q
          refine attachment_filter_card S.toEquiv (fun z => d z = s ∧ q' z)
            (fun z => d z = s ∧ q z) (fun z => ?_)
          change d z = s ∧ q (S z) ↔ d (S z) = s ∧ q (S z)
          rw [swapd]
        have bad_eq : Bad q' = (Bad q).erase x := by
          ext z
          by_cases he : z = x
          · subst z
            simp [Bad,q',S,hqy]
          by_cases he' : z = y
          · subst z
            simp [Bad,hnpy]
          · have hs : S z = z := Equiv.swap_apply_of_ne_of_ne he he'
            simp [Bad,q',hs,he]
        have less : (Bad q').card < n := by
          rw [bad_eq,← hcard]
          exact card_erase_lt_of_mem hx
        obtain ⟨e,he⟩ := ih _ less q' rfl hcount'
        exact ⟨e.trans S,he⟩
      · have hpq (x : X) (pX : p x) : q x := by
          by_contra hq
          exact bad ⟨x,mem_filter.mpr ⟨mem_univ _,pX,hq⟩⟩
        refine ⟨.refl, fun x => ⟨hpq x, ?_⟩⟩
        intro hq
        have sub : P (d x) ⊆ Q q (d x) := by
          intro y hy
          obtain ⟨he,hp⟩ := (mem_filter.mp hy).2
          exact mem_filter.mpr ⟨mem_univ _,he,hpq y hp⟩
        have eq := eq_of_subset_of_card_le sub (hcount (d x)).ge
        have H : x ∈ Q q (d x) := by simpa [Q] using hq
        exact (mem_filter.mp (eq ▸ H : x ∈ P (d x))).2.2
  exact Aux (Bad q).card q rfl hc


end TwinReattachment

namespace TwinReattachment

open Classical Finset SimpleGraph ReconstructionConjecture
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

/-- It suffices that every mixed pair in a card be externally indistinguishable. -/
theorem reconstruct_of_twin_card {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (v : V)
    (ht : ∀ u w : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w →
      G.Adj u v → ¬ G.Adj w v →
      ∀ z : ({v}ᶜ : Set V), z ≠ u → z ≠ w → (G.Adj u z ↔ G.Adj w z)) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ,hc⟩ := h
  obtain ⟨φ⟩ := hc v
  let C := ({v}ᶜ : Set V)
  let D := ({σ v}ᶜ : Set W)
  let restrictσ : C ≃ D := Equiv.subtypeEquiv σ (by intro x; simp [C,D])
  let compare : C ≃ C := restrictσ.trans φ.toEquiv.symm
  let d (u : C) := (G.induce {v}ᶜ).degree u
  let p (u : C) := G.Adj u v
  let q (u : C) := H.Adj (φ u) (σ v)
  have hG (u : C) : d u+(if p u then 1 else 0) = G.degree u := induce_degree G v u
  have hH (u : C) : d u+(if q u then 1 else 0) = H.degree (φ u) := by
    have hdeg := induce_degree H (σ v) (φ u)
    have hφ := iso_degree φ u
    change (H.induce {σ v}ᶜ).degree (φ u) = d u at hφ
    change (H.induce {σ v}ᶜ).degree (φ u) + (if q u then 1 else 0) = H.degree (φ u) at hdeg
    omega
  have topCounts (t : ℕ) :
      (univ.filter fun u : C => t < d u+(if p u then 1 else 0)).card =
        (univ.filter fun u : C => t < d u+(if q u then 1 else 0)).card := by
    refine attachment_filter_card compare
      (fun u => t < d u + (if p u then 1 else 0))
      (fun u => t < d u + (if q u then 1 else 0)) (fun u => ?_)
    have hcomp : φ (compare u) = restrictσ u := φ.toEquiv.apply_symm_apply _
    rw [hG,hH,hcomp]
    change t < G.degree u ↔ t < H.degree (σ u)
    rw [deg_hyp hV G H σ hc u]
  have fiberCounts (t : ℕ) : (univ.filter (fun u => d u = t ∧ p u)).card =
      (univ.filter (fun u => d u = t ∧ q u)).card := by
    have H := topCounts t
    rwa [CardReattachment.threshold_count, CardReattachment.threshold_count,
      Nat.add_left_cancel_iff] at H
  obtain ⟨e,he⟩ := match_by_twins (G.induce {v}ᶜ) d p q fiberCounts ht
  let φ' : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ := e.trans φ
  have hN (u : C) : G.Adj u v ↔ H.Adj (φ' u) (σ v) := he u
  let cardEquiv : {u // u ≠ v} ≃ {u // u ≠ σ v} := φ'.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr cardEquiv).trans (Equiv.optionSubtypeNe (σ v)))
  have fv : f v = σ v := by
    unfold f
    rw [Equiv.trans_apply,Equiv.optionSubtypeNe_symm_self]
    rfl
  have fu (u : V) (hu : u ≠ v) : f u = (φ' ⟨u,hu⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply,Equiv.optionSubtypeNe_symm_of_ne hu]
    rfl
  refine ⟨⟨f,?_⟩⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · rw [ha,hb,fv]
    exact iff_of_false H.irrefl G.irrefl
  · rw [ha,fv,fu b hb,H.adj_comm,G.adj_comm]
    exact (hN ⟨b,hb⟩).symm
  · rw [hb,fv,fu a ha]
    exact (hN ⟨a,ha⟩).symm
  · rw [fu a ha,fu b hb]
    exact φ'.map_rel_iff


end TwinReattachment

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R2

open Classical SimpleGraph ReconstructionConjecture TwinReattachment

/-- The remaining cards with a non-twin ambiguity and a small degree class. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w z : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
        G.Adj u v ∧ ¬ G.Adj w v ∧ z ≠ u ∧ z ≠ w ∧ ¬ (G.Adj u z ↔ G.Adj w z)) →
      (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2 →
      (∃ d : ℕ, let c := (Finset.univ.filter (fun v : V => G.degree v = d)).card
        0 < c ∧ c ≤ 2) → Nonempty (G ≃g H)

/-- The remaining cards with a non-twin ambiguity and both degree classes large. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w z : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
        G.Adj u v ∧ ¬ G.Adj w v ∧ z ≠ u ∧ z ≠ w ∧ ¬ (G.Adj u z ↔ G.Adj w z)) →
      (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2 →
      (∀ d : ℕ, let c := (Finset.univ.filter (fun v : V => G.degree v = d)).card
        0 < c → 3 ≤ c) → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1.H1 := by
  intro hSmall hLarge V W _ _ hV G H hregular hcon hccon hDeck _hmixed hdegrees
  by_cases ht : ∃ v : V, ∀ u w : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w →
      G.Adj u v → ¬ G.Adj w v →
      ∀ z : ({v}ᶜ : Set V), z ≠ u → z ≠ w → (G.Adj u z ↔ G.Adj w z)
  · obtain ⟨v,hv⟩ := ht
    exact reconstruct_of_twin_card hV G H hDeck v hv
  · have hbad (v : V) : ∃ u w z : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
        G.Adj u v ∧ ¬ G.Adj w v ∧ z ≠ u ∧ z ≠ w ∧ ¬ (G.Adj u z ↔ G.Adj w z) := by
      by_contra hNo
      refine ht ⟨v,fun u w he hu hw z hzu hzw => ?_⟩
      by_contra hDiff
      exact hNo ⟨u,w,z,he,hu,hw,hzu,hzw,hDiff⟩
    by_cases hsmall : ∃ d : ℕ, let c := (Finset.univ.filter (fun v : V => G.degree v = d)).card
        0 < c ∧ c ≤ 2
    · exact hSmall hV G H hregular hcon hccon hDeck hbad hdegrees hsmall
    · apply hLarge hV G H hregular hcon hccon hDeck hbad hdegrees
      intro d
      change 0 < (Finset.univ.filter (fun v : V => G.degree v = d)).card →
        3 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card
      intro hc
      by_contra! hl
      exact hsmall ⟨d,hc,by omega⟩

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R2

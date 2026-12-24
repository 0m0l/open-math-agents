import OMAStatements.S_mse_23945
import Mathlib

/-!
# Reduction of Math.SE 23945 (connectivity, complement-connectivity, and 2-connectedness)

Distinct from `R1` (which splits by common `r`-regularity), this reduction splits
`OMA.S_mse_23945.main` by connectivity, complement connectivity, and 2-connectedness:

1. `H1`: Disconnected graphs on `|V| ≥ 3` vertices are reconstructible (no `¬ HasK4Minor` needed).
2. Complement reduction (proved inside `main`): `sameDeck_compl` shows `SameDeck G H → SameDeck Gᶜ Hᶜ`
   and `iso_of_compl_iso` lifts `Gᶜ ≃g Hᶜ` back to `G ≃g H`, so `¬ Gᶜ.Connected` reduces directly
   to `H1`.
3. Small-order elimination (proved inside `main`): `not_both_connected_card_three` shows no graph on
   `3` vertices is simultaneously connected with a connected complement (each would have degree sum
   at least `4`, contradicting total degree sum `6`), forcing `4 ≤ Fintype.card V`.
4. Remaining split (`G.Connected ∧ Gᶜ.Connected ∧ 4 ≤ |V|`):
   * `H2`: separable case (`∃ c, ¬ (G.induce {u | u ≠ c}).Connected`);
   * `H3`: 2-connected case (`∀ c, (G.induce {u | u ≠ c}).Connected`).
-/

namespace OMA.R_mse_23945_R2

open OMA.S_mse_23945

private theorem sameDeck_compl {V : Type} {G H : SimpleGraph V} (hD : SameDeck G H) :
    SameDeck Gᶜ Hᶜ := by
  obtain ⟨σ, hσ⟩ := hD
  refine ⟨σ, fun v => ?_⟩
  obtain ⟨φ⟩ := hσ v
  exact ⟨{
    toEquiv := φ.toEquiv
    map_rel_iff' := fun {a b} => by
      show Hᶜ.Adj (φ a).1 (φ b).1 ↔ Gᶜ.Adj a.1 b.1
      rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
      have hne : (φ a).1 ≠ (φ b).1 ↔ a.1 ≠ b.1 :=
        ⟨fun h hab => h (congrArg Subtype.val (congrArg φ (Subtype.ext hab))),
         fun h hab => h (congrArg Subtype.val (φ.injective (Subtype.ext hab)))⟩
      have hadj : H.Adj (φ a).1 (φ b).1 ↔ G.Adj a.1 b.1 :=
        φ.map_adj_iff (v := a) (w := b)
      exact and_congr hne (not_congr hadj) }⟩

private def iso_of_compl_iso {V : Type} {G H : SimpleGraph V} (φ : Gᶜ ≃g Hᶜ) :
    G ≃g H :=
  { toEquiv := φ.toEquiv
    map_rel_iff' := fun {a b} => by
      show H.Adj (φ a) (φ b) ↔ G.Adj a b
      by_cases hab : a = b
      · subst hab
        simp
      · have hfab : φ a ≠ φ b := fun h => hab (φ.injective h)
        have h : Hᶜ.Adj (φ a) (φ b) ↔ Gᶜ.Adj a b := φ.map_adj_iff (v := a) (w := b)
        rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj] at h
        have h' : ¬ H.Adj (φ a) (φ b) ↔ ¬ G.Adj a b := by
          simpa [hab, hfab] using h
        exact not_iff_not.mp h' }

private theorem deg_sum_ge_four_of_connected_card_three {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (hV : Fintype.card V = 3) (hK : K.Connected) :
    4 ≤ ∑ v : V, (K.neighborFinset v).card := by
  have hpos : ∀ v : V, 1 ≤ (K.neighborFinset v).card := by
    intro v
    have hcard : 0 < (Finset.univ.erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    obtain ⟨p⟩ := hK.preconnected v w
    cases p with
    | nil => exact absurd rfl (Finset.mem_erase.mp hw).1.symm
    | @cons _ u _ hvu _ =>
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset K v u).mpr hvu⟩
  have hex2 : ∃ v : V, 2 ≤ (K.neighborFinset v).card := by
    by_contra hno
    push Not at hno
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let a : V := Classical.arbitrary V
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (K.neighborFinset a).card by
      have := hpos a; omega)
    have hab : K.Adj a b := (SimpleGraph.mem_neighborFinset K a b).mp hb
    have hne_ab : a ≠ b := K.ne_of_adj hab
    have ha_eq : K.neighborFinset a = {b} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx => by
        by_contra hxb
        have hsub : ({b, x} : Finset V) ⊆ K.neighborFinset a := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hb
          · exact hx
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hxb)] at hc
        have := hno a; omega⟩
    have hab' : a ∈ K.neighborFinset b := (SimpleGraph.mem_neighborFinset K b a).mpr hab.symm
    have hb_eq : K.neighborFinset b = {a} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hab', fun x hx => by
        by_contra hxa
        have hsub : ({a, x} : Finset V) ⊆ K.neighborFinset b := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hab'
          · exact hx
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hxa)] at hc
        have := hno b; omega⟩
    have hc_pos : 0 < (Finset.univ \ ({a, b} : Finset V)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hne_ab, hV]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hc_pos
    have hc_not : c ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hc).2
    have hca : c ≠ a := fun h => hc_not (by simp [h])
    have hcb : c ≠ b := fun h => hc_not (by simp [h])
    obtain ⟨p⟩ := hK.preconnected a c
    have hstay : ∀ {u v : V}, K.Walk u v → (u = a ∨ u = b) → (v = a ∨ v = b) := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u x v hux _ ih =>
          intro hu
          apply ih
          rcases hu with rfl | rfl
          · right
            have hx : x ∈ K.neighborFinset a := (SimpleGraph.mem_neighborFinset K a x).mpr hux
            rw [ha_eq, Finset.mem_singleton] at hx
            exact hx
          · left
            have hx : x ∈ K.neighborFinset u := (SimpleGraph.mem_neighborFinset K u x).mpr hux
            rw [hb_eq, Finset.mem_singleton] at hx
            exact hx
    rcases hstay p (Or.inl rfl) with rfl | rfl
    · exact hca rfl
    · exact hcb rfl
  obtain ⟨v₀, hv₀⟩ := hex2
  have hsum : ∑ _v : V, (1 : ℕ) + 1 ≤ ∑ v : V, (K.neighborFinset v).card := by
    have h1 : ∑ v : V, (if v = v₀ then 2 else 1) ≤ ∑ v : V, (K.neighborFinset v).card := by
      apply Finset.sum_le_sum
      intro v _
      by_cases h : v = v₀
      · subst h; simpa using hv₀
      · simpa [h] using hpos v
    have h2 : ∑ v : V, (if v = v₀ then 2 else 1) = ∑ _v : V, (1 : ℕ) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun v => if v = v₀ then 2 else 1) (Finset.mem_univ v₀),
          ← Finset.add_sum_erase Finset.univ (fun _ => (1 : ℕ)) (Finset.mem_univ v₀)]
      have hrest : ∑ x ∈ Finset.univ.erase v₀, (if x = v₀ then 2 else 1) =
          ∑ _x ∈ Finset.univ.erase v₀, (1 : ℕ) :=
        Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
      rw [if_pos rfl, hrest]
      omega
    omega
  have hcard_sum : ∑ _v : V, (1 : ℕ) = 3 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hV]
  omega

private theorem not_both_connected_card_three {V : Type} [Fintype V]
    (G : SimpleGraph V) (hV : Fintype.card V = 3) (hG : G.Connected) (hGc : Gᶜ.Connected) :
    False := by
  classical
  have h1 := deg_sum_ge_four_of_connected_card_three G hV hG
  have h2 := deg_sum_ge_four_of_connected_card_three Gᶜ hV hGc
  have hpair : ∀ v : V, (G.neighborFinset v).card + (Gᶜ.neighborFinset v).card = 2 := by
    intro v
    have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro u h1' h2'
      rw [SimpleGraph.mem_neighborFinset] at h1' h2'
      rw [SimpleGraph.compl_adj] at h2'
      exact h2'.2 h1'
    have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, SimpleGraph.compl_adj]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact (G.ne_of_adj h).symm
        · exact h.symm
      · intro huv
        by_cases h : G.Adj v u
        · exact Or.inl h
        · exact Or.inr ⟨huv.symm, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV]
  have hsum : ∑ v : V, ((G.neighborFinset v).card + (Gᶜ.neighborFinset v).card) = 6 := by
    simp_rw [hpair]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hV]
  rw [Finset.sum_add_distrib] at hsum
  omega

/-- Disconnected graphs on at least three vertices with the same deck are isomorphic. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], 3 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V, ¬ G.Connected → SameDeck G H → Nonempty (G ≃g H)

/-- Connected separable (not 2-connected) partial 2-trees with connected complement on at least
four vertices are reconstructible. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 4 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → Gᶜ.Connected →
      (∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected) →
      Nonempty (G ≃g H)

/-- 2-connected partial 2-trees with connected complement on at least four vertices are
reconstructible. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V], 4 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → Gᶜ.Connected →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_23945.main := by
  intro h1 h2 h3 V _ hV G H hK4G hK4H hD
  by_cases hG : G.Connected
  · by_cases hGc : Gᶜ.Connected
    · have hV4 : 4 ≤ Fintype.card V := by
        by_contra hlt
        exact not_both_connected_card_three G (by omega) hG hGc
      by_cases hcut : ∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected
      · exact h2 V hV4 G H hK4G hK4H hD hG hGc hcut
      · push Not at hcut
        exact h3 V hV4 G H hK4G hK4H hD hG hGc hcut
    · obtain ⟨φ⟩ := h1 V hV Gᶜ Hᶜ hGc (sameDeck_compl hD)
      exact ⟨iso_of_compl_iso φ⟩
  · exact h1 V hV G H hG hD

end OMA.R_mse_23945_R2

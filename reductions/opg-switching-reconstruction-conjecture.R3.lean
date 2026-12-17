import OMAStatements.S_opg_switching_reconstruction_conjecture

/-!
# Reduction `opg-switching-reconstruction-conjecture.R3`

Establishes Stanley's degree-sum and degree-sequence reconstruction from the switching deck for
every finite simple graph on `n ≥ 5` vertices:
1. Proves the exact switching degree-sum identity
   `∑ x, deg(switch G v, x) = (∑ x, deg(G, x)) + 2(n - 1) - 4 deg(G, v)` in `ℤ`.
2. Sums over `v ∈ V` using the deck bijection `σ` and cancels `n - 4 ≥ 1` to recover
   `∑ x, G.degree x = ∑ x, H.degree x` and `∀ v, G.degree v = H.degree (σ v)` unconditionally.
3. Discharges empty graphs (`∀ v, G.degree v = 0`) and complete graphs
   (`∀ v, G.degree v = n - 1`) directly via `Equiv.refl V`.
4. Splits the remaining nontrivial graphs into Stanley's resolved residue classes
   `n % 4 ≠ 0` (`H1`) and the open `4 ∣ n` (`8 ≤ n`) core (`H2`).
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R3

open OMA.S_opg_switching_reconstruction_conjecture
open scoped BigOperators

private lemma switch_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v x y : V) :
    (switch G v).Adj x y ↔ x ≠ y ∧ (if x = v ∨ y = v then ¬ G.Adj x y else G.Adj x y) := by
  unfold switch
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · refine ⟨hne, ?_⟩
      by_cases hv : x = v ∨ y = v
      · have hv' : y = v ∨ x = v := hv.symm
        rw [if_pos hv]
        rw [if_pos hv'] at h
        exact fun hadj => h hadj.symm
      · have hv' : ¬ (y = v ∨ x = v) := fun h' => hv h'.symm
        rw [if_neg hv]
        rw [if_neg hv'] at h
        exact h.symm
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

private lemma switch_degree_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) [DecidableRel (switch G v).Adj] :
    ((switch G v).degree v : ℤ) = (Fintype.card V - 1 : ℤ) - (G.degree v : ℤ) := by
  have hpart :
      (switch G v).neighborFinset v ∪ G.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
      Finset.mem_univ, and_true, switch_adj]
    by_cases hwv : w = v
    · subst hwv
      simp
    · have hvw : v ≠ w := Ne.symm hwv
      simp [hwv, hvw]
      exact (em (G.Adj v w)).symm
  have hdisj : Disjoint ((switch G v).neighborFinset v) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [SimpleGraph.mem_neighborFinset, switch_adj] at h1
    rw [SimpleGraph.mem_neighborFinset] at h2
    simp at h1
    exact h1.2 h2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcast : ((switch G v).degree v : ℤ) + (G.degree v : ℤ) = (Fintype.card V : ℤ) - 1 := by
    have hnat : (switch G v).degree v + G.degree v = Fintype.card V - 1 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hcard.symm
    omega
  linarith

private lemma switch_degree_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v x : V} [DecidableRel (switch G v).Adj]
    (hxv : x ≠ v) :
    ((switch G v).degree x : ℤ) =
      (G.degree x : ℤ) + (if G.Adj x v then -1 else 1) := by
  by_cases hadj : G.Adj x v
  · rw [if_pos hadj]
    have hEq : (switch G v).neighborFinset x = (G.neighborFinset x).erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, switch_adj]
      by_cases hwv : w = v
      · subst hwv
        simp [hxv, hadj]
      · by_cases hxw : x = w
        · subst hxw
          simp
        · simp [hxv, hwv, hxw]
    have hvmem : v ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x v).mpr hadj
    have hdeg_pos : 1 ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hvmem⟩
    have hcard : (switch G v).degree x = G.degree x - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hEq, Finset.card_erase_of_mem hvmem]
    omega
  · rw [if_neg hadj]
    have hEq : (switch G v).neighborFinset x = insert v (G.neighborFinset x) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, switch_adj]
      by_cases hwv : w = v
      · subst hwv
        simp [hxv, hadj]
      · by_cases hxw : x = w
        · subst hxw
          simp [hxv]
        · simp [hxv, hwv, hxw]
    have hvnot : v ∉ G.neighborFinset x := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj
    have hcard : (switch G v).degree x = G.degree x + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hEq, Finset.card_insert_of_notMem hvnot]
    omega

private lemma sum_degrees_switch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) [DecidableRel (switch G v).Adj] :
    (∑ x : V, ((switch G v).degree x : ℤ)) =
      (∑ x : V, (G.degree x : ℤ)) + 2 * ((Fintype.card V : ℤ) - 1) - 4 * (G.degree v : ℤ) := by
  have hsplit1 : (∑ x : V, ((switch G v).degree x : ℤ)) =
      ((switch G v).degree v : ℤ) + ∑ x ∈ Finset.univ.erase v, ((switch G v).degree x : ℤ) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)).symm
  have hsplit2 : (∑ x : V, (G.degree x : ℤ)) =
      (G.degree v : ℤ) + ∑ x ∈ Finset.univ.erase v, (G.degree x : ℤ) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)).symm
  have herase :
      (∑ x ∈ Finset.univ.erase v, ((switch G v).degree x : ℤ)) =
        (∑ x ∈ Finset.univ.erase v, (G.degree x : ℤ)) +
        ∑ x ∈ Finset.univ.erase v, (if G.Adj x v then (-1 : ℤ) else 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    exact switch_degree_ne G (Finset.mem_erase.mp hx).1
  have hsign :
      (∑ x ∈ Finset.univ.erase v, (if G.Adj x v then (-1 : ℤ) else 1)) =
        ((Fintype.card V : ℤ) - 1) - 2 * (G.degree v : ℤ) := by
    have hterm : ∀ x ∈ Finset.univ.erase v,
        (if G.Adj x v then (-1 : ℤ) else 1) = (1 : ℤ) - (if G.Adj v x then 2 else 0) := by
      intro x _
      by_cases h : G.Adj v x
      · simp [h, h.symm]
      · have h' : ¬ G.Adj x v := fun h1 => h h1.symm
        simp [h, h']
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hfilt :
        (∑ x ∈ Finset.univ.erase v, (if G.Adj v x then (2 : ℤ) else 0)) =
          2 * (G.degree v : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have hset : (Finset.univ.erase v).filter (fun x => G.Adj v x) = G.neighborFinset v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [hset, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
    rw [hfilt, nsmul_eq_mul, mul_one]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  rw [hsplit1, hsplit2, herase, hsign, switch_degree_self G v]
  ring

private lemma iso_sum_degrees_eq {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    (∑ x : V, (G₁.degree x : ℤ)) = ∑ y : V, (G₂.degree y : ℤ) := by
  rw [← Equiv.sum_comp e.toEquiv (fun y => (G₂.degree y : ℤ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd : G₁.degree x = G₂.degree (e x) := (e.degree_eq x).symm
  exact congrArg Int.ofNat hd

private lemma degree_match_of_deck {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h5 : 5 ≤ Fintype.card V) (σ : V ≃ V)
    (hdeck : ∀ v : V, Nonempty (switch G v ≃g switch H (σ v))) :
    (∑ x : V, G.degree x = ∑ x : V, H.degree x) ∧ ∀ v : V, G.degree v = H.degree (σ v) := by
  classical
  have hper_v : ∀ v : V,
      (∑ x : V, (G.degree x : ℤ)) - 4 * (G.degree v : ℤ) =
        (∑ x : V, (H.degree x : ℤ)) - 4 * (H.degree (σ v) : ℤ) := by
    intro v
    obtain ⟨e⟩ := hdeck v
    have heq := iso_sum_degrees_eq e
    rw [sum_degrees_switch G v, sum_degrees_switch H (σ v)] at heq
    linarith
  have hsum_eq : (∑ x : V, (G.degree x : ℤ)) = ∑ x : V, (H.degree x : ℤ) := by
    have htot :
        (∑ v : V, ((∑ x : V, (G.degree x : ℤ)) - 4 * (G.degree v : ℤ))) =
          ∑ v : V, ((∑ x : V, (H.degree x : ℤ)) - 4 * (H.degree (σ v) : ℤ)) :=
      Finset.sum_congr rfl fun v _ => hper_v v
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at htot
    rw [Equiv.sum_comp σ (fun y => (H.degree y : ℤ))] at htot
    have hfac : ((Fintype.card V : ℤ) - 4) * ((∑ x : V, (G.degree x : ℤ)) - ∑ x : V, (H.degree x : ℤ)) = 0 := by
      linarith
    have hne : (Fintype.card V : ℤ) - 4 ≠ 0 := by omega
    have hsub := (mul_eq_zero.mp hfac).resolve_left hne
    linarith
  refine ⟨?_, ?_⟩
  · have h1 : ((∑ x : V, G.degree x : ℕ) : ℤ) = ((∑ x : V, H.degree x : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum] using hsum_eq
    exact Int.ofNat.inj h1
  · intro v
    have hv := hper_v v
    have hdeg_z : (G.degree v : ℤ) = (H.degree (σ v) : ℤ) := by linarith
    exact Int.ofNat.inj hdeg_z

private lemma iso_of_all_deg_zero {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ v, G.degree v = 0) (hH : ∀ v, H.degree v = 0) : Nonempty (G ≃g H) := by
  refine ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := fun {a b} => ?_ }⟩
  have hGa : ¬ G.Adj a b := by
    intro hadj
    have hpos : 0 < G.degree a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hadj⟩
    have h0 := hG a
    omega
  have hHa : ¬ H.Adj a b := by
    intro hadj
    have hpos : 0 < H.degree a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset H a b).mpr hadj⟩
    have h0 := hH a
    omega
  simp [hGa, hHa]

private lemma iso_of_all_deg_max {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ v, G.degree v = Fintype.card V - 1)
    (hH : ∀ v, H.degree v = Fintype.card V - 1) : Nonempty (G ≃g H) := by
  have hall : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      (∀ v, K.degree v = Fintype.card V - 1) → ∀ a b : V, K.Adj a b ↔ a ≠ b := by
    intro K _ hK a b
    constructor
    · exact K.ne_of_adj
    · intro hab
      have hsub : K.neighborFinset a ⊆ Finset.univ.erase a := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨(K.ne_of_adj ((SimpleGraph.mem_neighborFinset K a w).mp hw)).symm,
          Finset.mem_univ w⟩
      have hcard : (K.neighborFinset a).card = (Finset.univ.erase a).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hK a,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      have hEq : K.neighborFinset a = Finset.univ.erase a := Finset.eq_of_subset_of_card_le hsub hcard.ge
      have hb : b ∈ K.neighborFinset a := by
        rw [hEq]
        exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      exact (SimpleGraph.mem_neighborFinset K a b).mp hb
  refine ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := fun {a b} => ?_ }⟩
  change H.Adj a b ↔ G.Adj a b
  rw [hall H hH a b, hall G hG a b]

/-- Stanley's resolved residue classes (`Fintype.card V % 4 ≠ 0`) for nontrivial graphs with
matched switching decks and matched vertex degrees. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj],
    5 ≤ Fintype.card V → Fintype.card V % 4 ≠ 0 →
    (∃ v, 0 < G.degree v) → (∃ v, G.degree v < Fintype.card V - 1) →
    (∃ σ : V ≃ V, (∀ v, G.degree v = H.degree (σ v)) ∧
      ∀ v : V, Nonempty (switch G v ≃g switch H (σ v))) →
    Nonempty (G ≃g H)

/-- The open `4 ∣ Fintype.card V` (`8 ≤ Fintype.card V`) core for nontrivial graphs with
matched switching decks and matched vertex degrees. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj],
    8 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    (∃ v, 0 < G.degree v) → (∃ v, G.degree v < Fintype.card V - 1) →
    (∃ σ : V ≃ V, (∀ v, G.degree v = H.degree (σ v)) ∧
      ∀ v : V, Nonempty (switch G v ≃g switch H (σ v))) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → type_of% @OMA.S_opg_switching_reconstruction_conjecture.main := by
  intro hnot4 hdiv4 V _ _ G H _ _ h5 hdeck
  obtain ⟨σ, hσ⟩ := hdeck
  obtain ⟨_, hdeg⟩ := degree_match_of_deck G H h5 σ hσ
  by_cases hempty : ∀ v, G.degree v = 0
  · refine iso_of_all_deg_zero G H hempty (fun v => ?_)
    have hv := hdeg (σ.symm v)
    rw [σ.apply_symm_apply, hempty] at hv
    exact hv.symm
  · by_cases hfull : ∀ v, G.degree v = Fintype.card V - 1
    · refine iso_of_all_deg_max G H hfull (fun v => ?_)
      have hv := hdeg (σ.symm v)
      rw [σ.apply_symm_apply, hfull] at hv
      exact hv.symm
    · have hpos : ∃ v, 0 < G.degree v := by
        push Not at hempty
        rcases hempty with ⟨v, hv⟩
        exact ⟨v, by omega⟩
      have hlt : ∃ v, G.degree v < Fintype.card V - 1 := by
        push Not at hfull
        rcases hfull with ⟨v, hv⟩
        have hle : G.degree v ≤ Fintype.card V - 1 := by
          have := G.degree_lt_card_verts v
          omega
        exact ⟨v, by omega⟩
      by_cases h4 : Fintype.card V % 4 = 0
      · exact hdiv4 V G H (by omega) h4 hpos hlt ⟨σ, hdeg, hσ⟩
      · exact hnot4 V G H h5 h4 hpos hlt ⟨σ, hdeg, hσ⟩

end OMA.R_opg_switching_reconstruction_conjecture_R3

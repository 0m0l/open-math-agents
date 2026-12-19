import OMAStatements.S_arxiv_2212_03571
import Mathlib

-- Disproof of the Aldous--Fill conjecture as stated without parity restriction on n:
-- for every odd n >= 1000000, every connected d-regular simple graph on Fin n has even
-- degree d >= 2, forcing every nontrivial cut to be even (>= 2) and bounding the
-- maximum relaxation time by (1.45 / pi^2) * n^2 < (3 / (2 * pi^2)) * n^2.
-- Credit: @dynamicwebpaige

namespace AldousFillDisproof

open Finset
open OMA.S_arxiv_2212_03571

/-! ### Section 1: Graph parity, cut bounds, and quadratic form lower bound -/

private lemma exists_adj_of_walk_ne {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n}, G.Walk u v → u ≠ v → ∃ w : Fin n, G.Adj u w
  | _, _, .nil, hne => False.elim (hne rfl)
  | _, _, .cons hadj _, _ => ⟨_, hadj⟩

private lemma even_and_two_le_of_odd_connected_regular
    {n d : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) :
    2 ≤ d ∧ Even d ∧ d < n := by
  have hd_lt : d < n := by
    have h0 : d = G.degree ⟨0, by omega⟩ := (hreg ⟨0, by omega⟩).symm
    rw [h0]
    simpa using G.degree_lt_card_verts ⟨0, by omega⟩
  have hsum : n * d = 2 * G.edgeFinset.card := by
    have h := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : Fin n, G.degree v = n * d := by
      simp [hreg.degree_eq]
    omega
  have heven_mul : Even (n * d) := ⟨G.edgeFinset.card, by omega⟩
  have heven_d : Even d := by
    rcases Nat.even_mul.mp heven_mul with heven_n | hd
    · exact False.elim ((Nat.not_even_iff_odd.mpr hodd) heven_n)
    · exact hd
  have hpos_d : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    have huv : u ≠ v := by
      intro heq
      have := congrArg Fin.val heq
      simp [u, v] at this
    obtain ⟨p⟩ := hconn u v
    obtain ⟨w, hadj⟩ := exists_adj_of_walk_ne p huv
    have hw : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
    have hcard : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨w, hw⟩
    have hdu : (G.neighborFinset u).card = d := hreg u
    omega
  refine ⟨?_, heven_d, hd_lt⟩
  rcases heven_d with ⟨k, hk⟩
  omega

private def cutCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ Aᶜ, if G.Adj u v then 1 else 0

private def internalCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then 1 else 0

private lemma cutCount_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : cutCount G Aᶜ = cutCount G A := by
  unfold cutCount
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp [G.adj_comm]

private lemma exists_cross_edge_of_walk {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : Finset (Fin n)) :
    ∀ {u v : Fin n}, G.Walk u v → u ∈ A → v ∈ Aᶜ →
      ∃ a ∈ A, ∃ b ∈ Aᶜ, G.Adj a b
  | _, _, .nil, hu, hv => False.elim ((Finset.mem_compl.mp hv) hu)
  | u, _, .cons (v := w) hadj p, hu, hv => by
    by_cases hw : w ∈ A
    · exact exists_cross_edge_of_walk A p hw hv
    · exact ⟨u, hu, w, Finset.mem_compl.mpr hw, hadj⟩

private lemma cutCount_pos_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) {A : Finset (Fin n)} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    1 ≤ cutCount G A := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hAc
  obtain ⟨p⟩ := hconn u v
  obtain ⟨a, ha, b, hb, hadj⟩ := exists_cross_edge_of_walk A p hu hv
  unfold cutCount
  have h1 : (if G.Adj a b then 1 else 0) ≤ ∑ w ∈ Aᶜ, if G.Adj a w then 1 else 0 :=
    Finset.single_le_sum (f := fun w => if G.Adj a w then 1 else 0)
      (fun _ _ => Nat.zero_le _) hb
  have h2 : (∑ w ∈ Aᶜ, if G.Adj a w then 1 else 0) ≤
      ∑ x ∈ A, ∑ w ∈ Aᶜ, if G.Adj x w then 1 else 0 :=
    Finset.single_le_sum (f := fun x => ∑ w ∈ Aᶜ, if G.Adj x w then 1 else 0)
      (fun _ _ => Nat.zero_le _) ha
  rw [if_pos hadj] at h1
  exact le_trans h1 h2

private lemma internalCount_even {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Even (internalCount G A) := by
  unfold internalCount
  let half : ℕ := ∑ u ∈ A, ∑ v ∈ A, if u.1 < v.1 ∧ G.Adj u v then 1 else 0
  have hsplit : ∀ u v : Fin n,
      (if G.Adj u v then (1 : ℕ) else 0) =
      (if u.1 < v.1 ∧ G.Adj u v then 1 else 0) + (if v.1 < u.1 ∧ G.Adj u v then 1 else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · have hne : u.1 ≠ v.1 := fun h => G.loopless.irrefl u (Fin.ext h ▸ hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hadj, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)]
      · simp [hadj, hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt)]
    · simp [hadj]
  have hsum :
      (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then (1 : ℕ) else 0) =
      half + ∑ u ∈ A, ∑ v ∈ A, if v.1 < u.1 ∧ G.Adj u v then (1 : ℕ) else 0 := by
    calc (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then (1 : ℕ) else 0)
        = ∑ u ∈ A, ∑ v ∈ A, ((if u.1 < v.1 ∧ G.Adj u v then (1 : ℕ) else 0) +
            (if v.1 < u.1 ∧ G.Adj u v then (1 : ℕ) else 0)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit u v
      _ = half + ∑ u ∈ A, ∑ v ∈ A, if v.1 < u.1 ∧ G.Adj u v then (1 : ℕ) else 0 := by
          simp only [Finset.sum_add_distrib, half]
  have hsymm : (∑ u ∈ A, ∑ v ∈ A, if v.1 < u.1 ∧ G.Adj u v then (1 : ℕ) else 0) = half := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  exact ⟨half, by omega⟩

private lemma internalCount_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : internalCount G A ≤ A.card * (A.card - 1) := by
  unfold internalCount
  calc ∑ u ∈ A, ∑ v ∈ A, (if G.Adj u v then 1 else 0)
      ≤ ∑ _u ∈ A, (A.card - 1) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have herase : (∑ v ∈ A, if G.Adj u v then 1 else 0) =
            ∑ v ∈ A.erase u, if G.Adj u v then 1 else 0 := by
          rw [← Finset.add_sum_erase A _ hu]
          simp
        rw [herase]
        calc ∑ v ∈ A.erase u, (if G.Adj u v then 1 else 0)
            ≤ ∑ _v ∈ A.erase u, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = (A.erase u).card := by simp
          _ = A.card - 1 := Finset.card_erase_of_mem hu
    _ = A.card * (A.card - 1) := by simp

private lemma card_mul_deg_eq_internal_add_cut {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (A : Finset (Fin n)) :
    A.card * d = internalCount G A + cutCount G A := by
  unfold internalCount cutCount
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ u ∈ A,
      (∑ v ∈ A, if G.Adj u v then 1 else 0) + (∑ v ∈ Aᶜ, if G.Adj u v then 1 else 0) = d := by
    intro u _
    rw [Finset.sum_add_sum_compl]
    have hdeg : (∑ v : Fin n, if G.Adj u v then 1 else 0) = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg, hreg u]
  calc A.card * d = ∑ _u ∈ A, d := by simp
    _ = ∑ u ∈ A, ((∑ v ∈ A, if G.Adj u v then 1 else 0) +
          (∑ v ∈ Aᶜ, if G.Adj u v then 1 else 0)) :=
        Finset.sum_congr rfl fun u hu => (hterm u hu).symm

private lemma cutCount_even {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (heven : Even d) (A : Finset (Fin n)) :
    Even (cutCount G A) := by
  have h1 := card_mul_deg_eq_internal_add_cut G hreg A
  have h2 := internalCount_even G A
  rcases heven with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  have hmul : A.card * d = 2 * (A.card * k) := by rw [hk]; ring
  refine ⟨A.card * k - m, ?_⟩
  omega

private lemma cutCount_degree_bound {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (A : Finset (Fin n)) :
    A.card * d ≤ A.card * (A.card - 1) + cutCount G A := by
  have h1 := card_mul_deg_eq_internal_add_cut G hreg A
  have h2 := internalCount_le G A
  omega

private def prefSet (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => v.1 ≤ i

private def cut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : ℕ) : ℕ :=
  cutCount G (prefSet n i)

private lemma card_prefSet {n i : ℕ} (hi : i < n) : (prefSet n i).card = i + 1 := by
  have hbij : (prefSet n i).card = (Finset.range (i + 1)).card := by
    refine Finset.card_bij (fun (v : Fin n) _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_range.mpr (by omega)
    · intro u _ v _ huv
      exact Fin.ext huv
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

private lemma card_prefSet_compl {n i : ℕ} (hi : i < n) :
    (prefSet n i)ᶜ.card = n - 1 - i := by
  have h1 := Finset.card_add_card_compl (prefSet n i)
  have h2 := card_prefSet hi
  simp only [Fintype.card_fin] at h1
  omega

private lemma prefSet_subset_of_le {n a b : ℕ} (hab : a ≤ b) :
    prefSet n a ⊆ prefSet n b := by
  intro v hv
  simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  omega

private lemma card_sdiff_prefSet {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (prefSet n b \ prefSet n a).card = b - a := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (prefSet_subset_of_le hab),
    card_prefSet hb, card_prefSet (by omega)]
  omega

private lemma two_le_cut_and_even {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) (heven : Even d)
    {i : ℕ} (hi : i < n - 1) :
    2 ≤ cut G i ∧ Even (cut G i) := by
  have hA : (prefSet n i).Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [prefSet]
  have hAc : (prefSet n i)ᶜ.Nonempty := by
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    simp only [Finset.mem_compl, prefSet, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hpos : 1 ≤ cut G i := cutCount_pos_of_connected G hconn hA hAc
  have hev : Even (cut G i) := cutCount_even G hreg heven (prefSet n i)
  refine ⟨?_, hev⟩
  rcases hev with ⟨k, hk⟩
  omega

private lemma cut_suffix_mul_bound {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) {i : ℕ} (hi : i < n - 1) (hk : n - 1 - i ≤ d) :
    (n - 1 - i) * (d + 1 - (n - 1 - i)) ≤ cut G i := by
  have hdeg := cutCount_degree_bound G hreg (prefSet n i)ᶜ
  rw [cutCount_compl, card_prefSet_compl (by omega)] at hdeg
  set k := n - 1 - i
  have hmul : k * (d + 1 - k) + k * (k - 1) = k * d := by
    rw [← Nat.mul_add]
    congr 1
    omega
  unfold cut
  omega

private lemma cutCount_sdiff_le {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {a b : ℕ} (hab : a < b) :
    cutCount G (prefSet n b \ prefSet n a) ≤ cut G a + cut G b := by
  set W := prefSet n b \ prefSet n a
  have hdisj : Disjoint (prefSet n a) (prefSet n b)ᶜ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_compl.mp hv2) (prefSet_subset_of_le (Nat.le_of_lt hab) hv1)
  have hWc : Wᶜ = prefSet n a ∪ (prefSet n b)ᶜ := by
    ext v
    simp only [W, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union,
      prefSet, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hW_sub_b : W ⊆ prefSet n b := Finset.sdiff_subset
  have hW_sub_ac : W ⊆ (prefSet n a)ᶜ := by
    intro v hv
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
  unfold cutCount cut
  rw [hWc]
  have hsplit :
      (∑ u ∈ W, ∑ v ∈ prefSet n a ∪ (prefSet n b)ᶜ, if G.Adj u v then 1 else 0) =
      (∑ u ∈ W, ∑ v ∈ prefSet n a, if G.Adj u v then 1 else 0) +
      (∑ u ∈ W, ∑ v ∈ (prefSet n b)ᶜ, if G.Adj u v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_union hdisj
  rw [hsplit]
  have hpart1 : (∑ u ∈ W, ∑ v ∈ prefSet n a, if G.Adj u v then 1 else 0) ≤
      ∑ u ∈ prefSet n a, ∑ v ∈ (prefSet n a)ᶜ, if G.Adj u v then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    calc (∑ u ∈ W, if G.Adj u v then 1 else 0)
        = ∑ u ∈ W, if G.Adj v u then 1 else 0 :=
          Finset.sum_congr rfl fun u _ => by simp [G.adj_comm]
      _ ≤ ∑ u ∈ (prefSet n a)ᶜ, if G.Adj v u then 1 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hW_sub_ac (fun _ _ _ => Nat.zero_le _)
  have hpart2 : (∑ u ∈ W, ∑ v ∈ (prefSet n b)ᶜ, if G.Adj u v then 1 else 0) ≤
      ∑ u ∈ prefSet n b, ∑ v ∈ (prefSet n b)ᶜ, if G.Adj u v then 1 else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hW_sub_b (fun _ _ _ => Nat.zero_le _)
  exact Nat.add_le_add hpart1 hpart2

private lemma cut_pair_mul_bound {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) {a b : ℕ} (hab : a < b) (hb : b < n - 1)
    (hk : b - a ≤ d + 1) :
    (b - a) * (d + 1 - (b - a)) ≤ cut G a + cut G b := by
  set W := prefSet n b \ prefSet n a
  have hdeg := cutCount_degree_bound G hreg W
  have hcard : W.card = b - a := card_sdiff_prefSet (Nat.le_of_lt hab) (by omega)
  have hcut : cutCount G W ≤ cut G a + cut G b := cutCount_sdiff_le G hab
  rw [hcard] at hdeg
  set k := b - a
  have hmul : k * (d + 1 - k) + k * (k - 1) = k * d := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

private def delta {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i + 1 < n then x ⟨i + 1, h⟩ - x ⟨i, by omega⟩ else 0

private lemma delta_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (i : ℕ) :
    0 ≤ delta x i := by
  unfold delta
  split_ifs with h
  · have hle : (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, h⟩ := by simp [Fin.le_def]
    linarith [hx hle]
  · exact le_rfl

private lemma sum_Ico_delta {n : ℕ} (x : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    ∑ i ∈ Finset.Ico a b, delta x i = x ⟨b, hb⟩ - x ⟨a, by omega⟩ := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hab', ih hab' (by omega)]
      have hd : delta x b = x ⟨b + 1, hb⟩ - x ⟨b, by omega⟩ := by
        simp [delta, hb]
      rw [hd]
      ring

private lemma sum_range_delta {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∑ i ∈ Finset.range (n - 1), delta x i = x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩ := by
  have h : Finset.range (n - 1) = Finset.Ico 0 (n - 1) := by
    ext i; simp
  rw [h]
  exact sum_Ico_delta x (Nat.zero_le _) (by omega)

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith

private lemma lapForm_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) :
    lapForm G x = ∑ u : Fin n, ∑ v : Fin n,
      if u.1 < v.1 ∧ G.Adj u v then (x v - x u) ^ 2 else 0 := by
  unfold lapForm
  have hsplit : ∀ u v : Fin n,
      (if G.Adj u v then (x u - x v) ^ 2 else (0 : ℝ)) =
      (if u.1 < v.1 ∧ G.Adj u v then (x v - x u) ^ 2 else 0) +
      (if v.1 < u.1 ∧ G.Adj u v then (x u - x v) ^ 2 else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · have hne : u.1 ≠ v.1 := fun h => G.loopless.irrefl u (Fin.ext h ▸ hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hadj, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)]
        ring
      · simp [hadj, hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt)]
    · simp [hadj]
  have h1 :
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u - x v) ^ 2 else (0 : ℝ)) =
      (∑ u : Fin n, ∑ v : Fin n, if u.1 < v.1 ∧ G.Adj u v then (x v - x u) ^ 2 else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if v.1 < u.1 ∧ G.Adj u v then (x u - x v) ^ 2 else 0) := by
    calc (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u - x v) ^ 2 else (0 : ℝ))
        = ∑ u : Fin n, ∑ v : Fin n,
            ((if u.1 < v.1 ∧ G.Adj u v then (x v - x u) ^ 2 else 0) +
             (if v.1 < u.1 ∧ G.Adj u v then (x u - x v) ^ 2 else 0)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit u v
      _ = _ := by simp only [Finset.sum_add_distrib]
  have h2 :
      (∑ u : Fin n, ∑ v : Fin n, if v.1 < u.1 ∧ G.Adj u v then (x u - x v) ^ 2 else (0 : ℝ)) =
      ∑ u : Fin n, ∑ v : Fin n, if u.1 < v.1 ∧ G.Adj u v then (x v - x u) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  rw [h1, h2]
  ring

private lemma sum_cut_mul_delta_sq_le_lapForm {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : Fin n → ℝ} (hx : Monotone x) :
    ∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2 ≤ lapForm G x := by
  rw [lapForm_eq_sum_lt]
  have hstep1 :
      (∑ u : Fin n, ∑ v : Fin n,
        if u.1 < v.1 ∧ G.Adj u v then ∑ i ∈ Finset.Ico u.1 v.1, delta x i ^ 2 else (0 : ℝ)) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        if u.1 < v.1 ∧ G.Adj u v then (x v - x u) ^ 2 else (0 : ℝ) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with h
    · have htel := sum_Ico_delta x (Nat.le_of_lt h.1) v.2
      rw [← htel]
      exact sum_sq_le_sq_sum _ _ fun i _ => delta_nonneg hx i
    · exact le_rfl
  have hrew :
      (∑ u : Fin n, ∑ v : Fin n,
        if u.1 < v.1 ∧ G.Adj u v then ∑ i ∈ Finset.Ico u.1 v.1, delta x i ^ 2 else (0 : ℝ)) =
      ∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2 := by
    have hinner : ∀ u v : Fin n,
        (if u.1 < v.1 ∧ G.Adj u v then ∑ i ∈ Finset.Ico u.1 v.1, delta x i ^ 2 else (0 : ℝ)) =
        ∑ i ∈ Finset.range (n - 1),
          if u.1 ≤ i ∧ i < v.1 ∧ G.Adj u v then delta x i ^ 2 else (0 : ℝ) := by
      intro u v
      by_cases h : u.1 < v.1 ∧ G.Adj u v
      · rw [if_pos h, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, h.2, and_true]
        omega
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · exact False.elim (h ⟨by omega, hi.2.2⟩)
        · rfl
    calc (∑ u : Fin n, ∑ v : Fin n,
            if u.1 < v.1 ∧ G.Adj u v then ∑ i ∈ Finset.Ico u.1 v.1, delta x i ^ 2 else (0 : ℝ))
        = ∑ u : Fin n, ∑ v : Fin n, ∑ i ∈ Finset.range (n - 1),
            if u.1 ≤ i ∧ i < v.1 ∧ G.Adj u v then delta x i ^ 2 else (0 : ℝ) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hinner u v
      _ = ∑ i ∈ Finset.range (n - 1), ∑ u : Fin n, ∑ v : Fin n,
            if u.1 ≤ i ∧ i < v.1 ∧ G.Adj u v then delta x i ^ 2 else (0 : ℝ) := by
          have hswap :
              (∑ u : Fin n, ∑ v : Fin n, ∑ i ∈ Finset.range (n - 1),
                if u.1 ≤ i ∧ i < v.1 ∧ G.Adj u v then delta x i ^ 2 else (0 : ℝ)) =
              ∑ u : Fin n, ∑ i ∈ Finset.range (n - 1), ∑ v : Fin n,
                if u.1 ≤ i ∧ i < v.1 ∧ G.Adj u v then delta x i ^ 2 else (0 : ℝ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap, Finset.sum_comm]
      _ = ∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcut_real :
              (cut G i : ℝ) = ∑ u : Fin n, ∑ v : Fin n,
                if u.1 ≤ i ∧ i < v.1 ∧ G.Adj u v then (1 : ℝ) else 0 := by
            unfold cut cutCount
            push_cast
            have h1 : ∀ u : Fin n,
                (∑ v ∈ (prefSet n i)ᶜ, if G.Adj u v then (1 : ℝ) else 0) =
                ∑ v : Fin n, if i < v.1 ∧ G.Adj u v then (1 : ℝ) else 0 := by
              intro u
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
                prefSet, not_le]
            calc (∑ u ∈ prefSet n i, ∑ v ∈ (prefSet n i)ᶜ, if G.Adj u v then (1 : ℝ) else 0)
                = ∑ u ∈ prefSet n i, ∑ v : Fin n,
                    if i < v.1 ∧ G.Adj u v then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun u _ => h1 u
              _ = ∑ u : Fin n, if u.1 ≤ i then
                    ∑ v : Fin n, if i < v.1 ∧ G.Adj u v then (1 : ℝ) else 0 else 0 := by
                  simp [prefSet, Finset.sum_filter]
              _ = ∑ u : Fin n, ∑ v : Fin n,
                    if u.1 ≤ i ∧ i < v.1 ∧ G.Adj u v then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun u _ => ?_
                  by_cases hu : u.1 ≤ i
                  · simp [hu]
                  · simp [hu]
          rw [hcut_real, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
  linarith

private lemma weighted_sq_sum_le (s : Finset ℕ) (c : ℕ → ℕ) (f : ℕ → ℝ)
    (hc : ∀ i ∈ s, 0 < c i) :
    (∑ i ∈ s, f i) ^ 2 ≤
      (∑ i ∈ s, (1 : ℝ) / (c i : ℝ)) * (∑ i ∈ s, (c i : ℝ) * f i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => 1 / Real.sqrt (c i : ℝ))
    (fun i => Real.sqrt (c i : ℝ) * f i)
  have hl : (∑ i ∈ s, (1 / Real.sqrt (c i : ℝ)) * (Real.sqrt (c i : ℝ) * f i)) =
      ∑ i ∈ s, f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpos : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (hc i hi)
    have hsq : Real.sqrt (c i : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hsq]
  have hr1 : (∑ i ∈ s, (1 / Real.sqrt (c i : ℝ)) ^ 2) = ∑ i ∈ s, (1 : ℝ) / (c i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnonneg : (0 : ℝ) ≤ (c i : ℝ) := Nat.cast_nonneg _
    rw [div_pow, one_pow, Real.sq_sqrt hnonneg]
  have hr2 : (∑ i ∈ s, (Real.sqrt (c i : ℝ) * f i) ^ 2) =
      ∑ i ∈ s, (c i : ℝ) * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnonneg : (0 : ℝ) ≤ (c i : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, Real.sq_sqrt hnonneg]
  rw [hl, hr1, hr2] at hcs
  exact hcs

private lemma exists_monotone_relabeling {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    (x : Fin n → ℝ) (hsum : ∑ i, x i = 0) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (y : Fin n → ℝ),
      H.Connected ∧ H.IsRegularOfDegree d ∧ Monotone y ∧
      (∑ i, y i = 0) ∧ (∑ i, y i ^ 2 = ∑ i, x i ^ 2) ∧ lapForm H y = lapForm G x := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj (σ u) (σ v)
      symm := ⟨fun u v h => (G.adj_comm (σ u) (σ v)).mp h⟩
      loopless := ⟨fun u h => G.loopless.irrefl (σ u) h⟩ }
  let decH : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (G.Adj (σ u) (σ v)))
  let y : Fin n → ℝ := x ∘ σ
  let e : H ≃g G := { toEquiv := σ, map_rel_iff' := Iff.rfl }
  have hHconn : H.Connected := e.connected_iff.mpr hconn
  have hHreg : H.IsRegularOfDegree d := by
    intro u
    have hcard : H.degree u = G.degree (σ u) := (e.degree_eq u).symm
    rw [hcard, hreg (σ u)]
  have hmono : Monotone y := Tuple.monotone_sort x
  have hysum : ∑ i, y i = 0 := by
    simpa [y] using (Equiv.sum_comp σ x).trans hsum
  have hysq : ∑ i, y i ^ 2 = ∑ i, x i ^ 2 := by
    simpa [y] using Equiv.sum_comp σ (fun i => x i ^ 2)
  have hlap : lapForm H y = lapForm G x := by
    unfold lapForm
    congr 1
    calc ∑ u : Fin n, ∑ v : Fin n, (if H.Adj u v then (y u - y v) ^ 2 else 0)
        = ∑ u : Fin n, ∑ v : Fin n, (if G.Adj (σ u) (σ v) then (x (σ u) - x (σ v)) ^ 2 else 0) :=
          rfl
      _ = ∑ u : Fin n, ∑ v : Fin n, (if G.Adj (σ u) v then (x (σ u) - x v) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun u _ =>
            Equiv.sum_comp σ (fun v => if G.Adj (σ u) v then (x (σ u) - x v) ^ 2 else 0)
      _ = ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u - x v) ^ 2 else 0) :=
          Equiv.sum_comp σ (fun u => ∑ v : Fin n, if G.Adj u v then (x u - x v) ^ 2 else 0)
  exact ⟨H, decH, y, hHconn, hHreg, hmono, hysum, hysq, hlap⟩

/-! ### Section 2: Harmonic bounds and block reciprocal-cut bounds -/

private lemma harmonic_le_one_add_log (d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (d : ℝ) := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := hm
      have hih := ih hm1
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at hlog
      have hfrac : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [ne_of_gt hm1_pos]
        ring
      rw [hfrac] at hlog
      linarith

private lemma sum_inv_prod_partial (d m : ℕ) (hd : 1 ≤ d) (hm : m ≤ d) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) =
      (1 / ((d + 1 : ℕ) : ℝ)) *
        ((∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)) +
         (∑ k ∈ Finset.Icc (d + 1 - m) d, (1 : ℝ) / (k : ℝ))) := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) =
      (1 / ((d + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (k : ℝ) + (1 : ℝ) / ((d + 1 - k : ℕ) : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdk_pos : (0 : ℝ) < ((d + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hadd : (k : ℝ) + ((d + 1 - k : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + (d + 1 - k) = d + 1 by omega)
    field_simp [ne_of_gt hk_pos, ne_of_gt hdk_pos, ne_of_gt hd1_pos]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_nbij (fun k => d + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hy
    exact ⟨d + 1 - y, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
  · intro _ _
    rfl

private lemma sum_Icc_split (a d : ℕ) (ha : a ≤ d) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 a, f k) + (∑ k ∈ Finset.Icc (a + 1) d, f k) =
      ∑ k ∈ Finset.Icc 1 d, f k := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) d) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  have hunion : Finset.Icc 1 a ∪ Finset.Icc (a + 1) d = Finset.Icc 1 d := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma sum_inv_prod_split (d a : ℕ) (hd : 1 ≤ d) (ha : a ≤ d) :
    (∑ k ∈ Finset.Icc 1 a, (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ))) +
    (∑ k ∈ Finset.Icc 1 (d - a), (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ))) =
      2 / ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) := by
  rw [sum_inv_prod_partial d a hd ha, sum_inv_prod_partial d (d - a) hd (Nat.sub_le d a)]
  have h1 : d + 1 - (d - a) = a + 1 := by omega
  have h2 : d + 1 - a = (d - a) + 1 := by omega
  rw [h1, h2, ← mul_add]
  have hs1 := sum_Icc_split a d ha (fun k => (1 : ℝ) / (k : ℝ))
  have hs2 := sum_Icc_split (d - a) d (Nat.sub_le d a) (fun k => (1 : ℝ) / (k : ℝ))
  have htot :
      ((∑ k ∈ Finset.Icc 1 a, (1 : ℝ) / (k : ℝ)) +
        ∑ k ∈ Finset.Icc (d - a + 1) d, (1 : ℝ) / (k : ℝ)) +
      ((∑ k ∈ Finset.Icc 1 (d - a), (1 : ℝ) / (k : ℝ)) +
        ∑ k ∈ Finset.Icc (a + 1) d, (1 : ℝ) / (k : ℝ)) =
      2 * ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) := by linarith
  rw [htot]
  ring

private lemma universal_block_bound (d : ℕ) (hd : 2 ≤ d) (c : ℕ → ℕ)
    (hc2 : ∀ j ≤ d, 2 ≤ c j)
    (hpair : ∀ a b, a < b → b ≤ d → (b - a) * (d + 1 - (b - a)) ≤ c a + c b) :
    ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ) ≤
      1 / 2 + 4 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) := by
  have hne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨jstar, hjstar_mem, hjstar_min⟩ := Finset.exists_min_image (Finset.range (d + 1)) c hne
  have hjstar_le : jstar ≤ d := by
    have := Finset.mem_range.mp hjstar_mem
    omega
  have hsplit :
      Finset.range (d + 1) =
        insert jstar (Finset.range jstar ∪ Finset.Ioo jstar (d + 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hnotmem : jstar ∉ Finset.range jstar ∪ Finset.Ioo jstar (d + 1) := by
    simp
  have hdisj : Disjoint (Finset.range jstar) (Finset.Ioo jstar (d + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ioo] at hj2
    omega
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
  have hmid : (1 : ℝ) / (c jstar : ℝ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (c jstar : ℝ) := by exact_mod_cast hc2 jstar hjstar_le
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hleft :
      ∑ j ∈ Finset.range jstar, (1 : ℝ) / (c j : ℝ) ≤
      2 * ∑ k ∈ Finset.Icc 1 jstar, (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    have hbij :
        ∑ j ∈ Finset.range jstar, (2 : ℝ) / (((jstar - j : ℕ) : ℝ) * ((d + 1 - (jstar - j) : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 jstar, 2 * ((1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ))) := by
      refine Finset.sum_nbij (fun j => jstar - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨jstar - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro _ _
        ring
    rw [← hbij]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hmin := hjstar_min j (Finset.mem_range.mpr (by omega))
    have hp := hpair j jstar hj hjstar_le
    have h2c : (jstar - j) * (d + 1 - (jstar - j)) ≤ 2 * c j := by omega
    have hk1 : (0 : ℝ) < ((jstar - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk2 : (0 : ℝ) < ((d + 1 - (jstar - j) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_pos : (0 : ℝ) < ((jstar - j : ℕ) : ℝ) * ((d + 1 - (jstar - j) : ℕ) : ℝ) :=
      mul_pos hk1 hk2
    have hc_pos : (0 : ℝ) < (c j : ℝ) := Nat.cast_pos.mpr (by have := hc2 j (by omega); omega)
    rw [div_le_div_iff₀ hc_pos hprod_pos]
    have h2cR : ((jstar - j : ℕ) : ℝ) * ((d + 1 - (jstar - j) : ℕ) : ℝ) ≤ 2 * (c j : ℝ) := by
      exact_mod_cast h2c
    linarith
  have hright :
      ∑ j ∈ Finset.Ioo jstar (d + 1), (1 : ℝ) / (c j : ℝ) ≤
      2 * ∑ k ∈ Finset.Icc 1 (d - jstar), (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    have hbij :
        ∑ j ∈ Finset.Ioo jstar (d + 1),
          (2 : ℝ) / (((j - jstar : ℕ) : ℝ) * ((d + 1 - (j - jstar) : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (d - jstar), 2 * ((1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ))) := by
      refine Finset.sum_nbij (fun j => j - jstar) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ioo] at hj
        rw [Finset.mem_Icc]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ioo] at ha hb
        dsimp only at hab
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨jstar + k, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by omega)), by dsimp only; omega⟩
      · intro _ _
        ring
    rw [← hbij]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ioo] at hj
    have hmin := hjstar_min j (Finset.mem_range.mpr hj.2)
    have hp := hpair jstar j hj.1 (by omega)
    have h2c : (j - jstar) * (d + 1 - (j - jstar)) ≤ 2 * c j := by omega
    have hk1 : (0 : ℝ) < ((j - jstar : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk2 : (0 : ℝ) < ((d + 1 - (j - jstar) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_pos : (0 : ℝ) < ((j - jstar : ℕ) : ℝ) * ((d + 1 - (j - jstar) : ℕ) : ℝ) :=
      mul_pos hk1 hk2
    have hc_pos : (0 : ℝ) < (c j : ℝ) := Nat.cast_pos.mpr (by have := hc2 j (by omega); omega)
    rw [div_le_div_iff₀ hc_pos hprod_pos]
    have h2cR : ((j - jstar : ℕ) : ℝ) * ((d + 1 - (j - jstar) : ℕ) : ℝ) ≤ 2 * (c j : ℝ) := by
      exact_mod_cast h2c
    linarith
  have hsum_split := sum_inv_prod_split d jstar (by omega) hjstar_le
  have hharm := harmonic_le_one_add_log d (by omega)
  have hcomb :
      2 * ((∑ k ∈ Finset.Icc 1 jstar, (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ))) +
           (∑ k ∈ Finset.Icc 1 (d - jstar), (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)))) ≤
      4 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) := by
    rw [hsum_split]
    have hmul := mul_le_mul_of_nonneg_left hharm (show (0 : ℝ) ≤ 4 / ((d + 1 : ℕ) : ℝ) by positivity)
    linarith [show 2 * (2 / ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ)) =
      4 / ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) by ring,
      show 4 / ((d + 1 : ℕ) : ℝ) * (1 + Real.log (d : ℝ)) =
      4 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) by ring]
  linarith

private lemma one_add_log_le_linear (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 1 ≤ d) :
    1 + Real.log (d : ℝ) ≤ (d : ℝ) / c + Real.log c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h := Real.log_le_sub_one_of_pos (div_pos hd_pos hc)
  rw [Real.log_div (ne_of_gt hd_pos) (ne_of_gt hc)] at h
  linarith

private lemma one_add_log_le_512 (d : ℕ) (hd : 1 ≤ d) :
    1 + Real.log (d : ℝ) ≤ (d : ℝ) / 512 + 63 / 10 := by
  have h := one_add_log_le_linear 512 (by norm_num) d hd
  have h512 : Real.log (512 : ℝ) < 63 / 10 := by
    have hpow : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    have h2 := Real.log_two_lt_d9
    norm_num at h2 ⊢
    linarith
  linarith

private lemma one_add_log_le_32 (d : ℕ) (hd : 1 ≤ d) :
    1 + Real.log (d : ℝ) ≤ (d : ℝ) / 32 + 7 / 2 := by
  have h := one_add_log_le_linear 32 (by norm_num) d hd
  have h32 : Real.log (32 : ℝ) < 7 / 2 := by
    have hpow : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    have h2 := Real.log_two_lt_d9
    norm_num at h2 ⊢
    linarith
  linarith

private lemma universal_block_bound_ge_400 (d : ℕ) (hd : 400 ≤ d) (c : ℕ → ℕ)
    (hc2 : ∀ j ≤ d, 2 ≤ c j)
    (hpair : ∀ a b, a < b → b ≤ d → (b - a) * (d + 1 - (b - a)) ≤ c a + c b) :
    ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ) ≤ 571 / 1000 := by
  have h1 := universal_block_bound d (by omega) c hc2 hpair
  have h2 := one_add_log_le_512 d (by omega)
  have hd_real : (400 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hfrac : 4 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) ≤ 71 / 1000 := by
    rw [div_le_iff₀ hd1_pos]
    push_cast
    nlinarith
  linarith

private lemma universal_block_bound_ge_18 (d : ℕ) (hd : 18 ≤ d) (c : ℕ → ℕ)
    (hc2 : ∀ j ≤ d, 2 ≤ c j)
    (hpair : ∀ a b, a < b → b ≤ d → (b - a) * (d + 1 - (b - a)) ≤ c a + c b) :
    ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ) ≤ 7 / 5 := by
  have h1 := universal_block_bound d (by omega) c hc2 hpair
  have h2 := one_add_log_le_32 d (by omega)
  have hd_real : (18 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hfrac : 4 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) ≤ 9 / 10 := by
    rw [div_le_iff₀ hd1_pos]
    push_cast
    nlinarith
  linarith

private lemma block_recip_bound_d4 (c : ℕ → ℕ)
    (hc2 : ∀ j ≤ 4, 2 ≤ c j ∧ Even (c j))
    (hpair : ∀ a b, a < b → b ≤ 4 → (b - a) * (5 - (b - a)) ≤ c a + c b) :
    ∑ j ∈ Finset.range 5, (1 : ℝ) / (c j : ℝ) ≤ 7 / 4 := by
  let ind : ℕ → ℕ := fun j => if c j = 2 then 1 else 0
  have hterm : ∀ j ≤ 4, (1 : ℝ) / (c j : ℝ) ≤ 1 / 4 + (1 / 4 : ℝ) * (ind j : ℝ) := by
    intro j hj
    rcases hc2 j hj with ⟨hge, ⟨k, hk⟩⟩
    by_cases h2 : c j = 2
    · simp only [ind, h2, if_true]
      norm_num
    · have hge4 : 4 ≤ c j := by omega
      have hge4R : (4 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hge4
      simp only [ind, h2, if_false, Nat.cast_zero, mul_zero, add_zero]
      exact one_div_le_one_div_of_le (by norm_num) hge4R
  have hcycle : ∀ a b, a < b → b ≤ 4 → (b - a = 2 ∨ b - a = 3) → ind a + ind b ≤ 1 := by
    intro a b hab hb hk
    have hp := hpair a b hab hb
    have h6 : 6 ≤ c a + c b := by
      rcases hk with h2 | h3
      · rw [h2] at hp; omega
      · rw [h3] at hp; omega
    simp only [ind]
    split_ifs <;> omega
  have he02 := hcycle 0 2 (by omega) (by omega) (Or.inl rfl)
  have he24 := hcycle 2 4 (by omega) (by omega) (Or.inl rfl)
  have he14 := hcycle 1 4 (by omega) (by omega) (Or.inr rfl)
  have he13 := hcycle 1 3 (by omega) (by omega) (Or.inl rfl)
  have he03 := hcycle 0 3 (by omega) (by omega) (Or.inr rfl)
  have hind_sum : ind 0 + ind 1 + ind 2 + ind 3 + ind 4 ≤ 2 := by omega
  have hind_sumR : ((ind 0 : ℝ) + (ind 1 : ℝ) + (ind 2 : ℝ) + (ind 3 : ℝ) + (ind 4 : ℝ)) ≤ 2 := by
    exact_mod_cast hind_sum
  have h0 := hterm 0 (by omega)
  have h1 := hterm 1 (by omega)
  have h2 := hterm 2 (by omega)
  have h3 := hterm 3 (by omega)
  have h4 := hterm 4 (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  linarith

private def smallLb (d jstar m j : ℕ) : ℕ :=
  if j = jstar then m
  else
    let k := if j < jstar then jstar - j else j - jstar
    max m (k * (d + 1 - k) - m)

private def smallCheck : Bool :=
  ([6, 8, 10, 12, 14, 16] : List ℕ).all fun d =>
    (List.range (d + 1)).all fun jstar =>
      (List.range d).all fun m =>
        if m < 2 then true
        else
          let tot := ((List.range (d + 1)).map fun j =>
            let a := smallLb d jstar m j
            (1000 + a - 1) / a).sum
          decide (d * tot ≤ 1400 * (d + 1))

private lemma smallCheck_true : smallCheck = true := by decide

private lemma sum_range_eq_list_map_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

private lemma inv_le_ceil1000 (a : ℕ) (ha : 1 ≤ a) :
    (1 : ℝ) / (a : ℝ) ≤ (((1000 + a - 1) / a : ℕ) : ℝ) / 1000 := by
  have hnat : 1000 ≤ a * ((1000 + a - 1) / a) := by
    have hdiv := Nat.div_add_mod (1000 + a - 1) a
    have hmod := Nat.mod_lt (1000 + a - 1) (by omega : 0 < a)
    omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  rw [div_le_div_iff₀ ha_pos (by norm_num)]
  have hreal : (1000 : ℝ) ≤ (a : ℝ) * (((1000 + a - 1) / a : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma block_recip_bound (d : ℕ) (hd : 2 ≤ d) (heven : Even d) (c : ℕ → ℕ)
    (hc2 : ∀ j ≤ d, 2 ≤ c j ∧ Even (c j))
    (hpair : ∀ a b, a < b → b ≤ d → (b - a) * (d + 1 - (b - a)) ≤ c a + c b) :
    (d : ℝ) * (∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ)) ≤
      (7 / 5 : ℝ) * ((d + 1 : ℕ) : ℝ) := by
  by_cases h18 : 18 ≤ d
  · have h := universal_block_bound_ge_18 d h18 c (fun j hj => (hc2 j hj).1) hpair
    have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  · by_cases h2 : d = 2
    · subst h2
      have hle : ∑ j ∈ Finset.range 3, (1 : ℝ) / (c j : ℝ) ≤ 3 / 2 := by
        have h0 : (1 : ℝ) / (c 0 : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hc2 0 (by omega)).1)
        have h1 : (1 : ℝ) / (c 1 : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hc2 1 (by omega)).1)
        have h2' : (1 : ℝ) / (c 2 : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hc2 2 (by omega)).1)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        linarith
      have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      have hcast3 : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
      rw [hcast2, hcast3]
      linarith
    · by_cases h4 : d = 4
      · subst h4
        have h := block_recip_bound_d4 c hc2 hpair
        have hcast4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
        have hcast5 : ((4 + 1 : ℕ) : ℝ) = 5 := by norm_num
        rw [hcast4, hcast5]
        linarith
      · have hd_mem : d ∈ ([6, 8, 10, 12, 14, 16] : List ℕ) := by
          rcases heven with ⟨k, hk⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        have hne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        obtain ⟨jstar, hjstar_mem, hjstar_min⟩ :=
          Finset.exists_min_image (Finset.range (d + 1)) c hne
        have hjstar_le : jstar ≤ d := by
          have := Finset.mem_range.mp hjstar_mem
          omega
        set m := c jstar
        have hm2 : 2 ≤ m := (hc2 jstar hjstar_le).1
        by_cases hmd : d ≤ m
        · have hle : ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ) ≤
              ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
            calc ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ)
                ≤ ∑ _j ∈ Finset.range (d + 1), (1 : ℝ) / (d : ℝ) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hge : d ≤ c j := le_trans hmd (hjstar_min j hj)
                  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
                    (by exact_mod_cast hge)
              _ = ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
                  simp [div_eq_mul_inv]
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have hmul : (d : ℝ) * (∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ)) ≤
              ((d + 1 : ℕ) : ℝ) := by
            calc (d : ℝ) * (∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ))
                ≤ (d : ℝ) * (((d + 1 : ℕ) : ℝ) / (d : ℝ)) :=
                  mul_le_mul_of_nonneg_left hle (le_of_lt hd_pos)
              _ = ((d + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (ne_of_gt hd_pos)
          linarith [show (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) by positivity]
        · have hmlt : m < d := by omega
          have hcheck := smallCheck_true
          unfold smallCheck at hcheck
          rw [List.all_eq_true] at hcheck
          have h1 := hcheck d hd_mem
          rw [List.all_eq_true] at h1
          have h2' := h1 jstar (List.mem_range.mpr (by omega))
          rw [List.all_eq_true] at h2'
          have h3 := h2' m (List.mem_range.mpr hmlt)
          have hmnot : ¬ (m < 2) := by omega
          simp only [hmnot, if_false, decide_eq_true_eq] at h3
          rw [← sum_range_eq_list_map_sum] at h3
          have hterm : ∀ j ∈ Finset.range (d + 1),
              (1 : ℝ) / (c j : ℝ) ≤
              (((1000 + smallLb d jstar m j - 1) / smallLb d jstar m j : ℕ) : ℝ) / 1000 := by
            intro j hj
            have hjle : j ≤ d := by
              have := Finset.mem_range.mp hj
              omega
            have hlb_le : smallLb d jstar m j ≤ c j := by
              unfold smallLb
              split_ifs with heq hlt
              · subst heq; exact le_rfl
              · have hmin := hjstar_min j hj
                have hp := hpair j jstar hlt hjstar_le
                exact max_le hmin (by omega)
              · have hmin := hjstar_min j hj
                have hgt : jstar < j := by omega
                have hp := hpair jstar j hgt hjle
                exact max_le hmin (by omega)
            have hlb_pos : 1 ≤ smallLb d jstar m j := by
              unfold smallLb
              split_ifs
              · omega
              · exact le_trans (by omega : 1 ≤ m) (le_max_left _ _)
              · exact le_trans (by omega : 1 ≤ m) (le_max_left _ _)
            calc (1 : ℝ) / (c j : ℝ)
                ≤ (1 : ℝ) / (smallLb d jstar m j : ℝ) :=
                  one_div_le_one_div_of_le (Nat.cast_pos.mpr hlb_pos) (by exact_mod_cast hlb_le)
              _ ≤ (((1000 + smallLb d jstar m j - 1) / smallLb d jstar m j : ℕ) : ℝ) / 1000 :=
                  inv_le_ceil1000 _ hlb_pos
          have hsum_le :
              ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ) ≤
              ((∑ j ∈ Finset.range (d + 1),
                (1000 + smallLb d jstar m j - 1) / smallLb d jstar m j : ℕ) : ℝ) / 1000 := by
            calc ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (c j : ℝ)
                ≤ ∑ j ∈ Finset.range (d + 1),
                    (((1000 + smallLb d jstar m j - 1) / smallLb d jstar m j : ℕ) : ℝ) / 1000 :=
                  Finset.sum_le_sum hterm
              _ = _ := by rw [← Finset.sum_div]; push_cast; rfl
          have h3R :
              (d : ℝ) * ((∑ j ∈ Finset.range (d + 1),
                (1000 + smallLb d jstar m j - 1) / smallLb d jstar m j : ℕ) : ℝ) ≤
              1400 * ((d + 1 : ℕ) : ℝ) := by
            exact_mod_cast h3
          have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          have hmul := mul_le_mul_of_nonneg_left hsum_le hd_nonneg
          linarith

/-! ### Section 3: Case 1 (d >= 400) via Popoviciu's inequality -/

private lemma popoviciu_ineq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Monotone x) (hsum : ∑ i : Fin n, x i = 0) :
    ∑ i : Fin n, x i ^ 2 ≤ (n : ℝ) / 4 * (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 := by
  set a := x ⟨0, by omega⟩
  set b := x ⟨n - 1, by omega⟩
  have hpoint : ∀ i : Fin n, x i ^ 2 ≤ (a + b) * x i - a * b := by
    intro i
    have ha : a ≤ x i := hx (show (⟨0, by omega⟩ : Fin n) ≤ i by simp [Fin.le_def])
    have hb : x i ≤ b := hx (show i ≤ ⟨n - 1, by omega⟩ by simp [Fin.le_def]; omega)
    nlinarith
  have hsum_le : ∑ i : Fin n, x i ^ 2 ≤ -(n : ℝ) * (a * b) := by
    calc ∑ i : Fin n, x i ^ 2
        ≤ ∑ i : Fin n, ((a + b) * x i - a * b) := Finset.sum_le_sum fun i _ => hpoint i
      _ = (a + b) * (∑ i : Fin n, x i) - (n : ℝ) * (a * b) := by
          simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = -(n : ℝ) * (a * b) := by rw [hsum]; ring
  have hamgm : -(a * b) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (a + b)]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private lemma sum_range_mul_blocks (q B : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (q * B), f i =
      ∑ t ∈ Finset.range q, ∑ j ∈ Finset.range B, f (t * B + j) := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hmul : (m + 1) * B = m * B + B := by ring
    rw [hmul]
    have hdisj : Disjoint (Finset.range (m * B)) (Finset.Ico (m * B) (m * B + B)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_range] at hi1
      rw [Finset.mem_Ico] at hi2
      omega
    have hunion : Finset.range (m * B) ∪ Finset.Ico (m * B) (m * B + B) =
        Finset.range (m * B + B) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_nbij (fun i => i - m * B) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨m * B + j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      congr 1
      omega

private lemma case_large_d {n d : ℕ} (hn : 1000000 ≤ n) (hd : 400 ≤ d) (hd_lt : d < n)
    (heven : Even d) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    {x : Fin n → ℝ} (hx : Monotone x) (hsum : ∑ i : Fin n, x i = 0) :
    (d : ℝ) * ∑ i : Fin n, x i ^ 2 ≤
      ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x := by
  set B := d + 1
  set q := (n - 1) / B
  have hqB_le : q * B ≤ n - 1 := Nat.div_mul_le_self (n - 1) B
  have hrem_le : n - 1 - q * B ≤ d := by
    have hmod := Nat.mod_lt (n - 1) (by omega : 0 < B)
    have hdiv : B * q + (n - 1) % B = n - 1 := Nat.div_add_mod (n - 1) B
    have hcomm : B * q = q * B := Nat.mul_comm B q
    omega
  have hdisj : Disjoint (Finset.range (q * B)) (Finset.Ico (q * B) (n - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  have hunion : Finset.range (q * B) ∪ Finset.Ico (q * B) (n - 1) = Finset.range (n - 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hblocks :
      ∑ i ∈ Finset.range (q * B), (1 : ℝ) / (cut G i : ℝ) ≤ (q : ℝ) * (571 / 1000) := by
    rw [sum_range_mul_blocks q B (fun i => (1 : ℝ) / (cut G i : ℝ))]
    calc ∑ t ∈ Finset.range q, ∑ j ∈ Finset.range B, (1 : ℝ) / (cut G (t * B + j) : ℝ)
        ≤ ∑ _t ∈ Finset.range q, (571 / 1000 : ℝ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_range] at ht
          have ht_bound : t * B + d < n - 1 := by
            have h1 : (t + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
            have h2 : (t + 1) * B = t * B + d + 1 := by simp [B]; ring
            omega
          refine universal_block_bound_ge_400 d hd (fun j => cut G (t * B + j)) ?_ ?_
          · intro j hj
            exact (two_le_cut_and_even G hconn hreg heven (by omega)).1
          · intro a b hab hb
            have hp := cut_pair_mul_bound G hreg (a := t * B + a) (b := t * B + b)
              (by omega) (by omega) (by omega)
            have hsub : t * B + b - (t * B + a) = b - a := by omega
            rwa [hsub] at hp
      _ = (q : ℝ) * (571 / 1000) := by simp
  have htail :
      ∑ i ∈ Finset.Ico (q * B) (n - 1), (1 : ℝ) / (cut G i : ℝ) ≤
      2 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) := by
    have hstep :
        ∑ i ∈ Finset.Ico (q * B) (n - 1), (1 : ℝ) / (cut G i : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) := by
      have hinj :
          ∑ i ∈ Finset.Ico (q * B) (n - 1),
            (1 : ℝ) / (((n - 1 - i : ℕ) : ℝ) * ((d + 1 - (n - 1 - i) : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (n - 1 - q * B),
            (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) := by
        refine Finset.sum_nbij (fun i => n - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_Icc]
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
          dsimp only at hab
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨n - 1 - k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
        · intro _ _
          rfl
      calc ∑ i ∈ Finset.Ico (q * B) (n - 1), (1 : ℝ) / (cut G i : ℝ)
          ≤ ∑ i ∈ Finset.Ico (q * B) (n - 1),
              (1 : ℝ) / (((n - 1 - i : ℕ) : ℝ) * ((d + 1 - (n - 1 - i) : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_Ico] at hi
            have hbound := cut_suffix_mul_bound G hreg hi.2 (by omega)
            have h1 : (0 : ℝ) < ((n - 1 - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have h2 : (0 : ℝ) < ((d + 1 - (n - 1 - i) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            exact one_div_le_one_div_of_le (mul_pos h1 h2) (by exact_mod_cast hbound)
        _ = ∑ k ∈ Finset.Icc 1 (n - 1 - q * B),
              (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) := hinj
        _ ≤ ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / ((k : ℝ) * ((d + 1 - k : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk
            rw [Finset.mem_Icc] at hk ⊢
            omega
    have heq := sum_inv_prod_split d d (by omega) le_rfl
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      add_zero] at heq
    have hharm := harmonic_le_one_add_log d (by omega)
    have hmul := mul_le_mul_of_nonneg_left hharm (show (0 : ℝ) ≤ 2 / ((d + 1 : ℕ) : ℝ) by positivity)
    linarith [show 2 / ((d + 1 : ℕ) : ℝ) * (1 + Real.log (d : ℝ)) =
      2 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) by ring]
  have hSall :
      ∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ) ≤
      (q : ℝ) * (571 / 1000) + 2 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    linarith
  have htel := sum_range_delta (by omega) x
  have hcs :
      (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 ≤
      (∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)) * lapForm G x := by
    rw [← htel]
    have hw := weighted_sq_sum_le (Finset.range (n - 1)) (cut G) (delta x) fun i hi => by
      have := (two_le_cut_and_even G hconn hreg heven (Finset.mem_range.mp hi)).1
      omega
    have hlap := sum_cut_mul_delta_sq_le_lapForm G hx
    have hinv_nonneg : 0 ≤ ∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact le_trans hw (mul_le_mul_of_nonneg_left hlap hinv_nonneg)
  have hpop := popoviciu_ineq (by omega) hx hsum
  have hlap_nonneg : 0 ≤ lapForm G x := by
    have h1 := sum_cut_mul_delta_sq_le_lapForm G hx
    have h2 : 0 ≤ ∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hqd : (q : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
    have h1 : q * d ≤ q * B := Nat.mul_le_mul_left q (by omega)
    have h2 : q * d ≤ n := by omega
    exact_mod_cast h2
  have hlog := one_add_log_le_512 d (by omega)
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hd_lt
  have hd_div_le : (d : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_succ d
  have hlog_nonneg : 0 ≤ 1 + Real.log (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have := Real.log_nonneg h1
    linarith
  have hdSall :
      (d : ℝ) * (∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)) ≤
      (571 / 1000 : ℝ) * (n : ℝ) + 2 * ((n : ℝ) / 512 + 63 / 10) := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hmul := mul_le_mul_of_nonneg_left hSall hd_nonneg
    have hterm2 :
        (d : ℝ) * (2 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ)) ≤
        2 * ((n : ℝ) / 512 + 63 / 10) := by
      have hrew : (d : ℝ) * (2 * (1 + Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ)) =
          2 * ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (1 + Real.log (d : ℝ)) := by ring
      rw [hrew]
      nlinarith
    nlinarith
  have hn_real : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith
  have hconst : (145 / 1000 : ℝ) ≤ (145 / 100 : ℝ) / Real.pi ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hpi_pos)]
    nlinarith
  have hcoeff :
      (n : ℝ) / 4 * ((d : ℝ) * (∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ))) ≤
      (145 / 1000 : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith
  have hmain1 :
      (d : ℝ) * ∑ i : Fin n, x i ^ 2 ≤
      ((n : ℝ) / 4 * ((d : ℝ) * (∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)))) *
        lapForm G x := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h1 := mul_le_mul_of_nonneg_left hpop hd_nonneg
    have h2 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ (d : ℝ) * ((n : ℝ) / 4) by positivity)
    linarith [show (d : ℝ) * ((n : ℝ) / 4 * (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2) =
      (d : ℝ) * ((n : ℝ) / 4) * (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 by ring,
      show (d : ℝ) * ((n : ℝ) / 4) *
        ((∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)) * lapForm G x) =
      ((n : ℝ) / 4 * ((d : ℝ) * (∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)))) *
        lapForm G x by ring]
  have hmain2 :
      ((n : ℝ) / 4 * ((d : ℝ) * (∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)))) *
        lapForm G x ≤
      ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x := by
    refine mul_le_mul_of_nonneg_right ?_ hlap_nonneg
    nlinarith
  exact le_trans hmain1 hmain2

/-! ### Section 4: Discrete Path Wirtinger inequality via DCT-II -/

private lemma sum_cos_odd_mul_eq_zero (M r : ℕ) (hM : 1 ≤ M) (hr0 : 0 < r) (hr : r < 2 * M) :
    ∑ m ∈ Finset.range M,
      Real.cos (Real.pi * (r : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) = 0 := by
  set θ := Real.pi * (r : ℝ) / (2 * (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
    have : 0 < Real.pi := Real.pi_pos
    positivity
  have hθ_lt : θ < Real.pi := by
    have hrR : (r : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hr
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hsin_ne : 2 * Real.sin θ ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    linarith
  have htel : ∀ m : ℕ,
      2 * Real.sin θ * Real.cos (Real.pi * (r : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) =
      Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (m : ℝ) * θ) := by
    intro m
    have harg : Real.pi * (r : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ)) = (2 * (m : ℝ) + 1) * θ := by
      simp only [θ]
      ring
    have ha1 : 2 * ((m + 1 : ℕ) : ℝ) * θ = (2 * (m : ℝ) + 1) * θ + θ := by
      push_cast; ring
    have ha2 : 2 * (m : ℝ) * θ = (2 * (m : ℝ) + 1) * θ - θ := by ring
    rw [harg, ha1, ha2, Real.sin_add, Real.sin_sub]
    ring
  have hprod :
      2 * Real.sin θ *
        ∑ m ∈ Finset.range M,
          Real.cos (Real.pi * (r : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) = 0 := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ Finset.range M,
            2 * Real.sin θ * Real.cos (Real.pi * (r : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ)))
        = ∑ m ∈ Finset.range M,
            (Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (m : ℝ) * θ)) :=
          Finset.sum_congr rfl fun m _ => htel m
      _ = Real.sin (2 * (M : ℝ) * θ) - Real.sin (2 * ((0 : ℕ) : ℝ) * θ) :=
          Finset.sum_range_sub (fun m => Real.sin (2 * (m : ℝ) * θ)) M
      _ = Real.sin ((r : ℝ) * Real.pi) - 0 := by
          have h2M : 2 * (M : ℝ) * θ = (r : ℝ) * Real.pi := by
            simp only [θ]
            field_simp [ne_of_gt hM_pos]
          rw [h2M]
          simp
      _ = 0 := by rw [Real.sin_nat_mul_pi, sub_zero]
  exact (mul_eq_zero.mp hprod).resolve_left hsin_ne

private noncomputable def dctBasis (M : ℕ) (k m : Fin M) : ℝ :=
  Real.cos (Real.pi * (k.1 : ℝ) * (2 * (m.1 : ℝ) + 1) / (2 * (M : ℝ)))

private lemma dctBasis_zero (M : ℕ) (hM : 0 < M) (m : Fin M) :
    dctBasis M ⟨0, hM⟩ m = 1 := by
  simp [dctBasis]

private lemma dctBasis_orthogonal (M : ℕ) (hM : 1 ≤ M) {k l : Fin M} (hkl : k ≠ l) :
    ∑ m : Fin M, dctBasis M k m * dctBasis M l m = 0 := by
  have hval : k.1 ≠ l.1 := fun h => hkl (Fin.ext h)
  have h2mul :
      2 * ∑ m : Fin M, dctBasis M k m * dctBasis M l m =
      (∑ m ∈ Finset.range M,
        Real.cos (Real.pi * ((k.1 + l.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ)))) +
      (∑ m ∈ Finset.range M,
        Real.cos (Real.pi * ((max k.1 l.1 - min k.1 l.1 : ℕ) : ℝ) *
          (2 * (m : ℝ) + 1) / (2 * (M : ℝ)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [dctBasis]
    rw [Fin.sum_univ_eq_sum_range
      (fun m => 2 * (Real.cos (Real.pi * (k.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) *
        Real.cos (Real.pi * (l.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ)))))]
    refine Finset.sum_congr rfl fun m _ => ?_
    set A := Real.pi * (k.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))
    set B := Real.pi * (l.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))
    have hAB : 2 * (Real.cos A * Real.cos B) = Real.cos (A + B) + Real.cos (A - B) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    have hplus : A + B = Real.pi * ((k.1 + l.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ)) := by
      simp only [A, B]; push_cast; ring
    have hminus : Real.cos (A - B) =
        Real.cos (Real.pi * ((max k.1 l.1 - min k.1 l.1 : ℕ) : ℝ) *
          (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) := by
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · rw [max_eq_right (Nat.le_of_lt hlt), min_eq_left (Nat.le_of_lt hlt)]
        rw [← Real.cos_neg]
        congr 1
        have hcast : ((l.1 - k.1 : ℕ) : ℝ) = (l.1 : ℝ) - (k.1 : ℝ) :=
          Nat.cast_sub (Nat.le_of_lt hlt)
        rw [hcast]
        simp only [A, B]; ring
      · rw [max_eq_left (Nat.le_of_lt hgt), min_eq_right (Nat.le_of_lt hgt)]
        congr 1
        have hcast : ((k.1 - l.1 : ℕ) : ℝ) = (k.1 : ℝ) - (l.1 : ℝ) :=
          Nat.cast_sub (Nat.le_of_lt hgt)
        rw [hcast]
        simp only [A, B]; ring
    rw [hAB, hplus, hminus]
  have hs1 : ∑ m ∈ Finset.range M,
      Real.cos (Real.pi * ((k.1 + l.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) = 0 :=
    sum_cos_odd_mul_eq_zero M (k.1 + l.1) hM (by omega) (by omega)
  have hs2 : ∑ m ∈ Finset.range M,
      Real.cos (Real.pi * ((max k.1 l.1 - min k.1 l.1 : ℕ) : ℝ) *
        (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) = 0 :=
    sum_cos_odd_mul_eq_zero M (max k.1 l.1 - min k.1 l.1) hM (by omega) (by omega)
  linarith

private lemma dctBasis_norm_pos (M : ℕ) (hM : 1 ≤ M) (k : Fin M) :
    0 < ∑ m : Fin M, dctBasis M k m ^ 2 := by
  by_cases hk : k.1 = 0
  · have hsum : ∑ m : Fin M, dctBasis M k m ^ 2 = (M : ℝ) := by
      have : ∀ m : Fin M, dctBasis M k m ^ 2 = 1 := fun m => by simp [dctBasis, hk]
      simp [this]
    rw [hsum]
    exact Nat.cast_pos.mpr hM
  · have h2sum :
        2 * ∑ m : Fin M, dctBasis M k m ^ 2 =
        (M : ℝ) + ∑ m ∈ Finset.range M,
          Real.cos (Real.pi * ((2 * k.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) := by
      rw [Finset.mul_sum]
      simp only [dctBasis]
      rw [Fin.sum_univ_eq_sum_range
        (fun m => 2 * Real.cos (Real.pi * (k.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) ^ 2)]
      have hterm : ∀ m : ℕ,
          2 * Real.cos (Real.pi * (k.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) ^ 2 =
          1 + Real.cos (Real.pi * ((2 * k.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) := by
        intro m
        set A := Real.pi * (k.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))
        have h2A : Real.pi * ((2 * k.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ)) = 2 * A := by
          simp only [A]; push_cast; ring
        rw [h2A, Real.cos_two_mul]
        ring
      calc ∑ m ∈ Finset.range M,
              2 * Real.cos (Real.pi * (k.1 : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) ^ 2
          = ∑ m ∈ Finset.range M,
              (1 + Real.cos (Real.pi * ((2 * k.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ)))) :=
            Finset.sum_congr rfl fun m _ => hterm m
        _ = (M : ℝ) + ∑ m ∈ Finset.range M,
              Real.cos (Real.pi * ((2 * k.1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (M : ℝ))) := by
            rw [Finset.sum_add_distrib]
            simp
    have hzero := sum_cos_odd_mul_eq_zero M (2 * k.1) hM (by omega) (by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    linarith

private lemma dctBasis_exists_coeffs (M : ℕ) (hM : 1 ≤ M) (u : Fin M → ℝ) :
    ∃ a : Fin M → ℝ, ∀ m : Fin M, u m = ∑ k : Fin M, a k * dctBasis M k m := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hli : LinearIndependent ℝ (dctBasis M) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha l
    have hdot : ∑ m : Fin M, (∑ k : Fin M, a k * dctBasis M k m) * dctBasis M l m = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm := congrFun ha m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
      rw [hm, zero_mul]
    have hexp :
        (∑ m : Fin M, (∑ k : Fin M, a k * dctBasis M k m) * dctBasis M l m) =
        a l * ∑ m : Fin M, dctBasis M l m ^ 2 := by
      calc ∑ m : Fin M, (∑ k : Fin M, a k * dctBasis M k m) * dctBasis M l m
          = ∑ m : Fin M, ∑ k : Fin M, a k * (dctBasis M k m * dctBasis M l m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k : Fin M, a k * ∑ m : Fin M, dctBasis M k m * dctBasis M l m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ = a l * ∑ m : Fin M, dctBasis M l m * dctBasis M l m := by
            refine Finset.sum_eq_single l ?_ (fun hl => False.elim (hl (Finset.mem_univ l)))
            intro k _ hkl
            rw [dctBasis_orthogonal M hM hkl, mul_zero]
        _ = a l * ∑ m : Fin M, dctBasis M l m ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (ne_of_gt (dctBasis_norm_pos M hM l))
  have hspan : Submodule.span ℝ (Set.range (dctBasis M)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hmem : u ∈ Submodule.span ℝ (Set.range (dctBasis M)) := by
    rw [hspan]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨a, fun m => ?_⟩
  have hm := congrFun ha m
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hm.symm

private def pathLap {M : ℕ} (v : Fin M → ℝ) (m : Fin M) : ℝ :=
  (if h : 0 < m.1 then v m - v ⟨m.1 - 1, by omega⟩ else 0) +
  (if h : m.1 + 1 < M then v m - v ⟨m.1 + 1, h⟩ else 0)

private lemma pathLap_sum_by_parts {M : ℕ} (hM : 2 ≤ M) (u v : Fin M → ℝ) :
    ∑ m : Fin (M - 1),
      (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) *
      (v ⟨m.1 + 1, by omega⟩ - v ⟨m.1, by omega⟩) =
    ∑ m : Fin M, u m * pathLap v m := by
  have hsplit :
      (∑ m : Fin (M - 1),
        (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) *
        (v ⟨m.1 + 1, by omega⟩ - v ⟨m.1, by omega⟩)) =
      (∑ m : Fin (M - 1), u ⟨m.1 + 1, by omega⟩ *
        (v ⟨m.1 + 1, by omega⟩ - v ⟨m.1, by omega⟩)) +
      (∑ m : Fin (M - 1), u ⟨m.1, by omega⟩ *
        (v ⟨m.1, by omega⟩ - v ⟨m.1 + 1, by omega⟩)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hrhs :
      (∑ m : Fin M, u m * pathLap v m) =
      (∑ m : Fin M, if h : 0 < m.1 then u m * (v m - v ⟨m.1 - 1, by omega⟩) else 0) +
      (∑ m : Fin M, if h : m.1 + 1 < M then u m * (v m - v ⟨m.1 + 1, h⟩) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by
      unfold pathLap
      split_ifs <;> ring
  have hp1 :
      (∑ m : Fin (M - 1), u ⟨m.1 + 1, by omega⟩ *
        (v ⟨m.1 + 1, by omega⟩ - v ⟨m.1, by omega⟩)) =
      ∑ m : Fin M, if h : 0 < m.1 then u m * (v m - v ⟨m.1 - 1, by omega⟩) else 0 := by
    have hfilt :
        (∑ m : Fin M, if h : 0 < m.1 then u m * (v m - v ⟨m.1 - 1, by omega⟩) else 0) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin M => 0 < m.1),
          if h : 0 < m.1 then u m * (v m - v ⟨m.1 - 1, by omega⟩) else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp [hm]
    rw [hfilt]
    refine Finset.sum_nbij (fun m : Fin (M - 1) => (⟨m.1 + 1, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
    · intro m _
      simp
    · intro a _ b _ hab
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨⟨y.1 - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by simp; omega)⟩
    · intro m _
      simp
  have hp2 :
      (∑ m : Fin (M - 1), u ⟨m.1, by omega⟩ *
        (v ⟨m.1, by omega⟩ - v ⟨m.1 + 1, by omega⟩)) =
      ∑ m : Fin M, if h : m.1 + 1 < M then u m * (v m - v ⟨m.1 + 1, h⟩) else 0 := by
    have hfilt :
        (∑ m : Fin M, if h : m.1 + 1 < M then u m * (v m - v ⟨m.1 + 1, h⟩) else 0) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.1 + 1 < M),
          if h : m.1 + 1 < M then u m * (v m - v ⟨m.1 + 1, h⟩) else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp [hm]
    rw [hfilt]
    refine Finset.sum_nbij (fun m : Fin (M - 1) => (⟨m.1, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
    · intro m _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro a _ b _ hab
      exact Fin.ext (by have := congrArg Fin.val hab; simpa using this)
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨⟨y.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    · intro m _
      simp [show m.1 + 1 < M by omega]
  rw [hsplit, hrhs, hp1, hp2]

private lemma pathLap_linear_comb {M : ℕ} (a : Fin M → ℝ) (f : Fin M → Fin M → ℝ) (m : Fin M) :
    pathLap (fun j => ∑ k : Fin M, a k * f k j) m =
      ∑ k : Fin M, a k * pathLap (f k) m := by
  unfold pathLap
  split_ifs with h1 h2 h2
  · simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · simp only [add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · simp only [zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · simp

private lemma trig_second_diff (θ α : ℝ) :
    2 * Real.cos θ - Real.cos (θ - 2 * α) - Real.cos (θ + 2 * α) =
      4 * Real.sin α ^ 2 * Real.cos θ := by
  have hsc : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul', hsc]
  ring

private lemma pathLap_dctBasis {M : ℕ} (hM : 2 ≤ M) (k m : Fin M) :
    pathLap (dctBasis M k) m =
      4 * Real.sin (Real.pi * (k.1 : ℝ) / (2 * (M : ℝ))) ^ 2 * dctBasis M k m := by
  set α := Real.pi * (k.1 : ℝ) / (2 * (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg : ∀ j : Fin M, dctBasis M k j = Real.cos ((2 * (j.1 : ℝ) + 1) * α) := by
    intro j
    simp only [dctBasis, α]
    congr 1
    ring
  unfold pathLap
  split_ifs with h1 h2 h2
  · rw [harg m, harg ⟨m.1 - 1, by omega⟩, harg ⟨m.1 + 1, h2⟩]
    have hm1 : (2 * ((m.1 - 1 : ℕ) : ℝ) + 1) * α = (2 * (m.1 : ℝ) + 1) * α - 2 * α := by
      rw [Nat.cast_sub (by omega : 1 ≤ m.1)]
      push_cast; ring
    have hm2 : (2 * ((m.1 + 1 : ℕ) : ℝ) + 1) * α = (2 * (m.1 : ℝ) + 1) * α + 2 * α := by
      push_cast; ring
    rw [hm1, hm2]
    linarith [trig_second_diff ((2 * (m.1 : ℝ) + 1) * α) α]
  · have hm_last : m.1 = M - 1 := by omega
    rw [harg m, harg ⟨m.1 - 1, by omega⟩, add_zero]
    have hm_sub : (2 * ((m.1 - 1 : ℕ) : ℝ) + 1) * α = (2 * (m.1 : ℝ) + 1) * α - 2 * α := by
      rw [Nat.cast_sub (by omega : 1 ≤ m.1)]
      push_cast; ring
    have hrefl : Real.cos ((2 * (m.1 : ℝ) + 1) * α + 2 * α) =
        Real.cos ((2 * (m.1 : ℝ) + 1) * α) := by
      have ha_plus : (2 * (m.1 : ℝ) + 1) * α + 2 * α = (k.1 : ℝ) * Real.pi + α := by
        rw [hm_last, Nat.cast_sub (by omega : 1 ≤ M)]
        simp only [α]
        push_cast
        field_simp [ne_of_gt hM_pos]
        ring
      have ha_minus : (2 * (m.1 : ℝ) + 1) * α = (k.1 : ℝ) * Real.pi - α := by
        rw [hm_last, Nat.cast_sub (by omega : 1 ≤ M)]
        simp only [α]
        push_cast
        field_simp [ne_of_gt hM_pos]
        ring
      rw [ha_plus, ha_minus, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
      ring
    rw [hm_sub]
    linarith [trig_second_diff ((2 * (m.1 : ℝ) + 1) * α) α]
  · have hm_zero : m.1 = 0 := by omega
    rw [harg m, harg ⟨m.1 + 1, h2⟩, zero_add]
    have hm0 : (2 * (m.1 : ℝ) + 1) * α = α := by simp [hm_zero]
    have hm1 : (2 * ((m.1 + 1 : ℕ) : ℝ) + 1) * α = α + 2 * α := by
      simp [hm_zero]; ring
    have hrefl : Real.cos (α - 2 * α) = Real.cos α := by
      rw [show α - 2 * α = -α by ring, Real.cos_neg]
    rw [hm0, hm1]
    linarith [trig_second_diff α α]
  · omega

private lemma discrete_path_wirtinger {M : ℕ} (hM : 2 ≤ M) (u : Fin M → ℝ) :
    4 * Real.sin (Real.pi / (2 * (M : ℝ))) ^ 2 *
      ∑ m : Fin M, (u m - (∑ j : Fin M, u j) / (M : ℝ)) ^ 2 ≤
    ∑ m : Fin (M - 1), (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) ^ 2 := by
  have hM1 : 1 ≤ M := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨a, ha⟩ := dctBasis_exists_coeffs M hM1 u
  set k0 : Fin M := ⟨0, hM0⟩
  set avg := (∑ j : Fin M, u j) / (M : ℝ)
  have ha0 : a k0 = avg := by
    have hsum : ∑ m : Fin M, u m = a k0 * (M : ℝ) := by
      calc ∑ m : Fin M, u m
          = ∑ m : Fin M, ∑ k : Fin M, a k * dctBasis M k m :=
            Finset.sum_congr rfl fun m _ => ha m
        _ = ∑ k : Fin M, a k * ∑ m : Fin M, dctBasis M k m * dctBasis M k0 m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [dctBasis_zero M hM0 m, mul_one]
        _ = a k0 * ∑ m : Fin M, dctBasis M k0 m * dctBasis M k0 m := by
            refine Finset.sum_eq_single k0 ?_ (fun h => False.elim (h (Finset.mem_univ k0)))
            intro k _ hk
            rw [dctBasis_orthogonal M hM1 hk, mul_zero]
        _ = a k0 * (M : ℝ) := by
            congr 1
            have hone : ∀ m : Fin M, dctBasis M k0 m * dctBasis M k0 m = 1 := fun m => by
              simp [k0, dctBasis_zero M hM0 m]
            simp [hone]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [avg, hsum]
    field_simp [hM_ne]
  have hdiff : ∀ m : Fin M, u m - avg =
      ∑ k ∈ Finset.univ.erase k0, a k * dctBasis M k m := by
    intro m
    rw [ha m, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
      dctBasis_zero M hM0 m, mul_one, ha0]
    ring
  have hL2 :
      ∑ m : Fin M, (u m - avg) ^ 2 =
      ∑ k ∈ Finset.univ.erase k0, a k ^ 2 * ∑ m : Fin M, dctBasis M k m ^ 2 := by
    calc ∑ m : Fin M, (u m - avg) ^ 2
        = ∑ m : Fin M, (∑ k ∈ Finset.univ.erase k0, a k * dctBasis M k m) *
            (∑ l ∈ Finset.univ.erase k0, a l * dctBasis M l m) := by
          refine Finset.sum_congr rfl fun m _ => by rw [hdiff m, sq]
      _ = ∑ k ∈ Finset.univ.erase k0, ∑ l ∈ Finset.univ.erase k0,
            a k * a l * ∑ m : Fin M, dctBasis M k m * dctBasis M l m := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k ∈ Finset.univ.erase k0, a k ^ 2 * ∑ m : Fin M, dctBasis M k m ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_eq_single k]
          · have hsq : ∀ m : Fin M, dctBasis M k m * dctBasis M k m = dctBasis M k m ^ 2 :=
              fun _ => (sq _).symm
            simp_rw [hsq]
            ring
          · intro l _ hlk
            rw [dctBasis_orthogonal M hM1 (Ne.symm hlk), mul_zero]
          · intro h
            exact False.elim (h hk)
  have hE :
      ∑ m : Fin (M - 1), (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) ^ 2 =
      ∑ k ∈ Finset.univ.erase k0,
        4 * Real.sin (Real.pi * (k.1 : ℝ) / (2 * (M : ℝ))) ^ 2 *
          (a k ^ 2 * ∑ m : Fin M, dctBasis M k m ^ 2) := by
    have hfun : u = fun m => ∑ k : Fin M, a k * dctBasis M k m := funext ha
    have h1 :
        ∑ m : Fin (M - 1), (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) ^ 2 =
        ∑ m : Fin M, u m * pathLap u m := by
      have hsq : ∀ m : Fin (M - 1),
          (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) ^ 2 =
          (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) *
          (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) := fun _ => sq _
      simp_rw [hsq]
      exact pathLap_sum_by_parts hM u u
    rw [h1]
    have hLu : ∀ m : Fin M,
        pathLap u m = ∑ l : Fin M,
          (a l * (4 * Real.sin (Real.pi * (l.1 : ℝ) / (2 * (M : ℝ))) ^ 2)) *
            dctBasis M l m := by
      intro m
      rw [hfun, pathLap_linear_comb]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pathLap_dctBasis hM l m]
      ring
    calc ∑ m : Fin M, u m * pathLap u m
        = ∑ m : Fin M, (∑ k : Fin M, a k * dctBasis M k m) *
            (∑ l : Fin M,
              (a l * (4 * Real.sin (Real.pi * (l.1 : ℝ) / (2 * (M : ℝ))) ^ 2)) *
                dctBasis M l m) := by
          refine Finset.sum_congr rfl fun m _ => by rw [ha m, hLu m]
      _ = ∑ k : Fin M, ∑ l : Fin M,
            a k * (a l * (4 * Real.sin (Real.pi * (l.1 : ℝ) / (2 * (M : ℝ))) ^ 2)) *
              ∑ m : Fin M, dctBasis M k m * dctBasis M l m := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin M,
            4 * Real.sin (Real.pi * (k.1 : ℝ) / (2 * (M : ℝ))) ^ 2 *
              (a k ^ 2 * ∑ m : Fin M, dctBasis M k m ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · have hsq : ∀ m : Fin M, dctBasis M k m * dctBasis M k m = dctBasis M k m ^ 2 :=
              fun _ => (sq _).symm
            simp_rw [hsq]
            ring
          · intro l _ hlk
            rw [dctBasis_orthogonal M hM1 (Ne.symm hlk), mul_zero]
          · intro h
            exact False.elim (h (Finset.mem_univ k))
      _ = ∑ k ∈ Finset.univ.erase k0,
            4 * Real.sin (Real.pi * (k.1 : ℝ) / (2 * (M : ℝ))) ^ 2 *
              (a k ^ 2 * ∑ m : Fin M, dctBasis M k m ^ 2) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
          simp [k0]
  rw [hL2, hE, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk0 : k ≠ k0 := (Finset.mem_erase.mp hk).1
  have hk_ge : 1 ≤ k.1 := by
    have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_le :
      Real.sin (Real.pi / (2 * (M : ℝ))) ≤
      Real.sin (Real.pi * (k.1 : ℝ) / (2 * (M : ℝ))) := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · have : 0 ≤ Real.pi / (2 * (M : ℝ)) := by positivity
      linarith
    · have hkl : (k.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt k.2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk_ge
      have hpos : 0 < Real.pi * (2 * (M : ℝ)) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (2 * (M : ℝ))) := by
    refine le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_lt_iff₀ (by positivity)]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  have hsq_le :
      4 * Real.sin (Real.pi / (2 * (M : ℝ))) ^ 2 ≤
      4 * Real.sin (Real.pi * (k.1 : ℝ) / (2 * (M : ℝ))) ^ 2 := by
    nlinarith
  have hnonneg : 0 ≤ a k ^ 2 * ∑ m : Fin M, dctBasis M k m ^ 2 := by
    have h1 : 0 ≤ a k ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ∑ m : Fin M, dctBasis M k m ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_nonneg h1 h2
  exact mul_le_mul_of_nonneg_right hsq_le hnonneg

/-! ### Section 5: Case 2 (2 <= d < 400) via shift-averaging Wirtinger -/

private def blockLen (n B r : ℕ) : ℕ := (n - 1 - r) / B + 1

private lemma blockLen_idx_lt {n B r m : ℕ} (_hB : 1 ≤ B) (hBn : B < n)
    (hr : r < B) (hm : m < blockLen n B r) : r + m * B < n := by
  unfold blockLen at hm
  have h1 : m ≤ (n - 1 - r) / B := by omega
  have h2 : m * B ≤ (n - 1 - r) / B * B := Nat.mul_le_mul_right B h1
  have h3 := Nat.div_mul_le_self (n - 1 - r) B
  omega

private lemma blockLen_ge_div {n B r : ℕ} (hB : 1 ≤ B) (hBn : B < n) (hr : r < B) :
    n / B ≤ blockLen n B r := by
  unfold blockLen
  have h1 : n ≤ (n - 1 - r) + B := by omega
  have h2 := Nat.div_le_div_right (c := B) h1
  rw [Nat.add_div_right _ (by omega : 0 < B)] at h2
  exact h2

private lemma blockLen_le_div_succ (n B r : ℕ) :
    blockLen n B r ≤ n / B + 1 := by
  unfold blockLen
  have h1 : n - 1 - r ≤ n := by omega
  have h2 := Nat.div_le_div_right (c := B) h1
  omega

private lemma blockLen_anti {n B r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    blockLen n B r₂ ≤ blockLen n B r₁ := by
  unfold blockLen
  have h1 : n - 1 - r₂ ≤ n - 1 - r₁ := by omega
  have h2 := Nat.div_le_div_right (c := B) h1
  omega

private lemma blockLen_step_le {n B r₁ r₂ : ℕ} (hB : 1 ≤ B) (hBn : B < n)
    (hr₁ : r₁ < B) (hr₂ : r₂ < B) :
    blockLen n B r₁ ≤ blockLen n B r₂ + 1 := by
  unfold blockLen
  have h1 : n - 1 - r₁ ≤ (n - 1 - r₂) + B := by omega
  have h2 := Nat.div_le_div_right (c := B) h1
  rw [Nat.add_div_right _ (by omega : 0 < B)] at h2
  omega

private def seqVal {n : ℕ} (x : Fin n → ℝ) (B r m : ℕ) : ℝ :=
  if h : r + m * B < n then x ⟨r + m * B, h⟩ else 0

private lemma seqVal_of_lt {n : ℕ} (x : Fin n → ℝ) {B r m : ℕ} (h : r + m * B < n) :
    seqVal x B r m = x ⟨r + m * B, h⟩ := by
  simp [seqVal, h]

private lemma sum_fin_eq_sum_range_seqVal {n B : ℕ} (hB : 1 ≤ B) (hBn : B < n)
    (x : Fin n → ℝ) (r : Fin B) :
    (∑ m : Fin (blockLen n B r.1), x ⟨r.1 + m.1 * B, blockLen_idx_lt hB hBn r.2 m.2⟩) =
    ∑ m ∈ Finset.range (blockLen n B r.1), seqVal x B r.1 m := by
  rw [← Fin.sum_univ_eq_sum_range (seqVal x B r.1)]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (seqVal_of_lt x (blockLen_idx_lt hB hBn r.2 m.2)).symm

private lemma avg_sub_abs_le {n B : ℕ} (hB : 1 ≤ B) (hBn : B < n)
    {x : Fin n → ℝ} (hx : Monotone x)
    (r₁ r₂ : Fin B) :
    |(∑ m ∈ Finset.range (blockLen n B r₁.1), seqVal x B r₁.1 m) / (blockLen n B r₁.1 : ℝ) -
     (∑ m ∈ Finset.range (blockLen n B r₂.1), seqVal x B r₂.1 m) / (blockLen n B r₂.1 : ℝ)| ≤
      (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) / ((n / B : ℕ) : ℝ) := by
  have haux : ∀ s₁ s₂ : Fin B, s₁.1 ≤ s₂.1 →
      |(∑ m ∈ Finset.range (blockLen n B s₁.1), seqVal x B s₁.1 m) / (blockLen n B s₁.1 : ℝ) -
       (∑ m ∈ Finset.range (blockLen n B s₂.1), seqVal x B s₂.1 m) / (blockLen n B s₂.1 : ℝ)| ≤
        (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) / ((n / B : ℕ) : ℝ) := by
    intro s₁ s₂ hs
    set a := x ⟨0, by omega⟩
    set b := x ⟨n - 1, by omega⟩
    have hab : a ≤ b := hx (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by simp [Fin.le_def])
    have hMmin_pos : 1 ≤ n / B := Nat.div_pos (Nat.le_of_lt hBn) hB
    have hMmin_posR : (0 : ℝ) < ((n / B : ℕ) : ℝ) := Nat.cast_pos.mpr hMmin_pos
    have hK_ge : n / B ≤ blockLen n B s₂.1 := blockLen_ge_div hB hBn s₂.2
    have hMle1 : blockLen n B s₂.1 ≤ blockLen n B s₁.1 := blockLen_anti hs
    have hMle2 : blockLen n B s₁.1 ≤ blockLen n B s₂.1 + 1 :=
      blockLen_step_le hB hBn s₁.2 s₂.2
    set K := blockLen n B s₂.1
    set S₁ := ∑ m ∈ Finset.range (blockLen n B s₁.1), seqVal x B s₁.1 m
    set S₂ := ∑ m ∈ Finset.range K, seqVal x B s₂.1 m
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmono_same : ∀ m < K, seqVal x B s₁.1 m ≤ seqVal x B s₂.1 m := by
      intro m hm
      have h1 := blockLen_idx_lt hB hBn s₁.2 (by omega : m < blockLen n B s₁.1)
      have h2 := blockLen_idx_lt hB hBn s₂.2 hm
      rw [seqVal_of_lt x h1, seqVal_of_lt x h2]
      exact hx (Fin.mk_le_mk.mpr (by omega))
    have hmono_shift : ∀ m, m + 1 < blockLen n B s₁.1 → m < K →
        seqVal x B s₂.1 m ≤ seqVal x B s₁.1 (m + 1) := by
      intro m hm1 hm2
      have h1 := blockLen_idx_lt hB hBn s₁.2 hm1
      have h2 := blockLen_idx_lt hB hBn s₂.2 hm2
      rw [seqVal_of_lt x h2, seqVal_of_lt x h1]
      refine hx ?_
      simp only [Fin.le_def]
      have hle : s₂.1 ≤ s₁.1 + B := by omega
      calc s₂.1 + m * B ≤ (s₁.1 + B) + m * B := Nat.add_le_add_right hle _
        _ = s₁.1 + (m + 1) * B := by ring
    have hlo : ∀ (s : Fin B) (m : ℕ), m < blockLen n B s.1 → a ≤ seqVal x B s.1 m := by
      intro s m hm
      rw [seqVal_of_lt x (blockLen_idx_lt hB hBn s.2 hm)]
      exact hx (by simp [Fin.le_def])
    have hhi : ∀ (s : Fin B) (m : ℕ), m < blockLen n B s.1 → seqVal x B s.1 m ≤ b := by
      intro s m hm
      have hidx := blockLen_idx_lt hB hBn s.2 hm
      rw [seqVal_of_lt x hidx]
      exact hx (by simp [Fin.le_def]; omega)
    rcases eq_or_lt_of_le hMle1 with hEq | hLt
    · have hS1_le_S2 : S₁ ≤ S₂ := by
        simp only [S₁, S₂, ← hEq]
        exact Finset.sum_le_sum fun m hm => hmono_same m (Finset.mem_range.mp hm)
      have hS2_le_S1 : S₂ ≤ S₁ + (b - a) := by
        have hS2_eq : S₂ = (∑ m ∈ Finset.range (K - 1), seqVal x B s₂.1 m) +
            seqVal x B s₂.1 (K - 1) := by
          simp only [S₂]
          conv_lhs => rw [show K = (K - 1) + 1 by omega]
          exact Finset.sum_range_succ _ _
        have hS1_eq : S₁ = seqVal x B s₁.1 0 +
            ∑ m ∈ Finset.range (K - 1), seqVal x B s₁.1 (m + 1) := by
          simp only [S₁, ← hEq]
          conv_lhs => rw [show K = (K - 1) + 1 by omega]
          rw [Finset.sum_range_succ', add_comm]
        have hmid : (∑ m ∈ Finset.range (K - 1), seqVal x B s₂.1 m) ≤
            ∑ m ∈ Finset.range (K - 1), seqVal x B s₁.1 (m + 1) :=
          Finset.sum_le_sum fun m hm =>
            hmono_shift m (by have := Finset.mem_range.mp hm; omega)
              (by have := Finset.mem_range.mp hm; omega)
        have htop : seqVal x B s₂.1 (K - 1) ≤ b := hhi s₂ (K - 1) (by omega)
        have hbot : a ≤ seqVal x B s₁.1 0 := hlo s₁ 0 (by omega)
        linarith
      have hdiff : |S₁ / (blockLen n B s₁.1 : ℝ) - S₂ / (K : ℝ)| ≤ (b - a) / (K : ℝ) := by
        rw [← hEq, ← sub_div, abs_div, abs_of_pos hK_pos]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hK_pos)
        rw [abs_le]
        constructor <;> linarith
      exact le_trans hdiff (div_le_div_of_nonneg_left (by linarith) hMmin_posR
        (by exact_mod_cast hK_ge))
    · have hM1_eq : blockLen n B s₁.1 = K + 1 := by omega
      have hS1_le : S₁ ≤ S₂ + b := by
        have hS1_eq : S₁ = (∑ m ∈ Finset.range K, seqVal x B s₁.1 m) + seqVal x B s₁.1 K := by
          simp only [S₁, hM1_eq]
          exact Finset.sum_range_succ _ _
        have h1 : (∑ m ∈ Finset.range K, seqVal x B s₁.1 m) ≤ S₂ :=
          Finset.sum_le_sum fun m hm => hmono_same m (Finset.mem_range.mp hm)
        have h2 : seqVal x B s₁.1 K ≤ b := hhi s₁ K (by omega)
        linarith
      have hS2_le : S₂ + a ≤ S₁ := by
        have hS1_eq : S₁ = seqVal x B s₁.1 0 + ∑ m ∈ Finset.range K, seqVal x B s₁.1 (m + 1) := by
          simp only [S₁, hM1_eq]
          rw [Finset.sum_range_succ', add_comm]
        have h1 : S₂ ≤ ∑ m ∈ Finset.range K, seqVal x B s₁.1 (m + 1) :=
          Finset.sum_le_sum fun m hm =>
            hmono_shift m (by have := Finset.mem_range.mp hm; omega) (Finset.mem_range.mp hm)
        have h2 : a ≤ seqVal x B s₁.1 0 := hlo s₁ 0 (by omega)
        linarith
      have havg2_lo : a ≤ S₂ / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]
        calc a * (K : ℝ) = ∑ _m ∈ Finset.range K, a := by simp [mul_comm]
          _ ≤ S₂ := Finset.sum_le_sum fun m hm => hlo s₂ m (Finset.mem_range.mp hm)
      have havg2_hi : S₂ / (K : ℝ) ≤ b := by
        rw [div_le_iff₀ hK_pos]
        calc S₂ ≤ ∑ _m ∈ Finset.range K, b :=
              Finset.sum_le_sum fun m hm => hhi s₂ m (Finset.mem_range.mp hm)
          _ = b * (K : ℝ) := by simp [mul_comm]
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have hrew : S₁ / (blockLen n B s₁.1 : ℝ) - S₂ / (K : ℝ) =
          ((S₁ - S₂) - S₂ / (K : ℝ)) / ((K + 1 : ℕ) : ℝ) := by
        rw [hM1_eq]
        push_cast
        field_simp [ne_of_gt hK_pos, ne_of_gt (show (0 : ℝ) < (K : ℝ) + 1 by positivity)]
        ring
      have hdiff : |S₁ / (blockLen n B s₁.1 : ℝ) - S₂ / (K : ℝ)| ≤
          (b - a) / ((K + 1 : ℕ) : ℝ) := by
        rw [hrew, abs_div, abs_of_pos hK1_pos]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hK1_pos)
        rw [abs_le]
        constructor <;> linarith
      exact le_trans hdiff (div_le_div_of_nonneg_left (by linarith) hMmin_posR
        (by exact_mod_cast (show n / B ≤ K + 1 by omega)))
  rcases le_total r₁.1 r₂.1 with hle | hge
  · exact haux r₁ r₂ hle
  · rw [abs_sub_comm]
    exact haux r₂ r₁ hge

private lemma sin_sq_lower_bound {n B : ℕ} (hn : 1000000 ≤ n) (hB1 : 1 ≤ B) (hB_le : B ≤ 400) :
    0 ≤ Real.sin (Real.pi / (2 * ((n / B + 1 : ℕ) : ℝ))) ∧
    (99 / 100 : ℝ) * (Real.pi * (B : ℝ) / (n : ℝ)) ^ 2 ≤
      4 * Real.sin (Real.pi / (2 * ((n / B + 1 : ℕ) : ℝ))) ^ 2 := by
  have hMmin_ge : 2500 ≤ n / B := by
    have h1 : 2500 * B ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr h1
  set M_max := n / B + 1
  have hMmax_ge : 2501 ≤ M_max := by omega
  set θ := Real.pi / (2 * (M_max : ℝ))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 / 1000 := by
    simp only [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hM : (2501 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hMmax_ge
    linarith
  have hsin_lb : (999 / 1000 : ℝ) * θ ≤ Real.sin θ := by
    have hsc := Real.sin_gt_sub_cube hθ_pos
    have hθsq : θ ^ 2 < 1 / 1000000 := by
      have h1 := mul_lt_mul'' hθ_lt hθ_lt (le_of_lt hθ_pos) (le_of_lt hθ_pos)
      linarith [show θ ^ 2 = θ * θ by ring]
    have hcube : θ ^ 3 / 6 < (1 / 1000 : ℝ) * θ := by
      have h1 := mul_lt_mul_of_pos_right hθsq hθ_pos
      linarith [show θ ^ 3 = θ ^ 2 * θ by ring]
    linarith
  have hMmax_le_ratio : (M_max : ℝ) ≤ (1001 / 1000 : ℝ) * ((n : ℝ) / (B : ℝ)) := by
    have hdiv_le : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ hB_pos]
      exact_mod_cast Nat.div_mul_le_self n B
    have h2500 : (2500 : ℝ) ≤ (n : ℝ) / (B : ℝ) :=
      le_trans (by exact_mod_cast hMmin_ge) hdiv_le
    have hcast : (M_max : ℝ) = ((n / B : ℕ) : ℝ) + 1 := by simp [M_max]
    linarith
  have hθ_ge : Real.pi * (B : ℝ) / (2 * (1001 / 1000 : ℝ) * (n : ℝ)) ≤ θ := by
    simp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (M_max : ℝ) * (B : ℝ) ≤ (1001 / 1000 : ℝ) * (n : ℝ) := by
      calc (M_max : ℝ) * (B : ℝ)
          ≤ ((1001 / 1000 : ℝ) * ((n : ℝ) / (B : ℝ))) * (B : ℝ) :=
            mul_le_mul_of_nonneg_right hMmax_le_ratio (le_of_lt hB_pos)
        _ = (1001 / 1000 : ℝ) * (n : ℝ) := by field_simp [ne_of_gt hB_pos]
    have h1 := mul_le_mul_of_nonneg_left hmul (le_of_lt hpi_pos)
    linarith [show Real.pi * (B : ℝ) * (2 * (M_max : ℝ)) = 2 * (Real.pi * ((M_max : ℝ) * (B : ℝ))) by ring,
      show Real.pi * (2 * (1001 / 1000 : ℝ) * (n : ℝ)) = 2 * (Real.pi * ((1001 / 1000 : ℝ) * (n : ℝ))) by ring]
  have hsin_ge2 : (999 / 1000 : ℝ) * (Real.pi * (B : ℝ) / (2 * (1001 / 1000 : ℝ) * (n : ℝ))) ≤
      Real.sin θ :=
    le_trans (mul_le_mul_of_nonneg_left hθ_ge (by norm_num : (0 : ℝ) ≤ 999 / 1000)) hsin_lb
  have hpos_lhs : 0 ≤ (999 / 1000 : ℝ) * (Real.pi * (B : ℝ) / (2 * (1001 / 1000 : ℝ) * (n : ℝ))) := by
    positivity
  have hsq : ((999 / 1000 : ℝ) * (Real.pi * (B : ℝ) / (2 * (1001 / 1000 : ℝ) * (n : ℝ)))) ^ 2 ≤
      Real.sin θ ^ 2 := pow_le_pow_left₀ hpos_lhs hsin_ge2 2
  have hconst : (99 / 100 : ℝ) ≤ (999 / 1001 : ℝ) ^ 2 := by norm_num
  have hrew :
      4 * ((999 / 1000 : ℝ) * (Real.pi * (B : ℝ) / (2 * (1001 / 1000 : ℝ) * (n : ℝ)))) ^ 2 =
      (999 / 1001 : ℝ) ^ 2 * (Real.pi * (B : ℝ) / (n : ℝ)) ^ 2 := by
    ring
  refine ⟨by linarith, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hconst (sq_nonneg (Real.pi * (B : ℝ) / (n : ℝ)))
  have h2 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)
  linarith

private lemma between_class_coeff_bound {n d : ℕ} (hn : 1000000 ≤ n) (hd2 : 2 ≤ d) (hd_lt : d < 400) :
    (d : ℝ) * ((n : ℝ) ^ 2 / (2 * ((n / (d + 1) : ℕ) : ℝ) ^ 2)) ≤
      ((3 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 := by
  set B := d + 1
  have hMmin_ge : 2500 ≤ n / B := by
    have h1 : 2500 * B ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr h1
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMmin_pos : (0 : ℝ) < ((n / B : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMmin_lb : (n : ℝ) / (2 * (B : ℝ)) ≤ ((n / B : ℕ) : ℝ) := by
    have hdiv := Nat.div_add_mod n B
    have hcomm : B * (n / B) = n / B * B := Nat.mul_comm B (n / B)
    have hmod := Nat.mod_lt n (by omega : 0 < B)
    have hnat : n ≤ 2 * ((n / B) * B) := by
      have h1 : B ≤ (n / B) * B := Nat.le_mul_of_pos_left B (by omega)
      omega
    rw [div_le_iff₀ (by positivity)]
    have hreal : (n : ℝ) ≤ 2 * (((n / B : ℕ) : ℝ) * (B : ℝ)) := by exact_mod_cast hnat
    linarith
  have hMmin_sq_lb : (n : ℝ) ^ 2 / (4 * (B : ℝ) ^ 2) ≤ ((n / B : ℕ) : ℝ) ^ 2 := by
    have hpos : 0 ≤ (n : ℝ) / (2 * (B : ℝ)) := by positivity
    have hsq := pow_le_pow_left₀ hpos hMmin_lb 2
    linarith [show ((n : ℝ) / (2 * (B : ℝ))) ^ 2 = (n : ℝ) ^ 2 / (4 * (B : ℝ) ^ 2) by ring]
  have hdiv_le : (n : ℝ) ^ 2 / (2 * ((n / B : ℕ) : ℝ) ^ 2) ≤ 2 * (B : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hMmin_sq_lb (show 0 ≤ 4 * (B : ℝ) ^ 2 by positivity)
    have hrew : 4 * (B : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (4 * (B : ℝ) ^ 2)) = (n : ℝ) ^ 2 := by
      field_simp [ne_of_gt hB_pos]
    linarith
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h2 : (d : ℝ) * ((n : ℝ) ^ 2 / (2 * ((n / B : ℕ) : ℝ) ^ 2)) ≤ 2 * (d : ℝ) * (B : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hdiv_le hd_nonneg
    linarith
  have hdR : (d : ℝ) ≤ 400 := by exact_mod_cast Nat.le_of_lt hd_lt
  have hBR : (B : ℝ) ≤ 400 := by exact_mod_cast (by omega : B ≤ 400)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  have h3 : 2 * (d : ℝ) * (B : ℝ) ^ 2 ≤ ((3 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 := by
    rw [show ((3 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 =
      (3 / 100 : ℝ) * (n : ℝ) ^ 2 / Real.pi ^ 2 by ring, le_div_iff₀ hpi_sq_pos]
    have hlhs : 2 * (d : ℝ) * (B : ℝ) ^ 2 ≤ 2 * 400 * 400 ^ 2 := by nlinarith
    have hrhs : 2 * 400 * 400 ^ 2 * 10 ≤ (3 / 100 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact le_trans h2 h3

private lemma div_lt_blockLen {n B i : ℕ} (hB : 1 ≤ B) (hi : i < n) :
    i / B < blockLen n B (i % B) := by
  unfold blockLen
  have hdiv := Nat.div_add_mod i B
  have hcomm : B * (i / B) = i / B * B := Nat.mul_comm B (i / B)
  have hle : i / B * B ≤ n - 1 - i % B := by omega
  have hle2 : i / B ≤ (n - 1 - i % B) / B :=
    (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr hle
  omega

private lemma div_lt_blockLen_pred {n B s : ℕ} (hB : 1 ≤ B) (hBn : B < n) (hs : s < n - B) :
    s / B < blockLen n B (s % B) - 1 := by
  unfold blockLen
  have hdiv := Nat.div_add_mod s B
  have hcomm : B * (s / B) = s / B * B := Nat.mul_comm B (s / B)
  have hle : (s / B + 1) * B ≤ n - 1 - s % B := by
    have : (s / B + 1) * B = s / B * B + B := by ring
    omega
  have hle2 : s / B + 1 ≤ (n - 1 - s % B) / B :=
    (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr hle
  omega

private def modDivEquiv (n B : ℕ) (hB : 1 ≤ B) (hBn : B < n) :
    (Σ r : Fin B, Fin (blockLen n B r.1)) ≃ Fin n where
  toFun p := ⟨p.1.1 + p.2.1 * B, blockLen_idx_lt hB hBn p.1.2 p.2.2⟩
  invFun i := ⟨⟨i.1 % B, Nat.mod_lt i.1 (by omega)⟩, ⟨i.1 / B, div_lt_blockLen hB i.2⟩⟩
  left_inv p := by
    rcases p with ⟨r, m⟩
    have hmod : (r.1 + m.1 * B) % B = r.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    have hdiv : (r.1 + m.1 * B) / B = m.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega : 0 < B), Nat.div_eq_of_lt r.2, zero_add]
    refine Sigma.ext (Fin.ext hmod) ?_
    exact (Fin.heq_ext_iff (congrArg (blockLen n B) hmod)).mpr hdiv
  right_inv i := Fin.ext (by
    show i.1 % B + i.1 / B * B = i.1
    have hdiv := Nat.div_add_mod i.1 B
    have hcomm : B * (i.1 / B) = i.1 / B * B := Nat.mul_comm B (i.1 / B)
    omega)

private def jumpEquiv (n B : ℕ) (hB : 1 ≤ B) (hBn : B < n) :
    (Σ r : Fin B, Fin (blockLen n B r.1 - 1)) ≃ Fin (n - B) where
  toFun p := ⟨p.1.1 + p.2.1 * B, by
    have hm1 : p.2.1 + 1 < blockLen n B p.1.1 := by have := p.2.2; omega
    have hlt := blockLen_idx_lt hB hBn p.1.2 hm1
    have hmul : (p.2.1 + 1) * B = p.2.1 * B + B := by ring
    omega⟩
  invFun s := ⟨⟨s.1 % B, Nat.mod_lt s.1 (by omega)⟩, ⟨s.1 / B, div_lt_blockLen_pred hB hBn s.2⟩⟩
  left_inv p := by
    rcases p with ⟨r, m⟩
    have hmod : (r.1 + m.1 * B) % B = r.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    have hdiv : (r.1 + m.1 * B) / B = m.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega : 0 < B), Nat.div_eq_of_lt r.2, zero_add]
    refine Sigma.ext (Fin.ext hmod) ?_
    exact (Fin.heq_ext_iff (congrArg (fun k => blockLen n B k - 1) hmod)).mpr hdiv
  right_inv s := Fin.ext (by
    show s.1 % B + s.1 / B * B = s.1
    have hdiv := Nat.div_add_mod s.1 B
    have hcomm : B * (s.1 / B) = s.1 / B * B := Nat.mul_comm B (s.1 / B)
    omega)

private lemma case_small_d {n d : ℕ} (hn : 1000000 ≤ n) (hd2 : 2 ≤ d) (hd_lt : d < 400)
    (heven : Even d) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    {x : Fin n → ℝ} (hx : Monotone x) (hsum : ∑ i : Fin n, x i = 0) :
    (d : ℝ) * ∑ i : Fin n, x i ^ 2 ≤
      ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x := by
  set B := d + 1
  have hB1 : 1 ≤ B := by omega
  have hB_le : B ≤ 400 := by omega
  have hBn : B < n := by omega
  have hMmin_ge : 2500 ≤ n / B := by
    have h1 : 2500 * B ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr h1
  have hM_ge2 : ∀ r : Fin B, 2 ≤ blockLen n B r.1 := fun r => by
    have := blockLen_ge_div hB1 hBn r.2
    omega
  let u : (r : Fin B) → Fin (blockLen n B r.1) → ℝ := fun r m =>
    x ⟨r.1 + m.1 * B, blockLen_idx_lt hB1 hBn r.2 m.2⟩
  let avg : Fin B → ℝ := fun r => (∑ m : Fin (blockLen n B r.1), u r m) / (blockLen n B r.1 : ℝ)
  let eAll := modDivEquiv n B hB1 hBn
  have hsum_M : ∑ r : Fin B, (blockLen n B r.1 : ℝ) = (n : ℝ) := by
    have h1 := Equiv.sum_comp eAll (fun _ : Fin n => (1 : ℝ))
    rw [Fintype.sum_sigma] at h1
    simpa using h1
  have hsum_avg : ∑ r : Fin B, (blockLen n B r.1 : ℝ) * avg r = 0 := by
    have h1 := Equiv.sum_comp eAll x
    rw [Fintype.sum_sigma, hsum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hMr_ne : (blockLen n B r.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM_ge2 r; omega)
    simp only [avg, u, eAll, modDivEquiv, Equiv.coe_fn_mk]
    field_simp [hMr_ne]
  have hvar_decomp :
      ∑ i : Fin n, x i ^ 2 =
      (∑ r : Fin B, ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2) +
      (∑ r : Fin B, (blockLen n B r.1 : ℝ) * avg r ^ 2) := by
    have h1 := (Equiv.sum_comp eAll (fun i : Fin n => x i ^ 2)).symm
    rw [h1, Fintype.sum_sigma, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hMr_ne : (blockLen n B r.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM_ge2 r; omega)
    have hsum_u : ∑ m : Fin (blockLen n B r.1), u r m = (blockLen n B r.1 : ℝ) * avg r := by
      simp only [avg]; field_simp [hMr_ne]
    have hexp :
        ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2 =
        (∑ m : Fin (blockLen n B r.1), u r m ^ 2) -
          2 * avg r * (∑ m : Fin (blockLen n B r.1), u r m) +
        (blockLen n B r.1 : ℝ) * avg r ^ 2 := by
      have hpt : ∀ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2 =
          u r m ^ 2 - 2 * avg r * u r m + avg r ^ 2 := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [mul_comm]
    rw [hsum_u] at hexp
    have hgoal_u :
        ∑ m : Fin (blockLen n B r.1), u r m ^ 2 =
        (∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2) +
          (blockLen n B r.1 : ℝ) * avg r ^ 2 := by
      have : 2 * avg r * ((blockLen n B r.1 : ℝ) * avg r) =
          2 * ((blockLen n B r.1 : ℝ) * avg r ^ 2) := by ring
      linarith
    exact hgoal_u
  let eJump := jumpEquiv n B hB1 hBn
  have hjump_eq :
      (∑ r : Fin B, ∑ m : Fin (blockLen n B r.1 - 1),
        (u r ⟨m.1 + 1, by have := m.2; omega⟩ - u r ⟨m.1, by have := m.2; omega⟩) ^ 2) =
      ∑ s : Fin (n - B), (x ⟨s.1 + B, by omega⟩ - x ⟨s.1, by omega⟩) ^ 2 := by
    have h1 := Equiv.sum_comp eJump (fun s : Fin (n - B) =>
      (x ⟨s.1 + B, by omega⟩ - x ⟨s.1, by omega⟩) ^ 2)
    rw [Fintype.sum_sigma] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [u, eJump, jumpEquiv, Equiv.coe_fn_mk]
    congr 2
    · congr 1; exact Fin.ext (by simp; ring)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjump_bound :
      (d : ℝ) * ∑ s : Fin (n - B), (x ⟨s.1 + B, by omega⟩ - x ⟨s.1, by omega⟩) ^ 2 ≤
      (7 / 5 : ℝ) * (B : ℝ) ^ 2 * lapForm G x := by
    have hpoint : ∀ s : Fin (n - B),
        (d : ℝ) * (x ⟨s.1 + B, by omega⟩ - x ⟨s.1, by omega⟩) ^ 2 ≤
        (7 / 5 : ℝ) * (B : ℝ) *
          ∑ j ∈ Finset.range B, (cut G (s.1 + j) : ℝ) * delta x (s.1 + j) ^ 2 := by
      intro s
      have htel : ∑ j ∈ Finset.range B, delta x (s.1 + j) =
          x ⟨s.1 + B, by omega⟩ - x ⟨s.1, by omega⟩ := by
        have hIco := sum_Ico_delta x (a := s.1) (b := s.1 + B) (by omega) (by omega)
        rw [← hIco]
        refine Finset.sum_nbij (fun j => s.1 + j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_Ico] at hi
          exact ⟨i - s.1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro _ _; rfl
      have hcs := weighted_sq_sum_le (Finset.range B) (fun j => cut G (s.1 + j))
        (fun j => delta x (s.1 + j)) fun j hj => by
          have hj_lt := Finset.mem_range.mp hj
          have := (two_le_cut_and_even G hconn hreg heven (i := s.1 + j) (by omega)).1
          omega
      rw [htel] at hcs
      have hblk := block_recip_bound d hd2 heven (fun j => cut G (s.1 + j))
        (fun j hj => two_le_cut_and_even G hconn hreg heven (by omega))
        (fun a b hab hb => by
          have hp := cut_pair_mul_bound G hreg (a := s.1 + a) (b := s.1 + b)
            (by omega) (by omega) (by omega)
          have hsub : s.1 + b - (s.1 + a) = b - a := by omega
          rwa [hsub] at hp)
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range B, (cut G (s.1 + j) : ℝ) * delta x (s.1 + j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have h1 := mul_le_mul_of_nonneg_left hcs (le_of_lt hd_pos)
      have h2 := mul_le_mul_of_nonneg_right hblk hsum_nonneg
      linarith
    have hsum1 :
        (d : ℝ) * ∑ s : Fin (n - B), (x ⟨s.1 + B, by omega⟩ - x ⟨s.1, by omega⟩) ^ 2 ≤
        (7 / 5 : ℝ) * (B : ℝ) *
          ∑ s : Fin (n - B), ∑ j ∈ Finset.range B,
            (cut G (s.1 + j) : ℝ) * delta x (s.1 + j) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hpoint s
    have hsum2 :
        (∑ s : Fin (n - B), ∑ j ∈ Finset.range B,
          (cut G (s.1 + j) : ℝ) * delta x (s.1 + j) ^ 2) ≤
        (B : ℝ) * lapForm G x := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ Finset.range B, ∑ s : Fin (n - B),
              (cut G (s.1 + j) : ℝ) * delta x (s.1 + j) ^ 2
          ≤ ∑ _j ∈ Finset.range B, lapForm G x := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt := Finset.mem_range.mp hj
            rw [Fin.sum_univ_eq_sum_range (fun s => (cut G (s + j) : ℝ) * delta x (s + j) ^ 2)]
            have hshift :
                ∑ s ∈ Finset.range (n - B), (cut G (s + j) : ℝ) * delta x (s + j) ^ 2 =
                ∑ i ∈ Finset.Ico j (n - B + j), (cut G i : ℝ) * delta x i ^ 2 := by
              refine Finset.sum_nbij (fun s => s + j) ?_ ?_ ?_ ?_
              · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Ico]; omega
              · intro a _ b _ hab; dsimp only at hab; omega
              · intro i hi
                simp only [Finset.mem_coe, Finset.mem_Ico] at hi
                exact ⟨i - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
              · intro _ _; rfl
            rw [hshift]
            have hsub : Finset.Ico j (n - B + j) ⊆ Finset.range (n - 1) := by
              intro i hi
              rw [Finset.mem_Ico] at hi
              rw [Finset.mem_range]
              omega
            exact le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
              (sum_cut_mul_delta_sq_le_lapForm G hx)
        _ = (B : ℝ) * lapForm G x := by simp
    have h75 : 0 ≤ (7 / 5 : ℝ) * (B : ℝ) := by positivity
    calc (d : ℝ) * ∑ s : Fin (n - B), (x ⟨s.1 + B, by omega⟩ - x ⟨s.1, by omega⟩) ^ 2
        ≤ (7 / 5 : ℝ) * (B : ℝ) *
            ∑ s : Fin (n - B), ∑ j ∈ Finset.range B,
              (cut G (s.1 + j) : ℝ) * delta x (s.1 + j) ^ 2 := hsum1
      _ ≤ (7 / 5 : ℝ) * (B : ℝ) * ((B : ℝ) * lapForm G x) :=
            mul_le_mul_of_nonneg_left hsum2 h75
      _ = (7 / 5 : ℝ) * (B : ℝ) ^ 2 * lapForm G x := by ring
  -- Term 1 via Discrete Path Wirtinger
  set M_max := n / B + 1
  set θ := Real.pi / (2 * (M_max : ℝ))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < (M_max : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨hsin_nonneg, hsin_sq_lb⟩ := sin_sq_lower_bound hn hB1 hB_le
  have hwirt_sum :
      4 * Real.sin θ ^ 2 * (∑ r : Fin B, ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2) ≤
      ∑ r : Fin B, ∑ m : Fin (blockLen n B r.1 - 1),
        (u r ⟨m.1 + 1, by have := m.2; omega⟩ - u r ⟨m.1, by have := m.2; omega⟩) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hw := discrete_path_wirtinger (hM_ge2 r) (u r)
    have hMr_pos : (0 : ℝ) < (blockLen n B r.1 : ℝ) := Nat.cast_pos.mpr (by have := hM_ge2 r; omega)
    have hsin_mono :
        Real.sin θ ≤ Real.sin (Real.pi / (2 * (blockLen n B r.1 : ℝ))) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
      · linarith
      · have hMr2 : (2 : ℝ) ≤ (blockLen n B r.1 : ℝ) := by exact_mod_cast hM_ge2 r
        exact div_le_div_of_nonneg_left (le_of_lt hpi_pos) (by norm_num) (by linarith)
      · have hle : (blockLen n B r.1 : ℝ) ≤ (M_max : ℝ) := by
          exact_mod_cast blockLen_le_div_succ n B r.1
        exact div_le_div_of_nonneg_left (le_of_lt hpi_pos) (by positivity) (by linarith)
    have hsq_mono : 4 * Real.sin θ ^ 2 ≤ 4 * Real.sin (Real.pi / (2 * (blockLen n B r.1 : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nonneg hsin_mono 2) (by norm_num)
    have hvar_nonneg : 0 ≤ ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hsq_mono hvar_nonneg) hw
  have hterm1 :
      (d : ℝ) * (∑ r : Fin B, ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2) ≤
      ((142 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hvar_nonneg : 0 ≤ ∑ r : Fin B, ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 :
        (99 / 100 : ℝ) * (Real.pi * (B : ℝ) / (n : ℝ)) ^ 2 *
          ((d : ℝ) * (∑ r : Fin B, ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2)) ≤
        (7 / 5 : ℝ) * (B : ℝ) ^ 2 * lapForm G x := by
      have ha := mul_le_mul_of_nonneg_right hsin_sq_lb (mul_nonneg (le_of_lt hd_pos) hvar_nonneg)
      have hb := mul_le_mul_of_nonneg_left hwirt_sum (le_of_lt hd_pos)
      rw [hjump_eq] at hb
      linarith
    have hfactor_pos : (0 : ℝ) < (99 / 100 : ℝ) * (Real.pi * (B : ℝ) / (n : ℝ)) ^ 2 := by
      positivity
    have h2 :
        (d : ℝ) * (∑ r : Fin B, ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2) ≤
        ((7 / 5 : ℝ) / (99 / 100 : ℝ)) * ((n : ℝ) ^ 2 / Real.pi ^ 2) * lapForm G x := by
      rw [← mul_le_mul_iff_right₀ hfactor_pos]
      have hrew :
          ((7 / 5 : ℝ) / (99 / 100 : ℝ)) * ((n : ℝ) ^ 2 / Real.pi ^ 2) * lapForm G x *
            ((99 / 100 : ℝ) * (Real.pi * (B : ℝ) / (n : ℝ)) ^ 2) =
          (7 / 5 : ℝ) * (B : ℝ) ^ 2 * lapForm G x := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hn_pos]
      linarith
    have hlap_nonneg : 0 ≤ lapForm G x := by
      have := sum_cut_mul_delta_sq_le_lapForm G hx
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have h140 : (7 / 5 : ℝ) / (99 / 100 : ℝ) ≤ 142 / 100 := by norm_num
    have hfac_nonneg : 0 ≤ ((n : ℝ) ^ 2 / Real.pi ^ 2) * lapForm G x := by positivity
    calc (d : ℝ) * (∑ r : Fin B, ∑ m : Fin (blockLen n B r.1), (u r m - avg r) ^ 2)
        ≤ ((7 / 5 : ℝ) / (99 / 100 : ℝ)) * (((n : ℝ) ^ 2 / Real.pi ^ 2) * lapForm G x) := by
          linarith
      _ ≤ (142 / 100 : ℝ) * (((n : ℝ) ^ 2 / Real.pi ^ 2) * lapForm G x) :=
          mul_le_mul_of_nonneg_right h140 hfac_nonneg
      _ = ((142 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x := by ring
  -- Term 2: between-class variance
  have havg_eq : ∀ r : Fin B,
      avg r = (∑ m ∈ Finset.range (blockLen n B r.1), seqVal x B r.1 m) / (blockLen n B r.1 : ℝ) := by
    intro r
    simp only [avg, u]
    rw [sum_fin_eq_sum_range_seqVal hB1 hBn x r]
  have havg_bound : ∀ r : Fin B,
      |avg r| ≤ (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) / ((n / B : ℕ) : ℝ) := by
    intro r
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hident : (n : ℝ) * avg r = ∑ r' : Fin B, (blockLen n B r'.1 : ℝ) * (avg r - avg r') := by
      symm
      calc ∑ r' : Fin B, (blockLen n B r'.1 : ℝ) * (avg r - avg r')
          = (∑ r' : Fin B, (blockLen n B r'.1 : ℝ)) * avg r -
              ∑ r' : Fin B, (blockLen n B r'.1 : ℝ) * avg r' := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = (n : ℝ) * avg r := by rw [hsum_M, hsum_avg, sub_zero]
    have habs :
        (n : ℝ) * |avg r| ≤ (n : ℝ) * ((x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) / ((n / B : ℕ) : ℝ)) := by
      calc (n : ℝ) * |avg r|
          = |(n : ℝ) * avg r| := by rw [abs_mul, abs_of_pos hn_pos]
        _ = |∑ r' : Fin B, (blockLen n B r'.1 : ℝ) * (avg r - avg r')| := by rw [hident]
        _ ≤ ∑ r' : Fin B, |(blockLen n B r'.1 : ℝ) * (avg r - avg r')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r' : Fin B, (blockLen n B r'.1 : ℝ) *
              ((x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) / ((n / B : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun r' _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), havg_eq r, havg_eq r']
            exact mul_le_mul_of_nonneg_left (avg_sub_abs_le hB1 hBn hx r r') (Nat.cast_nonneg _)
        _ = (n : ℝ) * ((x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) / ((n / B : ℕ) : ℝ)) := by
            rw [← Finset.sum_mul, hsum_M]
    exact le_of_mul_le_mul_left habs hn_pos
  have hrange_sq :
      (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 ≤ ((n : ℝ) / 2) * lapForm G x := by
    have htel := sum_range_delta (by omega) x
    rw [← htel]
    have hw := weighted_sq_sum_le (Finset.range (n - 1)) (cut G) (delta x) fun i hi => by
      have := (two_le_cut_and_even G hconn hreg heven (Finset.mem_range.mp hi)).1
      omega
    have hinv_le : ∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ) ≤ (n : ℝ) / 2 := by
      calc ∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)
          ≤ ∑ _i ∈ Finset.range (n - 1), (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h2 := (two_le_cut_and_even G hconn hreg heven (Finset.mem_range.mp hi)).1
            exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2)
        _ = ((n - 1 : ℕ) : ℝ) / 2 := by simp [div_eq_mul_inv]
        _ ≤ (n : ℝ) / 2 := by
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            linarith
    have hlap := sum_cut_mul_delta_sq_le_lapForm G hx
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ i ∈ Finset.range (n - 1), delta x i) ^ 2
        ≤ (∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (cut G i : ℝ)) *
            (∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2) := hw
      _ ≤ ((n : ℝ) / 2) * (∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le hsum_nonneg
      _ ≤ ((n : ℝ) / 2) * lapForm G x :=
            mul_le_mul_of_nonneg_left hlap (by positivity)
  have hterm2 :
      (d : ℝ) * (∑ r : Fin B, (blockLen n B r.1 : ℝ) * avg r ^ 2) ≤
      ((3 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x := by
    have hsum_sq :
        ∑ r : Fin B, (blockLen n B r.1 : ℝ) * avg r ^ 2 ≤
        (n : ℝ) * ((x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 / ((n / B : ℕ) : ℝ) ^ 2) := by
      calc ∑ r : Fin B, (blockLen n B r.1 : ℝ) * avg r ^ 2
          ≤ ∑ r : Fin B, (blockLen n B r.1 : ℝ) *
              ((x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 / ((n / B : ℕ) : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [← sq_abs (avg r), ← div_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (havg_bound r) 2
        _ = (n : ℝ) * ((x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 / ((n / B : ℕ) : ℝ) ^ 2) := by
            rw [← Finset.sum_mul, hsum_M]
    have hlap_nonneg : 0 ≤ lapForm G x := by
      have := sum_cut_mul_delta_sq_le_lapForm G hx
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range (n - 1), (cut G i : ℝ) * delta x i ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have h1 :
        (d : ℝ) * (∑ r : Fin B, (blockLen n B r.1 : ℝ) * avg r ^ 2) ≤
        (d : ℝ) * ((n : ℝ) ^ 2 / (2 * ((n / B : ℕ) : ℝ) ^ 2)) * lapForm G x := by
      have ha := mul_le_mul_of_nonneg_left hsum_sq (le_of_lt hd_pos)
      have hb := div_le_div_of_nonneg_right hrange_sq (sq_nonneg ((n / B : ℕ) : ℝ))
      have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ (d : ℝ) * (n : ℝ) by positivity)
      linarith [show (d : ℝ) * ((n : ℝ) * ((n : ℝ) / 2 * lapForm G x / ((n / B : ℕ) : ℝ) ^ 2)) =
        (d : ℝ) * ((n : ℝ) ^ 2 / (2 * ((n / B : ℕ) : ℝ) ^ 2)) * lapForm G x by ring]
    exact le_trans h1 (mul_le_mul_of_nonneg_right (between_class_coeff_bound hn hd2 hd_lt) hlap_nonneg)
  rw [hvar_decomp, mul_add]
  have hadd :
      ((142 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x +
      ((3 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x =
      ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 * lapForm G x := by ring
  linarith

/-! ### Section 6: Uniform relaxation-time bound on odd n >= 1000000 -/

private lemma relaxation_time_bound_of_odd {n : ℕ} (hn : 1000000 ≤ n) (hodd : Odd n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) :
    (d : ℝ) / algConn G ≤ ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 := by
  obtain ⟨hd2, heven, hd_lt⟩ := even_and_two_le_of_odd_connected_regular (by omega) hodd G hconn hreg
  set M_bound := ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2
  have hM_pos : 0 < M_bound := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonempty : Nonempty {x : Fin n → ℝ // x ≠ 0 ∧ ∑ i, x i = 0} := by
    let x0 : Fin n → ℝ := fun i => if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
    refine ⟨⟨x0, ?_, ?_⟩⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [x0] at this
    · have hsum0 : ∑ i : Fin n, x0 i =
          x0 ⟨0, by omega⟩ + x0 ⟨1, by omega⟩ +
          ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, x0 i := by
        rw [← Finset.add_sum_erase Finset.univ x0 (Finset.mem_univ ⟨0, by omega⟩)]
        have hmem1 : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
          simp [Fin.ext_iff]
        rw [← Finset.add_sum_erase _ x0 hmem1]
        ring
      rw [hsum0]
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, x0 i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have h1 : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
        have h0 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
        simp [x0, h0, h1]
      rw [hrest]
      simp [x0]
  have halg_ge : (d : ℝ) / M_bound ≤ algConn G := by
    unfold algConn
    refine le_ciInf fun x => ?_
    obtain ⟨H, hdecH, y, hHconn, hHreg, hmono, hysum, hysq, hlap⟩ :=
      exists_monotone_relabeling G hconn hreg x.1 x.2.2
    let _ := hdecH
    have hbound_y : (d : ℝ) * ∑ i : Fin n, y i ^ 2 ≤ M_bound * lapForm H y := by
      by_cases h400 : 400 ≤ d
      · exact case_large_d hn h400 hd_lt heven H hHconn hHreg hmono hysum
      · exact case_small_d hn hd2 (by omega) heven H hHconn hHreg hmono hysum
    rw [hysq, hlap] at hbound_y
    have hxsq_pos : 0 < ∑ i : Fin n, x.1 i ^ 2 := by
      have hne : ∃ i : Fin n, x.1 i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact x.2.1 (funext hall)
      obtain ⟨i0, hi0⟩ := hne
      have hle : x.1 i0 ^ 2 ≤ ∑ i : Fin n, x.1 i ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i0)
      have hpos : 0 < x.1 i0 ^ 2 := sq_pos_of_ne_zero hi0
      linarith
    rw [div_le_div_iff₀ hM_pos hxsq_pos]
    linarith
  have halg_pos : 0 < algConn G := lt_of_lt_of_le (div_pos hd_pos hM_pos) halg_ge
  rw [div_le_iff₀ halg_pos]
  have hmul := mul_le_mul_of_nonneg_left halg_ge (le_of_lt hM_pos)
  rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hmul
  linarith

private lemma relaxTimes_nonempty {n : ℕ} (hn : 2 ≤ n) : (relaxTimes n).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G : SimpleGraph (Fin n) := ⊤
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
  have hreg : G.IsRegularOfDegree (n - 1) := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [G, ne_comm]
    rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  exact ⟨((n - 1 : ℕ) : ℝ) / algConn G, G, inferInstance, n - 1, hconn, hreg, rfl⟩

private lemma ratio_le_of_odd {n : ℕ} (hn : 1000000 ≤ n) (hodd : Odd n) :
    sSup (relaxTimes n) / (3 * (n : ℝ) ^ 2 / (2 * Real.pi ^ 2)) ≤ 29 / 30 := by
  have hsup : sSup (relaxTimes n) ≤ ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 := by
    refine csSup_le (relaxTimes_nonempty (by omega)) ?_
    rintro t ⟨G, hdec, d, hconn, hreg, rfl⟩
    let _ := hdec
    exact relaxation_time_bound_of_odd hn hodd G d hconn hreg
  have hdenom_pos : 0 < 3 * (n : ℝ) ^ 2 / (2 * Real.pi ^ 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_le_iff₀ hdenom_pos]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have heq :
      (29 / 30 : ℝ) * (3 * (n : ℝ) ^ 2 / (2 * Real.pi ^ 2)) =
      ((145 / 100 : ℝ) / Real.pi ^ 2) * (n : ℝ) ^ 2 := by
    field_simp [hpi_ne]
    ring
  linarith

end AldousFillDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_03571.main) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 60) (by norm_num)
  let m := max N 1000000
  let n := 2 * m + 1
  have hn_ge_N : N ≤ n := by omega
  have hn_ge_big : 1000000 ≤ n := by omega
  have hodd : Odd n := ⟨m, rfl⟩
  have hclose := hN n hn_ge_N
  rw [Real.dist_eq, abs_lt] at hclose
  have hle := AldousFillDisproof.ratio_le_of_odd hn_ge_big hodd
  linarith

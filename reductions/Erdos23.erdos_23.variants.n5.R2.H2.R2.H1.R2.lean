import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2
import Mathlib

/-! # Reduction R2 for the order-23 upper bound step of Erdős Problem 23

Reduces `OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2.H1` (every triangle-free
graph on 23 vertices admits a two-coloring losing at most 20 edges) to two
clean external results:
- `H1`: Jin's theorem at order 23 (minimum degree ≥ 8 implies a homomorphism
  to the Andrásfai graph A_9 on 26 vertices).
- `H2`: Order-22 upper bound (every triangle-free graph on 22 vertices admits
  a two-coloring losing at most 17 edges).

Inside `main`, we formally prove:
1. Low-degree extension: deleting a vertex of degree ≤ 7 and extending an
   order-22 cut of loss ≤ 17 gives an order-23 cut of loss ≤ 20.
2. High-degree folding: A_9 → A_8 → … → A_2 = C_5, showing every full-support
   blow-up of A_3 … A_8 with minimum degree ≥ 8 admits a circular-interval cut
   losing ≤ 18, and every 23-vertex graph homomorphic to C_5 admits a seam cut
   losing ≤ 20.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2
open Finset SimpleGraph

/- ### Part 1: Folding Andrásfai graphs A_9 → … → A_2 = C_5 -/

private lemma mod_lt_or_sub (a n : ℕ) (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma rotate_preserves_andrasfai :
    ∀ k : ℕ, 3 ≤ k → k ≤ 9 →
      let n := 3 * k - 1
      ∀ z i j : ℕ, z < n → i < n → j < n →
        (k ≤ max i j - min i j ∧ max i j - min i j ≤ 2 * k - 1) →
        let i' := (i + n - z) % n
        let j' := (j + n - z) % n
        k ≤ max i' j' - min i' j' ∧ max i' j' - min i' j' ≤ 2 * k - 1 := by
  intro k hk1 hk2 n z i j hz hi hj ⟨h1, h2⟩
  dsimp only
  have hiz : (i + n - z) % n = if i + n - z < n then i + n - z else i + n - z - n :=
    mod_lt_or_sub (i + n - z) n (by omega)
  have hjz : (j + n - z) % n = if j + n - z < n then j + n - z else j + n - z - n :=
    mod_lt_or_sub (j + n - z) n (by omega)
  rw [hiz, hjz]
  split_ifs <;> omega

private lemma fold_preserves_andrasfai_omega (k : ℕ) (hk1 : 3 ≤ k) (hk2 : k ≤ 9)
    (i j : ℕ) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hi : i < 3 * k - 1) (hj : j < 3 * k - 1)
    (hadj : k ≤ max i j - min i j ∧ max i j - min i j ≤ 2 * k - 1) :
    let fold (x : ℕ) := x - 1 - (if k ≤ x then 1 else 0) - (if 2 * k ≤ x then 1 else 0)
    fold i < 3 * (k - 1) - 1 ∧
      k - 1 ≤ max (fold i) (fold j) - min (fold i) (fold j) ∧
      max (fold i) (fold j) - min (fold i) (fold j) ≤ 2 * (k - 1) - 1 := by
  dsimp only
  split_ifs <;> omega

private lemma fold_step (k : ℕ) (hk1 : 3 ≤ k) (hk2 : k ≤ 9)
    (K : SimpleGraph (Fin 23)) (f : Fin 23 → Fin (3 * k - 1))
    (hf : ∀ u v, K.Adj u v →
      let d := max (f u).val (f v).val - min (f u).val (f v).val
      k ≤ d ∧ d ≤ 2 * k - 1)
    (empty : ∃ z : Fin (3 * k - 1), ∀ v : Fin 23, f v ≠ z) :
    ∃ g : Fin 23 → Fin (3 * (k - 1) - 1), ∀ u v, K.Adj u v →
      let d := max (g u).val (g v).val - min (g u).val (g v).val
      k - 1 ≤ d ∧ d ≤ 2 * (k - 1) - 1 := by
  obtain ⟨z, hz⟩ := empty
  let n := 3 * k - 1
  let rot (v : Fin 23) : ℕ := ((f v).val + n - z.val) % n
  have hrot_lt : ∀ v, rot v < n := fun v => Nat.mod_lt _ (by omega)
  have hrot_ne : ∀ v, rot v ≠ 0 := by
    intro v hv
    apply hz v
    apply Fin.ext
    have h1 := (f v).isLt
    have h2 := z.isLt
    have hmod : ((f v).val + n - z.val) % n =
        if (f v).val + n - z.val < n then (f v).val + n - z.val else (f v).val + n - z.val - n :=
      mod_lt_or_sub ((f v).val + n - z.val) n (by omega)
    change ((f v).val + n - z.val) % n = 0 at hv
    rw [hmod] at hv
    split_ifs at hv <;> omega
  let fold (i : ℕ) := i - 1 - (if k ≤ i then 1 else 0) - (if 2 * k ≤ i then 1 else 0)
  have hfold_lt : ∀ v, fold (rot v) < 3 * (k - 1) - 1 := by
    intro v
    have h1 := hrot_lt v
    have h2 := hrot_ne v
    dsimp only [fold]
    split_ifs <;> omega
  refine ⟨fun v => ⟨fold (rot v), hfold_lt v⟩, fun u v huv => ?_⟩
  have hrot_adj := rotate_preserves_andrasfai k hk1 hk2 z.val (f u).val (f v).val
    z.isLt (f u).isLt (f v).isLt (hf u v huv)
  exact (fold_preserves_andrasfai_omega k hk1 hk2 (rot u) (rot v)
    (hrot_ne u) (hrot_ne v) (hrot_lt u) (hrot_lt v) hrot_adj).2

/- ### Part 2: Finite cut bounds for full-support blow-ups of A_3 … A_8 -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma finite_andrasfai_cuts :
    let dist : ℕ → ℕ → List (List ℕ) :=
      Nat.rec (fun total => if total = 0 then [[]] else [])
        (fun _ ih total => (List.range (total + 1)).flatMap fun a =>
          (ih (total - a)).map (a :: ·))
    let check (t : Fin 6) : Bool :=
      let k := t.val + 3
      let n := 3 * k - 1
      let vs := List.range n
      let adj (i j : ℕ) :=
        let d := max i j - min i j
        decide (k ≤ d ∧ d ≤ 2 * k - 1)
      let inside (start i : ℕ) := (i + n - start) % n < n / 2
      let lostEdges (start : ℕ) :=
        vs.flatMap fun j => ((List.range j).filter fun i =>
          adj i j && (decide (inside start i) == decide (inside start j))).map (·, j)
      let cuts := vs.map lostEdges
      (dist n (8 - k)).all fun v =>
        let w := (vs.map fun i =>
          1 + v[i]?.getD 0 + v[(i + k) % n]?.getD 0 + v[(i + 2 * k) % n]?.getD 0).toArray
        cuts.any fun edges => (edges.map fun e => w[e.1]?.getD 0 * w[e.2]?.getD 0).sum ≤ 18
    ∀ t : Fin 6, check t = true := by
  intro dist check
  have h0 : check 0 = true := by decide +kernel
  have h1 : check 1 = true := by decide +kernel
  have h2 : check 2 = true := by decide +kernel
  have h3 : check 3 = true := by decide +kernel
  have h4 : check 4 = true := by decide +kernel
  have h5 : check 5 = true := by decide +kernel
  intro t
  fin_cases t
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma dist_mem (xs : List ℕ) :
    xs ∈ (Nat.rec (fun total => if total = 0 then [[]] else [])
      (fun _ ih total => (List.range (total + 1)).flatMap fun a =>
        (ih (total - a)).map (a :: ·)) xs.length xs.sum : List (List ℕ)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.sum_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, by omega, xs, by simpa [Nat.add_sub_cancel_left] using ih, rfl⟩

private lemma andrasfai_cover : ∀ u : Fin 6, ((List.range (3 * (u.val + 3) - 1)).flatMap fun i =>
    (List.range (u.val + 3)).map fun j => (i + j) % (3 * (u.val + 3) - 1)).Perm
    ((List.range (u.val + 3)).flatMap fun _ => List.range (3 * (u.val + 3) - 1)) := by
  decide +kernel

private lemma andrasfai_triple : ∀ u : Fin 6, ∀ z : Fin (3 * (u.val + 3) - 1),
    let ku := u.val + 3
    let nu := 3 * ku - 1
    let win (i : ℕ) := (List.range ku).map fun j => (i + j) % nu
    (win z.val ++ win ((z.val + ku) % nu) ++ win ((z.val + 2 * ku) % nu)).Perm
      (z.val :: List.range nu) := by
  decide +kernel

private lemma a2_to_c5 : ∀ a b : Fin 5,
    (2 ≤ max a.val b.val - min a.val b.val ∧ max a.val b.val - min a.val b.val ≤ 3) →
    (⟨(2 * b.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      ⟨(2 * a.val) % 5, Nat.mod_lt _ (by omega)⟩ + 1 ∨
    (⟨(2 * a.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      ⟨(2 * b.val) % 5, Nat.mod_lt _ (by omega)⟩ + 1 := by
  decide

private lemma seam_link_pair : ∀ x y z : Fin 5, (y = x + 1 ∨ x = y + 1) →
    (decide (x = z ∨ x = z + 1 ∨ x = z + 3) = decide (y = z ∨ y = z + 1 ∨ y = z + 3)) →
    (x = z ∧ y = z + 1) ∨ (x = z + 1 ∧ y = z) := by
  decide

open scoped Classical

private lemma full_support_andrasfai_cut (t : Fin 6) (K : SimpleGraph (Fin 23))
    (hdeg : ∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card)
    (f : Fin 23 → Fin (3 * (t.val + 3) - 1))
    (hf : ∀ u v, K.Adj u v →
      let d := max (f u).val (f v).val - min (f u).val (f v).val
      t.val + 3 ≤ d ∧ d ≤ 2 * (t.val + 3) - 1)
    (hsurj : Function.Surjective f) :
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 18 := by
  let k := t.val + 3
  let n := 3 * k - 1
  let vs := List.range n
  let w (i : ℕ) : ℕ := (Finset.univ.filter fun v : Fin 23 => (f v).val = i).card
  have hsum_range : ∀ (m : ℕ) (g : ℕ → ℕ), ((List.range m).map g).sum = ∑ x ∈ Finset.range m, g x := by
    intro m g; induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  have hw_total : (vs.map w).sum = 23 := by
    have hsum : ∑ i : Fin n, w i.val = 23 := by
      have hcard : (Finset.univ : Finset (Fin 23)).card = 23 := by simp
      rw [← hcard]
      have hfib := (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) (fun a _ => Finset.mem_univ _)).symm
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w]
      congr 1; ext v; simp [Fin.ext_iff]
    rw [hsum_range, ← Fin.sum_univ_eq_sum_range (fun i => w i) n]
    exact hsum
  let winSum (i : ℕ) : ℕ := (((List.range k).map fun j => (i + j) % n).map w).sum
  have hwin_ge : ∀ i < n, 8 ≤ winSum i := by
    intro i hi
    have hj_lt : (i + 2 * k - 1) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨v, hv⟩ := hsurj ⟨(i + 2 * k - 1) % n, hj_lt⟩
    have hv_deg := hdeg v
    have hsub : (Finset.univ.filter fun u => K.Adj v u) ⊆
        ((List.range k).map fun j => (i + j) % n).toFinset.biUnion
          (fun m => Finset.univ.filter fun u : Fin 23 => (f u).val = m) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hadj := hf v u hu
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_range,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hfv : (f v).val = (i + 2 * k - 1) % n := congrArg Fin.val hv
      have hfu := (f u).isLt
      have hfv_eq : (i + 2 * k - 1) % n =
          if i + 2 * k - 1 < n then i + 2 * k - 1 else i + 2 * k - 1 - n :=
        mod_lt_or_sub (i + 2 * k - 1) n (by omega)
      let j := ((f u).val + n - i) % n
      have hj_eq : j = if (f u).val + n - i < n then (f u).val + n - i else (f u).val + n - i - n :=
        mod_lt_or_sub ((f u).val + n - i) n (by omega)
      have hj_range : j < k := by
        rw [hfv_eq] at hfv
        rw [hj_eq]
        split_ifs at hfv <;> split_ifs <;> omega
      refine ⟨(f u).val, ⟨j, hj_range, ?_⟩, rfl⟩
      dsimp only [j]
      have : (i + ((f u).val + n - i) % n) % n = (f u).val % n := by
        have h1 : (i + ((f u).val + n - i)) % n = (f u).val % n := by
          have : i + ((f u).val + n - i) = (f u).val + n := by omega
          rw [this, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
      rw [this, Nat.mod_eq_of_lt hfu]
    have hcard_le := Finset.card_le_card hsub
    have hnodup_win : ((List.range k).map fun j => (i + j) % n).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have ha' := mod_lt_or_sub (i + a) n (by omega)
      have hb' := mod_lt_or_sub (i + b) n (by omega)
      rw [ha', hb'] at hab
      split_ifs at hab <;> omega
    have hbiUnion_le : (((List.range k).map fun j => (i + j) % n).toFinset.biUnion
        (fun m => Finset.univ.filter fun u : Fin 23 => (f u).val = m)).card ≤ winSum i := by
      calc _ ≤ ∑ m ∈ ((List.range k).map fun j => (i + j) % n).toFinset, w m :=
            Finset.card_biUnion_le
        _ = (((List.range k).map fun j => (i + j) % n).map w).sum :=
            List.sum_toFinset w hnodup_win
    omega
  let s (i : ℕ) : ℕ := winSum i - 8
  have hflat : ∀ {α : Type} (xs : List ℕ) (g : ℕ → List α) (val : α → ℕ),
      ((xs.flatMap g).map val).sum = (xs.map fun i => ((g i).map val).sum).sum := by
    intro α xs g val
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hwin_total : (vs.map winSum).sum = k * 23 := by
    have h := ((andrasfai_cover t).map w).sum_eq
    rw [hflat, hflat] at h
    change (vs.map winSum).sum = ((List.range k).map fun _ => (vs.map w).sum).sum at h
    simpa [hw_total, List.map_const', List.sum_replicate] using h
  have hslack_total : (vs.map s).sum = 8 - k := by
    have hsum : ∀ xs : List ℕ, (∀ i ∈ xs, 8 ≤ winSum i) →
        (xs.map winSum).sum = (xs.map s).sum + 8 * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hx := hxs x (by simp)
        have htail := ih (fun y hy => hxs y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hsx : s x = winSum x - 8 := rfl
        omega
    have h1 := hsum vs (fun i hi => hwin_ge i (List.mem_range.mp hi))
    rw [hwin_total, List.length_range] at h1
    have hkn : n = 3 * k - 1 := rfl
    have hk_le : k ≤ 8 := by omega
    omega
  have hrecover : ∀ i < n, 1 + s i + s ((i + k) % n) + s ((i + 2 * k) % n) = w i := by
    intro i hi
    have h := ((andrasfai_triple t ⟨i, hi⟩).map w).sum_eq
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h
    change winSum i + winSum ((i + k) % n) + winSum ((i + 2 * k) % n) = w i + (vs.map w).sum at h
    have h1 := hwin_ge i hi
    have h2 := hwin_ge ((i + k) % n) (Nat.mod_lt _ (by omega))
    have h3 := hwin_ge ((i + 2 * k) % n) (Nat.mod_lt _ (by omega))
    dsimp only [s]
    omega
  let slackList := vs.map s
  have hmem := dist_mem slackList
  rw [List.length_map, List.length_range, hslack_total] at hmem
  have hcheck := List.all_eq_true.mp (finite_andrasfai_cuts t) slackList hmem
  obtain ⟨edges, hedges_mem, hedges_le⟩ := List.any_eq_true.mp hcheck
  obtain ⟨start, hstart_mem, rfl⟩ := List.mem_map.mp hedges_mem
  let inside (i : ℕ) : Bool := decide ((i + n - start) % n < n / 2)
  refine ⟨fun v => inside (f v).val, ?_⟩
  have htable : ∀ i < n,
      ((vs.map fun j => 1 + slackList[j]?.getD 0 + slackList[(j + k) % n]?.getD 0 +
        slackList[(j + 2 * k) % n]?.getD 0).toArray[i]?.getD 0) = w i := by
    intro i hi
    have hget : ∀ j < n, slackList[j]?.getD 0 = s j := by
      intro j hj
      simp [slackList, vs, List.getElem?_range hj]
    simp only [List.getElem?_toArray, List.getElem?_map, vs, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    rw [hget i hi, hget ((i + k) % n) (Nat.mod_lt _ (by omega)),
      hget ((i + 2 * k) % n) (Nat.mod_lt _ (by omega))]
    exact hrecover i hi
  have hloss_eq : (((vs.flatMap fun j => ((List.range j).filter fun i =>
      (let d := max i j - min i j; decide (k ≤ d ∧ d ≤ 2 * k - 1)) &&
        (inside i == inside j)).map (·, j)).map fun e =>
      ((vs.map fun j => 1 + slackList[j]?.getD 0 + slackList[(j + k) % n]?.getD 0 +
        slackList[(j + 2 * k) % n]?.getD 0).toArray[e.1]?.getD 0) *
      ((vs.map fun j => 1 + slackList[j]?.getD 0 + slackList[(j + k) % n]?.getD 0 +
        slackList[(j + 2 * k) % n]?.getD 0).toArray[e.2]?.getD 0)).sum) =
      ∑ j : Fin n, ∑ i : Fin n,
        if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
        then w i.val * w j.val else 0 := by
    simp only [Fin.lt_def]
    rw [hflat, Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin n,
      if i.val < j ∧ (k ≤ j - i.val ∧ j - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j
      then w i.val * w j else 0) n, hsum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      if i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j then w i * w j else 0) n]
    have hinner : (((List.range j).filter fun i =>
        (let d := max i j - min i j; decide (k ≤ d ∧ d ≤ 2 * k - 1)) &&
          (inside i == inside j)).map fun i =>
        ((vs.map fun l => 1 + slackList[l]?.getD 0 + slackList[(l + k) % n]?.getD 0 +
          slackList[(l + 2 * k) % n]?.getD 0).toArray[i]?.getD 0) *
        ((vs.map fun l => 1 + slackList[l]?.getD 0 + slackList[(l + k) % n]?.getD 0 +
          slackList[(l + 2 * k) % n]?.getD 0).toArray[j]?.getD 0)).sum =
        ∑ i ∈ Finset.range n,
          if i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j then w i * w j else 0 := by
      have hfilter_sum : ∀ (xs : List ℕ) (p : ℕ → Bool) (val : ℕ → ℕ),
          ((xs.filter p).map val).sum = (xs.map fun x => if p x then val x else 0).sum := by
        intro xs p val; induction xs with
        | nil => simp
        | cons x xs ih => cases hpx : p x <;> simp [ih, hpx]
      rw [hfilter_sum, hsum_range]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt hj_lt))]
      · apply Finset.sum_congr rfl
        intro i hi
        have hi_lt : i < j := Finset.mem_range.mp hi
        have hmax : max i j = j := Nat.max_eq_right (Nat.le_of_lt hi_lt)
        have hmin : min i j = i := Nat.min_eq_left (Nat.le_of_lt hi_lt)
        rw [htable i (by omega), htable j hj_lt]
        by_cases hc : k ≤ j - i ∧ j - i ≤ 2 * k - 1 ∧ inside i = inside j
        · rcases hc with ⟨h1, h2, h3⟩
          dsimp only
          rw [hmax, hmin]
          simp [h1, h2, h3, hi_lt]
        · dsimp only
          have hfalse : ((decide (k ≤ max i j - min i j ∧ max i j - min i j ≤ 2 * k - 1) &&
              (inside i == inside j)) = false) := by
            rw [hmax, hmin]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
            tauto
          rw [hfalse]
          have hneg : ¬ (i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j) := by tauto
          rw [if_neg hneg]
          rfl
      · intro i hi hni
        simp only [Finset.mem_range, not_lt] at hi hni
        have hneg : ¬ (i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j) := by omega
        rw [if_neg hneg]
    simpa [List.map_map, Function.comp_def] using hinner
  have hle18 : (∑ j : Fin n, ∑ i : Fin n,
      if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
      then w i.val * w j.val else 0) ≤ 18 := by
    rw [← hloss_eq]
    exact of_decide_eq_true hedges_le
  have hcut_le : (∑ u : Fin 23, ∑ v : Fin 23,
      if u < v ∧ K.Adj u v ∧ inside (f u).val = inside (f v).val then (1 : ℕ) else 0) ≤
      ∑ j : Fin n, ∑ i : Fin n,
        if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
        then w i.val * w j.val else 0 := by
    have hmap : ∀ u v : Fin 23, u < v → K.Adj u v → inside (f u).val = inside (f v).val →
        (f u < f v ∧ (k ≤ (f v).val - (f u).val ∧ (f v).val - (f u).val ≤ 2 * k - 1) ∧
          inside (f u).val = inside (f v).val) ∨
        (f v < f u ∧ (k ≤ (f u).val - (f v).val ∧ (f u).val - (f v).val ≤ 2 * k - 1) ∧
          inside (f v).val = inside (f u).val) := by
      intro u v _ huv hcol
      have hadj := hf u v huv
      by_cases hlt : (f u).val < (f v).val
      · left; exact ⟨hlt, by omega, hcol⟩
      · right; exact ⟨by omega, by omega, hcol.symm⟩
    let S := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
      fun p => p.1 < p.2 ∧ K.Adj p.1 p.2 ∧ inside (f p.1).val = inside (f p.2).val
    have hLHS : (∑ u : Fin 23, ∑ v : Fin 23,
        if u < v ∧ K.Adj u v ∧ inside (f u).val = inside (f v).val then (1 : ℕ) else 0) = S.card := by
      rw [← Finset.sum_product']; dsimp only [S]; rw [Finset.card_filter]; rfl
    rw [hLHS]
    let T := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
      fun p => f p.1 < f p.2 ∧ (k ≤ (f p.2).val - (f p.1).val ∧ (f p.2).val - (f p.1).val ≤ 2 * k - 1) ∧
        inside (f p.1).val = inside (f p.2).val
    have hcard_S_T : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun p => if f p.1 < f p.2 then p else (p.2, p.1)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe] at hp
        dsimp only [S] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_coe]
        rcases hmap p.1 p.2 hp.1 hp.2.1 hp.2.2 with h1 | h2
        · simp only [h1.1, ↓reduceIte]
          dsimp only [T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h1
        · have hnot : ¬ (f p.1 < f p.2) := not_lt.mpr (le_of_lt h2.1)
          simp only [hnot, ↓reduceIte]
          dsimp only [T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h2
      · intro p hp q hq heq
        rw [Finset.mem_coe] at hp hq
        dsimp only [S] at hp hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        by_cases h1 : f p.1 < f p.2 <;> by_cases h2 : f q.1 < f q.2 <;>
          simp only [h1, h2, ↓reduceIte] at heq
        · exact heq
        · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
          have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
          dsimp only at e1 e2
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
          have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
          dsimp only at e1 e2
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    have hT_eq : T.card = ∑ j : Fin n, ∑ i : Fin n,
        if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
        then w i.val * w j.val else 0 := by
      have hfib : T.card = ∑ q : Fin n × Fin n,
          (T.filter fun p => (f p.1, f p.2) = q).card :=
        Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ _)
      rw [hfib, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      by_cases hc : i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
      · simp only [hc, ↓reduceIte]
        have heq_set : T.filter (fun p => (f p.1, f p.2) = (i, j)) =
            (Finset.univ.filter fun u : Fin 23 => (f u).val = i.val) ×ˢ
            (Finset.univ.filter fun v : Fin 23 => (f v).val = j.val) := by
          ext ⟨u, v⟩
          dsimp only [T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro ⟨_, hfu, hfv⟩; exact ⟨hfu, hfv⟩
          · rintro ⟨hu, hv⟩
            have hfu : f u = i := Fin.ext hu
            have hfv : f v = j := Fin.ext hv
            rw [hfu, hfv]
            exact ⟨hc, rfl, rfl⟩
        rw [heq_set, Finset.card_product]
        rfl
      · simp only [hc, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp heq
        dsimp only [T] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Prod.mk.injEq] at heq
        rcases heq with ⟨h1, h2⟩
        rw [h1, h2] at hp
        exact hc hp
    omega
  exact hcut_le.trans hle18

/- ### Part 3: Pentagon seam cut ≤ 20 and low-degree extension ≤ 20 -/

private lemma pentagon_cut_le_20 (K : SimpleGraph (Fin 23))
    (g : Fin 23 → Fin 5) (hg : ∀ u v, K.Adj u v → g v = g u + 1 ∨ g u = g v + 1) :
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 20 := by
  let sz (r : Fin 5) : ℕ := (Finset.univ.filter fun v : Fin 23 => g v = r).card
  have hsz_sum : sz 0 + sz 1 + sz 2 + sz 3 + sz 4 = 23 := by
    have hcard : (Finset.univ : Finset (Fin 23)).card = 23 := by simp
    have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)
    rw [hcard, Fin.sum_univ_five] at h
    exact h.symm
  have hex_le20 : ∃ r : Fin 5, sz r * sz (r + 1) ≤ 20 := by
    by_contra hall
    push Not at hall
    have hge5 : ∀ x y z u v : ℕ, x + y + z + u + v = 23 →
        21 ≤ x * y → 21 ≤ z * u → 21 ≤ v * x → 5 ≤ x := by
      intro x y z u v hsum hxy hzu hvx
      by_contra hlt
      have hx : x ≤ 4 := by omega
      interval_cases x
      · omega
      · have hy : 21 ≤ y := by omega
        omega
      · have hy : 11 ≤ y := by omega
        have hv : 11 ≤ v := by omega
        omega
      · have hy : 7 ≤ y := by omega
        have hv : 7 ≤ v := by omega
        have hzu_sum : z + u ≤ 6 := by omega
        rcases (show z ≤ 3 ∨ u ≤ 3 by omega) with hz | hu <;> nlinarith
      · have hy : 6 ≤ y := by omega
        have hv : 6 ≤ v := by omega
        have hzu_sum : z + u ≤ 7 := by omega
        rcases (show z ≤ 3 ∨ u ≤ 3 by omega) with hz | hu <;> nlinarith
    have h0 : 21 ≤ sz 0 * sz 1 := hall 0
    have h1 : 21 ≤ sz 1 * sz 2 := hall 1
    have h2 : 21 ≤ sz 2 * sz 3 := hall 2
    have h3 : 21 ≤ sz 3 * sz 4 := hall 3
    have h4 : 21 ≤ sz 4 * sz 0 := hall 4
    have ha : 5 ≤ sz 0 := hge5 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) hsz_sum h0 h2 h4
    have hb : 5 ≤ sz 1 := hge5 (sz 1) (sz 2) (sz 3) (sz 4) (sz 0) (by omega) h1 h3 h0
    have hc : 5 ≤ sz 2 := hge5 (sz 2) (sz 3) (sz 4) (sz 0) (sz 1) (by omega) h2 h4 h1
    have hd : 5 ≤ sz 3 := hge5 (sz 3) (sz 4) (sz 0) (sz 1) (sz 2) (by omega) h3 h0 h2
    have he : 5 ≤ sz 4 := hge5 (sz 4) (sz 0) (sz 1) (sz 2) (sz 3) (by omega) h4 h1 h3
    omega
  obtain ⟨r, hr⟩ := hex_le20
  let c : Fin 23 → Bool := fun v => decide (g v = r ∨ g v = r + 1 ∨ g v = r + 3)
  refine ⟨c, ?_⟩
  let S := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
    fun p => p.1 < p.2 ∧ K.Adj p.1 p.2 ∧ c p.1 = c p.2
  have hLHS : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = S.card := by
    rw [← Finset.sum_product']; dsimp only [S]; rw [Finset.card_filter]; rfl
  rw [hLHS]
  have hprod_card : sz r * sz (r + 1) =
      ((Finset.univ.filter fun v : Fin 23 => g v = r) ×ˢ
       (Finset.univ.filter fun v : Fin 23 => g v = r + 1)).card :=
    (Finset.card_product _ _).symm
  have hle : S.card ≤ sz r * sz (r + 1) := by
    rw [hprod_card]
    refine Finset.card_le_card_of_injOn (fun p => if g p.1 = r then p else (p.2, p.1)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp
      dsimp only [S] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_coe]
      have hadj := hg p.1 p.2 hp.2.1
      have hpair : (g p.1 = r ∧ g p.2 = r + 1) ∨ (g p.1 = r + 1 ∧ g p.2 = r) :=
        seam_link_pair (g p.1) (g p.2) r hadj hp.2.2
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have hne : g p.1 ≠ r := by
          rw [h1]; intro h; have := congrArg (· - r) h; simp at this
        simp [h1, h2]
    · intro p hp q hq heq
      rw [Finset.mem_coe] at hp hq
      dsimp only [S] at hp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      by_cases h1 : g p.1 = r <;> by_cases h2 : g q.1 = r <;> simp only [h1, h2, ↓reduceIte] at heq
      · exact heq
      · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
        have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
        dsimp only at e1 e2
        have hp1 : p.1.val < p.2.val := hp.1
        have hq1 : q.1.val < q.2.val := hq.1
        omega
      · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
        have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
        dsimp only at e1 e2
        have hp1 : p.1.val < p.2.val := hp.1
        have hq1 : q.1.val < q.2.val := hq.1
        omega
      · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  omega

private lemma high_degree_cut_le_20 (K : SimpleGraph (Fin 23))
    (hdeg : ∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card)
    (f9 : Fin 23 → Fin 26)
    (hf9 : ∀ u v, K.Adj u v →
      let d := max (f9 u).val (f9 v).val - min (f9 u).val (f9 v).val
      9 ≤ d ∧ d ≤ 17) :
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 20 := by
  by_contra hno
  push Not at hno
  have hmin : ∀ c : Fin 23 → Bool,
      21 ≤ ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0 :=
    fun c => hno c
  have step_down : ∀ t : Fin 6,
      (∃ f : Fin 23 → Fin (3 * (t.val + 3) - 1), ∀ u v, K.Adj u v →
        let d := max (f u).val (f v).val - min (f u).val (f v).val
        t.val + 3 ≤ d ∧ d ≤ 2 * (t.val + 3) - 1) →
      ∃ g : Fin 23 → Fin (3 * (t.val + 2) - 1), ∀ u v, K.Adj u v →
        let d := max (g u).val (g v).val - min (g u).val (g v).val
        t.val + 2 ≤ d ∧ d ≤ 2 * (t.val + 2) - 1 := by
    intro t ⟨f, hf⟩
    by_cases hsurj : Function.Surjective f
    · obtain ⟨c, hc⟩ := full_support_andrasfai_cut t K hdeg f hf hsurj
      have := hmin c; omega
    · simp only [Function.Surjective, not_forall, not_exists] at hsurj
      exact fold_step (t.val + 3) (by omega) (by omega) K f hf hsurj
  have hnot9 : ∃ z : Fin 26, ∀ v : Fin 23, f9 v ≠ z := by
    by_contra h
    push Not at h
    have hle := Fintype.card_le_of_surjective f9 h
    simp at hle
  have h8 := fold_step 9 (by omega) (by omega) K f9 hf9 hnot9
  have h7 := step_down 5 h8
  have h6 := step_down 4 h7
  have h5 := step_down 3 h6
  have h4 := step_down 2 h5
  have h3 := step_down 1 h4
  obtain ⟨f2, hf2⟩ := step_down 0 h3
  have hg : ∀ u v, K.Adj u v →
      (⟨(2 * (f2 v).val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
        ⟨(2 * (f2 u).val) % 5, Nat.mod_lt _ (by omega)⟩ + 1 ∨
      (⟨(2 * (f2 u).val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
        ⟨(2 * (f2 v).val) % 5, Nat.mod_lt _ (by omega)⟩ + 1 :=
    fun u v huv => a2_to_c5 (f2 u) (f2 v) (hf2 u v huv)
  obtain ⟨c, hc⟩ := pentagon_cut_le_20 K
    (fun v => ⟨(2 * (f2 v).val) % 5, Nat.mod_lt _ (by omega)⟩) hg
  have := hmin c
  omega

private lemma low_degree_cut_le_20 (K : SimpleGraph (Fin 23)) (htri : K.CliqueFree 3)
    (v₀ : Fin 23) (hdeg : (Finset.univ.filter fun u => K.Adj v₀ u).card ≤ 7)
    (h22 : ∀ H : SimpleGraph (Fin 22), H.CliqueFree 3 →
      ∃ c : Fin 22 → Bool,
        (∑ i : Fin 22, ∑ j : Fin 22,
          if i < j ∧ H.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 17) :
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 20 := by
  let H : SimpleGraph (Fin 22) := K.comap v₀.succAbove
  have hH_tri : H.CliqueFree 3 := by
    intro s hs
    have hmap : K.IsNClique 3 (s.map ⟨v₀.succAbove, v₀.succAbove_right_injective⟩) := by
      rw [SimpleGraph.isNClique_iff] at hs ⊢
      refine ⟨?_, by simp [hs.2]⟩
      intro x hx y hy hne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hs.1 ha hb (fun eq => hne (congrArg v₀.succAbove eq))
    exact htri _ hmap
  obtain ⟨c₂₂, hc₂₂⟩ := h22 H hH_tri
  let Nfalse := (Finset.univ : Finset (Fin 22)).filter
    fun i => K.Adj v₀ (v₀.succAbove i) ∧ c₂₂ i = false
  let Ntrue := (Finset.univ : Finset (Fin 22)).filter
    fun i => K.Adj v₀ (v₀.succAbove i) ∧ c₂₂ i = true
  have hNsum : Nfalse.card + Ntrue.card ≤ 7 := by
    have hdisj : Disjoint Nfalse Ntrue := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      dsimp only [Nfalse, Ntrue] at hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rw [hi1.2] at hi2
      exact Bool.false_ne_true hi2.2
    have hunion : (Nfalse ∪ Ntrue).card ≤ (Finset.univ.filter fun u => K.Adj v₀ u).card := by
      refine Finset.card_le_card_of_injOn v₀.succAbove ?_ (fun _ _ _ _ h => v₀.succAbove_right_injective h)
      intro i hi
      rw [Finset.mem_coe, Finset.mem_union] at hi
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with h | h <;> (dsimp only [Nfalse, Ntrue] at h; exact (Finset.mem_filter.mp h).2.1)
    rw [← Finset.card_union_of_disjoint hdisj]
    omega
  have hex_b : ∃ b : Bool,
      ((Finset.univ : Finset (Fin 22)).filter fun i => K.Adj v₀ (v₀.succAbove i) ∧ c₂₂ i = b).card ≤ 3 := by
    by_cases h : Nfalse.card ≤ 3
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩; change Ntrue.card ≤ 3; omega
  obtain ⟨b, hb⟩ := hex_b
  let c : Fin 23 → Bool := v₀.insertNth b c₂₂
  refine ⟨c, ?_⟩
  let S := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
    fun p => p.1 < p.2 ∧ K.Adj p.1 p.2 ∧ c p.1 = c p.2
  have hLHS : (∑ i : Fin 23, ∑ j : Fin 23,
      if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = S.card := by
    rw [← Finset.sum_product']; dsimp only [S]; rw [Finset.card_filter]; rfl
  rw [hLHS]
  let S_old := S.filter fun p => p.1 ≠ v₀ ∧ p.2 ≠ v₀
  let S_new := S.filter fun p => p.1 = v₀ ∨ p.2 = v₀
  have hS_split : S.card ≤ S_old.card + S_new.card := by
    have hsub : S ⊆ S_old ∪ S_new := by
      intro p hp
      rw [Finset.mem_union]
      by_cases h : p.1 = v₀ ∨ p.2 = v₀
      · right; exact Finset.mem_filter.mpr ⟨hp, h⟩
      · left; exact Finset.mem_filter.mpr ⟨hp, not_or.mp h⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hSold_le : S_old.card ≤ 17 := by
    let S22 := (Finset.univ : Finset (Fin 22 × Fin 22)).filter
      fun p => p.1 < p.2 ∧ H.Adj p.1 p.2 ∧ c₂₂ p.1 = c₂₂ p.2
    have hS22 : S22.card ≤ 17 := by
      have heq : (∑ i : Fin 22, ∑ j : Fin 22,
          if i < j ∧ H.Adj i j ∧ c₂₂ i = c₂₂ j then (1 : ℕ) else 0) = S22.card := by
        rw [← Finset.sum_product']; dsimp only [S22]; rw [Finset.card_filter]; rfl
      rw [← heq]
      exact hc₂₂
    have hle : S_old.card ≤ S22.card := by
      have hsurj : S_old ⊆ S22.image (fun p => (v₀.succAbove p.1, v₀.succAbove p.2)) := by
        intro p hp
        dsimp only [S_old, S] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨⟨hlt, hadj, hcol⟩, hne1, hne2⟩ := hp
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne1
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne2
        rw [Finset.mem_image]
        refine ⟨(i, j), ?_, Prod.ext hi hj⟩
        dsimp only [S22]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · rw [← hi, ← hj] at hlt; exact v₀.succAbove_lt_succAbove_iff.mp hlt
        · change K.Adj (v₀.succAbove i) (v₀.succAbove j); rwa [hi, hj]
        · rw [← hi, ← hj] at hcol
          simpa [c, Fin.insertNth_apply_succAbove] using hcol
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    omega
  have hSnew_le : S_new.card ≤ 3 := by
    let Nb := (Finset.univ : Finset (Fin 22)).filter
      fun i => K.Adj v₀ (v₀.succAbove i) ∧ c₂₂ i = b
    have hsub : S_new ⊆ Nb.image (fun i =>
        if v₀ < v₀.succAbove i then (v₀, v₀.succAbove i) else (v₀.succAbove i, v₀)) := by
      intro p hp
      dsimp only [S_new, S] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨hlt, hadj, hcol⟩, hor⟩ := hp
      rw [Finset.mem_image]
      rcases hor with h1 | h2
      · have hne2 : p.2 ≠ v₀ := by rw [← h1]; exact ne_of_gt hlt
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne2
        refine ⟨i, ?_, ?_⟩
        · dsimp only [Nb]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [hi, ← h1]; exact hadj, ?_⟩
          rw [h1, ← hi] at hcol
          simpa [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hcol.symm
        · have hlt' : v₀ < v₀.succAbove i := by rw [hi, ← h1]; exact hlt
          rw [if_pos hlt']
          exact Prod.ext h1.symm hi
      · have hne1 : p.1 ≠ v₀ := by rw [← h2]; exact ne_of_lt hlt
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne1
        refine ⟨i, ?_, ?_⟩
        · dsimp only [Nb]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [hi, ← h2]; exact hadj.symm, ?_⟩
          rw [h2, ← hi] at hcol
          simpa [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hcol
        · have hnotlt : ¬ (v₀ < v₀.succAbove i) := not_lt.mpr (le_of_lt (by rw [hi, ← h2]; exact hlt))
          rw [if_neg hnotlt]
          exact Prod.ext hi h2.symm
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hb
  omega

/-- Jin's theorem at order 23: every triangle-free graph on 23 vertices of
minimum degree at least 8 admits a homomorphism to the Andrásfai graph A_9. -/
def H1 : Prop :=
  ∀ K : SimpleGraph (Fin 23), K.CliqueFree 3 →
    (∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card) →
    ∃ f : Fin 23 → Fin 26, ∀ u v : Fin 23, K.Adj u v →
      let d := max (f u).val (f v).val - min (f u).val (f v).val
      9 ≤ d ∧ d ≤ 17

/-- Order-22 upper bound: every triangle-free graph on 22 vertices admits a
two-coloring losing at most 17 edges. -/
def H2 : Prop :=
  ∀ H : SimpleGraph (Fin 22), H.CliqueFree 3 →
    ∃ c : Fin 22 → Bool,
      (∑ i : Fin 22, ∑ j : Fin 22,
        if i < j ∧ H.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 17

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2.H1 := by
  intro h1 h2 K htri
  by_cases hlow : ∃ v : Fin 23, (Finset.univ.filter fun u => K.Adj v u).card ≤ 7
  · obtain ⟨v₀, hv₀⟩ := hlow
    exact low_degree_cut_le_20 K htri v₀ hv₀ h2
  · push Not at hlow
    have hdeg : ∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card :=
      fun v => hlow v
    obtain ⟨f9, hf9⟩ := h1 K htri hdeg
    exact high_degree_cut_le_20 K hdeg f9 hf9

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2

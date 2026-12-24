import OMAReductions.R_mo_458525_R2
import Mathlib

/- Finite graph witnesses for mo-458525.R2.H3 via verified plane drawings,
   3-connectivity checkers, and an isomorphism-invariant 2-round arithmetic hash. -/

namespace OMA.Mo458525Hash

open OMA.S_mo_458525

def pop4 (n : ℕ) : ℕ :=
  match n % 16 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def pop12 (x : ℕ) : ℕ :=
  pop4 x + pop4 (x >>> 4) + pop4 (x >>> 8)

private lemma pop4_eq_sum (x : ℕ) :
    pop4 x = ∑ i : Fin 4, if x.testBit i.val then 1 else 0 := by
  have hmod : ∀ i : Fin 4, x.testBit i.val = (x % 16).testBit i.val := by
    intro i
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    rw [h16, Nat.testBit_mod_two_pow]
    simp [i.isLt]
  have hsum : (∑ i : Fin 4, if x.testBit i.val then 1 else 0) =
      ∑ i : Fin 4, if (x % 16).testBit i.val then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmod i]
  rw [hsum]
  have hlt : x % 16 < 16 := Nat.mod_lt x (by decide)
  unfold pop4
  generalize x % 16 = r at hlt ⊢
  interval_cases r <;> decide

lemma pop12_eq_sum {v : ℕ} (hv : v ≤ 12) (x : ℕ) (hhi : ∀ i, v ≤ i → x.testBit i = false) :
    pop12 x = ∑ i : Fin v, if x.testBit i.val then 1 else 0 := by
  have h12 : pop12 x = ∑ i : Fin 12, if x.testBit i.val then 1 else 0 := by
    unfold pop12
    rw [pop4_eq_sum, pop4_eq_sum, pop4_eq_sum]
    have h4 (k : ℕ) : (∑ i : Fin 4, if (x >>> k).testBit i.val then 1 else 0) =
        ∑ i ∈ Finset.range 4, if x.testBit (k + i) then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if (x >>> k).testBit i then 1 else 0) 4]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_shiftRight]
    rw [Fin.sum_univ_eq_sum_range (fun i => if x.testBit i then 1 else 0) 4,
      h4 4, h4 8, Fin.sum_univ_eq_sum_range (fun i => if x.testBit i then 1 else 0) 12]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
    omega
  rw [h12, Fin.sum_univ_eq_sum_range (fun i => if x.testBit i then 1 else 0) 12,
    Fin.sum_univ_eq_sum_range (fun i => if x.testBit i then 1 else 0) v]
  symm
  refine Finset.sum_subset (Finset.range_mono hv) ?_
  intro i _ hni
  have hge : v ≤ i := by
    simp only [Finset.mem_range, not_lt] at hni
    exact hni
  simp [hhi i hge]

section Semantic

variable {v : ℕ}

def gDeg (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (u : Fin v) : ℕ :=
  ∑ w : Fin v, if G.Adj u w then 1 else 0

def gH1 (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (u : Fin v) : ℕ :=
  gDeg G u * 2048 +
    ∑ w : Fin v, if G.Adj u w then
      gDeg G w * gDeg G w * gDeg G w + 7 * gDeg G w + 1
    else 0

def gH2 (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (u : Fin v) : ℕ :=
  gH1 G u * 1000003 +
    ∑ w : Fin v, if G.Adj u w then gH1 G w * gH1 G w else 0

def graphHash (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] : ℕ :=
  ∑ u : Fin v, gH2 G u * gH2 G u

private lemma gDeg_iso {G H : SimpleGraph (Fin v)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : Fin v) : gDeg H (e u) = gDeg G u := by
  unfold gDeg
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun w => ?_
  change (if G.Adj u w then 1 else 0) = if H.Adj (e u) (e w) then 1 else 0
  simp [e.map_rel_iff]

private lemma gH1_iso {G H : SimpleGraph (Fin v)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : Fin v) : gH1 H (e u) = gH1 G u := by
  unfold gH1
  rw [gDeg_iso e u]
  congr 1
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun w => ?_
  change (if G.Adj u w then gDeg G w * gDeg G w * gDeg G w + 7 * gDeg G w + 1 else 0) =
    if H.Adj (e u) (e w) then
      gDeg H (e w) * gDeg H (e w) * gDeg H (e w) + 7 * gDeg H (e w) + 1 else 0
  simp only [e.map_rel_iff, gDeg_iso e w]

private lemma gH2_iso {G H : SimpleGraph (Fin v)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : Fin v) : gH2 H (e u) = gH2 G u := by
  unfold gH2
  rw [gH1_iso e u]
  congr 1
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun w => ?_
  change (if G.Adj u w then gH1 G w * gH1 G w else 0) =
    if H.Adj (e u) (e w) then gH1 H (e w) * gH1 H (e w) else 0
  simp only [e.map_rel_iff, gH1_iso e w]

theorem graphHash_iso_invariant {G H : SimpleGraph (Fin v)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    graphHash G = graphHash H := by
  unfold graphHash
  refine Fintype.sum_equiv e.toEquiv _ _ fun u => ?_
  change gH2 G u * gH2 G u = gH2 H (e u) * gH2 H (e u)
  rw [gH2_iso e u]

end Semantic

section FastHash

def sumNeighbors (m : ℕ) (vals : List ℕ) (acc : ℕ) : ℕ :=
  match vals with
  | [] => acc
  | x :: xs =>
    if m == 0 then acc
    else sumNeighbors (m / 2) xs (if m % 2 == 1 then acc + x else acc)

private lemma sumNeighbors_eq_sum (m : ℕ) (vals : List ℕ) (acc : ℕ) :
    sumNeighbors m vals acc =
      acc + ∑ i : Fin vals.length, if m.testBit i.val then vals[i.val] else 0 := by
  induction vals generalizing m acc with
  | nil => simp [sumNeighbors]
  | cons x xs ih =>
    unfold sumNeighbors
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm' : (m == 0) = false := beq_false_of_ne hm
      rw [hm']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (m / 2)]
      conv_rhs => simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
        Nat.testBit_zero]
      have hdiv : ∀ i : Fin xs.length, (m / 2).testBit i.val = m.testBit (i.val + 1) := by
        intro i
        rw [← Nat.testBit_succ]
      have hsum : (∑ i : Fin xs.length, if (m / 2).testBit i.val = true then xs[i.val] else 0) =
          ∑ i : Fin xs.length, if m.testBit (i.val + 1) = true then xs[i.val] else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiv i]
      rw [hsum]
      by_cases hodd : m % 2 = 1
      · simp [hodd]; omega
      · have hne : (m % 2 == 1) = false := beq_false_of_ne hodd
        have hne' : decide (m % 2 = 1) = false := decide_eq_false hodd
        simp [hne, hne']

private lemma foldl_add_eq_sum (xs : List ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    xs.foldl (fun a x => a + f x) acc = acc + ∑ i : Fin xs.length, f xs[i.val] := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    conv_rhs => simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
    omega

def hashAdjList (adj : List ℕ) : ℕ :=
  let deg := adj.map pop12
  let f0 := deg.map fun d => d * d * d + 7 * d + 1
  let h1 := List.zipWith (fun m d => d * 2048 + sumNeighbors m f0 0) adj deg
  let f1 := h1.map fun x => x * x
  let h2 := List.zipWith (fun m x => x * 1000003 + sumNeighbors m f1 0) adj h1
  h2.foldl (fun acc x => acc + x * x) 0

theorem hashAdjList_eq_graphHash {v : ℕ} (hv : v ≤ 12) (adj : List ℕ)
    (hlen : adj.length = v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (hspec : ∀ u w : Fin v, (adj.getD u.val 0).testBit w.val = true ↔ G.Adj u w)
    (hbound : ∀ u : Fin v, ∀ i, v ≤ i → (adj.getD u.val 0).testBit i = false) :
    hashAdjList adj = graphHash G := by
  have hadj_get (u : Fin v) : adj[u.val]'(by omega) = adj.getD u.val 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hspec' (u w : Fin v) : (adj[u.val]'(by omega)).testBit w.val = true ↔ G.Adj u w := by
    rw [hadj_get u]; exact hspec u w
  have hbound' (u : Fin v) (i : ℕ) (hi : v ≤ i) : (adj[u.val]'(by omega)).testBit i = false := by
    rw [hadj_get u]; exact hbound u i hi
  set deg := adj.map pop12
  have hdeg_len : deg.length = v := by simp [deg, hlen]
  have hdeg_get (u : Fin v) : deg[u.val]'(by omega) = gDeg G u := by
    simp only [deg, List.getElem_map]
    rw [pop12_eq_sum hv _ (hbound' u)]
    unfold gDeg
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [hspec' u w]
  set f0 := deg.map fun d => d * d * d + 7 * d + 1
  have hf0_len : f0.length = v := by simp [f0, hdeg_len]
  have hf0_get (w : Fin v) : f0[w.val]'(by omega) =
      gDeg G w * gDeg G w * gDeg G w + 7 * gDeg G w + 1 := by
    simp only [f0, List.getElem_map, hdeg_get w]
  set h1 := List.zipWith (fun m d => d * 2048 + sumNeighbors m f0 0) adj deg
  have hh1_len : h1.length = v := by simp [h1, hlen, hdeg_len]
  have hh1_get (u : Fin v) : h1[u.val]'(by omega) = gH1 G u := by
    simp only [h1, List.getElem_zipWith, hdeg_get u]
    rw [sumNeighbors_eq_sum, zero_add]
    unfold gH1
    congr 1
    refine Finset.sum_equiv (finCongr hf0_len) (by simp) fun w _ => ?_
    change (if (adj[u.val]'(by omega)).testBit w.val = true then f0[w.val] else 0) =
      if G.Adj u (finCongr hf0_len w) then
        gDeg G (finCongr hf0_len w) * gDeg G (finCongr hf0_len w) * gDeg G (finCongr hf0_len w) +
          7 * gDeg G (finCongr hf0_len w) + 1 else 0
    have hw : (finCongr hf0_len w).val = w.val := rfl
    have hsp := hspec' u (finCongr hf0_len w)
    rw [hw] at hsp
    have hfg := hf0_get (finCongr hf0_len w)
    simp only [hw] at hfg
    by_cases hadj : G.Adj u (finCongr hf0_len w)
    · simp only [hadj, hsp.mpr hadj, ↓reduceIte, hfg]
    · have hf : (adj[u.val]'(by omega)).testBit w.val = false :=
        Bool.eq_false_iff.mpr fun ht => hadj (hsp.mp ht)
      simp only [hadj, hf, Bool.false_eq_true, ↓reduceIte]
  set f1 := h1.map fun x => x * x
  have hf1_len : f1.length = v := by simp [f1, hh1_len]
  have hf1_get (w : Fin v) : f1[w.val]'(by omega) = gH1 G w * gH1 G w := by
    simp only [f1, List.getElem_map, hh1_get w]
  set h2 := List.zipWith (fun m x => x * 1000003 + sumNeighbors m f1 0) adj h1
  have hh2_len : h2.length = v := by simp [h2, hlen, hh1_len]
  have hh2_get (u : Fin v) : h2[u.val]'(by omega) = gH2 G u := by
    simp only [h2, List.getElem_zipWith, hh1_get u]
    rw [sumNeighbors_eq_sum, zero_add]
    unfold gH2
    congr 1
    refine Finset.sum_equiv (finCongr hf1_len) (by simp) fun w _ => ?_
    change (if (adj[u.val]'(by omega)).testBit w.val = true then f1[w.val] else 0) =
      if G.Adj u (finCongr hf1_len w) then
        gH1 G (finCongr hf1_len w) * gH1 G (finCongr hf1_len w) else 0
    have hw : (finCongr hf1_len w).val = w.val := rfl
    have hsp := hspec' u (finCongr hf1_len w)
    rw [hw] at hsp
    have hfg := hf1_get (finCongr hf1_len w)
    simp only [hw] at hfg
    by_cases hadj : G.Adj u (finCongr hf1_len w)
    · simp only [hadj, hsp.mpr hadj, ↓reduceIte, hfg]
    · have hf : (adj[u.val]'(by omega)).testBit w.val = false :=
        Bool.eq_false_iff.mpr fun ht => hadj (hsp.mp ht)
      simp only [hadj, hf, Bool.false_eq_true, ↓reduceIte]
  unfold hashAdjList graphHash
  change h2.foldl (fun acc x => acc + x * x) 0 = _
  rw [foldl_add_eq_sum, zero_add]
  refine Finset.sum_equiv (finCongr hh2_len) (by simp) fun u _ => ?_
  have hu : (finCongr hh2_len u).val = u.val := rfl
  have h2g := hh2_get (finCongr hh2_len u)
  simp only [hu] at h2g
  change h2[u.val] * h2[u.val] = gH2 G (finCongr hh2_len u) * gH2 G (finCongr hh2_len u)
  rw [h2g]

end FastHash

section InjectionBuilder

def checkSortedBounds (lo hi : ℕ) (xs : List ℕ) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    let rec go (prev : ℕ) : List ℕ → Bool
      | [] => decide (prev ≤ hi)
      | y :: ys => decide (prev < y) && go y ys
    decide (lo ≤ x) && go x rest

private lemma checkSortedBounds_go (prev hi : ℕ) (ys : List ℕ)
    (h : checkSortedBounds.go hi prev ys = true) :
    (prev ≤ hi) ∧ (∀ y ∈ ys, prev < y ∧ y ≤ hi) ∧ ys.Pairwise (· < ·) := by
  induction ys generalizing prev with
  | nil =>
    simp only [checkSortedBounds.go, decide_eq_true_eq] at h
    exact ⟨h, by simp, List.Pairwise.nil⟩
  | cons y ys ih =>
    simp only [checkSortedBounds.go, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpy, hrest⟩ := h
    obtain ⟨hyhi, hmem, hpw⟩ := ih y hrest
    refine ⟨le_trans (le_of_lt hpy) hyhi, ?_, List.pairwise_cons.mpr ⟨fun z hz => (hmem z hz).1, hpw⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨hpy, hyhi⟩
    · exact ⟨lt_trans hpy (hmem z hz').1, (hmem z hz').2⟩

lemma checkSortedBounds_spec (lo hi : ℕ) (xs : List ℕ)
    (h : checkSortedBounds lo hi xs = true) :
    (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) ∧ xs.Pairwise (· < ·) := by
  cases xs with
  | nil => simp [checkSortedBounds] at h
  | cons x rest =>
    simp only [checkSortedBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlox, hgo⟩ := h
    obtain ⟨hxhi, hmem, hpw⟩ := checkSortedBounds_go x hi rest hgo
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun z hz => (hmem z hz).1, hpw⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨hlox, hxhi⟩
    · exact ⟨le_trans hlox (le_of_lt (hmem z hz').1), (hmem z hz').2⟩

theorem pairwise_flatten_of_bounds {α : Type} (toHash : α → ℕ)
    (chunks : List (List α)) (bounds : List (ℕ × ℕ))
    (hlen : chunks.length = bounds.length)
    (hchunk : ∀ i : Fin chunks.length,
      let b := bounds[i.val]'(by omega)
      checkSortedBounds b.1 b.2 ((chunks[i.val]).map toHash) = true)
    (hsep : ∀ i : ℕ, (hi : i + 1 < bounds.length) →
      (bounds[i]'(by omega)).2 < (bounds[i + 1]'hi).1) :
    (chunks.flatten.map toHash).Pairwise (· < ·) := by
  induction chunks generalizing bounds with
  | nil => simp
  | cons c cs ih =>
    cases bounds with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.flatten_cons, List.map_append, List.pairwise_append]
      have hc0 := checkSortedBounds_spec b.1 b.2 (c.map toHash) (hchunk ⟨0, by simp⟩)
      have hcs : (cs.flatten.map toHash).Pairwise (· < ·) := by
        apply ih bs hlen
        · intro i
          exact hchunk ⟨i.val + 1, by simp [i.isLt]⟩
        · intro i hi
          exact hsep (i + 1) (by simp [hi])
      refine ⟨hc0.2, hcs, ?_⟩
      intro x hx y hy
      have hxle : x ≤ b.2 := (hc0.1 x hx).2
      rw [List.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [List.mem_flatten] at ha
      obtain ⟨c', hc', hac'⟩ := ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc'
      have hci := checkSortedBounds_spec (bs[idx]'(by omega)).1 (bs[idx]'(by omega)).2
        ((cs[idx]'hidx).map toHash) (hchunk ⟨idx + 1, by simp [hidx]⟩)
      have hylo : (bs[idx]'(by omega)).1 ≤ toHash a :=
        (hci.1 (toHash a) (List.mem_map.mpr ⟨a, hac', rfl⟩)).1
      have hstep : ∀ j : ℕ, (hj : j < bs.length) → b.2 < (bs[j]'hj).1 := by
        intro j
        induction j with
        | zero =>
          intro hj
          simpa using hsep 0 (by simp [hj])
        | succ j ihj =>
          intro hj
          have hprev := ihj (by omega)
          have hbj := checkSortedBounds_spec (bs[j]'(by omega)).1 (bs[j]'(by omega)).2
            ((cs[j]'(by omega)).map toHash) (hchunk ⟨j + 1, by simp; omega⟩)
          have hne : (cs[j]'(by omega)).map toHash ≠ [] := by
            intro hem
            have hchk := hchunk ⟨j + 1, by simp; omega⟩
            simp [hem, checkSortedBounds] at hchk
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
          have hle12 : (bs[j]'(by omega)).1 ≤ (bs[j]'(by omega)).2 :=
            le_trans (hbj.1 z hz).1 (hbj.1 z hz).2
          have hnext : (bs[j]'(by omega)).2 < (bs[j + 1]'hj).1 := by
            have hs := hsep (j + 1) (by simp [hj])
            simpa only [List.getElem_cons_succ] using hs
          exact lt_of_lt_of_le hprev (le_trans hle12 (le_of_lt hnext))
      exact lt_of_le_of_lt hxle (lt_of_lt_of_le (hstep idx (by omega)) hylo)

def checkAllAndSorted {α : Type} (ok : α → Bool) (toHash : α → ℕ)
    (lo hi : ℕ) (xs : List α) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    let rec go (prev : ℕ) : List α → Bool
      | [] => decide (prev ≤ hi)
      | y :: ys =>
        if ok y then
          let hy := toHash y
          decide (prev < hy) && go hy ys
        else false
    if ok x then
      let hx := toHash x
      decide (lo ≤ hx) && go hx rest
    else false

private lemma checkAllAndSorted_go {α : Type} (ok : α → Bool) (toHash : α → ℕ)
    (prev hi : ℕ) (ys : List α)
    (h : checkAllAndSorted.go ok toHash hi prev ys = true) :
    (∀ y ∈ ys, ok y = true) ∧ checkSortedBounds.go hi prev (ys.map toHash) = true := by
  induction ys generalizing prev with
  | nil =>
    simp only [checkAllAndSorted.go] at h
    exact ⟨by simp, h⟩
  | cons y ys ih =>
    simp only [checkAllAndSorted.go] at h
    cases hok : ok y with
    | false => simp [hok] at h
    | true =>
      simp only [hok, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlt, hrest⟩ := h
      obtain ⟨hall, hsb⟩ := ih (toHash y) hrest
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hok
        · exact hall z hz'
      · simp only [List.map_cons, checkSortedBounds.go, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt, hsb⟩

lemma checkAllAndSorted_spec {α : Type} (ok : α → Bool) (toHash : α → ℕ)
    (lo hi : ℕ) (xs : List α)
    (h : checkAllAndSorted ok toHash lo hi xs = true) :
    (∀ x ∈ xs, ok x = true) ∧ checkSortedBounds lo hi (xs.map toHash) = true := by
  cases xs with
  | nil => simp [checkAllAndSorted] at h
  | cons x rest =>
    simp only [checkAllAndSorted] at h
    cases hok : ok x with
    | false => simp [hok] at h
    | true =>
      simp only [hok, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlo, hgo⟩ := h
      obtain ⟨hall, hsb⟩ := checkAllAndSorted_go ok toHash (toHash x) hi rest hgo
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hok
        · exact hall z hz'
      · simp only [List.map_cons, checkSortedBounds, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlo, hsb⟩

def checkBoundsSep : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.2 < b.1) && checkBoundsSep (b :: rest)

lemma checkBoundsSep_spec (bounds : List (ℕ × ℕ)) (h : checkBoundsSep bounds = true) :
    ∀ i : ℕ, (hi : i + 1 < bounds.length) →
      (bounds[i]'(by omega)).2 < (bounds[i + 1]'hi).1 := by
  induction bounds with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => intro i hi; simp at hi
    | cons b bs =>
      simp only [checkBoundsSep, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi
      cases i with
      | zero => exact h.1
      | succ j =>
        have h' := ih h.2 j (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h'

theorem hasGraphInjection_of_chunks {α : Type} {v k : ℕ} {edgeTest : ℕ → Prop}
    (chunks : List (List α)) (bounds : List (ℕ × ℕ))
    (toGraph : α → SimpleGraph (Fin v))
    [∀ x, DecidableRel (toGraph x).Adj]
    (toHash : α → ℕ)
    (hlen_c : chunks.length = bounds.length)
    (hlen_k : (chunks.map List.length).sum = k)
    (hgood : ∀ i : Fin chunks.length, ∀ x ∈ chunks[i.val],
      ThreeConnected (toGraph x) ∧ HasPlaneDrawing (toGraph x) ∧ edgeTest (toGraph x).edgeSet.ncard)
    (hhash : ∀ x ∈ chunks.flatten, toHash x = graphHash (toGraph x))
    (hchunk : ∀ i : Fin chunks.length,
      let b := bounds[i.val]'(by omega)
      checkSortedBounds b.1 b.2 ((chunks[i.val]).map toHash) = true)
    (hsep : ∀ i : ℕ, (hi : i + 1 < bounds.length) →
      (bounds[i]'(by omega)).2 < (bounds[i + 1]'hi).1) :
    HasGraphInjection (Fin k) v edgeTest := by
  let xs := chunks.flatten
  have hxs_len : xs.length = k := by
    simpa [xs, List.length_flatten] using hlen_k
  have hpw : (xs.map toHash).Pairwise (· < ·) :=
    pairwise_flatten_of_bounds toHash chunks bounds hlen_c hchunk hsep
  refine ⟨fun i => toGraph (xs[i.val]'(by omega)), ?_, ?_⟩
  · intro i
    have hmem : xs[i.val]'(by omega) ∈ chunks.flatten := List.getElem_mem _
    rw [List.mem_flatten] at hmem
    obtain ⟨c, hc, hxc⟩ := hmem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    exact hgood ⟨idx, hidx⟩ _ hxc
  · intro i j ⟨iso⟩
    have heq := graphHash_iso_invariant iso
    rw [← hhash _ (List.getElem_mem _), ← hhash _ (List.getElem_mem _)] at heq
    have hne : ∀ a b : Fin k, a.val < b.val →
        toHash (xs[a.val]'(by omega)) < toHash (xs[b.val]'(by omega)) := by
      intro a b hab
      have h1 := List.pairwise_iff_getElem.mp hpw a.val b.val
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) hab
      simpa only [List.getElem_map] using h1
    by_contra hne_ij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
    · exact (hne i j hlt).ne heq
    · exact (hne j i hgt).ne heq.symm

theorem hasGraphInjection_of_checked_chunks {α : Type} {v k : ℕ} {edgeTest : ℕ → Prop}
    (items : List (List α × ℕ × ℕ))
    (toGraph : α → SimpleGraph (Fin v))
    [∀ x, DecidableRel (toGraph x).Adj]
    (ok : α → Bool)
    (toHash : α → ℕ)
    (hlen_k : (items.map fun c => c.1.length).sum = k)
    (hsep : checkBoundsSep (items.map Prod.snd) = true)
    (hok : ∀ x, ok x = true →
      ThreeConnected (toGraph x) ∧ HasPlaneDrawing (toGraph x) ∧ edgeTest (toGraph x).edgeSet.ncard)
    (hhash : ∀ x, ok x = true → toHash x = graphHash (toGraph x))
    (hitems : ∀ c ∈ items, checkAllAndSorted ok toHash c.2.1 c.2.2 c.1 = true) :
    HasGraphInjection (Fin k) v edgeTest := by
  have hmap_len : ((items.map Prod.fst).map List.length).sum = k := by
    rw [List.map_map]
    exact hlen_k
  refine hasGraphInjection_of_chunks (items.map Prod.fst) (items.map Prod.snd) toGraph toHash
    (by simp) hmap_len ?_ ?_ ?_ (checkBoundsSep_spec _ hsep)
  · intro i x hx
    have hci : items[i.val]'(by have := i.isLt; simp at this; exact this) ∈ items :=
      List.getElem_mem _
    have hsp := checkAllAndSorted_spec ok toHash _ _ _ (hitems _ hci)
    simp only [List.getElem_map] at hx
    exact hok x (hsp.1 x hx)
  · intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    rw [List.mem_map] at hc
    obtain ⟨it, hit, rfl⟩ := hc
    have hsp := checkAllAndSorted_spec ok toHash _ _ _ (hitems it hit)
    exact hhash x (hsp.1 x hxc)
  · intro i
    have hi : i.val < items.length := by have := i.isLt; simp at this; exact this
    have hsp := checkAllAndSorted_spec ok toHash _ _ _ (hitems (items[i.val]'hi) (List.getElem_mem _))
    simpa only [List.getElem_map] using hsp.2

def checkOptSorted {α : Type} (eval : α → Option ℕ) (lo hi : ℕ) (xs : List α) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    let rec go (prev : ℕ) : List α → Bool
      | [] => decide (prev ≤ hi)
      | y :: ys =>
        match eval y with
        | none => false
        | some hy => decide (prev < hy) && go hy ys
    match eval x with
    | none => false
    | some hx => decide (lo ≤ hx) && go hx rest

private lemma checkOptSorted_go {α : Type} (eval : α → Option ℕ) (toHash : α → ℕ)
    (heval : ∀ a h, eval a = some h → h = toHash a)
    (prev hi : ℕ) (ys : List α)
    (h : checkOptSorted.go eval hi prev ys = true) :
    (∀ y ∈ ys, (eval y).isSome = true) ∧ checkSortedBounds.go hi prev (ys.map toHash) = true := by
  induction ys generalizing prev with
  | nil =>
    simp only [checkOptSorted.go] at h
    exact ⟨by simp, h⟩
  | cons y ys ih =>
    simp only [checkOptSorted.go] at h
    cases hy : eval y with
    | none => simp [hy] at h
    | some hval =>
      simp only [hy, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlt, hrest⟩ := h
      obtain ⟨hall, hsb⟩ := ih hval hrest
      have hveq : hval = toHash y := heval y hval hy
      subst hveq
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · simp [hy]
        · exact hall z hz'
      · simp only [List.map_cons, checkSortedBounds.go, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt, hsb⟩

lemma checkOptSorted_spec {α : Type} (eval : α → Option ℕ) (toHash : α → ℕ)
    (heval : ∀ a h, eval a = some h → h = toHash a)
    (lo hi : ℕ) (xs : List α)
    (h : checkOptSorted eval lo hi xs = true) :
    (∀ x ∈ xs, (eval x).isSome = true) ∧ checkSortedBounds lo hi (xs.map toHash) = true := by
  cases xs with
  | nil => simp [checkOptSorted] at h
  | cons x rest =>
    simp only [checkOptSorted] at h
    cases hx : eval x with
    | none => simp [hx] at h
    | some hval =>
      simp only [hx, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlo, hgo⟩ := h
      obtain ⟨hall, hsb⟩ := checkOptSorted_go eval toHash heval hval hi rest hgo
      have hveq : hval = toHash x := heval x hval hx
      subst hveq
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · simp [hx]
        · exact hall z hz'
      · simp only [List.map_cons, checkSortedBounds, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlo, hsb⟩

theorem hasGraphInjection_of_opt_chunks {α : Type} {v k : ℕ} {edgeTest : ℕ → Prop}
    (items : List (List α × ℕ × ℕ))
    (toGraph : α → SimpleGraph (Fin v))
    [∀ x, DecidableRel (toGraph x).Adj]
    (eval : α → Option ℕ)
    (hlen_k : (items.map fun c => c.1.length).sum = k)
    (hsep : checkBoundsSep (items.map Prod.snd) = true)
    (hsound : ∀ x h, eval x = some h →
      ThreeConnected (toGraph x) ∧ HasPlaneDrawing (toGraph x) ∧
        edgeTest (toGraph x).edgeSet.ncard ∧ h = graphHash (toGraph x))
    (hitems : ∀ c ∈ items, checkOptSorted eval c.2.1 c.2.2 c.1 = true) :
    HasGraphInjection (Fin k) v edgeTest := by
  have hmap_len : ((items.map Prod.fst).map List.length).sum = k := by
    rw [List.map_map]
    exact hlen_k
  have heval_eq : ∀ x h, eval x = some h → h = graphHash (toGraph x) :=
    fun x h hx => (hsound x h hx).2.2.2
  refine hasGraphInjection_of_chunks (items.map Prod.fst) (items.map Prod.snd) toGraph
    (fun x => graphHash (toGraph x)) (by simp) hmap_len ?_ (fun _ _ => rfl) ?_
    (checkBoundsSep_spec _ hsep)
  · intro i x hx
    have hi : i.val < items.length := by have := i.isLt; simp at this; exact this
    have hsp := checkOptSorted_spec eval (fun a => graphHash (toGraph a)) heval_eq _ _ _
      (hitems (items[i.val]'hi) (List.getElem_mem _))
    simp only [List.getElem_map] at hx
    obtain ⟨hval, hval_eq⟩ := Option.isSome_iff_exists.mp (hsp.1 x hx)
    have hs := hsound x hval hval_eq
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · intro i
    have hi : i.val < items.length := by have := i.isLt; simp at this; exact this
    have hsp := checkOptSorted_spec eval (fun a => graphHash (toGraph a)) heval_eq _ _ _
      (hitems (items[i.val]'hi) (List.getElem_mem _))
    simpa only [List.getElem_map] using hsp.2

end InjectionBuilder

end OMA.Mo458525Hash


namespace OMA.Mo458525Para

open OMA.S_mo_458525

/-!
# Parabolic plane graphs: bit-packing, geometry, 3-connectivity, and edge count

For `N ≥ 3`, we represent a plane graph on `N + 1` vertices:
- rim vertices `0, ..., N - 1` placed on the parabola `y = x^2`, forming an `N`-cycle,
- apex vertex `N` placed at `(0, -(N + 1)^2)`,
- a subset of spokes `(k, N)` encoded in the low `N` bits of `packed`,
- a subset of rim chords `(i, j)` (with `i + 2 ≤ j < N` and `¬ (i = 0 ∧ j = N - 1)`)
  encoded in the upper bits `packed / 2^N`.
-/

section BitPacking

def chordPairs (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i =>
    ((List.range N).filter fun j =>
      Nat.ble (i + 2) j && !(i == 0 && j == N - 1)).map fun j => (i, j)

def unpackSpokes (N packed : ℕ) : ℕ := packed % (2 ^ N)

def unpackChords (N packed : ℕ) : ℕ := packed / (2 ^ N)

def chosenChords (N chords : ℕ) : List (ℕ × ℕ) :=
  (chordPairs N).zipIdx.filterMap fun p => if chords.testBit p.2 then some p.1 else none

def paraAdjList (N packed : ℕ) : List ℕ :=
  let spokes := unpackSpokes N packed
  let chords := chosenChords N (unpackChords N packed)
  (List.range (N + 1)).map fun u =>
    if u == N then spokes
    else
      let m0 := (1 <<< ((u + 1) % N)) ||| (1 <<< ((u + N - 1) % N))
      let m1 := if spokes.testBit u then m0 ||| (1 <<< N) else m0
      chords.foldl (fun acc p =>
        if p.1 == u then acc ||| (1 <<< p.2)
        else if p.2 == u then acc ||| (1 <<< p.1)
        else acc) m1

def isCycleEdge (N u w : ℕ) : Bool :=
  decide (u < N ∧ w < N ∧ u ≠ w ∧ (w = (u + 1) % N ∨ u = (w + 1) % N))

def isSpokeEdge (N packed u w : ℕ) : Bool :=
  let spokes := unpackSpokes N packed
  (decide (u < N ∧ w = N) && spokes.testBit u) ||
  (decide (w < N ∧ u = N) && spokes.testBit w)

def isChordEdge (N packed u w : ℕ) : Bool :=
  let chords := chosenChords N (unpackChords N packed)
  chords.any fun p => (p.1 == u && p.2 == w) || (p.1 == w && p.2 == u)

def paraAdjBool (N packed u w : ℕ) : Bool :=
  isCycleEdge N u w || isSpokeEdge N packed u w || isChordEdge N packed u w

private lemma mem_chordPairs_iff (N : ℕ) (p : ℕ × ℕ) :
    p ∈ chordPairs N ↔
      p.1 < N ∧ p.2 < N ∧ p.1 + 2 ≤ p.2 ∧ ¬ (p.1 = 0 ∧ p.2 = N - 1) := by
  unfold chordPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Nat.ble_eq, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij, hnot⟩, rfl⟩
    refine ⟨hi, hj, hij, ?_⟩
    rintro ⟨rfl, rfl⟩
    rcases hnot with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  · rintro ⟨h1, h2, h12, hnot⟩
    refine ⟨p.1, h1, p.2, ⟨h2, h12, ?_⟩, rfl⟩
    by_cases hp1 : p.1 = 0
    · exact Or.inr fun h => hnot ⟨hp1, h⟩
    · exact Or.inl hp1

private lemma zipIdx_filterMap_mem {α : Type} (c : ℕ) (xs : List α) (k : ℕ) (x : α)
    (hx : x ∈ (xs.zipIdx k).filterMap fun p => if c.testBit p.2 then some p.1 else none) :
    x ∈ xs := by
  induction xs generalizing k with
  | nil => simp [List.zipIdx] at hx
  | cons a tl ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons] at hx
    split_ifs at hx with h
    · simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (ih (k + 1) hx')
    · exact List.mem_cons_of_mem a (ih (k + 1) hx)

private lemma zipIdx_filterMap_nodup {α : Type} (c : ℕ) (xs : List α) (k : ℕ) (hnd : xs.Nodup) :
    ((xs.zipIdx k).filterMap fun p => if c.testBit p.2 then some p.1 else none).Nodup := by
  induction xs generalizing k with
  | nil => simp [List.zipIdx]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.zipIdx_cons, List.filterMap_cons]
    split_ifs with h
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (zipIdx_filterMap_mem c tl (k + 1) a hm), ih (k + 1) hnd.2⟩
    · exact ih (k + 1) hnd.2

private lemma nodup_chordPairs (N : ℕ) : (chordPairs N).Nodup := by
  unfold chordPairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    refine ((List.nodup_range (n := N)).filter _).map ?_
    intro j1 j2 h
    exact (Prod.mk.inj h).2
  · refine (List.nodup_range (n := N)).imp_of_mem ?_
    intro i1 i2 _ _ hne p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨j1, _, rfl⟩
    rcases hp2 with ⟨j2, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private lemma mem_chosenChords_prop {N chords : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ chosenChords N chords) :
    p.1 < N ∧ p.2 < N ∧ p.1 + 2 ≤ p.2 ∧ ¬ (p.1 = 0 ∧ p.2 = N - 1) :=
  (mem_chordPairs_iff N p).mp (zipIdx_filterMap_mem chords (chordPairs N) 0 p hp)

private lemma nodup_chosenChords (N chords : ℕ) : (chosenChords N chords).Nodup :=
  zipIdx_filterMap_nodup chords (chordPairs N) 0 (nodup_chordPairs N)

private lemma paraAdjBool_symm (N packed u w : ℕ) :
    paraAdjBool N packed u w = paraAdjBool N packed w u := by
  unfold paraAdjBool isCycleEdge isSpokeEdge isChordEdge
  congr 1
  · congr 1
    · simp only [decide_eq_decide]
      constructor <;> rintro ⟨h1, h2, h3, h4 | h4⟩
      · exact ⟨h2, h1, h3.symm, Or.inr h4⟩
      · exact ⟨h2, h1, h3.symm, Or.inl h4⟩
      · exact ⟨h2, h1, h3.symm, Or.inr h4⟩
      · exact ⟨h2, h1, h3.symm, Or.inl h4⟩
    · exact Bool.or_comm _ _
  · dsimp only
    congr 1
    funext p
    exact Bool.or_comm _ _

private lemma paraAdjBool_irrefl (N packed u : ℕ) :
    paraAdjBool N packed u u = false := by
  unfold paraAdjBool isCycleEdge isSpokeEdge isChordEdge
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
    List.any_eq_false, Bool.not_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · omega
  · left; omega
  · left; omega
  · intro p hp
    have hlt := (mem_chosenChords_prop hp).2.2.1
    simp only [beq_eq_false_iff_ne]
    constructor <;> by_cases h : p.1 = u
    · right; omega
    · left; exact h
    · right; omega
    · left; exact h

def paraGraph (N packed : ℕ) : SimpleGraph (Fin (N + 1)) where
  Adj u w := paraAdjBool N packed u.val w.val = true
  symm := ⟨fun u w h => by rw [paraAdjBool_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [paraAdjBool_irrefl] at h; exact Bool.false_ne_true h⟩

instance (N packed : ℕ) : DecidableRel (paraGraph N packed).Adj :=
  fun u w => inferInstanceAs (Decidable (paraAdjBool N packed u.val w.val = true))

private lemma testBit_one_shiftLeft (k i : ℕ) :
    (1 <<< k).testBit i = decide (i = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp only [eq_comm]

private lemma testBit_one_shiftLeft_sub_one (k i : ℕ) :
    ((1 <<< k) - 1).testBit i = decide (i < k) := by
  rw [Nat.shiftLeft_eq, one_mul]
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [Nat.pow_succ]
      omega
    rw [heq]
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv, ih j]
      simp only [decide_eq_decide]
      omega

private lemma foldl_chords_testBit (u w : ℕ) (cs : List (ℕ × ℕ)) (init : ℕ)
    (hne : ∀ p ∈ cs, p.1 ≠ p.2) :
    (cs.foldl (fun acc p =>
      if p.1 == u then acc ||| (1 <<< p.2)
      else if p.2 == u then acc ||| (1 <<< p.1)
      else acc) init).testBit w =
    (init.testBit w || cs.any fun p => (p.1 == u && p.2 == w) || (p.1 == w && p.2 == u)) := by
  induction cs generalizing init with
  | nil => simp
  | cons p tl ih =>
    have hpne : p.1 ≠ p.2 := hne p List.mem_cons_self
    have htl : ∀ q ∈ tl, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, List.any_cons]
    rw [ih _ htl]
    by_cases h1 : p.1 = u
    · have h2 : p.2 ≠ u := fun h => hpne (h1.trans h.symm)
      have hb1 : (p.1 == u) = true := beq_iff_eq.mpr h1
      have hb2 : (p.2 == u) = false := beq_eq_false_iff_ne.mpr h2
      rw [if_pos hb1, Nat.testBit_or, testBit_one_shiftLeft, hb1, hb2]
      simp only [Bool.true_and, Bool.and_false, Bool.or_false, Bool.or_assoc]
      congr 2
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, beq_iff_eq, eq_comm]
    · have hb1 : (p.1 == u) = false := beq_eq_false_iff_ne.mpr h1
      rw [if_neg (by simp [hb1])]
      by_cases h2 : p.2 = u
      · have hb2 : (p.2 == u) = true := beq_iff_eq.mpr h2
        rw [if_pos hb2, Nat.testBit_or, testBit_one_shiftLeft, hb1, hb2]
        simp only [Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_assoc]
        congr 2
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, beq_iff_eq, eq_comm]
      · have hb2 : (p.2 == u) = false := beq_eq_false_iff_ne.mpr h2
        rw [if_neg (by simp [hb2]), hb1, hb2]
        simp

private lemma getD_map_range {α : Type} (v : ℕ) (f : ℕ → α) (u : ℕ) (d : α) (hu : u < v) :
    ((List.range v).map f).getD u d = f u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  rfl

private lemma cycle_pred_iff (N u w : ℕ) (hN : 3 ≤ N) (hu : u < N) (hw : w < N) :
    w = (u + N - 1) % N ↔ u = (w + 1) % N := by
  by_cases hu0 : u = 0
  · subst hu0
    have h1 : (0 + N - 1) % N = N - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    by_cases hw1 : w + 1 < N
    · rw [Nat.mod_eq_of_lt hw1]
      omega
    · have hwN : w = N - 1 := by omega
      subst hwN
      have h2 : (N - 1 + 1) % N = 0 := by
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self]
      simp [h2]
  · have h1 : (u + N - 1) % N = u - 1 := by
      have : u + N - 1 = (u - 1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases hw1 : w + 1 < N
    · rw [Nat.mod_eq_of_lt hw1]
      omega
    · have hwN : w = N - 1 := by omega
      subst hwN
      have h2 : (N - 1 + 1) % N = 0 := by
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self]
      rw [h2]
      omega

theorem paraAdjList_spec (N packed : ℕ) (hN : 3 ≤ N) (u w : Fin (N + 1)) :
    ((paraAdjList N packed).getD u.val 0).testBit w.val = true ↔ (paraGraph N packed).Adj u w := by
  unfold paraAdjList
  dsimp only
  rw [getD_map_range (N + 1) _ u.val 0 u.isLt]
  show _ ↔ paraAdjBool N packed u.val w.val = true
  by_cases huN : u.val = N
  · simp only [huN, beq_self_eq_true, ↓reduceIte]
    by_cases hwN : w.val = N
    · rw [hwN, paraAdjBool_irrefl]
      simp [unpackSpokes, Nat.testBit_mod_two_pow]
    · unfold paraAdjBool isCycleEdge isSpokeEdge isChordEdge
      have hwlt : w.val < N := by omega
      have hnc : ((chosenChords N (unpackChords N packed)).any fun p =>
          (p.1 == N && p.2 == w.val) || (p.1 == w.val && p.2 == N)) = false := by
        rw [List.any_eq_false]
        intro p hp
        have hp1 := (mem_chosenChords_prop hp).1
        have hp2 := (mem_chosenChords_prop hp).2.1
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne]
        exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
      simp [hwlt, hnc]
  · unfold paraAdjBool isCycleEdge isSpokeEdge isChordEdge
    have hult : u.val < N := by omega
    have hune : (u.val == N) = false := beq_eq_false_iff_ne.mpr huN
    rw [if_neg (by simp [hune])]
    have hne_ch : ∀ p ∈ chosenChords N (unpackChords N packed), p.1 ≠ p.2 := fun p hp => by
      have := (mem_chosenChords_prop hp).2.2.1
      omega
    rw [foldl_chords_testBit u.val w.val _ _ hne_ch]
    by_cases hwN : w.val = N
    · have h1 : (1 <<< ((u.val + 1) % N)).testBit N = false := by
        rw [testBit_one_shiftLeft]
        have : (u.val + 1) % N < N := Nat.mod_lt _ (by omega)
        simp [show N ≠ (u.val + 1) % N by omega]
      have h2 : (1 <<< ((u.val + N - 1) % N)).testBit N = false := by
        rw [testBit_one_shiftLeft]
        have : (u.val + N - 1) % N < N := Nat.mod_lt _ (by omega)
        simp [show N ≠ (u.val + N - 1) % N by omega]
      have h3 : (1 <<< N).testBit N = true := by
        rw [testBit_one_shiftLeft]
        simp
      have hnc : ((chosenChords N (unpackChords N packed)).any fun p =>
          (p.1 == u.val && p.2 == N) || (p.1 == N && p.2 == u.val)) = false := by
        rw [List.any_eq_false]
        intro p hp
        have hp1 := (mem_chosenChords_prop hp).1
        have hp2 := (mem_chosenChords_prop hp).2.1
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne]
        exact ⟨Or.inr (by omega), Or.inl (by omega)⟩
      rw [hwN, hnc]
      by_cases hs : (unpackSpokes N packed).testBit u.val = true
      · simp [hs, hult, Nat.testBit_or, h1, h2, h3]
      · have hsf : (unpackSpokes N packed).testBit u.val = false := Bool.eq_false_iff.mpr hs
        simp [hsf, hult, Nat.testBit_or, h1, h2]
    · have hwlt : w.val < N := by omega
      have hNbit : (1 <<< N).testBit w.val = false := by
        rw [testBit_one_shiftLeft]
        simp [show w.val ≠ N by omega]
      have hm1 : (if (unpackSpokes N packed).testBit u.val = true then
          ((1 <<< ((u.val + 1) % N)) ||| (1 <<< ((u.val + N - 1) % N))) ||| (1 <<< N)
          else (1 <<< ((u.val + 1) % N)) ||| (1 <<< ((u.val + N - 1) % N))).testBit w.val =
          (decide (w.val = (u.val + 1) % N) || decide (w.val = (u.val + N - 1) % N)) := by
        split_ifs <;> simp only [Nat.testBit_or, testBit_one_shiftLeft, hNbit, Bool.or_false]
      rw [hm1]
      have hcyc : (decide (w.val = (u.val + 1) % N) || decide (w.val = (u.val + N - 1) % N)) =
          decide (u.val < N ∧ w.val < N ∧ u.val ≠ w.val ∧
            (w.val = (u.val + 1) % N ∨ u.val = (w.val + 1) % N)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rw [cycle_pred_iff N u.val w.val hN hult hwlt]
        constructor
        · intro h
          refine ⟨hult, hwlt, ?_, h⟩
          intro heq
          rw [heq] at h
          rcases h with h | h
          · by_cases hw1 : w.val + 1 < N
            · rw [Nat.mod_eq_of_lt hw1] at h; omega
            · have hwN' : w.val = N - 1 := by omega
              rw [hwN'] at h
              have : (N - 1 + 1) % N = 0 := by
                have : N - 1 + 1 = N := by omega
                rw [this, Nat.mod_self]
              rw [this] at h; omega
          · by_cases hw1 : w.val + 1 < N
            · rw [Nat.mod_eq_of_lt hw1] at h; omega
            · have hwN' : w.val = N - 1 := by omega
              rw [hwN'] at h
              have : (N - 1 + 1) % N = 0 := by
                have : N - 1 + 1 = N := by omega
                rw [this, Nat.mod_self]
              rw [this] at h; omega
        · rintro ⟨_, _, _, h⟩
          exact h
      rw [hcyc]
      have hsp1 : decide (u.val < N ∧ w.val = N) = false := by simp [hwN]
      have hsp2 : decide (w.val < N ∧ u.val = N) = false := by simp [huN]
      simp [hsp1, hsp2]

theorem paraAdjList_bound (N packed : ℕ) (hN : 3 ≤ N) (u : Fin (N + 1)) (i : ℕ) (hi : N + 1 ≤ i) :
    ((paraAdjList N packed).getD u.val 0).testBit i = false := by
  unfold paraAdjList
  dsimp only
  rw [getD_map_range (N + 1) _ u.val 0 u.isLt]
  by_cases huN : u.val = N
  · simp only [huN, beq_self_eq_true, ↓reduceIte, unpackSpokes, Nat.testBit_mod_two_pow]
    have : decide (i < N) = false := by simp; omega
    simp [this]
  · have hune : (u.val == N) = false := beq_eq_false_iff_ne.mpr huN
    rw [if_neg (by simp [hune])]
    have hne_ch : ∀ p ∈ chosenChords N (unpackChords N packed), p.1 ≠ p.2 := fun p hp => by
      have := (mem_chosenChords_prop hp).2.2.1
      omega
    rw [foldl_chords_testBit u.val i _ _ hne_ch]
    have h1 : (1 <<< ((u.val + 1) % N)).testBit i = false := by
      rw [testBit_one_shiftLeft]
      have : (u.val + 1) % N < N := Nat.mod_lt _ (by omega)
      simp [show i ≠ (u.val + 1) % N by omega]
    have h2 : (1 <<< ((u.val + N - 1) % N)).testBit i = false := by
      rw [testBit_one_shiftLeft]
      have : (u.val + N - 1) % N < N := Nat.mod_lt _ (by omega)
      simp [show i ≠ (u.val + N - 1) % N by omega]
    have h3 : (1 <<< N).testBit i = false := by
      rw [testBit_one_shiftLeft]
      simp [show i ≠ N by omega]
    have h4 : ((chosenChords N (unpackChords N packed)).any fun p =>
        (p.1 == u.val && p.2 == i) || (p.1 == i && p.2 == u.val)) = false := by
      rw [List.any_eq_false]
      intro p hp
      have hp1 := (mem_chosenChords_prop hp).1
      have hp2 := (mem_chosenChords_prop hp).2.1
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      exact ⟨Or.inr (by omega), Or.inl (by omega)⟩
    rw [h4]
    split_ifs <;> simp [Nat.testBit_or, h1, h2, h3]

end BitPacking

section Planarity

def chordsCross (p q : ℕ × ℕ) : Bool :=
  (Nat.blt p.1 q.1 && Nat.blt q.1 p.2 && Nat.blt p.2 q.2) ||
  (Nat.blt q.1 p.1 && Nat.blt p.1 q.2 && Nat.blt q.2 p.2)

def noCrossing : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps => ps.all (fun q => !(chordsCross p q)) && noCrossing ps

def paraChordsOK (N packed : ℕ) : Bool :=
  noCrossing (chosenChords N (unpackChords N packed))

private lemma chordsCross_iff (p q : ℕ × ℕ) :
    chordsCross p q = true ↔
      (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2) := by
  unfold chordsCross
  simp [Nat.blt_eq, Bool.or_eq_true, Bool.and_eq_true, and_assoc]

private lemma chordsCross_symm (p q : ℕ × ℕ) : chordsCross p q = chordsCross q p := by
  apply Bool.eq_iff_iff.mpr
  rw [chordsCross_iff, chordsCross_iff, or_comm]

private lemma chordsCross_irrefl (p : ℕ × ℕ) : chordsCross p p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [chordsCross_iff] at h
  omega

private lemma noCrossing_spec (cs : List (ℕ × ℕ)) (h : noCrossing cs = true) :
    ∀ p ∈ cs, ∀ q ∈ cs, chordsCross p q = false := by
  induction cs with
  | nil => simp
  | cons a tl ih =>
    simp only [noCrossing, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    intro p hp q hq
    simp only [List.mem_cons] at hp hq
    rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
    · exact chordsCross_irrefl _
    · exact h.1 q hq'
    · rw [chordsCross_symm]; exact h.1 p hp'
    · exact ih h.2 p hp' q hq'

private noncomputable def paraPt (N : ℕ) (k : Fin (N + 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if k.val < N then ![(k.val : ℝ), (k.val : ℝ) ^ 2]
                 else ![0, -(((N + 1 : ℕ) : ℝ) ^ 2)])

private lemma paraPt_rim_0 {N : ℕ} {k : Fin (N + 1)} (hk : k.val < N) :
    paraPt N k 0 = (k.val : ℝ) := by
  simp [paraPt, hk]

private lemma paraPt_rim_1 {N : ℕ} {k : Fin (N + 1)} (hk : k.val < N) :
    paraPt N k 1 = (k.val : ℝ) ^ 2 := by
  simp [paraPt, hk]

private lemma paraPt_apex_0 {N : ℕ} {k : Fin (N + 1)} (hk : k.val = N) :
    paraPt N k 0 = 0 := by
  simp [paraPt, hk]

private lemma paraPt_apex_1 {N : ℕ} {k : Fin (N + 1)} (hk : k.val = N) :
    paraPt N k 1 = -(((N + 1 : ℕ) : ℝ) ^ 2) := by
  simp [paraPt, hk]

private lemma paraPt_injective (N : ℕ) : Function.Injective (paraPt N) := by
  intro u w h
  by_cases hu : u.val < N <;> by_cases hw : w.val < N
  · have h0 : paraPt N u 0 = paraPt N w 0 := by rw [h]
    rw [paraPt_rim_0 hu, paraPt_rim_0 hw] at h0
    exact Fin.ext (Nat.cast_injective h0)
  · have hwN : w.val = N := by omega
    have h1 : paraPt N u 1 = paraPt N w 1 := by rw [h]
    rw [paraPt_rim_1 hu, paraPt_apex_1 hwN] at h1
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hnn : (0 : ℝ) ≤ (u.val : ℝ) ^ 2 := sq_nonneg _
    linarith
  · have huN : u.val = N := by omega
    have h1 : paraPt N u 1 = paraPt N w 1 := by rw [h]
    rw [paraPt_apex_1 huN, paraPt_rim_1 hw] at h1
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hnn : (0 : ℝ) ≤ (w.val : ℝ) ^ 2 := sq_nonneg _
    linarith
  · exact Fin.ext (by omega)

private lemma rim_seg_props {N : ℕ} {i j : Fin (N + 1)} {z : EuclideanSpace ℝ (Fin 2)}
    (hi : i.val < N) (hj : j.val < N) (hij : i.val < j.val)
    (hz : z ∈ openSegment ℝ (paraPt N i) (paraPt N j)) :
    (i.val : ℝ) < z 0 ∧ z 0 < (j.val : ℝ) ∧
    z 1 - (z 0) ^ 2 = (z 0 - (i.val : ℝ)) * ((j.val : ℝ) - z 0) ∧
    (z 0) ^ 2 < z 1 := by
  rcases hz with ⟨a, b, ha, hb, hab, heq⟩
  have hx : z 0 = a * (i.val : ℝ) + b * (j.val : ℝ) := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq.symm
    simpa [paraPt_rim_0 hi, paraPt_rim_0 hj] using this
  have hy : z 1 = a * (i.val : ℝ) ^ 2 + b * (j.val : ℝ) ^ 2 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq.symm
    simpa [paraPt_rim_1 hi, paraPt_rim_1 hj] using this
  have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  have hx1 : (i.val : ℝ) < z 0 := by nlinarith
  have hx2 : z 0 < (j.val : ℝ) := by nlinarith
  have hid : z 1 - (z 0) ^ 2 = (z 0 - (i.val : ℝ)) * ((j.val : ℝ) - z 0) := by
    rw [hx, hy]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  have hgt : (z 0) ^ 2 < z 1 := by
    have : 0 < (z 0 - (i.val : ℝ)) * ((j.val : ℝ) - z 0) := mul_pos (by linarith) (by linarith)
    linarith
  exact ⟨hx1, hx2, hid, hgt⟩

private lemma spoke_seg_props {N : ℕ} {k ap : Fin (N + 1)} {z : EuclideanSpace ℝ (Fin 2)}
    (hk : k.val < N) (hap : ap.val = N)
    (hz : z ∈ openSegment ℝ (paraPt N k) (paraPt N ap)) :
    z 1 < (z 0) ^ 2 ∧ -(((N + 1 : ℕ) : ℝ) ^ 2) < z 1 ∧
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      z 0 = a * (k.val : ℝ) ∧
      z 1 = a * ((k.val : ℝ) ^ 2 + ((N + 1 : ℕ) : ℝ) ^ 2) - ((N + 1 : ℕ) : ℝ) ^ 2 := by
  rcases hz with ⟨a, b, ha, hb, hab, heq⟩
  have hx : z 0 = a * (k.val : ℝ) := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq.symm
    simpa [paraPt_rim_0 hk, paraPt_apex_0 hap] using this
  have hy : z 1 = a * (k.val : ℝ) ^ 2 + b * (-(((N + 1 : ℕ) : ℝ) ^ 2)) := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq.symm
    simpa [paraPt_rim_1 hk, paraPt_apex_1 hap] using this
  have hltM : (k.val : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hkn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have hMpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hksq : (k.val : ℝ) ^ 2 < ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have ha1 : a < 1 := by linarith
  have hb' : b = 1 - a := by linarith
  have hy2 : z 1 = a * ((k.val : ℝ) ^ 2 + ((N + 1 : ℕ) : ℝ) ^ 2) - ((N + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hy, hb']; ring
  have hbelow : z 1 < (z 0) ^ 2 := by
    have hdiff : z 1 - (z 0) ^ 2 = -b * (((N + 1 : ℕ) : ℝ) ^ 2 - a * (k.val : ℝ) ^ 2) := by
      rw [hx, hy, hb']; ring
    have hpos1 : 0 < ((N + 1 : ℕ) : ℝ) ^ 2 - a * (k.val : ℝ) ^ 2 := by
      have : a * (k.val : ℝ) ^ 2 ≤ (k.val : ℝ) ^ 2 := by nlinarith [sq_nonneg (k.val : ℝ)]
      linarith
    nlinarith
  have habove : -(((N + 1 : ℕ) : ℝ) ^ 2) < z 1 := by
    rw [hy2]
    have : 0 < a * ((k.val : ℝ) ^ 2 + ((N + 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith
  exact ⟨hbelow, habove, a, ha, ha1, hx, hy2⟩

private lemma rim_adj_no_interleave {N packed : ℕ} (hN : 3 ≤ N)
    (hok : paraChordsOK N packed = true)
    {i1 j1 i2 j2 : Fin (N + 1)}
    (hi1 : i1.val < N) (hj1 : j1.val < N) (h1 : i1.val < j1.val)
    (hi2 : i2.val < N) (hj2 : j2.val < N) (h2 : i2.val < j2.val)
    (hadj1 : (paraGraph N packed).Adj i1 j1)
    (hadj2 : (paraGraph N packed).Adj i2 j2) :
    ¬ (i1.val < i2.val ∧ i2.val < j1.val ∧ j1.val < j2.val) := by
  rintro ⟨hA, hB, hC⟩
  have to_chord : ∀ {a b : Fin (N + 1)},
      a.val < N → b.val < N → a.val + 2 ≤ b.val → ¬ (a.val = 0 ∧ b.val = N - 1) →
      (paraGraph N packed).Adj a b →
      (a.val, b.val) ∈ chosenChords N (unpackChords N packed) := by
    intro a b ha hb hab hnot hadj
    change paraAdjBool N packed a.val b.val = true at hadj
    unfold paraAdjBool isCycleEdge isSpokeEdge isChordEdge at hadj
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq] at hadj
    rcases hadj with (⟨_, _, _, hc | hc⟩ | (⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩)) | ⟨p, hp, hpeq⟩
    · have : a.val + 1 < N := by omega
      rw [Nat.mod_eq_of_lt this] at hc
      omega
    · by_cases hb1 : b.val + 1 < N
      · rw [Nat.mod_eq_of_lt hb1] at hc; omega
      · have hbN : b.val = N - 1 := by omega
        have : (b.val + 1) % N = 0 := by
          have : b.val + 1 = N := by omega
          rw [this, Nat.mod_self]
        rw [this] at hc
        exact False.elim (hnot ⟨hc, hbN⟩)
    · omega
    · omega
    · rcases hpeq with ⟨hpa, hpb⟩ | ⟨hpa, hpb⟩
      · rwa [← hpa, ← hpb]
      · have := (mem_chosenChords_prop hp).2.2.1
        omega
  have hc1 : (i1.val, j1.val) ∈ chosenChords N (unpackChords N packed) :=
    to_chord hi1 hj1 (by omega) (by omega) hadj1
  have hc2 : (i2.val, j2.val) ∈ chosenChords N (unpackChords N packed) :=
    to_chord hi2 hj2 (by omega) (by omega) hadj2
  have hnc := noCrossing_spec _ hok _ hc1 _ hc2
  have hcr : chordsCross (i1.val, j1.val) (i2.val, j2.val) = true :=
    (chordsCross_iff _ _).mpr (Or.inl ⟨hA, hB, hC⟩)
  rw [hnc] at hcr
  exact Bool.false_ne_true hcr

private lemma spoke_spoke_disjoint {N : ℕ} {k1 k2 ap : Fin (N + 1)}
    (hk1 : k1.val < N) (hk2 : k2.val < N) (hap : ap.val = N) (hne : k1.val < k2.val) :
    Disjoint (openSegment ℝ (paraPt N k1) (paraPt N ap))
      (openSegment ℝ (paraPt N k2) (paraPt N ap)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨_, _, a1, ha1, _, hx1, hy1⟩ := spoke_seg_props hk1 hap hz1
  obtain ⟨_, _, a2, ha2, _, hx2, hy2⟩ := spoke_seg_props hk2 hap hz2
  have hr12 : (k1.val : ℝ) < (k2.val : ℝ) := Nat.cast_lt.mpr hne
  have hr1nn : (0 : ℝ) ≤ (k1.val : ℝ) := Nat.cast_nonneg _
  have hr1M : (k1.val : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hr2M : (k2.val : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hxeq : a1 * (k1.val : ℝ) = a2 * (k2.val : ℝ) := hx1.symm.trans hx2
  have hyeq : a1 * ((k1.val : ℝ) ^ 2 + ((N + 1 : ℕ) : ℝ) ^ 2) =
      a2 * ((k2.val : ℝ) ^ 2 + ((N + 1 : ℕ) : ℝ) ^ 2) := by linarith
  by_cases h0 : k1.val = 0
  · rw [h0, Nat.cast_zero, mul_zero] at hxeq
    have hr2pos : (0 : ℝ) < (k2.val : ℝ) := by
      have : 0 < k2.val := by omega
      exact Nat.cast_pos.mpr this
    have : 0 < a2 * (k2.val : ℝ) := mul_pos ha2 hr2pos
    linarith
  · have hr1pos : (0 : ℝ) < (k1.val : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMsq : (k1.val : ℝ) * (k2.val : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hprod_pos :
        0 < a2 * ((k2.val : ℝ) - (k1.val : ℝ)) *
          (((N + 1 : ℕ) : ℝ) ^ 2 - (k1.val : ℝ) * (k2.val : ℝ)) := by
      have h1 : 0 < (k2.val : ℝ) - (k1.val : ℝ) := by linarith
      have h2 : 0 < ((N + 1 : ℕ) : ℝ) ^ 2 - (k1.val : ℝ) * (k2.val : ℝ) := by linarith
      exact mul_pos (mul_pos ha2 h1) h2
    have hprod_zero :
        a2 * ((k2.val : ℝ) - (k1.val : ℝ)) *
          (((N + 1 : ℕ) : ℝ) ^ 2 - (k1.val : ℝ) * (k2.val : ℝ)) = 0 := by
      have hcalc :
          a2 * ((k2.val : ℝ) - (k1.val : ℝ)) *
            (((N + 1 : ℕ) : ℝ) ^ 2 - (k1.val : ℝ) * (k2.val : ℝ)) =
          (a2 * (k2.val : ℝ)) * ((k1.val : ℝ) ^ 2 + ((N + 1 : ℕ) : ℝ) ^ 2) -
          (k1.val : ℝ) * (a2 * ((k2.val : ℝ) ^ 2 + ((N + 1 : ℕ) : ℝ) ^ 2)) := by ring
      rw [hcalc, ← hxeq, ← hyeq]
      ring
    linarith

private lemma rim_rim_disjoint {N : ℕ} {i1 j1 i2 j2 : Fin (N + 1)}
    (hi1 : i1.val < N) (hj1 : j1.val < N) (h1 : i1.val < j1.val)
    (hi2 : i2.val < N) (hj2 : j2.val < N) (h2 : i2.val < j2.val)
    (hne : ¬ (i1 = i2 ∧ j1 = j2))
    (hni1 : ¬ (i1.val < i2.val ∧ i2.val < j1.val ∧ j1.val < j2.val))
    (hni2 : ¬ (i2.val < i1.val ∧ i1.val < j2.val ∧ j2.val < j1.val)) :
    Disjoint (openSegment ℝ (paraPt N i1) (paraPt N j1))
      (openSegment ℝ (paraPt N i2) (paraPt N j2)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨h1l, h1r, h1eq, _⟩ := rim_seg_props hi1 hj1 h1 hz1
  obtain ⟨h2l, h2r, h2eq, _⟩ := rim_seg_props hi2 hj2 h2 hz2
  have hpeq : (z 0 - (i1.val : ℝ)) * ((j1.val : ℝ) - z 0) =
      (z 0 - (i2.val : ℝ)) * ((j2.val : ℝ) - z 0) := h1eq.symm.trans h2eq
  have hi1j2 : i1.val < j2.val := Nat.cast_lt.mp (lt_trans h1l h2r)
  have hi2j1 : i2.val < j1.val := Nat.cast_lt.mp (lt_trans h2l h1r)
  have hne_val : i1.val ≠ i2.val ∨ j1.val ≠ j2.val := by
    by_contra h
    push Not at h
    exact hne ⟨Fin.ext h.1, Fin.ext h.2⟩
  by_cases hle1 : i1.val ≤ i2.val ∧ j2.val ≤ j1.val
  · have hr12 : (i1.val : ℝ) ≤ (i2.val : ℝ) := Nat.cast_le.mpr hle1.1
    have hs21 : (j2.val : ℝ) ≤ (j1.val : ℝ) := Nat.cast_le.mpr hle1.2
    rcases hne_val with hne_i | hne_j
    · have hlt : (i1.val : ℝ) < (i2.val : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith
    · have hlt : (j2.val : ℝ) < (j1.val : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith
  · by_cases hle2 : i2.val ≤ i1.val ∧ j1.val ≤ j2.val
    · have hr21 : (i2.val : ℝ) ≤ (i1.val : ℝ) := Nat.cast_le.mpr hle2.1
      have hs12 : (j1.val : ℝ) ≤ (j2.val : ℝ) := Nat.cast_le.mpr hle2.2
      rcases hne_val with hne_i | hne_j
      · have hlt : (i2.val : ℝ) < (i1.val : ℝ) := Nat.cast_lt.mpr (by omega)
        nlinarith
      · have hlt : (j1.val : ℝ) < (j2.val : ℝ) := Nat.cast_lt.mpr (by omega)
        nlinarith
    · omega

theorem paraGraph_hasPlaneDrawing (N packed : ℕ) (hN : 3 ≤ N) (hok : paraChordsOK N packed = true) :
    OMA.S_mo_458525.HasPlaneDrawing (paraGraph N packed) := by
  refine ⟨⟨paraPt N, paraPt_injective N⟩, ?_, ?_⟩
  · intro a b v hadj hv
    have hab_ne : a ≠ b := (paraGraph N packed).ne_of_adj hadj
    change paraPt N v ∈ openSegment ℝ (paraPt N a) (paraPt N b) at hv
    by_cases ha : a.val < N <;> by_cases hb : b.val < N
    · have hgt : (paraPt N v 0) ^ 2 < paraPt N v 1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
        · exact (rim_seg_props ha hb hlt hv).2.2.2
        · rw [openSegment_symm] at hv
          exact (rim_seg_props hb ha hgt hv).2.2.2
      by_cases hvlt : v.val < N
      · rw [paraPt_rim_0 hvlt, paraPt_rim_1 hvlt] at hgt
        linarith
      · have hvN : v.val = N := by omega
        rw [paraPt_apex_0 hvN, paraPt_apex_1 hvN] at hgt
        have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith
    · have hbN : b.val = N := by omega
      obtain ⟨hbl, habv, _⟩ := spoke_seg_props ha hbN hv
      by_cases hvlt : v.val < N
      · rw [paraPt_rim_0 hvlt, paraPt_rim_1 hvlt] at hbl
        linarith
      · have hvN : v.val = N := by omega
        rw [paraPt_apex_1 hvN] at habv
        linarith
    · have haN : a.val = N := by omega
      rw [openSegment_symm] at hv
      obtain ⟨hbl, habv, _⟩ := spoke_seg_props hb haN hv
      by_cases hvlt : v.val < N
      · rw [paraPt_rim_0 hvlt, paraPt_rim_1 hvlt] at hbl
        linarith
      · have hvN : v.val = N := by omega
        rw [paraPt_apex_1 hvN] at habv
        linarith
    · exact hab_ne (Fin.ext (by omega))
  · intro a b c d hab hcd hne
    have hab_ne : a ≠ b := (paraGraph N packed).ne_of_adj hab
    have hcd_ne : c ≠ d := (paraGraph N packed).ne_of_adj hcd
    change Disjoint (openSegment ℝ (paraPt N a) (paraPt N b))
      (openSegment ℝ (paraPt N c) (paraPt N d))
    have hrim_spoke : ∀ {i j k ap : Fin (N + 1)},
        i.val < N → j.val < N → i.val ≠ j.val → k.val < N → ap.val = N →
        Disjoint (openSegment ℝ (paraPt N i) (paraPt N j))
          (openSegment ℝ (paraPt N k) (paraPt N ap)) := by
      intro i j k ap hi hj hij hk hap
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hgt : (z 0) ^ 2 < z 1 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact (rim_seg_props hi hj hlt hz1).2.2.2
        · rw [openSegment_symm] at hz1
          exact (rim_seg_props hj hi hgt hz1).2.2.2
      have hlt : z 1 < (z 0) ^ 2 := (spoke_seg_props hk hap hz2).1
      linarith
    by_cases ha : a.val < N <;> by_cases hb : b.val < N <;>
      by_cases hc : c.val < N <;> by_cases hd : d.val < N
    · -- Rim vs Rim
      have hpair : ∀ {x1 y1 x2 y2 : Fin (N + 1)},
          x1.val < N → y1.val < N → x1.val < y1.val →
          x2.val < N → y2.val < N → x2.val < y2.val →
          (paraGraph N packed).Adj x1 y1 → (paraGraph N packed).Adj x2 y2 →
          ¬ (x1 = x2 ∧ y1 = y2) →
          Disjoint (openSegment ℝ (paraPt N x1) (paraPt N y1))
            (openSegment ℝ (paraPt N x2) (paraPt N y2)) := by
        intro x1 y1 x2 y2 hx1 hy1 h1 hx2 hy2 h2 hadj1 hadj2 hneq
        exact rim_rim_disjoint hx1 hy1 h1 hx2 hy2 h2 hneq
          (rim_adj_no_interleave hN hok hx1 hy1 h1 hx2 hy2 h2 hadj1 hadj2)
          (rim_adj_no_interleave hN hok hx2 hy2 h2 hx1 hy1 h1 hadj2 hadj1)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hcd_ne) with h2 | h2
      · exact hpair ha hb h1 hc hd h2 hab hcd (fun h => hne (Or.inl h))
      · rw [openSegment_symm ℝ (paraPt N c) (paraPt N d)]
        exact hpair ha hb h1 hd hc h2 hab hcd.symm (fun h => hne (Or.inr h))
      · rw [openSegment_symm ℝ (paraPt N a) (paraPt N b)]
        exact hpair hb ha h1 hc hd h2 hab.symm hcd (fun h => hne (Or.inr ⟨h.2, h.1⟩))
      · rw [openSegment_symm ℝ (paraPt N a) (paraPt N b),
            openSegment_symm ℝ (paraPt N c) (paraPt N d)]
        exact hpair hb ha h1 hd hc h2 hab.symm hcd.symm (fun h => hne (Or.inl ⟨h.2, h.1⟩))
    · -- Rim (a,b) vs Spoke (c, N)
      exact hrim_spoke ha hb (Fin.val_ne_of_ne hab_ne) hc (by omega)
    · -- Rim (a,b) vs Spoke (N, d)
      rw [openSegment_symm ℝ (paraPt N c) (paraPt N d)]
      exact hrim_spoke ha hb (Fin.val_ne_of_ne hab_ne) hd (by omega)
    · exact False.elim (hcd_ne (Fin.ext (by omega)))
    · -- Spoke (a, N) vs Rim (c, d)
      exact (hrim_spoke hc hd (Fin.val_ne_of_ne hcd_ne) ha (by omega)).symm
    · -- Spoke (a, N) vs Spoke (c, N)
      have hbN : b.val = N := by omega
      have hdN : d.val = N := by omega
      have hbd : b = d := Fin.ext (by omega)
      have hac : a ≠ c := fun h => hne (Or.inl ⟨h, hbd⟩)
      rw [← hbd]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with hlt | hgt
      · exact spoke_spoke_disjoint ha hc hbN hlt
      · exact (spoke_spoke_disjoint hc ha hbN hgt).symm
    · -- Spoke (a, N) vs Spoke (N, d)
      have hbN : b.val = N := by omega
      have hcN : c.val = N := by omega
      have hbc : b = c := Fin.ext (by omega)
      have had : a ≠ d := fun h => hne (Or.inr ⟨h, hbc⟩)
      rw [openSegment_symm ℝ (paraPt N c) (paraPt N d), ← hbc]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne had) with hlt | hgt
      · exact spoke_spoke_disjoint ha hd hbN hlt
      · exact (spoke_spoke_disjoint hd ha hbN hgt).symm
    · exact False.elim (hcd_ne (Fin.ext (by omega)))
    · -- Spoke (N, b) vs Rim (c, d)
      rw [openSegment_symm ℝ (paraPt N a) (paraPt N b)]
      exact (hrim_spoke hc hd (Fin.val_ne_of_ne hcd_ne) hb (by omega)).symm
    · -- Spoke (N, b) vs Spoke (c, N)
      have haN : a.val = N := by omega
      have hdN : d.val = N := by omega
      have had : a = d := Fin.ext (by omega)
      have hbc : b ≠ c := fun h => hne (Or.inr ⟨had, h⟩)
      rw [openSegment_symm ℝ (paraPt N a) (paraPt N b), ← had]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbc) with hlt | hgt
      · exact spoke_spoke_disjoint hb hc haN hlt
      · exact (spoke_spoke_disjoint hc hb haN hgt).symm
    · -- Spoke (N, b) vs Spoke (N, d)
      have haN : a.val = N := by omega
      have hcN : c.val = N := by omega
      have hac : a = c := Fin.ext (by omega)
      have hbd : b ≠ d := fun h => hne (Or.inl ⟨hac, h⟩)
      rw [openSegment_symm ℝ (paraPt N a) (paraPt N b),
          openSegment_symm ℝ (paraPt N c) (paraPt N d), ← hac]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbd) with hlt | hgt
      · exact spoke_spoke_disjoint hb hd haN hlt
      · exact (spoke_spoke_disjoint hd hb haN hgt).symm
    · exact False.elim (hcd_ne (Fin.ext (by omega)))
    · exact False.elim (hab_ne (Fin.ext (by omega)))
    · exact False.elim (hab_ne (Fin.ext (by omega)))
    · exact False.elim (hab_ne (Fin.ext (by omega)))
    · exact False.elim (hab_ne (Fin.ext (by omega)))

end Planarity

section ThreeConnectivity

def pair3ConnOK (fullMask spokes : ℕ) (chords : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  let arc1 := ((1 <<< b) - 1) ^^^ ((1 <<< (a + 1)) - 1)
  let arc2 := ((fullMask ^^^ arc1) ^^^ (1 <<< a)) ^^^ (1 <<< b)
  let s1 := (spokes &&& arc1) != 0
  let s2 := (spokes &&& arc2) != 0
  if arc1 != 0 && arc2 != 0 then
    if s1 && s2 then true
    else chords.any fun p =>
      (arc1.testBit p.1 && arc2.testBit p.2) || (arc2.testBit p.1 && arc1.testBit p.2)
  else if arc1 != 0 then s1
  else if arc2 != 0 then s2
  else true

def para3ConnOK (N packed : ℕ) : Bool :=
  let spokes := unpackSpokes N packed
  if !(Nat.ble 3 N) then false
  else if !(Nat.ble 3 ((List.range N).filter fun i => spokes.testBit i).length) then false
  else
    let chords := chosenChords N (unpackChords N packed)
    let fullMask := (1 <<< N) - 1
    (List.range N).all fun a =>
      (List.range (N - (a + 1))).all fun d =>
        pair3ConnOK fullMask spokes chords a (a + 1 + d)

private lemma exists_testBit_of_ne_zero {x : ℕ} (hx : x ≠ 0) : ∃ i, x.testBit i = true := by
  by_contra h
  push Not at h
  apply hx
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Bool.eq_false_iff.mpr (h i)]

private lemma ne_zero_of_testBit {x i : ℕ} (h : x.testBit i = true) : x ≠ 0 := by
  intro hx
  rw [hx] at h
  simp at h

private lemma arc1_testBit {a b i : ℕ} (hab : a < b) :
    (((1 <<< b) - 1) ^^^ ((1 <<< (a + 1)) - 1)).testBit i = decide (a < i ∧ i < b) := by
  rw [Nat.testBit_xor, testBit_one_shiftLeft_sub_one, testBit_one_shiftLeft_sub_one]
  by_cases h1 : i < b <;> by_cases h2 : i < a + 1 <;> by_cases h3 : a < i ∧ i < b <;>
    simp [h1, h2, h3] <;> omega

private lemma arc2_testBit {N a b i : ℕ} (hab : a < b) (hbN : b < N) :
    (((((1 <<< N) - 1) ^^^ (((1 <<< b) - 1) ^^^ ((1 <<< (a + 1)) - 1))) ^^^
      (1 <<< a)) ^^^ (1 <<< b)).testBit i =
    decide (i < a ∨ (b < i ∧ i < N)) := by
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
      testBit_one_shiftLeft_sub_one, arc1_testBit hab,
      testBit_one_shiftLeft, testBit_one_shiftLeft]
  cases h1 : decide (i < N) <;> cases h2 : decide (a < i ∧ i < b) <;>
    cases h3 : decide (i = a) <;> cases h4 : decide (i = b) <;>
    cases h5 : decide (i < a ∨ (b < i ∧ i < N)) <;>
    first
    | rfl
    | (simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4 h5; omega)

private lemma adj_cycle_step {N packed : ℕ} (k : ℕ) (hk : k + 1 < N) :
    (paraGraph N packed).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  show paraAdjBool N packed k (k + 1) = true
  unfold paraAdjBool isCycleEdge
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left; left
  refine ⟨by omega, by omega, by omega, Or.inl ?_⟩
  rw [Nat.mod_eq_of_lt hk]

private lemma adj_cycle_close {N packed : ℕ} (hN : 3 ≤ N) :
    (paraGraph N packed).Adj ⟨0, by omega⟩ ⟨N - 1, by omega⟩ := by
  show paraAdjBool N packed 0 (N - 1) = true
  unfold paraAdjBool isCycleEdge
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left; left
  refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
  have : N - 1 + 1 = N := by omega
  rw [this, Nat.mod_self]

private lemma adj_spoke {N packed k : ℕ} (hk : k < N)
    (hsp : (unpackSpokes N packed).testBit k = true) :
    (paraGraph N packed).Adj ⟨k, by omega⟩ ⟨N, by omega⟩ := by
  show paraAdjBool N packed k N = true
  unfold paraAdjBool isSpokeEdge
  simp [hk, hsp]

private lemma adj_chord {N packed : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ chosenChords N (unpackChords N packed)) :
    (paraGraph N packed).Adj ⟨p.1, by have := (mem_chosenChords_prop hp).1; omega⟩
      ⟨p.2, by have := (mem_chosenChords_prop hp).2.1; omega⟩ := by
  show paraAdjBool N packed p.1 p.2 = true
  unfold paraAdjBool isChordEdge
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  right
  exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩

private lemma induce_path_reachable {N packed : ℕ}
    {T : Set (Fin (N + 1))} {lo hi : ℕ} (hhi : hi < N)
    (hT : ∀ k (_ : lo ≤ k) (hk2 : k ≤ hi), (⟨k, by omega⟩ : Fin (N + 1)) ∈ T) :
    ∀ {u v : ℕ} (hu1 : lo ≤ u) (hu2 : u ≤ hi) (hv1 : lo ≤ v) (hv2 : v ≤ hi),
      ((paraGraph N packed).induce T).Reachable
        ⟨⟨u, by omega⟩, hT u hu1 hu2⟩ ⟨⟨v, by omega⟩, hT v hv1 hv2⟩ := by
  have hup : ∀ d u (hlo : lo ≤ u) (hle : u + d ≤ hi),
      ((paraGraph N packed).induce T).Reachable
        ⟨⟨u, by omega⟩, hT u hlo (by omega)⟩
        ⟨⟨u + d, by omega⟩, hT (u + d) (by omega) hle⟩ := by
    intro d
    induction d with
    | zero =>
      intro u _ _
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro u hlo hle
      have h1 := ih u hlo (by omega)
      have hadj : ((paraGraph N packed).induce T).Adj
          ⟨⟨u + d, by omega⟩, hT (u + d) (by omega) (by omega)⟩
          ⟨⟨u + d + 1, by omega⟩, hT (u + d + 1) (by omega) (by omega)⟩ :=
        adj_cycle_step (u + d) (by omega)
      exact h1.trans hadj.reachable
  intro u v hu1 hu2 hv1 hv2
  by_cases huv : u ≤ v
  · obtain ⟨d, rfl⟩ : ∃ d, v = u + d := ⟨v - u, by omega⟩
    exact hup d u hu1 hv2
  · obtain ⟨d, rfl⟩ : ∃ d, u = v + d := ⟨u - v, by omega⟩
    exact (hup d v hv1 hu2).symm

private lemma exists_spoke_avoiding_two {N packed a b : ℕ}
    (hcnt : 3 ≤ ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).length) :
    ∃ k < N, k ≠ a ∧ k ≠ b ∧ (unpackSpokes N packed).testBit k = true := by
  set L := (List.range N).filter fun i => (unpackSpokes N packed).testBit i
  have hnd : L.Nodup := (List.nodup_range (n := N)).filter _
  have hsub : ¬ (∀ x ∈ L, x = a ∨ x = b) := by
    intro hall
    have hle : L.toFinset.card ≤ ({a, b} : Finset ℕ).card := by
      refine Finset.card_le_card ?_
      intro x hx
      rw [List.mem_toFinset] at hx
      rcases hall x hx with rfl | rfl <;> simp
    rw [List.toFinset_card_of_nodup hnd] at hle
    have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  push Not at hsub
  rcases hsub with ⟨k, hk, hka, hkb⟩
  have hkm : k < N ∧ (unpackSpokes N packed).testBit k = true := by
    simpa [L, List.mem_filter, List.mem_range] using hk
  exact ⟨k, hkm.1, hka, hkb, hkm.2⟩

theorem paraGraph_threeConnected (N packed : ℕ) (hN : 3 ≤ N) (hok : para3ConnOK N packed = true) :
    OMA.S_mo_458525.ThreeConnected (paraGraph N packed) := by
  unfold para3ConnOK at hok
  dsimp only at hok
  have hNble : Nat.ble 3 N = true := Nat.ble_eq.mpr hN
  rw [hNble] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hsp_cnt : 3 ≤ ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).length := by
    by_contra h
    have hf : Nat.ble 3 ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).length =
        false := Bool.eq_false_iff.mpr fun hble => h (Nat.ble_eq.mp hble)
    rw [hf] at hok
    simp at hok
  have hsp_ble : Nat.ble 3 ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).length =
      true := Nat.ble_eq.mpr hsp_cnt
  rw [hsp_ble] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
    List.mem_range] at hok
  have hpair : ∀ a b, a < b → b < N →
      pair3ConnOK ((1 <<< N) - 1) (unpackSpokes N packed)
        (chosenChords N (unpackChords N packed)) a b = true := by
    intro a b hab hbN
    have h := hok a (by omega) (b - (a + 1)) (by omega)
    have heq : a + 1 + (b - (a + 1)) = b := by omega
    rwa [heq] at h
  refine ⟨by omega, ?_⟩
  intro S hScard
  set T : Set (Fin (N + 1)) := (S : Set (Fin (N + 1)))ᶜ
  set H := (paraGraph N packed).induce T
  set Srim := S.filter fun v : Fin (N + 1) => v.val < N
  have hSrim_le : Srim.card ≤ 2 := by
    have : Srim.card ≤ S.card := Finset.card_filter_le _ _
    omega
  -- Helper: connect to a fixed root `r` implies `H.Connected`.
  have mk_conn : ∀ r : T, (∀ x : T, H.Reachable x r) → H.Connected := by
    intro r hr
    have : Nonempty T := ⟨r⟩
    exact ⟨fun u v => (hr u).trans (hr v).symm⟩
  -- Case split on how many rim vertices are in S: 0, 1, or 2.
  by_cases h0 : Srim.card = 0
  · -- Case 0: no rim vertex is in S.
    have hrimT : ∀ k (_ : 0 ≤ k) (hk : k ≤ N - 1), (⟨k, by omega⟩ : Fin (N + 1)) ∈ T := by
      intro k _ hk hmem
      have hmemS : (⟨k, by omega⟩ : Fin (N + 1)) ∈ S := Finset.mem_coe.mp hmem
      have hmem' : (⟨k, by omega⟩ : Fin (N + 1)) ∈ Srim :=
        Finset.mem_filter.mpr ⟨hmemS, by dsimp; omega⟩
      have hpos : 0 < Srim.card := Finset.card_pos.mpr ⟨_, hmem'⟩
      omega
    let r : T := ⟨⟨0, by omega⟩, hrimT 0 (by omega) (by omega)⟩
    refine mk_conn r fun x => ?_
    by_cases hxN : x.val.val < N
    · exact induce_path_reachable (packed := packed) (T := T) (lo := 0) (hi := N - 1)
        (by omega) hrimT (u := x.val.val) (v := 0) (by omega) (by omega) (by omega) (by omega)
    · have hxEq : x.val.val = N := by omega
      obtain ⟨k, hkN, _, _, hksp⟩ := exists_spoke_avoiding_two (a := N) (b := N) hsp_cnt
      have hkT : (⟨k, by omega⟩ : Fin (N + 1)) ∈ T := hrimT k (by omega) (by omega)
      have hadj : H.Adj x ⟨⟨k, by omega⟩, hkT⟩ := by
        show (paraGraph N packed).Adj x.val ⟨k, by omega⟩
        have hxfin : x.val = ⟨N, by omega⟩ := Fin.ext hxEq
        rw [hxfin]
        exact (adj_spoke hkN hksp).symm
      have hkr := induce_path_reachable (packed := packed) (T := T) (lo := 0) (hi := N - 1)
        (by omega) hrimT (u := k) (v := 0) (by omega) (by omega) (by omega) (by omega)
      exact hadj.reachable.trans hkr
  · by_cases h1 : Srim.card = 1
    · -- Case 1: exactly one rim vertex `a` is in S.
      obtain ⟨va, hva⟩ := Finset.card_eq_one.mp h1
      have hva_mem : va ∈ Srim := by rw [hva]; simp
      have haN : va.val < N := (Finset.mem_filter.mp hva_mem).2
      set a := va.val
      have hT_ne : ∀ k (hk : k < N), k ≠ a → (⟨k, by omega⟩ : Fin (N + 1)) ∈ T := by
        intro k hk hne hmem
        have hmemS : (⟨k, by omega⟩ : Fin (N + 1)) ∈ S := Finset.mem_coe.mp hmem
        have hmem' : (⟨k, by omega⟩ : Fin (N + 1)) ∈ Srim :=
          Finset.mem_filter.mpr ⟨hmemS, hk⟩
        rw [hva, Finset.mem_singleton] at hmem'
        exact hne (congr_arg Fin.val hmem')
      -- Any two rim vertices ≠ a are reachable in H.
      have hrim_reach : ∀ (u v : ℕ) (hu : u < N) (hv : v < N) (hua : u ≠ a) (hva' : v ≠ a),
          H.Reachable ⟨⟨u, by omega⟩, hT_ne u hu hua⟩ ⟨⟨v, by omega⟩, hT_ne v hv hva'⟩ := by
        have hlo : ∀ {u v : ℕ} (hu : u < a) (hv : v < a),
            H.Reachable ⟨⟨u, by omega⟩, hT_ne u (by omega) (by omega)⟩
              ⟨⟨v, by omega⟩, hT_ne v (by omega) (by omega)⟩ := by
          intro u v hu hv
          exact induce_path_reachable (packed := packed) (T := T) (lo := 0) (hi := a - 1)
            (by omega) (fun k _ hk => hT_ne k (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega)
        have hhi : ∀ {u v : ℕ} (hu1 : a < u) (hu2 : u < N) (hv1 : a < v) (hv2 : v < N),
            H.Reachable ⟨⟨u, by omega⟩, hT_ne u (by omega) (by omega)⟩
              ⟨⟨v, by omega⟩, hT_ne v (by omega) (by omega)⟩ := by
          intro u v hu1 hu2 hv1 hv2
          exact induce_path_reachable (packed := packed) (T := T) (lo := a + 1) (hi := N - 1)
            (by omega) (fun k hk1 hk2 => hT_ne k (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega)
        intro u v hu hv hua hva'
        by_cases hu_lt : u < a <;> by_cases hv_lt : v < a
        · exact hlo hu_lt hv_lt
        · have hv_gt : a < v := by omega
          have h1' := hlo hu_lt (by omega : 0 < a)
          have hclose : H.Adj ⟨⟨0, by omega⟩, hT_ne 0 (by omega) (by omega)⟩
              ⟨⟨N - 1, by omega⟩, hT_ne (N - 1) (by omega) (by omega)⟩ := adj_cycle_close hN
          have h2' := hhi (by omega : a < N - 1) (by omega) hv_gt hv
          exact (h1'.trans hclose.reachable).trans h2'
        · have hu_gt : a < u := by omega
          have h1' := hhi hu_gt hu (by omega : a < N - 1) (by omega)
          have hclose : H.Adj ⟨⟨N - 1, by omega⟩, hT_ne (N - 1) (by omega) (by omega)⟩
              ⟨⟨0, by omega⟩, hT_ne 0 (by omega) (by omega)⟩ := (adj_cycle_close hN).symm
          have h2' := hlo (by omega : 0 < a) hv_lt
          exact (h1'.trans hclose.reachable).trans h2'
        · exact hhi (by omega) hu (by omega) hv
      -- Pick a rim root `r0 ≠ a`.
      let r0 : ℕ := if a = 0 then 1 else 0
      have hr0N : r0 < N := by dsimp only [r0]; split_ifs <;> omega
      have hr0a : r0 ≠ a := by dsimp only [r0]; split_ifs <;> omega
      let r : T := ⟨⟨r0, by omega⟩, hT_ne r0 hr0N hr0a⟩
      refine mk_conn r fun x => ?_
      by_cases hxN : x.val.val < N
      · have hxa : x.val.val ≠ a := by
          intro h
          apply x.property
          have : x.val = va := Fin.ext h
          rw [this]
          exact Finset.mem_coe.mpr (Finset.mem_filter.mp hva_mem).1
        exact hrim_reach x.val.val r0 hxN hr0N hxa hr0a
      · have hxEq : x.val.val = N := by omega
        obtain ⟨k, hkN, hka, _, hksp⟩ := exists_spoke_avoiding_two (a := a) (b := a) hsp_cnt
        have hkT : (⟨k, by omega⟩ : Fin (N + 1)) ∈ T := hT_ne k hkN hka
        have hadj : H.Adj x ⟨⟨k, by omega⟩, hkT⟩ := by
          show (paraGraph N packed).Adj x.val ⟨k, by omega⟩
          have hxfin : x.val = ⟨N, by omega⟩ := Fin.ext hxEq
          rw [hxfin]
          exact (adj_spoke hkN hksp).symm
        exact hadj.reachable.trans (hrim_reach k r0 hkN hr0N hka hr0a)
    · -- Case 2: Srim.card = 2, so S = {va, vb} with va.val < vb.val < N and apex N ∈ T.
      have h2 : Srim.card = 2 := by omega
      obtain ⟨v1, v2, hv12, hSrim_eq⟩ := Finset.card_eq_two.mp h2
      have hv1_mem : v1 ∈ Srim := by rw [hSrim_eq]; simp
      have hv2_mem : v2 ∈ Srim := by rw [hSrim_eq]; simp
      have hv1N : v1.val < N := (Finset.mem_filter.mp hv1_mem).2
      have hv2N : v2.val < N := (Finset.mem_filter.mp hv2_mem).2
      have hS_eq : S = Srim :=
        (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [h2]; omega)).symm
      -- Order the two rim vertices as a < b.
      obtain ⟨a, b, hab, hbN, hSab⟩ :
          ∃ a b : ℕ, a < b ∧ b < N ∧ ∀ v : Fin (N + 1), v ∈ S ↔ v.val = a ∨ v.val = b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hv12) with hlt | hgt
        · refine ⟨v1.val, v2.val, hlt, hv2N, fun v => ?_⟩
          rw [hS_eq, hSrim_eq]
          simp [Fin.ext_iff]
        · refine ⟨v2.val, v1.val, hgt, hv1N, fun v => ?_⟩
          rw [hS_eq, hSrim_eq]
          simp [Fin.ext_iff, or_comm]
      have hmemT : ∀ (k : ℕ) (hk : k < N + 1), (⟨k, hk⟩ : Fin (N + 1)) ∈ T ↔ k ≠ a ∧ k ≠ b := by
        intro k hk
        change (⟨k, hk⟩ : Fin (N + 1)) ∉ (S : Set (Fin (N + 1))) ↔ _
        rw [Finset.mem_coe, hSab ⟨k, hk⟩]
        dsimp only
        tauto
      have hapT : (⟨N, by omega⟩ : Fin (N + 1)) ∈ T := (hmemT N (by omega)).mpr ⟨by omega, by omega⟩
      let r : T := ⟨⟨N, by omega⟩, hapT⟩
      -- Connectivity within arc1 = (a, b).
      have harc1_reach : ∀ {u v : ℕ} (hu1 : a < u) (hu2 : u < b) (hv1 : a < v) (hv2 : v < b),
          H.Reachable
            ⟨⟨u, by omega⟩, (hmemT u (by omega)).mpr ⟨by omega, by omega⟩⟩
            ⟨⟨v, by omega⟩, (hmemT v (by omega)).mpr ⟨by omega, by omega⟩⟩ := by
        intro u v hu1 hu2 hv1 hv2
        exact induce_path_reachable (packed := packed) (T := T) (lo := a + 1) (hi := b - 1)
          (by omega) (fun k hk1 hk2 => (hmemT k (by omega)).mpr ⟨by omega, by omega⟩)
          (by omega) (by omega) (by omega) (by omega)
      -- Connectivity within arc2 = [0, a) ∪ (b, N).
      have harc2_reach : ∀ {u v : ℕ}
          (hu : u < a ∨ (b < u ∧ u < N)) (hv : v < a ∨ (b < v ∧ v < N)),
          H.Reachable
            ⟨⟨u, by omega⟩, (hmemT u (by omega)).mpr ⟨by omega, by omega⟩⟩
            ⟨⟨v, by omega⟩, (hmemT v (by omega)).mpr ⟨by omega, by omega⟩⟩ := by
        have hlo : ∀ {u v : ℕ} (hu : u < a) (hv : v < a),
            H.Reachable
              ⟨⟨u, by omega⟩, (hmemT u (by omega)).mpr ⟨by omega, by omega⟩⟩
              ⟨⟨v, by omega⟩, (hmemT v (by omega)).mpr ⟨by omega, by omega⟩⟩ := by
          intro u v hu hv
          exact induce_path_reachable (packed := packed) (T := T) (lo := 0) (hi := a - 1)
            (by omega) (fun k _ hk => (hmemT k (by omega)).mpr ⟨by omega, by omega⟩)
            (by omega) (by omega) (by omega) (by omega)
        have hhi : ∀ {u v : ℕ} (hu1 : b < u) (hu2 : u < N) (hv1 : b < v) (hv2 : v < N),
            H.Reachable
              ⟨⟨u, by omega⟩, (hmemT u (by omega)).mpr ⟨by omega, by omega⟩⟩
              ⟨⟨v, by omega⟩, (hmemT v (by omega)).mpr ⟨by omega, by omega⟩⟩ := by
          intro u v hu1 hu2 hv1 hv2
          exact induce_path_reachable (packed := packed) (T := T) (lo := b + 1) (hi := N - 1)
            (by omega) (fun k hk1 hk2 => (hmemT k (by omega)).mpr ⟨by omega, by omega⟩)
            (by omega) (by omega) (by omega) (by omega)
        intro u v hu hv
        rcases hu with hu | ⟨hu1, hu2⟩ <;> rcases hv with hv | ⟨hv1, hv2⟩
        · exact hlo hu hv
        · have h1' := hlo hu (by omega : 0 < a)
          have hclose : H.Adj
              ⟨⟨0, by omega⟩, (hmemT 0 (by omega)).mpr ⟨by omega, by omega⟩⟩
              ⟨⟨N - 1, by omega⟩, (hmemT (N - 1) (by omega)).mpr ⟨by omega, by omega⟩⟩ :=
            adj_cycle_close hN
          have h2' := hhi (by omega : b < N - 1) (by omega) hv1 hv2
          exact (h1'.trans hclose.reachable).trans h2'
        · have h1' := hhi hu1 hu2 (by omega : b < N - 1) (by omega)
          have hclose : H.Adj
              ⟨⟨N - 1, by omega⟩, (hmemT (N - 1) (by omega)).mpr ⟨by omega, by omega⟩⟩
              ⟨⟨0, by omega⟩, (hmemT 0 (by omega)).mpr ⟨by omega, by omega⟩⟩ :=
            (adj_cycle_close hN).symm
          have h2' := hlo (by omega : 0 < a) hv
          exact (h1'.trans hclose.reachable).trans h2'
        · exact hhi hu1 hu2 hv1 hv2
      -- Unpack pair3ConnOK at (a, b).
      have hpab := hpair a b hab hbN
      unfold pair3ConnOK at hpab
      dsimp only at hpab
      set arc1 := ((1 <<< b) - 1) ^^^ ((1 <<< (a + 1)) - 1)
      set arc2 := ((((1 <<< N) - 1) ^^^ arc1) ^^^ (1 <<< a)) ^^^ (1 <<< b)
      have harc1_bit : ∀ i, arc1.testBit i = decide (a < i ∧ i < b) :=
        fun i => arc1_testBit hab
      have harc2_bit : ∀ i, arc2.testBit i = decide (i < a ∨ (b < i ∧ i < N)) :=
        fun i => arc2_testBit hab hbN
      -- Helper: if spoke exists in arc1, any vertex in arc1 reaches r.
      have harc1_of_s1 : ((unpackSpokes N packed &&& arc1) != 0) = true →
          ∀ {u : ℕ} (hu1 : a < u) (hu2 : u < b),
          H.Reachable ⟨⟨u, by omega⟩, (hmemT u (by omega)).mpr ⟨by omega, by omega⟩⟩ r := by
        intro hs1 u hu1 hu2
        have hne : unpackSpokes N packed &&& arc1 ≠ 0 := by simpa using hs1
        obtain ⟨k, hk⟩ := exists_testBit_of_ne_zero hne
        rw [Nat.testBit_and, Bool.and_eq_true, harc1_bit, decide_eq_true_eq] at hk
        have hreach := harc1_reach hu1 hu2 hk.2.1 hk.2.2
        have hsp : H.Adj ⟨⟨k, by omega⟩, (hmemT k (by omega)).mpr ⟨by omega, by omega⟩⟩ r :=
          adj_spoke (by omega) hk.1
        exact hreach.trans hsp.reachable
      -- Helper: if spoke exists in arc2, any vertex in arc2 reaches r.
      have harc2_of_s2 : ((unpackSpokes N packed &&& arc2) != 0) = true →
          ∀ {u : ℕ} (hu : u < a ∨ (b < u ∧ u < N)),
          H.Reachable ⟨⟨u, by omega⟩, (hmemT u (by omega)).mpr ⟨by omega, by omega⟩⟩ r := by
        intro hs2 u hu
        have hne : unpackSpokes N packed &&& arc2 ≠ 0 := by simpa using hs2
        obtain ⟨k, hk⟩ := exists_testBit_of_ne_zero hne
        rw [Nat.testBit_and, Bool.and_eq_true, harc2_bit, decide_eq_true_eq] at hk
        have hreach := harc2_reach hu hk.2
        have hsp : H.Adj ⟨⟨k, by omega⟩, (hmemT k (by omega)).mpr ⟨by omega, by omega⟩⟩ r :=
          adj_spoke (by omega) hk.1
        exact hreach.trans hsp.reachable
      -- There is always at least one spoke in arc1 ∪ arc2.
      have hsome_spoke :
          ((unpackSpokes N packed &&& arc1) != 0) = true ∨
          ((unpackSpokes N packed &&& arc2) != 0) = true := by
        obtain ⟨k, hkN, hka, hkb, hksp⟩ := exists_spoke_avoiding_two (a := a) (b := b) hsp_cnt
        by_cases hk1 : a < k ∧ k < b
        · left
          have hbit : (unpackSpokes N packed &&& arc1).testBit k = true := by
            rw [Nat.testBit_and, hksp, harc1_bit, decide_eq_true hk1]; rfl
          simpa using ne_zero_of_testBit hbit
        · right
          have hk2 : k < a ∨ (b < k ∧ k < N) := by omega
          have hbit : (unpackSpokes N packed &&& arc2).testBit k = true := by
            rw [Nat.testBit_and, hksp, harc2_bit, decide_eq_true hk2]; rfl
          simpa using ne_zero_of_testBit hbit
      -- Now connect every vertex x ∈ T to apex r.
      refine mk_conn r fun x => ?_
      by_cases hxN : x.val.val = N
      · have hxr : x = r := Subtype.ext (Fin.ext hxN)
        rw [hxr]
      · have hxlt : x.val.val < N := by omega
        have hne_ab : x.val.val ≠ a ∧ x.val.val ≠ b :=
          (hmemT x.val.val x.val.isLt).mp x.property
        by_cases hx1 : a < x.val.val ∧ x.val.val < b
        · -- x is in arc1.
          have harc1_nz : (arc1 != 0) = true := by
            have hbit : arc1.testBit x.val.val = true := by rw [harc1_bit, decide_eq_true hx1]
            simpa using ne_zero_of_testBit hbit
          by_cases hs1 : ((unpackSpokes N packed &&& arc1) != 0) = true
          · exact harc1_of_s1 hs1 hx1.1 hx1.2
          · have hs1f : ((unpackSpokes N packed &&& arc1) != 0) = false :=
              Bool.eq_false_iff.mpr hs1
            have hs2 : ((unpackSpokes N packed &&& arc2) != 0) = true := by
              rcases hsome_spoke with h | h
              · exact False.elim (hs1 h)
              · exact h
            have harc2_nz : (arc2 != 0) = true := by
              have hne : unpackSpokes N packed &&& arc2 ≠ 0 := by simpa using hs2
              obtain ⟨k, hk⟩ := exists_testBit_of_ne_zero hne
              rw [Nat.testBit_and, Bool.and_eq_true] at hk
              simpa using ne_zero_of_testBit hk.2
            rw [harc1_nz, harc2_nz, hs1f] at hpab
            simp only [Bool.and_true, Bool.false_and, ↓reduceIte, Bool.false_eq_true,
              List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hpab
            obtain ⟨p, hp, hcross⟩ := hpab
            rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [harc1_bit, decide_eq_true_eq] at h1
              rw [harc2_bit, decide_eq_true_eq] at h2
              have hr1 := harc1_reach hx1.1 hx1.2 h1.1 h1.2
              have hch : H.Adj
                  ⟨⟨p.1, by omega⟩, (hmemT p.1 (by omega)).mpr ⟨by omega, by omega⟩⟩
                  ⟨⟨p.2, by omega⟩, (hmemT p.2 (by omega)).mpr ⟨by omega, by omega⟩⟩ :=
                adj_chord hp
              have hr2 := harc2_of_s2 hs2 h2
              exact (hr1.trans hch.reachable).trans hr2
            · rw [harc2_bit, decide_eq_true_eq] at h1
              rw [harc1_bit, decide_eq_true_eq] at h2
              have hr1 := harc1_reach hx1.1 hx1.2 h2.1 h2.2
              have hch : H.Adj
                  ⟨⟨p.2, by omega⟩, (hmemT p.2 (by omega)).mpr ⟨by omega, by omega⟩⟩
                  ⟨⟨p.1, by omega⟩, (hmemT p.1 (by omega)).mpr ⟨by omega, by omega⟩⟩ :=
                (adj_chord hp).symm
              have hr2 := harc2_of_s2 hs2 h1
              exact (hr1.trans hch.reachable).trans hr2
        · -- x is in arc2.
          have hx2 : x.val.val < a ∨ (b < x.val.val ∧ x.val.val < N) := by omega
          have harc2_nz : (arc2 != 0) = true := by
            have hbit : arc2.testBit x.val.val = true := by rw [harc2_bit, decide_eq_true hx2]
            simpa using ne_zero_of_testBit hbit
          by_cases hs2 : ((unpackSpokes N packed &&& arc2) != 0) = true
          · exact harc2_of_s2 hs2 hx2
          · have hs2f : ((unpackSpokes N packed &&& arc2) != 0) = false :=
              Bool.eq_false_iff.mpr hs2
            have hs1 : ((unpackSpokes N packed &&& arc1) != 0) = true := by
              rcases hsome_spoke with h | h
              · exact h
              · exact False.elim (hs2 h)
            have harc1_nz : (arc1 != 0) = true := by
              have hne : unpackSpokes N packed &&& arc1 ≠ 0 := by simpa using hs1
              obtain ⟨k, hk⟩ := exists_testBit_of_ne_zero hne
              rw [Nat.testBit_and, Bool.and_eq_true] at hk
              simpa using ne_zero_of_testBit hk.2
            rw [harc1_nz, harc2_nz, hs2f] at hpab
            simp only [Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
              List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hpab
            obtain ⟨p, hp, hcross⟩ := hpab
            rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [harc1_bit, decide_eq_true_eq] at h1
              rw [harc2_bit, decide_eq_true_eq] at h2
              have hr1 := harc2_reach hx2 h2
              have hch : H.Adj
                  ⟨⟨p.2, by omega⟩, (hmemT p.2 (by omega)).mpr ⟨by omega, by omega⟩⟩
                  ⟨⟨p.1, by omega⟩, (hmemT p.1 (by omega)).mpr ⟨by omega, by omega⟩⟩ :=
                (adj_chord hp).symm
              have hr2 := harc1_of_s1 hs1 h1.1 h1.2
              exact (hr1.trans hch.reachable).trans hr2
            · rw [harc2_bit, decide_eq_true_eq] at h1
              rw [harc1_bit, decide_eq_true_eq] at h2
              have hr1 := harc2_reach hx2 h1
              have hch : H.Adj
                  ⟨⟨p.1, by omega⟩, (hmemT p.1 (by omega)).mpr ⟨by omega, by omega⟩⟩
                  ⟨⟨p.2, by omega⟩, (hmemT p.2 (by omega)).mpr ⟨by omega, by omega⟩⟩ :=
                adj_chord hp
              have hr2 := harc1_of_s1 hs1 h2.1 h2.2
              exact (hr1.trans hch.reachable).trans hr2

end ThreeConnectivity

section EdgeCount

def paraEdgeCount (N packed : ℕ) : ℕ :=
  N + ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).length +
    (chosenChords N (unpackChords N packed)).length

private lemma finOfNat_val_of_lt {N a : ℕ} (ha : a < N + 1) :
    (Fin.ofNat (N + 1) a).val = a := by
  simp [Fin.ofNat, Nat.mod_eq_of_lt ha]

theorem paraGraph_edgeCount (N packed : ℕ) (hN : 3 ≤ N) :
    (paraGraph N packed).edgeSet.ncard = paraEdgeCount N packed := by
  let cycList : List (Sym2 (Fin (N + 1))) :=
    (List.range N).map fun i => s(Fin.ofNat (N + 1) i, Fin.ofNat (N + 1) ((i + 1) % N))
  let spkList : List (Sym2 (Fin (N + 1))) :=
    ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).map fun i =>
      s(Fin.ofNat (N + 1) i, Fin.ofNat (N + 1) N)
  let chdList : List (Sym2 (Fin (N + 1))) :=
    (chosenChords N (unpackChords N packed)).map fun p =>
      s(Fin.ofNat (N + 1) p.1, Fin.ofNat (N + 1) p.2)
  have hcyc_nd : cycList.Nodup := by
    refine (List.nodup_range (n := N)).map_on ?_
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have hi1 : (i + 1) % N < N := Nat.mod_lt _ (by omega)
    have hj1 : (j + 1) % N < N := Nat.mod_lt _ (by omega)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congr_arg Fin.val h1
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at this
      exact this
    · have hv1 := congr_arg Fin.val h1
      have hv2 := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at hv1 hv2
      have hmod_eq : ∀ x, x < N → (x + 1) % N = if x + 1 < N then x + 1 else 0 := by
        intro x hx
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : x + 1 = N := by omega
          rw [this, Nat.mod_self]
      rw [hmod_eq j hj] at hv1
      rw [hmod_eq i hi] at hv2
      split_ifs at hv1 hv2 <;> omega
  have hspk_nd : spkList.Nodup := by
    refine ((List.nodup_range (n := N)).filter _).map_on ?_
    intro i hi j hj heq
    simp only [List.mem_filter, List.mem_range] at hi hj
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congr_arg Fin.val h1
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at this
      exact this
    · have := congr_arg Fin.val h1
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at this
      omega
  have hchd_nd : chdList.Nodup := by
    refine (nodup_chosenChords N (unpackChords N packed)).map_on ?_
    intro p hp q hq heq
    have hp' := mem_chosenChords_prop hp
    have hq' := mem_chosenChords_prop hq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 := congr_arg Fin.val h1
      have hv2 := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at hv1 hv2
      exact Prod.ext hv1 hv2
    · have hv1 := congr_arg Fin.val h1
      have hv2 := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at hv1 hv2
      omega
  have hdisj_cs : ∀ e ∈ cycList, e ∉ spkList := by
    intro e hc hs
    simp only [cycList, spkList, List.mem_map, List.mem_range, List.mem_filter] at hc hs
    rcases hc with ⟨i, hi, rfl⟩
    rcases hs with ⟨j, ⟨hj, _⟩, heq⟩
    have hi1 : (i + 1) % N < N := Nat.mod_lt _ (by omega)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · have := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at this
      omega
    · have := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at this
      omega
  have hdisj_cc : ∀ e ∈ cycList, e ∉ chdList := by
    intro e hc hd
    simp only [cycList, chdList, List.mem_map, List.mem_range] at hc hd
    rcases hc with ⟨i, hi, rfl⟩
    rcases hd with ⟨p, hp, heq⟩
    have hp' := mem_chosenChords_prop hp
    have hi1 : (i + 1) % N < N := Nat.mod_lt _ (by omega)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 := congr_arg Fin.val h1
      have hv2 := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at hv1 hv2
      rw [← hv1] at hv2
      have : p.1 + 1 < N := by omega
      rw [Nat.mod_eq_of_lt this] at hv2
      omega
    · have hv1 := congr_arg Fin.val h1
      have hv2 := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at hv1 hv2
      rw [← hv2] at hv1
      by_cases hp2 : p.2 + 1 < N
      · rw [Nat.mod_eq_of_lt hp2] at hv1; omega
      · have hp2N : p.2 = N - 1 := by omega
        have : (p.2 + 1) % N = 0 := by
          have : p.2 + 1 = N := by omega
          rw [this, Nat.mod_self]
        rw [this] at hv1
        exact hp'.2.2.2 ⟨hv1, hp2N⟩
  have hdisj_sc : ∀ e ∈ spkList, e ∉ chdList := by
    intro e hs hd
    simp only [spkList, chdList, List.mem_map, List.mem_filter, List.mem_range] at hs hd
    rcases hs with ⟨i, ⟨hi, _⟩, rfl⟩
    rcases hd with ⟨p, hp, heq⟩
    have hp' := mem_chosenChords_prop hp
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := congr_arg Fin.val h2
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at this
      omega
    · have := congr_arg Fin.val h1
      rw [finOfNat_val_of_lt (by omega), finOfNat_val_of_lt (by omega)] at this
      omega
  have hall_nd : (cycList ++ spkList ++ chdList).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hcyc_nd, hspk_nd, fun a ha b hb h => hdisj_cs a ha (h ▸ hb)⟩, hchd_nd, ?_⟩
    intro e he b hb h
    rw [List.mem_append] at he
    rcases he with hc | hs
    · exact hdisj_cc e hc (h ▸ hb)
    · exact hdisj_sc e hs (h ▸ hb)
  have hedge_eq : (paraGraph N packed).edgeFinset = (cycList ++ spkList ++ chdList).toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset]
      change paraAdjBool N packed u.val w.val = true ↔ _
      unfold paraAdjBool isCycleEdge isSpokeEdge isChordEdge
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true,
        beq_iff_eq, List.mem_append]
      constructor
      · rintro ((⟨hu, hw, _, hstep | hstep⟩ | (⟨⟨hu, hw⟩, hsp⟩ | ⟨⟨hw, hu⟩, hsp⟩)) | ⟨p, hp, hpeq⟩)
        · left; left
          simp only [cycList, List.mem_map, List.mem_range]
          refine ⟨u.val, hu, ?_⟩
          rw [Sym2.eq_iff]
          left
          exact ⟨Fin.ext (finOfNat_val_of_lt (by omega)),
                 Fin.ext (by rw [finOfNat_val_of_lt (by omega), ← hstep])⟩
        · left; left
          simp only [cycList, List.mem_map, List.mem_range]
          refine ⟨w.val, hw, ?_⟩
          rw [Sym2.eq_iff]
          right
          exact ⟨Fin.ext (finOfNat_val_of_lt (by omega)),
                 Fin.ext (by rw [finOfNat_val_of_lt (by omega), ← hstep])⟩
        · left; right
          simp only [spkList, List.mem_map, List.mem_filter, List.mem_range]
          refine ⟨u.val, ⟨hu, hsp⟩, ?_⟩
          rw [Sym2.eq_iff]
          left
          exact ⟨Fin.ext (finOfNat_val_of_lt (by omega)),
                 Fin.ext (by rw [finOfNat_val_of_lt (by omega), hw])⟩
        · left; right
          simp only [spkList, List.mem_map, List.mem_filter, List.mem_range]
          refine ⟨w.val, ⟨hw, hsp⟩, ?_⟩
          rw [Sym2.eq_iff]
          right
          exact ⟨Fin.ext (finOfNat_val_of_lt (by omega)),
                 Fin.ext (by rw [finOfNat_val_of_lt (by omega), hu])⟩
        · right
          simp only [chdList, List.mem_map]
          have hp' := mem_chosenChords_prop hp
          refine ⟨p, hp, ?_⟩
          rw [Sym2.eq_iff]
          rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨Fin.ext (by rw [finOfNat_val_of_lt (by omega), h1]),
                   Fin.ext (by rw [finOfNat_val_of_lt (by omega), h2])⟩
          · right
            exact ⟨Fin.ext (by rw [finOfNat_val_of_lt (by omega), h1]),
                   Fin.ext (by rw [finOfNat_val_of_lt (by omega), h2])⟩
      · rintro ((hc | hs) | hd)
        · left; left
          simp only [cycList, List.mem_map, List.mem_range] at hc
          rcases hc with ⟨i, hi, heq⟩
          have hi1 : (i + 1) % N < N := Nat.mod_lt _ (by omega)
          have hne_i : i ≠ (i + 1) % N := by
            by_cases hlt : i + 1 < N
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · have hiN : i = N - 1 := by omega
              have : (i + 1) % N = 0 := by
                have : i + 1 = N := by omega
                rw [this, Nat.mod_self]
              rw [this]; omega
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv1 := congr_arg Fin.val h1
            have hv2 := congr_arg Fin.val h2
            rw [finOfNat_val_of_lt (by omega)] at hv1 hv2
            rw [← hv1, ← hv2]
            exact ⟨hi, hi1, hne_i, Or.inl rfl⟩
          · have hv1 := congr_arg Fin.val h1
            have hv2 := congr_arg Fin.val h2
            rw [finOfNat_val_of_lt (by omega)] at hv1 hv2
            rw [← hv1, ← hv2]
            exact ⟨hi1, hi, hne_i.symm, Or.inr rfl⟩
        · left; right
          simp only [spkList, List.mem_map, List.mem_filter, List.mem_range] at hs
          rcases hs with ⟨i, ⟨hi, hsp⟩, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv1 := congr_arg Fin.val h1
            have hv2 := congr_arg Fin.val h2
            rw [finOfNat_val_of_lt (by omega)] at hv1 hv2
            rw [← hv1, ← hv2]
            exact Or.inl ⟨⟨hi, rfl⟩, hsp⟩
          · have hv1 := congr_arg Fin.val h1
            have hv2 := congr_arg Fin.val h2
            rw [finOfNat_val_of_lt (by omega)] at hv1 hv2
            rw [← hv1, ← hv2]
            exact Or.inr ⟨⟨hi, rfl⟩, hsp⟩
        · right
          simp only [chdList, List.mem_map] at hd
          rcases hd with ⟨p, hp, heq⟩
          have hp' := mem_chosenChords_prop hp
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv1 := congr_arg Fin.val h1
            have hv2 := congr_arg Fin.val h2
            rw [finOfNat_val_of_lt (by omega)] at hv1 hv2
            exact ⟨p, hp, Or.inl ⟨hv1, hv2⟩⟩
          · have hv1 := congr_arg Fin.val h1
            have hv2 := congr_arg Fin.val h2
            rw [finOfNat_val_of_lt (by omega)] at hv1 hv2
            exact ⟨p, hp, Or.inr ⟨hv1, hv2⟩⟩
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hedge_eq,
      List.toFinset_card_of_nodup hall_nd]
  simp [cycList, spkList, chdList, paraEdgeCount, Nat.add_assoc]

end EdgeCount

section FastPara

theorem paraAdjList_length (N packed : ℕ) : (paraAdjList N packed).length = N + 1 := by
  simp [paraAdjList]

def pickBits {α : Type} : ℕ → List α → List α
  | _, [] => []
  | c, x :: xs =>
    if c == 0 then []
    else if c % 2 == 1 then x :: pickBits (c / 2) xs
    else pickBits (c / 2) xs

private lemma pickBits_eq_zipIdx_filterMap {α : Type} (c : ℕ) (xs : List α) (k : ℕ) :
    pickBits (c >>> k) xs =
      (xs.zipIdx k).filterMap (fun p => if c.testBit p.2 then some p.1 else none) := by
  induction xs generalizing k with
  | nil => simp [pickBits]
  | cons x xs ih =>
    unfold pickBits
    by_cases hc : c >>> k = 0
    · have hzero : ∀ i, k ≤ i → c.testBit i = false := by
        intro i hi
        have h1 : (c >>> k).testBit (i - k) = c.testBit (k + (i - k)) :=
          Nat.testBit_shiftRight c
        rw [Nat.add_sub_cancel' hi, hc] at h1
        simpa using h1.symm
      have hfm : ((x :: xs).zipIdx k).filterMap
          (fun p => if c.testBit p.2 then some p.1 else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro p hp
        have hge : k ≤ p.2 := by
          have := List.mem_zipIdx hp
          omega
        simp [hzero p.2 hge]
      rw [hfm]
      simp [hc]
    · have hc' : (c >>> k == 0) = false := beq_false_of_ne hc
      rw [hc']
      simp only [Bool.false_eq_true, ↓reduceIte, List.zipIdx_cons, List.filterMap_cons]
      have hdiv : (c >>> k) / 2 = c >>> (k + 1) := by
        rw [Nat.shiftRight_succ]
      have hbit : ((c >>> k) % 2 == 1) = c.testBit k := by
        have h1 : (c >>> k).testBit 0 = c.testBit (k + 0) := Nat.testBit_shiftRight c
        rw [Nat.add_zero, Nat.testBit_zero] at h1
        rw [← h1]
        by_cases hm : (c >>> k) % 2 = 1
        · simp [hm]
        · simp [beq_false_of_ne hm, hm]
      rw [hdiv, hbit, ih (k + 1)]
      cases c.testBit k <;> simp

lemma pickBits_eq_chosenChords (N chords : ℕ) :
    pickBits chords (chordPairs N) = chosenChords N chords := by
  simpa [chosenChords] using pickBits_eq_zipIdx_filterMap chords (chordPairs N) 0

private def pop4P (n : ℕ) : ℕ :=
  match n % 16 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def pop12P (x : ℕ) : ℕ :=
  pop4P x + pop4P (x >>> 4) + pop4P (x >>> 8)

private lemma pop4P_eq_filter (x : ℕ) :
    pop4P x = ((List.range 4).filter fun i => x.testBit i).length := by
  have hmod : ∀ i ∈ List.range 4, x.testBit i = (x % 16).testBit i := by
    intro i hi
    rw [List.mem_range] at hi
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    rw [h16, Nat.testBit_mod_two_pow]
    simp [hi]
  have hf : (List.range 4).filter (fun i => x.testBit i) =
      (List.range 4).filter (fun i => (x % 16).testBit i) :=
    List.filter_congr hmod
  rw [hf]
  have hlt : x % 16 < 16 := Nat.mod_lt x (by decide)
  unfold pop4P
  generalize x % 16 = r at hlt ⊢
  interval_cases r <;> decide

private lemma filter_range_shift (x k m : ℕ) :
    ((List.range m).filter fun i => (x >>> k).testBit i).length =
      ((List.range m).filter fun i => x.testBit (k + i)).length := by
  congr 1
  refine List.filter_congr fun i _ => ?_
  exact Nat.testBit_shiftRight x

private lemma filter_range_add (p : ℕ → Bool) (a b : ℕ) :
    ((List.range (a + b)).filter p).length =
      ((List.range a).filter p).length + ((List.range b).filter fun i => p (a + i)).length := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

lemma pop12P_eq_filter_range {N x : ℕ} (hN : N ≤ 12) (hx : x < 2 ^ N) :
    pop12P x = ((List.range N).filter fun i => x.testBit i).length := by
  have h12 : pop12P x = ((List.range 12).filter fun i => x.testBit i).length := by
    unfold pop12P
    rw [pop4P_eq_filter, pop4P_eq_filter, pop4P_eq_filter,
      filter_range_shift, filter_range_shift]
    have h1 := filter_range_add (fun i => x.testBit i) 4 8
    have h2 := filter_range_add (fun i => x.testBit (4 + i)) 4 4
    have h3 : ((List.range 4).filter fun i => x.testBit (4 + (4 + i))).length =
        ((List.range 4).filter fun i => x.testBit (8 + i)).length := rfl
    change _ = ((List.range (4 + 8)).filter fun i => x.testBit i).length
    rw [h1]
    change _ = _ + ((List.range (4 + 4)).filter fun i => x.testBit (4 + i)).length
    rw [h2, h3]
    omega
  rw [h12]
  have hsplit := filter_range_add (fun i => x.testBit i) N (12 - N)
  rw [Nat.add_sub_cancel' hN] at hsplit
  rw [hsplit]
  have hhi : (List.range (12 - N)).filter (fun i => x.testBit (N + i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i _
    have hlt : x < 2 ^ (N + i) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]
  simp [hhi]

def arcPairOK (spokes : ℕ) (chords : List (ℕ × ℕ)) (ar : ℕ × ℕ) : Bool :=
  let arc1 := ar.1
  let arc2 := ar.2
  let s1 := (spokes &&& arc1) != 0
  let s2 := (spokes &&& arc2) != 0
  if arc1 != 0 && arc2 != 0 then
    if s1 && s2 then true
    else chords.any fun p =>
      (arc1.testBit p.1 && arc2.testBit p.2) || (arc2.testBit p.1 && arc1.testBit p.2)
  else if arc1 != 0 then s1
  else if arc2 != 0 then s2
  else true

def arcPairs (N : ℕ) : List (ℕ × ℕ) :=
  let fullMask := (1 <<< N) - 1
  (List.range N).flatMap fun a =>
    (List.range (N - (a + 1))).map fun d =>
      let b := a + 1 + d
      let arc1 := ((1 <<< b) - 1) ^^^ ((1 <<< (a + 1)) - 1)
      let arc2 := ((fullMask ^^^ arc1) ^^^ (1 <<< a)) ^^^ (1 <<< b)
      (arc1, arc2)

private lemma arcPairs_all_eq (N spokes : ℕ) (chords : List (ℕ × ℕ)) :
    (arcPairs N).all (arcPairOK spokes chords) =
      (List.range N).all fun a =>
        (List.range (N - (a + 1))).all fun d =>
          pair3ConnOK ((1 <<< N) - 1) spokes chords a (a + 1 + d) := by
  unfold arcPairs
  rw [List.all_flatMap]
  congr 1; funext a
  rw [List.all_map]
  rfl

def rimBase (N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range N).map fun u =>
    (u, (1 <<< ((u + 1) % N)) ||| (1 <<< ((u + N - 1) % N)), 1 <<< u)

def paraAdjFast (rb : List (ℕ × ℕ × ℕ)) (apexBit spokes : ℕ) (chords : List (ℕ × ℕ)) : List ℕ :=
  (rb.map fun t =>
    let u := t.1
    let m0 := t.2.1
    let m1 := if (spokes &&& t.2.2) != 0 then m0 ||| apexBit else m0
    chords.foldl (fun acc p =>
      if p.1 == u then acc ||| (1 <<< p.2)
      else if p.2 == u then acc ||| (1 <<< p.1)
      else acc) m1) ++ [spokes]

private lemma and_one_shiftLeft_bne_zero (x u : ℕ) :
    ((x &&& (1 <<< u)) != 0) = x.testBit u := by
  cases h : x.testBit u with
  | false =>
    have hz : x &&& (1 <<< u) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_shiftLeft]
      by_cases hi : i = u
      · subst hi; simp [h]
      · by_cases hlt : u ≤ i
        · have hpos : 1 ≤ i - u := by omega
          have h1 : (1 : ℕ) < 2 ^ (i - u) :=
            lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hpos)
          have hne : (1 : ℕ).testBit (i - u) = false := Nat.testBit_eq_false_of_lt h1
          simp [hlt, hne]
        · simp [hlt]
    rw [hz]
    rfl
  | true =>
    have hne : x &&& (1 <<< u) ≠ 0 := by
      intro hz
      have htb := congrArg (fun n => n.testBit u) hz
      rw [Nat.testBit_and, Nat.testBit_shiftLeft] at htb
      simp [h] at htb
    simp [hne]

lemma paraAdjFast_eq_paraAdjList (N packed : ℕ) :
    paraAdjFast (rimBase N) (1 <<< N) (unpackSpokes N packed)
      (chosenChords N (unpackChords N packed)) = paraAdjList N packed := by
  unfold paraAdjFast rimBase paraAdjList
  rw [List.range_succ, List.map_append, List.map_singleton, List.map_map]
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine List.map_congr_left fun u hu => ?_
  rw [List.mem_range] at hu
  have hne : (u == N) = false := beq_false_of_ne (by omega)
  simp only [Function.comp_apply, hne, Bool.false_eq_true, ↓reduceIte, and_one_shiftLeft_bne_zero]

def paraCheckFast (N targetEdges twoPowN apexBit : ℕ)
    (cp : List (ℕ × ℕ)) (ap : List (ℕ × ℕ)) (rb : List (ℕ × ℕ × ℕ))
    (packed : ℕ) : Option (List ℕ) :=
  let spokes := packed % twoPowN
  let chords := pickBits (packed / twoPowN) cp
  let nSpokes := pop12P spokes
  if N + nSpokes + chords.length == targetEdges &&
      Nat.ble 3 nSpokes &&
      noCrossing chords &&
      ap.all (arcPairOK spokes chords) then
    some (paraAdjFast rb apexBit spokes chords)
  else none

theorem paraCheckFast_sound (N targetEdges : ℕ) (hN3 : 3 ≤ N) (hN12 : N ≤ 12) (packed : ℕ)
    (adj : List ℕ)
    (h : paraCheckFast N targetEdges (2 ^ N) (1 <<< N) (chordPairs N) (arcPairs N) (rimBase N)
      packed = some adj) :
    ThreeConnected (paraGraph N packed) ∧ HasPlaneDrawing (paraGraph N packed) ∧
      (paraGraph N packed).edgeSet.ncard = targetEdges ∧ adj = paraAdjList N packed := by
  unfold paraCheckFast at h
  simp only [pickBits_eq_chosenChords] at h
  have hsp_lt : packed % (2 ^ N) < 2 ^ N := Nat.mod_lt packed (Nat.two_pow_pos N)
  have hpop : pop12P (packed % (2 ^ N)) =
      ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).length :=
    pop12P_eq_filter_range hN12 hsp_lt
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hcond
    obtain ⟨⟨⟨he, h3sp⟩, hnc⟩, hap⟩ := hcond
    have hch_ok : paraChordsOK N packed = true := by
      simpa [paraChordsOK, unpackChords] using hnc
    have h3c_ok : para3ConnOK N packed = true := by
      unfold para3ConnOK
      have hb3 : Nat.ble 3 N = true := Nat.ble_eq.mpr hN3
      have hb3s : Nat.ble 3
          ((List.range N).filter fun i => (unpackSpokes N packed).testBit i).length = true := by
        rw [← hpop]
        exact Nat.ble_eq.mpr h3sp
      simp only [hb3, hb3s, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← arcPairs_all_eq]
      exact hap
    refine ⟨paraGraph_threeConnected N packed hN3 h3c_ok,
      paraGraph_hasPlaneDrawing N packed hN3 hch_ok, ?_, ?_⟩
    · rw [paraGraph_edgeCount N packed hN3]
      unfold paraEdgeCount
      rw [← hpop]
      exact he
    · rw [← h]
      exact paraAdjFast_eq_paraAdjList N packed
  · cases h

end FastPara

end OMA.Mo458525Para


namespace OMA.Mo458525Int

/-!
Fast computable bit-packed graph representation, integer straight-line plane drawing checker,
bitmask BFS 3-connectivity checker, and exact edge count theorems for `decide +kernel`.
-/

/-! ### Section 0: Bitmask arithmetic helpers -/

private theorem add_eq_lor_of_disjoint :
    ∀ a b : ℕ, (∀ i : ℕ, ¬(a.testBit i = true ∧ b.testBit i = true)) → a + b = a ||| b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hdisj
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have hdiv_lt : a / 2 < a := Nat.div_lt_self ha_pos (by omega)
      have hdiv_disj : ∀ i, ¬((a / 2).testBit i = true ∧ (b / 2).testBit i = true) := by
        intro i ⟨h1, h2⟩
        rw [Nat.testBit_div_two] at h1 h2
        exact hdisj (i + 1) ⟨h1, h2⟩
      have hrec := ih (a / 2) hdiv_lt (b / 2) hdiv_disj
      have h0 : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
        intro ⟨h1, h2⟩
        apply hdisj 0
        simp [Nat.testBit_zero, h1, h2]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [Nat.testBit_lor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
        · have : (a + b) % 2 = 0 := by omega
          simp [ha2, hb2, this]
        · have : (a + b) % 2 = 1 := by omega
          simp [ha2, hb2, this]
        · have : (a + b) % 2 = 1 := by omega
          simp [ha2, hb2, this]
        · exact False.elim (h0 ⟨ha2, hb2⟩)
      | succ k =>
        rw [Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hsum_div : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hsum_div, hrec, Nat.testBit_lor]

private theorem testBit_add_of_disjoint {a b : ℕ}
    (h : ∀ i : ℕ, ¬(a.testBit i = true ∧ b.testBit i = true)) (i : ℕ) :
    (a + b).testBit i = (a.testBit i || b.testBit i) := by
  rw [add_eq_lor_of_disjoint a b h, Nat.testBit_lor]

private theorem sub_eq_xor_of_submask {a b : ℕ}
    (h : ∀ i : ℕ, b.testBit i = true → a.testBit i = true) : a - b = a ^^^ b := by
  have hdisj : ∀ i, ¬((a ^^^ b).testBit i = true ∧ b.testBit i = true) := by
    intro i ⟨h1, h2⟩
    rw [Nat.testBit_xor] at h1
    have ha := h i h2
    simp [ha, h2] at h1
  have hsum : (a ^^^ b) + b = a := by
    rw [add_eq_lor_of_disjoint (a ^^^ b) b hdisj]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor, Nat.testBit_xor]
    cases ha : a.testBit i <;> cases hb : b.testBit i
    · rfl
    · exact absurd (h i hb) (by simp [ha])
    · rfl
    · rfl
  omega

private theorem testBit_sub_of_submask {a b : ℕ}
    (h : ∀ i : ℕ, b.testBit i = true → a.testBit i = true) (i : ℕ) :
    (a - b).testBit i = (a.testBit i && !b.testBit i) := by
  rw [sub_eq_xor_of_submask h, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i
  · rfl
  · exact absurd (h i hb) (by simp [ha])
  · rfl
  · rfl

private theorem testBit_add_two_pow_of_bound {a i : ℕ}
    (ha : ∀ k, i ≤ k → a.testBit k = false) (w : ℕ) :
    (a + 2 ^ i).testBit w = (a.testBit w || decide (i = w)) := by
  have hdisj : ∀ k, ¬(a.testBit k = true ∧ (2 ^ i).testBit k = true) := by
    intro k ⟨h1, h2⟩
    rw [Nat.testBit_two_pow] at h2
    have hik : i = k := of_decide_eq_true h2
    subst hik
    have hf := ha i le_rfl
    simp [hf] at h1
  rw [testBit_add_of_disjoint hdisj w, Nat.testBit_two_pow]

private theorem testBit_add_mul_two_pow_of_bound {a b s : ℕ}
    (ha : ∀ k, s ≤ k → a.testBit k = false) (w : ℕ) :
    (a + b * 2 ^ s).testBit w = (a.testBit w || (decide (s ≤ w) && b.testBit (w - s))) := by
  have hdisj : ∀ k, ¬(a.testBit k = true ∧ (b * 2 ^ s).testBit k = true) := by
    intro k ⟨h1, h2⟩
    rw [Nat.testBit_mul_two_pow] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hf := ha k h2.1
    simp [hf] at h1
  rw [testBit_add_of_disjoint hdisj w, Nat.testBit_mul_two_pow]

/-! ### Section 1: Bit-packing & graph definitions -/

def upperPairs (v : ℕ) : List (ℕ × ℕ) :=
  (List.range v).flatMap fun i =>
    ((List.range v).filter fun j => i < j).map fun j => (i, j)

def maskEdges (v mask : ℕ) : List (ℕ × ℕ) :=
  (upperPairs v).zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none

def pairIdxBase (v i : ℕ) : ℕ :=
  i * (2 * v - i - 1) / 2

def pairIdx (v i j : ℕ) : ℕ :=
  pairIdxBase v i + (j - i - 1)

def addLower (bitI : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, row =>
    if row.beq 0 then a :: rest
    else
      let a' := if (row % 2).beq 1 then a + bitI else a
      a' :: addLower bitI rest (row / 2)

def maskAdjLoop : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, _, lows => lows
  | _ + 1, _, _, _, [] => []
  | rem + 1, bitI, powRem, m, low :: rest =>
    let row := m % powRem
    let m' := m / powRem
    let bitNext := bitI + bitI
    let entry := low + row * bitNext
    let rest' := addLower bitI rest row
    entry :: maskAdjLoop rem bitNext (powRem / 2) m' rest'

def maskAdjList (v mask : ℕ) : List ℕ :=
  match v with
  | 0 => []
  | v' + 1 => maskAdjLoop v' 1 (2 ^ v') mask (List.replicate (v' + 1) 0)

def maskGraph (v mask : ℕ) : SimpleGraph (Fin v) where
  Adj u w :=
    (u.val < w.val ∧ mask.testBit (pairIdx v u.val w.val) = true) ∨
    (w.val < u.val ∧ mask.testBit (pairIdx v w.val u.val) = true)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

instance (v mask : ℕ) : DecidableRel (maskGraph v mask).Adj :=
  fun u w =>
    inferInstanceAs (Decidable (
      (u.val < w.val ∧ mask.testBit (pairIdx v u.val w.val) = true) ∨
      (w.val < u.val ∧ mask.testBit (pairIdx v w.val u.val) = true)))

private theorem pairIdxBase_succ {v i : ℕ} (hi : i < v) :
    pairIdxBase v (i + 1) = pairIdxBase v i + (v - 1 - i) := by
  unfold pairIdxBase
  set a := v - 1 - i
  have hv : v = i + 1 + a := by omega
  have h1 : 2 * v - i - 1 = i + 1 + 2 * a := by omega
  have h2 : 2 * v - (i + 1) - 1 = i + 2 * a := by omega
  rw [h1, h2]
  have hmul : (i + 1) * (i + 2 * a) = i * (i + 1 + 2 * a) + 2 * a := by ring
  rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private theorem addLower_length (bitI : ℕ) (l : List ℕ) (row : ℕ) :
    (addLower bitI l row).length = l.length := by
  induction l generalizing row with
  | nil => rfl
  | cons a rest ih =>
    unfold addLower
    by_cases h0 : row.beq 0 = true
    · simp [h0]
    · simp [h0, ih]

private theorem addLower_getD (bitI : ℕ) (l : List ℕ) (row d : ℕ) (hd : d < l.length) :
    (addLower bitI l row).getD d 0 =
      if row.testBit d = true then l.getD d 0 + bitI else l.getD d 0 := by
  induction l generalizing row d with
  | nil => simp at hd
  | cons a rest ih =>
    unfold addLower
    by_cases h0 : row.beq 0 = true
    · have hr0 : row = 0 := Nat.eq_of_beq_eq_true h0
      subst hr0
      simp
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      cases d with
      | zero =>
        simp only [List.getD_cons_zero, Nat.testBit_zero]
        by_cases hm : row % 2 = 1
        · simp [hm]
        · have hbeq : (row % 2).beq 1 = false := by
            cases hb : (row % 2).beq 1
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) hm
          simp [hm, hbeq]
      | succ d' =>
        simp only [List.getD_cons_succ, Nat.testBit_succ]
        exact ih (row / 2) d' (by simpa using hd)

private theorem maskAdjLoop_spec (v mask : ℕ) :
    ∀ (rem i m : ℕ) (lows : List ℕ),
      i + rem + 1 = v →
      lows.length = rem + 1 →
      m = mask / 2 ^ (pairIdxBase v i) →
      (∀ d < rem + 1, ∀ w : ℕ,
        (lows.getD d 0).testBit w = true ↔
          w < i ∧ mask.testBit (pairIdx v w (i + d)) = true) →
      ∀ d < rem + 1, ∀ w : ℕ,
        ((maskAdjLoop rem (2 ^ i) (2 ^ rem) m lows).getD d 0).testBit w = true ↔
          (w < i + d ∧ mask.testBit (pairIdx v w (i + d)) = true) ∨
          (i + d < w ∧ w < v ∧ mask.testBit (pairIdx v (i + d) w) = true) := by
  intro rem
  induction rem with
  | zero =>
    intro i m lows hi hlen _ hlows d hd w
    have hd0 : d = 0 := by omega
    subst hd0
    simp only [maskAdjLoop, Nat.add_zero]
    rw [hlows 0 (by omega) w]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1, h2, _⟩)
      · exact h
      · omega
  | succ rem' ih =>
    intro i m lows hi hlen hm hlows d hd w
    cases lows with
    | nil => simp at hlen
    | cons low rest =>
      have hrest_len : rest.length = rem' + 1 := by simpa using hlen
      have hlow_bound : ∀ k, i ≤ k → low.testBit k = false := by
        intro k hk
        cases htb : low.testBit k
        · rfl
        · have := (hlows 0 (by omega) k).mp (by simpa using htb)
          omega
      have hlow_bound1 : ∀ k, i + 1 ≤ k → low.testBit k = false :=
        fun k hk => hlow_bound k (by omega)
      have hpow_half : 2 ^ (rem' + 1) / 2 = 2 ^ rem' := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 2)]
      have hbit_next : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by
        rw [Nat.pow_succ]; omega
      simp only [maskAdjLoop, hpow_half, hbit_next]
      cases d with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        rw [testBit_add_mul_two_pow_of_bound hlow_bound1 w]
        rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        rw [hm, Nat.testBit_div_two_pow]
        have hlow0 : low.testBit w = true ↔ w < i ∧ mask.testBit (pairIdx v w i) = true := by
          simpa using hlows 0 (by omega) w
        rw [hlow0]
        constructor
        · rintro (h | ⟨hw1, hw2, htb⟩)
          · exact Or.inl h
          · right
            refine ⟨by omega, by omega, ?_⟩
            have hidx : w - (i + 1) + pairIdxBase v i = pairIdx v i w := by
              unfold pairIdx; omega
            rwa [← hidx]
        · rintro (h | ⟨hw1, hw2, htb⟩)
          · exact Or.inl h
          · right
            refine ⟨by omega, by omega, ?_⟩
            have hidx : w - (i + 1) + pairIdxBase v i = pairIdx v i w := by
              unfold pairIdx; omega
            rwa [hidx]
      | succ d' =>
        simp only [List.getD_cons_succ]
        have hrest'_len : (addLower (2 ^ i) rest (m % 2 ^ (rem' + 1))).length = rem' + 1 := by
          rw [addLower_length, hrest_len]
        have hm' : m / 2 ^ (rem' + 1) = mask / 2 ^ (pairIdxBase v (i + 1)) := by
          rw [hm, Nat.div_div_eq_div_mul, ← Nat.pow_add]
          have hbase : pairIdxBase v (i + 1) = pairIdxBase v i + (rem' + 1) := by
            have := pairIdxBase_succ (v := v) (i := i) (by omega)
            have : v - 1 - i = rem' + 1 := by omega
            omega
          rw [hbase]
        have hlows' : ∀ d0 < rem' + 1, ∀ w0 : ℕ,
            ((addLower (2 ^ i) rest (m % 2 ^ (rem' + 1))).getD d0 0).testBit w0 = true ↔
              w0 < i + 1 ∧ mask.testBit (pairIdx v w0 (i + 1 + d0)) = true := by
          intro d0 hd0 w0
          rw [addLower_getD (2 ^ i) rest (m % 2 ^ (rem' + 1)) d0 (by omega)]
          have hrest_d0 : ∀ k, (rest.getD d0 0).testBit k = true ↔
              k < i ∧ mask.testBit (pairIdx v k (i + (d0 + 1))) = true := by
            intro k
            simpa [List.getD_cons_succ] using hlows (d0 + 1) (by omega) k
          have hrest_bound : ∀ k, i ≤ k → (rest.getD d0 0).testBit k = false := by
            intro k hk
            cases htb : (rest.getD d0 0).testBit k
            · rfl
            · have := (hrest_d0 k).mp htb
              omega
          have hrow_bit : (m % 2 ^ (rem' + 1)).testBit d0 = true ↔
              mask.testBit (pairIdx v i (i + 1 + d0)) = true := by
            rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, hm,
              Nat.testBit_div_two_pow]
            have hidx : d0 + pairIdxBase v i = pairIdx v i (i + 1 + d0) := by
              unfold pairIdx; omega
            rw [hidx]
            exact ⟨fun h => h.2, fun h => ⟨hd0, h⟩⟩
          by_cases hrb : (m % 2 ^ (rem' + 1)).testBit d0 = true
          · simp only [hrb, ↓reduceIte]
            rw [testBit_add_two_pow_of_bound hrest_bound w0, Bool.or_eq_true, decide_eq_true_eq,
              hrest_d0 w0]
            have hmb := hrow_bit.mp hrb
            constructor
            · rintro (⟨h1, h2⟩ | rfl)
              · refine ⟨by omega, ?_⟩
                have : i + 1 + d0 = i + (d0 + 1) := by omega
                rwa [this]
              · exact ⟨by omega, hmb⟩
            · rintro ⟨hw0, htb⟩
              by_cases hwi : w0 = i
              · exact Or.inr hwi.symm
              · left
                refine ⟨by omega, ?_⟩
                have : i + (d0 + 1) = i + 1 + d0 := by omega
                rwa [this]
          · have hrb' : (m % 2 ^ (rem' + 1)).testBit d0 = false :=
              Bool.eq_false_iff.mpr hrb
            simp only [hrb', Bool.false_eq_true, ↓reduceIte]
            rw [hrest_d0 w0]
            have hnb : ¬(mask.testBit (pairIdx v i (i + 1 + d0)) = true) :=
              fun h => hrb (hrow_bit.mpr h)
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨by omega, ?_⟩
              have : i + 1 + d0 = i + (d0 + 1) := by omega
              rwa [this]
            · rintro ⟨hw0, htb⟩
              by_cases hwi : w0 = i
              · subst hwi; exact False.elim (hnb htb)
              · refine ⟨by omega, ?_⟩
                have : i + (d0 + 1) = i + 1 + d0 := by omega
                rwa [this]
        have hstep := ih (i + 1) (m / 2 ^ (rem' + 1))
          (addLower (2 ^ i) rest (m % 2 ^ (rem' + 1)))
          (by omega) hrest'_len hm' hlows' d' (by omega) w
        have heq : i + 1 + d' = i + (d' + 1) := by omega
        rwa [heq] at hstep

private theorem maskAdjList_testBit_iff (v mask : ℕ) (u : Fin v) (w : ℕ) :
    ((maskAdjList v mask).getD u.val 0).testBit w = true ↔
      (w < u.val ∧ mask.testBit (pairIdx v w u.val) = true) ∨
      (u.val < w ∧ w < v ∧ mask.testBit (pairIdx v u.val w) = true) := by
  cases v with
  | zero => exact Fin.elim0 u
  | succ v' =>
    have hlows : ∀ d < v' + 1, ∀ w0 : ℕ,
        ((List.replicate (v' + 1) 0).getD d 0).testBit w0 = true ↔
          w0 < 0 ∧ mask.testBit (pairIdx (v' + 1) w0 (0 + d)) = true := by
      intro d hd w0
      have hget : (List.replicate (v' + 1) 0).getD d 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hd]
      rw [hget]
      simp
    have h := maskAdjLoop_spec (v' + 1) mask v' 0 mask (List.replicate (v' + 1) 0)
      (by omega) (by simp) (by simp [pairIdxBase]) hlows u.val u.isLt w
    simpa [maskAdjList] using h

theorem maskAdjList_spec (v mask : ℕ) (u w : Fin v) :
    ((maskAdjList v mask).getD u.val 0).testBit w.val = true ↔ (maskGraph v mask).Adj u w := by
  rw [maskAdjList_testBit_iff]
  simp only [maskGraph, w.isLt, true_and]
  tauto

theorem maskAdjList_bound (v mask : ℕ) (u : Fin v) (i : ℕ) (hi : v ≤ i) :
    ((maskAdjList v mask).getD u.val 0).testBit i = false := by
  cases htb : ((maskAdjList v mask).getD u.val 0).testBit i
  · rfl
  · have h := (maskAdjList_testBit_iff v mask u i).mp htb
    rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩
    · have := u.isLt; omega
    · omega

theorem maskAdjList_length (v mask : ℕ) : (maskAdjList v mask).length = v := by
  cases v with
  | zero => rfl
  | succ v' =>
    suffices ∀ rem bitI powRem m (lows : List ℕ),
        lows.length = rem + 1 → (maskAdjLoop rem bitI powRem m lows).length = rem + 1 by
      exact this v' 1 (2 ^ v') mask (List.replicate (v' + 1) 0) (by simp)
    intro rem
    induction rem with
    | zero =>
      intro bitI powRem m lows hlen
      simpa [maskAdjLoop] using hlen
    | succ rem' ih =>
      intro bitI powRem m lows hlen
      cases lows with
      | nil => simp at hlen
      | cons low rest =>
        simp only [maskAdjLoop, List.length_cons]
        rw [ih _ _ _ _ (by rw [addLower_length]; simpa using hlen)]

/-! ### Section 2: Integer straight-line drawing checker & HasPlaneDrawing -/

def ptX (pts i : ℕ) : ℤ := ((pts >>> (10 * i)) % 32 : ℕ)
def ptY (pts i : ℕ) : ℤ := ((pts >>> (10 * i + 5)) % 32 : ℕ)

def crossZ (ax ay bx by_ cx cy : ℤ) : ℤ := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
def dotZ (ax ay bx by_ cx cy : ℤ) : ℤ := (bx - ax) * (cx - ax) + (by_ - ay) * (cy - ay)

def unpackPts : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, p =>
    let x := p % 32
    let p1 := p / 32
    let y := p1 % 32
    (x, y) :: unpackPts n (p1 / 32)

def distinctPts : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, y) :: rest =>
    rest.all (fun p => !(x.beq p.1) || !(y.beq p.2)) && distinctPts rest

structure EdgeBox where
  a : ℕ
  b : ℕ
  xa : ℕ
  ya : ℕ
  xb : ℕ
  yb : ℕ
  minX : ℕ
  maxX : ℕ
  minY : ℕ
  maxY : ℕ

def mkEdgeBox (a b xa ya xb yb : ℕ) : EdgeBox :=
  let (minX, maxX) := if xa.ble xb then (xa, xb) else (xb, xa)
  let (minY, maxY) := if ya.ble yb then (ya, yb) else (yb, ya)
  ⟨a, b, xa, ya, xb, yb, minX, maxX, minY, maxY⟩

def crossZeroNat (ax ay bx by_ cx cy : ℕ) : Bool :=
  (bx * cy + by_ * ax + ay * cx).beq (bx * ay + ax * cy + by_ * cx)

def dotLeZeroNat (ax ay bx by_ cx cy : ℕ) : Bool :=
  (bx * cx + ax * ax + by_ * cy + ay * ay).ble (bx * ax + ax * cx + by_ * ay + ay * cy)

def betweenDotLeZeroNat (xa ya xb yb xu yu : ℕ) : Bool :=
  (xu * xb + xa * xu + yu * yb + ya * yu).ble (xu * xu + xa * xb + yu * yu + ya * yb)

def sameSideStrictNat (ax ay bx by_ cx cy dx dy : ℕ) : Bool :=
  let p1 := bx * cy + by_ * ax + ay * cx
  let n1 := bx * ay + ax * cy + by_ * cx
  let p2 := bx * dy + by_ * ax + ay * dx
  let n2 := bx * ay + ax * dy + by_ * dx
  (n1.ble p1 && n2.ble p2 && (n1.blt p1 || n2.blt p2)) ||
  (p1.ble n1 && p2.ble n2 && (p1.blt n1 || p2.blt n2))

def checkVertexEdge (e : EdgeBox) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (xu, yu) :: rest, u =>
    let ok :=
      if u.beq e.a || u.beq e.b then true
      else if xu.blt e.minX || e.maxX.blt xu || yu.blt e.minY || e.maxY.blt yu then true
      else !(crossZeroNat e.xa e.ya e.xb e.yb xu yu) || betweenDotLeZeroNat e.xa e.ya e.xb e.yb xu yu
    if ok then checkVertexEdge e rest (u + 1) else false

def checkEdgePair (e1 e2 : EdgeBox) : Bool :=
  if e1.a.beq e2.a then
    !(crossZeroNat e1.xa e1.ya e1.xb e1.yb e2.xb e2.yb) ||
      dotLeZeroNat e1.xa e1.ya e1.xb e1.yb e2.xb e2.yb
  else if e1.a.beq e2.b then
    !(crossZeroNat e1.xa e1.ya e1.xb e1.yb e2.xa e2.ya) ||
      dotLeZeroNat e1.xa e1.ya e1.xb e1.yb e2.xa e2.ya
  else if e1.b.beq e2.a then
    !(crossZeroNat e1.xb e1.yb e1.xa e1.ya e2.xb e2.yb) ||
      dotLeZeroNat e1.xb e1.yb e1.xa e1.ya e2.xb e2.yb
  else if e1.b.beq e2.b then
    !(crossZeroNat e1.xb e1.yb e1.xa e1.ya e2.xa e2.ya) ||
      dotLeZeroNat e1.xb e1.yb e1.xa e1.ya e2.xa e2.ya
  else
    (e1.maxX.ble e2.minX && e1.minX.blt e2.maxX) ||
    (e2.maxX.ble e1.minX && e2.minX.blt e1.maxX) ||
    (e1.maxY.ble e2.minY && e1.minY.blt e2.maxY) ||
    (e2.maxY.ble e1.minY && e2.minY.blt e1.maxY) ||
    sameSideStrictNat e1.xa e1.ya e1.xb e1.yb e2.xa e2.ya e2.xb e2.yb ||
    sameSideStrictNat e2.xa e2.ya e2.xb e2.yb e1.xa e1.ya e1.xb e1.yb

def checkAllEdgePairs : List EdgeBox → Bool
  | [] => true
  | e :: rest => rest.all (checkEdgePair e) && checkAllEdgePairs rest

def buildEdgeBoxesRow (a xa ya : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List EdgeBox × ℕ
  | [], _, m => ([], m)
  | (xb, yb) :: rest, b, m =>
    let (es, m') := buildEdgeBoxesRow a xa ya rest (b + 1) (m / 2)
    if (m % 2).beq 1 then (mkEdgeBox a b xa ya xb yb :: es, m') else (es, m')

def buildEdgeBoxes : List (ℕ × ℕ) → ℕ → ℕ → List EdgeBox
  | [], _, _ => []
  | (xa, ya) :: rest, a, m =>
    let (rowEs, m') := buildEdgeBoxesRow a xa ya rest (a + 1) m
    rowEs ++ buildEdgeBoxes rest (a + 1) m'

def intDrawingOK (v mask pts : ℕ) : Bool :=
  let ps := unpackPts v pts
  if distinctPts ps then
    let es := buildEdgeBoxes ps 0 mask
    if es.all (fun e => checkVertexEdge e ps 0) then
      checkAllEdgePairs es
    else false
  else false

private theorem unpackPts_length (n p : ℕ) : (unpackPts n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => simp [unpackPts, ih]

private theorem unpackPts_getD (n p i : ℕ) (hi : i < n) :
    (unpackPts n p).getD i (0, 0) = ((p >>> (10 * i)) % 32, (p >>> (10 * i + 5)) % 32) := by
  induction n generalizing p i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [unpackPts, List.getD_cons_zero, Nat.mul_zero, Nat.zero_add,
        Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    | succ i' =>
      simp only [unpackPts, List.getD_cons_succ]
      rw [ih (p / 32 / 32) i' (by omega)]
      have hdiv : p / 32 / 32 = p / 2 ^ 10 := by
        rw [Nat.div_div_eq_div_mul]; rfl
      rw [hdiv, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add]
      have h1 : 10 + 10 * i' = 10 * (i' + 1) := by omega
      have h2 : 10 + (10 * i' + 5) = 10 * (i' + 1) + 5 := by omega
      rw [h1, h2]

private theorem distinctPts_spec (ps : List (ℕ × ℕ)) (h : distinctPts ps = true) :
    ∀ i j, i < j → j < ps.length → ps.getD i (0, 0) ≠ ps.getD j (0, 0) := by
  induction ps with
  | nil => intro i j _ hj; simp at hj
  | cons p rest ih =>
    simp only [distinctPts, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨hhead, htail⟩
    intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have hj' : j' < rest.length := by simpa using hj
        have hmem : rest.getD j' (0, 0) ∈ rest := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          exact List.getElem_mem hj'
        have hne := hhead (rest.getD j' (0, 0)) hmem
        intro heq
        rw [← heq] at hne
        simp at hne
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_succ]
        exact ih htail i' j' (by omega) (by simpa using hj)

private theorem buildEdgeBoxesRow_snd (a xa ya : ℕ) (rest : List (ℕ × ℕ)) (b m : ℕ) :
    (buildEdgeBoxesRow a xa ya rest b m).2 = m / 2 ^ rest.length := by
  induction rest generalizing b m with
  | nil => simp [buildEdgeBoxesRow]
  | cons q tl ih =>
    simp only [buildEdgeBoxesRow, List.length_cons]
    have h := ih (b + 1) (m / 2)
    by_cases hm : (m % 2).beq 1 = true
    · simp only [hm, ↓reduceIte]
      rw [h, Nat.div_div_eq_div_mul, Nat.pow_succ']
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [h, Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem buildEdgeBoxesRow_mem (a xa ya : ℕ) (rest : List (ℕ × ℕ)) (b m d : ℕ)
    (hd : d < rest.length) (hbit : m.testBit d = true) :
    mkEdgeBox a (b + d) xa ya (rest.getD d (0, 0)).1 (rest.getD d (0, 0)).2 ∈
      (buildEdgeBoxesRow a xa ya rest b m).1 := by
  induction rest generalizing b m d with
  | nil => simp at hd
  | cons q tl ih =>
    simp only [buildEdgeBoxesRow]
    cases d with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      rw [Nat.testBit_zero, decide_eq_true_eq] at hbit
      have hbeq : (m % 2).beq 1 = true := by simp [hbit]
      simp [hbeq]
    | succ d' =>
      simp only [List.getD_cons_succ]
      rw [Nat.testBit_succ] at hbit
      have hrec := ih (b + 1) (m / 2) d' (by simpa using hd) hbit
      have hadd : b + 1 + d' = b + (d' + 1) := by omega
      rw [hadd] at hrec
      by_cases hm : (m % 2).beq 1 = true
      · simp only [hm, ↓reduceIte, List.mem_cons]
        exact Or.inr hrec
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact hrec

private theorem buildEdgeBoxes_mem_aux (v mask : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (a m : ℕ),
      a + ps.length = v →
      m = mask / 2 ^ (pairIdxBase v a) →
      ∀ i j, i < j → j < ps.length →
        mask.testBit (pairIdx v (a + i) (a + j)) = true →
        mkEdgeBox (a + i) (a + j)
          (ps.getD i (0, 0)).1 (ps.getD i (0, 0)).2
          (ps.getD j (0, 0)).1 (ps.getD j (0, 0)).2 ∈
          buildEdgeBoxes ps a m := by
  intro ps
  induction ps with
  | nil => intro a m _ _ i j _ hj; simp at hj
  | cons p rest ih =>
    intro a m hlen hm i j hij hj hbit
    simp only [buildEdgeBoxes, List.mem_append]
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        left
        simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
        have hj' : j' < rest.length := by simpa using hj
        have hbit' : m.testBit j' = true := by
          rw [hm, Nat.testBit_div_two_pow]
          have hidx : j' + pairIdxBase v a = pairIdx v a (a + (j' + 1)) := by
            unfold pairIdx; omega
          rwa [hidx]
        have hmem := buildEdgeBoxesRow_mem a p.1 p.2 rest (a + 1) m j' hj' hbit'
        have hadd : a + 1 + j' = a + (j' + 1) := by omega
        rwa [hadd] at hmem
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        right
        simp only [List.getD_cons_succ]
        have hlen' : (a + 1) + rest.length = v := by simp at hlen; omega
        have hm' : (buildEdgeBoxesRow a p.1 p.2 rest (a + 1) m).2 =
            mask / 2 ^ (pairIdxBase v (a + 1)) := by
          rw [buildEdgeBoxesRow_snd, hm, Nat.div_div_eq_div_mul, ← Nat.pow_add]
          have hbase := pairIdxBase_succ (v := v) (i := a) (by simp at hlen; omega)
          have hrl : v - 1 - a = rest.length := by simp at hlen; omega
          rw [hrl] at hbase
          rw [hbase]
        have h1 : a + 1 + i' = a + (i' + 1) := by omega
        have h2 : a + 1 + j' = a + (j' + 1) := by omega
        rw [← h1, ← h2] at hbit ⊢
        exact ih (a + 1) (buildEdgeBoxesRow a p.1 p.2 rest (a + 1) m).2 hlen' hm'
          i' j' (by omega) (by simpa using hj) hbit

private theorem checkVertexEdge_spec (e : EdgeBox) :
    ∀ (ps : List (ℕ × ℕ)) (base : ℕ),
      checkVertexEdge e ps base = true →
      ∀ k < ps.length,
        base + k ≠ e.a → base + k ≠ e.b →
          ((ps.getD k (0, 0)).1 < e.minX ∨ e.maxX < (ps.getD k (0, 0)).1 ∨
            (ps.getD k (0, 0)).2 < e.minY ∨ e.maxY < (ps.getD k (0, 0)).2) ∨
          (crossZeroNat e.xa e.ya e.xb e.yb (ps.getD k (0, 0)).1 (ps.getD k (0, 0)).2 = false ∨
            betweenDotLeZeroNat e.xa e.ya e.xb e.yb (ps.getD k (0, 0)).1 (ps.getD k (0, 0)).2 = true) := by
  intro ps
  induction ps with
  | nil => intro base _ k hk; simp at hk
  | cons p rest ih =>
    intro base hok k hk hua hub
    unfold checkVertexEdge at hok
    dsimp only at hok
    set okHead : Bool :=
      if (base.beq e.a || base.beq e.b) then true
      else if (p.1.blt e.minX || e.maxX.blt p.1 || p.2.blt e.minY || e.maxY.blt p.2) then true
      else !(crossZeroNat e.xa e.ya e.xb e.yb p.1 p.2) ||
        betweenDotLeZeroNat e.xa e.ya e.xb e.yb p.1 p.2
    have hok_split : okHead = true ∧ checkVertexEdge e rest (base + 1) = true := by
      cases hh : okHead
      · simp [hh] at hok
      · simp only [hh, ↓reduceIte] at hok
        exact ⟨rfl, hok⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hua hub
      simp only [List.getD_cons_zero]
      have hne1 : base.beq e.a = false := by
        cases hb : base.beq e.a
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hua
      have hne2 : base.beq e.b = false := by
        cases hb : base.beq e.b
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hub
      have hhead := hok_split.1
      simp only [okHead, hne1, hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hhead
      by_cases hbox : (p.1.blt e.minX || e.maxX.blt p.1 || p.2.blt e.minY || e.maxY.blt p.2) = true
      · left
        simp only [Bool.or_eq_true, Nat.blt_eq] at hbox
        tauto
      · right
        have hbox' : (p.1.blt e.minX || e.maxX.blt p.1 || p.2.blt e.minY || e.maxY.blt p.2) = false :=
          Bool.eq_false_iff.mpr hbox
        simp only [hbox', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hhead
        exact hhead
    | succ k' =>
      simp only [List.getD_cons_succ]
      have hadd : base + 1 + k' = base + (k' + 1) := by omega
      exact ih (base + 1) hok_split.2 k' (by simpa using hk) (by omega) (by omega)

private theorem checkAllEdgePairs_spec (es : List EdgeBox) (h : checkAllEdgePairs es = true)
    {e1 e2 : EdgeBox} (h1 : e1 ∈ es) (h2 : e2 ∈ es) (hne : e1 ≠ e2) :
    checkEdgePair e1 e2 = true ∨ checkEdgePair e2 e1 = true := by
  induction es with
  | nil => simp at h1
  | cons e rest ih =>
    simp only [checkAllEdgePairs, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact Or.inl (h.1 e2 h2')
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact Or.inr (h.1 e1 h1')
      · exact ih h.2 h1' h2'

/-! Geometric exclusion lemmas in `ℝ` -/

private theorem crossZeroNat_false_to_real {ax ay bx by_ cx cy : ℕ}
    (h : crossZeroNat ax ay bx by_ cx cy = false) :
    ((bx : ℝ) - ax) * ((cy : ℝ) - ay) - ((by_ : ℝ) - ay) * ((cx : ℝ) - ax) ≠ 0 := by
  unfold crossZeroNat at h
  have hne : bx * cy + by_ * ax + ay * cx ≠ bx * ay + ax * cy + by_ * cx := by
    intro heq
    have : (bx * cy + by_ * ax + ay * cx).beq (bx * ay + ax * cy + by_ * cx) = true := by
      simp [heq]
    simp [this] at h
  intro hz
  have hz' : ((bx * cy + by_ * ax + ay * cx : ℕ) : ℝ) = ((bx * ay + ax * cy + by_ * cx : ℕ) : ℝ) := by
    push_cast; linarith
  exact hne (Nat.cast_injective hz')

private theorem dotLeZeroNat_to_real {ax ay bx by_ cx cy : ℕ}
    (h : dotLeZeroNat ax ay bx by_ cx cy = true) :
    ((bx : ℝ) - ax) * ((cx : ℝ) - ax) + ((by_ : ℝ) - ay) * ((cy : ℝ) - ay) ≤ 0 := by
  unfold dotLeZeroNat at h
  have hle : bx * cx + ax * ax + by_ * cy + ay * ay ≤ bx * ax + ax * cx + by_ * ay + ay * cy :=
    Nat.le_of_ble_eq_true h
  have hleR : ((bx * cx + ax * ax + by_ * cy + ay * ay : ℕ) : ℝ) ≤
      ((bx * ax + ax * cx + by_ * ay + ay * cy : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at hleR
  linarith

private theorem betweenDotLeZeroNat_to_real {xa ya xb yb xu yu : ℕ}
    (h : betweenDotLeZeroNat xa ya xb yb xu yu = true) :
    ((xu : ℝ) - xa) * ((xb : ℝ) - xu) + ((yu : ℝ) - ya) * ((yb : ℝ) - yu) ≤ 0 := by
  unfold betweenDotLeZeroNat at h
  have hle : xu * xb + xa * xu + yu * yb + ya * yu ≤ xu * xu + xa * xb + yu * yu + ya * yb :=
    Nat.le_of_ble_eq_true h
  have hleR : ((xu * xb + xa * xu + yu * yb + ya * yu : ℕ) : ℝ) ≤
      ((xu * xu + xa * xb + yu * yu + ya * yb : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at hleR
  linarith

private theorem sameSideStrictNat_to_real {ax ay bx by_ cx cy dx dy : ℕ}
    (h : sameSideStrictNat ax ay bx by_ cx cy dx dy = true) :
    let c1 : ℝ := ((bx : ℝ) - ax) * ((cy : ℝ) - ay) - ((by_ : ℝ) - ay) * ((cx : ℝ) - ax)
    let c2 : ℝ := ((bx : ℝ) - ax) * ((dy : ℝ) - ay) - ((by_ : ℝ) - ay) * ((dx : ℝ) - ax)
    (0 ≤ c1 ∧ 0 ≤ c2 ∧ (0 < c1 ∨ 0 < c2)) ∨ (c1 ≤ 0 ∧ c2 ≤ 0 ∧ (c1 < 0 ∨ c2 < 0)) := by
  unfold sameSideStrictNat at h
  dsimp only at h ⊢
  set p1 := bx * cy + by_ * ax + ay * cx
  set n1 := bx * ay + ax * cy + by_ * cx
  set p2 := bx * dy + by_ * ax + ay * dx
  set n2 := bx * ay + ax * dy + by_ * dx
  have hc1 : ((bx : ℝ) - ax) * ((cy : ℝ) - ay) - ((by_ : ℝ) - ay) * ((cx : ℝ) - ax) =
      (p1 : ℝ) - (n1 : ℝ) := by
    simp only [p1, n1]; push_cast; ring
  have hc2 : ((bx : ℝ) - ax) * ((dy : ℝ) - ay) - ((by_ : ℝ) - ay) * ((dx : ℝ) - ax) =
      (p2 : ℝ) - (n2 : ℝ) := by
    simp only [p2, n2]; push_cast; ring
  rw [hc1, hc2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
  · have h1R : (n1 : ℝ) ≤ p1 := by exact_mod_cast h1
    have h2R : (n2 : ℝ) ≤ p2 := by exact_mod_cast h2
    have h3R : (n1 : ℝ) < p1 := by exact_mod_cast h3
    exact Or.inl ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · have h1R : (n1 : ℝ) ≤ p1 := by exact_mod_cast h1
    have h2R : (n2 : ℝ) ≤ p2 := by exact_mod_cast h2
    have h3R : (n2 : ℝ) < p2 := by exact_mod_cast h3
    exact Or.inl ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · have h1R : (p1 : ℝ) ≤ n1 := by exact_mod_cast h1
    have h2R : (p2 : ℝ) ≤ n2 := by exact_mod_cast h2
    have h3R : (p1 : ℝ) < n1 := by exact_mod_cast h3
    exact Or.inr ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · have h1R : (p1 : ℝ) ≤ n1 := by exact_mod_cast h1
    have h2R : (p2 : ℝ) ≤ n2 := by exact_mod_cast h2
    have h3R : (p2 : ℝ) < n2 := by exact_mod_cast h3
    exact Or.inr ⟨by linarith, by linarith, Or.inr (by linarith)⟩

private theorem mkEdgeBox_minMax (a b xa ya xb yb : ℕ) :
    let e := mkEdgeBox a b xa ya xb yb
    e.minX = min xa xb ∧ e.maxX = max xa xb ∧ e.minY = min ya yb ∧ e.maxY = max ya yb := by
  unfold mkEdgeBox
  dsimp only
  constructor
  · by_cases h : xa.ble xb = true
    · have hle : xa ≤ xb := Nat.le_of_ble_eq_true h
      simp [h, min_eq_left hle]
    · have hlt : xb < xa := by
        cases hb : xa.ble xb
        · exact Nat.lt_of_not_ge (fun hle => by simp [Nat.ble_eq_true_of_le hle] at hb)
        · exact absurd hb h
      simp [h, min_eq_right (le_of_lt hlt)]
  constructor
  · by_cases h : xa.ble xb = true
    · have hle : xa ≤ xb := Nat.le_of_ble_eq_true h
      simp [h, max_eq_right hle]
    · have hlt : xb < xa := by
        cases hb : xa.ble xb
        · exact Nat.lt_of_not_ge (fun hle => by simp [Nat.ble_eq_true_of_le hle] at hb)
        · exact absurd hb h
      simp [h, max_eq_left (le_of_lt hlt)]
  constructor
  · by_cases h : ya.ble yb = true
    · have hle : ya ≤ yb := Nat.le_of_ble_eq_true h
      simp [h, min_eq_left hle]
    · have hlt : yb < ya := by
        cases hb : ya.ble yb
        · exact Nat.lt_of_not_ge (fun hle => by simp [Nat.ble_eq_true_of_le hle] at hb)
        · exact absurd hb h
      simp [h, min_eq_right (le_of_lt hlt)]
  · by_cases h : ya.ble yb = true
    · have hle : ya ≤ yb := Nat.le_of_ble_eq_true h
      simp [h, max_eq_right hle]
    · have hlt : yb < ya := by
        cases hb : ya.ble yb
        · exact Nat.lt_of_not_ge (fun hle => by simp [Nat.ble_eq_true_of_le hle] at hb)
        · exact absurd hb h
      simp [h, max_eq_left (le_of_lt hlt)]

private theorem not_overlap_1d_ordered {xa xb xc xd s t p q : ℝ}
    (hs : 0 < s) (_ht : 0 < t) (hst : s + t = 1)
    (_hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (heq : s * xa + t * xb = p * xc + q * xd)
    (hab : xa ≤ xb) (hcd : xc ≤ xd) (hbc : xb ≤ xc) (had : xa < xd) : False := by
  have ht' : t = 1 - s := by linarith
  have hp' : p = 1 - q := by linarith
  rw [ht', hp'] at heq
  have h1 : 0 ≤ s * (xb - xa) := mul_nonneg (le_of_lt hs) (by linarith)
  have h2 : 0 ≤ q * (xd - xc) := mul_nonneg (le_of_lt hq) (by linarith)
  have hsum : s * (xb - xa) + (xc - xb) + q * (xd - xc) = 0 := by linarith
  have h10 : s * (xb - xa) = 0 := by linarith
  have h20 : q * (xd - xc) = 0 := by linarith
  have hab_eq : xb - xa = 0 := (mul_eq_zero.mp h10).resolve_left (ne_of_gt hs)
  have hcd_eq : xd - xc = 0 := (mul_eq_zero.mp h20).resolve_left (ne_of_gt hq)
  linarith

private theorem not_overlap_1d {xa xb xc xd s t p q : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (heq : s * xa + t * xb = p * xc + q * xd)
    (hsep : max xa xb ≤ min xc xd ∧ min xa xb < max xc xd) : False := by
  rcases le_total xa xb with hab | hba <;> rcases le_total xc xd with hcd | hdc
  · rw [max_eq_right hab, min_eq_left hab, min_eq_left hcd, max_eq_right hcd] at hsep
    exact not_overlap_1d_ordered hs ht hst hp hq hpq heq hab hcd hsep.1 hsep.2
  · rw [max_eq_right hab, min_eq_left hab, min_eq_right hdc, max_eq_left hdc] at hsep
    exact not_overlap_1d_ordered hs ht hst hq hp (by linarith) (by linarith) hab hdc hsep.1 hsep.2
  · rw [max_eq_left hba, min_eq_right hba, min_eq_left hcd, max_eq_right hcd] at hsep
    exact not_overlap_1d_ordered ht hs (by linarith) hp hq hpq (by linarith) hba hcd hsep.1 hsep.2
  · rw [max_eq_left hba, min_eq_right hba, min_eq_right hdc, max_eq_left hdc] at hsep
    exact not_overlap_1d_ordered ht hs (by linarith) hq hp (by linarith) (by linarith) hba hdc hsep.1 hsep.2

private theorem not_overlap_sameSide {ax ay bx by_ cx cy dx dy s t p q : ℝ}
    (_hs : 0 < s) (_ht : 0 < t) (hst : s + t = 1)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hx : s * ax + t * bx = p * cx + q * dx)
    (hy : s * ay + t * by_ = p * cy + q * dy)
    (hside :
      let c1 := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
      let c2 := (bx - ax) * (dy - ay) - (by_ - ay) * (dx - ax)
      (0 ≤ c1 ∧ 0 ≤ c2 ∧ (0 < c1 ∨ 0 < c2)) ∨ (c1 ≤ 0 ∧ c2 ≤ 0 ∧ (c1 < 0 ∨ c2 < 0))) :
    False := by
  dsimp only at hside
  set c1 := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
  set c2 := (bx - ax) * (dy - ay) - (by_ - ay) * (dx - ax)
  have hzero : p * c1 + q * c2 = 0 := by
    have h1 : (bx - ax) * (s * ay + t * by_ - ay) - (by_ - ay) * (s * ax + t * bx - ax) = 0 := by
      have : s = 1 - t := by linarith
      subst this; ring
    have h2 : (bx - ax) * (p * cy + q * dy - ay) - (by_ - ay) * (p * cx + q * dx - ax) =
        p * c1 + q * c2 := by
      have : p = 1 - q := by linarith
      simp only [c1, c2]; rw [this]; ring
    rw [← hx, ← hy] at h2
    linarith
  rcases hside with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> nlinarith

private theorem not_overlap_shared {sx sy x1 y1 x2 y2 s t p q : ℝ}
    (_hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (_hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hx : s * sx + t * x1 = p * sx + q * x2)
    (hy : s * sy + t * y1 = p * sy + q * y2)
    (hne : x2 ≠ sx ∨ y2 ≠ sy)
    (hok : (x1 - sx) * (y2 - sy) - (y1 - sy) * (x2 - sx) ≠ 0 ∨
      (x1 - sx) * (x2 - sx) + (y1 - sy) * (y2 - sy) ≤ 0) : False := by
  have hs' : s = 1 - t := by linarith
  have hp' : p = 1 - q := by linarith
  have hdx : t * (x1 - sx) = q * (x2 - sx) := by
    rw [hs', hp'] at hx; linarith
  have hdy : t * (y1 - sy) = q * (y2 - sy) := by
    rw [hs', hp'] at hy; linarith
  rcases hok with hcross | hdot
  · have hmul : t * ((x1 - sx) * (y2 - sy) - (y1 - sy) * (x2 - sx)) = 0 := by
      calc t * ((x1 - sx) * (y2 - sy) - (y1 - sy) * (x2 - sx))
          = (t * (x1 - sx)) * (y2 - sy) - (t * (y1 - sy)) * (x2 - sx) := by ring
        _ = (q * (x2 - sx)) * (y2 - sy) - (q * (y2 - sy)) * (x2 - sx) := by rw [hdx, hdy]
        _ = 0 := by ring
    exact hcross ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht))
  · have hsq : 0 < (x2 - sx) ^ 2 + (y2 - sy) ^ 2 := by
      rcases hne with hne | hne
      · have h1 : 0 < (x2 - sx) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        have h2 : 0 ≤ (y2 - sy) ^ 2 := sq_nonneg _
        linarith
      · have h1 : 0 ≤ (x2 - sx) ^ 2 := sq_nonneg _
        have h2 : 0 < (y2 - sy) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        linarith
    have hmul : t * ((x1 - sx) * (x2 - sx) + (y1 - sy) * (y2 - sy)) =
        q * ((x2 - sx) ^ 2 + (y2 - sy) ^ 2) := by
      calc t * ((x1 - sx) * (x2 - sx) + (y1 - sy) * (y2 - sy))
          = (t * (x1 - sx)) * (x2 - sx) + (t * (y1 - sy)) * (y2 - sy) := by ring
        _ = (q * (x2 - sx)) * (x2 - sx) + (q * (y2 - sy)) * (y2 - sy) := by rw [hdx, hdy]
        _ = q * ((x2 - sx) ^ 2 + (y2 - sy) ^ 2) := by ring
    nlinarith

private theorem not_vertex_on_openSegment {xa ya xb yb xu yu s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hx : s * xa + t * xb = xu) (hy : s * ya + t * yb = yu)
    (hne : xa ≠ xb ∨ ya ≠ yb)
    (hok : (xu < min xa xb ∨ max xa xb < xu ∨ yu < min ya yb ∨ max ya yb < yu) ∨
      ((xb - xa) * (yu - ya) - (yb - ya) * (xu - xa) ≠ 0 ∨
        (xu - xa) * (xb - xu) + (yu - ya) * (yb - yu) ≤ 0)) : False := by
  have hs' : s = 1 - t := by linarith
  have ht' : t = 1 - s := by linarith
  rcases hok with hbox | hcross | hdot
  · rcases hbox with h1 | h1 | h1 | h1
    · have hle1 : s * min xa xb ≤ s * xa := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hs)
      have hle2 : t * min xa xb ≤ t * xb := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt ht)
      have hcomb : s * min xa xb + t * min xa xb = min xa xb := by rw [← add_mul, hst, one_mul]
      linarith
    · have hle1 : s * xa ≤ s * max xa xb := mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hs)
      have hle2 : t * xb ≤ t * max xa xb := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt ht)
      have hcomb : s * max xa xb + t * max xa xb = max xa xb := by rw [← add_mul, hst, one_mul]
      linarith
    · have hle1 : s * min ya yb ≤ s * ya := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hs)
      have hle2 : t * min ya yb ≤ t * yb := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt ht)
      have hcomb : s * min ya yb + t * min ya yb = min ya yb := by rw [← add_mul, hst, one_mul]
      linarith
    · have hle1 : s * ya ≤ s * max ya yb := mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hs)
      have hle2 : t * yb ≤ t * max ya yb := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt ht)
      have hcomb : s * max ya yb + t * max ya yb = max ya yb := by rw [← add_mul, hst, one_mul]
      linarith
  · apply hcross
    have h1 : xu - xa = t * (xb - xa) := by rw [hs'] at hx; linarith
    have h2 : yu - ya = t * (yb - ya) := by rw [hs'] at hy; linarith
    rw [h1, h2]; ring
  · have h1 : xu - xa = t * (xb - xa) := by rw [hs'] at hx; linarith
    have h2 : xb - xu = s * (xb - xa) := by rw [ht'] at hx; linarith
    have h3 : yu - ya = t * (yb - ya) := by rw [hs'] at hy; linarith
    have h4 : yb - yu = s * (yb - ya) := by rw [ht'] at hy; linarith
    have hval : (xu - xa) * (xb - xu) + (yu - ya) * (yb - yu) =
        s * t * ((xb - xa) ^ 2 + (yb - ya) ^ 2) := by
      rw [h1, h2, h3, h4]; ring
    have hsq : 0 < (xb - xa) ^ 2 + (yb - ya) ^ 2 := by
      rcases hne with hne | hne
      · have : 0 < (xb - xa) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
        have : 0 ≤ (yb - ya) ^ 2 := sq_nonneg _
        linarith
      · have : 0 ≤ (xb - xa) ^ 2 := sq_nonneg _
        have : 0 < (yb - ya) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
        linarith
    have hpos : 0 < s * t * ((xb - xa) ^ 2 + (yb - ya) ^ 2) := mul_pos (mul_pos hs ht) hsq
    linarith

theorem maskGraph_hasPlaneDrawing (v mask pts : ℕ) (hok : intDrawingOK v mask pts = true) :
    OMA.S_mo_458525.HasPlaneDrawing (maskGraph v mask) := by
  unfold intDrawingOK at hok
  dsimp only at hok
  set ps := unpackPts v pts
  have hps_len : ps.length = v := unpackPts_length v pts
  by_cases hdist : distinctPts ps = true
  · simp only [hdist, ↓reduceIte] at hok
    set es := buildEdgeBoxes ps 0 mask
    by_cases hve : es.all (fun e => checkVertexEdge e ps 0) = true
    · simp only [hve, ↓reduceIte] at hok
      have hve_all : ∀ e ∈ es, checkVertexEdge e ps 0 = true := List.all_eq_true.mp hve
      have hcoord : ∀ i : Fin v,
          ((ps.getD i.val (0, 0)).1 : ℝ) = (ptX pts i.val : ℝ) ∧
          ((ps.getD i.val (0, 0)).2 : ℝ) = (ptY pts i.val : ℝ) := by
        intro i
        have hu := unpackPts_getD v pts i.val i.isLt
        change ps.getD i.val (0, 0) = _ at hu
        rw [hu]
        simp only [ptX, ptY, Int.cast_natCast, and_self]
      let f : Fin v → EuclideanSpace ℝ (Fin 2) :=
        fun i => WithLp.toLp 2 ![(ptX pts i.val : ℝ), (ptY pts i.val : ℝ)]
      have hf_coord : ∀ i : Fin v,
          (f i).ofLp 0 = ((ps.getD i.val (0, 0)).1 : ℝ) ∧
          (f i).ofLp 1 = ((ps.getD i.val (0, 0)).2 : ℝ) := by
        intro i
        exact ⟨(hcoord i).1.symm, (hcoord i).2.symm⟩
      have hpt_ne : ∀ i j : Fin v, i ≠ j →
          ((ps.getD i.val (0, 0)).1 : ℝ) ≠ ((ps.getD j.val (0, 0)).1 : ℝ) ∨
          ((ps.getD i.val (0, 0)).2 : ℝ) ≠ ((ps.getD j.val (0, 0)).2 : ℝ) := by
        intro i j hij
        have hneq : ps.getD i.val (0, 0) ≠ ps.getD j.val (0, 0) := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact distinctPts_spec ps hdist i.val j.val hlt (by rw [hps_len]; exact j.isLt)
          · exact (distinctPts_spec ps hdist j.val i.val hgt (by rw [hps_len]; exact i.isLt)).symm
        by_cases hx : (ps.getD i.val (0, 0)).1 = (ps.getD j.val (0, 0)).1
        · right
          intro hy
          apply hneq
          exact Prod.ext hx (Nat.cast_injective hy)
        · left
          intro hxR
          exact hx (Nat.cast_injective hxR)
      have hf_inj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 0) hij
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 1) hij
        rw [(hf_coord i).1, (hf_coord j).1] at h0
        rw [(hf_coord i).2, (hf_coord j).2] at h1
        rcases hpt_ne i j hne with hx | hy
        · exact hx h0
        · exact hy h1
      have hmem_edge : ∀ a b : Fin v, a.val < b.val → (maskGraph v mask).Adj a b →
          mkEdgeBox a.val b.val
            (ps.getD a.val (0, 0)).1 (ps.getD a.val (0, 0)).2
            (ps.getD b.val (0, 0)).1 (ps.getD b.val (0, 0)).2 ∈ es := by
        intro a b hab hadj
        have hbit : mask.testBit (pairIdx v a.val b.val) = true := by
          rcases hadj with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have h := buildEdgeBoxes_mem_aux v mask ps 0 mask (by omega) (by simp [pairIdxBase])
          a.val b.val hab (by rw [hps_len]; exact b.isLt) (by simpa using hbit)
        simpa using h
      refine ⟨⟨f, hf_inj⟩, ?_, ?_⟩
      · -- No vertex on any edge openSegment
        dsimp only [Function.Embedding.coeFn_mk]
        intro a b u hadj hmem
        have hne_ab : a ≠ b := (maskGraph v mask).ne_of_adj hadj
        -- Normalize orientation so a' < b'
        suffices ∀ a' b' : Fin v, a'.val < b'.val → (maskGraph v mask).Adj a' b' →
            f u ∉ openSegment ℝ (f a') (f b') by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
          · exact this a b hlt hadj hmem
          · rw [openSegment_symm] at hmem
            exact this b a hgt hadj.symm hmem
        intro a' b' hab hadj' hmem'
        obtain ⟨s, t, hs, ht, hst, hq⟩ := hmem'
        have hx0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 0) hq
        have hy0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 1) hq
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx0 hy0
        rw [(hf_coord a').1, (hf_coord b').1, (hf_coord u).1] at hx0
        rw [(hf_coord a').2, (hf_coord b').2, (hf_coord u).2] at hy0
        have hne_ab' : a' ≠ b' := Fin.ne_of_val_ne (ne_of_lt hab)
        by_cases hua : u = a'
        · subst hua
          have hs' : s = 1 - t := by linarith
          rw [hs'] at hx0 hy0
          rcases hpt_ne u b' hne_ab' with hx | hy
          · have hmul : t * (((ps.getD b'.val (0, 0)).1 : ℝ) - ((ps.getD u.val (0, 0)).1 : ℝ)) = 0 := by linarith
            have := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht)
            exact hx (by linarith)
          · have hmul : t * (((ps.getD b'.val (0, 0)).2 : ℝ) - ((ps.getD u.val (0, 0)).2 : ℝ)) = 0 := by linarith
            have := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht)
            exact hy (by linarith)
        · by_cases hub : u = b'
          · subst hub
            have ht' : t = 1 - s := by linarith
            rw [ht'] at hx0 hy0
            rcases hpt_ne a' u hne_ab' with hx | hy
            · have hmul : s * (((ps.getD a'.val (0, 0)).1 : ℝ) - ((ps.getD u.val (0, 0)).1 : ℝ)) = 0 := by linarith
              have := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hs)
              exact hx (by linarith)
            · have hmul : s * (((ps.getD a'.val (0, 0)).2 : ℝ) - ((ps.getD u.val (0, 0)).2 : ℝ)) = 0 := by linarith
              have := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hs)
              exact hy (by linarith)
          · set e := mkEdgeBox a'.val b'.val
              (ps.getD a'.val (0, 0)).1 (ps.getD a'.val (0, 0)).2
              (ps.getD b'.val (0, 0)).1 (ps.getD b'.val (0, 0)).2
            have he_mem : e ∈ es := hmem_edge a' b' hab hadj'
            have hcheck := checkVertexEdge_spec e ps 0 (hve_all e he_mem) u.val
              (by rw [hps_len]; exact u.isLt)
            have hres := hcheck (by simpa [e, mkEdgeBox] using Fin.val_ne_of_ne hua)
              (by simpa [e, mkEdgeBox] using Fin.val_ne_of_ne hub)
            have hmm := mkEdgeBox_minMax a'.val b'.val
              (ps.getD a'.val (0, 0)).1 (ps.getD a'.val (0, 0)).2
              (ps.getD b'.val (0, 0)).1 (ps.getD b'.val (0, 0)).2
            dsimp only at hmm
            have hgeom :
                (((ps.getD u.val (0, 0)).1 : ℝ) < min ((ps.getD a'.val (0, 0)).1 : ℝ) ((ps.getD b'.val (0, 0)).1 : ℝ) ∨
                 max ((ps.getD a'.val (0, 0)).1 : ℝ) ((ps.getD b'.val (0, 0)).1 : ℝ) < ((ps.getD u.val (0, 0)).1 : ℝ) ∨
                 ((ps.getD u.val (0, 0)).2 : ℝ) < min ((ps.getD a'.val (0, 0)).2 : ℝ) ((ps.getD b'.val (0, 0)).2 : ℝ) ∨
                 max ((ps.getD a'.val (0, 0)).2 : ℝ) ((ps.getD b'.val (0, 0)).2 : ℝ) < ((ps.getD u.val (0, 0)).2 : ℝ)) ∨
                ((((ps.getD b'.val (0, 0)).1 : ℝ) - ((ps.getD a'.val (0, 0)).1 : ℝ)) *
                  (((ps.getD u.val (0, 0)).2 : ℝ) - ((ps.getD a'.val (0, 0)).2 : ℝ)) -
                 (((ps.getD b'.val (0, 0)).2 : ℝ) - ((ps.getD a'.val (0, 0)).2 : ℝ)) *
                  (((ps.getD u.val (0, 0)).1 : ℝ) - ((ps.getD a'.val (0, 0)).1 : ℝ)) ≠ 0 ∨
                 (((ps.getD u.val (0, 0)).1 : ℝ) - ((ps.getD a'.val (0, 0)).1 : ℝ)) *
                  (((ps.getD b'.val (0, 0)).1 : ℝ) - ((ps.getD u.val (0, 0)).1 : ℝ)) +
                 (((ps.getD u.val (0, 0)).2 : ℝ) - ((ps.getD a'.val (0, 0)).2 : ℝ)) *
                  (((ps.getD b'.val (0, 0)).2 : ℝ) - ((ps.getD u.val (0, 0)).2 : ℝ)) ≤ 0) := by
              rcases hres with (hb | hb | hb | hb) | (hc | hd)
              · left; left
                rw [hmm.1] at hb; exact_mod_cast hb
              · left; right; left
                rw [hmm.2.1] at hb; exact_mod_cast hb
              · left; right; right; left
                rw [hmm.2.2.1] at hb; exact_mod_cast hb
              · left; right; right; right
                rw [hmm.2.2.2] at hb; exact_mod_cast hb
              · right; left
                exact crossZeroNat_false_to_real hc
              · right; right
                exact betweenDotLeZeroNat_to_real hd
            exact not_vertex_on_openSegment hs ht hst hx0 hy0 (hpt_ne a' b' hne_ab') hgeom
      · -- Disjoint open segments for distinct edges
        dsimp only [Function.Embedding.coeFn_mk]
        intro a b c d hab hcd hne_edges
        -- Normalize both edges to a' < b' and c' < d'
        have hdisj_norm : ∀ a' b' c' d' : Fin v,
            a'.val < b'.val → c'.val < d'.val →
            (maskGraph v mask).Adj a' b' → (maskGraph v mask).Adj c' d' →
            (a' ≠ c' ∨ b' ≠ d') →
            Disjoint (openSegment ℝ (f a') (f b')) (openSegment ℝ (f c') (f d')) := by
          intro a' b' c' d' h1 h2 ha' hc' hdiff
          set e1 := mkEdgeBox a'.val b'.val
            (ps.getD a'.val (0, 0)).1 (ps.getD a'.val (0, 0)).2
            (ps.getD b'.val (0, 0)).1 (ps.getD b'.val (0, 0)).2
          set e2 := mkEdgeBox c'.val d'.val
            (ps.getD c'.val (0, 0)).1 (ps.getD c'.val (0, 0)).2
            (ps.getD d'.val (0, 0)).1 (ps.getD d'.val (0, 0)).2
          have he1 : e1 ∈ es := hmem_edge a' b' h1 ha'
          have he2 : e2 ∈ es := hmem_edge c' d' h2 hc'
          have he_ne : e1 ≠ e2 := by
            intro heq
            have ha_eq : e1.a = e2.a := congrArg EdgeBox.a heq
            have hb_eq : e1.b = e2.b := congrArg EdgeBox.b heq
            rcases hdiff with hda | hdb
            · exact hda (Fin.ext ha_eq)
            · exact hdb (Fin.ext hb_eq)
          have hpair_symm : ∀ (u1 v1 u2 v2 : Fin v),
              u1.val < v1.val → u2.val < v2.val → (u1 ≠ u2 ∨ v1 ≠ v2) →
              checkEdgePair
                (mkEdgeBox u1.val v1.val
                  (ps.getD u1.val (0, 0)).1 (ps.getD u1.val (0, 0)).2
                  (ps.getD v1.val (0, 0)).1 (ps.getD v1.val (0, 0)).2)
                (mkEdgeBox u2.val v2.val
                  (ps.getD u2.val (0, 0)).1 (ps.getD u2.val (0, 0)).2
                  (ps.getD v2.val (0, 0)).1 (ps.getD v2.val (0, 0)).2) = true →
              Disjoint (openSegment ℝ (f u1) (f v1)) (openSegment ℝ (f u2) (f v2)) := by
            intro u1 v1 u2 v2 hu1 hu2 hduv hchk
            rw [Set.disjoint_left]
            intro z hz1 hz2
            obtain ⟨s, t, hs, ht, hst, hz1'⟩ := hz1
            obtain ⟨p, q, hp, hq, hpq, hz2'⟩ := hz2
            have hzeq := hz1'.trans hz2'.symm
            have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w.ofLp 0) hzeq
            have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w.ofLp 1) hzeq
            simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul] at hx hy
            rw [(hf_coord u1).1, (hf_coord v1).1, (hf_coord u2).1, (hf_coord v2).1] at hx
            rw [(hf_coord u1).2, (hf_coord v1).2, (hf_coord u2).2, (hf_coord v2).2] at hy
            unfold checkEdgePair at hchk
            dsimp only [mkEdgeBox] at hchk
            by_cases hac : u1.val.beq u2.val = true
            · have heq_u : u1 = u2 := Fin.ext (Nat.eq_of_beq_eq_true hac)
              subst heq_u
              simp only [hac, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hchk
              have hv2_ne : v2 ≠ u1 := Fin.ne_of_val_ne (ne_of_gt hu2)
              exact not_overlap_shared hs ht hst hp hq hpq hx hy (hpt_ne v2 u1 hv2_ne)
                (hchk.elim (fun hc => Or.inl (crossZeroNat_false_to_real hc))
                  (fun hd => Or.inr (dotLeZeroNat_to_real hd)))
            · simp only [hac, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases had : u1.val.beq v2.val = true
              · have heq_u : u1 = v2 := Fin.ext (Nat.eq_of_beq_eq_true had)
                subst heq_u
                simp only [had, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hchk
                have hu2_ne : u2 ≠ u1 := Fin.ne_of_val_ne (ne_of_lt hu2)
                have hx' : s * ((ps.getD u1.val (0, 0)).1 : ℝ) + t * ((ps.getD v1.val (0, 0)).1 : ℝ) =
                    q * ((ps.getD u1.val (0, 0)).1 : ℝ) + p * ((ps.getD u2.val (0, 0)).1 : ℝ) := by linarith
                have hy' : s * ((ps.getD u1.val (0, 0)).2 : ℝ) + t * ((ps.getD v1.val (0, 0)).2 : ℝ) =
                    q * ((ps.getD u1.val (0, 0)).2 : ℝ) + p * ((ps.getD u2.val (0, 0)).2 : ℝ) := by linarith
                exact not_overlap_shared hs ht hst hq hp (by linarith) hx' hy' (hpt_ne u2 u1 hu2_ne)
                  (hchk.elim (fun hc => Or.inl (crossZeroNat_false_to_real hc))
                    (fun hd => Or.inr (dotLeZeroNat_to_real hd)))
              · simp only [had, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases hbc : v1.val.beq u2.val = true
                · have heq_v : v1 = u2 := Fin.ext (Nat.eq_of_beq_eq_true hbc)
                  subst heq_v
                  simp only [hbc, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hchk
                  have hv2_ne : v2 ≠ v1 := Fin.ne_of_val_ne (ne_of_gt hu2)
                  have hx' : t * ((ps.getD v1.val (0, 0)).1 : ℝ) + s * ((ps.getD u1.val (0, 0)).1 : ℝ) =
                      p * ((ps.getD v1.val (0, 0)).1 : ℝ) + q * ((ps.getD v2.val (0, 0)).1 : ℝ) := by linarith
                  have hy' : t * ((ps.getD v1.val (0, 0)).2 : ℝ) + s * ((ps.getD u1.val (0, 0)).2 : ℝ) =
                      p * ((ps.getD v1.val (0, 0)).2 : ℝ) + q * ((ps.getD v2.val (0, 0)).2 : ℝ) := by linarith
                  exact not_overlap_shared ht hs (by linarith) hp hq hpq hx' hy' (hpt_ne v2 v1 hv2_ne)
                    (hchk.elim (fun hc => Or.inl (crossZeroNat_false_to_real hc))
                      (fun hd => Or.inr (dotLeZeroNat_to_real hd)))
                · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at hchk
                  by_cases hbd : v1.val.beq v2.val = true
                  · have heq_v : v1 = v2 := Fin.ext (Nat.eq_of_beq_eq_true hbd)
                    subst heq_v
                    simp only [hbd, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hchk
                    have hu2_ne : u2 ≠ v1 := Fin.ne_of_val_ne (ne_of_lt hu2)
                    have hx' : t * ((ps.getD v1.val (0, 0)).1 : ℝ) + s * ((ps.getD u1.val (0, 0)).1 : ℝ) =
                        q * ((ps.getD v1.val (0, 0)).1 : ℝ) + p * ((ps.getD u2.val (0, 0)).1 : ℝ) := by linarith
                    have hy' : t * ((ps.getD v1.val (0, 0)).2 : ℝ) + s * ((ps.getD u1.val (0, 0)).2 : ℝ) =
                        q * ((ps.getD v1.val (0, 0)).2 : ℝ) + p * ((ps.getD u2.val (0, 0)).2 : ℝ) := by linarith
                    exact not_overlap_shared ht hs (by linarith) hq hp (by linarith) hx' hy'
                      (hpt_ne u2 v1 hu2_ne)
                      (hchk.elim (fun hc => Or.inl (crossZeroNat_false_to_real hc))
                        (fun hd => Or.inr (dotLeZeroNat_to_real hd)))
                  · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hchk
                    have hmm1 := mkEdgeBox_minMax u1.val v1.val
                      (ps.getD u1.val (0, 0)).1 (ps.getD u1.val (0, 0)).2
                      (ps.getD v1.val (0, 0)).1 (ps.getD v1.val (0, 0)).2
                    have hmm2 := mkEdgeBox_minMax u2.val v2.val
                      (ps.getD u2.val (0, 0)).1 (ps.getD u2.val (0, 0)).2
                      (ps.getD v2.val (0, 0)).1 (ps.getD v2.val (0, 0)).2
                    dsimp only [mkEdgeBox] at hmm1 hmm2
                    rw [hmm1.1, hmm1.2.1, hmm1.2.2.1, hmm1.2.2.2,
                      hmm2.1, hmm2.2.1, hmm2.2.2.1, hmm2.2.2.2] at hchk
                    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
                    rcases hchk with (((((hbx1 | hbx2) | hby1) | hby2) | hss1) | hss2)
                    · exact not_overlap_1d hs ht hst hp hq hpq hx
                        ⟨by exact_mod_cast hbx1.1, by exact_mod_cast hbx1.2⟩
                    · exact not_overlap_1d hp hq hpq hs ht hst hx.symm
                        ⟨by exact_mod_cast hbx2.1, by exact_mod_cast hbx2.2⟩
                    · exact not_overlap_1d hs ht hst hp hq hpq hy
                        ⟨by exact_mod_cast hby1.1, by exact_mod_cast hby1.2⟩
                    · exact not_overlap_1d hp hq hpq hs ht hst hy.symm
                        ⟨by exact_mod_cast hby2.1, by exact_mod_cast hby2.2⟩
                    · exact not_overlap_sameSide hs ht hst hp hq hpq hx hy
                        (sameSideStrictNat_to_real hss1)
                    · exact not_overlap_sameSide hp hq hpq hs ht hst hx.symm hy.symm
                        (sameSideStrictNat_to_real hss2)
          rcases checkAllEdgePairs_spec es hok he1 he2 he_ne with h12 | h21
          · exact hpair_symm a' b' c' d' h1 h2 hdiff h12
          · exact (hpair_symm c' d' a' b' h2 h1 (by tauto) h21).symm
        have hne_ab : a ≠ b := (maskGraph v mask).ne_of_adj hab
        have hne_cd : c ≠ d := (maskGraph v mask).ne_of_adj hcd
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hab_lt | hab_gt <;>
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_cd) with hcd_lt | hcd_gt
        · exact hdisj_norm a b c d hab_lt hcd_lt hab hcd (by tauto)
        · rw [openSegment_symm ℝ (f c) (f d)]
          exact hdisj_norm a b d c hab_lt hcd_gt hab hcd.symm (by tauto)
        · rw [openSegment_symm ℝ (f a) (f b)]
          exact hdisj_norm b a c d hab_gt hcd_lt hab.symm hcd (by tauto)
        · rw [openSegment_symm ℝ (f a) (f b), openSegment_symm ℝ (f c) (f d)]
          exact hdisj_norm b a d c hab_gt hcd_gt hab.symm hcd.symm (by tauto)
    · simp [hve] at hok
  · simp [hdist] at hok

/-! ### Section 3: Bitmask BFS 3-connectivity checker & ThreeConnected -/

def stepNeighbors : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: rest, vis =>
    if vis.beq 0 then 0
    else
      let r := stepNeighbors rest (vis / 2)
      if (vis % 2).beq 1 then a ||| r else r

def bfsFrontier (adj : List ℕ) (rem : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, vis, _ => vis.beq rem
  | k + 1, vis, front =>
    let next := stepNeighbors adj front &&& (rem - vis)
    if next.beq 0 then false
    else
      let vis' := vis + next
      if vis'.beq rem then true
      else bfsFrontier adj rem k vis' next

def findExpand (unreached : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _ => (0, 0)
  | au :: rest, cand, bitU =>
    if cand.beq 0 then (0, 0)
    else if (cand % 2).beq 1 then
      if (au &&& unreached).beq 0 then
        findExpand unreached rest (cand / 2) (bitU + bitU)
      else
        (bitU, au)
    else
      findExpand unreached rest (cand / 2) (bitU + bitU)

def buildCDS (adj : List ℕ) (remA : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, cds, cov => if cov.beq remA then some cds else none
  | k + 1, cds, cov =>
    if cov.beq remA then some cds
    else
      let (bitU, au) := findExpand (remA - cov) adj (cov - cds) 1
      if bitU.beq 0 then none
      else buildCDS adj remA k (cds + bitU) (cov ||| (au &&& remA))

def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m =>
    if m.beq 0 then 0
    else (m % 2) + popcount k (m / 2)

def checkBList (adj : List ℕ) (v full a bitA a0 a1 a2 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | kb + 1, b, bitB, maskB =>
    if maskB.beq 0 then true
    else if (maskB % 2).beq 1 then
      let rem := full - bitA - bitB
      let (start, aStart) :=
        if a.beq 0 then (if b.beq 1 then (4, a2) else (2, a1))
        else if b.beq 0 then (if a.beq 1 then (4, a2) else (2, a1))
        else (1, a0)
      let next0 := aStart &&& (rem - start)
      let ok :=
        if next0.beq 0 then false
        else
          let vis1 := start + next0
          if vis1.beq rem then true
          else bfsFrontier adj rem v vis1 next0
      if ok then checkBList adj v full a bitA a0 a1 a2 kb (b + 1) (bitB + bitB) (maskB / 2)
      else false
    else
      checkBList adj v full a bitA a0 a1 a2 kb (b + 1) (bitB + bitB) (maskB / 2)

def checkCDS0 (adj : List ℕ) (v full cds0 a0 a1 a2 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | ka + 1, a, bitA, cdsRem =>
    if cdsRem.beq 0 then true
    else if (cdsRem % 2).beq 1 then
      let remA := full - bitA
      let (rBit, aRoot) := if a.beq 0 then (2, a1) else (1, a0)
      let cov0 := rBit ||| (aRoot &&& remA)
      match buildCDS adj remA v rBit cov0 with
      | none => false
      | some cdsA =>
        let alreadyChecked := cds0 &&& (bitA - 1)
        let toCheck := cdsA - (cdsA &&& alreadyChecked)
        if checkBList adj v full a bitA a0 a1 a2 v 0 1 toCheck then
          checkCDS0 adj v full cds0 a0 a1 a2 ka (a + 1) (bitA + bitA) (cdsRem / 2)
        else false
    else
      checkCDS0 adj v full cds0 a0 a1 a2 ka (a + 1) (bitA + bitA) (cdsRem / 2)

def bfs3ConnOK (v mask : ℕ) : Bool :=
  if (3 : ℕ).blt v then
    let adj := maskAdjList v mask
    if adj.all (fun m => (3 : ℕ).ble (popcount v m)) then
      let full := 2 ^ v - 1
      let a0 := adj.getD 0 0
      let a1 := adj.getD 1 0
      let a2 := adj.getD 2 0
      match buildCDS adj full v 1 (1 ||| a0) with
      | none => false
      | some cds0 => checkCDS0 adj v full cds0 a0 a1 a2 v 0 1 cds0
    else false
  else false

private theorem stepNeighbors_testBit (l : List ℕ) (vis w : ℕ)
    (h : (stepNeighbors l vis).testBit w = true) :
    ∃ k < l.length, vis.testBit k = true ∧ (l.getD k 0).testBit w = true := by
  induction l generalizing vis with
  | nil => simp [stepNeighbors] at h
  | cons a rest ih =>
    unfold stepNeighbors at h
    by_cases h0 : vis.beq 0 = true
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hm : (vis % 2).beq 1 = true
      · simp only [hm, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true] at h
        rcases h with ha | hr
        · refine ⟨0, by simp, ?_, by simpa using ha⟩
          rw [Nat.testBit_zero, decide_eq_true_eq]
          exact Nat.eq_of_beq_eq_true hm
        · obtain ⟨k', hk', hv', ha'⟩ := ih (vis / 2) hr
          refine ⟨k' + 1, by simpa using Nat.succ_lt_succ hk', ?_, by simpa using ha'⟩
          rwa [Nat.testBit_succ]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨k', hk', hv', ha'⟩ := ih (vis / 2) h
        refine ⟨k' + 1, by simpa using Nat.succ_lt_succ hk', ?_, by simpa using ha'⟩
        rwa [Nat.testBit_succ]

private theorem induce_reachable_mono {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) {u w : V} {hu : u ∈ S} {hw : w ∈ S}
    (hr : (G.induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨w, hST hw⟩ := by
  obtain ⟨p⟩ := hr
  let hom : G.induce S →g G.induce T := ⟨fun x => ⟨x.val, hST x.property⟩, fun hxy => hxy⟩
  exact ⟨p.map hom⟩

private theorem bfsFrontier_spec (v mask rem : ℕ) (S : Set (Fin v))
    (hS : ∀ w : Fin v, w ∈ S ↔ rem.testBit w.val = true)
    (_hrem_bound : ∀ i, v ≤ i → rem.testBit i = false)
    (r : Fin v) (hr : r ∈ S) :
    ∀ (k vis front : ℕ)
      (hsub : ∀ i, vis.testBit i = true → rem.testBit i = true),
      (∀ i, front.testBit i = true → vis.testBit i = true) →
      (∀ u : Fin v, (hu : vis.testBit u.val = true) →
        ((maskGraph v mask).induce S).Reachable ⟨r, hr⟩ ⟨u, (hS u).mpr (hsub u.val hu)⟩) →
      bfsFrontier (maskAdjList v mask) rem k vis front = true →
      ∀ u : Fin v, (hu : u ∈ S) →
        ((maskGraph v mask).induce S).Reachable ⟨r, hr⟩ ⟨u, hu⟩ := by
  intro k
  induction k with
  | zero =>
    intro vis front hsub _ hreach hok u hu
    have heq : vis = rem := Nat.eq_of_beq_eq_true hok
    have huv : vis.testBit u.val = true := by rw [heq]; exact (hS u).mp hu
    exact hreach u huv
  | succ k' ih =>
    intro vis front hsub hfront hreach hok u hu
    unfold bfsFrontier at hok
    dsimp only at hok
    set next := stepNeighbors (maskAdjList v mask) front &&& (rem - vis)
    by_cases hn0 : next.beq 0 = true
    · simp [hn0] at hok
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hok
      have hnext_bit : ∀ i, next.testBit i =
          ((stepNeighbors (maskAdjList v mask) front).testBit i && (rem.testBit i && !vis.testBit i)) := by
        intro i
        simp only [next, Nat.testBit_land, testBit_sub_of_submask hsub]
      have hdisj : ∀ i, ¬(vis.testBit i = true ∧ next.testBit i = true) := by
        intro i ⟨hv, hn⟩
        rw [hnext_bit] at hn
        simp [hv] at hn
      have hvis'_bit : ∀ i, (vis + next).testBit i = (vis.testBit i || next.testBit i) :=
        testBit_add_of_disjoint hdisj
      have hsub' : ∀ i, (vis + next).testBit i = true → rem.testBit i = true := by
        intro i hi
        rw [hvis'_bit, Bool.or_eq_true] at hi
        rcases hi with hv | hn
        · exact hsub i hv
        · rw [hnext_bit] at hn
          simp only [Bool.and_eq_true] at hn
          exact hn.2.1
      have hfront' : ∀ i, next.testBit i = true → (vis + next).testBit i = true := by
        intro i hi
        rw [hvis'_bit, hi, Bool.or_true]
      have hreach' : ∀ w : Fin v, (hw : (vis + next).testBit w.val = true) →
          (maskGraph v mask |>.induce S).Reachable ⟨r, hr⟩ ⟨w, (hS w).mpr (hsub' w.val hw)⟩ := by
        intro w hw
        rw [hvis'_bit, Bool.or_eq_true] at hw
        rcases hw with hv | hn
        · exact hreach w hv
        · rw [hnext_bit] at hn
          simp only [Bool.and_eq_true] at hn
          obtain ⟨idx, hidx_lt, hf_idx, hadj_idx⟩ := stepNeighbors_testBit _ _ _ hn.1
          rw [maskAdjList_length] at hidx_lt
          let x : Fin v := ⟨idx, hidx_lt⟩
          have hx_vis : vis.testBit x.val = true := hfront x.val hf_idx
          have hx_S : x ∈ S := (hS x).mpr (hsub x.val hx_vis)
          have hrx := hreach x hx_vis
          have hxw : (maskGraph v mask).Adj x w := (maskAdjList_spec v mask x w).mp hadj_idx
          have hstep : (maskGraph v mask |>.induce S).Adj ⟨x, hx_S⟩ ⟨w, (hS w).mpr hn.2.1⟩ := hxw
          exact hrx.trans hstep.reachable
      by_cases hdone : (vis + next).beq rem = true
      · have heq : vis + next = rem := Nat.eq_of_beq_eq_true hdone
        have huv : (vis + next).testBit u.val = true := by rw [heq]; exact (hS u).mp hu
        exact hreach' u huv
      · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hok
        exact ih (vis + next) next hsub' hfront' hreach' hok u hu

private theorem findExpand_spec (unreached : ℕ) :
    ∀ (l : List ℕ) (cand idx : ℕ),
      (findExpand unreached l cand (2 ^ idx)).1 ≠ 0 →
      ∃ k < l.length,
        (findExpand unreached l cand (2 ^ idx)).1 = 2 ^ (idx + k) ∧
        (findExpand unreached l cand (2 ^ idx)).2 = l.getD k 0 ∧
        cand.testBit k = true := by
  intro l
  induction l with
  | nil =>
    intro cand idx hne
    simp [findExpand] at hne
  | cons au rest ih =>
    intro cand idx hne
    unfold findExpand at hne ⊢
    by_cases h0 : cand.beq 0 = true
    · simp [h0] at hne
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hpow : 2 ^ idx + 2 ^ idx = 2 ^ (idx + 1) := by rw [Nat.pow_succ]; omega
      by_cases hm : (cand % 2).beq 1 = true
      · simp only [hm, ↓reduceIte] at hne ⊢
        by_cases hz : (au &&& unreached).beq 0 = true
        · simp only [hz, ↓reduceIte, hpow] at hne ⊢
          obtain ⟨k', hk', h1, h2, h3⟩ := ih (cand / 2) (idx + 1) hne
          refine ⟨k' + 1, by simpa using Nat.succ_lt_succ hk', ?_, by simpa using h2, ?_⟩
          · have : idx + 1 + k' = idx + (k' + 1) := by omega
            rwa [← this]
          · rwa [Nat.testBit_succ]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          refine ⟨0, by simp, by simp, by simp, ?_⟩
          rw [Nat.testBit_zero, decide_eq_true_eq]
          exact Nat.eq_of_beq_eq_true hm
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, hpow] at hne ⊢
        obtain ⟨k', hk', h1, h2, h3⟩ := ih (cand / 2) (idx + 1) hne
        refine ⟨k' + 1, by simpa using Nat.succ_lt_succ hk', ?_, by simpa using h2, ?_⟩
        · have : idx + 1 + k' = idx + (k' + 1) := by omega
          rwa [← this]
        · rwa [Nat.testBit_succ]

private theorem buildCDS_spec (v mask remA : ℕ) (r : Fin v)
    (_hremA_bound : ∀ i, v ≤ i → remA.testBit i = false) :
    ∀ (k cds cov cdsFinal : ℕ),
      (∀ i, cds.testBit i = true → cov.testBit i = true) →
      (∀ i, cov.testBit i = true → remA.testBit i = true) →
      (hr : cds.testBit r.val = true) →
      (∀ u : Fin v, (hu : cds.testBit u.val = true) →
        ((maskGraph v mask).induce {w : Fin v | cds.testBit w.val = true}).Reachable
          ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ w : Fin v, cov.testBit w.val = true →
        cds.testBit w.val = true ∨ ∃ u : Fin v, cds.testBit u.val = true ∧ (maskGraph v mask).Adj u w) →
      buildCDS (maskAdjList v mask) remA k cds cov = some cdsFinal →
      ∃ hr' : cdsFinal.testBit r.val = true,
        (∀ i, cdsFinal.testBit i = true → remA.testBit i = true) ∧
        (∀ u : Fin v, (hu : cdsFinal.testBit u.val = true) →
          ((maskGraph v mask).induce {w : Fin v | cdsFinal.testBit w.val = true}).Reachable
            ⟨r, hr'⟩ ⟨u, hu⟩) ∧
        (∀ w : Fin v, remA.testBit w.val = true →
          cdsFinal.testBit w.val = true ∨
          ∃ u : Fin v, cdsFinal.testBit u.val = true ∧ (maskGraph v mask).Adj u w) := by
  intro k
  induction k with
  | zero =>
    intro cds cov cdsFinal hcc hcr hr hconn hdom hres
    unfold buildCDS at hres
    by_cases heq : cov.beq remA = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      have hcov : cov = remA := Nat.eq_of_beq_eq_true heq
      refine ⟨hr, fun i hi => hcr i (hcc i hi), hconn, ?_⟩
      intro w hw
      rw [← hcov] at hw
      exact hdom w hw
    · simp [heq] at hres
  | succ k' ih =>
    intro cds cov cdsFinal hcc hcr hr hconn hdom hres
    unfold buildCDS at hres
    by_cases heq : cov.beq remA = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      have hcov : cov = remA := Nat.eq_of_beq_eq_true heq
      refine ⟨hr, fun i hi => hcr i (hcc i hi), hconn, ?_⟩
      intro w hw
      rw [← hcov] at hw
      exact hdom w hw
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hres
      set fe := findExpand (remA - cov) (maskAdjList v mask) (cov - cds) 1
      by_cases hfz : fe.1.beq 0 = true
      · simp [fe, hfz] at hres
      · simp only [fe, hfz, Bool.false_eq_true, ↓reduceIte] at hres
        have hne0 : fe.1 ≠ 0 := fun h0 => by
          have : fe.1.beq 0 = true := by simp [h0]
          simp [this] at hfz
        have hfe := findExpand_spec (remA - cov) (maskAdjList v mask) (cov - cds) 0 hne0
        obtain ⟨uIdx, huIdx_lt, hbitU, hau, hcand⟩ := hfe
        have hbitU' : fe.1 = 2 ^ uIdx := by simpa [fe] using hbitU
        have hau' : fe.2 = (maskAdjList v mask).getD uIdx 0 := by simpa [fe] using hau
        rw [maskAdjList_length] at huIdx_lt
        let uFin : Fin v := ⟨uIdx, huIdx_lt⟩
        rw [testBit_sub_of_submask hcc] at hcand
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcand
        have hu_cov : cov.testBit uIdx = true := hcand.1
        have hu_ncds : cds.testBit uIdx = false := hcand.2
        have hdisj : ∀ i, ¬(cds.testBit i = true ∧ (2 ^ uIdx).testBit i = true) := by
          intro i ⟨h1, h2⟩
          rw [Nat.testBit_two_pow, decide_eq_true_eq] at h2
          subst h2
          simp [hu_ncds] at h1
        have hcds'_bit : ∀ i, (cds + fe.1).testBit i = (cds.testBit i || decide (uIdx = i)) := by
          intro i
          rw [hbitU', testBit_add_of_disjoint hdisj i, Nat.testBit_two_pow]
        have hcov'_bit : ∀ i, (cov ||| (fe.2 &&& remA)).testBit i =
            (cov.testBit i || (fe.2.testBit i && remA.testBit i)) := by
          intro i
          rw [Nat.testBit_lor, Nat.testBit_land]
        have hcc' : ∀ i, (cds + fe.1).testBit i = true → (cov ||| (fe.2 &&& remA)).testBit i = true := by
          intro i hi
          rw [hcds'_bit, Bool.or_eq_true, decide_eq_true_eq] at hi
          rw [hcov'_bit, Bool.or_eq_true]
          rcases hi with hc | rfl
          · exact Or.inl (hcc i hc)
          · exact Or.inl hu_cov
        have hcr' : ∀ i, (cov ||| (fe.2 &&& remA)).testBit i = true → remA.testBit i = true := by
          intro i hi
          rw [hcov'_bit, Bool.or_eq_true, Bool.and_eq_true] at hi
          rcases hi with h1 | ⟨_, h2⟩
          · exact hcr i h1
          · exact h2
        have hr' : (cds + fe.1).testBit r.val = true := by
          rw [hcds'_bit, hr, Bool.true_or]
        have hsub_cds : {w : Fin v | cds.testBit w.val = true} ⊆
            {w : Fin v | (cds + fe.1).testBit w.val = true} := by
          intro w hw
          show (cds + fe.1).testBit w.val = true
          rw [hcds'_bit, hw, Bool.true_or]
        have hconn' : ∀ x : Fin v, (hx : (cds + fe.1).testBit x.val = true) →
            ((maskGraph v mask).induce {w : Fin v | (cds + fe.1).testBit w.val = true}).Reachable
              ⟨r, hr'⟩ ⟨x, hx⟩ := by
          intro x hx
          have hx_or := hx
          rw [hcds'_bit, Bool.or_eq_true, decide_eq_true_eq] at hx_or
          rcases hx_or with hxc | hxu
          · exact induce_reachable_mono hsub_cds (hconn x hxc)
          · have hx_eq : x = uFin := Fin.ext hxu.symm
            subst hx_eq
            rcases hdom uFin hu_cov with huc | ⟨y, hy_cds, hyu⟩
            · simp [uFin, hu_ncds] at huc
            · have hry := induce_reachable_mono hsub_cds (hconn y hy_cds)
              have hstep : ((maskGraph v mask).induce
                  {w : Fin v | (cds + fe.1).testBit w.val = true}).Adj
                  ⟨y, hsub_cds hy_cds⟩ ⟨uFin, hx⟩ := hyu
              exact hry.trans hstep.reachable
        have hdom' : ∀ w : Fin v, (cov ||| (fe.2 &&& remA)).testBit w.val = true →
            (cds + fe.1).testBit w.val = true ∨
            ∃ x : Fin v, (cds + fe.1).testBit x.val = true ∧ (maskGraph v mask).Adj x w := by
          intro w hw
          rw [hcov'_bit, Bool.or_eq_true, Bool.and_eq_true] at hw
          rcases hw with hwc | ⟨hfe2, _⟩
          · rcases hdom w hwc with hwc2 | ⟨y, hy, hyw⟩
            · exact Or.inl (hsub_cds hwc2)
            · exact Or.inr ⟨y, hsub_cds hy, hyw⟩
          · right
            refine ⟨uFin, ?_, ?_⟩
            · rw [hcds'_bit]; simp [uFin]
            · rw [hau'] at hfe2
              exact (maskAdjList_spec v mask uFin w).mp hfe2
        exact ih (cds + fe.1) (cov ||| (fe.2 &&& remA)) cdsFinal hcc' hcr' hr' hconn' hdom' hres

private theorem connected_of_cds {v mask remA cdsFinal : ℕ} {r : Fin v}
    {B : Set (Fin v)}
    (hB_sub : ∀ w : Fin v, w ∈ B → remA.testBit w.val = true)
    (hcds_sub : ∀ w : Fin v, cdsFinal.testBit w.val = true → w ∈ B)
    (hr : cdsFinal.testBit r.val = true)
    (hconn : ∀ u : Fin v, (hu : cdsFinal.testBit u.val = true) →
      (maskGraph v mask |>.induce {w : Fin v | cdsFinal.testBit w.val = true}).Reachable
        ⟨r, hr⟩ ⟨u, hu⟩)
    (hdom : ∀ w : Fin v, remA.testBit w.val = true →
      cdsFinal.testBit w.val = true ∨
      ∃ u : Fin v, cdsFinal.testBit u.val = true ∧ (maskGraph v mask).Adj u w) :
    (maskGraph v mask |>.induce B).Connected := by
  have hrB : r ∈ B := hcds_sub r hr
  have hreach : ∀ x : B, (maskGraph v mask |>.induce B).Reachable ⟨r, hrB⟩ x := by
    rintro ⟨x, hxB⟩
    rcases hdom x (hB_sub x hxB) with hxc | ⟨u, huc, hux⟩
    · exact induce_reachable_mono hcds_sub (hconn x hxc)
    · have hru := induce_reachable_mono hcds_sub (hconn u huc)
      have hstep : (maskGraph v mask |>.induce B).Adj ⟨u, hcds_sub u huc⟩ ⟨x, hxB⟩ := hux
      exact hru.trans hstep.reachable
  refine SimpleGraph.Connected.mk ?_ (nonempty := ⟨⟨r, hrB⟩⟩)
  intro x y
  exact (hreach x).symm.trans (hreach y)

private theorem checkBList_spec (v mask a : ℕ) (hv : 3 < v) (ha : a < v) :
    ∀ (kb b maskB : ℕ),
      checkBList (maskAdjList v mask) v (2 ^ v - 1) a (2 ^ a)
        ((maskAdjList v mask).getD 0 0)
        ((maskAdjList v mask).getD 1 0)
        ((maskAdjList v mask).getD 2 0)
        kb b (2 ^ b) maskB = true →
      ∀ d < kb, maskB.testBit d = true → (hbd_lt : b + d < v) → b + d ≠ a →
        ((maskGraph v mask).induce
          ({(⟨a, ha⟩ : Fin v), ⟨b + d, hbd_lt⟩} : Set (Fin v))ᶜ).Connected := by
  intro kb
  induction kb with
  | zero => intro b maskB _ d hd; omega
  | succ kb' ih =>
    intro b maskB hok d hd hbit hbd_lt hbd_ne
    unfold checkBList at hok
    by_cases h0 : maskB.beq 0 = true
    · have hm0 : maskB = 0 := Nat.eq_of_beq_eq_true h0
      subst hm0; simp at hbit
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
      have hpow : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
      by_cases hm : (maskB % 2).beq 1 = true
      · simp only [hm, ↓reduceIte, hpow] at hok
        cases d with
        | zero =>
          simp only [Nat.add_zero] at hbd_lt hbd_ne ⊢
          set full := 2 ^ v - 1
          set rem := full - 2 ^ a - 2 ^ b
          have hsub_a : ∀ i, (2 ^ a).testBit i = true → full.testBit i = true := by
            intro i hi
            rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
            subst hi
            simp [full, Nat.testBit_two_pow_sub_one, ha]
          have hsub_b : ∀ i, (2 ^ b).testBit i = true → (full - 2 ^ a).testBit i = true := by
            intro i hi
            rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
            subst hi
            rw [testBit_sub_of_submask hsub_a]
            simp [full, Nat.testBit_two_pow_sub_one, hbd_lt, hbd_ne.symm]
          have hrem_bit : ∀ i, rem.testBit i = (decide (i < v) && !decide (a = i) && !decide (b = i)) := by
            intro i
            simp only [rem, testBit_sub_of_submask hsub_b, testBit_sub_of_submask hsub_a,
              full, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
          have hrem_bound : ∀ i, v ≤ i → rem.testBit i = false := by
            intro i hi
            rw [hrem_bit]
            have : decide (i < v) = false := by simp [Nat.not_lt.mpr hi]
            simp [this]
          set S : Set (Fin v) := ({(⟨a, ha⟩ : Fin v), ⟨b, hbd_lt⟩} : Set (Fin v))ᶜ
          have hS : ∀ w : Fin v, w ∈ S ↔ rem.testBit w.val = true := by
            intro w
            rw [hrem_bit]
            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
              w.isLt, true_and]
            constructor
            · intro h
              refine ⟨fun h1 => h (Or.inl (Fin.ext h1.symm)),
                fun h2 => h (Or.inr (Fin.ext h2.symm))⟩
            · rintro ⟨h1, h2⟩ (rfl | rfl)
              · exact h1 rfl
              · exact h2 rfl
          set rIdx : ℕ :=
            if a.beq 0 then (if b.beq 1 then 2 else 1)
            else if b.beq 0 then (if a.beq 1 then 2 else 1)
            else 0
          have hr_lt : rIdx < v := by
            dsimp only [rIdx]
            split_ifs <;> omega
          have hr_ne_a : rIdx ≠ a := by
            dsimp only [rIdx]
            by_cases ha0 : a.beq 0 = true
            · have ha0' := Nat.eq_of_beq_eq_true ha0
              simp only [ha0, ↓reduceIte]
              split <;> omega
            · have ha0' : a ≠ 0 := fun h => by simp [h] at ha0
              simp only [ha0, Bool.false_eq_true, ↓reduceIte]
              by_cases hb0 : b.beq 0 = true
              · simp only [hb0, ↓reduceIte]
                by_cases ha1 : a.beq 1 = true
                · have ha1' := Nat.eq_of_beq_eq_true ha1
                  simp [ha1]; omega
                · have ha1' : a ≠ 1 := fun h => by simp [h] at ha1
                  simp [ha1]; omega
              · simp [hb0]; omega
          have hr_ne_b : rIdx ≠ b := by
            dsimp only [rIdx]
            by_cases ha0 : a.beq 0 = true
            · simp only [ha0, ↓reduceIte]
              by_cases hb1 : b.beq 1 = true
              · have hb1' := Nat.eq_of_beq_eq_true hb1
                simp [hb1]; omega
              · have hb1' : b ≠ 1 := fun h => by simp [h] at hb1
                simp [hb1]; omega
            · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
              by_cases hb0 : b.beq 0 = true
              · have hb0' := Nat.eq_of_beq_eq_true hb0
                simp only [hb0, ↓reduceIte]
                split <;> omega
              · have hb0' : b ≠ 0 := fun h => by simp [h] at hb0
                simp [hb0]; omega
          let rFin : Fin v := ⟨rIdx, hr_lt⟩
          have hr_S : rFin ∈ S := by
            rw [hS, hrem_bit]
            simp [rFin, hr_lt, hr_ne_a.symm, hr_ne_b.symm]
          have hpair_eq :
              (if a.beq 0 then (if b.beq 1 then (4, (maskAdjList v mask).getD 2 0)
                  else (2, (maskAdjList v mask).getD 1 0))
               else if b.beq 0 then (if a.beq 1 then (4, (maskAdjList v mask).getD 2 0)
                  else (2, (maskAdjList v mask).getD 1 0))
               else (1, (maskAdjList v mask).getD 0 0)) =
              (2 ^ rIdx, (maskAdjList v mask).getD rIdx 0) := by
            dsimp only [rIdx]
            by_cases ha0 : a.beq 0 = true
            · simp only [ha0, ↓reduceIte]
              by_cases hb1 : b.beq 1 = true <;> simp [hb1]
            · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
              by_cases hb0 : b.beq 0 = true
              · simp only [hb0, ↓reduceIte]
                by_cases ha1 : a.beq 1 = true <;> simp [ha1]
              · simp [hb0]
          rw [hpair_eq] at hok
          dsimp only at hok
          set start := 2 ^ rIdx
          set aStart := (maskAdjList v mask).getD rIdx 0
          set next0 := aStart &&& (rem - start)
          have hok_cur :
              (if next0.beq 0 then false
               else if (start + next0).beq rem then true
               else bfsFrontier (maskAdjList v mask) rem v (start + next0) next0) = true := by
            cases hc : (if next0.beq 0 then false
              else if (start + next0).beq rem then true
              else bfsFrontier (maskAdjList v mask) rem v (start + next0) next0)
            · rw [hc] at hok; simp at hok
            · rfl
          by_cases hn0 : next0.beq 0 = true
          · simp [hn0] at hok_cur
          · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hok_cur
            have hstart_sub : ∀ i, start.testBit i = true → rem.testBit i = true := by
              intro i hi
              rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
              subst hi
              exact (hS rFin).mp hr_S
            have hnext0_bit : ∀ i, next0.testBit i =
                (aStart.testBit i && (rem.testBit i && !start.testBit i)) := by
              intro i
              simp only [next0, Nat.testBit_land, testBit_sub_of_submask hstart_sub]
            have hdisj0 : ∀ i, ¬(start.testBit i = true ∧ next0.testBit i = true) := by
              intro i ⟨h1, h2⟩
              rw [hnext0_bit] at h2
              simp [h1] at h2
            have hvis1_bit : ∀ i, (start + next0).testBit i = (start.testBit i || next0.testBit i) :=
              testBit_add_of_disjoint hdisj0
            have hsub1 : ∀ i, (start + next0).testBit i = true → rem.testBit i = true := by
              intro i hi
              rw [hvis1_bit, Bool.or_eq_true] at hi
              rcases hi with h1 | h2
              · exact hstart_sub i h1
              · rw [hnext0_bit] at h2
                simp only [Bool.and_eq_true] at h2
                exact h2.2.1
            have hfront1 : ∀ i, next0.testBit i = true → (start + next0).testBit i = true := by
              intro i hi
              rw [hvis1_bit, hi, Bool.or_true]
            have hreach1 : ∀ w : Fin v, (hw : (start + next0).testBit w.val = true) →
                (maskGraph v mask |>.induce S).Reachable ⟨rFin, hr_S⟩ ⟨w, (hS w).mpr (hsub1 w.val hw)⟩ := by
              intro w hw
              rw [hvis1_bit, Bool.or_eq_true] at hw
              rcases hw with h1 | h2
              · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h1
                have hw_eq : w = rFin := Fin.ext h1.symm
                subst hw_eq
                exact SimpleGraph.Reachable.refl _
              · rw [hnext0_bit] at h2
                simp only [Bool.and_eq_true] at h2
                have hadj : (maskGraph v mask).Adj rFin w := (maskAdjList_spec v mask rFin w).mp h2.1
                have hstep : (maskGraph v mask |>.induce S).Adj ⟨rFin, hr_S⟩ ⟨w, (hS w).mpr h2.2.1⟩ := hadj
                exact hstep.reachable
            have hall_reach : ∀ w : Fin v, (hw : w ∈ S) →
                (maskGraph v mask |>.induce S).Reachable ⟨rFin, hr_S⟩ ⟨w, hw⟩ := by
              by_cases hdone : (start + next0).beq rem = true
              · intro w hw
                have heq : start + next0 = rem := Nat.eq_of_beq_eq_true hdone
                have hwv : (start + next0).testBit w.val = true := by rw [heq]; exact (hS w).mp hw
                exact hreach1 w hwv
              · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hok_cur
                exact bfsFrontier_spec v mask rem S hS hrem_bound rFin hr_S v
                  (start + next0) next0 hsub1 hfront1 hreach1 hok_cur
            refine SimpleGraph.Connected.mk ?_ (nonempty := ⟨⟨rFin, hr_S⟩⟩)
            rintro ⟨x, hx⟩ ⟨y, hy⟩
            exact (hall_reach x hx).symm.trans (hall_reach y hy)
        | succ d' =>
          have hok_tail : checkBList (maskAdjList v mask) v (2 ^ v - 1) a (2 ^ a)
              ((maskAdjList v mask).getD 0 0) ((maskAdjList v mask).getD 1 0)
              ((maskAdjList v mask).getD 2 0) kb' (b + 1) (2 ^ (b + 1)) (maskB / 2) = true := by
            have hite : ∀ c x : Bool, (if c = true then x else false) = true → x = true := by
              intro c x h; cases c <;> simp_all
            exact hite _ _ hok
          rw [Nat.testBit_succ] at hbit
          have hrec := ih (b + 1) (maskB / 2) hok_tail d' (by omega) hbit (by omega) (by omega)
          have hfin : (⟨b + 1 + d', by omega⟩ : Fin v) = ⟨b + (d' + 1), hbd_lt⟩ := Fin.ext (by dsimp; omega)
          rwa [hfin] at hrec
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, hpow] at hok
        cases d with
        | zero =>
          rw [Nat.testBit_zero, decide_eq_true_eq] at hbit
          have : (maskB % 2).beq 1 = true := by simp [hbit]
          simp [this] at hm
        | succ d' =>
          rw [Nat.testBit_succ] at hbit
          have hrec := ih (b + 1) (maskB / 2) hok d' (by omega) hbit (by omega) (by omega)
          have hfin : (⟨b + 1 + d', by omega⟩ : Fin v) = ⟨b + (d' + 1), hbd_lt⟩ := Fin.ext (by dsimp; omega)
          rwa [hfin] at hrec

private theorem checkCDS0_spec (v mask cds0 : ℕ) (hv : 3 < v) :
    ∀ (ka a cdsRem : ℕ),
      checkCDS0 (maskAdjList v mask) v (2 ^ v - 1) cds0
        ((maskAdjList v mask).getD 0 0)
        ((maskAdjList v mask).getD 1 0)
        ((maskAdjList v mask).getD 2 0)
        ka a (2 ^ a) cdsRem = true →
      ∀ d < ka, cdsRem.testBit d = true → (had_lt : a + d < v) →
        ∀ b : Fin v, b.val ≠ a + d → ¬(cds0.testBit b.val = true ∧ b.val < a + d) →
          ((maskGraph v mask).induce
            ({(⟨a + d, had_lt⟩ : Fin v), b} : Set (Fin v))ᶜ).Connected := by
  intro ka
  induction ka with
  | zero => intro a cdsRem _ d hd; omega
  | succ ka' ih =>
    intro a cdsRem hok d hd hbit had_lt b hba hnot_prev
    unfold checkCDS0 at hok
    by_cases h0 : cdsRem.beq 0 = true
    · have hc0 : cdsRem = 0 := Nat.eq_of_beq_eq_true h0
      subst hc0; simp at hbit
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
      have hpow : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
      by_cases hm : (cdsRem % 2).beq 1 = true
      · simp only [hm, ↓reduceIte, hpow] at hok
        cases d with
        | zero =>
          simp only [Nat.add_zero] at had_lt hba hnot_prev ⊢
          set full := 2 ^ v - 1
          set remA := full - 2 ^ a
          set rIdx := if a.beq 0 then 1 else 0
          have hr_lt : rIdx < v := by dsimp only [rIdx]; split <;> omega
          have hr_ne_a : rIdx ≠ a := by
            dsimp only [rIdx]
            by_cases ha0 : a.beq 0 = true
            · have := Nat.eq_of_beq_eq_true ha0; simp [ha0]; omega
            · have : a ≠ 0 := fun h => by simp [h] at ha0
              simp [ha0]; omega
          let rFin : Fin v := ⟨rIdx, hr_lt⟩
          have hpair_eq :
              (if a.beq 0 then (2, (maskAdjList v mask).getD 1 0)
               else (1, (maskAdjList v mask).getD 0 0)) =
              (2 ^ rIdx, (maskAdjList v mask).getD rIdx 0) := by
            dsimp only [rIdx]
            by_cases ha0 : a.beq 0 = true <;> simp [ha0]
          rw [hpair_eq] at hok
          dsimp only at hok
          cases hcdsA : buildCDS (maskAdjList v mask) remA v (2 ^ rIdx)
              (2 ^ rIdx ||| ((maskAdjList v mask).getD rIdx 0 &&& remA)) with
          | none => rw [hcdsA] at hok; simp at hok
          | some cdsA =>
            rw [hcdsA] at hok
            dsimp only at hok
            have hchkB : checkBList (maskAdjList v mask) v full a (2 ^ a)
                ((maskAdjList v mask).getD 0 0) ((maskAdjList v mask).getD 1 0)
                ((maskAdjList v mask).getD 2 0) v 0 1
                (cdsA - (cdsA &&& (cds0 &&& (2 ^ a - 1)))) = true := by
              cases hc : checkBList (maskAdjList v mask) v full a (2 ^ a)
                  ((maskAdjList v mask).getD 0 0) ((maskAdjList v mask).getD 1 0)
                  ((maskAdjList v mask).getD 2 0) v 0 1
                  (cdsA - (cdsA &&& (cds0 &&& (2 ^ a - 1))))
              · rw [hc] at hok; simp at hok
              · rfl
            have hsub_a : ∀ i, (2 ^ a).testBit i = true → full.testBit i = true := by
              intro i hi
              rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
              subst hi
              simp [full, Nat.testBit_two_pow_sub_one, had_lt]
            have hremA_bit : ∀ i, remA.testBit i = (decide (i < v) && !decide (a = i)) := by
              intro i
              simp only [remA, testBit_sub_of_submask hsub_a, full, Nat.testBit_two_pow_sub_one,
                Nat.testBit_two_pow]
            have hremA_bound : ∀ i, v ≤ i → remA.testBit i = false := by
              intro i hi
              rw [hremA_bit]
              have : decide (i < v) = false := by simp [Nat.not_lt.mpr hi]
              simp [this]
            have hr_remA : remA.testBit rIdx = true := by
              rw [hremA_bit]; simp [hr_lt, hr_ne_a.symm]
            have hcds0_sub : ∀ i, (2 ^ rIdx).testBit i = true →
                (2 ^ rIdx ||| ((maskAdjList v mask).getD rIdx 0 &&& remA)).testBit i = true := by
              intro i hi; rw [Nat.testBit_lor, hi, Bool.true_or]
            have hcov0_sub : ∀ i, (2 ^ rIdx ||| ((maskAdjList v mask).getD rIdx 0 &&& remA)).testBit i = true →
                remA.testBit i = true := by
              intro i hi
              rw [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true] at hi
              rcases hi with h1 | ⟨_, h2⟩
              · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h1
                subst h1; exact hr_remA
              · exact h2
            have hr_bit : ((2 : ℕ) ^ rIdx).testBit rFin.val = true := by
              simp [rFin]
            have hconn0 : ∀ u : Fin v, (hu : ((2 : ℕ) ^ rIdx).testBit u.val = true) →
                ((maskGraph v mask).induce {w : Fin v | ((2 : ℕ) ^ rIdx).testBit w.val = true}).Reachable
                  ⟨rFin, hr_bit⟩ ⟨u, hu⟩ := by
              intro u hu
              rw [Nat.testBit_two_pow, decide_eq_true_eq] at hu
              have hu_eq : u = rFin := Fin.ext hu.symm
              subst hu_eq
              exact SimpleGraph.Reachable.refl _
            have hdom0 : ∀ w : Fin v,
                (2 ^ rIdx ||| ((maskAdjList v mask).getD rIdx 0 &&& remA)).testBit w.val = true →
                (2 ^ rIdx).testBit w.val = true ∨
                ∃ u : Fin v, (2 ^ rIdx).testBit u.val = true ∧ (maskGraph v mask).Adj u w := by
              intro w hw
              rw [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true] at hw
              rcases hw with h1 | ⟨h2, _⟩
              · exact Or.inl h1
              · right
                exact ⟨rFin, hr_bit, (maskAdjList_spec v mask rFin w).mp h2⟩
            obtain ⟨hcdsA_r, hcdsA_sub, hcdsA_conn, hcdsA_dom⟩ :=
              buildCDS_spec v mask remA rFin hremA_bound v (2 ^ rIdx)
                (2 ^ rIdx ||| ((maskAdjList v mask).getD rIdx 0 &&& remA)) cdsA
                hcds0_sub hcov0_sub hr_bit hconn0 hdom0 hcdsA
            by_cases hb_cdsA : cdsA.testBit b.val = true
            · -- b is in cdsA, and not previously checked -> in toCheck!
              have hsub_tc : ∀ i, (cdsA &&& (cds0 &&& (2 ^ a - 1))).testBit i = true →
                  cdsA.testBit i = true := by
                intro i hi
                rw [Nat.testBit_land, Bool.and_eq_true] at hi
                exact hi.1
              have htc_bit : (cdsA - (cdsA &&& (cds0 &&& (2 ^ a - 1)))).testBit b.val = true := by
                rw [testBit_sub_of_submask hsub_tc]
                rw [Nat.testBit_land, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
                have hnot : (cds0.testBit b.val && decide (b.val < a)) = false := by
                  cases h1 : cds0.testBit b.val <;> cases h2 : decide (b.val < a)
                  · rfl
                  · rfl
                  · rfl
                  · exact absurd ⟨h1, of_decide_eq_true h2⟩ hnot_prev
                simp [hb_cdsA, hnot]
              have hres := checkBList_spec v mask a hv had_lt v 0
                (cdsA - (cdsA &&& (cds0 &&& (2 ^ a - 1)))) hchkB b.val b.isLt htc_bit
                (by simp) (by simpa using hba)
              have hfin : (⟨0 + b.val, by omega⟩ : Fin v) = b := Fin.ext (by simp)
              rwa [hfin] at hres
            · -- b is NOT in cdsA -> cdsA ⊆ ({a, b})ᶜ -> connected via cdsA!
              have hB_sub : ∀ w : Fin v, w ∈ ({(⟨a, had_lt⟩ : Fin v), b} : Set (Fin v))ᶜ →
                  remA.testBit w.val = true := by
                intro w hw
                rw [hremA_bit]
                have hwa : w.val ≠ a := fun h => hw (Or.inl (Fin.ext h))
                simp [w.isLt, hwa.symm]
              have hcds_in_B : ∀ w : Fin v, cdsA.testBit w.val = true →
                  w ∈ ({(⟨a, had_lt⟩ : Fin v), b} : Set (Fin v))ᶜ := by
                rintro w hw (h1 | h2)
                · have hrw := hcdsA_sub w.val hw
                  rw [hremA_bit] at hrw
                  have hwa : w.val = a := congrArg Fin.val h1
                  simp [hwa] at hrw
                · subst h2
                  exact hb_cdsA hw
              exact connected_of_cds hB_sub hcds_in_B hcdsA_r hcdsA_conn hcdsA_dom
        | succ d' =>
          have hok_tail : checkCDS0 (maskAdjList v mask) v (2 ^ v - 1) cds0
              ((maskAdjList v mask).getD 0 0) ((maskAdjList v mask).getD 1 0)
              ((maskAdjList v mask).getD 2 0) ka' (a + 1) (2 ^ (a + 1)) (cdsRem / 2) = true := by
            cases hm2 : buildCDS (maskAdjList v mask) (2 ^ v - 1 - 2 ^ a) v
                (if a.beq 0 then (2, (maskAdjList v mask).getD 1 0)
                  else (1, (maskAdjList v mask).getD 0 0)).1
                ((if a.beq 0 then (2, (maskAdjList v mask).getD 1 0)
                  else (1, (maskAdjList v mask).getD 0 0)).1 |||
                 ((if a.beq 0 then (2, (maskAdjList v mask).getD 1 0)
                  else (1, (maskAdjList v mask).getD 0 0)).2 &&& (2 ^ v - 1 - 2 ^ a))) with
            | none => rw [hm2] at hok; simp at hok
            | some cdsA =>
              rw [hm2] at hok
              dsimp only at hok
              cases hcB : checkBList (maskAdjList v mask) v (2 ^ v - 1) a (2 ^ a)
                  ((maskAdjList v mask).getD 0 0) ((maskAdjList v mask).getD 1 0)
                  ((maskAdjList v mask).getD 2 0) v 0 1
                  (cdsA - (cdsA &&& (cds0 &&& (2 ^ a - 1))))
              · rw [hcB] at hok; simp at hok
              · rw [hcB] at hok; exact hok
          rw [Nat.testBit_succ] at hbit
          have hrec := ih (a + 1) (cdsRem / 2) hok_tail d' (by omega) hbit (by omega)
            b (by omega) (by intro ⟨h1, h2⟩; exact hnot_prev ⟨h1, by omega⟩)
          have hfin : (⟨a + 1 + d', by omega⟩ : Fin v) = ⟨a + (d' + 1), had_lt⟩ := Fin.ext (by dsimp; omega)
          rwa [hfin] at hrec
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, hpow] at hok
        cases d with
        | zero =>
          rw [Nat.testBit_zero, decide_eq_true_eq] at hbit
          have : (cdsRem % 2).beq 1 = true := by simp [hbit]
          simp [this] at hm
        | succ d' =>
          rw [Nat.testBit_succ] at hbit
          have hrec := ih (a + 1) (cdsRem / 2) hok d' (by omega) hbit (by omega)
            b (by omega) (by intro ⟨h1, h2⟩; exact hnot_prev ⟨h1, by omega⟩)
          have hfin : (⟨a + 1 + d', by omega⟩ : Fin v) = ⟨a + (d' + 1), had_lt⟩ := Fin.ext (by dsimp; omega)
          rwa [hfin] at hrec

private theorem popcount_eq_filter_range (k m : ℕ) :
    popcount k m = ((List.range k).filter (fun i => m.testBit i)).length := by
  induction k generalizing m with
  | zero => rfl
  | succ k' ih =>
    unfold popcount
    by_cases h0 : m.beq 0 = true
    · have hm0 : m = 0 := Nat.eq_of_beq_eq_true h0
      subst hm0
      simp
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rw [ih (m / 2), List.range_succ_eq_map, List.filter_cons]
      have hmap : ((List.range k').map Nat.succ).filter (fun i => m.testBit i) =
          ((List.range k').filter (fun i => (m / 2).testBit i)).map Nat.succ := by
        rw [List.filter_map]
        have hfn : ((fun i => m.testBit i) ∘ Nat.succ) = (fun i => (m / 2).testBit i) :=
          funext (Nat.testBit_succ m)
        rw [hfn]
      rw [hmap]
      by_cases hbit0 : m.testBit 0 = true
      · simp only [hbit0, ↓reduceIte, List.length_cons, List.length_map]
        rw [Nat.testBit_zero, decide_eq_true_eq] at hbit0
        omega
      · have hbit0' : m.testBit 0 = false := Bool.eq_false_iff.mpr hbit0
        simp only [hbit0', Bool.false_eq_true, ↓reduceIte, List.length_map]
        have hm2 : m % 2 = 0 := by
          by_contra hne
          have h1 : m % 2 = 1 := by omega
          have : m.testBit 0 = true := by rw [Nat.testBit_zero]; simp [h1]
          exact hbit0 this
        omega

private theorem exists_three_neighbors (v mask : ℕ) (u : Fin v)
    (hdeg : 3 ≤ popcount v ((maskAdjList v mask).getD u.val 0)) :
    ∃ w1 w2 w3 : Fin v,
      w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      (maskGraph v mask).Adj u w1 ∧ (maskGraph v mask).Adj u w2 ∧ (maskGraph v mask).Adj u w3 := by
  rw [popcount_eq_filter_range] at hdeg
  set L := (List.range v).filter (fun i => ((maskAdjList v mask).getD u.val 0).testBit i)
  have hnodup : L.Nodup := (List.nodup_range).filter _
  have hmem : ∀ x ∈ L, x < v ∧ ((maskAdjList v mask).getD u.val 0).testBit x = true := by
    intro x hx
    simp only [L, List.mem_filter, List.mem_range] at hx
    exact hx
  match hL : L with
  | [] => simp at hdeg
  | [_] => simp at hdeg
  | [_, _] => simp at hdeg
  | x1 :: x2 :: x3 :: _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    have h1 := hmem x1 (by simp)
    have h2 := hmem x2 (by simp)
    have h3 := hmem x3 (by simp)
    refine ⟨⟨x1, h1.1⟩, ⟨x2, h2.1⟩, ⟨x3, h3.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.ne_of_val_ne hnodup.1.1
    · exact Fin.ne_of_val_ne hnodup.1.2.1
    · exact Fin.ne_of_val_ne hnodup.2.1.1
    · exact (maskAdjList_spec v mask u ⟨x1, h1.1⟩).mp h1.2
    · exact (maskAdjList_spec v mask u ⟨x2, h2.1⟩).mp h2.2
    · exact (maskAdjList_spec v mask u ⟨x3, h3.1⟩).mp h3.2

theorem maskGraph_threeConnected (v mask : ℕ) (hok : bfs3ConnOK v mask = true) :
    OMA.S_mo_458525.ThreeConnected (maskGraph v mask) := by
  unfold bfs3ConnOK at hok
  by_cases hv : (3 : ℕ).blt v = true
  · simp only [hv, ↓reduceIte] at hok
    have hv3 : 3 < v := of_decide_eq_true (by simpa [Nat.blt_eq] using hv)
    set adj := maskAdjList v mask
    by_cases hdeg_all : adj.all (fun m => (3 : ℕ).ble (popcount v m)) = true
    · simp only [hdeg_all, ↓reduceIte] at hok
      have hdeg : ∀ u : Fin v, 3 ≤ popcount v (adj.getD u.val 0) := by
        intro u
        have hall := List.all_eq_true.mp hdeg_all
        have hlen : adj.length = v := maskAdjList_length v mask
        have hmem : adj.getD u.val 0 ∈ adj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact u.isLt)]
          exact List.getElem_mem (by rw [hlen]; exact u.isLt)
        exact Nat.le_of_ble_eq_true (hall _ hmem)
      set full := 2 ^ v - 1
      cases hcds0 : buildCDS adj full v 1 (1 ||| adj.getD 0 0) with
      | none => rw [hcds0] at hok; simp at hok
      | some cds0 =>
        rw [hcds0] at hok
        dsimp only at hok
        let r0 : Fin v := ⟨0, by omega⟩
        have hfull_bound : ∀ i, v ≤ i → full.testBit i = false := by
          intro i hi
          simp [full, Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hi]
        have hcds0_sub0 : ∀ i, (1 : ℕ).testBit i = true →
            (1 ||| adj.getD 0 0).testBit i = true := by
          intro i hi; rw [Nat.testBit_lor, hi, Bool.true_or]
        have hcov0_sub : ∀ i, (1 ||| adj.getD 0 0).testBit i = true → full.testBit i = true := by
          intro i hi
          rw [Nat.testBit_lor, Bool.or_eq_true] at hi
          simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
          rcases hi with h1 | h2
          · have hi0 : i = 0 := by
              have : (2 ^ 0).testBit i = true := h1
              rw [Nat.testBit_two_pow, decide_eq_true_eq] at this
              exact this.symm
            omega
          · by_contra hge
            have hfalse := maskAdjList_bound v mask r0 i (Nat.le_of_not_lt hge)
            change (adj.getD 0 0).testBit i = false at hfalse
            rw [hfalse] at h2
            simp at h2
        have hr0_bit : (1 : ℕ).testBit r0.val = true := by simp [r0]
        have hconn0 : ∀ u : Fin v, (hu : (1 : ℕ).testBit u.val = true) →
            (maskGraph v mask |>.induce {w : Fin v | (1 : ℕ).testBit w.val = true}).Reachable
              ⟨r0, hr0_bit⟩ ⟨u, hu⟩ := by
          intro u hu
          have : (2 ^ 0).testBit u.val = true := hu
          rw [Nat.testBit_two_pow, decide_eq_true_eq] at this
          have hu_eq : u = r0 := Fin.ext this.symm
          subst hu_eq
          exact SimpleGraph.Reachable.refl _
        have hdom0 : ∀ w : Fin v, (1 ||| adj.getD 0 0).testBit w.val = true →
            (1 : ℕ).testBit w.val = true ∨
            ∃ u : Fin v, (1 : ℕ).testBit u.val = true ∧ (maskGraph v mask).Adj u w := by
          intro w hw
          rw [Nat.testBit_lor, Bool.or_eq_true] at hw
          rcases hw with h1 | h2
          · exact Or.inl h1
          · right
            exact ⟨r0, hr0_bit, (maskAdjList_spec v mask r0 w).mp h2⟩
        obtain ⟨hcds0_r, _, hcds0_conn, hcds0_dom⟩ :=
          buildCDS_spec v mask full r0 hfull_bound v 1 (1 ||| adj.getD 0 0) cds0
            hcds0_sub0 hcov0_sub hr0_bit hconn0 hdom0 hcds0
        have hpair_conn : ∀ a b : Fin v, a ≠ b →
            (maskGraph v mask |>.induce ({a, b} : Set (Fin v))ᶜ).Connected := by
          intro a b hab
          by_cases ha_in : cds0.testBit a.val = true
          · by_cases hb_in : cds0.testBit b.val = true
            · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
              · have h := checkCDS0_spec v mask cds0 hv3 v 0 cds0 hok a.val a.isLt ha_in
                  (by simp) b (by simpa using Fin.val_ne_of_ne hab.symm)
                  (fun ⟨_, hblt⟩ => by omega)
                have hfin : (⟨0 + a.val, by omega⟩ : Fin v) = a := Fin.ext (by simp)
                rwa [hfin] at h
              · have h := checkCDS0_spec v mask cds0 hv3 v 0 cds0 hok b.val b.isLt hb_in
                  (by simp) a (by simpa using Fin.val_ne_of_ne hab)
                  (fun ⟨_, halt⟩ => by omega)
                have hfin : (⟨0 + b.val, by omega⟩ : Fin v) = b := Fin.ext (by simp)
                rw [hfin] at h
                have hset : ({b, a} : Set (Fin v))ᶜ = ({a, b} : Set (Fin v))ᶜ := by
                  ext x; simp [or_comm]
                rwa [hset] at h
            · have h := checkCDS0_spec v mask cds0 hv3 v 0 cds0 hok a.val a.isLt ha_in
                (by simp) b (by simpa using Fin.val_ne_of_ne hab.symm)
                (fun ⟨h1, _⟩ => hb_in h1)
              have hfin : (⟨0 + a.val, by omega⟩ : Fin v) = a := Fin.ext (by simp)
              rwa [hfin] at h
          · by_cases hb_in : cds0.testBit b.val = true
            · have h := checkCDS0_spec v mask cds0 hv3 v 0 cds0 hok b.val b.isLt hb_in
                (by simp) a (by simpa using Fin.val_ne_of_ne hab)
                (fun ⟨h1, _⟩ => ha_in h1)
              have hfin : (⟨0 + b.val, by omega⟩ : Fin v) = b := Fin.ext (by simp)
              rw [hfin] at h
              have hset : ({b, a} : Set (Fin v))ᶜ = ({a, b} : Set (Fin v))ᶜ := by
                ext x; simp [or_comm]
              rwa [hset] at h
            · -- Neither a nor b is in cds0 -> cds0 ⊆ ({a, b})ᶜ
              have hB_sub : ∀ w : Fin v, w ∈ ({a, b} : Set (Fin v))ᶜ → full.testBit w.val = true := by
                intro w _; simp [full, Nat.testBit_two_pow_sub_one, w.isLt]
              have hcds_in_B : ∀ w : Fin v, cds0.testBit w.val = true →
                  w ∈ ({a, b} : Set (Fin v))ᶜ := by
                rintro w hw (rfl | rfl)
                · exact ha_in hw
                · exact hb_in hw
              exact connected_of_cds hB_sub hcds_in_B hcds0_r hcds0_conn hcds0_dom
        refine ⟨hv3, ?_⟩
        intro S hScard
        -- Extend S (card ≤ 2) to a 2-element set {a, b} with a ≠ b
        have hex_pair : ∃ a b : Fin v, a ≠ b ∧ ∀ x ∈ S, x = a ∨ x = b := by
          have hle2 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
          rcases hle2 with h0 | h1 | h2
          · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
            intro x hx
            rw [Finset.card_eq_zero.mp h0] at hx
            simp at hx
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
            have hex_ne : ∃ b : Fin v, b ≠ a := by
              by_cases ha0 : a = ⟨0, by omega⟩
              · exact ⟨⟨1, by omega⟩, by rw [ha0]; exact Fin.ne_of_val_ne (by dsimp; omega)⟩
              · exact ⟨⟨0, by omega⟩, Ne.symm ha0⟩
            obtain ⟨b, hba⟩ := hex_ne
            exact ⟨a, b, hba.symm, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
          · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
            exact ⟨a, b, hab, fun x hx => by simpa using hx⟩
        obtain ⟨a, b, hab, hSsub⟩ := hex_pair
        set Sc : Set (Fin v) := (S : Set (Fin v))ᶜ
        set T : Set (Fin v) := ({a, b} : Set (Fin v))ᶜ
        have hT_sub : T ⊆ Sc := by
          intro x hxT hxS
          rcases hSsub x hxS with rfl | rfl
          · exact hxT (Or.inl rfl)
          · exact hxT (Or.inr rfl)
        have hT_conn := hpair_conn a b hab
        obtain ⟨rT⟩ := hT_conn.nonempty
        have hrS : rT.val ∈ Sc := hT_sub rT.property
        have hreach_all : ∀ x : Sc,
            ((maskGraph v mask).induce Sc).Reachable ⟨rT.val, hrS⟩ x := by
          rintro ⟨x, hxS⟩
          by_cases hxT : x ∈ T
          · exact induce_reachable_mono hT_sub (hT_conn.preconnected rT ⟨x, hxT⟩)
          · obtain ⟨w1, w2, w3, h12, h13, h23, ha1, ha2, ha3⟩ :=
              exists_three_neighbors v mask x (hdeg x)
            have hex_wT : ∃ w : Fin v, w ∈ T ∧ (maskGraph v mask).Adj x w := by
              by_cases hw1 : w1 ∈ T
              · exact ⟨w1, hw1, ha1⟩
              · by_cases hw2 : w2 ∈ T
                · exact ⟨w2, hw2, ha2⟩
                · by_cases hw3 : w3 ∈ T
                  · exact ⟨w3, hw3, ha3⟩
                  · simp only [T, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                      not_not] at hw1 hw2 hw3
                    rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> rcases hw3 with rfl | rfl
                    all_goals contradiction
            obtain ⟨w, hwT, hxw⟩ := hex_wT
            have hrw := induce_reachable_mono hT_sub (hT_conn.preconnected rT ⟨w, hwT⟩)
            have hstep : ((maskGraph v mask).induce Sc).Adj
                ⟨w, hT_sub hwT⟩ ⟨x, hxS⟩ := hxw.symm
            exact hrw.trans hstep.reachable
        refine SimpleGraph.Connected.mk ?_ (nonempty := ⟨⟨rT.val, hrS⟩⟩)
        intro x y
        exact (hreach_all x).symm.trans (hreach_all y)
    · simp [hdeg_all] at hok
  · simp [hv] at hok

/-! ### Section 4: Exact edge count -/

def maskEdgeCount (v mask : ℕ) : ℕ := (maskEdges v mask).length

private theorem filter_range_gt (v i : ℕ) :
    (List.range v).filter (fun j => decide (i < j)) =
      (List.range (v - 1 - i)).map (fun d => i + 1 + d) := by
  induction v with
  | zero => simp
  | succ v' ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : i < v'
    · have hsub : v' + 1 - 1 - i = (v' - 1 - i) + 1 := by omega
      rw [hsub, List.range_succ, List.map_append]
      have hlast : i + 1 + (v' - 1 - i) = v' := by omega
      simp [h, hlast]
    · have hsub : v' - i = 0 := by omega
      have hsub' : v' - 1 - i = 0 := by omega
      simp [h, hsub, hsub']

private theorem rowPairs_eq (v i : ℕ) :
    (((List.range v).filter fun j => i < j).map fun j => (i, j)) =
      (List.range (v - 1 - i)).map fun d => (i, i + 1 + d) := by
  have h := filter_range_gt v i
  change ((List.range v).filter (fun j => decide (i < j))).map (fun j => (i, j)) = _
  rw [h, List.map_map]
  rfl

private theorem upperPairs_prefix_spec (v : ℕ) :
    ∀ k ≤ v,
      let pref := (List.range k).flatMap fun i =>
        ((List.range v).filter fun j => i < j).map fun j => (i, j)
      pref.length = pairIdxBase v k ∧
      pref.Nodup ∧
      ∀ p : (ℕ × ℕ) × ℕ, p ∈ pref.zipIdx ↔
        p.1.1 < k ∧ p.1.1 < p.1.2 ∧ p.1.2 < v ∧ p.2 = pairIdx v p.1.1 p.1.2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [pairIdxBase], by simp, ?_⟩
    intro p; simp
  | succ k' ih =>
    intro hk
    obtain ⟨hlen, hnodup, hmem⟩ := ih (by omega)
    dsimp only at hlen hnodup hmem ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    set row := ((List.range v).filter fun j => k' < j).map fun j => (k', j)
    have hrow_eq : row = (List.range (v - 1 - k')).map fun d => (k', k' + 1 + d) := rowPairs_eq v k'
    have hrow_len : row.length = v - 1 - k' := by rw [hrow_eq, List.length_map, List.length_range]
    have hrow_nodup : row.Nodup := by
      rw [hrow_eq]
      exact (List.nodup_range).map (fun d1 d2 heq => by
        have := congrArg Prod.snd heq; omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, hlen, hrow_len, pairIdxBase_succ (by omega)]
    · rw [List.nodup_append]
      refine ⟨hnodup, hrow_nodup, ?_⟩
      intro x hx y hy hxy
      subst hxy
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hx
      obtain ⟨i, hi, j, ⟨_, _⟩, hx_eq⟩ := hx
      rw [hrow_eq, List.mem_map] at hy
      obtain ⟨d, _, hy_eq⟩ := hy
      have : i = k' := by
        have := hx_eq.trans hy_eq.symm
        exact congrArg Prod.fst this
      omega
    · intro p
      rw [List.zipIdx_append, List.mem_append, hmem p, Nat.zero_add, hlen]
      have hrow_zip : p ∈ row.zipIdx (pairIdxBase v k') ↔
          p.1.1 = k' ∧ k' < p.1.2 ∧ p.1.2 < v ∧ p.2 = pairIdx v k' p.1.2 := by
        rw [hrow_eq]
        rw [List.mem_iff_getElem]
        constructor
        · rintro ⟨idx, hidx, hp⟩
          rw [List.length_zipIdx, List.length_map, List.length_range] at hidx
          rw [List.getElem_zipIdx] at hp
          simp only [List.getElem_map, List.getElem_range] at hp
          subst hp
          simp only
          refine ⟨trivial, by omega, by omega, ?_⟩
          unfold pairIdx; omega
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨p.1.2 - k' - 1, ?_, ?_⟩
          · rw [List.length_zipIdx, List.length_map, List.length_range]; omega
          · rw [List.getElem_zipIdx]
            simp only [List.getElem_map, List.getElem_range]
            ext
            · exact h1.symm
            · simp only; omega
            · unfold pairIdx at h4; simp only; omega
      rw [hrow_zip]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact ⟨by omega, h2, h3, h4⟩
        · exact ⟨by omega, by omega, h3, by rw [h1]; exact h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hlt : p.1.1 < k'
        · exact Or.inl ⟨hlt, h2, h3, h4⟩
        · have heq : p.1.1 = k' := by omega
          exact Or.inr ⟨heq, by omega, h3, by rw [← heq]; exact h4⟩

private theorem mem_maskEdges_iff (v mask a b : ℕ) :
    (a, b) ∈ maskEdges v mask ↔ a < b ∧ b < v ∧ mask.testBit (pairIdx v a b) = true := by
  obtain ⟨_, _, hmem⟩ := upperPairs_prefix_spec v v le_rfl
  unfold maskEdges upperPairs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hres⟩
    have hspec := (hmem p).mp hp
    by_cases hbit : mask.testBit p.2 = true
    · simp only [hbit, ↓reduceIte, Option.some.injEq] at hres
      rw [hres] at hspec
      refine ⟨hspec.2.1, hspec.2.2.1, ?_⟩
      rwa [← hspec.2.2.2]
    · simp [hbit] at hres
  · rintro ⟨hab, hbv, hbit⟩
    refine ⟨((a, b), pairIdx v a b), ?_, ?_⟩
    · exact (hmem ((a, b), pairIdx v a b)).mpr ⟨by simp only; omega, hab, hbv, rfl⟩
    · simp [hbit]

private theorem maskEdges_nodup (v mask : ℕ) : (maskEdges v mask).Nodup := by
  obtain ⟨_, hnodup, _⟩ := upperPairs_prefix_spec v v le_rfl
  have aux : ∀ (l : List (ℕ × ℕ)) (k : ℕ), l.Nodup →
      ((l.zipIdx k).filterMap fun p => if mask.testBit p.2 then some p.1 else none).Nodup := by
    intro l
    induction l with
    | nil => intro k _; simp
    | cons x rest ih =>
      intro k hnd
      rw [List.nodup_cons] at hnd
      simp only [List.zipIdx_cons, List.filterMap_cons]
      by_cases hbit : mask.testBit k = true
      · simp only [hbit, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih (k + 1) hnd.2⟩
        intro hx
        rw [List.mem_filterMap] at hx
        obtain ⟨p, hp, hres⟩ := hx
        by_cases hpbit : mask.testBit p.2 = true
        · simp only [hpbit, ↓reduceIte, Option.some.injEq] at hres
          have hmem : p.1 ∈ rest := by
            have := List.mem_zipIdx hp
            rw [List.mem_iff_getElem] at hp
            obtain ⟨idx, hidx, hpeq⟩ := hp
            rw [List.length_zipIdx] at hidx
            rw [List.getElem_zipIdx] at hpeq
            rw [← hpeq]
            exact List.getElem_mem hidx
          rw [hres] at hmem
          exact hnd.1 hmem
        · simp [hpbit] at hres
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        exact ih (k + 1) hnd.2
  exact aux (upperPairs v) 0 hnodup

theorem maskGraph_edgeCount (v mask : ℕ) :
    (maskGraph v mask).edgeSet.ncard = maskEdgeCount v mask := by
  unfold maskEdgeCount
  have hnodup := maskEdges_nodup v mask
  let s : Set (ℕ × ℕ) := {e | e ∈ maskEdges v mask}
  have hs_ncard : s.ncard = (maskEdges v mask).length := by
    have hfin : s = ((maskEdges v mask).toFinset : Set (ℕ × ℕ)) := by
      ext e; simp [s]
    rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
  rw [← hs_ncard]
  symm
  refine Set.ncard_congr
    (fun (e : ℕ × ℕ) (he : e ∈ s) =>
      let h := (mem_maskEdges_iff v mask e.1 e.2).mp he
      s((⟨e.1, by omega⟩ : Fin v), (⟨e.2, h.2.1⟩ : Fin v)))
    ?_ ?_ ?_
  · intro e he
    have h := (mem_maskEdges_iff v mask e.1 e.2).mp he
    change (maskGraph v mask).Adj ⟨e.1, by omega⟩ ⟨e.2, h.2.1⟩
    exact Or.inl ⟨h.1, h.2.2⟩
  · intro e1 e2 he1 he2 heq
    have h1 := (mem_maskEdges_iff v mask e1.1 e1.2).mp he1
    have h2 := (mem_maskEdges_iff v mask e2.1 e2.2).mp he2
    dsimp only at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
    · have ha' : e1.1 = e2.2 := congrArg Fin.val ha
      have hb' : e1.2 = e2.1 := congrArg Fin.val hb
      omega
  · intro x hx
    induction x using Sym2.ind with
    | h u w =>
      change (maskGraph v mask).Adj u w at hx
      rcases hx with ⟨hlt, hbit⟩ | ⟨hlt, hbit⟩
      · refine ⟨(u.val, w.val), (mem_maskEdges_iff v mask u.val w.val).mpr ⟨hlt, w.isLt, hbit⟩, ?_⟩
        rfl
      · refine ⟨(w.val, u.val), (mem_maskEdges_iff v mask w.val u.val).mpr ⟨hlt, u.isLt, hbit⟩, ?_⟩
        exact Sym2.eq_swap

end OMA.Mo458525Int


namespace OMA.Mo458525H3

open OMA.S_mo_458525 OMA.Mo458525Hash OMA.Mo458525Para OMA.Mo458525Int

private def paraEval (N targetEdges : ℕ) : ℕ → Option ℕ :=
  let twoPowN := 2 ^ N
  let apexBit := 1 <<< N
  let cp := chordPairs N
  let ap := arcPairs N
  let rb := rimBase N
  fun packed => (paraCheckFast N targetEdges twoPowN apexBit cp ap rb packed).map hashAdjList

private lemma paraEval_sound (N targetEdges : ℕ) (hN3 : 3 ≤ N) (hN11 : N ≤ 11)
    (packed h : ℕ) (he : paraEval N targetEdges packed = some h) :
    ThreeConnected (paraGraph N packed) ∧ HasPlaneDrawing (paraGraph N packed) ∧
      (paraGraph N packed).edgeSet.ncard = targetEdges ∧ h = graphHash (paraGraph N packed) := by
  unfold paraEval at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨adj, hadj, rfl⟩ := he
  obtain ⟨h3c, hpl, hed, hadj_eq⟩ :=
    paraCheckFast_sound N targetEdges hN3 (by omega) packed adj hadj
  refine ⟨h3c, hpl, hed, ?_⟩
  rw [hadj_eq]
  exact hashAdjList_eq_graphHash (by omega) (paraAdjList N packed)
    (paraAdjList_length N packed) (paraGraph N packed)
    (paraAdjList_spec N packed hN3) (paraAdjList_bound N packed hN3)

private def intAllOK (v targetEdges : ℕ) (p : ℕ × ℕ) : Bool :=
  intDrawingOK v p.1 p.2 && bfs3ConnOK v p.1 && decide (maskEdgeCount v p.1 = targetEdges)

private lemma intAllOK_sound (v targetEdges : ℕ) (p : ℕ × ℕ)
    (h : intAllOK v targetEdges p = true) :
    ThreeConnected (maskGraph v p.1) ∧ HasPlaneDrawing (maskGraph v p.1) ∧
      (maskGraph v p.1).edgeSet.ncard = targetEdges := by
  simp only [intAllOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hdr, h3c⟩, he⟩ := h
  refine ⟨maskGraph_threeConnected v p.1 h3c, maskGraph_hasPlaneDrawing v p.1 p.2 hdr, ?_⟩
  rw [maskGraph_edgeCount v p.1, he]

private lemma hgi_cast {k1 k2 v : ℕ} {P : ℕ → Prop} (hk : k1 = k2)
    (h : HasGraphInjection (Fin k2) v P) : HasGraphInjection (Fin k1) v P :=
  hk ▸ h

private lemma hashAdjList_maskGraph (v : ℕ) (hv : v ≤ 12) (p : ℕ × ℕ) :
    hashAdjList (maskAdjList v p.1) = graphHash (maskGraph v p.1) :=
  hashAdjList_eq_graphHash hv (maskAdjList v p.1)
    (maskAdjList_length v p.1) (maskGraph v p.1)
    (maskAdjList_spec v p.1) (maskAdjList_bound v p.1)

private def p1_1_1_c0 : List ℕ := [0x7]
private lemma p1_1_1_c0_ok : checkOptSorted (paraEval 3 6) 164339524664652700224 164339524664652700224 p1_1_1_c0 = true := by decide +kernel
private lemma p1_1_1 : HasGraphInjection (Fin 1) 4 (fun e => e = 6) := by
  refine hasGraphInjection_of_opt_chunks [(p1_1_1_c0, 164339524664652700224, 164339524664652700224)] (paraGraph 3) (paraEval 3 6) (by decide) (by decide) (paraEval_sound 3 6 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_1_1_c0_ok
  · cases hc

private def p1_2_1_c0 : List ℕ := [0xf]
private lemma p1_2_1_c0_ok : checkOptSorted (paraEval 4 8) 241331985141901780100 241331985141901780100 p1_2_1_c0 = true := by decide +kernel
private lemma p1_2_1 : HasGraphInjection (Fin 1) 5 (fun e => e = 8) := by
  refine hasGraphInjection_of_opt_chunks [(p1_2_1_c0, 241331985141901780100, 241331985141901780100)] (paraGraph 4) (paraEval 4 8) (by decide) (by decide) (paraEval_sound 4 8 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_2_1_c0_ok
  · cases hc

private def p1_2_2_c0 : List ℕ := [0x1f]
private lemma p1_2_2_c0_ok : checkOptSorted (paraEval 4 9) 315326534117390171550 315326534117390171550 p1_2_2_c0 = true := by decide +kernel
private lemma p1_2_2 : HasGraphInjection (Fin 1) 5 (fun e => e = 9) := by
  refine hasGraphInjection_of_opt_chunks [(p1_2_2_c0, 315326534117390171550, 315326534117390171550)] (paraGraph 4) (paraEval 4 9) (by decide) (by decide) (paraEval_sound 4 9 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_2_2_c0_ok
  · cases hc

private def p1_3_1_c0 : List ℕ := [0x3e, 0x1f]
private lemma p1_3_1_c0_ok : checkOptSorted (paraEval 5 10) 319032221574529310908 331743512511834087520 p1_3_1_c0 = true := by decide +kernel
private lemma p1_3_1 : HasGraphInjection (Fin 2) 6 (fun e => e = 10) := by
  refine hasGraphInjection_of_opt_chunks [(p1_3_1_c0, 319032221574529310908, 331743512511834087520)] (paraGraph 5) (paraEval 5 10) (by decide) (by decide) (paraEval_sound 5 10 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_3_1_c0_ok
  · cases hc

private def p1_3_2_c0 : List ℕ := [0x7e, 0x3f]
private lemma p1_3_2_c0_ok : checkOptSorted (paraEval 5 11) 393760798957496350236 407533545118655657564 p1_3_2_c0 = true := by decide +kernel
private lemma p1_3_2 : HasGraphInjection (Fin 2) 6 (fun e => e = 11) := by
  refine hasGraphInjection_of_opt_chunks [(p1_3_2_c0, 393760798957496350236, 407533545118655657564)] (paraGraph 5) (paraEval 5 11) (by decide) (by decide) (paraEval_sound 5 11 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_3_2_c0_ok
  · cases hc

private def p1_3_3_c0 : List ℕ := [0x7f]
private lemma p1_3_3_c0_ok : checkOptSorted (paraEval 5 12) 499811750767854181980 499811750767854181980 p1_3_3_c0 = true := by decide +kernel
private lemma p1_3_3 : HasGraphInjection (Fin 1) 6 (fun e => e = 12) := by
  refine hasGraphInjection_of_opt_chunks [(p1_3_3_c0, 499811750767854181980, 499811750767854181980)] (paraGraph 5) (paraEval 5 12) (by decide) (by decide) (paraEval_sound 5 12 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_3_3_c0_ok
  · cases hc

private def p1_4_1_c0 : List ℕ := [0xfa, 0xf6, 0x7e, 0xbe, 0x3f]
private lemma p1_4_1_c0_ok : checkOptSorted (paraEval 6 12) 396750997881754980134 437630289052520136150 p1_4_1_c0 = true := by decide +kernel
private lemma p1_4_1 : HasGraphInjection (Fin 5) 7 (fun e => e = 12) := by
  refine hasGraphInjection_of_opt_chunks [(p1_4_1_c0, 396750997881754980134, 437630289052520136150)] (paraGraph 6) (paraEval 6 12) (by decide) (by decide) (paraEval_sound 6 12 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_4_1_c0_ok
  · cases hc

private def p1_4_2_c0 : List ℕ := [0xfe, 0xfb, 0xf7, 0xbf, 0x7f]
private lemma p1_4_2_c0_ok : checkOptSorted (paraEval 6 13) 486017312757569573430 515661102675546515526 p1_4_2_c0 = true := by decide +kernel
private lemma p1_4_2 : HasGraphInjection (Fin 5) 7 (fun e => e = 13) := by
  refine hasGraphInjection_of_opt_chunks [(p1_4_2_c0, 486017312757569573430, 515661102675546515526)] (paraGraph 6) (paraEval 6 13) (by decide) (by decide) (paraEval_sound 6 13 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_4_2_c0_ok
  · cases hc

private def p1_4_3_c0 : List ℕ := [0x407f, 0x17f, 0xff]
private lemma p1_4_3_c0_ok : checkOptSorted (paraEval 6 14) 595239177350287425958 610449523643299871750 p1_4_3_c0 = true := by decide +kernel
private lemma p1_4_3 : HasGraphInjection (Fin 3) 7 (fun e => e = 14) := by
  refine hasGraphInjection_of_opt_chunks [(p1_4_3_c0, 595239177350287425958, 610449523643299871750)] (paraGraph 6) (paraEval 6 14) (by decide) (by decide) (paraEval_sound 6 14 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_4_3_c0_ok
  · cases hc

private def p1_4_4_c0 : List ℕ := [0x1ff]
private lemma p1_4_4_c0_ok : checkOptSorted (paraEval 6 15) 724335701378124529756 724335701378124529756 p1_4_4_c0 = true := by decide +kernel
private lemma p1_4_4 : HasGraphInjection (Fin 1) 7 (fun e => e = 15) := by
  refine hasGraphInjection_of_opt_chunks [(p1_4_4_c0, 724335701378124529756, 724335701378124529756)] (paraGraph 6) (paraEval 6 15) (by decide) (by decide) (paraEval_sound 6 15 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_4_4_c0_ok
  · cases hc

private def p1_5_1_c0 : List ℕ := [
  0x1fa, 0x1f6, 0x2fa, 0x2ee, 0x4fa, 0x400f6, 0x400f3, 0x400de, 0x800fa, 0x400fa,
  0x1f3, 0xfe, 0x17e, 0x7f
]
private lemma p1_5_1_c0_ok : checkOptSorted (paraEval 7 14) 488088427661314159194 561619664679684832256 p1_5_1_c0 = true := by decide +kernel
private lemma p1_5_1 : HasGraphInjection (Fin 14) 8 (fun e => e = 14) := by
  refine hasGraphInjection_of_opt_chunks [(p1_5_1_c0, 488088427661314159194, 561619664679684832256)] (paraGraph 7) (paraEval 7 14) (by decide) (by decide) (paraEval_sound 7 14 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_5_1_c0_ok
  · cases hc

private def p1_5_2_c0 : List ℕ := [
  0x4fe, 0x2fe, 0x1fe, 0x400fb, 0x800fe, 0x800f7, 0x400fe, 0x1fb, 0x2fb, 0x1f7,
  0x4fb, 0x2ef, 0x17f, 0xff
]
private lemma p1_5_2_c0_ok : checkOptSorted (paraEval 7 15) 593499317876743672362 642395478394265381692 p1_5_2_c0 = true := by decide +kernel
private lemma p1_5_2 : HasGraphInjection (Fin 14) 8 (fun e => e = 15) := by
  refine hasGraphInjection_of_opt_chunks [(p1_5_2_c0, 593499317876743672362, 642395478394265381692)] (paraGraph 7) (paraEval 7 15) (by decide) (by decide) (paraEval_sound 7 15 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_5_2_c0_ok
  · cases hc

private def p1_5_3_c0 : List ℕ := [0x3fe, 0x3f7, 0x3fb, 0x400ff, 0x800ff, 0x2ff, 0x4ff, 0x37f, 0x1ff]
private lemma p1_5_3_c0_ok : checkOptSorted (paraEval 7 16) 686845236038498519204 740286250594535257052 p1_5_3_c0 = true := by decide +kernel
private lemma p1_5_3 : HasGraphInjection (Fin 9) 8 (fun e => e = 16) := by
  refine hasGraphInjection_of_opt_chunks [(p1_5_3_c0, 686845236038498519204, 740286250594535257052)] (paraGraph 7) (paraEval 7 16) (by decide) (by decide) (paraEval_sound 7 16 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_5_3_c0_ok
  · cases hc

private def p1_5_4_c0 : List ℕ := [0x401ff, 0x801ff, 0x5ff, 0x3ff]
private lemma p1_5_4_c0_ok : checkOptSorted (paraEval 7 17) 839624642246387316540 857651987507402163472 p1_5_4_c0 = true := by decide +kernel
private lemma p1_5_4 : HasGraphInjection (Fin 4) 8 (fun e => e = 17) := by
  refine hasGraphInjection_of_opt_chunks [(p1_5_4_c0, 839624642246387316540, 857651987507402163472)] (paraGraph 7) (paraEval 7 17) (by decide) (by decide) (paraEval_sound 7 17 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_5_4_c0_ok
  · cases hc

private def p1_5_5_c0 : List ℕ := [0x7ff]
private lemma p1_5_5_c0_ok : checkOptSorted (paraEval 7 18) 998415224237350971228 998415224237350971228 p1_5_5_c0 = true := by decide +kernel
private lemma p1_5_5 : HasGraphInjection (Fin 1) 8 (fun e => e = 18) := by
  refine hasGraphInjection_of_opt_chunks [(p1_5_5_c0, 998415224237350971228, 998415224237350971228)] (paraGraph 7) (paraEval 7 18) (by decide) (by decide) (paraEval_sound 7 18 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_5_5_c0_ok
  · cases hc

private def p1_6_1_c0 : List ℕ := [
  0x7f2, 0x7ea, 0x7e6, 0x3fa, 0x6f6, 0x6ee, 0x3f6, 0x5fa, 0xaf6, 0x9fa,
  0x5ee, 0x11fa, 0x9de, 0x10001f6, 0x40002ee, 0x8001f6, 0x4001f6, 0x20001ee, 0x4001f3, 0x20001be,
  0x8001f3, 0x4001de, 0x8001be, 0x100017e, 0x400027e, 0x10001fa, 0x40002f6, 0x1000177, 0x8001fa, 0x8001b7,
  0x4001fa, 0x20001fa, 0x11bb, 0x9db, 0x5eb, 0x3f3, 0xad7, 0x6e7, 0x1fe, 0x2fe,
  0x4fe, 0xff
]
private lemma p1_6_1_c0_ok : checkOptSorted (paraEval 8 16) 579523209109713066852 707046080653679230024 p1_6_1_c0 = true := by decide +kernel
private lemma p1_6_1 : HasGraphInjection (Fin 42) 9 (fun e => e = 16) := by
  refine hasGraphInjection_of_opt_chunks [(p1_6_1_c0, 579523209109713066852, 707046080653679230024)] (paraGraph 8) (paraEval 8 16) (by decide) (by decide) (paraEval_sound 8 16 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_6_1_c0_ok
  · cases hc

private def p1_6_2_c0 : List ℕ := [
  0xbfa, 0x7f6, 0x13fa, 0xbf6, 0x13f6, 0x7fa, 0x7ee, 0x13be, 0xbde, 0x4003fa,
  0x9fe, 0xafe, 0x11fe, 0x5fe, 0x6fe, 0x3fe, 0x7f3, 0xbdb, 0x7eb, 0x7e7,
  0x8001fb, 0x4001fb, 0x8001f7, 0x20001fe, 0x10001fe, 0x40002fe, 0x10001f7, 0x8001fe, 0x4001fe, 0x3fb,
  0x6f7, 0x6ef, 0x3f7, 0x5fb, 0x9fb, 0xaf7, 0x11fb, 0x5ef, 0x9df, 0x4ff,
  0x2ff, 0x1ff
]
private lemma p1_6_2_c0_ok : checkOptSorted (paraEval 8 17) 685935837529077548542 791150350620394420128 p1_6_2_c0 = true := by decide +kernel
private lemma p1_6_2 : HasGraphInjection (Fin 42) 9 (fun e => e = 17) := by
  refine hasGraphInjection_of_opt_chunks [(p1_6_2_c0, 685935837529077548542, 791150350620394420128)] (paraGraph 8) (paraEval 8 17) (by decide) (by decide) (paraEval_sound 8 17 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_6_2_c0_ok
  · cases hc

private def p1_6_3_c0 : List ℕ := [
  0xbfe, 0x13fe, 0x7fe, 0x4003f7, 0x8003fe, 0x4003fe, 0x4003fb, 0x4003df, 0xbfb, 0x7f7,
  0x13fb, 0xbf7, 0x13f7, 0x7fb, 0x7ef, 0x13bf, 0xbdf, 0x20001ff, 0x8001ff, 0x4001ff,
  0x40002ff, 0x10001ff, 0xaff, 0x9ff, 0x5ff, 0x11ff, 0x6ff, 0x3ff
]
private lemma p1_6_3_c0_ok : checkOptSorted (paraEval 8 18) 814542568741426735770 892783507883094105168 p1_6_3_c0 = true := by decide +kernel
private lemma p1_6_3 : HasGraphInjection (Fin 28) 9 (fun e => e = 18) := by
  refine hasGraphInjection_of_opt_chunks [(p1_6_3_c0, 814542568741426735770, 892783507883094105168)] (paraGraph 8) (paraEval 8 18) (by decide) (by decide) (paraEval_sound 8 18 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_6_3_c0_ok
  · cases hc

private def p1_6_4_c0 : List ℕ := [
  0x20003ff, 0x80003ff, 0x40003ff, 0x20005ff, 0x40005ff, 0x8003ff, 0x4003ff, 0x10003ff, 0x15ff, 0x405ff,
  0xdff, 0xbff, 0x13ff, 0x7ff
]
private lemma p1_6_4_c0_ok : checkOptSorted (paraEval 8 19) 977963142377107071236 1014414830171170421328 p1_6_4_c0 = true := by decide +kernel
private lemma p1_6_4 : HasGraphInjection (Fin 14) 9 (fun e => e = 19) := by
  refine hasGraphInjection_of_opt_chunks [(p1_6_4_c0, 977963142377107071236, 1014414830171170421328)] (paraGraph 8) (paraEval 8 19) (by decide) (by decide) (paraEval_sound 8 19 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_6_4_c0_ok
  · cases hc

private def p1_6_5_c0 : List ℕ := [0x80007ff, 0x20007ff, 0x40007ff, 0x17ff, 0xfff]
private lemma p1_6_5_c0_ok : checkOptSorted (paraEval 8 20) 1102546046832793468438 1159984079223007204252 p1_6_5_c0 = true := by decide +kernel
private lemma p1_6_5 : HasGraphInjection (Fin 5) 9 (fun e => e = 20) := by
  refine hasGraphInjection_of_opt_chunks [(p1_6_5_c0, 1102546046832793468438, 1159984079223007204252)] (paraGraph 8) (paraEval 8 20) (by decide) (by decide) (paraEval_sound 8 20 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_6_5_c0_ok
  · cases hc

private def p1_6_6_c0 : List ℕ := [0x1fff]
private lemma p1_6_6_c0_ok : checkOptSorted (paraEval 8 21) 1334601237606945634828 1334601237606945634828 p1_6_6_c0 = true := by decide +kernel
private lemma p1_6_6 : HasGraphInjection (Fin 1) 9 (fun e => e = 21) := by
  refine hasGraphInjection_of_opt_chunks [(p1_6_6_c0, 1334601237606945634828, 1334601237606945634828)] (paraGraph 8) (paraEval 8 21) (by decide) (by decide) (paraEval_sound 8 21 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_6_6_c0_ok
  · cases hc

private def p1_7_1_c0 : List ℕ := [
  0x80007f2, 0x100007f2, 0x40007f2, 0x200007f2, 0x200006f6, 0x40007d6, 0x80007b6, 0x1000006f6, 0x400007ea, 0x800007ea,
  0x4000006fa, 0x400007b6, 0x80000776, 0x2000007da, 0x200000776, 0x20000077a, 0x400007e6, 0x2000007d6, 0x800007e6, 0x800007f2,
  0x400007f2, 0x2000007f2, 0x1000007ea, 0x4000007da, 0x4000007d6, 0x1000007e6, 0x1000006fa, 0x400007ba, 0x8000077a, 0x1000007f2,
  0x4000007f2, 0x1000006ee, 0x8000076e, 0x400007ae, 0x20000075e, 0xfea, 0x477a, 0x17da, 0xff2, 0x27ba,
  0x17f2, 0x27f2, 0x4776, 0x27b6, 0x17d6, 0xfe6, 0x47f2, 0x200006f3, 0x200006fa, 0x40007da,
  0x1000077a, 0x80007ba, 0x10000773, 0x40007d3, 0x80007b3, 0x1000006f3, 0x80000773, 0x400007b3, 0x200000773, 0x400007e3,
  0x2000007d3, 0x800007e3, 0x1000006eb, 0x1000007e3, 0x1000006e7, 0x8000076b, 0x400007ab, 0x20000075b, 0x200000757, 0x80000767,
  0x400007a7, 0x7fa, 0xdf6, 0x19ee, 0xdee, 0x7f6, 0xbfa, 0x15f6, 0x13fa, 0x15de,
  0x23fa, 0x25f6, 0xbee, 0x43fa, 0x13de, 0xfe3, 0x200003f6, 0x1000005ee, 0x100003f6, 0x40003f6,
  0x80003f6, 0x80003bb, 0x400003ee, 0x400003eb, 0x40003f3, 0x80003f3, 0x400003be, 0x8000037e, 0x100003f3, 0x800005e7
]
private lemma p1_7_1_c0_ok : checkOptSorted (paraEval 9 18) 672947785681006613330 723627465277337648268 p1_7_1_c0 = true := by decide +kernel
private def p1_7_1_c1 : List ℕ := [
  0x40003de, 0x80003be, 0x1000037e, 0x8000057e, 0x200002fe, 0x1000004fe, 0x1000005f6, 0x200003fa, 0x1000004ef, 0x200002f7,
  0x100003fa, 0x800005f6, 0x80003fa, 0x10000377, 0x80003b7, 0x40003fa, 0x800003fa, 0x8000036f, 0x400003fa, 0x437b,
  0x23bb, 0x13db, 0xbeb, 0x25b7, 0x15d7, 0x7f3, 0xde7, 0x19cf, 0x3fe, 0x5fe,
  0x9fe, 0x1ff
]
private lemma p1_7_1_c1_ok : checkOptSorted (paraEval 9 18) 724296768172816983946 878130591296229217440 p1_7_1_c1 = true := by decide +kernel
private lemma p1_7_1 : HasGraphInjection (Fin 132) 10 (fun e => e = 18) := by
  refine hasGraphInjection_of_opt_chunks [(p1_7_1_c0, 672947785681006613330, 723627465277337648268), (p1_7_1_c1, 724296768172816983946, 878130591296229217440)] (paraGraph 9) (paraEval 9 18) (by decide) (by decide) (paraEval_sound 9 18 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_1_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_1_c1_ok
  · cases hc

private def p1_7_2_c0 : List ℕ := [
  0x80007f6, 0x100007f6, 0x40007f6, 0x200007f6, 0x800007f6, 0x400007f6, 0x2000007f6, 0x2000007fa, 0x1000007f6, 0x400007ee,
  0x800007ee, 0x2000007de, 0x800007fa, 0x20000077e, 0x400007fa, 0x1000007ee, 0x1000007fa, 0x1000006fe, 0x400007be, 0x8000077e,
  0xff6, 0x27fa, 0x17fa, 0x47fa, 0x17f6, 0x27f6, 0x47f6, 0xffa, 0xfee, 0x477e,
  0x17de, 0x27be, 0x80007f3, 0x40007f3, 0x100007f3, 0x80007fa, 0x100007fa, 0x40007fa, 0x200007f3, 0x200007fa,
  0x200006fe, 0x200006f7, 0x40007de, 0x1000077e, 0x80007be, 0x10000777, 0x40007d7, 0x80007b7, 0x400007f3, 0x800007f3,
  0x2000007f3, 0x1000006f7, 0x400007eb, 0x800007eb, 0x80000777, 0x400007b7, 0x20000077b, 0x2000007db, 0x200000777, 0x400007e7,
  0x2000007d7, 0x800007e7, 0x1000006fb, 0x1000007f3, 0x8000077b, 0x400007bb, 0x1000007eb, 0x1000007e7, 0x1000006ef, 0x8000076f,
  0x400007af, 0x20000075f, 0x200006fb, 0x40007db, 0x80007bb, 0xfeb, 0x477b, 0x17db, 0x27bb, 0xff3,
  0x17f3, 0x27f3, 0x4777, 0x27b7, 0x17d7, 0xfe7, 0x47f3, 0x25fe, 0x23fe, 0x13fe,
  0x15fe, 0x43fe, 0xbfe, 0x19fe, 0xdfe, 0x7fe, 0x80003fb, 0x100003fb, 0x40003fb, 0x800005f7
]
private lemma p1_7_2_c0_ok : checkOptSorted (paraEval 9 19) 798819160779279143422 873627096725096928484 p1_7_2_c0 = true := by decide +kernel
private def p1_7_2_c1 : List ℕ := [
  0x80003f7, 0x100003f7, 0x800003fe, 0x400003fb, 0x800003ef, 0x400003fe, 0x200003fe, 0x1000005fe, 0x1000005ef, 0x200003f7,
  0x100003fe, 0x80003fe, 0x40003fe, 0x80003bf, 0x7fb, 0xdf7, 0x19ef, 0xdef, 0x7f7, 0xbfb,
  0x13fb, 0x23fb, 0x15f7, 0x15df, 0x25f7, 0x43fb, 0xbef, 0x23bf, 0x13df, 0x9ff,
  0x5ff, 0x3ff
]
private lemma p1_7_2_c1_ok : checkOptSorted (paraEval 9 19) 873627311351663047636 966231685608097616572 p1_7_2_c1 = true := by decide +kernel
private lemma p1_7_2 : HasGraphInjection (Fin 132) 10 (fun e => e = 19) := by
  refine hasGraphInjection_of_opt_chunks [(p1_7_2_c0, 798819160779279143422, 873627096725096928484), (p1_7_2_c1, 873627311351663047636, 966231685608097616572)] (paraGraph 9) (paraEval 9 19) (by decide) (by decide) (paraEval_sound 9 19 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_2_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_2_c1_ok
  · cases hc

private def p1_7_3_c0 : List ℕ := [
  0x2000007fe, 0x8000007fe, 0x4000007fe, 0x800007fe, 0x400007fe, 0x1000007fe, 0x2bfe, 0x4bfe, 0x27fe, 0x1bfe,
  0x17fe, 0x47fe, 0xffe, 0x80007f7, 0x40007f7, 0x100007f7, 0x80007fe, 0x100007fe, 0x40007fe, 0x200007fe,
  0x200007f7, 0x400007f7, 0x800007f7, 0x2000007fb, 0x2000007f7, 0x400007fb, 0x800007fb, 0x1000007f7, 0x4000007fb, 0x8000007fb,
  0x4000007f7, 0x8000007f7, 0x8000006ff, 0x4000006ff, 0x400007ef, 0x800007ef, 0x20000077f, 0x2000007df, 0x1000007fb, 0x1000006ff,
  0x8000077f, 0x400007bf, 0x1000007ef, 0x4000007df, 0x8000007bf, 0x200bfe, 0x80007fb, 0x100007fb, 0x40007fb, 0x200007fb,
  0x200006ff, 0x40007df, 0x80007bf, 0x27fb, 0xff7, 0x17fb, 0x47fb, 0x17f7, 0x1bef, 0x27f7,
  0x1bdf, 0x2bfb, 0x47f7, 0x4bfb, 0x2bef, 0x4b7f, 0x2bbf, 0x4bef, 0xffb, 0xfef,
  0x1bfb, 0x477f, 0x17df, 0x27bf, 0x400003ff, 0x800005ff, 0x80003ff, 0x100003ff, 0x40003ff, 0x1000005ff,
  0x200003ff, 0x25ff, 0x15ff, 0x13ff, 0x23ff, 0xbff, 0x43ff, 0x19ff, 0xdff, 0x7ff
]
private lemma p1_7_3_c0_ok : checkOptSorted (paraEval 9 20) 954109137799122137138 1072341121973335984092 p1_7_3_c0 = true := by decide +kernel
private lemma p1_7_3 : HasGraphInjection (Fin 90) 10 (fun e => e = 20) := by
  refine hasGraphInjection_of_opt_chunks [(p1_7_3_c0, 954109137799122137138, 1072341121973335984092)] (paraGraph 9) (paraEval 9 20) (by decide) (by decide) (paraEval_sound 9 20 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_3_c0_ok
  · cases hc

private def p1_7_4_c0 : List ℕ := [
  0x8040003ff, 0x500003ff, 0xa00003ff, 0x200000bff, 0x40043ff, 0x2000007ff, 0x40023ff, 0x80043ff, 0x900003ff, 0x400007ff,
  0x800007ff, 0x800000bff, 0x280003ff, 0x8000013ff, 0x400000bff, 0x180003ff, 0x8000007ff, 0x4000007ff, 0x300003ff, 0x1000007ff,
  0x400023ff, 0x40000bff, 0x2023ff, 0x2043ff, 0x80023ff, 0x40013ff, 0x4023ff, 0x2013ff, 0x80000dff, 0x4000013ff,
  0x80007ff, 0x100000bff, 0x100007ff, 0x40007ff, 0x100000dff, 0x200007ff, 0x2bff, 0x4bff, 0x4013ff, 0x200bff,
  0x2dff, 0x33ff, 0x27ff, 0x1bff, 0x17ff, 0x47ff, 0x1dff, 0xfff
]
private lemma p1_7_4_c0_ok : checkOptSorted (paraEval 9 21) 1145070209199667083720 1199056073502353848832 p1_7_4_c0 = true := by decide +kernel
private lemma p1_7_4 : HasGraphInjection (Fin 48) 10 (fun e => e = 21) := by
  refine hasGraphInjection_of_opt_chunks [(p1_7_4_c0, 1145070209199667083720, 1199056073502353848832)] (paraGraph 9) (paraEval 9 21) (by decide) (by decide) (paraEval_sound 9 21 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_4_c0_ok
  · cases hc

private def p1_7_5_c0 : List ℕ := [
  0x200000fff, 0x8000017ff, 0x800000fff, 0x400000fff, 0x2000017ff, 0x400027ff, 0x40027ff, 0x40000fff, 0x80000fff, 0x4000017ff,
  0x8000027ff, 0x100000fff, 0x80027ff, 0x40017ff, 0x57ff, 0x37ff, 0x2fff, 0x67ff, 0x4fff, 0x1fff
]
private lemma p1_7_5_c0_ok : checkOptSorted (paraEval 9 22) 1288509609974032842964 1350479206502705389372 p1_7_5_c0 = true := by decide +kernel
private lemma p1_7_5 : HasGraphInjection (Fin 20) 10 (fun e => e = 22) := by
  refine hasGraphInjection_of_opt_chunks [(p1_7_5_c0, 1288509609974032842964, 1350479206502705389372)] (paraGraph 9) (paraEval 9 22) (by decide) (by decide) (paraEval_sound 9 22 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_5_c0_ok
  · cases hc

private def p1_7_6_c0 : List ℕ := [0x800001fff, 0x200001fff, 0x400001fff, 0x6fff, 0x5fff, 0x3fff]
private lemma p1_7_6_c0_ok : checkOptSorted (paraEval 9 23) 1444347221387110761620 1531720659849097422550 p1_7_6_c0 = true := by decide +kernel
private lemma p1_7_6 : HasGraphInjection (Fin 6) 10 (fun e => e = 23) := by
  refine hasGraphInjection_of_opt_chunks [(p1_7_6_c0, 1444347221387110761620, 1531720659849097422550)] (paraGraph 9) (paraEval 9 23) (by decide) (by decide) (paraEval_sound 9 23 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_6_c0_ok
  · cases hc

private def p1_7_7_c0 : List ℕ := [0x7fff]
private lemma p1_7_7_c0_ok : checkOptSorted (paraEval 9 24) 1749379914339530961964 1749379914339530961964 p1_7_7_c0 = true := by decide +kernel
private lemma p1_7_7 : HasGraphInjection (Fin 1) 10 (fun e => e = 24) := by
  refine hasGraphInjection_of_opt_chunks [(p1_7_7_c0, 1749379914339530961964, 1749379914339530961964)] (paraGraph 9) (paraEval 9 24) (by decide) (by decide) (paraEval_sound 9 24 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_7_7_c0_ok
  · cases hc

private def p1_8_1_c0 : List ℕ := [
  0x40047ba, 0x20027da, 0x10017ea, 0x800047ba, 0x100000ff2, 0x80000ff2, 0x10027ea, 0x20047da, 0x20047ba, 0x400027da,
  0x800047b6, 0x200000ff2, 0x40000ff2, 0x800000045be, 0x200000025de, 0x10027da, 0x40000015ee, 0x10000017ea, 0x10047ea, 0x20087da,
  0x10087ea, 0x20000017ea, 0x8000047ba, 0x8000017ea, 0x100000027da, 0x100000026de, 0x80000027da, 0x10047ba, 0x100877a, 0x20000016ee,
  0x8000017ae, 0x100000176e, 0x400000ff2, 0x400000df6, 0x40000017ea, 0x200000027da, 0x800000047ba, 0x40000fd6, 0x80000fb6, 0x4000000df6,
  0x800000fea, 0x1000000fea, 0x400047da, 0x100000000dfa, 0x80000000dfa, 0x2000000fea, 0x400047b6, 0x100000000df6, 0x20000000df6, 0x80000000df6,
  0x200000015ee, 0x1000000045be, 0x20000000dfa, 0x800000025de, 0x800000fb6, 0x2000000ef6, 0x1000000f76, 0x8000000fda, 0x40000000efa, 0x400087da,
  0x80000017da, 0x1000000015fa, 0x10000000fda, 0x40000000fba, 0x40000000ef6, 0x8000000f76, 0x10000000ef6, 0x100000017da, 0x400000027ba, 0x8000000fd6,
  0x400000026de, 0x800000176e, 0x40008776, 0x100000016ee, 0x8000000f7a, 0x10000000efa, 0x800000fe6, 0x1000000fe6, 0x800000015ee, 0x1000000015ee,
  0x1000000025de, 0x800000015fa, 0x1000000025fa, 0x40000000fb6, 0x10000000fd6, 0x2000000fe6, 0x400047ba, 0x400000017ba, 0x400000016ee, 0x400000016fa,
  0x80000017ce, 0x400087f2, 0x400000017ae, 0x100000017ce, 0x4000000279e, 0x1000000ff2, 0x100000017ea, 0x4000877a, 0x80000017ea, 0x2000000ff2
]
private lemma p1_8_1_c0_ok : checkOptSorted (paraEval 10 20) 795335660741321882820 801661822112836253522 p1_8_1_c0 = true := by decide +kernel
private def p1_8_1_c1 : List ℕ := [
  0x800000ff2, 0x400000027da, 0x10000000ff2, 0x8000000ff2, 0x400000017ea, 0x40000000ff2, 0x4000000fea, 0x20000000fda, 0x80000000fba, 0x200000017da,
  0x10000000477a, 0x800000027ba, 0x100000000f76, 0x80000000fb6, 0x20000000fd6, 0x4000000fe6, 0x4000000dfa, 0x800000017ba, 0x10000000277a, 0x400047d6,
  0x10000000176e, 0x800000017ae, 0x10000000275e, 0x800000fba, 0x2000000efa, 0x1000000f7a, 0x200000017ce, 0x10000000473e, 0x8000000279e, 0x10000000457e,
  0x800000025be, 0x200000015fa, 0x1000000045fa, 0x800000025fa, 0x200000017ea, 0x800000027da, 0x4000000ff2, 0x200000015de, 0x1000000047ba, 0x800000177a,
  0x100000016fa, 0x400000026fa, 0x400047f2, 0x400087d6, 0x400000026be, 0x800000017ea, 0x10000000257e, 0x4000875e, 0x20000000ff2, 0x80000000ff2,
  0x4000479e, 0x100000016de, 0x800000175e, 0x1000000027da, 0x1000000017ea, 0x800000015be, 0x10000000157e, 0x100000000ff2, 0x400000016be, 0x4000000dee,
  0x2000000eee, 0x1000000f6e, 0x800000fae, 0x20000000dde, 0x80000000dbe, 0x100000000d7e, 0x10000000ede, 0x8000000f5e, 0x40000000ebe, 0x1fea,
  0x10efa, 0x37da, 0x2fda, 0xc77a, 0x67ba, 0x67da, 0x37ea, 0x8f7a, 0x4fba, 0xc7ba,
  0x1ff2, 0x10ef6, 0x8f76, 0x4fb6, 0x2fd6, 0x1fe6, 0x116fa, 0x126fa, 0x57ba, 0xa77a,
  0x977a, 0x57ea, 0xa7da, 0x97ea, 0x2ff2, 0x4ff2, 0x8ff2, 0x116ee, 0x127da, 0x117ea
]
private lemma p1_8_1_c1_ok : checkOptSorted (paraEval 10 20) 801663553301296137922 812348008149239570612 p1_8_1_c1 = true := by decide +kernel
private def p1_8_1_c2 : List ℕ := [
  0x976e, 0x57ae, 0xa75e, 0x10ff2, 0x37ce, 0xc73e, 0x679e, 0x400000df3, 0x400000dfa, 0x40000015eb,
  0x40000fda, 0x200000025db, 0x800000045bb, 0x200000efa, 0x80000fba, 0x100000f7a, 0x200000ef3, 0x40000015fa, 0x40000fd3, 0x100000f73,
  0x80000fb3, 0x200000025fa, 0x800000045fa, 0x8000017ba, 0x20000016eb, 0x100000026db, 0x20000016fa, 0x8000017ab, 0x100000177a, 0x800000277a,
  0x8000047ea, 0x100000176b, 0x100000026fa, 0x400027f2, 0x800047b3, 0x800047f2, 0x100876e, 0x10047ae, 0x100876b, 0x10047ab,
  0x200875e, 0x10027ce, 0x10027cb, 0x200479e, 0x200479b, 0x1000000045bb, 0x800000025db, 0x200000015eb, 0x4000000df3, 0x1000000025db,
  0x800000015eb, 0x1000000015eb, 0x20000000df3, 0x100000000df3, 0x80000000df3, 0x400000026db, 0x100000016eb, 0x800000176b, 0x2000000ef3, 0x800000fb3,
  0x1000000f73, 0x400047b3, 0x4000479b, 0x400000016eb, 0x40000000ef3, 0x10000000ef3, 0x8000000f73, 0x8000000fd3, 0x80000017cb, 0x800000fe3,
  0x1000000fe3, 0x400000017ab, 0x40000000fb3, 0x10000000fd3, 0x4000000279b, 0x100000017cb, 0x2000000fe3, 0x4000000deb, 0x10000000176b, 0x10000000275b,
  0x800000017ab, 0x100000000f73, 0x80000000fb3, 0x20000000fd3, 0x10000000473b, 0x200000015db, 0x8000000279b, 0x800000025bb, 0x200000017cb, 0x10000000457b,
  0x4000000fe3, 0x20000000ddb, 0x80000000dbb, 0x100000000d7b, 0x80000000db7, 0x20000000dd7, 0x100000000d77, 0x4000000de7, 0x800000015bb, 0x10000000257b
]
private lemma p1_8_1_c2_ok : checkOptSorted (paraEval 10 20) 812349206638149119124 820466589407989457204 p1_8_1_c2 = true := by decide +kernel
private def p1_8_1_c3 : List ℕ := [
  0x10000000157b, 0x800000015af, 0x10000000255f, 0x200000015cf, 0x8000000259f, 0x10000000453f, 0x2000000eeb, 0x1000000f6b, 0x800000fab, 0x100000016db,
  0x400000026bb, 0x800000175b, 0x400047d3, 0x10000000edb, 0x40000000ebb, 0x8000000f5b, 0x40004797, 0x10000000ed7, 0x40000000eb7, 0x8000000f57,
  0x2000000ee7, 0x1000000f67, 0x800000fa7, 0x400000016bb, 0x400087d3, 0x400000016af, 0x100000016cf, 0x4000000269f, 0x800000174f, 0x126db,
  0x116eb, 0x10ef3, 0x976b, 0x57ab, 0x8f73, 0x4fb3, 0x2fd3, 0x679b, 0x37cb, 0x1fe3,
  0xffa, 0x1bf6, 0x33ee, 0x33de, 0x1bee, 0xff6, 0x17fa, 0x2bf6, 0x53ee, 0x27fa,
  0x47fa, 0x2bde, 0x87fa, 0x4bf6, 0x4bbe, 0x17ee, 0x107fa, 0x27de, 0x47be, 0x4000007f6,
  0x4000000bee, 0x200000013de, 0x2000007f6, 0x400007f6, 0x1000007f6, 0x800007f6, 0x800007bb, 0x1000000bee, 0x8000007ee, 0x10000007ee,
  0x100000077b, 0x8000007eb, 0x800000077e, 0x10000007eb, 0x400007f3, 0x8000007be, 0x800007f3, 0x1000007f3, 0x100000077e, 0x20000006fe,
  0x1000000be7, 0x10000000afe, 0x2000007f3, 0x2000000be7, 0x400007de, 0x800007be, 0x10000077e, 0x2000006fe, 0x1000000b7e, 0x2000000afe,
  0x4000005fe, 0x40000009fe, 0x4000000bf6, 0x200000013ee, 0x4000007fa, 0x40000009ef, 0x4000005f7, 0x2000000bf6, 0x2000007fa, 0x2000000aef
]
private lemma p1_8_1_c3_ok : checkOptSorted (paraEval 10 20) 820467033538275879796 873094326029351572116 p1_8_1_c3 = true := by decide +kernel
private def p1_8_1_c4 : List ℕ := [
  0x1000007fa, 0x1000000bf6, 0x800007fa, 0x2000006f7, 0x100000777, 0x800007b7, 0x400007fa, 0x20000007fa, 0x10000000bf6, 0x10000007fa,
  0x20000006ef, 0x100000076f, 0x8000007fa, 0x80000007fa, 0x106fb, 0x877b, 0x27db, 0x17eb, 0x8b77, 0x4bb7,
  0x2bd7, 0x53af, 0xff3, 0x1be7, 0x33cf, 0x7fe, 0xbfe, 0x13fe, 0x3ff
]
private lemma p1_8_1_c4_ok : checkOptSorted (paraEval 10 20) 873096195341763721316 1080211536757804677290 p1_8_1_c4 = true := by decide +kernel
private lemma p1_8_1 : HasGraphInjection (Fin 429) 11 (fun e => e = 20) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_1_c0, 795335660741321882820, 801661822112836253522), (p1_8_1_c1, 801663553301296137922, 812348008149239570612), (p1_8_1_c2, 812349206638149119124, 820466589407989457204), (p1_8_1_c3, 820467033538275879796, 873094326029351572116), (p1_8_1_c4, 873096195341763721316, 1080211536757804677290)] (paraGraph 10) (paraEval 10 20) (by decide) (by decide) (paraEval_sound 10 20 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_1_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_1_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_1_c2_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_1_c3_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_1_c4_ok
  · cases hc

private def p1_8_2_c0 : List ℕ := [
  0x80000027de, 0x10000017ee, 0x8000017ee, 0x10047fa, 0x100000ff6, 0x80000ff6, 0x200000027de, 0x200000ff6, 0x40000017ee, 0x40000ff6,
  0x20047fa, 0x10027fa, 0x400027de, 0x400000ff6, 0x400000027be, 0x80000017de, 0x100000017de, 0x1000000025fe, 0x1000000015fe, 0x1000000ff6,
  0x800000015fe, 0x2000000ff6, 0x800000ff6, 0x400000017be, 0x400000016fe, 0x100000017ee, 0x10000000ff6, 0x80000017ee, 0x8000000ff6, 0x10000000ffa,
  0x40000000ffa, 0x8000000ffa, 0x400000027de, 0x40000000ff6, 0x400000017ee, 0x400000017fa, 0x800000027be, 0x200000017de, 0x4000000ff6, 0x10000000277e,
  0x400047f6, 0x400047de, 0x80000000ffa, 0x800000017be, 0x800000fee, 0x1000000fee, 0x200000017ee, 0x20000000ff6, 0x800000027de, 0x80000000ff6,
  0x20000000ffa, 0x100000000ffa, 0x2000000fee, 0x100000000dfe, 0x200000015fe, 0x100000000ff6, 0x80000000dfe, 0x20000000dfe, 0x400000026fe, 0x8000000fde,
  0x40000000efe, 0x800000177e, 0x100000016fe, 0x800000017ee, 0x800000017fa, 0x1000000017fa, 0x1000000ffa, 0x10000000fde, 0x40000000fbe, 0x8000000f7e,
  0x10000000efe, 0x1000000017ee, 0x1000000027fa, 0x2000000ffa, 0x800000ffa, 0x400047fa, 0x400047be, 0x100000017fa, 0x80000017fa, 0x400000027fa,
  0x4000000fee, 0x20000000fde, 0x100000000f7e, 0x80000000fbe, 0x4000000ffa, 0x4000000dfe, 0x200000017fa, 0x800000027fa, 0x800000fbe, 0x2000000efe,
  0x1000000f7e, 0x1ff6, 0x4ffa, 0x8ffa, 0x2ffa, 0x10ffa, 0x2ff6, 0x37ee, 0x4ff6, 0xc77e
]
private lemma p1_8_2_c0_ok : checkOptSorted (paraEval 10 21) 947129240780409273894 962006258335693828642 p1_8_2_c0 = true := by decide +kernel
private def p1_8_2_c1 : List ℕ := [
  0x67de, 0x67be, 0x8ff6, 0xc7be, 0x37de, 0x10ff6, 0x97fa, 0x57fa, 0xa7fa, 0x117fa,
  0x127fa, 0x57ee, 0xa77e, 0x97ee, 0x116fe, 0x57be, 0x977e, 0x117ee, 0x127de, 0x1ffa,
  0x1fee, 0x37fa, 0x67fa, 0xc7fa, 0x10efe, 0x2fde, 0x8f7e, 0x4fbe, 0x40047fa, 0x20027fa,
  0x40047be, 0x20027db, 0x20027de, 0x10017fa, 0x10017ee, 0x80000ff3, 0x100000ff3, 0x400027f6, 0x40000ff3, 0x200000025fe,
  0x10027ee, 0x20047de, 0x20047bb, 0x200000ff3, 0x10027db, 0x40000015fe, 0x10000017eb, 0x8000017eb, 0x800000277e, 0x100000026fe,
  0x10047ee, 0x20000017eb, 0x100000027db, 0x10047bb, 0x8000017be, 0x20000016fe, 0x100000177e, 0x100000ffa, 0x80000ffa, 0x200000ffa,
  0x40000ffa, 0x200000025df, 0x40000015ef, 0x10027eb, 0x20047db, 0x20047be, 0x400027fa, 0x10027de, 0x10000017fa, 0x20000017fa,
  0x100000027fa, 0x10047eb, 0x8000017fa, 0x100000026df, 0x80000027fa, 0x20000016ef, 0x8000017af, 0x100000176f, 0x10047be, 0x400000ff3,
  0x400000ffa, 0x400000dfe, 0x400000df7, 0x40000017eb, 0x200000027db, 0x40000fde, 0x200000efe, 0x80000fbe, 0x100000f7e, 0x40000017fa,
  0x200000027fa, 0x200000ef7, 0x40000fd7, 0x100000f77, 0x80000fb7, 0x400047bb, 0x1000000ff3, 0x80000017eb, 0x800000ff3, 0x100000017eb
]
private lemma p1_8_2_c1_ok : checkOptSorted (paraEval 10 21) 962006268505254587170 970728474124738811972 p1_8_2_c1 = true := by decide +kernel
private def p1_8_2_c2 : List ℕ := [
  0x2000000ff3, 0x400000027db, 0x8000000ff3, 0x10000000ff3, 0x400000017eb, 0x40000000ff3, 0x4000000df7, 0x100000000dfb, 0x80000000dfb, 0x20000000dfb,
  0x100000000df7, 0x20000000df7, 0x80000000df7, 0x200000015ef, 0x800000025df, 0x1000000015fb, 0x800000015fb, 0x1000000025fb, 0x800000015ef, 0x1000000015ef,
  0x1000000025df, 0x800000feb, 0x1000000feb, 0x400047db, 0x2000000feb, 0x2000000ef7, 0x800000fb7, 0x1000000f77, 0x80000017db, 0x40000000efb,
  0x8000000fdb, 0x10000000efb, 0x400000027bb, 0x100000017db, 0x8000000f7b, 0x10000000fdb, 0x40000000fbb, 0x40000000ef7, 0x10000000ef7, 0x8000000f77,
  0x400000026df, 0x100000016ef, 0x8000000fd7, 0x800000176f, 0x800000fe7, 0x1000000fe7, 0x40000000fb7, 0x10000000fd7, 0x2000000fe7, 0x400000016fb,
  0x400000017bb, 0x400000016ef, 0x80000017cf, 0x400000017af, 0x4000000279f, 0x100000017cf, 0x4000000dfb, 0x200000015fb, 0x800000025fb, 0x200000017eb,
  0x800000027db, 0x4000000ff3, 0x800000017eb, 0x20000000ff3, 0x80000000ff3, 0x1000000027db, 0x1000000017eb, 0x100000000ff3, 0x2000000efb, 0x800000fbb,
  0x1000000f7b, 0x400000026fb, 0x100000016fb, 0x800000177b, 0x400047f3, 0x4000000feb, 0x200000017db, 0x800000027bb, 0x20000000fdb, 0x80000000fbb,
  0x100000000f77, 0x80000000fb7, 0x20000000fd7, 0x4000000fe7, 0x10000000277b, 0x800000017bb, 0x10000000176f, 0x10000000275f, 0x800000017af, 0x200000017cf,
  0x8000000279f, 0x800000025bf, 0x200000015df, 0x10000000257f, 0x800000015bf, 0x10000000157f, 0x400047d7, 0x400000026bf, 0x100000016df, 0x800000175f
]
private lemma p1_8_2_c2_ok : checkOptSorted (paraEval 10 21) 970739133983771039924 973959430022207106984 p1_8_2_c2 = true := by decide +kernel
private def p1_8_2_c3 : List ℕ := [
  0x400000016bf, 0x4000000def, 0x20000000ddf, 0x80000000dbf, 0x100000000d7f, 0x2000000eef, 0x1000000f6f, 0x800000faf, 0x10000000edf, 0x40000000ebf,
  0x8000000f5f, 0x400000dfb, 0x40000015fb, 0x40000fdb, 0x200000025fb, 0x80000fbb, 0x8000017bb, 0x800000277b, 0x100000177b, 0x400027f3,
  0x10047af, 0x10027cf, 0x200479f, 0x1feb, 0x10efb, 0x37db, 0x2fdb, 0xc77b, 0x67bb, 0x67db,
  0x37eb, 0x8f7b, 0x4fbb, 0xc7bb, 0x1ff3, 0x10ef7, 0x8f77, 0x4fb7, 0x2fd7, 0x1fe7,
  0x116fb, 0x126fb, 0x57bb, 0xa77b, 0x977b, 0x57eb, 0xa7db, 0x97eb, 0x2ff3, 0x4ff3,
  0x8ff3, 0x116ef, 0x127db, 0x117eb, 0x976f, 0x57af, 0xa75f, 0x10ff3, 0x37cf, 0xc73f,
  0x679f, 0x8bfe, 0x4bfe, 0x47fe, 0x87fe, 0x27fe, 0x53fe, 0x2bfe, 0x107fe, 0x17fe,
  0x33fe, 0x1bfe, 0xffe, 0x1000007fb, 0x800007fb, 0x1000000bf7, 0x2000007fb, 0x400007fb, 0x2000000bf7, 0x2000000bef,
  0x800007f7, 0x1000007f7, 0x2000007f7, 0x10000007fb, 0x20000007fe, 0x8000007fb, 0x10000000bfe, 0x10000007fe, 0x10000007ef, 0x80000007fe,
  0x20000007ef, 0x8000007fe, 0x100000077f, 0x4000007fe, 0x4000000bfe, 0x200000013fe, 0x4000000bef, 0x4000007f7, 0x2000007fe, 0x1000007fe
]
private lemma p1_8_2_c3_ok : checkOptSorted (paraEval 10 21) 974121163904659767810 1051469150620741363076 p1_8_2_c3 = true := by decide +kernel
private def p1_8_2_c4 : List ℕ := [
  0x800007fe, 0x1000000bfe, 0x400007fe, 0x800007bf, 0xffb, 0x1bf7, 0x33ef, 0x33df, 0x1bef, 0xff7,
  0x17fb, 0x27fb, 0x47fb, 0x87fb, 0x2bf7, 0x53ef, 0x2bdf, 0x4bf7, 0x8bf7, 0x4bbf,
  0x107fb, 0x17ef, 0x877f, 0x27df, 0x47bf, 0x23ff, 0x13ff, 0xbff, 0x7ff
]
private lemma p1_8_2_c4_ok : checkOptSorted (paraEval 10 21) 1051469357994346292644 1173069627500292836554 p1_8_2_c4 = true := by decide +kernel
private lemma p1_8_2 : HasGraphInjection (Fin 429) 11 (fun e => e = 21) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_2_c0, 947129240780409273894, 962006258335693828642), (p1_8_2_c1, 962006268505254587170, 970728474124738811972), (p1_8_2_c2, 970739133983771039924, 973959430022207106984), (p1_8_2_c3, 974121163904659767810, 1051469150620741363076), (p1_8_2_c4, 1051469357994346292644, 1173069627500292836554)] (paraGraph 10) (paraEval 10 21) (by decide) (by decide) (paraEval_sound 10 21 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_2_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_2_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_2_c2_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_2_c3_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_2_c4_ok
  · cases hc

private def p1_8_3_c0 : List ℕ := [
  0x400000017fe, 0x800000017fe, 0x1000000017fe, 0x1000000027fe, 0x40000000ffe, 0x10000000ffe, 0x8000000ffe, 0x800107fe, 0x100000017fe, 0x400000027fe,
  0x400107fe, 0x8000087fe, 0x400087fe, 0x80000017fe, 0x80000000ffe, 0x800000027fe, 0x100000000ffe, 0x20000000ffe, 0x200000017fe, 0x1000000047fe,
  0x800087fe, 0x1000107fe, 0x1000000ffe, 0x400047fe, 0x2000000ffe, 0x800000ffe, 0x4000000ffe, 0xa7fe, 0x97fe, 0x57fe,
  0x127fe, 0x117fe, 0x67fe, 0xc7fe, 0x4ffe, 0x8ffe, 0x37fe, 0x2ffe, 0x10ffe, 0x1ffe,
  0x100000027fe, 0x10000087fe, 0x10087fb, 0x20087fe, 0x10000017fe, 0x80000087fe, 0x80000027fe, 0x10000017ef, 0x100000877f, 0x10047fb,
  0x20000017fe, 0x8000017ef, 0x8000047fe, 0x10087fe, 0x100000027df, 0x10107fe, 0x10047fe, 0x8000017fe, 0x20000017ef, 0x200000027fe,
  0x800000047fe, 0x80000ff7, 0x100000ff7, 0x40000017fe, 0x40000ff7, 0x200000ff7, 0x1000087fe, 0x800047fe, 0x20047fb, 0x20047fe,
  0x800047bf, 0x10000877f, 0x10027fb, 0x400027fe, 0x10027fe, 0x100000ffe, 0x80000ffe, 0x200000ffe, 0x200000027df, 0x800000047bf,
  0x40000017ef, 0x40000ffe, 0x400000ffe, 0x400000ff7, 0x1000000ff7, 0x800000ff7, 0x2000000ff7, 0x8000000ffb, 0x400087fb, 0x40000000ffb,
  0x10000000ffb, 0x8000000ff7, 0x400107fb, 0x800107fb, 0x80000017ef, 0x80000877f, 0x10000000ff7, 0x100000017ef, 0x40000000ff7, 0x400000027df
]
private lemma p1_8_3_c0_ok : checkOptSorted (paraEval 10 22) 1132552823297192476156 1154770869552869572068 p1_8_3_c0 = true := by decide +kernel
private def p1_8_3_c1 : List ℕ := [
  0x400000017fb, 0x400000017ef, 0x1000000ffb, 0x800087fb, 0x800000ffb, 0x400047fb, 0x2000000ffb, 0x8000877f, 0x400047bf, 0x1000000025ff,
  0x1000000015ff, 0x80000017fb, 0x8000087fb, 0x800000015ff, 0x100000017fb, 0x800106ff, 0x400000027fb, 0x400106ff, 0x4000877f, 0x400087f7,
  0x8000087bf, 0x80000017df, 0x400000027bf, 0x400107f7, 0x100000017df, 0x800107f7, 0x400000016ff, 0x400000017bf, 0x4000000ff7, 0x80000000ffb,
  0x20000000ffb, 0x100000000ffb, 0x20000000ff7, 0x80000000ff7, 0x200000017ef, 0x1000000045ff, 0x800000027df, 0x800000025ff, 0x100000000ff7, 0x1000000047bf,
  0x200000015ff, 0x100000000dff, 0x80000000dff, 0x20000000dff, 0x800000017fb, 0x1000000017fb, 0x1000000027fb, 0x800000017ef, 0x1000000017ef, 0x1000000027df,
  0x400047f7, 0x400047df, 0x800087f7, 0x800087bf, 0x800000fef, 0x1000000fef, 0x2000000fef, 0x400000026ff, 0x8000087ef, 0x400087df,
  0x100000016ff, 0x800000177f, 0x800107bf, 0x400107df, 0x40000000eff, 0x8000000fdf, 0x10000000eff, 0x8000000f7f, 0x10000000fdf, 0x40000000fbf,
  0x4000000ffb, 0x4000000dff, 0x200000017fb, 0x800000027fb, 0x1000000047fb, 0x10000000477f, 0x800000027bf, 0x200000017df, 0x2000000eff, 0x800000fbf,
  0x1000000f7f, 0x10000000277f, 0x800000017bf, 0x4000000fef, 0x20000000fdf, 0x100000000f7f, 0x80000000fbf, 0x40047fe, 0x20027fb, 0x20027fe,
  0x10017fb, 0x40047bf, 0x20027df, 0x10017fe, 0x100000ffb, 0x80000ffb, 0x200000ffb, 0x40000ffb, 0x800000045ff, 0x200000025ff
]
private lemma p1_8_3_c1_ok : checkOptSorted (paraEval 10 22) 1154924906581095997606 1172614451415681982276 p1_8_3_c1 = true := by decide +kernel
private def p1_8_3_c2 : List ℕ := [
  0x40000015ff, 0x800047fb, 0x1000087fb, 0x400027fb, 0x800047f7, 0x1000087f7, 0x10027ef, 0x20047df, 0x20047bf, 0x10027df,
  0x10000017fb, 0x10000087fb, 0x20000017fb, 0x8000017fb, 0x8000047fb, 0x100000027fb, 0x100000026ff, 0x80000027fb, 0x80000087fb, 0x10000087ef,
  0x20000016ff, 0x8000017bf, 0x100000177f, 0x10047ef, 0x10087ef, 0x20087df, 0x10107ef, 0x10047bf, 0x100877f, 0x400000ffb,
  0x400000dff, 0x40000017fb, 0x200000027fb, 0x800000047fb, 0x40000fdf, 0x80000fbf, 0x1ff7, 0x4ffb, 0x8ffb, 0x2ffb,
  0x10ffb, 0x2ff7, 0x37ef, 0x4ff7, 0xc77f, 0x67df, 0x67bf, 0x8ff7, 0xc7bf, 0x37df,
  0x97fb, 0x10ff7, 0x57fb, 0xa7fb, 0x117fb, 0x127fb, 0x57ef, 0xa77f, 0x97ef, 0x116ff,
  0x57bf, 0x977f, 0x117ef, 0x127df, 0x1ffb, 0x1fef, 0x37fb, 0x67fb, 0xc7fb, 0x10eff,
  0x2fdf, 0x8f7f, 0x4fbf, 0x80000007ff, 0x10000007ff, 0x8000007ff, 0x1000000bff, 0x2000000bff, 0x1000007ff, 0x800007ff,
  0x2000007ff, 0x400007ff, 0x200000013ff, 0x4000000bff, 0x4000007ff, 0x4bff, 0x8bff, 0x53ff, 0x2bff, 0x47ff,
  0x27ff, 0x87ff, 0x17ff, 0x107ff, 0x33ff, 0x1bff, 0xfff
]
private lemma p1_8_3_c2_ok : checkOptSorted (paraEval 10 22) 1172658349710349865156 1284491609461500876554 p1_8_3_c2 = true := by decide +kernel
private lemma p1_8_3 : HasGraphInjection (Fin 297) 11 (fun e => e = 22) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_3_c0, 1132552823297192476156, 1154770869552869572068), (p1_8_3_c1, 1154924906581095997606, 1172614451415681982276), (p1_8_3_c2, 1172658349710349865156, 1284491609461500876554)] (paraGraph 10) (paraEval 10 22) (by decide) (by decide) (paraEval_sound 10 22 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_3_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_3_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_3_c2_ok
  · cases hc

private def p1_8_4_c0 : List ℕ := [
  0x8000001ffe, 0x10000001ffe, 0x20000001ffe, 0x1000001ffe, 0x2000001ffe, 0x800001ffe, 0x4000001ffe, 0x9ffe, 0x5ffe, 0x11ffe,
  0x3ffe, 0x1000001fef, 0x800001fef, 0x2000001fef, 0x4000001fef, 0x8000001ff7, 0x10000001ff7, 0x8000001fef, 0x10000001fef, 0x8000001ffb,
  0x10000001ffb, 0x20000001ff7, 0x20000001fef, 0x20000001ffb, 0x8000001fdf, 0x10000001fdf, 0x20000001dff, 0x10000001eff, 0x8000001f7f, 0x20000001fdf,
  0x1000001ff7, 0x800001ff7, 0x2000001ff7, 0x1000001ffb, 0x800001ffb, 0x2000001ffb, 0x4000001ff7, 0x4000001dff, 0x2000001eff, 0x800001fbf,
  0x1000001f7f, 0x4000001ffb, 0x9ff7, 0x5ff7, 0x11ff7, 0x9ffb, 0x5ffb, 0x3ff7, 0x3fef, 0x11ffb,
  0x5fef, 0x9fef, 0x11fef, 0x3ffb, 0x3fdf, 0x11eff, 0x5fbf, 0x9f7f, 0x82000007ff, 0x400400007ff,
  0x84000007ff, 0xa000007ff, 0x800400007ff, 0x12000007ff, 0x9000007ff, 0x14000007ff, 0x14000000bff, 0x24000007ff, 0x400000017ff, 0x8000107ff,
  0x102000007ff, 0x8000087ff, 0x400087ff, 0x80000017ff, 0x400000027ff, 0x100000017ff, 0x400107ff, 0x800107ff, 0x30000007ff, 0x8000000fff,
  0x40000000fff, 0x10000000fff, 0x800800007ff, 0x800087ff, 0x400047ff, 0x11000007ff, 0x1000107ff, 0x10000001bff, 0x1000000fff, 0x22000007ff,
  0x800000fff, 0x2000000fff, 0x2800007ff, 0x1000000027ff, 0x800000017ff, 0x1000000017ff, 0x4800007ff, 0x80000002bff, 0x5000007ff, 0x800000027ff
]
private lemma p1_8_4_c0_ok : checkOptSorted (paraEval 10 23) 1232934086511127386710 1379312923960158087366 p1_8_4_c0 = true := by decide +kernel
private def p1_8_4_c1 : List ℕ := [
  0x1800007ff, 0x80000001bff, 0x1000000047ff, 0x200000017ff, 0x3000007ff, 0x80000000fff, 0x100000000fff, 0x20000000fff, 0x6000000bff, 0x20000001bff,
  0x6000007ff, 0x4000000fff, 0x10000087ff, 0x80000027ff, 0x100000027ff, 0x10000017ff, 0x80000087ff, 0x8000047ff, 0x20087ff, 0x8000017ff,
  0x10087ff, 0x10047ff, 0x10107ff, 0x80008bff, 0x800047ff, 0x1000087ff, 0x400027ff, 0x20047ff, 0x10027ff, 0x1000001bff,
  0x20000002bff, 0x2000001bff, 0x200000027ff, 0x800000047ff, 0x100000fff, 0x80000fff, 0x40000017ff, 0x200000fff, 0x40000fff, 0x200000033ff,
  0x4000001bff, 0x400000fff, 0xabff, 0xa7ff, 0x97ff, 0x57ff, 0x127ff, 0x117ff, 0x80004bff, 0x40047ff,
  0x20027ff, 0x10017ff, 0x9bff, 0x6bff, 0x5bff, 0x67ff, 0xc7ff, 0x4fff, 0x8fff, 0x37ff,
  0x2fff, 0x10fff, 0x73ff, 0x3bff, 0x1fff
]
private lemma p1_8_4_c1_ok : checkOptSorted (paraEval 10 23) 1379315140091374442150 1417222616111760683362 p1_8_4_c1 = true := by decide +kernel
private lemma p1_8_4 : HasGraphInjection (Fin 165) 11 (fun e => e = 23) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_4_c0, 1232934086511127386710, 1379312923960158087366), (p1_8_4_c1, 1379315140091374442150, 1417222616111760683362)] (paraGraph 10) (paraEval 10 23) (by decide) (by decide) (paraEval_sound 10 23 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_4_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_4_c1_ok
  · cases hc

private def p1_8_5_c0 : List ℕ := [
  0x40040000fff, 0x100040000fff, 0xa00000fff, 0x100080000fff, 0x900000fff, 0x80040000fff, 0x1200000fff, 0x40080000fff, 0x8100000fff, 0x8040000fff,
  0x10040000fff, 0x40000002fff, 0x8000010fff, 0x800010fff, 0x40000001fff, 0x800008fff, 0x80080000fff, 0x100100000fff, 0x1000010fff, 0x1100000fff,
  0x8000001fff, 0x880000fff, 0x20040000fff, 0x10000001fff, 0x100000002fff, 0x100000004fff, 0x80000002fff, 0x100000001fff, 0x80000001fff, 0x20000001fff,
  0x8000008fff, 0x8000002fff, 0x40000004fff, 0x10000002fff, 0x10000010fff, 0x40000010fff, 0x1000008fff, 0x800004fff, 0x2000010fff, 0x40008fff,
  0x80010fff, 0x40010fff, 0x80008fff, 0x40004fff, 0x100010fff, 0x1000001fff, 0x800001fff, 0x2000001fff, 0x280000fff, 0x140000fff,
  0x240000fff, 0x180000fff, 0x80000004fff, 0x300000fff, 0x20000002fff, 0x100000008fff, 0x480000fff, 0x500000fff, 0x440000fff, 0x600000fff,
  0x4000001fff, 0x80004fff, 0x100008fff, 0x40002fff, 0x200010fff, 0xafff, 0x14fff, 0x12fff, 0xcfff, 0x6fff,
  0x9fff, 0x5fff, 0x18fff, 0x11fff, 0x3fff
]
private lemma p1_8_5_c0_ok : checkOptSorted (paraEval 10 24) 1491553504193850061300 1575556796599292870862 p1_8_5_c0 = true := by decide +kernel
private lemma p1_8_5 : HasGraphInjection (Fin 75) 11 (fun e => e = 24) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_5_c0, 1491553504193850061300, 1575556796599292870862)] (paraGraph 10) (paraEval 10 24) (by decide) (by decide) (paraEval_sound 10 24 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_5_c0_ok
  · cases hc

private def p1_8_6_c0 : List ℕ := [
  0x1800001fff, 0x8000011fff, 0x40000003fff, 0x100000005fff, 0x100000003fff, 0x80000003fff, 0x40000005fff, 0x40000011fff, 0x8000009fff, 0x10000011fff,
  0x800011fff, 0x800009fff, 0x1000011fff, 0x8000003fff, 0x10000003fff, 0x80000005fff, 0x100000009fff, 0x20000003fff, 0x1000009fff, 0x800005fff,
  0x2000011fff, 0x15fff, 0xdfff, 0xbfff, 0x19fff, 0x13fff, 0x7fff
]
private lemma p1_8_6_c0_ok : checkOptSorted (paraEval 10 25) 1669202336138337172098 1764825955458965963228 p1_8_6_c0 = true := by decide +kernel
private lemma p1_8_6 : HasGraphInjection (Fin 27) 11 (fun e => e = 25) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_6_c0, 1669202336138337172098, 1764825955458965963228)] (paraGraph 10) (paraEval 10 25) (by decide) (by decide) (paraEval_sound 10 25 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_6_c0_ok
  · cases hc

private def p1_8_7_c0 : List ℕ := [0x100000007fff, 0x40000007fff, 0x80000007fff, 0x800000bfff, 0x1bfff, 0x17fff, 0xffff]
private lemma p1_8_7_c0_ok : checkOptSorted (paraEval 10 26) 1865631100299152744342 1991599480256501243426 p1_8_7_c0 = true := by decide +kernel
private lemma p1_8_7 : HasGraphInjection (Fin 7) 11 (fun e => e = 26) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_7_c0, 1865631100299152744342, 1991599480256501243426)] (paraGraph 10) (paraEval 10 26) (by decide) (by decide) (paraEval_sound 10 26 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_7_c0_ok
  · cases hc

private def p1_8_8_c0 : List ℕ := [0x1ffff]
private lemma p1_8_8_c0_ok : checkOptSorted (paraEval 10 27) 2264388604706155723164 2264388604706155723164 p1_8_8_c0 = true := by decide +kernel
private lemma p1_8_8 : HasGraphInjection (Fin 1) 11 (fun e => e = 27) := by
  refine hasGraphInjection_of_opt_chunks [(p1_8_8_c0, 2264388604706155723164, 2264388604706155723164)] (paraGraph 10) (paraEval 10 27) (by decide) (by decide) (paraEval_sound 10 27 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_8_8_c0_ok
  · cases hc

private def p1_9_1_c0 : List ℕ := [
  0x20008fba, 0x10004fda, 0x8002fea, 0x1000010f7a, 0x2000020efa, 0x800008fba, 0x8004fea, 0x10008fda, 0x20010fba, 0x10008fba,
  0x400004fda, 0x800008fb6, 0x1000010f76, 0x2000020ef6, 0x1000001ff2, 0x2000001ff2, 0x800001ff2, 0x400000037e6, 0x200000037e6, 0x8004fda,
  0x4000001ff2, 0x400001ff2, 0x800000037e6, 0x10000000053de, 0x20000000010b7e, 0x8000000008bbe, 0x1000000004bde, 0x100000002bee, 0x40000020efa, 0x20000010f7a,
  0x40000002fea, 0x20000002fea, 0x400000020efa, 0x4000000057d6, 0x400000004fda, 0x8008fea, 0x10010fda, 0x8010fea, 0x10010f7a, 0x8020fea,
  0x80000002fea, 0x10000008fba, 0x10000002fea, 0x10020fda, 0x8000000057d6, 0x800000004fda, 0x20000010f6e, 0x8000000055de, 0x4000000008fba, 0x4000000008dbe,
  0x200000004fda, 0x40000020eee, 0x2000000020efa, 0x800000004dde, 0x200000004f5e, 0x4000000056de, 0x400000020ede, 0x400000004ede, 0x8008fba, 0x8040fea,
  0x8010f7a, 0x80000002dee, 0x10000002fae, 0x20000002f6e, 0x8000001ff2, 0x1000000037e6, 0x1000000033ee, 0x8000001bf6, 0x100000002fea, 0x1000000004fda,
  0x8000000008fba, 0x20000000010f7a, 0x2000000376e, 0x400001fd6, 0x800001fb6, 0x1000001f76, 0xc000000bf3, 0x10000000033ee, 0x100000001bf6, 0x10000001fea,
  0x21000000f6b, 0x20000001fea, 0x42000000eeb, 0x40000001fea, 0x400008fda, 0x4000000037d6, 0x8000800000fb6, 0x800010fba, 0x8000800000bbb, 0x1000020f7a,
  0x84000000df6, 0x84000000deb, 0x80000001fea, 0x42000000ef6, 0x8000000037d6, 0x21000000f76, 0x8000000035ee, 0x400008fb6, 0x2000040efa, 0x4000000036ee
]
private lemma p1_9_1_c0_ok : checkOptSorted (paraEval 11 22) 941037953762367596168 950083961009503187422 p1_9_1_c0 = true := by decide +kernel
private def p1_9_1_c1 : List ℕ := [
  0x800010f76, 0x6000000df3, 0x40000000001bfa, 0x1800000fb3, 0x20000000001bfa, 0x1800000f73, 0x80000000033ee, 0x3000000f73, 0x8000000001bfa, 0xa000000bf3,
  0x200000000033ee, 0x200000000033f6, 0x9000000bf3, 0x80000000053de, 0x8800000bf3, 0x10000001fb6, 0x80000001df6, 0x20000001f76, 0x40000000001bf6, 0x1000000001bf6,
  0x8000000001bf6, 0x1000000002bee, 0x40000000010b7e, 0x6000000ef3, 0x1000000001bfa, 0x8000000004bde, 0x80000000033f6, 0x200000001fda, 0xc0000000deb, 0x10000000001dfa,
  0x440000000edb, 0x60000000eeb, 0x60000000f6b, 0x440000000eee, 0x400000001fda, 0x2000000001fba, 0x40000000035ee, 0x2000000001efa, 0x400010fda, 0x804000000df6,
  0x200000002fda, 0x10000010fba, 0x4000000001dfa, 0x4000800000fb6, 0x440000000eeb, 0x400000002fda, 0x20000020f7a, 0x4004000000df6, 0x402000000ef6, 0x402000000edb,
  0x4000800000dbb, 0x800020fba, 0x400020fda, 0x40000000055de, 0x2000000004fba, 0x200000020f7a, 0xc0000000eee, 0x800000001fda, 0x10000000001f7a, 0x10000000001df6,
  0x200000001f76, 0x800000001df6, 0x40000000037b6, 0x60000000f6e, 0xc0000000dee, 0x60000000eee, 0x2000000001ef6, 0x4000000001fba, 0x200000001fd6, 0x4000000001df6,
  0x800000002fda, 0x400000001ef6, 0x2000000001fb6, 0x42000000ef3, 0x21000000f73, 0x804000000ddb, 0x10000010f6e, 0x10000000008f7a, 0x1000040df6, 0x10000000008dbe,
  0x200000002f6e, 0xc0000000eeb, 0x400010f76, 0x1000040f7a, 0x400040fda, 0x800000002dee, 0x400040df6, 0x200000001f7a, 0x800000001dfa, 0x40000000057b6,
  0x40000000037ae, 0x4000000004fba, 0x20000020eee, 0x4004000000dbb, 0x800020ef6, 0x2000000004ede, 0x400000001fd6, 0x440000000ede, 0x800040df6, 0x4000000004dde
]
private lemma p1_9_1_c1_ok : checkOptSorted (paraEval 11 22) 950084147992525411134 950227848094145549158 p1_9_1_c1 = true := by decide +kernel
private def p1_9_1_c2 : List ℕ := [
  0x4000000037ce, 0x400000002eee, 0x40000000035f6, 0x400020ef6, 0x800040fba, 0x400000001efa, 0x5000000df3, 0x40000000002bfa, 0x20000000002bfa, 0x2800000ef3,
  0x4800000df3, 0x2800000fb3, 0x40000000004bfa, 0x10000000001f76, 0x84000000df3, 0x10000001fe6, 0x4000000001fb6, 0x800000001fd6, 0x8000000037ce, 0x20000001fe6,
  0x40000001fe6, 0x8000000002bee, 0x40000000002bee, 0x40000000008bbe, 0x20000000002bee, 0x20000000004bde, 0x40000000004bde, 0x8000000002bfa, 0x5000000f73, 0x40000000008bfa,
  0x20000000004bfa, 0x4800000fb3, 0x80000001fe6, 0x2000040dfa, 0x1000020efa, 0x800010f7a, 0x400008fba, 0x8000800000bb7, 0x2000000002fba, 0x10000020fba,
  0x10000000002dfa, 0xa0000000f6e, 0x4000000002fba, 0x10000000002f7a, 0x10000000004f7a, 0x2000000002eee, 0x10000020eee, 0x4000000002dee, 0x10000040fba, 0x10000000002dee,
  0x10000000004dde, 0xa0000000dee, 0x2000000002fae, 0x10000040fea, 0x2000000002efa, 0xa0000000f6b, 0x4000000002dfa, 0x10000000004dfa, 0x402000000ef3, 0x400020ff2,
  0x10000020fea, 0x10000000002f6e, 0x804000000df3, 0x4000000002fae, 0x10000000004f5e, 0x200000002fce, 0x400040ff2, 0x10000040dbe, 0x400000000579e, 0x4004000000df3,
  0x400000002fce, 0x2000000004f9e, 0x200000020e7e, 0x800040ff2, 0x10000020ebe, 0x400010ff2, 0x20000040fea, 0x4000800000fb3, 0x800020ff2, 0x800000002fce,
  0x10000000008f3e, 0x4000000004f9e, 0x1000040dfa, 0x10000010f3e, 0x1000040ff2, 0x20000020efa, 0x800020efa, 0x800040dfa, 0x20000020e7e, 0x400000002fea,
  0x800000002fea, 0x4000000004fda, 0x40000001ff2, 0x20000001ff2, 0x10000010f7a, 0x400010f7a, 0x400040dfa, 0x40000000057d6, 0x4000000037e6, 0x4000800000db7
]
private lemma p1_9_1_c2_ok : checkOptSorted (paraEval 11 22) 950227898370444890324 950428134722699412832 p1_9_1_c2 = true := by decide +kernel
private def p1_9_1_c3 : List ℕ := [
  0x200000020efa, 0x200000002fea, 0x400020efa, 0x2000000004fda, 0x402000000ed7, 0x80000001ff2, 0x8000000037e6, 0x10000000008fba, 0x10000001ff2, 0x4004000000db7,
  0x804000000dd7, 0x21000000f67, 0x42000000ee7, 0x84000000de7, 0x20000040dfa, 0x4000000002fea, 0x10000020efa, 0x10000040dfa, 0x400000001ff2, 0x2000000002fea,
  0x800000001ff2, 0x10000000004fda, 0x40000000037e6, 0x4000000001ff2, 0xa0000000d6f, 0x10000000002fea, 0x200000001ff2, 0x440000000ecf, 0x2000000001ff2, 0xc0000000cef,
  0x10000000001ff2, 0x60000000e6f, 0xc000000df6, 0x100000001fea, 0x10000000037d6, 0x6000000ef6, 0x1000000001fda, 0x3000000f76, 0x1800000fb6, 0x3000000ef6,
  0x6000000df6, 0x1800000f76, 0x8000000001fba, 0x1000000002fda, 0xa000000ef6, 0x40000000010efa, 0x20000000003776, 0x2000000000376e, 0x80000000057b6, 0x80000000037ae,
  0x8000000004fba, 0x20000000008f7a, 0x8800000fb6, 0xc000000bf6, 0x40000000001ef6, 0x20000000001f76, 0x10000000037ce, 0x8000000001fb6, 0x1000000001fd6, 0x100000001fe6,
  0xc000000df3, 0x100000001bfa, 0x10000000033f6, 0x5000000f76, 0x8000000002fba, 0x40000000008efa, 0x8000800000fba, 0x2800000fb6, 0x4800000fb6, 0x5000000df6,
  0x20000000002f7a, 0x20000000004f7a, 0x2800000ef6, 0x4800000df6, 0x800010fb6, 0x400008fd6, 0x1000020f76, 0x40000000002eee, 0xa000000bf6, 0x20000000002f6e,
  0x40000000004ede, 0x8000000002fae, 0x40000000008ebe, 0x9000000bf6, 0x800000000579e, 0x8800000bf6, 0x20000000004f5e, 0x8800000ff2, 0x9000000ff2, 0x84000000dee,
  0x10000001fba, 0x80000001dfa, 0x42000000eee, 0x21000000f6e, 0x8000000035f6, 0x20000001f7a, 0x4000000036f6, 0x2000040ef6, 0x1000000002fce, 0x40000000010e7e
]
private lemma p1_9_1_c3_ok : checkOptSorted (paraEval 11 22) 950428257116317574752 950939045234569659766 p1_9_1_c3 = true := by decide +kernel
private def p1_9_1_c4 : List ℕ := [
  0x8000000004f9e, 0x20000000008b7e, 0x40000000010afe, 0x8000000004bbe, 0xa000000ff2, 0x80000000053be, 0x1000000002bfa, 0xa000000ef3, 0x40000000010bfa, 0x80000000053f6,
  0x8000000004bfa, 0x20000000008bfa, 0x8000000004fda, 0x8800000fb3, 0x1000000002fea, 0x20000000008fba, 0x1000000002bde, 0x80000000057d6, 0x100000001ff2, 0x10000000037e6,
  0x40000000010f7a, 0x8800000bb7, 0x9000000b77, 0xa000000af7, 0xc0000009f7, 0x4000800000fba, 0x4004000000dfa, 0x200000002f7a, 0x804000000dde, 0x800000002dfa,
  0x10000000008dfa, 0x402000000ede, 0x400000002efa, 0x40000000055f6, 0x2000000004efa, 0x4004000000dbe, 0x10000010fea, 0x4000000004dfa, 0x200000020fda, 0x4000800000dbe,
  0x20000020fea, 0x400010fd6, 0x10000010fae, 0x800020fb6, 0x20000020f6e, 0x10000000008d7e, 0x4000000004dbe, 0x400020fd6, 0x200000020f5e, 0x2000000004ebe,
  0x804000000dfa, 0x40000000055be, 0x402000000efa, 0x4800000ff2, 0x400040dde, 0x400008ff2, 0x400020ede, 0x400010f5e, 0x800040dbe, 0x1000040d7e,
  0x1000040f76, 0x8000800000fb3, 0x800010ff2, 0x8000800000bbe, 0x1000020ff2, 0x800020ebe, 0x800040fb6, 0x400040fd6, 0x800000002dde, 0x400000002ede,
  0x200000002f5e, 0x8000000002fea, 0x20000000004fda, 0x40000000008afe, 0x20000000004b7e, 0x20000000002fea, 0x5000000ff2, 0x40000000004afe, 0x2800000ff2, 0x400008f9e,
  0x2000040ff2, 0x800010f3e, 0x1000000001ff2, 0x8000000002bbe, 0x40000000008fba, 0x80000000037e6, 0x8000000001ff2, 0x20000000001ff2, 0x4800000db7, 0x5000000d77,
  0x40000000004fda, 0x20000000002b7e, 0x40000000002fea, 0x40000000002afe, 0x200000000037e6, 0x2800000eb7, 0x6000000cf7, 0x40000000001ff2, 0x1800000f37, 0x10000020fae
]
private lemma p1_9_1_c4_ok : checkOptSorted (paraEval 11 22) 950940836342371768006 951243685621794298714 p1_9_1_c4 = true := by decide +kernel
private def p1_9_1_c5 : List ℕ := [
  0x10000000004d7e, 0xa0000000fea, 0x20000040f6e, 0x10000040fae, 0x4000000002dbe, 0x2000000002ebe, 0x10000000002d7e, 0xc000000ff2, 0x10000000033de, 0x100000001bee,
  0x84000000dfa, 0x8000000035de, 0x42000000efa, 0x4000000036de, 0x21000000f7a, 0x80000001dee, 0x40000001eee, 0x20000001f6e, 0x10000001fae, 0x6000000ff2,
  0x80000000033be, 0x3000000ff2, 0x2000000000337e, 0x1800000ff2, 0x1000000001bde, 0x8000000001bbe, 0x20000000001b7e, 0x40000000001afe, 0xc0000000fea, 0x40000000035be,
  0x440000000efa, 0x60000000fea, 0x800000001dde, 0x400000001ede, 0x200000001f5e, 0x4000000001dbe, 0x10000000001d7e, 0x2000000001ebe, 0x88000000df6, 0x8000400000fb6,
  0x11000000f6b, 0x20000800000f76, 0x22000000eeb, 0x44000000ef6, 0x11000000fb6, 0x22000000f76, 0x28000000f76, 0x208000000bdb, 0x4000400000fb6, 0x24000000deb,
  0x208000000f76, 0x2000400000fb6, 0x12000000eeb, 0x208000000fd6, 0x12000000fb6, 0x11000000fb3, 0x22000000f73, 0x208000000b7b, 0x28000000fe6, 0x480000000dde,
  0x408000000fd6, 0x44000000ef3, 0x48000000fe6, 0x10000400000f76, 0x12000000fb3, 0x204000000fd6, 0x2000400000fb3, 0x204000000d7b, 0x10000400000df6, 0x12000000fe6,
  0x24000000fe6, 0x404000000ef3, 0x4000400000fb3, 0x202000000e7b, 0x4000400000f9b, 0x10000400000f73, 0x12000000fe3, 0x204000000fd3, 0x24000000fe3, 0x11000000f6e,
  0x22000000eee, 0x44000000dee, 0x28000000b7b, 0x48000000afb, 0x88000000bee, 0x88000000fe6, 0x12000000eee, 0x24000000dee, 0x12000000ebb, 0x24000000d7b,
  0x202000000ede, 0x2000400000ef6, 0x404000000dde, 0x404000000fd6, 0x202000000fd6, 0x10000800000df6, 0x4000400000dde, 0x4000400000df6, 0x48000000bee, 0x11000000f3b
]
private lemma p1_9_1_c5_ok : checkOptSorted (paraEval 11 22) 951243808636556543578 955404621888069460206 p1_9_1_c5 = true := by decide +kernel
private def p1_9_1_c6 : List ℕ := [
  0x44000000cfb, 0x48000000ef3, 0x11000000fe6, 0x44000000fe6, 0x28000000bee, 0x22000000e7b, 0x11000000fab, 0x22000000f6b, 0x8000400000fb3, 0x28000000f73,
  0x22000000fe6, 0x44000000df6, 0x8000400000f9e, 0x8000400000bf6, 0x22000000ef6, 0x28000000fea, 0x20000800000bbe, 0x20000800000bf6, 0x20000800000f3e, 0x8000400000fda,
  0x20000800000fb6, 0x20000800000fba, 0x44000000eeb, 0x88000000bf6, 0x11000000f76, 0x48000000fea, 0x28000000b77, 0x48000000af7, 0x8000400000bbb, 0x20000800000bb7,
  0x8000400000fba, 0x88000000be7, 0x204000000dde, 0x10000400000f5e, 0x408000000bde, 0x208000000bde, 0x2000400000f9e, 0x480000000fce, 0x4000400000f9e, 0x4000400000df3,
  0x10000800000f3e, 0x208000000fd3, 0x208000000fda, 0x202000000fd3, 0x480000000dee, 0x204000000d7e, 0x404000000df6, 0x4000400000fd6, 0x11000000fe3, 0x44000000df3,
  0x208000000b7e, 0x480000000ede, 0x202000000e7e, 0x208000000b77, 0x202000000f5b, 0x10000800000f7a, 0x12000000fab, 0x28000000fe3, 0x22000000fe3, 0x22000000ef3,
  0x24000000df6, 0x408000000afe, 0x408000000fda, 0x208000000f7a, 0x404000000cfe, 0x404000000fd3, 0x48000000bf3, 0x408000000bd7, 0x208000000bd7, 0x202000000ef6,
  0x10000800000fb6, 0x4000400000fda, 0x28000000bf3, 0x404000000dd7, 0x4000400000dd7, 0x2000400000fd6, 0x404000000edb, 0x24000000f6b, 0x48000000fe3, 0x44000000fe3,
  0x4000400000dbb, 0x11000000f73, 0x48000000be7, 0x12000000ef6, 0x48000000bf6, 0x404000000efa, 0x24000000fea, 0x4000400000fba, 0x202000000f7a, 0x12000000fea,
  0x28000000be7, 0x2000400000fba, 0x24000000d77, 0x12000000eb7, 0x4000400000db7, 0x44000000de7, 0x11000000f67, 0x28000000bf6, 0x10000800000fba, 0x22000000ee7
]
private lemma p1_9_1_c6_ok : checkOptSorted (paraEval 11 22) 955404631722850773486 955590948523396137512 p1_9_1_c6 = true := by decide +kernel
private def p1_9_1_c7 : List ℕ := [
  0x2000400000fda, 0x28000000ff2, 0x404000000dfa, 0x202000000f57, 0x44000000cf7, 0x11000000f37, 0x48000000ff2, 0x22000000e77, 0x11000000fa7, 0x22000000f67,
  0x404000000ed7, 0x202000000efa, 0x44000000ee7, 0x24000000df3, 0x204000000f7a, 0x204000000fda, 0x204000000dd7, 0x204000000d77, 0x10000400000f7a, 0x404000000df3,
  0x204000000df6, 0x10000400000fda, 0x408000000bf6, 0x24000000de7, 0x204000000f5b, 0x12000000ef3, 0x12000000ee7, 0x10000400000d7b, 0x202000000ef3, 0x404000000cf7,
  0x202000000e77, 0x10000400000dfa, 0x4000400000fd3, 0x2000400000fd3, 0x480000000dcf, 0x208000000bf3, 0x208000000bf6, 0x204000000dfa, 0x408000000ff2, 0x208000000ff2,
  0x24000000ff2, 0x12000000fa7, 0x10000800000fb3, 0x204000000f57, 0x4000400000f97, 0x480000000ecf, 0x208000000bfa, 0x24000000f67, 0x12000000ff2, 0x204000000df3,
  0x10000400000ff2, 0x204000000ff2, 0x88000000dee, 0x88000000fea, 0x12000000ebe, 0x24000000d7e, 0x11000000f3e, 0x44000000eee, 0x28000000b7e, 0x22000000f6e,
  0x48000000afe, 0x11000000fae, 0x28000000f7a, 0x880000009fe, 0x48000000eee, 0x44000000efa, 0x28000000f6e, 0x11000000fba, 0x48000000eeb, 0x22000000f7a,
  0x44000000fea, 0x28000000f6b, 0x11000000fea, 0x22000000fea, 0x44000000dfa, 0x22000000efa, 0x88000000ff2, 0x28000000b6f, 0x48000000aef, 0x11000000f7a,
  0x88000000de7, 0x24000000f6e, 0x12000000fae, 0x12000000fba, 0x404000000ede, 0x202000000f5e, 0x202000000fda, 0x10000800000dfa, 0x24000000dfa, 0x408000000ede,
  0x480000000fda, 0x208000000f5e, 0x208000000f5b, 0x2000400000efa, 0x12000000efa, 0x8000400000ff2, 0x48000000bfa, 0x20000800000b7e, 0x480000000fea, 0x4000400000dfa
]
private lemma p1_9_1_c7_ok : checkOptSorted (paraEval 11 22) 955591029935436472810 956461681784894531956 p1_9_1_c7 = true := by decide +kernel
private def p1_9_1_c8 : List ℕ := [
  0x12000000eaf, 0x20000800000ff2, 0x28000000bfa, 0x44000000ff2, 0x8000400000bbe, 0x44000000cef, 0x408000000ed7, 0x208000000b5f, 0x22000000ff2, 0x20000800000f37,
  0x8000400000bfa, 0x22000000e6f, 0x11000000f2f, 0x208000000f57, 0x48000000ee7, 0x28000000f67, 0x11000000ff2, 0x204000000f5e, 0x10000400000d7e, 0x4000400000ff2,
  0x4000400000d9f, 0x10000800000ff2, 0x2000400000ff2, 0x3fea, 0x77d6, 0x41dfa, 0x6fda, 0x5fda, 0x30efa, 0xcfba,
  0xcfda, 0x18fba, 0x6fea, 0x21efa, 0x9fba, 0x11f7a, 0x30f7a, 0xd7b6, 0xb7b6, 0x236f6,
  0x13776, 0xd7d6, 0x236ee, 0x1376e, 0xb7ae, 0x3ff2, 0x77e6, 0x77ce, 0x41df6, 0x21ef6,
  0x9fb6, 0x5fd6, 0x3fe6, 0x42dfa, 0x44dfa, 0xafba, 0x28efa, 0x22efa, 0x14f7a, 0x12f7a,
  0x14fda, 0xafea, 0x28fba, 0x24efa, 0x12fea, 0x24fda, 0x22fea, 0x15776, 0x256f6, 0x157d6,
  0x256de, 0x1575e, 0x257d6, 0x5ff2, 0x9ff2, 0x11ff2, 0x21ff2, 0xb7e6, 0xd79e, 0x137e6,
  0x237e6, 0x42dee, 0x44dde, 0x44fda, 0x42fea, 0x22eee, 0x12f6e, 0xafae, 0x24ede, 0x28ebe,
  0x14f5e, 0x41ff2, 0x6fce, 0x30e7e, 0xcf9e, 0x18f3e, 0x8000001bf3, 0x8000001bfa, 0x1000000033e7, 0x1000000033f6
]
private lemma p1_9_1_c8_ok : checkOptSorted (paraEval 11 22) 956461784172731709556 965147286233290311840 p1_9_1_c8 = true := by decide +kernel
private def p1_9_1_c9 : List ℕ := [
  0x100000002beb, 0x400001fda, 0x1000000004bdb, 0x20000000010b7b, 0x8000000008bbb, 0x4000001dfa, 0x10000000053d7, 0x800000035f6, 0x800001fba, 0x2000001efa,
  0x1000001f7a, 0x20000003776, 0x400000036f6, 0x4000001df3, 0x100000002bfa, 0x400001fd3, 0x800000035e7, 0x10000000053f6, 0x2000001ef3, 0x800001fb3,
  0x1000001f73, 0x1000000004bfa, 0x20000000010bfa, 0x8000000008bfa, 0x400000036e7, 0x20000003767, 0x10000002fba, 0x80000002deb, 0x4000000008dbb, 0x800000004ddb,
  0x80000002dfa, 0x10000002fab, 0x20000002f7a, 0x40000002efa, 0x8000000055d7, 0x8000000055f6, 0x200000004f7a, 0x200000004f5b, 0x200000010fda, 0x10000008fea,
  0x40000002eeb, 0x20000002f6b, 0x2000000020fba, 0x4000000056f6, 0x400000004edb, 0x20000010f6b, 0x400000020edb, 0x40000020eeb, 0x800000004dfa, 0x4000000008dfa,
  0x400000004efa, 0x20000010fea, 0x4000000056d7, 0x400000020fda, 0x40000020fea, 0x400004ff2, 0x800008fb3, 0x1000010f73, 0x2000020ef3, 0x800008ff2,
  0x1000010ff2, 0x2000020ff2, 0x8040dee, 0x8020eee, 0x8010f6e, 0x8008fae, 0x8020eeb, 0x8010f6b, 0x8008fab, 0x10020ede,
  0x10010f5e, 0x10010f5b, 0x8004fce, 0x8004fcb, 0x10008f9e, 0x10008f9b, 0x20010f3e, 0x40000000010b7b, 0x20000000008bbb, 0x8000000004bdb,
  0x1000000002beb, 0x8800000bbb, 0x9000000b7b, 0xa000000afb, 0x80000000053d7, 0x100000001bf3, 0xc0000009fb, 0x10000000033e7, 0x40000000008bbb, 0x20000000004bdb,
  0x8000000002beb, 0x40000000004bdb, 0x40000000002beb, 0x20000000002beb, 0x4800000dbb, 0x5000000d7b, 0x2800000ebb, 0x1000000001bf3, 0x40000000001bf3, 0x8000000001bf3
]
private lemma p1_9_1_c9_ok : checkOptSorted (paraEval 11 22) 965247739675725188746 968900438868630316624 p1_9_1_c9 = true := by decide +kernel
private def p1_9_1_c10 : List ℕ := [
  0x20000000001bf3, 0x6000000cfb, 0x80000000033e7, 0x1800000f3b, 0x3000000e7b, 0x200000000033e7, 0x10000000008dbb, 0x400040ddb, 0x4000000004ddb, 0x800000002deb,
  0x800040dbb, 0x1000040d7b, 0x4004000000fb6, 0x804000000fd6, 0x2000000004edb, 0x200000020edb, 0x200000002f6b, 0x10000010f6b, 0x400020edb, 0x400010f5b,
  0x40000000055d7, 0x400000002eeb, 0x20000020eeb, 0x800020ebb, 0x402000000fd6, 0x4000800000df6, 0x80000001df3, 0x84000000fe6, 0x10000001fb3, 0x8000000035e7,
  0x40000001ef3, 0x20000001f73, 0x2000040df3, 0x400008fb3, 0x42000000fe6, 0x21000000fe6, 0x400008f9b, 0x1000020ef3, 0x800010f73, 0x4000000036e7,
  0x1000020e7b, 0x800010f3b, 0x8000800000bf3, 0x8000800000bf6, 0x10000000004ddb, 0x10000040dbb, 0x10000000002deb, 0x4000000002deb, 0x10000040deb, 0x20000040deb,
  0xa0000000d7b, 0x2000000002eeb, 0x10000020eeb, 0x10000020ebb, 0x2000000002fab, 0x10000000001df3, 0x800000001df3, 0x4000000001df3, 0xc0000000cfb, 0x400040df3,
  0x200000001f73, 0x1000040df3, 0x60000000e7b, 0x40000000035e7, 0x2000000001ef3, 0x200000001fd3, 0x800040df3, 0x400000001ef3, 0x2000000001fb3, 0x400010f73,
  0x10000010f3b, 0x400020ef3, 0x200000020e7b, 0x440000000fce, 0x200000002fcb, 0x400000001fd3, 0x800020ef3, 0x20000020e7b, 0x2000000004f9b, 0x440000000fcb,
  0x4000800000df3, 0x400000002fcb, 0x402000000fd3, 0x10000001fe3, 0x20000001fe3, 0x40000001fe3, 0x21000000fe3, 0x42000000fe3, 0x4000000037c7, 0x10000000002f6b,
  0x10000000004f5b, 0x4000000002fab, 0xa0000000d7e, 0x10000000001f73, 0x4000000001fb3, 0x800000001fd3, 0x10000000008f3b, 0x60000000e7e, 0xc0000000cfe, 0x4000000004f9b
]
private lemma p1_9_1_c10_ok : checkOptSorted (paraEval 11 22) 968900439548584879824 969283449004977847520 p1_9_1_c10 = true := by decide +kernel
private def p1_9_1_c11 : List ℕ := [
  0x800000002fcb, 0x40000000037a7, 0x4004000000fb3, 0x804000000fd3, 0x4000000005797, 0x80000001fe3, 0x84000000fe3, 0x8000000037c7, 0x100000001beb, 0x10000000033d7,
  0xc000000dfa, 0x40000000004edb, 0x40000000002eeb, 0x40000000008ebb, 0x20000000002f6b, 0x20000000004f5b, 0x8000000002fab, 0x2800000ebe, 0x4800000dbe, 0x5000000d7e,
  0x40000000001ef3, 0x20000000001f73, 0x8000000001fb3, 0x1000000001fd3, 0x40000000010e7b, 0x1000000002bdb, 0x1800000f3e, 0x3000000e7e, 0x6000000cfe, 0x20000000008f3b,
  0x8000000004bbb, 0x8000000004f9b, 0x1000000002fcb, 0x40000000010afb, 0x20000000003767, 0x80000000037a7, 0x8800000bbe, 0x9000000b7e, 0xa000000afe, 0x80000000053b7,
  0xa000000efa, 0x8000000005797, 0x8800000fba, 0x9000000f7a, 0x100000001fe3, 0xc0000009fe, 0x10000000037c7, 0x1000000001bdb, 0x8000000001bbb, 0x20000000001b7b,
  0x40000000001afb, 0x80000000033b7, 0x6000000efa, 0x20000000003377, 0x1800000fba, 0x3000000f7a, 0x3000000efa, 0x6000000dfa, 0x2000000000336f, 0x80000000033af,
  0x1800000f7a, 0xc000000bfa, 0x10000000033cf, 0x8000000001bb7, 0x1000000001bd7, 0x40000000001af7, 0x100000001be7, 0x8000000002bbb, 0x20000000004b7b, 0x40000000008afb,
  0x20000000002b7b, 0x40000000002afb, 0x40000000004afb, 0x5000000f7a, 0x4800000fba, 0x2800000fba, 0x5000000dfa, 0x2800000efa, 0x4800000dfa, 0xa000000bfa,
  0x9000000bfa, 0x8800000bfa, 0x20000000002b6f, 0x8000000002baf, 0x20000000004b5f, 0x40000000008abf, 0x1000000002bcf, 0x8000000004b9f, 0x20000000008b3f, 0x40000000010a7f,
  0x80000001deb, 0x8000000035d7, 0x84000000fea, 0x40000001eeb, 0x20000001f6b, 0x10000001fab, 0x4000000036d7, 0x42000000fea, 0x21000000fea, 0x800000002ddb
]
private lemma p1_9_1_c11_ok : checkOptSorted (paraEval 11 22) 969283514662782759776 971191279536063598896 p1_9_1_c11 = true := by decide +kernel
private def p1_9_1_c12 : List ℕ := [
  0x4000000004dbb, 0x10000000008d7b, 0x40000000055b7, 0x804000000fda, 0x400000002edb, 0x200000002f5b, 0x4004000000fba, 0x2000000004ebb, 0x10000010fab, 0x20000020f6b,
  0x200000020f5b, 0x402000000fda, 0x4000800000dfa, 0x800010fb3, 0x400008fd3, 0x1000020f73, 0x8000800000ff2, 0x8000800000bfa, 0x800000001ddb, 0x4000000001dbb,
  0x10000000001d7b, 0x40000000035b7, 0xc0000000efa, 0x400000001edb, 0x200000001f5b, 0x60000000f7a, 0xc0000000dfa, 0x800040db7, 0x1000040d77, 0x400040dd7,
  0x40000000035af, 0x60000000efa, 0x2000000001ebb, 0x440000000fda, 0x800020eb7, 0x400020ed7, 0x400010f57, 0x440000000fea, 0x84000000ff2, 0x8000000035cf,
  0x2000040ef3, 0x42000000ff2, 0x4000000036cf, 0x21000000ff2, 0x1000020e77, 0x800010f37, 0x400008f97, 0x4000000001db7, 0x800000001dd7, 0x10000000001d77,
  0x400000001ed7, 0x2000000001eb7, 0x200000001f57, 0x80000001de7, 0x40000001ee7, 0x20000001f67, 0x10000001fa7, 0x4000000002dbb, 0x10000000004d7b, 0x10000000002d7b,
  0xa0000000f7a, 0x2000000002ebb, 0xa0000000dfa, 0x10000020fab, 0x804000000ff2, 0x400000000559f, 0x400010fd3, 0x800020fb3, 0x4004000000ff2, 0x400020fd3,
  0x4000800000ff2, 0x402000000ff2, 0x4000000002daf, 0x10000000002d6f, 0x20000040f6b, 0x10000040daf, 0x10000000004d5f, 0x10000040fab, 0x10000020eaf, 0x2000000002eaf,
  0x800000002dcf, 0x1000040f73, 0x4000000004d9f, 0x10000000008d3f, 0x800040fb3, 0x400040fd3, 0x20000020e6f, 0x10000010f2f, 0x400000002ecf, 0x200000002f4f,
  0x2000000004e9f, 0x200000020e5f, 0x44ddb, 0x42deb, 0x24edb, 0x22eeb, 0x12f6b, 0xafab, 0x41df3, 0x256d7
]
private lemma p1_9_1_c12_ok : checkOptSorted (paraEval 11 22) 971192811344641668576 1000251755293539241530 p1_9_1_c12 = true := by decide +kernel
private def p1_9_1_c13 : List ℕ := [
  0x15757, 0x21ef3, 0x9fb3, 0xcf9b, 0x5fd3, 0x6fcb, 0x236e7, 0x13767, 0xb7a7, 0x3fe3,
  0x77c7, 0x1ffa, 0x37f6, 0x67ee, 0x67de, 0x37ee, 0x1ff6, 0x2ffa, 0x57f6, 0xa7ee,
  0xa7be, 0x57de, 0x4ffa, 0x8ffa, 0x10ffa, 0x20ffa, 0x97f6, 0x117f6, 0x97be, 0x1177e,
  0x2fee, 0x40ffa, 0x4fde, 0x8fbe, 0x8000000ff6, 0x1000000017ee, 0x10000000027de, 0x4000000ff6, 0x400000ff6, 0x2000000ff6,
  0x800000ff6, 0x1000000ff6, 0x800000fbb, 0x1000000f7b, 0x400000017ee, 0x200000017ee, 0x10000000fee, 0x20000000fee, 0x20000000f7b, 0x200000000fdb,
  0x10000000feb, 0x200000000f7e, 0x400000000fde, 0x20000000feb, 0x400000000efe, 0x40000000feb, 0x4000000017d7, 0x10000000fbe, 0x20000000f7e, 0x40000000efe,
  0x80000000dfe, 0x4000000016fe, 0x8000000015fe, 0x400000ff3, 0x800000ff3, 0x1000000ff3, 0x2000000ff3, 0x200000017e7, 0x400000017e7, 0x4000000ff3,
  0x800000017e7, 0x8000000027cf, 0x400000fde, 0x800000fbe, 0x1000000f7e, 0x4000000dfe, 0x2000000177e, 0x400000016fe, 0x800000015fe, 0x8000000025fe,
  0x8000000bfe, 0x1000000013fe, 0x1000000017f6, 0x10000000023df, 0x8000000ffa, 0x1000000013ef, 0x8000000bf7, 0x800000017f6, 0x8000000027ee, 0x4000000ffa,
  0x800000015ef, 0x400000017f6, 0x2000000ffa, 0x400000016ef, 0x1000000ffa, 0x200000017f6, 0x800000ffa, 0x4000000df7, 0x2000000ef7, 0x800000fb7
]
private lemma p1_9_1_c13_ok : checkOptSorted (paraEval 11 22) 1000251813327107395130 1048085711836727364348 p1_9_1_c13 = true := by decide +kernel
private def p1_9_1_c14 : List ℕ := [
  0x400000ffa, 0x8000000017f6, 0x8000000015df, 0x80000000ffa, 0x4000000017f6, 0x40000000ffa, 0x20000000ffa, 0x400000000ffa, 0x80000000def, 0x40000000eef,
  0x20000000f6f, 0x10000000ffa, 0x400000000edf, 0x200000000ffa, 0x40dfb, 0x20efb, 0x4fdb, 0x2feb, 0x216f7, 0x97b7,
  0x1276f, 0x57d7, 0xa7af, 0x1ff3, 0x37e7, 0x67cf, 0xffe, 0x17fe, 0x27fe, 0x7ff
]
private lemma p1_9_1_c14_ok : checkOptSorted (paraEval 11 22) 1048085897417161956348 1320034599650342741440 p1_9_1_c14 = true := by decide +kernel
private lemma p1_9_1 : HasGraphInjection (Fin 1430) 12 (fun e => e = 22) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_1_c0, 941037953762367596168, 950083961009503187422), (p1_9_1_c1, 950084147992525411134, 950227848094145549158), (p1_9_1_c2, 950227898370444890324, 950428134722699412832), (p1_9_1_c3, 950428257116317574752, 950939045234569659766), (p1_9_1_c4, 950940836342371768006, 951243685621794298714), (p1_9_1_c5, 951243808636556543578, 955404621888069460206), (p1_9_1_c6, 955404631722850773486, 955590948523396137512), (p1_9_1_c7, 955591029935436472810, 956461681784894531956), (p1_9_1_c8, 956461784172731709556, 965147286233290311840), (p1_9_1_c9, 965247739675725188746, 968900438868630316624), (p1_9_1_c10, 968900439548584879824, 969283449004977847520), (p1_9_1_c11, 969283514662782759776, 971191279536063598896), (p1_9_1_c12, 971192811344641668576, 1000251755293539241530), (p1_9_1_c13, 1000251813327107395130, 1048085711836727364348), (p1_9_1_c14, 1048085897417161956348, 1320034599650342741440)] (paraGraph 11) (paraEval 11 22) (by decide) (by decide) (paraEval_sound 11 22 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c2_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c3_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c4_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c5_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c6_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c7_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c8_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c9_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c10_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c11_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c12_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c13_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_1_c14_ok
  · cases hc

private def p1_9_2_c0 : List ℕ := [
  0x10020ffa, 0x400000004fde, 0x8020ffa, 0x8010ffa, 0x2000000020efe, 0x200000004fde, 0x20000002fee, 0x200000010f7e, 0x10010ffa, 0x40000020efe,
  0x20000010f7e, 0x8040ffa, 0x10000002fee, 0x8008ffa, 0x10000008fbe, 0x400000037ee, 0x200000037ee, 0x800000037ee, 0x1000001ff6, 0x8000000008fbe,
  0x2000001ff6, 0x800001ff6, 0x1000000004fde, 0x20000000010f7e, 0x4000001ff6, 0x100000002fee, 0x400001ff6, 0x20010ffa, 0x10008ffa, 0x1000010f7e,
  0x2000020efe, 0x800008fbe, 0x8004ffa, 0x400004fde, 0x1000000037ee, 0x8000001ff6, 0x4004000000dfb, 0x400020ff6, 0x2000000004fbe, 0x4000800000fbb,
  0x402000000efb, 0x10000000008f7e, 0x400040ff6, 0x4000000004fbe, 0x800040ff6, 0x400010ff6, 0x10000010fbe, 0x804000000dfb, 0x200000002fde, 0x800020ff6,
  0x20000020f7e, 0x400000002fde, 0x1000040ff6, 0x800000002fde, 0x40000000004bfe, 0x4800000ff3, 0x2800000ff3, 0x4000000037ee, 0x40000000008bfe, 0x40000000002bfe,
  0x20000000004bfe, 0x20000000002bfe, 0x5000000ff3, 0x40000001ff6, 0x20000001ff6, 0x8000000037ee, 0x21000000f77, 0x8000000002bfe, 0x80000001ff6, 0x10000001ff6,
  0x84000000df7, 0x10000000004f7e, 0x10000040fee, 0x10000020fee, 0x10000020fbe, 0xa0000000fee, 0x2000000002fbe, 0x10000000004dfe, 0x10000000002dfe, 0xa0000000feb,
  0x20000040fee, 0x10000040fbe, 0x4000000002fbe, 0x10000000002f7e, 0x2000000002efe, 0x4000000002dfe, 0x400000002fee, 0x400000001ff6, 0x800040ffa, 0x40000000037ee,
  0x4000000001ffa, 0x402000000ef7, 0x800020ffa, 0x400020ffa, 0x440000000eef, 0x400000001ffa, 0x2000000001ffa, 0x800000002fee, 0x800000001ff6, 0x4000000004fde
]
private lemma p1_9_2_c0_ok : checkOptSorted (paraEval 11 23) 1122381174839493677512 1128874942483737304684 p1_9_2_c0 = true := by decide +kernel
private def p1_9_2_c1 : List ℕ := [
  0x4000000001ff6, 0x200000002fee, 0x804000000df7, 0x1000040ffa, 0x400040ffa, 0x200000001ff6, 0xc0000000def, 0x800000001ffa, 0x10000000001ffa, 0x2000000004fde,
  0x20000020efe, 0x200000020efe, 0x4004000000df7, 0x2000000001ff6, 0x40000000037f6, 0x60000000eef, 0x60000000f6f, 0x400010ffa, 0x200000001ffa, 0x4000800000fb7,
  0x440000000edf, 0x10000000008fbe, 0x10000000001ff6, 0x10000010f7e, 0xc0000000eef, 0x4000000002fee, 0x8800000ff6, 0x9000000ff6, 0x2000000002fee, 0xa0000000def,
  0x20000040ffa, 0x4000000002ffa, 0x10000000002ffa, 0x2000000002ffa, 0x40000000010efe, 0x20000000008f7e, 0x8000000004fbe, 0x10000000002fee, 0xa000000ff6, 0x10000020efe,
  0xa0000000f6f, 0x10000040dfe, 0x10000000004ffa, 0x1000000002fde, 0x10000000037ee, 0x100000001ff6, 0xc000000bf7, 0x4800000ff6, 0x8000800000fbb, 0x8000800000fbe,
  0x40000000008efe, 0x20000000004f7e, 0x5000000ff6, 0x2800000ff6, 0x400008ff6, 0x400008fde, 0x42000000efb, 0x21000000f7b, 0x800010ff6, 0x1000020ff6,
  0x800010fbe, 0x1000020f7e, 0x4000000037de, 0x8000000002fbe, 0x20000000002f7e, 0x84000000dfb, 0x10000001fee, 0x2000040ff6, 0x8000000037de, 0x20000001fee,
  0x40000001fee, 0x8800000ff3, 0x9000000ff3, 0x80000000037ee, 0x8000000001ffa, 0x20000000001ffa, 0x200000000037ee, 0x200000000037f6, 0x80000001fee, 0x1000000002fee,
  0x1000000001ff6, 0x8000000004fde, 0x8000000004bfe, 0x8000000001ff6, 0x20000000001ff6, 0xa000000ff3, 0xa000000bf7, 0x1000000001ffa, 0x6000000df7, 0x40000000001ffa,
  0x1800000ff3, 0x3000000ff3, 0x9000000bf7, 0x80000000037f6, 0x8800000bf7, 0x1800000fb7, 0x1800000f77, 0x3000000f77, 0x200000000033fe, 0x40000000001bfe
]
private lemma p1_9_2_c1_ok : checkOptSorted (paraEval 11 23) 1128875177536449621484 1129385782300404188160 p1_9_2_c1 = true := by decide +kernel
private def p1_9_2_c2 : List ℕ := [
  0x1000000002bfe, 0x40000000010f7e, 0x40000000001ff6, 0x20000000001bfe, 0x8000000001bfe, 0x6000000ff3, 0x6000000ef7, 0x80000000033fe, 0x1000000001bfe, 0x4000800000fbe,
  0x4004000000dfe, 0x10000010fee, 0x400010fde, 0x10000000008dfe, 0x20000020fee, 0x2000000004efe, 0x400020fde, 0x4000000004dfe, 0x804000000dfe, 0x440000000efb,
  0x60000000feb, 0x402000000efe, 0x400040fde, 0xc0000000fee, 0x200000001fde, 0x10000000001dfe, 0x800040fbe, 0x200000002f7e, 0x800000002dfe, 0x40000000037be,
  0x60000000fee, 0x400000001fde, 0x2000000001fbe, 0x2000000001efe, 0x4000000001dfe, 0xc0000000feb, 0x400000002efe, 0x440000000efe, 0x40000000035fe, 0x20000000002ffa,
  0x800000001fde, 0x10000000001f7e, 0x4000000001fbe, 0x200000001f7e, 0x800000001dfe, 0x400000001efe, 0x8000000002fee, 0x20000000002fee, 0x5000000df7, 0x8000000002ffa,
  0x40000000002ffa, 0x2800000ef7, 0x2800000fb7, 0x20000000004ffa, 0x40000000004ffa, 0x40000001ffa, 0x20000001ffa, 0x40000000002fee, 0x4000000037f6, 0x1000020ffa,
  0x800010ffa, 0x40000000004fde, 0x5000000f77, 0x40000000008ffa, 0x4800000fb7, 0x80000001ffa, 0x8000000037f6, 0x2000040ffa, 0x10000001ffa, 0x1000020efe,
  0x800010f7e, 0x21000000f6f, 0x42000000eef, 0x400008ffa, 0x8000800000fb7, 0x8000800000bbf, 0x84000000def, 0x400008fbe, 0x400000002ffa, 0x20000020ffa,
  0x800000002ffa, 0x1000040dfe, 0x800020efe, 0x4000000004ffa, 0x800040dfe, 0x200000002ffa, 0x10000010ffa, 0x402000000edf, 0x4000800000dbf, 0x2000000004ffa,
  0x200000020ffa, 0xc000000ff6, 0x10000000037de, 0x804000000ddf, 0x400010f7e, 0x10000000008ffa, 0x400040dfe, 0x4004000000dbf, 0x400020efe, 0x100000001fee
]
private lemma p1_9_2_c2_ok : checkOptSorted (paraEval 11 23) 1129387247629867438320 1129855334401565552724 p1_9_2_c2 = true := by decide +kernel
private def p1_9_2_c3 : List ℕ := [
  0x6000000ff6, 0x3000000ff6, 0x80000000037be, 0x1800000ff6, 0x2000000000377e, 0x1000000001fde, 0x40000000001efe, 0x8000000001fbe, 0x100000001ffa, 0x10000000037f6,
  0xc000000ff3, 0xc000000df7, 0x10000000033fe, 0x100000001bfe, 0x84000000dfe, 0x42000000efe, 0x21000000f7e, 0x8000000035fe, 0x4000000036fe, 0x10000001fbe,
  0x80000001dfe, 0x20000001f7e, 0x1000000002ffa, 0x8000000004ffa, 0x20000000008ffa, 0xa000000ef7, 0x40000000010ffa, 0x8800000fb7, 0x28000000ff6, 0x48000000ff6,
  0x11000000fb7, 0x22000000f77, 0x44000000ef7, 0x10000800000f7b, 0x202000000f7b, 0x12000000feb, 0x2000400000fbb, 0x404000000dfb, 0x4000400000fdb, 0x2000400000fdb,
  0x408000000ff6, 0x208000000ff6, 0x24000000ff6, 0x404000000efb, 0x4000400000fbb, 0x24000000feb, 0x12000000fb7, 0x202000000efb, 0x404000000ef7, 0x10000800000fbb,
  0x4000400000fb7, 0x480000000eef, 0x208000000bfb, 0x12000000ff6, 0x204000000f7b, 0x10000400000f7b, 0x204000000fdb, 0x10000400000dfb, 0x204000000f77, 0x204000000dfb,
  0x10000400000ff6, 0x204000000ff6, 0x204000000fd7, 0x24000000ff3, 0x12000000fe7, 0x12000000ff3, 0x24000000fe7, 0x204000000ff3, 0x10000400000ff3, 0x88000000ff6,
  0x88000000df7, 0x8000400000fde, 0x20000800000fbe, 0x11000000fbb, 0x8000400000fbb, 0x28000000fee, 0x22000000f7b, 0x11000000feb, 0x44000000dfb, 0x20000800000bf7,
  0x28000000feb, 0x22000000feb, 0x22000000efb, 0x8000400000ff6, 0x48000000bfb, 0x20000800000f7e, 0x20000800000ff6, 0x28000000bfb, 0x48000000fee, 0x44000000efb,
  0x44000000ff6, 0x48000000feb, 0x44000000feb, 0x11000000f7b, 0x48000000bef, 0x22000000ff6, 0x28000000bef, 0x8000400000fbe, 0x8000400000bfb, 0x44000000def
]
private lemma p1_9_2_c3_ok : checkOptSorted (paraEval 11 23) 1130048367890013576144 1135617579835651662548 p1_9_2_c3 = true := by decide +kernel
private def p1_9_2_c4 : List ℕ := [
  0x11000000f6f, 0x20000800000f77, 0x22000000eef, 0x88000000bf7, 0x48000000ef7, 0x11000000ff6, 0x28000000f77, 0x4000400000fde, 0x12000000fbb, 0x10000800000fbe,
  0x2000400000fde, 0x202000000fdb, 0x10000800000f7e, 0x208000000fde, 0x24000000dfb, 0x208000000fdb, 0x480000000fee, 0x202000000fd7, 0x4000400000ff6, 0x28000000ff3,
  0x24000000fee, 0x12000000fee, 0x202000000efe, 0x480000000fde, 0x404000000efe, 0x408000000fde, 0x208000000f7b, 0x202000000f7e, 0x480000000efe, 0x4000400000fbe,
  0x408000000efe, 0x208000000f7e, 0x2000400000fbe, 0x4000400000dfb, 0x24000000def, 0x208000000bdf, 0x12000000efb, 0x12000000eef, 0x408000000ef7, 0x208000000f77,
  0x404000000fd7, 0x480000000dfe, 0x208000000fd7, 0x10000800000ff6, 0x4000400000ddf, 0x2000400000ff6, 0x48000000bf7, 0x11000000fe7, 0x28000000bf7, 0x22000000fe7,
  0x22000000ff3, 0x208000000b7f, 0x408000000fd7, 0x11000000f77, 0x44000000fe7, 0x44000000ff3, 0x11000000ff3, 0x28000000fe7, 0x48000000fe7, 0x10000400000fde,
  0x204000000fde, 0x204000000f7e, 0x10000400000f7e, 0x204000000dfe, 0x408000000bf7, 0x404000000df7, 0x208000000ff3, 0x204000000d7f, 0x10000400000dfe, 0x24000000df7,
  0x202000000ef7, 0x208000000bfe, 0x404000000ff3, 0x4000400000ff3, 0x2000400000ff3, 0x2000400000fd7, 0x4000400000fd7, 0x12000000ef7, 0x10000800000fb7, 0x404000000cff,
  0x4000400000f9f, 0x202000000e7f, 0x10000800000ff3, 0x204000000df7, 0x10000400000ffa, 0x88000000fee, 0x88000000dfe, 0x44000000fee, 0x48000000efb, 0x11000000fee,
  0x22000000fee, 0x28000000f7b, 0x44000000dfe, 0x22000000efe, 0x11000000f7e, 0x44000000efe, 0x11000000fbe, 0x28000000b7f, 0x48000000aff, 0x22000000f7e
]
private lemma p1_9_2_c4_ok : checkOptSorted (paraEval 11 23) 1135617594012696643284 1136564119960540961652 p1_9_2_c4 = true := by decide +kernel
private def p1_9_2_c5 : List ℕ := [
  0x28000000f7e, 0x88000000bfe, 0x88000000fe7, 0x24000000dfe, 0x404000000fde, 0x202000000fde, 0x10000800000dfe, 0x12000000efe, 0x12000000fbe, 0x12000000ebf,
  0x24000000d7f, 0x2000400000efe, 0x4000400000dfe, 0x48000000bfe, 0x28000000bfe, 0x8000400000ff3, 0x28000000ffa, 0x20000800000bfe, 0x20000800000ffa, 0x11000000f3f,
  0x44000000cff, 0x48000000ffa, 0x22000000e7f, 0x11000000faf, 0x22000000f6f, 0x8000400000bfe, 0x8000400000ffa, 0x20000800000fb7, 0x20000800000f3f, 0x44000000eef,
  0x8000400000bbf, 0x24000000ffa, 0x12000000faf, 0x404000000ffa, 0x202000000f5f, 0x4000400000ffa, 0x10000800000ffa, 0x24000000f6f, 0x12000000ffa, 0x404000000edf,
  0x4000400000dbf, 0x202000000ffa, 0x2000400000ffa, 0x77ee, 0x3ff6, 0x204000000f5f, 0x10000400000d7f, 0x11ffa, 0x9ffa, 0x21ffa,
  0xb7ee, 0x137f6, 0x237f6, 0x137ee, 0x237ee, 0x5ffa, 0xb7f6, 0x41ffa, 0x5ff6, 0x6fee,
  0x9ff6, 0x11ff6, 0x30efe, 0xcfde, 0x18f7e, 0x18fbe, 0xcfbe, 0x21ff6, 0x30f7e, 0x6fde,
  0x41ff6, 0x88000000ffa, 0x88000000def, 0x12ffa, 0x22ffa, 0x24ffa, 0xaffa, 0x14ffa, 0x28ffa, 0x42ffa,
  0x44ffa, 0x44dfe, 0xafee, 0x28efe, 0x12fee, 0x14f7e, 0x22fee, 0x24efe, 0x24fde, 0x42dfe,
  0xafbe, 0x22efe, 0x12f7e, 0x42fee, 0x44fde, 0x44000000ffa, 0x22000000ffa, 0x48000000eef, 0x28000000f6f, 0x11000000ffa
]
private lemma p1_9_2_c5_ok : checkOptSorted (paraEval 11 23) 1136564305084335879252 1137803749595270456630 p1_9_2_c5 = true := by decide +kernel
private def p1_9_2_c6 : List ℕ := [
  0x480000000ffa, 0x408000000edf, 0x208000000f5f, 0x3ffa, 0x77f6, 0x77de, 0x3fee, 0x6ffa, 0xcffa, 0x18ffa,
  0x30ffa, 0xd7f6, 0xb7be, 0x236fe, 0x1377e, 0x41dfe, 0x5fde, 0x21efe, 0x9fbe, 0x11f7e,
  0x20008ffa, 0x10004ffa, 0x20008fbb, 0x20008fbe, 0x10004fdb, 0x10004fde, 0x8002ffa, 0x8002fee, 0x1000010f7b, 0x800008fbb,
  0x2000020efb, 0x400004ff6, 0x800008ff6, 0x1000010ff6, 0x2000020ff6, 0x1000001ff3, 0x800001ff3, 0x2000001ff3, 0x8004fee, 0x200000037e7,
  0x400000037e7, 0x10008fde, 0x20010fbe, 0x10008fbb, 0x400001ff3, 0x20000000010bfe, 0x8000000008bfe, 0x1000000004bfe, 0x8004fdb, 0x4000001ff3,
  0x800000037e7, 0x100000002bfe, 0x20000010f7b, 0x20000002feb, 0x40000020efb, 0x40000002feb, 0x400000020efb, 0x400000004fdb, 0x10000008fee, 0x10000002feb,
  0x200000004fdb, 0x2000000020fbe, 0x200000004f7e, 0x20000010fee, 0x4000000008dfe, 0x40000020fee, 0x800000004dfe, 0x400000020fde, 0x400000004efe, 0x8008fee,
  0x8010fee, 0x8020fee, 0x10010fde, 0x10010f7b, 0x80000002feb, 0x10020fde, 0x800000004fdb, 0x4000000008fbb, 0x8040fee, 0x8008fbb,
  0x8020efb, 0x8010f7b, 0x10000002fbe, 0x80000002dfe, 0x20000002f7e, 0x40000002efe, 0x1000001ffa, 0x2000001ffa, 0x800001ffa, 0x400000037f6,
  0x200000037f6, 0x4000001ffa, 0x800000037f6, 0x400001ffa, 0x20000000010b7f, 0x8000000008bbf, 0x1000000004bdf, 0x100000002bef, 0x1000010ffa, 0x2000020ffa
]
private lemma p1_9_2_c6_ok : checkOptSorted (paraEval 11 23) 1138014462704374461540 1145557680558318707356 p1_9_2_c6 = true := by decide +kernel
private def p1_9_2_c7 : List ℕ := [
  0x800008ffa, 0x8004feb, 0x10008fdb, 0x20010f7e, 0x10008fbe, 0x400004ffa, 0x800008fb7, 0x1000010f77, 0x2000020ef7, 0x8004fde,
  0x40000002ffa, 0x20000002ffa, 0x40000020ffa, 0x20000010ffa, 0x400000004ffa, 0x400000020ffa, 0x80000002ffa, 0x800000004ffa, 0x4000000008ffa, 0x8008feb,
  0x10010fdb, 0x8010feb, 0x10010f7e, 0x8020feb, 0x10000002ffa, 0x10020efe, 0x4000000008dbf, 0x800000004ddf, 0x10000008ffa, 0x20000010f6f,
  0x200000004ffa, 0x200000010ffa, 0x200000004f5f, 0x40000020eef, 0x2000000020ffa, 0x400000004edf, 0x400000020edf, 0x8000001ff3, 0x8000001ffa, 0x80000002def,
  0x1000000037e7, 0x1000000037f6, 0x1000000033fe, 0x1000000033ef, 0x10000002faf, 0x40000002eef, 0x20000002f6f, 0x8000001bfe, 0x8008fbe, 0x8040dfe,
  0x8010f7e, 0x8000001bf7, 0x100000002feb, 0x1000000004fdb, 0x8000000008fbb, 0x20000000010f7b, 0x800000035fe, 0x2000000377e, 0x400000036fe, 0x400001fde,
  0x4000001dfe, 0x800001fbe, 0x2000001efe, 0x1000001f7e, 0x100000002ffa, 0x800000035ef, 0x1000000004ffa, 0x8000000008ffa, 0x20000000010ffa, 0x400000036ef,
  0x2000000376f, 0x4000001df7, 0x400001fd7, 0x2000001ef7, 0x800001fb7, 0x1000001f77, 0x2000040dfb, 0x1000020efb, 0x800010f7b, 0x400008fbb,
  0x8000800000bf7, 0x1000040dfb, 0x800040dfb, 0x20000020efb, 0x800020efb, 0x400000002feb, 0x400040dfb, 0x10000010f7b, 0x400010f7b, 0x200000020efb,
  0x200000002feb, 0x400020efb, 0x2000000004fdb, 0x4000800000df7, 0x402000000fd7, 0x20000001ff3, 0x40000001ff3, 0x4000000037e7, 0x800000002feb, 0x4000000004fdb
]
private lemma p1_9_2_c7_ok : checkOptSorted (paraEval 11 23) 1145557722496535823004 1149795393972485859178 p1_9_2_c7 = true := by decide +kernel
private def p1_9_2_c8 : List ℕ := [
  0x10000001ff3, 0x21000000fe7, 0x42000000fe7, 0x10000000008fbb, 0x4004000000fb7, 0x804000000fd7, 0x80000001ff3, 0x8000000037e7, 0x84000000fe7, 0x20000040dfb,
  0x10000040dfb, 0x10000020efb, 0x2000000002feb, 0x400000001ff3, 0x4000000002feb, 0x200000001ff3, 0x2000000001ff3, 0x440000000fcf, 0x10000000004fdb, 0x10000000002feb,
  0xa0000000d7f, 0x800000001ff3, 0x4000000001ff3, 0x40000000037e7, 0x10000000001ff3, 0xc0000000cff, 0x60000000e7f, 0xc000000bfb, 0x10000000033ef, 0x100000001bf7,
  0x40000000001bfb, 0x20000000001bfb, 0x8000000001bfb, 0x6000000dfb, 0x1800000fbb, 0x3000000efb, 0x3000000f7b, 0x1800000f7b, 0x80000000033ef, 0x200000000033f7,
  0x200000000033ef, 0xa000000bfb, 0x9000000bfb, 0x8800000bfb, 0x1000000001bfb, 0x6000000efb, 0x80000000033f7, 0x40000000001bf7, 0x1000000001bf7, 0x8000000001bf7,
  0x1000000002bef, 0x40000000010b7f, 0x8000000004bdf, 0x40000000002bfb, 0x20000000002bfb, 0x40000000004bfb, 0x5000000dfb, 0x2800000fbb, 0x2800000efb, 0x4800000dfb,
  0x8000000002bfb, 0x40000000008bfb, 0x20000000004bfb, 0x5000000f7b, 0x4800000fbb, 0x8000000002bef, 0x40000000002bef, 0x40000000008bbf, 0x20000000002bef, 0x20000000004bdf,
  0x40000000004bdf, 0x10000001feb, 0x20000001feb, 0x40000001feb, 0x21000000feb, 0x42000000feb, 0x400008fdb, 0x4000000037d7, 0x800010fbb, 0x1000020f7b,
  0x8000800000ff6, 0x8000800000bfb, 0x80000001feb, 0x84000000ff6, 0x84000000feb, 0x8000000037d7, 0x8000000035ef, 0x2000040efb, 0x42000000ff6, 0x21000000ff6,
  0x400008fb7, 0x4000000036ef, 0x1000020ef7, 0x800010f77, 0x80000001df7, 0x10000001fb7, 0x40000001ef7, 0x20000001f77, 0x200000002fdb, 0x10000010fbb
]
private lemma p1_9_2_c8_ok : checkOptSorted (paraEval 11 23) 1149797721523878006076 1150906389474932871260 p1_9_2_c8 = true := by decide +kernel
private def p1_9_2_c9 : List ℕ := [
  0x2000000004fbb, 0x200000020f7b, 0x400000002fdb, 0x20000020f7b, 0x402000000fdb, 0x4000800000dfb, 0x10000000001dfb, 0x4000000001dfb, 0xc0000000dfb, 0x200000001fdb,
  0x60000000f7b, 0x60000000efb, 0x40000000035ef, 0x2000000001efb, 0x400000001fdb, 0x2000000001fbb, 0x440000000fdb, 0x804000000ff6, 0x440000000fee, 0x400010fdb,
  0x4004000000ff6, 0x440000000feb, 0x800020fbb, 0x400020fdb, 0x4000800000ff6, 0x402000000ff6, 0x800000001dfb, 0xc0000000efb, 0x10000000008f7b, 0x800000002fdb,
  0x200000001f7b, 0x400040df7, 0x1000040df7, 0x40000000035f7, 0x4000000004fbb, 0x400000001efb, 0x804000000fdb, 0x800040df7, 0x400010f77, 0x4004000000fbb,
  0x440000000fde, 0x400020ef7, 0x800020ef7, 0x42000000ff3, 0x21000000ff3, 0x4000000037cf, 0x800000001fdb, 0x10000000001f7b, 0x10000000001df7, 0x800000001df7,
  0x4000000001fbb, 0xc0000000efe, 0x4000000001df7, 0x200000001f77, 0x40000000037b7, 0x60000000f7e, 0xc0000000dfe, 0x60000000efe, 0x2000000001ef7, 0x200000001fd7,
  0x10000000008dbf, 0x400000001ef7, 0x2000000001fb7, 0x800000002def, 0x1000040f7b, 0x400040fdb, 0x40000000037af, 0x4000000004ddf, 0x400000001fd7, 0x800040fbb,
  0x10000010f6f, 0x200000002f6f, 0x20000020eef, 0x2000000004edf, 0x200000020edf, 0x400000002eef, 0x84000000ff3, 0x10000001fe7, 0x8000000037cf, 0x20000001fe7,
  0x40000001fe7, 0x10000000001f77, 0x4000000001fb7, 0x800000001fd7, 0x80000001fe7, 0x10000000002dfb, 0xa0000000dfb, 0x2000000002fbb, 0x10000020fbb, 0x10000000004dfb,
  0x4000000002dfb, 0xa0000000f7b, 0x2000000002efb, 0x10000020feb, 0x400020ff3, 0x402000000ff3, 0x10000000004f7b, 0x4000000002fbb, 0x10000000002f7b, 0x10000000002def
]
private lemma p1_9_2_c9_ok : checkOptSorted (paraEval 11 23) 1150909260109357273724 1151165787338153879722 p1_9_2_c9 = true := by decide +kernel
private def p1_9_2_c10 : List ℕ := [
  0x10000000004ddf, 0x4000000002def, 0x10000040def, 0x20000040f7b, 0x10000040fbb, 0xa0000000f7e, 0x10000040feb, 0x10000020eef, 0x2000000002eef, 0xa0000000dfe,
  0x2000000002faf, 0x400010ff3, 0x800020ff3, 0x4000800000ff3, 0x10000040dbf, 0x20000040feb, 0x10000020ebf, 0x400040ff3, 0x804000000ff3, 0x100000001bfb,
  0x800040ff3, 0x200000002fcf, 0x4004000000ff3, 0xc000000dfb, 0x200000020e7f, 0x2000000004f9f, 0x400000002fcf, 0x10000000033f7, 0x10000000002f6f, 0x10000000004f5f,
  0x4000000002faf, 0x1000040ff3, 0x10000010f3f, 0x20000020e7f, 0x10000000008f3f, 0x800000002fcf, 0x4000000004f9f, 0x1000000002bfb, 0x40000000010bfb, 0x8000000004bfb,
  0x20000000008bfb, 0x8000000004fdb, 0x1000000002feb, 0x20000000008fbb, 0xa000000efb, 0x8800000fbb, 0x9000000f7b, 0x40000000010f7b, 0x8800000bbf, 0x9000000b7f,
  0xa000000aff, 0x100000001ff3, 0x10000000037e7, 0xc0000009ff, 0x8000000002feb, 0x20000000004fdb, 0x20000000002feb, 0x40000000008fbb, 0x40000000004fdb, 0x40000000002feb,
  0x4800000dbf, 0x5000000d7f, 0x2800000ebf, 0x1000000001ff3, 0x8000000001ff3, 0x20000000001ff3, 0x80000000037e7, 0x200000000037e7, 0x40000000001ff3, 0x6000000cff,
  0x1800000f3f, 0x3000000e7f, 0x80000001dfb, 0x84000000fee, 0x10000001fbb, 0x8000000035f7, 0x40000001efb, 0x20000001f7b, 0x42000000fee, 0x21000000fee,
  0x4000000036f7, 0x10000000008dfb, 0x800000002dfb, 0x4000000004dfb, 0x804000000fde, 0x200000002f7b, 0x4004000000fbe, 0x2000000004efb, 0x10000010feb, 0x400000002efb,
  0x200000020fdb, 0x20000020feb, 0x402000000fde, 0x4000800000dfe, 0x400008ff3, 0x800010ff3, 0x1000020ff3, 0x8000800000ff3, 0x8000800000bfe, 0x400040ddf
]
private lemma p1_9_2_c10_ok : checkOptSorted (paraEval 11 23) 1151165822296486926506 1151933735598727989594 p1_9_2_c10 = true := by decide +kernel
private def p1_9_2_c11 : List ℕ := [
  0x800040dbf, 0x1000040d7f, 0x400020edf, 0x400010f5f, 0x800020ebf, 0x2000040ff3, 0x400008f9f, 0x1000020e7f, 0x800010f3f, 0x100000001feb,
  0xc000000dfe, 0x10000000037d7, 0x40000000010efb, 0x1000000002fdb, 0x20000000008f7b, 0x8000000004fbb, 0xa000000efe, 0x8800000fbe, 0x9000000f7e, 0x1000000001fdb,
  0x8000000001fbb, 0x6000000efe, 0x1800000fbe, 0x3000000f7e, 0x3000000efe, 0x6000000dfe, 0x1800000f7e, 0x20000000003777, 0x2000000000376f, 0x80000000037af,
  0xc000000bfe, 0x10000000037cf, 0x40000000001ef7, 0x20000000001f77, 0x8000000001fb7, 0x1000000001fd7, 0x100000001fe7, 0x40000000008efb, 0x8000000002fbb, 0x20000000004f7b,
  0x20000000002f7b, 0x5000000f7e, 0x4800000fbe, 0x2800000fbe, 0x5000000dfe, 0x2800000efe, 0x4800000dfe, 0xa000000bfe, 0x9000000bfe, 0x8800000bfe,
  0x9000000ffa, 0x8800000ffa, 0x40000000002eef, 0x40000000004edf, 0x40000000008ebf, 0x20000000002f6f, 0x8000000002faf, 0x20000000004f5f, 0xa000000ffa, 0x40000000010e7f,
  0x1000000002fcf, 0x20000000008f3f, 0x8000000004f9f, 0x20000000008b7f, 0x40000000010aff, 0x8000000004bbf, 0x1000000002bdf, 0x4800000ffa, 0x5000000ffa, 0x2800000ffa,
  0x40000000008aff, 0x20000000004b7f, 0x40000000004aff, 0x8000000002bbf, 0x20000000002b7f, 0x40000000002aff, 0x8000800000ffa, 0x800010fb7, 0x400008fd7, 0x1000020f77,
  0x2000040ef7, 0x4004000000ffa, 0x4000800000ffa, 0x804000000ffa, 0x402000000ffa, 0x10000000008d7f, 0x4000000004dbf, 0x400010fd7, 0x10000010faf, 0x800020fb7,
  0x20000020f6f, 0x2000000004ebf, 0x400020fd7, 0x200000020f5f, 0x800000002ddf, 0x400000002edf, 0x200000002f5f, 0x1000040f77, 0x800040fb7, 0x400040fd7
]
private lemma p1_9_2_c11_ok : checkOptSorted (paraEval 11 23) 1151936413901457760090 1153416856683274923980 p1_9_2_c11 = true := by decide +kernel
private def p1_9_2_c12 : List ℕ := [
  0xa0000000ffa, 0xc000000ffa, 0x10000000033df, 0x10000000004d7f, 0x10000020faf, 0x4000000002dbf, 0x10000000002d7f, 0x2000000002ebf, 0x100000001bef, 0x20000040f6f,
  0x10000040faf, 0x6000000ffa, 0x80000000033bf, 0x3000000ffa, 0x2000000000337f, 0x1800000ffa, 0x1000000001bdf, 0x8000000001bbf, 0x20000000001b7f, 0x40000000001aff,
  0x84000000ffa, 0x8000000035df, 0x42000000ffa, 0x4000000036df, 0x21000000ffa, 0x80000001def, 0x40000001eef, 0x20000001f6f, 0x10000001faf, 0xc0000000ffa,
  0x40000000035bf, 0x60000000ffa, 0x440000000ffa, 0x800000001ddf, 0x4000000001dbf, 0x10000000001d7f, 0x400000001edf, 0x200000001f5f, 0x2000000001ebf, 0x8000001bfb,
  0x1000000033f7, 0x100000002bfb, 0x400001fdb, 0x1000000004bfb, 0x20000000010bfb, 0x8000000008bfb, 0x800001fbb, 0x1000001f7b, 0x20000003777, 0x10000002fbb,
  0x200000004f7b, 0x20000002f7b, 0x200000010fdb, 0x10000008feb, 0x2000000020fbb, 0x400000004efb, 0x20000010feb, 0x400000020fdb, 0x40000020feb, 0x400004ff3,
  0x800008ff3, 0x1000010ff3, 0x2000020ff3, 0x8040def, 0x8020eef, 0x8010f6f, 0x8008faf, 0x10020edf, 0x10010f5f, 0x8004fcf,
  0x10008f9f, 0x20010f3f, 0x3feb, 0x77d7, 0x41dfb, 0x6fdb, 0x5fdb, 0x30efb, 0xcfbb, 0xcfdb,
  0x18fbb, 0x6feb, 0x21efb, 0x9fbb, 0x11f7b, 0x30f7b, 0xb7b7, 0x236f7, 0x13777, 0x236ef,
  0x1376f, 0xb7af, 0x3ff3, 0x77e7, 0x77cf, 0x41df7, 0x21ef7, 0x9fb7, 0x5fd7, 0x3fe7
]
private lemma p1_9_2_c12_ok : checkOptSorted (paraEval 11 23) 1153574454765989552926 1184148388693057168436 p1_9_2_c12 = true := by decide +kernel
private def p1_9_2_c13 : List ℕ := [
  0x42dfb, 0x44dfb, 0xafbb, 0x28efb, 0x22efb, 0x14f7b, 0x12f7b, 0x14fdb, 0xafeb, 0x28fbb,
  0x24efb, 0x12feb, 0x24fdb, 0x22feb, 0x5ff3, 0x9ff3, 0x11ff3, 0x21ff3, 0xb7e7, 0x137e7,
  0x237e7, 0x42def, 0x44ddf, 0x44fdb, 0x42feb, 0x22eef, 0x12f6f, 0xafaf, 0x24edf, 0x28ebf,
  0x14f5f, 0x41ff3, 0x6fcf, 0x30e7f, 0xcf9f, 0x18f3f, 0x117fe, 0x127fe, 0x217fe, 0x97fe,
  0x8ffe, 0x20ffe, 0x4ffe, 0xa7fe, 0x57fe, 0x40ffe, 0x2ffe, 0xc7fe, 0x67fe, 0x37fe,
  0x1ffe, 0x1000000ffb, 0x2000000ffb, 0x800000ffb, 0x400000017f7, 0x200000017f7, 0x400000017ef, 0x4000000ffb, 0x400000ffb, 0x800000017f7,
  0x8000000027ef, 0x800000017ef, 0x800000ff7, 0x1000000ff7, 0x2000000ff7, 0x4000000ff7, 0x40000000ffb, 0x20000000ffb, 0x4000000017f7, 0x400000000ffe,
  0x80000000ffe, 0x10000000ffb, 0x8000000017fe, 0x40000000ffe, 0x8000000017df, 0x20000000ffe, 0x20000000fef, 0x200000000ffb, 0x40000000fef, 0x200000000ffe,
  0x4000000017fe, 0x400000000fdf, 0x80000000fef, 0x10000000ffe, 0x20000000f7f, 0x8000000ffe, 0x1000000017fe, 0x10000000027fe, 0x10000000027df, 0x1000000017ef,
  0x8000000ff7, 0x4000000ffe, 0x2000000ffe, 0x1000000ffe, 0x800000ffe, 0x400000017fe, 0x200000017fe, 0x400000ffe, 0x800000fbf, 0x1000000f7f
]
private lemma p1_9_2_c13_ok : checkOptSorted (paraEval 11 23) 1184192932788137327160 1260580539722351650176 p1_9_2_c13 = true := by decide +kernel
private def p1_9_2_c14 : List ℕ := [
  0x1ffb, 0x37f7, 0x67ef, 0x67df, 0x37ef, 0x1ff7, 0x2ffb, 0x4ffb, 0x8ffb, 0x10ffb,
  0x20ffb, 0x57f7, 0xa7ef, 0xa7bf, 0x57df, 0x97f7, 0x117f7, 0x127ef, 0x217f7, 0x97bf,
  0x1177f, 0x40ffb, 0x2fef, 0x20eff, 0x4fdf, 0x8fbf, 0x47ff, 0x27ff, 0x17ff, 0xfff
]
private lemma p1_9_2_c14_ok : checkOptSorted (paraEval 11 23) 1275766577869043525594 1418510257515627804924 p1_9_2_c14 = true := by decide +kernel
private lemma p1_9_2 : HasGraphInjection (Fin 1430) 12 (fun e => e = 23) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_2_c0, 1122381174839493677512, 1128874942483737304684), (p1_9_2_c1, 1128875177536449621484, 1129385782300404188160), (p1_9_2_c2, 1129387247629867438320, 1129855334401565552724), (p1_9_2_c3, 1130048367890013576144, 1135617579835651662548), (p1_9_2_c4, 1135617594012696643284, 1136564119960540961652), (p1_9_2_c5, 1136564305084335879252, 1137803749595270456630), (p1_9_2_c6, 1138014462704374461540, 1145557680558318707356), (p1_9_2_c7, 1145557722496535823004, 1149795393972485859178), (p1_9_2_c8, 1149797721523878006076, 1150906389474932871260), (p1_9_2_c9, 1150909260109357273724, 1151165787338153879722), (p1_9_2_c10, 1151165822296486926506, 1151933735598727989594), (p1_9_2_c11, 1151936413901457760090, 1153416856683274923980), (p1_9_2_c12, 1153574454765989552926, 1184148388693057168436), (p1_9_2_c13, 1184192932788137327160, 1260580539722351650176), (p1_9_2_c14, 1275766577869043525594, 1418510257515627804924)] (paraGraph 11) (paraEval 11 23) (by decide) (by decide) (paraEval_sound 11 23 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c2_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c3_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c4_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c5_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c6_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c7_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c8_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c9_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c10_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c11_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c12_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c13_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_2_c14_ok
  · cases hc

private def p1_9_3_c0 : List ℕ := [
  0x20000003fee, 0x40000003fee, 0x10000003fee, 0x80000003fee, 0x100000003fee, 0x400000003ff6, 0x200000003ff6, 0x400000003fee, 0x800000003ff6, 0x200000003fee,
  0x800000003fee, 0x400000003ffa, 0x200000003ffa, 0x800000003ffa, 0x1000000003ff6, 0x1000000003fee, 0x200000003fde, 0x400000003fde, 0x800000003fde, 0x1000000003ffa,
  0x1000000003bfe, 0x800000003dfe, 0x200000003f7e, 0x400000003efe, 0x1000000003fde, 0x40000003ff6, 0x20000003ff6, 0x80000003ff6, 0x10000003ff6, 0x100000003ff6,
  0x40000003ffa, 0x20000003ffa, 0x80000003ffa, 0x10000003ffa, 0x100000003bfe, 0x10000003fbe, 0x80000003dfe, 0x20000003f7e, 0x100000003ffa, 0x13ff6,
  0x23ff6, 0xbff6, 0x43ff6, 0x7ff6, 0x7fee, 0x13ffa, 0x23ffa, 0xbffa, 0x43ffa, 0xbfee,
  0x13fee, 0x23fee, 0x43fee, 0x7ffa, 0x7fde, 0x43dfe, 0xbfbe, 0x23efe, 0x13f7e, 0x20000003fe7,
  0x40000003fe7, 0x10000003fe7, 0x80000003fe7, 0x20000003feb, 0x40000003feb, 0x10000003feb, 0x80000003feb, 0x100000003fe7, 0x100000003feb, 0x100000003bef,
  0x400000003feb, 0x200000003feb, 0x800000003feb, 0x400000003fe7, 0x200000003fe7, 0x800000003fe7, 0x80000003def, 0x10000003faf, 0x40000003eef, 0x20000003f6f,
  0x400000003ff3, 0x200000003ff3, 0x800000003ff3, 0x200000003fd7, 0x400000003fd7, 0x1000000003feb, 0x800000003fd7, 0x200000003fdb, 0x400000003fdb, 0x800000003df7,
  0x800000003fdb, 0x200000003f77, 0x400000003ef7, 0x800000003def, 0x200000003f6f, 0x400000003eef, 0x1000000003ff3, 0x200000003fcf, 0x400000003fcf, 0x800000003fcf
]
private lemma p1_9_3_c0_ok : checkOptSorted (paraEval 11 24) 1221408699273238325968 1276207677459098354938 p1_9_3_c0 = true := by decide +kernel
private def p1_9_3_c1 : List ℕ := [
  0x800000003dfb, 0x200000003f7b, 0x400000003efb, 0x1000000003fdb, 0x800000003ddf, 0x400000003edf, 0x200000003f5f, 0x20000003ff3, 0x40000003ff3, 0x10000003ff3,
  0x80000003ff3, 0x100000003bf7, 0x80000003df7, 0x10000003fb7, 0x40000003ef7, 0x20000003f77, 0x100000003bfb, 0x100000003ff3, 0x80000003dfb, 0x10000003fbb,
  0x40000003efb, 0x20000003f7b, 0x7feb, 0xbfeb, 0x13feb, 0x23feb, 0x7fd7, 0x43feb, 0x13ff3, 0x23ff3,
  0x7fe7, 0x43df7, 0xbff3, 0xbfb7, 0x23ef7, 0x13f77, 0x43ff3, 0xbfe7, 0x13fe7, 0x23fe7,
  0x43fe7, 0x7fdb, 0x43dfb, 0xbfbb, 0x23efb, 0x13f7b, 0x7ff3, 0x43def, 0x23eef, 0x13f6f,
  0xbfaf, 0x7fcf, 0x4000000002ffe, 0x10000000002ffe, 0x10000000004ffe, 0x2000000002ffe, 0x10000020ffe, 0x20000000002ffe, 0x20000000004ffe, 0x40000000004ffe,
  0x200000000057fe, 0x2800000ff7, 0x4800000ff7, 0x8000000002ffe, 0x40000000002ffe, 0x40000000008ffe, 0x5000000ff7, 0x4000000001ffe, 0x60000000fef, 0x2000000001ffe,
  0x40000000037fe, 0x400000001ffe, 0x4000000004ffe, 0x800040ffe, 0x440000000eff, 0x20000020ffe, 0x800020ffe, 0x400000002ffe, 0x40000000057fe, 0x2000000004ffe,
  0x4004000000dff, 0x400020ffe, 0x4000800000fbf, 0x402000000eff, 0x10000000001ffe, 0x800000001ffe, 0xc0000000fef, 0x200000001ffe, 0x1000040ffe, 0x800000002ffe,
  0x10000000008ffe, 0x400040ffe, 0x10000010ffe, 0x400010ffe, 0x200000002ffe, 0x804000000dff, 0x200000000037fe, 0x200000000097fe, 0x8000000001ffe, 0x1800000ff7
]
private lemma p1_9_3_c1_ok : checkOptSorted (paraEval 11 24) 1276825925452427543398 1345392161773043857166 p1_9_3_c1 = true := by decide +kernel
private def p1_9_3_c2 : List ℕ := [
  0x80000000037fe, 0x3000000ff7, 0xc00000017ef, 0x8000000004ffe, 0x20000000008ffe, 0x80000000057fe, 0x1400000017ef, 0x8800000ff7, 0x9000000ff7, 0x40000000001ffe,
  0x1000000001ffe, 0x6000000ff7, 0x1000000002ffe, 0x40000000010ffe, 0xa000000ff7, 0x200000217fe, 0x1000020ffe, 0x800010ffe, 0x4000000037fe, 0x8000800000fbf,
  0x2000040ffe, 0x8000000037fe, 0x8800000015ff, 0x40000001ffe, 0x20000001ffe, 0x400008ffe, 0x42000000eff, 0x21000000f7f, 0x80000001ffe, 0x84000000dff,
  0x10000001ffe, 0x80000000067fe, 0x10000000037fe, 0x1800000017ef, 0x100000001ffe, 0xc000000ff7, 0x257fe, 0x157fe, 0x24ffe, 0x14ffe,
  0x12ffe, 0x28ffe, 0x22ffe, 0xaffe, 0x44ffe, 0x42ffe, 0x24000000ff7, 0x12000000ff7, 0x204000000ff7, 0x10000400000ffb,
  0x197fe, 0x137fe, 0x237fe, 0x167fe, 0xd7fe, 0xb7fe, 0x18ffe, 0xcffe, 0x30ffe, 0x11ffe,
  0x9ffe, 0x21ffe, 0x6ffe, 0x5ffe, 0x41ffe, 0x22000000ff7, 0x4800000017ef, 0x28000000ff7, 0x44000000ff7, 0x11000000ff7,
  0x48000000ff7, 0x208000000ffb, 0x404000000ff7, 0x4000400000ff7, 0x408000000ff7, 0x208000000ff7, 0x208000000ffe, 0x2000400000ff7, 0x404000000dff, 0x4000400000fdf,
  0x24000000ffb, 0x12000000fef, 0x12000000ffb, 0x208000000bff, 0x480000000fdf, 0x202000000eff, 0x10000800000ff7, 0x404000000ffb, 0x4000400000ffb, 0x10000800000ffb,
  0x202000000f7f, 0x202000000ffb, 0x2000400000ffb, 0x24000000fef, 0x404000000eff, 0x4000400000fbf, 0x204000000dff, 0x204000000ffe, 0x10000400000ffe, 0xe7fe
]
private lemma p1_9_3_c2_ok : checkOptSorted (paraEval 11 24) 1345392162856017538318 1353660984218201096040 p1_9_3_c2 = true := by decide +kernel
private def p1_9_3_c3 : List ℕ := [
  0x77fe, 0x204000000fdf, 0x204000000f7f, 0x10000400000f7f, 0x3ffe, 0x9000000017ef, 0x88000000ff7, 0x28000000ffb, 0x20000800000ffe, 0x48000000bff,
  0x11000000fef, 0x28000000bff, 0x22000000fef, 0x8000400000ffb, 0x8000400000ffe, 0x28000000ffe, 0x22000000ffb, 0x20000800000ff7, 0x20000800000fbf, 0x11000000f7f,
  0x44000000fef, 0x48000000ffe, 0x11000000fbf, 0x44000000ffb, 0x11000000ffb, 0x8000400000fbf, 0x4800000016ff, 0x22000000f7f, 0x4800000017f7, 0x28000000fef,
  0x44000000eff, 0x48000000fef, 0x24000000dff, 0x202000000fdf, 0x10000800000ffe, 0x4000400000ffe, 0x12000000eff, 0x24000000ffe, 0x12000000fbf, 0x404000000fdf,
  0x202000000ffe, 0x2000400000ffe, 0x480000000ffe, 0x208000000fdf, 0x12000000ffe, 0x408000000fdf, 0x208000000f7f, 0x88000000ffe, 0x9000000017fe, 0x9000000017df,
  0x88000000fef, 0x44000000ffe, 0x4800000017fe, 0x22000000ffe, 0x48000000eff, 0x11000000ffe, 0x28000000f7f, 0x400000020ffe, 0x400000004ffe, 0x4000000057df,
  0x8000217fe, 0x800000004ffe, 0x4000000008ffe, 0x40000020ffe, 0x20000010ffe, 0x10020ffe, 0x4000000057fe, 0x400000020eff, 0x400000004fdf, 0x8010ffb,
  0x8020ffb, 0x10010ffb, 0x10010ffe, 0x40000002ffe, 0x8000000057fe, 0x20000002ffe, 0x8000000057df, 0x200000004fdf, 0x200000010ffe, 0x2000000020ffe,
  0x200000004ffe, 0x20000002fef, 0x40000002fef, 0x20000010f7f, 0x40000020eff, 0x8008ffb, 0x80000002ffe, 0x10000002fef, 0x10000008ffe, 0x8020ffe,
  0x8010ffe, 0x4000000008fbf, 0x800000004fdf, 0x8040ffe, 0x8008ffe, 0x10000002ffe, 0x80000002fef, 0x80000000097fe, 0x200000037ef, 0x400000037ef
]
private lemma p1_9_3_c3_ok : checkOptSorted (paraEval 11 24) 1353661473954357996968 1361827857883979550692 p1_9_3_c3 = true := by decide +kernel
private def p1_9_3_c4 : List ℕ := [
  0x8000000008ffe, 0x1000000004ffe, 0x20000000010ffe, 0x8000000067df, 0x10000000057fe, 0x800000037ef, 0x1000001ff7, 0x800001ff7, 0x2000001ff7, 0x100000002ffe,
  0x400001ff7, 0x4000001ff7, 0x8000117f7, 0x200000117fe, 0x8000117fe, 0x1000010ffe, 0x2000020ffe, 0x800008ffe, 0x20010ffe, 0x10008ffb,
  0x10008ffe, 0x1000010f7f, 0x800008fbf, 0x2000020eff, 0x8004ffb, 0x400004ffe, 0x8004ffe, 0x400000037fe, 0x80000000097bf, 0x200000037fe,
  0x8000000067fe, 0x800000037fe, 0x1000001ffe, 0x2000001ffe, 0x10000000057df, 0x800001ffe, 0x4000001ffe, 0x8000000008fbf, 0x1000000004fdf, 0x20000000010f7f,
  0x100000002fef, 0x400001ffe, 0x10000000067fe, 0x10000000067df, 0x1000000037fe, 0x1000000037ef, 0x8000001ffe, 0x8000001ff7, 0x4000000037ef, 0x42000000ff7,
  0x21000000ff7, 0x8800000017ef, 0x8000000037ef, 0x20000001ff7, 0x40000001ff7, 0x84000000ff7, 0x10000001ff7, 0x80000001ff7, 0x2000000001ffb, 0x400000001ffb,
  0x440000000fef, 0x400020ffb, 0x800020ffb, 0x402000000ff7, 0x200000001ffb, 0x400010ffb, 0x4000000001ffb, 0x440000000fdf, 0x40000000037ef, 0x400000001ff7,
  0x800040ffb, 0x4000800000ff7, 0x40000000057df, 0x400000002fef, 0x10000000001ffb, 0x800000001ffb, 0xc0000000dff, 0x200000001ff7, 0x400040ffb, 0x1000040ffb,
  0x60000000f7f, 0x40000000037f7, 0x60000000eff, 0x2000000001ff7, 0x804000000ff7, 0x200000002fef, 0x4004000000ff7, 0x200000020eff, 0x2000000004fdf, 0x20000020eff,
  0xc0000000eff, 0x800000001ff7, 0x10000010f7f, 0x4000000001ff7, 0x800000002fef, 0x4000000004fdf, 0x10000000001ff7, 0x10000000008fbf, 0x2000000002ffb, 0x10000020ffb
]
private lemma p1_9_3_c4_ok : checkOptSorted (paraEval 11 24) 1361841683184513244078 1369126671552862701526 p1_9_3_c4 = true := by decide +kernel
private def p1_9_3_c5 : List ℕ := [
  0x10000000002ffb, 0x4000000002ffb, 0x10000040ffb, 0x20000040ffb, 0xa0000000dff, 0x2000000002fef, 0x10000000004ffb, 0x10000040dff, 0xa0000000f7f, 0x10000020eff,
  0x4000000002fef, 0x10000000002fef, 0x10000000004fdf, 0x20000001ffb, 0x40000001ffb, 0x4000000037f7, 0x800010ffb, 0x1000020ffb, 0x200000217f7, 0x10000001ffb,
  0x21000000fef, 0x42000000fef, 0x400008ffb, 0x8000800000ff7, 0x8000800000bff, 0x80000001ffb, 0x8000000037f7, 0x8800000017df, 0x2000040ffb, 0x1000020eff,
  0x800010f7f, 0x84000000fef, 0x400008fbf, 0x4800000ffb, 0x2800000ffb, 0x5000000ffb, 0x200000000053ff, 0x40000000004bff, 0x40000000008bff, 0x40000000002bff,
  0x20000000004bff, 0x20000000002bff, 0x8000000002bff, 0x400000002ffb, 0x20000020ffb, 0x200000002ffb, 0x10000010ffb, 0x2000000004ffb, 0x200000020ffb, 0x402000000fdf,
  0x4000800000dff, 0x800000002ffb, 0x1000040dff, 0x4000000004ffb, 0x800040dff, 0x40000000057f7, 0x800020eff, 0x10000000008ffb, 0x400040dff, 0x804000000fdf,
  0x400010f7f, 0x4004000000fbf, 0x400020eff, 0x4000800000ffb, 0x402000000ffb, 0x4004000000ffb, 0x400020ff7, 0x2000000004fbf, 0x200000020f7f, 0x804000000ffb,
  0x400010ff7, 0x10000010fbf, 0x200000002fdf, 0x40000000057bf, 0x800020ff7, 0x20000020f7f, 0x400000002fdf, 0x10000000008f7f, 0x400040ff7, 0x4000000004fbf,
  0x800040ff7, 0x800000002fdf, 0x1000040ff7, 0x80000000067df, 0x1800000013ff, 0x10000000037ef, 0xc000000bff, 0x100000001ff7, 0xa0000000ffb, 0x10000000004dff,
  0x10000000002dff, 0xa0000000ffe, 0x10000020fef, 0x10000020fbf, 0x2000000002fbf, 0x4000000002dff, 0x8000000001ffb, 0x20000000001ffb, 0x2000000002eff, 0x10000000004f7f
]
private lemma p1_9_3_c5_ok : checkOptSorted (paraEval 11 24) 1369151683378866480628 1370526140009268535582 p1_9_3_c5 = true := by decide +kernel
private def p1_9_3_c6 : List ℕ := [
  0xc00000015ff, 0x80000000037ef, 0x10000040fef, 0x200000000037f7, 0x200000000037ef, 0x1400000013ff, 0x9000000ffb, 0x80000000057df, 0x8800000ffb, 0x200000000097bf,
  0x200000000093ff, 0x1000000001ffb, 0x40000000001ffb, 0x6000000dff, 0x80000000037f7, 0xc00000016ff, 0x1800000fbf, 0x3000000eff, 0x3000000f7f, 0x4000000002fbf,
  0x10000000002f7f, 0x1800000f7f, 0x20000040fef, 0x10000040fbf, 0xa000000bff, 0xa000000ffb, 0x9000000bff, 0x1400000017f7, 0x8800000bff, 0x80000000053ff,
  0x6000000eff, 0x1000000001ff7, 0x8000000001ff7, 0x20000000001ff7, 0x1000000002fef, 0x40000000010bff, 0x8000000004fdf, 0x20000000008fbf, 0x8000000004bff, 0x3000000ffb,
  0x1800000ffb, 0x200000000033ff, 0x40000000001ff7, 0x40000000010f7f, 0x1000000002bff, 0x6000000ffb, 0xc00000017f7, 0x80000000033ff, 0x40000000001bff, 0x20000000001bff,
  0x8000000001bff, 0x1000000001bff, 0x20000000002ffb, 0x200000000057df, 0x8000000002ffb, 0x40000000002ffb, 0x20000000004ffb, 0x40000000004ffb, 0x5000000dff, 0x200000000057f7,
  0x2800000fbf, 0x2800000eff, 0x4800000dff, 0x40000000008ffb, 0x5000000f7f, 0x8000000002fef, 0x4800000fbf, 0x20000000002fef, 0x20000000004fdf, 0x40000000002fef,
  0x40000000008fbf, 0x40000000004fdf, 0x8000800000ffb, 0x8000800000ffe, 0x200000217ef, 0x400008ff7, 0x400008fdf, 0x800010ff7, 0x1000020ff7, 0x800010fbf,
  0x42000000ffb, 0x21000000ffb, 0x1000020f7f, 0x4000000037df, 0x84000000ffb, 0x2000040ff7, 0x10000001fef, 0x8800000017f7, 0x8000000037df, 0x20000001fef,
  0x40000001fef, 0x80000001fef, 0x4004000000ffe, 0x4000800000ffe, 0x804000000ffe, 0x40000000055ff, 0x402000000ffe, 0x10000000008dff, 0x4000000004dff, 0x10000010fef
]
private lemma p1_9_3_c6_ok : checkOptSorted (paraEval 11 24) 1370526451998939497998 1371261872271099173198 p1_9_3_c6 = true := by decide +kernel
private def p1_9_3_c7 : List ℕ := [
  0x400010fdf, 0x60000000ffb, 0x2000000004eff, 0x20000020fef, 0x200000020fdf, 0x800020fbf, 0x400020fdf, 0x440000000ffb, 0x800000002dff, 0xc0000000ffb,
  0x200000002f7f, 0x40000000035ff, 0x400000002eff, 0x440000000ffe, 0x10000000001dff, 0x1000040f7f, 0x400040fdf, 0xc0000000ffe, 0x4000000001dff, 0x800040fbf,
  0x200000001fdf, 0x40000000037bf, 0x60000000ffe, 0x2000000001eff, 0x400000001fdf, 0x2000000001fbf, 0x100000001ffb, 0x10000000037f7, 0x80000000067ef, 0x1800000015ff,
  0x800000001dff, 0x200000001f7f, 0x400000001eff, 0xc000000dff, 0x800000001fdf, 0x10000000001f7f, 0x4000000001fbf, 0xc000000ffb, 0x1800000017f7, 0x80000000063ff,
  0x10000000033ff, 0x100000001bff, 0x1000000002ffb, 0x8000000004ffb, 0x20000000008ffb, 0x80000000057f7, 0x1400000016ff, 0x200000000097f7, 0x40000000010ffb, 0xa000000eff,
  0x8800000fbf, 0x9000000f7f, 0x9000000ffe, 0x8800000ffe, 0x2000000000977f, 0xa000000ffe, 0x1400000017fe, 0x80000000057bf, 0x40000000010eff, 0x20000000008f7f,
  0x8000000004fbf, 0x1000000002fdf, 0x84000000ffe, 0x8800000017fe, 0x8000000035ff, 0x42000000ffe, 0x21000000ffe, 0x4000000036ff, 0x4800000ffe, 0x80000001dff,
  0x10000001fbf, 0x40000001eff, 0x20000001f7f, 0x5000000ffe, 0x2800000ffe, 0x40000000008eff, 0x20000000004f7f, 0x8000000002fbf, 0x20000000002f7f, 0xc000000ffe,
  0x1800000017fe, 0x80000000067bf, 0x10000000037df, 0x100000001fef, 0x6000000ffe, 0xc00000017fe, 0x3000000ffe, 0x80000000037bf, 0x1800000ffe, 0x2000000000377f,
  0x1000000001fdf, 0x40000000001eff, 0x8000000001fbf, 0x10000117fe, 0x8000097f7, 0x100001177f, 0x8000097fe, 0x20008ffb, 0x20008ffe, 0x10004ffb
]
private lemma p1_9_3_c7_ok : checkOptSorted (paraEval 11 24) 1371262459602326395022 1379689583110459260566 p1_9_3_c7 = true := by decide +kernel
private def p1_9_3_c8 : List ℕ := [
  0x10004ffe, 0x8002ffb, 0x20008fbf, 0x10004fdf, 0x8002ffe, 0x1000001ffb, 0x2000001ffb, 0x800001ffb, 0x400000037f7, 0x200000037f7,
  0x80000000093ff, 0x4000001ffb, 0x400001ffb, 0x800000037f7, 0x8000000067ef, 0x20000000010bff, 0x8000000008bff, 0x10000000053ff, 0x1000000004bff, 0x100000002bff,
  0x1000010ffb, 0x800008ffb, 0x2000020ffb, 0x200000117f7, 0x8000117bf, 0x80001177f, 0x400004ffb, 0x800008ff7, 0x1000010ff7, 0x2000020ff7,
  0x8004fef, 0x10008fdf, 0x20010fbf, 0x10008fbf, 0x8004fdf, 0x40000002ffb, 0x20000002ffb, 0x20000010ffb, 0x40000020ffb, 0x4000000057f7,
  0x400000004ffb, 0x400000020ffb, 0x8000217bf, 0x80000002ffb, 0x10000002ffb, 0x10000008ffb, 0x8000000057f7, 0x800000004ffb, 0x4000000008dff, 0x200000004ffb,
  0x200000010ffb, 0x8000000055ff, 0x4000000008ffb, 0x800000004dff, 0x200000004f7f, 0x2000000020ffb, 0x20000010fef, 0x40000020fef, 0x4000000056ff, 0x400000004eff,
  0x400000020fdf, 0x80000002dff, 0x10000002fbf, 0x20000002f7f, 0x8008fef, 0x8010fef, 0x8020fef, 0x10010fdf, 0x10010f7f, 0x10020fdf,
  0x8040fef, 0x8008fbf, 0x8020eff, 0x8010f7f, 0x8000001ffb, 0x1000000037f7, 0x10000000067ef, 0x10000000063ff, 0x1000000033ff, 0x8000001bff,
  0x100000002ffb, 0x1000000004ffb, 0x8000000008ffb, 0x20000000010ffb, 0x80000000097f7, 0x2000000377f, 0x400001fdf, 0x800001fbf, 0x1000001f7f, 0xe7df,
  0x77ef, 0x3ff7, 0x11ffb, 0x9ffb, 0x21ffb, 0x167df, 0xb7ef, 0x137f7, 0x237f7, 0x137ef
]
private lemma p1_9_3_c8_ok : checkOptSorted (paraEval 11 24) 1379690402922101798486 1405710369699318894764 p1_9_3_c8 = true := by decide +kernel
private def p1_9_3_c9 : List ℕ := [
  0x1977f, 0x237ef, 0x5ffb, 0xb7f7, 0x167ef, 0xd7bf, 0x41ffb, 0x5ff7, 0x6fef, 0x9ff7,
  0x11ff7, 0x30eff, 0xcfdf, 0x18f7f, 0x18fbf, 0xcfbf, 0x21ff7, 0x30f7f, 0x6fdf, 0x41ff7,
  0x12ffb, 0x22ffb, 0x24ffb, 0x157df, 0x257f7, 0x257df, 0xaffb, 0x14ffb, 0x28ffb, 0x157f7,
  0x1577f, 0x256ff, 0x42ffb, 0x44ffb, 0x44dff, 0xafef, 0x28eff, 0x12fef, 0x14f7f, 0x22fef,
  0x24eff, 0x24fdf, 0x42dff, 0xafbf, 0x22eff, 0x12f7f, 0x42fef, 0x44fdf, 0x3ffb, 0x77f7,
  0xe7ef, 0xe7bf, 0x77df, 0x3fef, 0x6ffb, 0xcffb, 0x18ffb, 0x30ffb, 0xd7f7, 0x1677f,
  0xb7bf, 0x197f7, 0x236ff, 0x1377f, 0x41dff, 0x5fdf, 0x21eff, 0x9fbf, 0x11f7f, 0x400000000fff,
  0x200000000fff, 0x20000000fff, 0x10000000fff, 0x400000017ff, 0x200000017ff, 0x8000000027ff, 0x800000017ff, 0x1000000fff, 0x2000000fff, 0x800000fff,
  0x4000000fff, 0x400000fff, 0x10000000027ff, 0x1000000017ff, 0x8000000fff, 0x127ff, 0x117ff, 0x97ff, 0x217ff, 0xa7ff,
  0x57ff, 0x8fff, 0x10fff, 0x4fff, 0x20fff, 0x2fff, 0x40fff, 0xc7ff, 0x67ff, 0x37ff
]
private lemma p1_9_3_c9_ok : checkOptSorted (paraEval 11 24) 1405710593882927044364 1536145893804273604572 p1_9_3_c9 = true := by decide +kernel
private def p1_9_3_c10 : List ℕ := [0x1fff]
private lemma p1_9_3_c10_ok : checkOptSorted (paraEval 11 24) 1536193469921589766236 1536193469921589766236 p1_9_3_c10 = true := by decide +kernel
private lemma p1_9_3 : HasGraphInjection (Fin 1001) 12 (fun e => e = 24) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_3_c0, 1221408699273238325968, 1276207677459098354938), (p1_9_3_c1, 1276825925452427543398, 1345392161773043857166), (p1_9_3_c2, 1345392162856017538318, 1353660984218201096040), (p1_9_3_c3, 1353661473954357996968, 1361827857883979550692), (p1_9_3_c4, 1361841683184513244078, 1369126671552862701526), (p1_9_3_c5, 1369151683378866480628, 1370526140009268535582), (p1_9_3_c6, 1370526451998939497998, 1371261872271099173198), (p1_9_3_c7, 1371262459602326395022, 1379689583110459260566), (p1_9_3_c8, 1379690402922101798486, 1405710369699318894764), (p1_9_3_c9, 1405710593882927044364, 1536145893804273604572), (p1_9_3_c10, 1536193469921589766236, 1536193469921589766236)] (paraGraph 11) (paraEval 11 24) (by decide) (by decide) (paraEval_sound 11 24 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c2_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c3_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c4_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c5_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c6_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c7_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c8_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c9_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_3_c10_ok
  · cases hc

private def p1_9_4_c0 : List ℕ := [
  0x10000000005ffe, 0x200000021ffe, 0x2000000005ffe, 0x10000000009ffe, 0x4000000005ffe, 0x10000021ffe, 0x2000000003ffe, 0x10000000003ffe, 0x4000000003ffe, 0x40000000009ffe,
  0x20000000005ffe, 0x40000000005ffe, 0x20000021ffe, 0x10000011ffe, 0x400000003ffe, 0x200000003ffe, 0x800000003ffe, 0x20000000009ffe, 0x40000000011ffe, 0x8000000005ffe,
  0x20000000003ffe, 0x40000000003ffe, 0x8000000003ffe, 0x1000000003ffe, 0x400000021ffe, 0x4000000009ffe, 0x2000000009ffe, 0x2000000021ffe, 0x400000005ffe, 0x200000011ffe,
  0x10000000011ffe, 0x800000005ffe, 0x200000005ffe, 0x20000011ffe, 0x40000021ffe, 0x10000009ffe, 0x800021ffe, 0x800041ffe, 0x400021ffe, 0x1000041ffe,
  0x400011ffe, 0x400041ffe, 0x8000000009ffe, 0x20000000011ffe, 0x1000000005ffe, 0x40000000021ffe, 0x1000021ffe, 0x800011ffe, 0x2000041ffe, 0x40000003ffe,
  0x20000003ffe, 0x400009ffe, 0x80000003ffe, 0x10000003ffe, 0x100000003ffe, 0x29ffe, 0x25ffe, 0x15ffe, 0x49ffe, 0x51ffe,
  0x45ffe, 0x19ffe, 0x31ffe, 0xdffe, 0x13ffe, 0x23ffe, 0xbffe, 0x61ffe, 0x43ffe, 0x7ffe,
  0x1000011ffe, 0x2000021ffe, 0x800009ffe, 0x400005ffe, 0x400021ff7, 0x800021ff7, 0x400011ff7, 0x800041ff7, 0x400041ff7, 0x1000041ff7,
  0x2000000021eff, 0x2000000009fbf, 0x400000005fdf, 0x400000021eff, 0x200000005fdf, 0x200000011f7f, 0x4000000009fbf, 0x10000000011f7f, 0x800000005fdf, 0x800011ff7,
  0x1000021ff7, 0x400009ff7, 0x2000041ff7, 0x20000003fef, 0x40000003fef, 0x10000003fef, 0x80000003fef, 0x20000011f7f, 0x40000021eff, 0x10000009fbf
]
private lemma p1_9_4_c0_ok : checkOptSorted (paraEval 11 25) 1445991538225012964422 1494323292779537430170 p1_9_4_c0 = true := by decide +kernel
private def p1_9_4_c1 : List ℕ := [
  0x8000000009fbf, 0x40000000021eff, 0x1000000005fdf, 0x100000003fef, 0x2000000003ff7, 0x10000021ff7, 0x10000000003ff7, 0x4000000003ff7, 0x10000000005ffb, 0x10000000005ff7,
  0x400000003ff7, 0x20000021ff7, 0x200000003ff7, 0x10000011ff7, 0x800000003ff7, 0x400000003fef, 0x200000003fef, 0x800000003fef, 0x10000021ffb, 0x200000021ffb,
  0x2000000005ffb, 0x10000000009ffb, 0x4000000005ffb, 0x2000000003ffb, 0x2000000005ff7, 0x200000021ff7, 0x10000000003ffb, 0x4000000003ffb, 0x4000000005ff7, 0x2000000003fef,
  0x10000000009ff7, 0x2000000005fdf, 0x200000021eff, 0x4000000003fef, 0x4000000005fdf, 0x10000000003fef, 0x10000000009fbf, 0x10000000005fdf, 0x20000021ffb, 0x10000011ffb,
  0x400000003ffb, 0x200000003ffb, 0x800000003ffb, 0x20000021eff, 0x10000011f7f, 0x10000021eff, 0x20000000003ff7, 0x8000000003ff7, 0x40000000003ff7, 0x40000000009ffb,
  0x20000000005ffb, 0x40000000005ffb, 0x20000000005ff7, 0x40000000005ff7, 0x40000000009ff7, 0x40000000009bff, 0x40000000005bff, 0x20000000005bff, 0x1000000003ff7, 0x1000000003fef,
  0x20000000009ffb, 0x40000000011ffb, 0x8000000005ffb, 0x20000000003ffb, 0x40000000003ffb, 0x8000000003ffb, 0x8000000005ff7, 0x20000000009ff7, 0x40000000011ff7, 0x8000000003fef,
  0x20000000003fef, 0x8000000005fdf, 0x40000000011bff, 0x20000000009fbf, 0x20000000009bff, 0x40000000003fef, 0x40000000011f7f, 0x8000000005bff, 0x10000021fef, 0x200000021f7f,
  0x2000000005fbf, 0x40000000003bff, 0x20000000003bff, 0x8000000003bff, 0x10000000009f7f, 0x4000000005fbf, 0x20000000005fdf, 0x40000000005fdf, 0x40000000009fbf, 0x10000000005dff,
  0x10000000005f7f, 0x1000000003ffb, 0x10000011fef, 0x20000021fef, 0x10000011fbf, 0x20000021f7f, 0x1000000003bff, 0x200000003fdf, 0x400000003fdf, 0x800000003fdf
]
private lemma p1_9_4_c1_ok : checkOptSorted (paraEval 11 25) 1496320005234842941442 1503908229760544684192 p1_9_4_c1 = true := by decide +kernel
private def p1_9_4_c2 : List ℕ := [
  0x10000000009dff, 0x200000021fdf, 0x4000000005dff, 0x10000021fbf, 0x2000000005eff, 0x10000000003dff, 0x2000000003fbf, 0x4000000003dff, 0x2000000003eff, 0x4000000003fbf,
  0x10000000003f7f, 0x800000003dff, 0x200000003f7f, 0x400000003eff, 0x40000000011eff, 0x20000000009f7f, 0x8000000005fbf, 0x40000000009eff, 0x20000000005f7f, 0x1000000003fdf,
  0x8000000003fbf, 0x40000000003eff, 0x20000000003f7f, 0x1000011ff7, 0x800009ff7, 0x2000021ff7, 0x400005ff7, 0x1000011f7f, 0x800009fbf, 0x2000021eff,
  0x400005fdf, 0x20000003ff7, 0x40000003ff7, 0x10000003ff7, 0x80000003ff7, 0x800021ffb, 0x400021ffb, 0x400011ffb, 0x800041ffb, 0x1000041ffb,
  0x400041ffb, 0x20000011ff7, 0x40000021ff7, 0x10000009ff7, 0x400000021ffb, 0x2000000009ffb, 0x2000000021ffb, 0x400000005ffb, 0x200000011ffb, 0x4000000009ffb,
  0x400000005ff7, 0x200000005ffb, 0x400000021ff7, 0x10000000011ffb, 0x800000005ffb, 0x200000005ff7, 0x200000011ff7, 0x2000000009ff7, 0x2000000021ff7, 0x800000005ff7,
  0x4000000009ff7, 0x10000000011ff7, 0x800011ffb, 0x1000021ffb, 0x400009ffb, 0x2000041ffb, 0x20000011ffb, 0x40000021ffb, 0x10000009ffb, 0x40000000021bff,
  0x20000000011bff, 0x8000000009bff, 0x1000000005bff, 0x20000003ffb, 0x40000003ffb, 0x10000003ffb, 0x80000003ffb, 0x1000021eff, 0x800011f7f, 0x400009fbf,
  0x1000041dff, 0x800041dff, 0x800021eff, 0x400041dff, 0x400011f7f, 0x400021eff, 0x10000009fef, 0x100000003ff7, 0x20000011fef, 0x40000021fef,
  0x10000000011dff, 0x4000000009dff, 0x200000011fdf, 0x2000000009eff, 0x2000000021fbf, 0x400000021fdf, 0x800000005dff, 0x200000005f7f, 0x400000005eff, 0x8000000009ffb
]
private lemma p1_9_4_c2_ok : checkOptSorted (paraEval 11 25) 1504006123937713523006 1522045884504479837914 p1_9_4_c2 = true := by decide +kernel
private def p1_9_4_c3 : List ℕ := [
  0x20000000011ffb, 0x1000000005ffb, 0x40000000021ffb, 0x1000000005ff7, 0x8000000009ff7, 0x20000000011ff7, 0x40000000021ff7, 0x400009fdf, 0x800011fbf, 0x1000021f7f,
  0x2000041eff, 0x100000003bff, 0x400011fdf, 0x400021fdf, 0x800021fbf, 0x400041fdf, 0x1000041f7f, 0x800041fbf, 0x80000003dff, 0x10000003fbf,
  0x40000003eff, 0x20000003f7f, 0x100000003ffb, 0x1000011ffb, 0x800009ffb, 0x2000021ffb, 0x400005ffb, 0x13ff7, 0x23ff7, 0xbff7,
  0x25ffb, 0x29ffb, 0x15ffb, 0x43ff7, 0x49ffb, 0x25ff7, 0x45ffb, 0x51ffb, 0x15ff7, 0x29ff7,
  0x45ff7, 0x49ff7, 0x51ff7, 0x7ff7, 0x7fef, 0x13ffb, 0x23ffb, 0x19ffb, 0x31ffb, 0xbffb,
  0xdffb, 0x43ffb, 0x61ffb, 0xbfef, 0xdff7, 0x13fef, 0xdfdf, 0x19ff7, 0x23fef, 0x31ff7,
  0x31eff, 0x19fbf, 0x19f7f, 0x31f7f, 0xdfbf, 0x43fef, 0x61ff7, 0x51dff, 0x49dff, 0x15fdf,
  0x29eff, 0x25fdf, 0x29fbf, 0x45dff, 0x15f7f, 0x25eff, 0x45fdf, 0x51f7f, 0x49fbf, 0x7ffb,
  0x7fdf, 0x43dff, 0xbfbf, 0x23eff, 0x13f7f, 0x10000400000fff, 0x10000800000fff, 0x202000000fff, 0x404000000fff, 0x4000400000fff,
  0x480000000fff, 0x2000400000fff, 0x208000000fff, 0x408000000fff, 0x24000000fff, 0x12000000fff, 0x20000800000fff, 0x8000400000fff, 0x22000000fff, 0x4800000017ff
]
private lemma p1_9_4_c3_ok : checkOptSorted (paraEval 11 25) 1522045891659822698202 1618247504128625254598 p1_9_4_c3 = true := by decide +kernel
private def p1_9_4_c4 : List ℕ := [
  0x28000000fff, 0x44000000fff, 0x11000000fff, 0x48000000fff, 0x9000000017ff, 0x88000000fff, 0xa0000000fff, 0x10000020fff, 0x2000000002fff, 0x10000000004fff,
  0x10000000002fff, 0x4000000002fff, 0x10000040fff, 0x20000040fff, 0x4000800000fff, 0x402000000fff, 0x4004000000fff, 0x40000000057ff, 0x2000000004fff, 0x200000020fff,
  0x20000020fff, 0x400020fff, 0x800020fff, 0x400000002fff, 0x440000000fff, 0x804000000fff, 0x10000010fff, 0x400010fff, 0x200000002fff, 0x4000000004fff,
  0x800040fff, 0x60000000fff, 0x40000000037ff, 0x2000000001fff, 0x400000001fff, 0x10000000008fff, 0x800000002fff, 0x400040fff, 0x1000040fff, 0xc0000000fff,
  0x200000001fff, 0x4000000001fff, 0x10000000001fff, 0x800000001fff, 0x200000217ff, 0x8000800000fff, 0x800010fff, 0x1000020fff, 0x4000000037ff, 0x400008fff,
  0x42000000fff, 0x21000000fff, 0x2000040fff, 0x8800000017ff, 0x8000000037ff, 0x20000001fff, 0x40000001fff, 0x84000000fff, 0x10000001fff, 0x80000001fff,
  0x4800000fff, 0x200000000057ff, 0x2800000fff, 0x5000000fff, 0x20000000004fff, 0x40000000004fff, 0x20000000002fff, 0x40000000008fff, 0x8000000002fff, 0x40000000002fff,
  0x200000000097ff, 0x9000000fff, 0x1400000017ff, 0x8800000fff, 0x80000000057ff, 0x200000000037ff, 0xa000000fff, 0x20000000008fff, 0x8000000004fff, 0x3000000fff,
  0xc00000017ff, 0x1800000fff, 0x80000000037ff, 0x40000000010fff, 0x1000000002fff, 0x6000000fff, 0x8000000001fff, 0x40000000001fff, 0x1000000001fff, 0x80000000067ff,
  0x1800000017ff, 0x10000000037ff, 0xc000000fff, 0x100000001fff, 0x8000217ff, 0x400000004fff, 0x400000020fff, 0x20000010fff, 0x40000020fff, 0x200000010fff
]
private lemma p1_9_4_c4_ok : checkOptSorted (paraEval 11 25) 1618247755698204014966 1653537689329862233658 p1_9_4_c4 = true := by decide +kernel
private def p1_9_4_c5 : List ℕ := [
  0x200000004fff, 0x800000004fff, 0x20000002fff, 0x2000000020fff, 0x10020fff, 0x10000008fff, 0x10010fff, 0x10000002fff, 0x8010fff, 0x8020fff,
  0x8008fff, 0x8040fff, 0x200000117ff, 0x8000117ff, 0x1000010fff, 0x800008fff, 0x2000020fff, 0x400004fff, 0x20010fff, 0x10008fff,
  0x8004fff, 0x80000000097ff, 0x400000037ff, 0x200000037ff, 0x8000000067ff, 0x8000000008fff, 0x10000000057ff, 0x800000037ff, 0x1000000004fff, 0x20000000010fff,
  0x1000001fff, 0x2000001fff, 0x800001fff, 0x100000002fff, 0x4000001fff, 0x400001fff, 0x10000000067ff, 0x1000000037ff, 0x8000001fff, 0x257ff,
  0x157ff, 0x24fff, 0x14fff, 0x12fff, 0x28fff, 0x22fff, 0x10000117ff, 0x8000097ff, 0xafff, 0x44fff,
  0x42fff, 0x20008fff, 0x10004fff, 0x8002fff, 0x197ff, 0x137ff, 0x237ff, 0x167ff, 0xd7ff, 0xb7ff,
  0x18fff, 0xcfff, 0x30fff, 0x11fff, 0x9fff, 0x21fff, 0x6fff, 0x5fff, 0x41fff, 0xe7ff,
  0x77ff, 0x3fff
]
private lemma p1_9_4_c5_ok : checkOptSorted (paraEval 11 25) 1653538014559420074842 1675999817847706800000 p1_9_4_c5 = true := by decide +kernel
private lemma p1_9_4 : HasGraphInjection (Fin 572) 12 (fun e => e = 25) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_4_c0, 1445991538225012964422, 1494323292779537430170), (p1_9_4_c1, 1496320005234842941442, 1503908229760544684192), (p1_9_4_c2, 1504006123937713523006, 1522045884504479837914), (p1_9_4_c3, 1522045891659822698202, 1618247504128625254598), (p1_9_4_c4, 1618247755698204014966, 1653537689329862233658), (p1_9_4_c5, 1653538014559420074842, 1675999817847706800000)] (paraGraph 11) (paraEval 11 25) (by decide) (by decide) (paraEval_sound 11 25 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_4_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_4_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_4_c2_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_4_c3_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_4_c4_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_4_c5_ok
  · cases hc

private def p1_9_5_c0 : List ℕ := [
  0x2800000001fff, 0x10010000001fff, 0x2080000001fff, 0x280000001fff, 0x240000001fff, 0x480000001fff, 0x40200000001fff, 0x11000000001fff, 0x40010000001fff, 0x2100000001fff,
  0x18000000001fff, 0x5000000001fff, 0x20010000001fff, 0x40020000001fff, 0x300000001fff, 0x500000001fff, 0x10100000001fff, 0x4100000001fff, 0x900000001fff, 0x10200000001fff,
  0xa00000001fff, 0x10800000001fff, 0x2400000001fff, 0x2040000001fff, 0x600000001fff, 0x10020000001fff, 0x2010000001fff, 0x4010000001fff, 0x4800000001fff, 0x4080000001fff,
  0x14000000001fff, 0x10080000001fff, 0x440000001fff, 0x220000001fff, 0x880000001fff, 0x20200000001fff, 0xa000000001fff, 0x1400000001fff, 0x40400000001fff, 0x1200000001fff,
  0x42000000001fff, 0xa0000001fff, 0x50000001fff, 0x90000001fff, 0x204000001fff, 0x10000400001fff, 0x20020000001fff, 0x60000001fff, 0xc000000001fff, 0x8010000001fff,
  0x40040000001fff, 0xc0000001fff, 0x1800000001fff, 0x30000001fff, 0x10000800001fff, 0x202000001fff, 0x2004000001fff, 0x2000400001fff, 0x404000001fff, 0x4000400001fff,
  0x120000001fff, 0x140000001fff, 0x110000001fff, 0x21000000001fff, 0x48000000001fff, 0x41000000001fff, 0x40000800001fff, 0x12000001fff, 0x20000400001fff, 0x40000400001fff,
  0x24000001fff, 0x14000001fff, 0x2008000001fff, 0x208000001fff, 0x408000001fff, 0x180000001fff, 0x28000000001fff, 0x9000000001fff, 0x20100000001fff, 0x20000800001fff,
  0x8100000001fff, 0x60000000001fff, 0x40001000001fff, 0x22000001fff, 0x40100000001fff, 0x11000001fff, 0x8000400001fff, 0x44000001fff, 0x4008000001fff, 0x10008000001fff,
  0x808000001fff, 0x1100000001fff, 0x28000001fff, 0x18000001fff, 0x48000001fff, 0x88000001fff, 0x2002000001fff, 0x2000800001fff, 0x4000800001fff, 0x402000001fff
]
private lemma p1_9_5_c0_ok : checkOptSorted (paraEval 11 26) 1735526103550719800356 1773840694381203748298 p1_9_5_c0 = true := by decide +kernel
private def p1_9_5_c1 : List ℕ := [
  0x10001000001fff, 0x201000001fff, 0x4004000001fff, 0x400400001fff, 0x10004000001fff, 0x804000001fff, 0x200400001fff, 0x800400001fff, 0x1000000000afff, 0x200000042fff,
  0x2000000042fff, 0x10000000006fff, 0x10000000005fff, 0x200000041fff, 0x200000022fff, 0x400000042fff, 0x200000021fff, 0x2000000005fff, 0x2000000006fff, 0x10000021fff,
  0x10000000009fff, 0x4000000005fff, 0x2000000041fff, 0x400000041fff, 0x4000000006fff, 0x10000041fff, 0x20000041fff, 0x2000000003fff, 0x10000000003fff, 0x4000000003fff,
  0x400008002fff, 0x200008002fff, 0x800008002fff, 0x20001000001fff, 0x8000800001fff, 0x40002000001fff, 0x21000001fff, 0x42000001fff, 0x20000021fff, 0x10000011fff,
  0x10800001fff, 0x1000400001fff, 0x40000041fff, 0x84000001fff, 0x400000003fff, 0x200000003fff, 0x800000003fff, 0x4000000000afff, 0x40000000012fff, 0x2000000000afff,
  0x40000000009fff, 0x40000000006fff, 0x20000000006fff, 0x20000000005fff, 0x40000000005fff, 0x20000000009fff, 0x40000000011fff, 0x8000000005fff, 0x8008000001fff, 0x8000000006fff,
  0x40008000001fff, 0x1008000001fff, 0x20000000003fff, 0x40000000003fff, 0x8000000003fff, 0x1000000003fff, 0x108000001fff, 0x2000000022fff, 0x10000022fff, 0x200000000afff,
  0x10000000012fff, 0x400000000afff, 0x20000042fff, 0x10000042fff, 0x4000000042fff, 0x10000000042fff, 0x400000022fff, 0x20000022fff, 0x400000021fff, 0x200000012fff,
  0x2000000009fff, 0x2000000021fff, 0x400000005fff, 0x10000012fff, 0x200000011fff, 0x4000000009fff, 0x40000042fff, 0x200000005fff, 0x10000000011fff, 0x800000005fff,
  0x800000042fff, 0x4000000041fff, 0x800000041fff, 0x10000000041fff, 0x20000011fff, 0x40000021fff, 0x10000009fff, 0x400000006fff, 0x800021fff, 0x80000041fff
]
private lemma p1_9_5_c1_ok : checkOptSorted (paraEval 11 26) 1773886022744563266698 1795933742834579087884 p1_9_5_c1 = true := by decide +kernel
private def p1_9_5_c2 : List ℕ := [
  0x400021fff, 0x200000006fff, 0x400011fff, 0x800041fff, 0x800000006fff, 0x1000041fff, 0x400041fff, 0x800011fff, 0x1000021fff, 0x400009fff,
  0x2000041fff, 0x20000003fff, 0x40000003fff, 0x10000003fff, 0x80000003fff, 0x2800001fff, 0x4800001fff, 0x20000000012fff, 0x5000001fff, 0x2400001fff,
  0x800000000afff, 0x1400001fff, 0x4400001fff, 0x3000001fff, 0x1800001fff, 0x8000000009fff, 0x20000000011fff, 0x6000001fff, 0x1000000005fff, 0x40000000021fff,
  0x9000001fff, 0x8800001fff, 0xa000001fff, 0x1000000006fff, 0x8400001fff, 0xc000001fff, 0x100000003fff, 0x20000012fff, 0x40000022fff, 0x1000000afff,
  0x8012fff, 0x8022fff, 0x80000042fff, 0x800afff, 0x8042fff, 0x1000011fff, 0x800009fff, 0x2000021fff, 0x400005fff, 0x4000041fff,
  0x8006fff, 0x2afff, 0x4afff, 0x52fff, 0x32fff, 0x26fff, 0x29fff, 0x25fff, 0x1afff, 0x16fff,
  0x15fff, 0x49fff, 0x46fff, 0x51fff, 0x45fff, 0x19fff, 0x31fff, 0xdfff, 0x13fff, 0x23fff,
  0xefff, 0xbfff, 0x61fff, 0x43fff, 0x7fff
]
private lemma p1_9_5_c2_ok : checkOptSorted (paraEval 11 26) 1795938380677146975400 1842445418788134286300 p1_9_5_c2 = true := by decide +kernel
private lemma p1_9_5 : HasGraphInjection (Fin 275) 12 (fun e => e = 26) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_5_c0, 1735526103550719800356, 1773840694381203748298), (p1_9_5_c1, 1773886022744563266698, 1795933742834579087884), (p1_9_5_c2, 1795938380677146975400, 1842445418788134286300)] (paraGraph 11) (paraEval 11 26) (by decide) (by decide) (paraEval_sound 11 26 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_5_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_5_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_5_c2_ok
  · cases hc

private def p1_9_6_c0 : List ℕ := [
  0x2800000003fff, 0x40200000003fff, 0x3000000003fff, 0x11000000003fff, 0x5000000003fff, 0x10200000003fff, 0x10800000003fff, 0x2400000003fff, 0x4800000003fff, 0xa00000003fff,
  0x600000003fff, 0xc00000003fff, 0x20200000003fff, 0x40400000003fff, 0x10010000003fff, 0x2080000003fff, 0x1400000003fff, 0x1200000003fff, 0x280000003fff, 0x1800000003fff,
  0x240000003fff, 0x480000003fff, 0x40010000003fff, 0x2100000003fff, 0x21000000003fff, 0x41000000003fff, 0x40020000003fff, 0x20010000003fff, 0x10100000003fff, 0x4100000003fff,
  0x9000000003fff, 0x300000003fff, 0x500000003fff, 0x900000003fff, 0x2040000003fff, 0x10020000003fff, 0x2010000003fff, 0x4010000003fff, 0x10080000003fff, 0x4080000003fff,
  0x440000003fff, 0x220000003fff, 0x880000003fff, 0x20020000003fff, 0x40040000003fff, 0x8010000003fff, 0x20100000003fff, 0x40100000003fff, 0x8100000003fff, 0x1100000003fff,
  0xa0000003fff, 0x50000003fff, 0x90000003fff, 0x60000003fff, 0xc0000003fff, 0x30000003fff, 0x1000000000bfff, 0x2000000043fff, 0x200000043fff, 0x10000000007fff,
  0x200000023fff, 0x400000043fff, 0x2000000007fff, 0x4000000007fff, 0x120000003fff, 0x140000003fff, 0x110000003fff, 0x180000003fff, 0x4000000000bfff, 0x40000000013fff,
  0x2000000000bfff, 0x40000000007fff, 0x20000000007fff, 0x8000000007fff, 0x2000000023fff, 0x200000000bfff, 0x10000000013fff, 0x400000000bfff, 0x4000000043fff, 0x10000000043fff,
  0x400000023fff, 0x200000013fff, 0x10000023fff, 0x800000043fff, 0x20000043fff, 0x10000043fff, 0x20000023fff, 0x10000013fff, 0x400000007fff, 0x40000043fff,
  0x200000007fff, 0x800000007fff, 0x20000000013fff, 0x800000000bfff, 0x40000000023fff, 0x1000000007fff, 0x20000013fff, 0x40000023fff, 0x1000000bfff, 0x80000043fff
]
private lemma p1_9_6_c0_ok : checkOptSorted (paraEval 11 27) 1876655493599203309936 1988698214950917296908 p1_9_6_c0 = true := by decide +kernel
private def p1_9_6_c1 : List ℕ := [0x2bfff, 0x53fff, 0x4bfff, 0x33fff, 0x1bfff, 0x27fff, 0x17fff, 0x63fff, 0x47fff, 0xffff]
private lemma p1_9_6_c1_ok : checkOptSorted (paraEval 11 27) 2038744421219672506302 2041122031411113198246 p1_9_6_c1 = true := by decide +kernel
private lemma p1_9_6 : HasGraphInjection (Fin 110) 12 (fun e => e = 27) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_6_c0, 1876655493599203309936, 1988698214950917296908), (p1_9_6_c1, 2038744421219672506302, 2041122031411113198246)] (paraGraph 11) (paraEval 11 27) (by decide) (by decide) (paraEval_sound 11 27 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_6_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_6_c1_ok
  · cases hc

private def p1_9_7_c0 : List ℕ := [
  0x40200000007fff, 0x10200000007fff, 0x2400000007fff, 0x20200000007fff, 0xa00000007fff, 0x600000007fff, 0xc00000007fff, 0x1400000007fff, 0x1200000007fff, 0x2000000047fff,
  0x1000000000ffff, 0x40000000017fff, 0x4000000000ffff, 0x2000000000ffff, 0x10000000017fff, 0x10000000047fff, 0x2000000027fff, 0x4000000047fff, 0x200000047fff, 0x200000027fff,
  0x400000047fff, 0x200000000ffff, 0x400000000ffff, 0x20000000017fff, 0x40000000027fff, 0x800000000ffff, 0x400000027fff, 0x200000017fff, 0x800000047fff, 0x57fff,
  0x37fff, 0x2ffff, 0x67fff, 0x4ffff, 0x1ffff
]
private lemma p1_9_7_c0_ok : checkOptSorted (paraEval 11 28) 2070039102678723424442 2278896252188390848972 p1_9_7_c0 = true := by decide +kernel
private lemma p1_9_7 : HasGraphInjection (Fin 35) 12 (fun e => e = 28) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_7_c0, 2070039102678723424442, 2278896252188390848972)] (paraGraph 11) (paraEval 11 28) (by decide) (by decide) (paraEval_sound 11 28 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_7_c0_ok
  · cases hc

private def p1_9_8_c0 : List ℕ := [0x4000000001ffff, 0x1000000001ffff, 0x4000000002ffff, 0x2000000001ffff, 0x200000002ffff, 0x6ffff, 0x5ffff, 0x3ffff]
private lemma p1_9_8_c0_ok : checkOptSorted (paraEval 11 29) 2388031391351854274272 2564197371937037053852 p1_9_8_c0 = true := by decide +kernel
private lemma p1_9_8 : HasGraphInjection (Fin 8) 12 (fun e => e = 29) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_8_c0, 2388031391351854274272, 2564197371937037053852)] (paraGraph 11) (paraEval 11 29) (by decide) (by decide) (paraEval_sound 11 29 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_8_c0_ok
  · cases hc

private def p1_9_9_c0 : List ℕ := [0x7ffff]
private lemma p1_9_9_c0_ok : checkOptSorted (paraEval 11 30) 2907998436911404606348 2907998436911404606348 p1_9_9_c0 = true := by decide +kernel
private lemma p1_9_9 : HasGraphInjection (Fin 1) 12 (fun e => e = 30) := by
  refine hasGraphInjection_of_opt_chunks [(p1_9_9_c0, 2907998436911404606348, 2907998436911404606348)] (paraGraph 11) (paraEval 11 30) (by decide) (by decide) (paraEval_sound 11 30 (by omega) (by omega)) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p1_9_9_c0_ok
  · cases hc

private def p2_4_c0 : List (ℕ × ℕ) := [(0x3f, 0x840018003)]
private lemma p2_4_c0_ok : checkAllAndSorted (intAllOK 4 6) (fun p => hashAdjList (maskAdjList 4 p.1)) 164339524664652700224 164339524664652700224 p2_4_c0 = true := by decide +kernel
private lemma p2_4 : HasGraphInjection (Fin 1) 4 (fun e => e = 6) := by
  refine hasGraphInjection_of_checked_chunks [(p2_4_c0, 164339524664652700224, 164339524664652700224)] (fun p => maskGraph 4 p.1) (intAllOK 4 6) (fun p => hashAdjList (maskAdjList 4 p.1)) (by decide) (by decide) (intAllOK_sound 4 6) (fun p _ => hashAdjList_maskGraph 4 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_4_c0_ok
  · cases hc

private def p2_5_c0 : List (ℕ × ℕ) := [(0x2ff, 0x420840028005)]
private lemma p2_5_c0_ok : checkAllAndSorted (intAllOK 5 9) (fun p => hashAdjList (maskAdjList 5 p.1)) 315326534117390171550 315326534117390171550 p2_5_c0 = true := by decide +kernel
private lemma p2_5 : HasGraphInjection (Fin 1) 5 (fun e => e = 9) := by
  refine hasGraphInjection_of_checked_chunks [(p2_5_c0, 315326534117390171550, 315326534117390171550)] (fun p => maskGraph 5 p.1) (intAllOK 5 9) (fun p => hashAdjList (maskAdjList 5 p.1)) (by decide) (by decide) (intAllOK_sound 5 9) (fun p _ => hashAdjList_maskGraph 5 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_5_c0_ok
  · cases hc

private def p2_6_c0 : List (ℕ × ℕ) := [(0x7afb, 0x1ce02082410400), (0x3bef, 0x1044408c0038007)]
private lemma p2_6_c0_ok : checkAllAndSorted (intAllOK 6 12) (fun p => hashAdjList (maskAdjList 6 p.1)) 470720578905359362656 499811750767854181980 p2_6_c0 = true := by decide +kernel
private lemma p2_6 : HasGraphInjection (Fin 2) 6 (fun e => e = 12) := by
  refine hasGraphInjection_of_checked_chunks [(p2_6_c0, 470720578905359362656, 499811750767854181980)] (fun p => maskGraph 6 p.1) (intAllOK 6 12) (fun p => hashAdjList (maskAdjList 6 p.1)) (by decide) (by decide) (intAllOK_sound 6 12) (fun p _ => hashAdjList_maskGraph 6 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_6_c0_ok
  · cases hc

private def p2_7_c0 : List (ℕ × ℕ) := [
  (0x1baf4f, 0x9480263086100044), (0xbebeb, 0x918d203082610400), (0x9afef, 0x651044408c0048009), (0x3ebef, 0x242048418c0048009),
  (0xbafcf, 0x641044608c0048009)
]
private lemma p2_7_c0_ok : checkAllAndSorted (intAllOK 7 15) (fun p => hashAdjList (maskAdjList 7 p.1)) 657973647007949858950 724335701378124529756 p2_7_c0 = true := by decide +kernel
private lemma p2_7 : HasGraphInjection (Fin 5) 7 (fun e => e = 15) := by
  refine hasGraphInjection_of_checked_chunks [(p2_7_c0, 657973647007949858950, 724335701378124529756)] (fun p => maskGraph 7 p.1) (intAllOK 7 15) (fun p => hashAdjList (maskAdjList 7 p.1)) (by decide) (by decide) (intAllOK_sound 7 15) (fun p _ => hashAdjList_maskGraph 7 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_7_c0_ok
  · cases hc

private def p2_8_c0 : List (ℕ × ℕ) := [
  (0xdacbcaf, 0x2c27580854086100044), (0xd9ebd4e, 0x2d600990210484000c3), (0x91fb7ec, 0x2d6028c271050221400), (0x5aebaaf, 0x2c4238c263096000081),
  (0x92fa7eb, 0x2ca5184260016010c84), (0x9acafe7, 0x2d6018d020a04230400), (0x81fb7ed, 0x2d6028c42205020a000), (0x4aeafaf, 0x1086720446094005800b),
  (0x48ebfaf, 0x1846710c46094005800b), (0x11db7ef, 0x294242048418c005800b), (0x4acbfaf, 0x1886710446094005800b), (0x13db7af, 0x290242048618c005800b),
  (0x1fb7ef, 0x2ca12904420d600a400), (0x4bcbf8f, 0x1886610448094005800b)
]
private lemma p2_8_c0_ok : checkAllAndSorted (intAllOK 8 18) (fun p => hashAdjList (maskAdjList 8 p.1)) 849742711763312812360 998415224237350971228 p2_8_c0 = true := by decide +kernel
private lemma p2_8 : HasGraphInjection (Fin 14) 8 (fun e => e = 18) := by
  refine hasGraphInjection_of_checked_chunks [(p2_8_c0, 849742711763312812360, 998415224237350971228)] (fun p => maskGraph 8 p.1) (intAllOK 8 18) (fun p => hashAdjList (maskAdjList 8 p.1)) (by decide) (by decide) (intAllOK_sound 8 18) (fun p _ => hashAdjList_maskGraph 8 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_8_c0_ok
  · cases hc

private def p2_9_c0 : List (ℕ × ℕ) := [
  (0x332ceedec, 0xd208610a52300047391a0), (0x332eeed6c, 0xd11c836802a50861000c4), (0x322eeed6d, 0xd194c36802a5088100048), (0xe30eeafac, 0xd48da020c2a104c219c00),
  (0xc32e6afe3, 0xd680292114240c4718400), (0x73b62c9e7, 0xd19448680a65084100024), (0x533762fab, 0xd108e46802700142204c3), (0x9aa7ad52f, 0xd4104238c26309a000081),
  (0x512f62f6f, 0xd211a00a8c35080012061), (0xc30f6efac, 0xd121a038c271054231400), (0x931f6eaae, 0xd680a40a1421048600103), (0x933e6cd2f, 0xd12483680285086100046),
  (0x513762faf, 0xd18849680440014230428), (0x513f62f2f, 0xd291a00a8835080012061), (0x4aa6abfa7, 0xd20da0195420a84240400), (0x98a7ad6af, 0xd1a06111c43094c6001a0),
  (0xda9f2f28e, 0xd09da021542104c400103), (0xc32f6afc3, 0xd680481914240c2710400), (0x43276afeb, 0xd194e518428001a010cc4), (0x830f6efae, 0xd124613902810da031800),
  (0x431f6efac, 0xd199a038c291054231400), (0x432c6efeb, 0xd19da0108490008109942), (0x4a86abfaf, 0x68184a710c46094006800d), (0xc32e6efa3, 0xd31826288a52104168000),
  (0x832e6afe7, 0xd6804328d420a88240400), (0x4ab62bfa7, 0xd211a018d420a84240400), (0x4896adfaf, 0x881086720446094006800d), (0x31f6efae, 0xd19c613902a10da031800),
  (0x411f6efad, 0xd18da038c42305420a800), (0x830e6ef6f, 0xc529c242048418c006800d), (0x4ab6adf87, 0xd18c692884809c4168000), (0x4a86aff2f, 0x871846910c46094006800d),
  (0x110f6ef6f, 0xa129c2620c86194006800d), (0x112f6af6f, 0x8229c2630486194006800d), (0x832e6efa7, 0xd1a4422884809c8168000), (0x4886affaf, 0x881846710c46094006800d),
  (0x4aa6aff87, 0xd208691904809c4168000), (0x810e6efef, 0xc6294242048418c006800d), (0x112e6ef6f, 0xa229c2620486194006800d), (0x833e6af2f, 0xa5390242048818c006800d),
  (0x48962ffaf, 0x881886710446094006800d), (0x32e6ef6f, 0xa429c242048618c006800d)
]
private lemma p2_9_c0_ok : checkAllAndSorted (intAllOK 9 21) (fun p => hashAdjList (maskAdjList 9 p.1)) 1042943020515549520536 1261863503186424277174 p2_9_c0 = true := by decide +kernel
private lemma p2_9 : HasGraphInjection (Fin 42) 9 (fun e => e = 21) := by
  refine hasGraphInjection_of_checked_chunks [(p2_9_c0, 1042943020515549520536, 1261863503186424277174)] (fun p => maskGraph 9 p.1) (intAllOK 9 21) (fun p => hashAdjList (maskAdjList 9 p.1)) (by decide) (by decide) (intAllOK_sound 9 21) (fun p _ => hashAdjList_maskGraph 9 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_9_c0_ok
  · cases hc

private def p2_10_c0 : List (ℕ × ℕ) := [
  (0x5c7263b5bac, 0x3ca2214610ad6300049399e0), (0xd47371b52e3, 0x3cc40ac83781056086100047), (0xd47275bd2ac, 0x3c490ac837810560861000a4), (0x74337985ee3, 0x3ca2219e00b0e458c0012861),
  (0x10e6173b5a6d, 0x3d63194c37802c4888100048), (0xc47275bd2ae, 0x3c490aca3780e66086100085), (0x547265bdbac, 0x3c82410610ad6300049399e0), (0xd47371bd2a3, 0x3c480acc3780896088100065),
  (0x6672bd8d5aa, 0x3ca2111057802900163184e4), (0x1f03179a5f43, 0x3d63780e6198c22942b10400), (0x1447271bd26f, 0x3c2b124a3780c76088100066), (0x74337d85ec3, 0x3c81311e00b1036080012866),
  (0x6633b989b2f, 0x3ca11884b78046001633882a), (0x19470fdb54ac, 0x3d24780a60a98210488000c3), (0x64327d8deae, 0x3c65219e00b1036080012881), (0x1707261b5ee3, 0x3d63311e010905000810aca2),
  (0x136117985e6f, 0x3d63211e00b0c34880012061), (0x356b32b53a7, 0x3c671844a780a85104300026), (0x1865275bc26f, 0x3de00a8846088850c6100047), (0x1c47271b526f, 0x3c4a0a483780c76086100046),
  (0x1e03371a5f63, 0x3d637802b219224144918400), (0xc47371bd2a7, 0x3c480aca3780896088100066), (0x32536595f6b, 0x3c611a5e01104b000a20a163), (0x64337985ee7, 0x3ca3219e00b0e46080012861),
  (0x1847361b5aaf, 0x3de0490620a5820004740ca1), (0x54727dbcaac, 0x3c81108c25102a48de0000a5), (0x1e05271adfa3, 0x3de06082a215434104818400), (0x1065275bca6f, 0x3de0120c46082b50ca100087),
  (0x1447279bc26f, 0x3c2911d22494c5411e000061), (0x1825371bd26f, 0x3de00ac85204896086400048), (0x19450fdb55ac, 0x3ce5780a40a5821048700143), (0xe07271adf63, 0x3d627802b219444144918400),
  (0x265365b5b6b, 0x3c42411e009ce60008130d82), (0x956a3ab2aaf, 0x3c635104248c28409e0000c1), (0xa25375a5f63, 0x3ca57802b2118250c4918400), (0xa25275adf63, 0x3c857802b3118250c4918400),
  (0x954a3abaaaf, 0x3c625104448c28409e0000c1), (0x1607261b5fe3, 0x3ca819de01084a0008109982), (0xb52a3abad2e, 0x3c611a5e012043098c700144), (0x6432798de6f, 0x3ca5211e00b1036080012861),
  (0x952a3abad2f, 0x3c621a8a11244509cc8001e0), (0x952b32b6ea7, 0x3ca478063608460b14100102), (0x952a32b6eaf, 0x3c8478063608470b14100102), (0x1865371b526f, 0x3d630a483780875086100046),
  (0x843179bdd6e, 0x3c62780a70aca11188900182), (0x865375b526f, 0x3d620ac85780895106100048), (0x13452bd85f2b, 0x3d05108e47802700182204c3), (0x1447361bdaa7, 0x3de050c620a12500046408a1),
  (0x13412bd85f2f, 0x3c6a18849780440018230428), (0xa25371adf63, 0x3ca47802b2198250c4918400), (0x126137985e6f, 0x3c4b211e00a8c36080012061), (0x126117d35d6d, 0x3de03142a608a41040050c88),
  (0x1447261bdba7, 0x3d2531861098a800043211e0), (0x6433798dea7, 0x3c83295e00b0e46080012861), (0x952a3abae2f, 0x3c631aca2128460a5e000101), (0x95283aa7eaf, 0x1886a284a91144809c007800f),
  (0x1e03379a5f43, 0x3d637804a199224142910400), (0xe453a98df2b, 0x3c420a124780c40018220503), (0x1065371b5a6f, 0x3d6311cc37802a508a100086), (0x144327dbccae, 0x3de01848612c430a92500064),
  (0x154327dbccac, 0x3de01848512c430a90600064), (0xa07371adf63, 0x3d237802b219824144918400), (0x447279bca6f, 0x3c43209224942a411e0000c1), (0xa2517db5f2c, 0x3d03129e0394291058231c00),
  (0xa2507dbdf2c, 0x3d04129e038c291058231c00), (0xc43279bcd6e, 0x3c61780a7128430988900144), (0x225365b5f6b, 0x3c621a5e01104b000c10a182), (0x1e03371b5f23, 0x3ca841826288c52104178000),
  (0x1354a32b53af, 0x3c4918488780c75104300026), (0x6412798deef, 0x3c85311e00b1036080012861), (0x447261bdb6f, 0x3cc641461098a900043211e0), (0x6433f985e2f, 0x3cc4299e00b0836080012861),
  (0x950a3abadaf, 0x3c811a8631244509cc8001e0), (0x954a3aba9af, 0x3c61224431a025118e7001e0), (0xe05279adfc3, 0x3c617804a199444142910c00), (0x1114a3abffa8, 0x3c2431441411e058ca820800),
  (0x847179b9d6e, 0x3c61494a50a5e010c8700104), (0x1807179b976e, 0x3de0490a4109822042900103), (0x1847179b956e, 0x3de0490a40a1821048600103), (0x65365b5b6f, 0x3c44414a10a0e700083311e0),
  (0xc451f9bd52e, 0x3c61780a60a94410c8800105), (0xa25179bdf2c, 0x3ce4129e048c291058231c00), (0x22533da5f6b, 0x3c8119ce718c2a001e0114c6), (0x18253f1b9a2f, 0x3de012c852042a6086400048),
  (0x106527db4a6f, 0x3d06108e239428311e000081), (0x12611fd35d2d, 0x3de03102a608a61040050c88), (0x106117d35d6f, 0x3de031442608a42040050c2b), (0x1843379bc96e, 0x3c257810429c4120ce600182),
  (0x1707261bdea3, 0x3d631a5e01084b000810a0a2), (0x6413b98df2f, 0x3c821904b78046001824042a), (0x3433499deeb, 0x3c4128c2a32082000a778066), (0x1c47271b136f, 0x3c6912063780c76084100026),
  (0x1c07071ade6f, 0x319052a4242048418c007800f), (0x1c05071adfaf, 0x3de06086330c2c120a250400), (0x607261bdf6b, 0x3c6829de01084b0008109982), (0x1116832a7faf, 0x1a4a8184e710c46094007800f),
  (0x1952b3abad86, 0x3de01a46112043094c700106), (0x1e05279adf83, 0x3de060849195434102810400), (0x950a32beeaf, 0x3c8378065608470b14100102), (0x1407075adfae, 0xa40f224a14906820de041800)
]
private lemma p2_10_c0_ok : checkAllAndSorted (intAllOK 10 24) (fun p => hashAdjList (maskAdjList 10 p.1)) 1238485236795116356744 1439093425845975091236 p2_10_c0 = true := by decide +kernel
private def p2_10_c1 : List (ℕ × ℕ) := [
  (0x95283aafe2f, 0x188892846b1144809c007800f), (0x18651f9bc52e, 0x3c29780e421d82104c600143), (0xa2527dadf43, 0x3c657804a2918250c2910400), (0x12071f9b5fa4, 0x3c2a299e048c881058241400),
  (0x8653f5b1a2f, 0x3d6212c857802a5106100048), (0x22523dadf6b, 0x3c8219ce71842a001e0114c6), (0xa2537da5f43, 0x3c857804a1918250c2910400), (0x6537db4a6f, 0x3d05108e239c28311e000081),
  (0x82507dbdf2e, 0x3d0512c613902a10de032000), (0x82517db5f2e, 0x3d0412c613982a10de032000), (0x1043379bc96f, 0x3c26185052a043210e7001e0), (0x1703171bdf23, 0x3ca93982c208c51904178000),
  (0xa25375b5f23, 0x3ca332028388a72184178000), (0xe03379b5fc4, 0x3c41098e739062780c628c00), (0x225361bdf6b, 0x3c431a5e02084b000c10a182), (0x825275adf67, 0x3cc378043295820b08250400),
  (0x6413f98de2f, 0x3cc5291e00b0836080012861), (0x225265bdf6b, 0x3c631a5e01084b000c10a182), (0x443279bcd6f, 0x3c62284a812c4509c8a001e0), (0xe07271bdf23, 0x3ce632026288a52104178000),
  (0x910abaabeaf, 0x10c8a208693044809c007800f), (0x807179b9f6e, 0x3ca1494a5111e020c2a00104), (0xa07179bdf2c, 0x3c66129e048c291058241400), (0x1b52b3ab2d86, 0x3d821a1e011c41090c600105),
  (0x95083aafeaf, 0x1888a284691144809c007800f), (0x1316a32b7f07, 0x3c6a208a91904809c4178000), (0x2071f9b5fac, 0x3c42299e048c2b2058241400), (0x865375b136f, 0x3d6212865780895104100028),
  (0x8251fdb572e, 0x3c63780e4109823042b00143), (0x843379bcd6e, 0x3c42780a7128810988900182), (0xa25275bdf23, 0x3cc232028290a72184178000), (0x825175a5f6f, 0x2a08239c2630486194007800f)
]
private lemma p2_10_c1_ok : checkAllAndSorted (intAllOK 10 24) (fun p => hashAdjList (maskAdjList 10 p.1)) 1440167497870674336920 1475612769471482326066 p2_10_c1 = true := by decide +kernel
private lemma p2_10 : HasGraphInjection (Fin 132) 10 (fun e => e = 24) := by
  refine hasGraphInjection_of_checked_chunks [(p2_10_c0, 1238485236795116356744, 1439093425845975091236), (p2_10_c1, 1440167497870674336920, 1475612769471482326066)] (fun p => maskGraph 10 p.1) (intAllOK 10 24) (fun p => hashAdjList (maskAdjList 10 p.1)) (by decide) (by decide) (intAllOK_sound 10 24) (fun p _ => hashAdjList_maskGraph 10 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_10_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_10_c1_ok
  · cases hc

private def p2_11_c0 : List (ℕ × ℕ) := [
  (0x2508b2b26bbb6a, 0x1130c2d39220195450008112dc2), (0x2508f2b26b3b6a, 0x1130c2d51220195260008112dc2), (0xc9071bc6dbb62, 0x1130862880e40b4a112d45001a3), (0x3500f2b26b2f6a, 0x1138c2d5122018926000a111dc2),
  (0x3508f2b26b2b6a, 0x1138c2d51220195260008111dc2), (0x2c80f1bc6d2f62, 0x1130e20590a7109c22042c00125), (0xc90f1bc6d3b62, 0x1131061594a80b22010c8a00126), (0x2c90f1bc6d2b62, 0x1130e20590a70adc21048900125),
  (0x6414d2396f846f, 0x110b220128a4708c860c8100067), (0x6c1832ba6d916e, 0x1168c2c880c55144122904000a2), (0x51832be63b96e, 0x1112d24222200b8a37080041861), (0x2500f2b26b3f6a, 0x1130c2d5122018926000a112dc2),
  (0x4c9070be6db92c, 0x1170862880e40b4a112d45000c3), (0x1510f29e632f6a, 0x1128c45315458802b001c218524), (0x3500f2326f2f6a, 0x1128ce75122010926000810b1c2), (0x4c1830ba6db96e, 0x1168c62880e50b8a112d44000c2),
  (0x4c1870bc6b3a6e, 0x1100084881440b46138d2611dc2), (0x6500f2b069bf63, 0x113a02c29e201888a000a1119c2), (0x518329e63bb6e, 0x114886238c4d88047001a32842c), (0x151072be632d6e, 0x111a524292200b8e37080013081),
  (0x2c9073bc6d9362, 0x112882a880c42a44122145001a3), (0x151833be63916e, 0x111312421e200b8a37080039461), (0x2580f2b26bbf28, 0x113082d3962018964000a112da3), (0x590729e63bf2c, 0x1148c623116488049001c22842d),
  (0x4510739c61bf63, 0x110ac623916488048001c228543), (0x4d8071b869be63, 0x1168d038802e2214239c4b18400), (0x3508f2966b2b6a, 0x112882b41184184e60022011163), (0x741070be6d296e, 0x1168e20490a80b5021048b000e7),
  (0x49071bc6dbb63, 0x1140865305230b8a41318400220), (0x1510729e632f6e, 0x1148c651a04d88047001c22042c), (0x3c00f2b26b2f66, 0x11106200b4c83900068ca73088b), (0x151872be63296e, 0x1112ce4212200b8c37080049461),
  (0x1518339e63936e, 0x11504623104d88047001c220c2c), (0x6c80f0be6d2d2c, 0x1149220514a6109c22042b000c3), (0x6c90f0be6d292c, 0x1149220514a60a9c210488000c3), (0x6180b39269be6b, 0x118802c2a1c21888a000a111d83),
  (0x4d80b0ba6bbe2c, 0x11001038802d219c23944918526), (0x6410f0be6d296e, 0x1149a20510a40b1c21048a000e3), (0x518328e67bb6e, 0x11214611904c51843001078802b), (0x3500f2966b2f6a, 0x111902b31946184a80022010d25),
  (0x151072be232f6e, 0x1118487309460b0a44940012a20), (0x6c9072be6d912c, 0x117082a880c42a44122145000a3), (0x4984923b69bf43, 0x110b0858808a311c260c4918400), (0x741870ba6d296e, 0x1168e20410880b8e21046b000c7),
  (0x1518729e632b6e, 0x114886419c4d88046001a32042c), (0x289493396d856f, 0x11296200b0847088a60c6100049), (0x2414d2396f946f, 0x1112620221047082d60ce1000c7), (0xc9073bc6d9b62, 0x1128842880c4130810ad45001a3),
  (0x4884933969bf63, 0x110b4a58804b391c260c6920400), (0x3c08b1ba6f816e, 0x11106200b8a628da3508850006b), (0x518339e639b6e, 0x115046338c4d88047001c22882c), (0x51833be63996e, 0x1113104222200b8a37080039861),
  (0x641072be6f912e, 0x118802b184c62a84322565000a4), (0x6818b2ba6e846f, 0x11880a90a8847088860c6100047), (0x6c10f0be6d292e, 0x1149220514a40a9c210488000e3), (0x649072be6f912c, 0x118802b184c52a84322546000a4),
  (0x1500f29e6b2f6a, 0x1129046319462042c0022018d25), (0x481830be6dba6e, 0x1113062880e70aca1118c9001c2), (0x1510728e672f6e, 0x11388611944b61044001638802a), (0x4510f29c61bf63, 0x1139442291648802a001c220543),
  (0x4980b2ba69bf43, 0x110b1638808a219c25144918400), (0x59072be63bd2c, 0x11184e621a200b8c568c00130e2), (0x6c1072be6d912e, 0x117082a880c52a44122164000a3), (0x601832ba6f946f, 0x118802d1a0e47084b60cc1000a7),
  (0x7800b0ba6b2f6e, 0x11002201346720da3488461842c), (0xc1071bc6dbb66, 0x1130862880a90b4a11208b001a3), (0x4c1071bc6dbb26, 0x1170862880a80b0a11188a00107), (0x4984933969be63, 0x11130858802b311c260c4918400),
  (0x2108b3b269be6b, 0x112082d2a6201908b000e1121c2), (0x89030be6dbb6e, 0x1132062880a70b4a11188b001c2), (0x49073bc6d9b63, 0x113884528503134840b18400220), (0x241492396f956f, 0x111a220129047082d60ce1000c7),
  (0x89493396da56f, 0x11298810b4858808b610630004a), (0x209493396d956f, 0x1139620128c47082d60ca100089), (0x4884903f6dbf2c, 0x1188106130613942b111c232400), (0x4d0492396bbf23, 0x11880867082c315835104a18400),
  (0x6414d23d6e846f, 0x110a54611d22494c54122000061), (0xd04d2396bbe63, 0x11688878802d319845144b18400), (0x2c08b1ba6f896e, 0x1112e200b8e421dc2184c600163), (0x681832ba6d936e, 0x1141c25880e42a44120cc6001c2),
  (0x1118339e63936f, 0x11504621984d88045001c238c2c), (0x4c8070be6dbd2c, 0x11708a288144128e12242e00103), (0x6180b2b069bf6b, 0x1168c2b29e2018889000a111982), (0x6018b2ba6e946f, 0x118804c120c47082b60ca100087),
  (0x4108b39e61be6b, 0x1188045299262842b001c221105), (0x6c00f0be6d2d2e, 0x1149220514a4109c22042b000e3), (0x2180b3b269be6b, 0x113042d2a6201908b000a312184), (0x6080b3b069bf6b, 0x118802d2a4c11948b000a4121c2),
  (0x2180b2b269bf6b, 0x116882d2a6201888b000a112184), (0x980b2ba69bf63, 0x11129638802d319c25148928400), (0xc10f1bc6d3b66, 0x1149061594a80b22010c8a00107), (0x481831bc6f9a6e, 0x110b062880e7228a1118c9001c2),
  (0x2c10f1bc6d2b66, 0x1148e20590a70adc21048900106), (0x2c00f1bc6d2f66, 0x1148e20590a7109c22042c00106), (0x4d0073b869be63, 0x1168d238802d2216241c4b18400), (0x2190b3326db66b, 0x11184a941a2009ce80004321584),
  (0x4184923969bf6b, 0x1168c831a6201882c000e112182), (0x2118b3326db66b, 0x11108e75122009d260008130dc2), (0x984913d6dbf2c, 0x1118506132203942b10d8432400), (0x89031be6dba6e, 0x112a062880e70b4a11188b001c2)
]
private lemma p2_11_c0_ok : checkAllAndSorted (intAllOK 11 27) (fun p => hashAdjList (maskAdjList 11 p.1)) 1492759174852341994012 1674528537605919451650 p2_11_c0 = true := by decide +kernel
private def p2_11_c1 : List (ℕ × ℕ) := [
  (0x2414d23d6e946f, 0x1110d46209224942a41220000c1), (0x2194133d41bd6f, 0x116882d21a2022cc56100012861), (0x2108b2b26bbe6b, 0x1120c2d2a6201888b000e1121c2), (0x419032be21bd6f, 0x11880e5215c20b4c460c0012c61),
  (0x6410f2306db767, 0x11518a941461098e80004321220), (0x4518338e639b6e, 0x11880623884b2ac460008a28429), (0x2c14523d6e9a6e, 0x111846b880e712843098c900184), (0x2514123d43bd6f, 0x112142d3122022d037080012861),
  (0x51073bc61bd67, 0x1128d0521a200b8e47080013061), (0x6010f3306db56f, 0x118812648c620adc200049414a1), (0x4c80f0be6d3d2c, 0x11494a1518a71122020c2c000c4), (0x449070be6fb92c, 0x1188064304e50b8a313146000c4),
  (0x4880b0be6dbf2c, 0x1188068130614942b111c241c00), (0x4190b29e61be6b, 0x11514422912488029001c220503), (0x81831be6dba6e, 0x111a862880e70b4a1118c9001c2), (0x2580f2326fbf28, 0x112884c3162010964000810ada3),
  (0x4880b3b869bf63, 0x110b5638804b299c25146920400), (0x190b29e61bf6b, 0x11510422912688029001c220503), (0x2108b39669be6b, 0x112042b29d2718c890022011506), (0x601832be6d946f, 0x115182a189224944841220000a1),
  (0x2108b3b06bbe6b, 0x1118c2d2a6202888b000e1121c2), (0x2890b0be6d2b6e, 0x1131620590a40a9c21048800143), (0x2414923d6e956f, 0x1118946111224942a41220000c1), (0x89031bc6dbb6e, 0x1131c62880a90b4a11188b001c2),
  (0x241073bc6f9327, 0x112842818983498464096500220), (0x4190329e61be6f, 0x111b0621944b88044001c24042a), (0x908b3ba69be63, 0x1129d638802d219c25144b18400), (0x908b2ba6bbe63, 0x1121d638802d319c25144b18400),
  (0x2c1073bc6d9366, 0x1128827881062a441214e8001a3), (0x411832be43bc6f, 0x110b4e42122022cc37080012861), (0xd04d03d6fbe2c, 0x111a9441322048c29105c241c00), (0x6500f2306dbf63, 0x113a04b29e201088a00081099c2),
  (0x289032be6d936e, 0x1149425881042a44120ce8001c2), (0x11833be63996f, 0x1113104292200b8e37080022461), (0x510728e673f6e, 0x11290611944b51843001258802a), (0x2414d23d6e926f, 0x111088b205071a825118e900220),
  (0x2414523d6e9a6f, 0x111886c284e812c4509cca00220), (0x2808b1ba6f896f, 0x1118a200b8a628dc2584850004c), (0x4818b0be6d3a6e, 0x1112861594e50a62010cc700144), (0x4580f0ba6bbe2c, 0x1168c683222030c2e1050229c00),
  (0xc00f1bc6d3f66, 0x11490a1594a81122020c2d00107), (0x81831bc6fba6e, 0x1111ca2880e70b4e1218c9001c2), (0x4190b29c61bf6b, 0x11494422916488029001c220503), (0x2c14923d6e856f, 0x11109460a522494c54122000081),
  (0x2118b39463be6b, 0x111842a29926880880018410d05), (0x2818b1bc6f2a6e, 0x1110a20590e40a9c2204c600143), (0x6c00f1bc6d2f26, 0x1150e20590a5109c22042a00104), (0x6180b29469bf6b, 0x114982929565184870022010d04),
  (0x980b3ba69be63, 0x111a9638802d219c25144918400), (0x4118329e61be6f, 0x1168c621944b88044001824042a), (0x2180b29669bf6b, 0x115142929527184870022010d04), (0x2108b3946bbe6b, 0x111882b29d27284890022011506),
  (0x2890b1be6d2a6e, 0x1129620590e40a9c21048800143), (0x2808b1bc6f2e6e, 0x1118a20590e4111c23042b00143), (0x2880b0be6d2f6e, 0x1131620590a4109c22042b00143), (0x4108339e61be6f, 0x11880651a04d48447001c24102c),
  (0x4184921d69bf6b, 0x113a08219d271842a00220114c6), (0x419033bc61bc6f, 0x1168ce4212200b0c36080012861), (0x411831be4dba6d, 0x11880c431c2c708a61040060c8a), (0x411833bc61bc6f, 0x11134e4212200b0c37080012861),
  (0x884913d6dbf2e, 0x1118907134a13982c1162032800), (0x601832be6d926f, 0x1132426185452a0432112700220), (0x2108b3326dbe6b, 0x111884c2a6201108b000c10a1c2), (0x408493316dbf6b, 0x11880661ace11144d000c40a9c2),
  (0x514123d63bd6f, 0x113144b412200b94370800228a1), (0x641073bc6f9326, 0x1188026185062a443210e800165), (0x488493396dbf23, 0x110a90242048390e73186188000), (0x289033be6d926e, 0x1141425881442a44120ce8001c2),
  (0x118339e639b6f, 0x11504631984d88045001c24082c), (0x681832be6d926e, 0x11320258814429c4120d26001c2), (0x281833be6d926e, 0x1131c25881442a44120d26001c2), (0x4180b2b869bf6b, 0x1168c4729e202882c000e121982),
  (0x2414523d6e9c6f, 0x1118c6d28922130460ae2000101), (0x441072be6f992e, 0x1188044284c6134830b165000a4), (0x4900f3b869be63, 0x11499238802b219c24144918400), (0x449072be6f992c, 0x1188044284c5134830b146000a4),
  (0x118b29e63be6b, 0x1168842299268802b0018420505), (0x118b39c63be6b, 0x1128444299268802b0018420d05), (0x4c04d0396bbc6f, 0xc841ca12ac2620c861940088011), (0x6818b0be6d2a6e, 0x1112620590e40a1c2104c600143),
  (0x4180b29c69bf6b, 0x1149844295652842a0022020d04), (0x2818b1be6d2a6e, 0x1119e20590e40a9c2104c600143), (0x4c0490396bbf2f, 0x11880e3708633142e128a260400), (0x241452396f9c6f, 0x111922028d23708470b98100102),
  (0x6c10f1bc6d2b26, 0x1150e20590a50a5c21048700104), (0xd04d23d6bbe43, 0x11688678804c299845142b10400), (0x2890b1bc6d2b6e, 0x1131220590a60a9c21048800143), (0x2108b2966bbe6b, 0x112082b29d27184890022011506),
  (0xd04923d6bbf43, 0x11184678804c299845142b10c00), (0x700831ba6f916f, 0x2704466285453a0833112700220), (0x2808b1be6d2e6e, 0x1118e20590e4109c23042b00143), (0x401830be6dba6f, 0x1113464304e80b0a311cca00220),
  (0x2180b3326dbe6b, 0x112844c2a6201108b000830a184), (0x2880b1bc6d2f6e, 0x1131220590a6109c22042b00143), (0x4984933d69be43, 0x111ac658804a291c260c2910400), (0x2880b1be6d2e6e, 0x1129620590e4109c22042b00143),
  (0x4118338c63be6f, 0x11880621944c70844001834042b), (0x11832be63bc6f, 0x1112d24312200b90370800228a1), (0x9493316db76f, 0x112046741c630a8e90004531a20), (0xc04d03d6fbe2e, 0x111ad45134614902a10e2042000)
]
private lemma p2_11_c1_ok : checkAllAndSorted (intAllOK 11 27) (fun p => hashAdjList (maskAdjList 11 p.1)) 1675094672556423273220 1748054625875027738510 p2_11_c1 = true := by decide +kernel
private def p2_11_c2 : List (ℕ × ℕ) := [
  (0x4c1492396d276f, 0x1112c6122865880c96104300028), (0x908b3b86bbe63, 0x11299638802d221c25144b18400), (0x4190329c61bf6f, 0x11130621948b88044001c24042a), (0x884903f6dbf2e, 0x1120507134633982c1162032800),
  (0x418492316dbf6b, 0x1168c631a6201084b000c10a182), (0x41071bc6dbb67, 0x1140865304aa0b8a41248c00220), (0x190329e61bf6f, 0x111ac621944d88044001c24042a), (0x201833be6d926f, 0x1132026185452a8432112700220),
  (0x209033be6d926f, 0x1141826185452a843210e900220), (0x89493396d276f, 0x1121861130658808b610430002a), (0x209032be6d936f, 0x1149826185052a843210e900220), (0x481832be6d9a6e, 0x111ac42880e712881098c9001c2),
  (0x4118338e639b6f, 0x11880621944b2ac440008a40429), (0x6010f3246db56f, 0x118812648c42129c20002941481), (0x6400f2306dbf67, 0x113a44c2a0a11108b0008309e20), (0x289033bc6d936e, 0x1149025881062a44120ce8001c2),
  (0x4884923f6dbf24, 0x11881061ac413944a091c232400), (0x6c1073bc6d9326, 0x1170825881052a04120ce700164), (0x980b1bc6dbf2c, 0x1118468132204942b10d8441c00), (0x2414923d6e936f, 0x111848b10d071a825118e900220),
  (0x180b29e69bf6b, 0x1151444295272842a0022020d04), (0x6818b1bc6f0a6e, 0x110a620590e421dc2104c600143), (0x4980b2be69be43, 0x1112d638808a199c25142910400), (0x880b0be6dbf2e, 0x1120469134634982c1162042000),
  (0x4d04923d6bbf03, 0x11880667084b295835102a10400), (0x2414503d6bbc6f, 0xa2324e12ac282148819c0088011), (0x108b39e69be6b, 0x113044629d2728c2c0022021506), (0x6018b2be6c946f, 0x115184910922494284122000081),
  (0x908b1be6dbe2c, 0x1150c68132204942b105c241c00), (0x908b0be6fbe2c, 0x11510681322048c2b105c241c00), (0x4984923b6dbf03, 0x110a50242087390e73184188000), (0x118329e63be6f, 0x11688621944d88044001844042c),
  (0x980b2ba6dbf23, 0x111090542028388e73108188000), (0x184921f69bf6b, 0x1141c8219ce91842a00220114c6), (0x401831be4dba6f, 0x11880c431c42708a62040060c2d), (0x289493396d076f, 0x112162012c647088a60c4100029),
  (0x194133d21bf6f, 0x1141c42408e90a8e43180020620), (0x601833bc6d926f, 0x112a426185453a0432112700220), (0x4d0073b86dbe23, 0x112a8e542026288c72104188000), (0xc1073bc6d9b66, 0x1128842880a9130810a08b001a3),
  (0x2010f3386db56f, 0x1130527490640b2200004a418a3), (0x2414123d6e9d6f, 0x112086d19122130460ae2000101), (0x410073bc69bf4b, 0x11880c31884d1a4a17082c12000), (0x410073b869bf6b, 0x11880e32082e224c17084c1a000),
  (0x2808b1ba6f0b6f, 0x1110a201348620dc2504650002c), (0x681833bc6d926e, 0x112a0258814439c4120d26001c2), (0x2414123d6e9b6f, 0x112046c18ce812c4509cca00220), (0x241412396f9d6f, 0x1120e2019523708470b98100102),
  (0x2094113d69bd6f, 0xe2125213a428314c829c0088011), (0x209413396d9d6f, 0x113922018d23708450b981000c2), (0x884933969bf67, 0x111110388083395c20b8c260400), (0x4980b3bc69be43, 0x111ad638804a199c25142910400),
  (0x880b1bc6dbf2e, 0x1118869134a14982c1162042000), (0x108b29e6bbe6b, 0x113084629d272842c0022021506), (0x908b2be6bbe43, 0x1119d638804c299c25142b10400), (0x108b39c6bbe6b, 0x112884629d273842c0022021506),
  (0x808b1be6d3e6e, 0x11194e1594e51122030c2c00144), (0xd04d2396fbe23, 0x113a0c232828290a72184188000), (0x6110738c65b76b, 0x1109e2028ca741c41000e670885), (0x980b3be69be43, 0x111a9638804c199c25142910400),
  (0x908b3be69be43, 0x1121d638804c199c25142b10400), (0x490073bc6dbf48, 0x11880a309cc931841708a821400), (0x11073bc61bd6f, 0x1138ce621a200b8c57080013061), (0x11832be23be6f, 0x11108e5508e90b1243200020620),
  (0x498493396dbe23, 0x111250242028390e73184188000), (0x118339c63be6f, 0x114846419c4d880460018440c2c), (0x6c1492396d076f, 0x1112a2022464708c860c4100027), (0x9030be6dbb6f, 0x1132464304a80b8a311c8c00220),
  (0x11833bc63bc6f, 0x111ace4212200b8c37080012861), (0x41492316fb76f, 0x114946541c610a0e90004331220), (0x6118328e65b66f, 0x112a62018c483a0410008770826), (0x418030be69bd6f, 0x4509d2449ca44050638c0088011),
  (0x514123d23bf6f, 0x1148842410e90b0e63200020620), (0x2118328e67b66f, 0x113222018c482a8410008770826), (0x880b2ba69bf67, 0x1118d638804538dc20b8c250400), (0x2010f32c6db56f, 0x11285274904412e200002a41883),
  (0x440070be6f3d6e, 0x2b044e1594e52122030c6a00144), (0x4880b2be6dbf24, 0x11880681ac414944a091c241c00), (0xc04d0396bbe6f, 0xaa41ca13a42620c861940088011), (0x41071bc6fbb27, 0x1148465308aa0b8a41248c00220),
  (0x401832be6d9a6f, 0x111b044284e812c8309cca00220), (0x209033bc6d936f, 0x1149426185072a843210e900220), (0x4118328e679b6f, 0x11420611904a2a8430008988027), (0x4100f3b869be6b, 0x1149d242042c21e204184a18c00),
  (0x2108b2326fbe6b, 0x1118c4c2a6201088b000c10a1c2), (0x401832ba6d9b6f, 0x112ac44284881348309c6a00220), (0x2414103d6bbd6f, 0xa2328e12a4282148819c0088011), (0x884903b6dbd6f, 0x10709ce13a46630cc62940088011),
  (0x209411396dbd6f, 0x102124e13a428314c829c0088011), (0x81833be6d9a6e, 0x111a842880e713081098c9001c2), (0x884923f6dbf26, 0x11185071b0433984b0962032800), (0x88491396dbd6f, 0x10711ce13a42630cc62940088011),
  (0x880b1be6dbe2e, 0x1120869134614982c1162042000), (0x4c1073bc6d9b26, 0x1170842880a812c810988a00107), (0x884913969bf6f, 0xe811ce149c2630cc62940088011), (0x4184133969bd6f, 0x671252149c2640d063940088011),
  (0x2094133d6c9d6f, 0x1138c6d18922130440ae20000c1), (0x50492316fbf6b, 0x11224631ae201084d000c10a1c2), (0x808b0be6fbe2e, 0x1151469134614902c10e2042000), (0x808b1be6dbe2e, 0x1151069134614982c10e2042000)
]
private lemma p2_11_c2_ok : checkAllAndSorted (intAllOK 11 27) (fun p => hashAdjList (maskAdjList 11 p.1)) 1748831656785231461428 1813108046823810686566 p2_11_c2 = true := by decide +kernel
private def p2_11_c3 : List (ℕ × ℕ) := [
  (0x908b1bc6fbe2c, 0x11490681322058c2b105c241c00), (0x2110738c65b76f, 0x1110a2028c4a2a8810008970828), (0x908b3bc6bbe43, 0x11219638804c1a1c25142b10400), (0x6010f2306db76f, 0x11420a841461098e70004321220),
  (0x4c0490396fbe2f, 0x111b4e2130623102b124a188000), (0x241450396fbc6f, 0xc2324a12ac282148819c0088011), (0x4900f3bc69be43, 0x11499238804a199c24142910400), (0x4190328e65be6f, 0x111a861190493a443000c888027),
  (0x908b3ba6dbe23, 0x1128cc732828388a92184188000), (0xd0073bc6dbf44, 0x11104c30a0e939862880c829400), (0x880b2be6dbf26, 0x11184691b0434984b0962042000), (0x418030ba69bf6f, 0x460952449ca44050638c0088011),
  (0x4118328e65be6f, 0x112a861190493a4430008888027), (0x808b2ba6bbe67, 0x1130d6388043295c20b88250400), (0x401830be6bbc6f, 0xa2384a82ac282148a19c0088011), (0x401832be6d9c6f, 0x111b44528922130840ae2000101),
  (0x401832ba6f9c6f, 0x118804628d23708850b98100102), (0x4d0492396fbe23, 0x113a4c232028290a72184188000), (0x41073bc6d9b67, 0x1138845284aa134840a48c00220), (0x481833bc6d9a6e, 0x1112c42880e722881098c9001c2),
  (0x4c0410396bbf6f, 0xc9420a129c2620c861940088011), (0x441073bc6f9b26, 0x1188044284a91308309c8b00108), (0x88493396dbf27, 0x1110d021b4823904c0acc188000), (0x4404d0396fbc6f, 0xe7324a12ac2620c861940088011),
  (0x2094133d6c9b6f, 0x114186c184e812c43094ca00220), (0x808b1bc6fbe2e, 0x1149469134615902c10e2042000), (0x410073bc6dbf49, 0x11880a31086c1a4817084b0a000), (0xc04d2396fbe27, 0x1122cc21b4422904a0a48188000),
  (0x6118328c67b66f, 0x113262018c482a0410008770826), (0x880b0ba6dbd6f, 0x107094e43a464304c628c0088011), (0x808b1ba69be6f, 0xaa208a63a426304881940088011), (0x4100f3bc69be4b, 0x1149d241844b19e204182a10c00),
  (0x9031bc6dbb6f, 0x1132064304aa0b8a311c8c00220), (0x880b0ba69bf6f, 0xe8094e449c64304c628c0088011), (0x808b0ba6bbe6f, 0xaa284a63a42620c881940088011), (0x190328e65bf6f, 0x111a4611904b3a443000c888027),
  (0x908b2ba6fbe23, 0x11308c732828290a92184188000), (0x2084113d6dbd6f, 0x101124e33a428314c829c0088011), (0x880b2ba6dbf27, 0x111886a1b4443884c0a4c188000), (0x880b3ba69be67, 0x11191638804338dc20b8c250400),
  (0x9032be6d9b6f, 0x1132444284a81348309c8c00220), (0x808b3ba69be67, 0x11291638804338dc20b88250400), (0x184133d2dbf6d, 0x111ac6141c4d10ce609400880ca), (0x41073bc6f9b27, 0x1140445288aa134840a48c00220),
  (0x241410396fbd6f, 0xc2328a12a4282148819c0088011), (0x4c0492396fbe27, 0x11230c21ac422904a0a48188000), (0x4c0410396fbd6f, 0xe8328a129c2620c861940088011), (0x4800e1b86dbf67, 0x11880421350329800204e50b1c2),
  (0x90073bc6dbf4c, 0x11184a40a0ca31c43880a921800), (0x408030be69bf6f, 0x261952449ca44050638c0088011), (0x880b1ba6dbc6f, 0x107110e43a426304c628c0088011), (0x10830be6bbe6f, 0x27384e63a46630cc82940088011),
  (0x808b1ba6dbc6f, 0xc9208a62ac26304881940088011), (0x10831be69be6f, 0x27308e63a466404c82940088011), (0x184133d69bd6f, 0x461252149c2840d063940088011), (0x4190328c65bf6f, 0x1112861190893a443000c888027),
  (0x2008b2ba6bbc6f, 0xa7284e62ac2620c8a1940088011), (0x880b3b869bf67, 0x11111638808338dc20b8c250400), (0x884103b6dbf6f, 0x10809ce139c6630cc62940088011), (0x9032be4dbb6f, 0x11108c719c811b4a68800013025),
  (0x88411396dbf6f, 0x10811ce139c2630cc62940088011), (0x1833be6d9a6f, 0x111ac44284e81348309cca00220), (0x880b3bc6dbf26, 0x11108691b0814984b0962042000), (0x4084133969bf6f, 0x6811d2149c2640d063940088011),
  (0x118328e67be6f, 0x1132461190492ac430008888027), (0x9033be6d9a6f, 0x112a444284e81348309c8c00220), (0x401830ba6fbc6f, 0xc2284a82ac282148a19c0088011), (0x401833bc6d9a6f, 0x1113044284e822c8309cca00220),
  (0x401833ba69bc6f, 0xa3208a82ac284048a19c0088011), (0x450073b86fbe23, 0x112ace53a026288c72104188000), (0x504123d2fbf6d, 0x113a06131c4d10ca6094008808c), (0x4900f3b86dbe23, 0x112a10542026288e72104188000),
  (0x18032be69bd6f, 0x8409d2449c664050638c0088011), (0x110738c65bf6f, 0x11110a12904b2ac830008a88029), (0x4800b3b869bf67, 0x112ac610b0c731000880a610c8a), (0x880b1b86dbd6f, 0x107114e43a424304c628c0088011),
  (0x10832be6bbc6f, 0x46384e63a42830cc82940088011), (0x88030ba6dbf6f, 0x108094e439c64304c628c0088011), (0x80831ba6dbe6f, 0xca208a62a426304881940088011), (0x808b1b86bbe6f, 0xaa288a63a426204881940088011),
  (0x10832ba6bbe6f, 0x47384e63a42630cc82940088011), (0x10831bc6bbe6f, 0x27388e63a466304c82940088011), (0x808b0ba6fbc6f, 0xc9284a62ac2620c881940088011), (0x908b3b86fbe23, 0x1130cc732828288a92184188000),
  (0x808b3b86bbe67, 0x11311638804328dc20b88250400), (0x2008b0ba6fbc6f, 0xc7284a62ac2620c8a1940088011), (0x4118328c67be6f, 0x1132861190492a4430008888027), (0x418033b869bd6f, 0x6511d2449c244050638c0088011),
  (0x2404103d6fbd6f, 0xc1328a32a4282148819c0088011), (0x1832be6bbc6f, 0x84384a82ac2830c8a19c0088011), (0x408033be69bc6f, 0x641192449c284050638c0088011), (0x400830be6fbc6f, 0xc128ca82ac282148a19c0088011),
  (0x400833be69bc6f, 0x83308a82ac284048a19c0088011), (0x80830ba6fbe6f, 0xca284a62a42620c881940088011), (0x10833be69bc6f, 0x46308e63a428404c82940088011), (0x880b3ba6dbe27, 0x1118c6a1b4423884c0a4c188000),
  (0x10833ba69be6f, 0x47308e63a426404c82940088011), (0x2808b3ba6e0b6f, 0x11104ab12c852088a8806400029), (0x880b3b86dbf27, 0x1110c6a1b4823884c0a4c188000), (0x808b2ba6fbe27, 0x113086a1b4422904c0a48188000)
]
private lemma p2_11_c3_ok : checkAllAndSorted (intAllOK 11 27) (fun p => hashAdjList (maskAdjList 11 p.1)) 1813960691869504704146 1937700000646304967384 p2_11_c3 = true := by decide +kernel
private def p2_11_c4 : List (ℕ × ℕ) := [
  (0x808b3ba6dbe27, 0x1128c6a1b4423884c0a48188000), (0x440410396fbf6f, 0xe9320a129c2620c861940088011), (0x9033bc6d9b6f, 0x1132044284aa1348309c8c00220), (0x10832be2fbe6d, 0x11184c63244d10ca8094008808c),
  (0x401833bc4dbc6f, 0x111b4c519461130a4880000ac43), (0x1071bc6dbd6f, 0xa1224e63a42620cc81940088011), (0x18033bc69bd6f, 0x4411d2449c264050638c0088011), (0x88031b86dbf6f, 0x108114e439c24304c628c0088011),
  (0x808b1b86fbc6f, 0xc9288a62ac26204881940088011), (0x10833bc6bbc6f, 0x46388e63a428304c82940088011), (0x200832ba6fbc6f, 0xc6284a82ac2620c8a1940088011), (0x200833ba6dbc6f, 0xc6208a82ac263048a1940088011),
  (0x800f1b86dbd6f, 0x10721ce43a424204c618c0088011), (0x2000f1b86dbd6f, 0x105224e43a424204c818c0088011), (0x1073bc69bd6f, 0x82224e63a426304c81940088011), (0x10073bc6dbf4d, 0x11284a41106d1a8838804c0a400),
  (0x1832ba6fbc6f, 0xa4284a82ac2820c8a19c0088011), (0x1833ba6dbc6f, 0xe2208a82ac283048a19c0088011), (0x80831b86fbe6f, 0xca288a62a426204881940088011), (0x10833b86bbe6f, 0x47388e63a426304c82940088011),
  (0x408033b869bf6f, 0x661152449c244050638c0088011), (0x80071b86dbf6f, 0x10821ce439c24204c618c0088011), (0x2000f3b869bd6f, 0xe5225243a424204c818c0088011), (0x50073bc6fbf05, 0x11104c318c6d1a8a28804c0a400),
  (0x808b3b86fbe27, 0x1130c6a1b4422884c0a48188000), (0x1073b86dbd6f, 0xa2224e63a426204c81940088011), (0x200073b86dbd6f, 0x104224e63a424204c818c0088011), (0x400833b86fbc6f, 0xc3288a82ac282048a19c0088011),
  (0x200833b86fbc6f, 0xc6288a82ac262048a1940088011)
]
private lemma p2_11_c4_ok : checkAllAndSorted (intAllOK 11 27) (fun p => hashAdjList (maskAdjList 11 p.1)) 1937816790019722341186 2044290138467889784006 p2_11_c4 = true := by decide +kernel
private lemma p2_11 : HasGraphInjection (Fin 429) 11 (fun e => e = 27) := by
  refine hasGraphInjection_of_checked_chunks [(p2_11_c0, 1492759174852341994012, 1674528537605919451650), (p2_11_c1, 1675094672556423273220, 1748054625875027738510), (p2_11_c2, 1748831656785231461428, 1813108046823810686566), (p2_11_c3, 1813960691869504704146, 1937700000646304967384), (p2_11_c4, 1937816790019722341186, 2044290138467889784006)] (fun p => maskGraph 11 p.1) (intAllOK 11 27) (fun p => hashAdjList (maskAdjList 11 p.1)) (by decide) (by decide) (intAllOK_sound 11 27) (fun p _ => hashAdjList_maskGraph 11 (by omega) p) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_11_c0_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_11_c1_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_11_c2_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_11_c3_ok
  rcases List.mem_cons.mp hc with rfl | hc
  · exact p2_11_c4_ok
  · cases hc

theorem part1_all : ∀ n m : ℕ, n < 10 → 1 ≤ m → m ≤ n →
    HasGraphInjection (Fin (m * (2*n-m).choose n / (2*n-m))) (n+3) (fun e => e = 2*n+3+m) := by
  intro n m hn hm hmn
  interval_cases n <;> interval_cases m
  · exact hgi_cast (by decide) p1_1_1
  · exact hgi_cast (by decide) p1_2_1
  · exact hgi_cast (by decide) p1_2_2
  · exact hgi_cast (by decide) p1_3_1
  · exact hgi_cast (by decide) p1_3_2
  · exact hgi_cast (by decide) p1_3_3
  · exact hgi_cast (by decide) p1_4_1
  · exact hgi_cast (by decide) p1_4_2
  · exact hgi_cast (by decide) p1_4_3
  · exact hgi_cast (by decide) p1_4_4
  · exact hgi_cast (by decide) p1_5_1
  · exact hgi_cast (by decide) p1_5_2
  · exact hgi_cast (by decide) p1_5_3
  · exact hgi_cast (by decide) p1_5_4
  · exact hgi_cast (by decide) p1_5_5
  · exact hgi_cast (by decide) p1_6_1
  · exact hgi_cast (by decide) p1_6_2
  · exact hgi_cast (by decide) p1_6_3
  · exact hgi_cast (by decide) p1_6_4
  · exact hgi_cast (by decide) p1_6_5
  · exact hgi_cast (by decide) p1_6_6
  · exact hgi_cast (by decide) p1_7_1
  · exact hgi_cast (by decide) p1_7_2
  · exact hgi_cast (by decide) p1_7_3
  · exact hgi_cast (by decide) p1_7_4
  · exact hgi_cast (by decide) p1_7_5
  · exact hgi_cast (by decide) p1_7_6
  · exact hgi_cast (by decide) p1_7_7
  · exact hgi_cast (by decide) p1_8_1
  · exact hgi_cast (by decide) p1_8_2
  · exact hgi_cast (by decide) p1_8_3
  · exact hgi_cast (by decide) p1_8_4
  · exact hgi_cast (by decide) p1_8_5
  · exact hgi_cast (by decide) p1_8_6
  · exact hgi_cast (by decide) p1_8_7
  · exact hgi_cast (by decide) p1_8_8
  · exact hgi_cast (by decide) p1_9_1
  · exact hgi_cast (by decide) p1_9_2
  · exact hgi_cast (by decide) p1_9_3
  · exact hgi_cast (by decide) p1_9_4
  · exact hgi_cast (by decide) p1_9_5
  · exact hgi_cast (by decide) p1_9_6
  · exact hgi_cast (by decide) p1_9_7
  · exact hgi_cast (by decide) p1_9_8
  · exact hgi_cast (by decide) p1_9_9

theorem part2_all : ∀ n : ℕ, 4 ≤ n → n < 12 →
    HasGraphInjection (Fin ((2*(n-4)).choose (n-4) / (n-4+1))) n (fun e => e = 3*n-6) := by
  intro n hn1 hn2
  interval_cases n
  · exact hgi_cast (by decide) p2_4
  · exact hgi_cast (by decide) p2_5
  · exact hgi_cast (by decide) p2_6
  · exact hgi_cast (by decide) p2_7
  · exact hgi_cast (by decide) p2_8
  · exact hgi_cast (by decide) p2_9
  · exact hgi_cast (by decide) p2_10
  · exact hgi_cast (by decide) p2_11

end OMA.Mo458525H3

theorem OMA.solution : OMA.R_mo_458525_R2.H3 :=
  ⟨OMA.Mo458525H3.part1_all, OMA.Mo458525H3.part2_all⟩

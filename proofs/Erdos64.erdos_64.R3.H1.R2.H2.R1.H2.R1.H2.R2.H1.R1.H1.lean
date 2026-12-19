import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1

/-!
# Quantitative Factor Theorem for Hexagon-Decomposed Bipartite Graphs

Proves that any bipartite graph partitioned into `q ≥ 1` vertex-disjoint 6-cycles in which
at most two vertices have degree below three contains a cycle of length `2^k` (`k ≥ 2`)
with `2^k ≤ 5 * q`.
-/

open SimpleGraph Function Finset
open scoped Classical

namespace Erdos64FactorProof

private lemma fin6_neg_val (x : Fin 6) :
    (-x).val = if x.val = 0 then 0 else 6 - x.val := by
  fin_cases x <;> decide

private lemma fin6_dist_even (z : Fin 6) (h0 : z ≠ 0) (hev : z.val % 2 = 0) :
    (z.val = 2 ∨ (-z).val = 2) ∧ (z.val = 4 ∨ (-z).val = 4) := by
  revert h0 hev
  fin_cases z <;> decide

private lemma fin6_min_max_15 (x : Fin 6) (h : x.val = 1 ∨ x.val = 5) :
    min x.val (-x).val = 1 ∧ max x.val (-x).val = 5 := by
  revert h
  fin_cases x <;> decide

private lemma fin6_min_max_24 (x : Fin 6) (h : x.val = 2 ∨ x.val = 4) :
    min x.val (-x).val = 2 ∧ max x.val (-x).val = 4 := by
  revert h
  fin_cases x <;> decide

private lemma fin6_even_sub_mod2 :
    ∀ i ∈ ({0, 2, 4} : Finset (Fin 6)), ∀ j ∈ ({0, 2, 4} : Finset (Fin 6)),
      (j - i).val % 2 = 0 := by
  decide

/-- Build a copy of `cycleGraph l.length` in `G` from a nodup list of length at least 3
with cyclic adjacency. -/
private lemma cycle_of_list {V : Type} (G : SimpleGraph V) (l : List V)
    (hnd : l.Nodup) (hlen : 3 ≤ l.length)
    (hadj : ∀ i : Fin l.length,
      G.Adj l[i.val] (l[(i.val + 1) % l.length]'(Nat.mod_lt _ (by omega)))) :
    cycleGraph l.length ⊑ G := by
  obtain ⟨k, hk⟩ : ∃ k, l.length = k + 2 := ⟨l.length - 2, by omega⟩
  have h1lt : 1 < k + 2 := by omega
  let f : Fin (k + 2) → V := fun i => l[i.val]'(by omega)
  have hf_inj : Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hf_step : ∀ i : Fin (k + 2), G.Adj (f i) (f (i + 1)) := by
    intro i
    have hval : (i + 1 : Fin (k + 2)).val = (i.val + 1) % (k + 2) := by
      rw [Fin.val_add, Fin.val_one' (k + 2)]
      simp [Nat.mod_eq_of_lt h1lt]
    have h := hadj ⟨i.val, by omega⟩
    have hmod : (i.val + 1) % l.length = (i + 1 : Fin (k + 2)).val := by rw [hk, hval]
    simpa only [f, hmod] using h
  have hcopy : cycleGraph (k + 2) ⊑ G := by
    refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    intro i j hij
    rw [cycleGraph_adj] at hij
    rcases hij with h1 | h1
    · have hi : i = j + 1 := by
        calc i = (i - j) + j := by abel
          _ = j + 1 := by rw [h1]; abel
      rw [hi]
      exact (hf_step j).symm
    · have hj : j = i + 1 := by
        calc j = (j - i) + i := by abel
          _ = i + 1 := by rw [h1]; abel
      rw [hj]
      exact hf_step i
  rwa [hk]

/-- Any list with cyclic adjacency in a 2-colored graph has even length. -/
private lemma even_length_of_cycle_list {V : Type} (G : SimpleGraph V) (c : G.Coloring Bool)
    (l : List V) (hpos : 0 < l.length)
    (hadj : ∀ i : Fin l.length,
      G.Adj l[i.val] (l[(i.val + 1) % l.length]'(Nat.mod_lt _ hpos))) :
    Even l.length := by
  have hcol : ∀ k (hk : k < l.length),
      c l[k] = if k % 2 = 0 then c l[0] else !c l[0] := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < l.length := by omega
      have hstep := hadj ⟨k, hk'⟩
      have hmod : (k + 1) % l.length = k + 1 := Nat.mod_eq_of_lt hk
      have hne : c l[k] ≠ c l[k + 1] := by
        have h := c.valid hstep
        simpa only [hmod] using h
      have hprev := ih hk'
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hp, ↓reduceIte] at hprev
        simp only [hp1, ↓reduceIte]
        rw [hprev] at hne
        cases hb : c l[0] <;> cases hc : c l[k + 1] <;> simp_all
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at hprev
        simp only [hp1, ↓reduceIte]
        rw [hprev] at hne
        cases hb : c l[0] <;> cases hc : c l[k + 1] <;> simp_all
  have hlast := hadj ⟨l.length - 1, by omega⟩
  have hwrap : (l.length - 1 + 1) % l.length = 0 := by
    rw [Nat.sub_add_cancel hpos, Nat.mod_self]
  have hne : c l[l.length - 1] ≠ c l[0] := by
    have h := c.valid hlast
    simpa only [hwrap] using h
  have hl := hcol (l.length - 1) (by omega)
  rw [hl] at hne
  by_cases hpar : (l.length - 1) % 2 = 0
  · simp [hpar] at hne
  · rw [Nat.even_iff]
    omega

/-- Color parity on a 6-cycle: two vertices have the same color iff their index difference is even. -/
private lemma color_hex_iff {V : Type} {q : ℕ} (G : SimpleGraph V) (c : G.Coloring Bool)
    (e : (Fin q × Fin 6) ≃ V) (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (r : Fin q) (a b : Fin 6) :
    c (e (r, a)) = c (e (r, b)) ↔ (b - a).val % 2 = 0 := by
  have hstep : ∀ i : Fin 6, c (e (r, i + 1)) = !c (e (r, i)) := by
    intro i
    have hne := c.valid (hhex r i)
    cases h1 : c (e (r, i)) <;> cases h2 : c (e (r, i + 1)) <;> simp_all
  have hadd : ∀ k : ℕ, c (e (r, a + Fin.ofNat 6 k)) =
      if k % 2 = 0 then c (e (r, a)) else !c (e (r, a)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : a + Fin.ofNat 6 (k + 1) = (a + Fin.ofNat 6 k) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
        omega
      rw [heq, hstep, ih]
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hp, hp1]
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp [hp, hp1]
  have hba : a + Fin.ofNat 6 (b - a).val = b := by
    have h1 : Fin.ofNat 6 (b - a).val = b - a :=
      Fin.ext (by simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (b - a).isLt)
    rw [h1]; abel
  have hmain := hadd (b - a).val
  rw [hba] at hmain
  rw [hmain]
  by_cases hp : (b - a).val % 2 = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte, iff_false]
    cases c (e (r, a)) <;> decide

/-- Forward arc of `k` edges (`k + 1` vertices) along hexagon `r` starting at `a`. -/
private def fwdArc {V : Type} {q : ℕ} (e : (Fin q × Fin 6) ≃ V) (r : Fin q) (a : Fin 6)
    (k : ℕ) : List V :=
  (List.range (k + 1)).map (fun t => e (r, a + Fin.ofNat 6 t))

/-- Backward arc of `k` edges (`k + 1` vertices) along hexagon `r` starting at `a`. -/
private def bwdArc {V : Type} {q : ℕ} (e : (Fin q × Fin 6) ≃ V) (r : Fin q) (a : Fin 6)
    (k : ℕ) : List V :=
  (List.range (k + 1)).map (fun t => e (r, a - Fin.ofNat 6 t))

private lemma fwdArc_spec {V : Type} {q : ℕ} (G : SimpleGraph V) (e : (Fin q × Fin 6) ≃ V)
    (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (r : Fin q) (a : Fin 6) (k : ℕ) (hk : k ≤ 5) :
    let L := fwdArc e r a k
    L.length = k + 1 ∧ L.Nodup ∧ (∀ v ∈ L, (e.symm v).1 = r) ∧
    (∀ h0 : 0 < L.length, L[0] = e (r, a)) ∧
    (∀ hk' : k < L.length, L[k] = e (r, a + Fin.ofNat 6 k)) ∧
    (∀ t (ht : t + 1 < L.length), G.Adj L[t] L[t + 1]) := by
  dsimp only
  have hlen : (fwdArc e r a k).length = k + 1 := by simp [fwdArc]
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    have h1 := congrArg Prod.snd (e.injective hxy)
    have h2 : Fin.ofNat 6 x = Fin.ofNat 6 y := add_left_cancel h1
    have h3 : x % 6 = y % 6 := by simpa only [Fin.val_ofNat] using congrArg Fin.val h2
    omega
  · intro v hv
    rw [fwdArc, List.mem_map] at hv
    obtain ⟨t, _, rfl⟩ := hv
    simp
  · intro _; simp [fwdArc]
  · intro _; simp [fwdArc]
  · intro t ht
    rw [hlen] at ht
    simp only [fwdArc, List.getElem_map, List.getElem_range]
    have heq : a + Fin.ofNat 6 (t + 1) = (a + Fin.ofNat 6 t) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
      omega
    rw [heq]
    exact hhex r (a + Fin.ofNat 6 t)

private lemma bwdArc_spec {V : Type} {q : ℕ} (G : SimpleGraph V) (e : (Fin q × Fin 6) ≃ V)
    (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (r : Fin q) (a : Fin 6) (k : ℕ) (hk : k ≤ 5) :
    let L := bwdArc e r a k
    L.length = k + 1 ∧ L.Nodup ∧ (∀ v ∈ L, (e.symm v).1 = r) ∧
    (∀ h0 : 0 < L.length, L[0] = e (r, a)) ∧
    (∀ hk' : k < L.length, L[k] = e (r, a - Fin.ofNat 6 k)) ∧
    (∀ t (ht : t + 1 < L.length), G.Adj L[t] L[t + 1]) := by
  dsimp only
  have hlen : (bwdArc e r a k).length = k + 1 := by simp [bwdArc]
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    have h1 : a - Fin.ofNat 6 x = a - Fin.ofNat 6 y := congrArg Prod.snd (e.injective hxy)
    have h2 : Fin.ofNat 6 x = Fin.ofNat 6 y := sub_right_inj.mp h1
    have h3 : x % 6 = y % 6 := by simpa only [Fin.val_ofNat] using congrArg Fin.val h2
    omega
  · intro v hv
    rw [bwdArc, List.mem_map] at hv
    obtain ⟨t, _, rfl⟩ := hv
    simp
  · intro _; simp [bwdArc]
  · intro _; simp [bwdArc]
  · intro t ht
    rw [hlen] at ht
    simp only [bwdArc, List.getElem_map, List.getElem_range]
    have heq : a - Fin.ofNat 6 t = (a - Fin.ofNat 6 (t + 1)) + 1 := by
      have h1 : Fin.ofNat 6 (t + 1) = Fin.ofNat 6 t + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
        omega
      rw [h1]; abel
    rw [heq]
    exact (hhex r (a - Fin.ofNat 6 (t + 1))).symm

/-- Path of length `len` (`len + 1` vertices) along hexagon `r` from `a` to `b`, whenever
`len` is either `(b - a).val` or `(a - b).val`. -/
private lemma exists_hex_path {V : Type} {q : ℕ} (G : SimpleGraph V) (e : (Fin q × Fin 6) ≃ V)
    (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (r : Fin q) (a b : Fin 6) (len : ℕ)
    (hlen : len = (b - a).val ∨ len = (a - b).val) :
    ∃ L : List V, L.length = len + 1 ∧ L.Nodup ∧ (∀ v ∈ L, (e.symm v).1 = r) ∧
      (∀ h0 : 0 < L.length, L[0] = e (r, a)) ∧
      (∀ hk : len < L.length, L[len] = e (r, b)) ∧
      (∀ t (ht : t + 1 < L.length), G.Adj L[t] L[t + 1]) := by
  rcases hlen with rfl | rfl
  · have hk : (b - a).val ≤ 5 := by omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fwdArc_spec G e hhex r a (b - a).val hk
    refine ⟨fwdArc e r a (b - a).val, h1, h2, h3, h4, ?_, h6⟩
    intro hk'
    rw [h5 hk']
    have hba : a + Fin.ofNat 6 (b - a).val = b := by
      have hf : Fin.ofNat 6 (b - a).val = b - a :=
        Fin.ext (by simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (b - a).isLt)
      rw [hf]; abel
    rw [hba]
  · have hk : (a - b).val ≤ 5 := by omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bwdArc_spec G e hhex r a (a - b).val hk
    refine ⟨bwdArc e r a (a - b).val, h1, h2, h3, h4, ?_, h6⟩
    intro hk'
    rw [h5 hk']
    have hab : a - Fin.ofNat 6 (a - b).val = b := by
      have hf : Fin.ofNat 6 (a - b).val = a - b :=
        Fin.ext (by simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (a - b).isLt)
      rw [hf]; abel
    rw [hab]

/-- Glue a cyclic sequence of paths on pairwise distinct hexagons into a cycle in `G`. -/
private lemma cycle_of_hex_ring {V : Type} {q m : ℕ} (G : SimpleGraph V) (e : (Fin q × Fin 6) ≃ V)
    (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (hm : 2 ≤ m)
    (R : Fin m → Fin q) (hR : Injective R)
    (A B : Fin m → Fin 6)
    (hbridge : ∀ j : Fin m,
      G.Adj (e (R j, B j))
        (e (R ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
            A ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩)))
    (len : Fin m → ℕ)
    (hlen : ∀ j : Fin m, len j = (B j - A j).val ∨ len j = (A j - B j).val)
    (hge3 : 3 ≤ m + ∑ j : Fin m, len j) :
    ∃ (l : List V) (hl : l.length = m + ∑ j : Fin m, len j), l.Nodup ∧
      (∀ i : Fin l.length,
        G.Adj l[i.val] (l[(i.val + 1) % l.length]'(Nat.mod_lt _ (by omega)))) ∧
      cycleGraph (m + ∑ j : Fin m, len j) ⊑ G := by
  choose P hPlen hPnd hPhex hP0 hPlast hPadj using
    fun j : Fin m => exists_hex_path G e hhex (R j) (A j) (B j) (len j) (hlen j)
  let L : List V := (List.finRange m).flatMap P
  have hLlen : L.length = m + ∑ j : Fin m, len j := by
    rw [List.length_flatMap, List.map_congr_left (g := fun j => len j + 1) (fun j _ => hPlen j)]
    have hsum : ((List.finRange m).map (fun j => len j + 1)).sum = ∑ j : Fin m, (len j + 1) := by
      rw [← Fin.sum_univ_def]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, add_comm]
  have hLpos : 0 < L.length := by omega
  have hLnd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => hPnd j, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange m)
    intro j₁ j₂ _ _ hne v hv1 hv2
    exact hne (hR ((hPhex j₁ v hv1).symm.trans (hPhex j₂ v hv2)))
  have hLadj : ∀ i : Fin L.length,
      G.Adj L[i.val] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) := by
    let off (k : ℕ) : ℕ := ((List.finRange m).take k).map (fun j => (P j).length) |>.sum
    have hoff_zero : off 0 = 0 := by simp [off]
    have hoff_succ : ∀ k (hk : k < m), off (k + 1) = off k + (P ⟨k, hk⟩).length := by
      intro k hk
      simp only [off, List.take_succ_eq_append_getElem (by simpa using hk : k < (List.finRange m).length),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.getElem_finRange]
      rfl
    have hoff_m : off m = L.length := by
      have ht : (List.finRange m).take m = List.finRange m :=
        List.take_of_length_le (by simp)
      simp only [off, ht, L, List.length_flatMap]
    have hget : ∀ (k : ℕ) (hk : k < m) (t : ℕ) (ht : t < (P ⟨k, hk⟩).length),
        ∃ hlt : off k + t < L.length, L[off k + t] = (P ⟨k, hk⟩)[t] := by
      intro k hk t ht
      have hsplit : List.finRange m =
          (List.finRange m).take k ++ ⟨k, hk⟩ :: (List.finRange m).drop (k + 1) := by
        have h1 := (List.take_append_drop k (List.finRange m)).symm
        rw [List.drop_eq_getElem_cons (by simpa using hk)] at h1
        simpa using h1
      have hLsplit : L = ((List.finRange m).take k).flatMap P ++ P ⟨k, hk⟩ ++
          ((List.finRange m).drop (k + 1)).flatMap P := by
        simp only [L]
        conv_lhs => rw [hsplit]
        simp [List.flatMap_append, List.append_assoc]
      have hpre_len : (((List.finRange m).take k).flatMap P).length = off k := by
        simp [off, List.length_flatMap]
      have hlt : off k + t < L.length := by
        rw [hLsplit, List.length_append, List.length_append, hpre_len]; omega
      refine ⟨hlt, ?_⟩
      have heq1 : L[off k + t] =
          ((((List.finRange m).take k).flatMap P ++ P ⟨k, hk⟩) ++
            ((List.finRange m).drop (k + 1)).flatMap P)[off k + t]'(by rw [← hLsplit]; exact hlt) := by
        congr 1
      rw [heq1, List.getElem_append_left (by rw [List.length_append, hpre_len]; omega),
        List.getElem_append_right (by rw [hpre_len]; omega)]
      simp only [hpre_len, Nat.add_sub_cancel_left]
    have hlocate : ∀ x : ℕ, x < L.length → ∃ (k : ℕ) (hk : k < m), off k ≤ x ∧ x < off (k + 1) := by
      intro x hx
      have hex : ∃ k, k ≤ m ∧ x < off k := ⟨m, le_rfl, by rwa [hoff_m]⟩
      set k1 := Nat.find hex
      have hk1_spec : k1 ≤ m ∧ x < off k1 := Nat.find_spec hex
      have hk1_pos : 0 < k1 := by
        by_contra h0
        have hk0 : k1 = 0 := by omega
        have hxlt := hk1_spec.2
        rw [hk0, hoff_zero] at hxlt
        omega
      have hk_lt : k1 - 1 < m := by omega
      have hk_le : off (k1 - 1) ≤ x := by
        by_contra hlt
        push Not at hlt
        have := Nat.find_min hex (show k1 - 1 < k1 by omega)
        exact this ⟨by omega, hlt⟩
      refine ⟨k1 - 1, hk_lt, hk_le, ?_⟩
      have hxlt := hk1_spec.2
      rwa [Nat.sub_add_cancel hk1_pos]
    intro ⟨x, hx⟩
    obtain ⟨k, hk, hlo, hhi⟩ := hlocate x hx
    rw [hoff_succ k hk] at hhi
    let t := x - off k
    have ht : t < (P ⟨k, hk⟩).length := by omega
    have hx_eq : x = off k + t := by omega
    obtain ⟨_, hg1⟩ := hget k hk t ht
    have hL1 : L[x] = (P ⟨k, hk⟩)[t] := by
      simpa only [hx_eq] using hg1
    rw [hL1]
    by_cases hlast : t + 1 < (P ⟨k, hk⟩).length
    · obtain ⟨hlt2, hg2⟩ := hget k hk (t + 1) hlast
      have hmod : (x + 1) % L.length = off k + (t + 1) := by
        have hx1 : x + 1 = off k + (t + 1) := by omega
        rw [hx1, Nat.mod_eq_of_lt hlt2]
      have hL2 : L[(x + 1) % L.length]'(Nat.mod_lt _ hLpos) = (P ⟨k, hk⟩)[t + 1] := by
        simpa only [hmod] using hg2
      rw [hL2]
      exact hPadj ⟨k, hk⟩ t hlast
    · have ht_eq : t = len ⟨k, hk⟩ := by
        have := hPlen ⟨k, hk⟩; omega
      have hcur : (P ⟨k, hk⟩)[t] = e (R ⟨k, hk⟩, B ⟨k, hk⟩) := by
        simpa only [ht_eq] using hPlast ⟨k, hk⟩ (by rw [hPlen]; omega)
      rw [hcur]
      by_cases hkm : k + 1 < m
      · have h0lt : 0 < (P ⟨k + 1, hkm⟩).length := by rw [hPlen]; omega
        obtain ⟨hlt2, hg2⟩ := hget (k + 1) hkm 0 h0lt
        have hmod : (x + 1) % L.length = off (k + 1) + 0 := by
          have hx1 : x + 1 = off (k + 1) + 0 := by rw [hoff_succ k hk]; omega
          rw [hx1, Nat.mod_eq_of_lt hlt2]
        have hL2 : L[(x + 1) % L.length]'(Nat.mod_lt _ hLpos) = (P ⟨k + 1, hkm⟩)[0] := by
          simpa only [hmod] using hg2
        rw [hL2, hP0 ⟨k + 1, hkm⟩ h0lt]
        have hfin : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + 1, hkm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hkm)
        simpa only [hfin] using hbridge ⟨k, hk⟩
      · have hkeq : k + 1 = m := by omega
        have h0lt : 0 < (P ⟨0, by omega⟩).length := by rw [hPlen]; omega
        obtain ⟨_, hg2⟩ := hget 0 (by omega) 0 h0lt
        have hmod : (x + 1) % L.length = off 0 + 0 := by
          have hx1 : x + 1 = L.length := by
            rw [← hoff_m, ← hkeq, hoff_succ k hk]; omega
          rw [hx1, Nat.mod_self, hoff_zero]
        have hL2 : L[(x + 1) % L.length]'(Nat.mod_lt _ hLpos) = (P ⟨0, by omega⟩)[0] := by
          simpa only [hmod] using hg2
        rw [hL2, hP0 ⟨0, by omega⟩ h0lt]
        have hfin : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [hkeq])
        simpa only [hfin] using hbridge ⟨k, hk⟩
  have hcopy : cycleGraph L.length ⊑ G := cycle_of_list G L hLnd (by omega) hLadj
  rw [hLlen] at hcopy
  exact ⟨L, hLlen, hLnd, hLadj, hcopy⟩

private lemma cons_subset_sum (x : ℕ) (xs : List ℕ) (b : Bool) (g : Fin xs.length → Bool) :
    (∑ i : Fin (x :: xs).length,
        if Fin.cases (motive := fun _ => Bool) b g i then (x :: xs)[i.val] else 0) =
      (if b then x else 0) + (∑ i : Fin xs.length, if g i then xs[i.val] else 0) := by
  change (∑ i : Fin (xs.length + 1),
      if Fin.cases (motive := fun _ => Bool) b g i then (x :: xs)[i.val] else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_zero, Fin.val_succ]
  rfl

private lemma subset_sum_zero_four :
    ∀ (xs : List ℕ), (∀ x ∈ xs, x = 0 ∨ x = 4) →
    ∀ r : ℕ, 4 * r ≤ xs.sum →
    ∃ g : Fin xs.length → Bool, (∑ i : Fin xs.length, if g i then xs[i.val] else 0) = 4 * r := by
  intro xs
  induction xs with
  | nil =>
    intro _ r hr
    have : r = 0 := by simp at hr; omega
    subst this
    exact ⟨fun i => i.elim0, by simp⟩
  | cons x xs ih =>
    intro hxs r hr
    have hx : x = 0 ∨ x = 4 := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y = 0 ∨ y = 4 := fun y hy => hxs y (by simp [hy])
    rcases hx with rfl | rfl
    · obtain ⟨g, hg⟩ := ih hxs' r (by simpa using hr)
      refine ⟨Fin.cases false g, ?_⟩
      rw [cons_subset_sum, hg]; simp
    · by_cases hr0 : r = 0
      · subst hr0
        exact ⟨fun _ => false, by simp⟩
      · obtain ⟨g, hg⟩ := ih hxs' (r - 1) (by simp at hr; omega)
        refine ⟨Fin.cases true g, ?_⟩
        rw [cons_subset_sum, hg]; simp; omega

/-- Subset-sum choice for step sizes in `{0, 2, 4}`: if there is at least one step of size `2`,
every even sum `2 * s ≤ l.sum` is achieved by a subset of the steps. -/
private lemma subset_sum_two_four :
    ∀ (l : List ℕ), (∀ x ∈ l, x = 0 ∨ x = 2 ∨ x = 4) → (2 ∈ l) →
    ∀ s : ℕ, 2 * s ≤ l.sum →
    ∃ f : Fin l.length → Bool, (∑ i : Fin l.length, if f i then l[i.val] else 0) = 2 * s := by
  intro l
  induction l with
  | nil => intro _ h2; simp at h2
  | cons x xs ih =>
    intro hmem h2 s hs
    have hx : x = 0 ∨ x = 2 ∨ x = 4 := hmem x (by simp)
    have hxs : ∀ y ∈ xs, y = 0 ∨ y = 2 ∨ y = 4 := fun y hy => hmem y (by simp [hy])
    by_cases h2xs : 2 ∈ xs
    · rcases hx with rfl | rfl | rfl
      · obtain ⟨g, hg⟩ := ih hxs h2xs s (by simpa using hs)
        refine ⟨Fin.cases false g, ?_⟩
        rw [cons_subset_sum, hg]; simp
      · by_cases hs0 : s = 0
        · subst hs0; exact ⟨fun _ => false, by simp⟩
        · obtain ⟨g, hg⟩ := ih hxs h2xs (s - 1) (by simp at hs; omega)
          refine ⟨Fin.cases true g, ?_⟩
          rw [cons_subset_sum, hg]; simp; omega
      · by_cases hs2 : 2 ≤ s
        · obtain ⟨g, hg⟩ := ih hxs h2xs (s - 2) (by simp at hs; omega)
          refine ⟨Fin.cases true g, ?_⟩
          rw [cons_subset_sum, hg]; simp; omega
        · have h2le : 2 ≤ xs.sum := List.le_sum_of_mem h2xs
          obtain ⟨g, hg⟩ := ih hxs h2xs s (by omega)
          refine ⟨Fin.cases false g, ?_⟩
          rw [cons_subset_sum, hg]; simp
    · have hx2 : x = 2 := by
        rcases List.mem_cons.mp h2 with h | h
        · exact h.symm
        · exact (h2xs h).elim
      subst hx2
      have hxs04 : ∀ y ∈ xs, y = 0 ∨ y = 4 := fun y hy => by
        rcases hxs y hy with h | h | h
        · exact Or.inl h
        · exact (h2xs (h ▸ hy)).elim
        · exact Or.inr h
      have hsum4 : 4 ∣ xs.sum := by
        clear hs h2 hmem hx hxs ih h2xs
        induction xs with
        | nil => simp
        | cons y ys ihy =>
          have hy : y = 0 ∨ y = 4 := hxs04 y (by simp)
          have hys := ihy (fun z hz => hxs04 z (by simp [hz]))
          rcases hy with rfl | rfl
          · simpa using hys
          · simp only [List.sum_cons]
            exact dvd_add (dvd_refl 4) hys
      obtain ⟨M, hM⟩ := hsum4
      by_cases hpar : s % 2 = 0
      · obtain ⟨g, hg⟩ := subset_sum_zero_four xs hxs04 (s / 2) (by simp [hM] at hs ⊢; omega)
        refine ⟨Fin.cases false g, ?_⟩
        rw [cons_subset_sum, hg]; simp; omega
      · obtain ⟨g, hg⟩ := subset_sum_zero_four xs hxs04 (s / 2) (by simp [hM] at hs ⊢; omega)
        refine ⟨Fin.cases true g, ?_⟩
        rw [cons_subset_sum, hg]; simp; omega

/-- Pure arithmetic: every even `L` with `6 ≤ L` and `2 * L - 4 ≤ R`
admits a power of two `2^k` (`2 ≤ k`) in `[L, R]`. -/
private lemma exists_pow2_in_range (L R : ℕ) (hEven : Even L) (h6 : 6 ≤ L)
    (hLR : L ≤ R) (h2 : 2 * L - 4 ≤ R) :
    ∃ k : ℕ, 2 ≤ k ∧ L ≤ 2 ^ k ∧ 2 ^ k ≤ R := by
  let r := Nat.log 2 L
  have hr2 : 2 ≤ r :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega : 2 ^ 2 ≤ L)
  have hlo : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  by_cases heq : 2 ^ r = L
  · exact ⟨r, hr2, heq.ge, heq.le.trans hLR⟩
  · have hlt : 2 ^ r < L := lt_of_le_of_ne hlo heq
    have hev_pow : Even (2 ^ r) := by
      have hpow : r = (r - 1) + 1 := by omega
      rw [hpow, pow_succ]
      exact ⟨2 ^ (r - 1), by ring⟩
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hev_pow
    have hle2 : 2 ^ r ≤ L - 2 := by omega
    refine ⟨r + 1, by omega, ?_, ?_⟩
    · exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
    · rw [pow_succ]; omega

/-- No chord inside any hexagon when `C_4` is absent. -/
private lemma no_chord_of_no_C4 {V : Type} {q : ℕ} (G : SimpleGraph V) (c : G.Coloring Bool)
    (e : (Fin q × Fin 6) ≃ V) (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (hno4 : ¬ cycleGraph 4 ⊑ G) (r : Fin q) (i j : Fin 6)
    (hadj : G.Adj (e (r, i)) (e (r, j))) : j = i + 1 ∨ i = j + 1 := by
  have hne_col : c (e (r, i)) ≠ c (e (r, j)) := c.valid hadj
  have hodd : (j - i).val % 2 ≠ 0 := fun hev => hne_col ((color_hex_iff G c e hhex r i j).mpr hev)
  have hlt : (j - i).val < 6 := (j - i).isLt
  have hcases : (j - i).val = 1 ∨ (j - i).val = 3 ∨ (j - i).val = 5 := by omega
  rcases hcases with h1 | h3 | h5
  · left
    have hji : j - i = 1 := Fin.ext h1
    calc j = (j - i) + i := by abel
      _ = i + 1 := by rw [hji]; abel
  · exfalso
    obtain ⟨L, hLlen, hLnd, _, hL0, hL3, hLadj⟩ :=
      exists_hex_path G e hhex r i j 3 (Or.inl h3.symm)
    have hcyc : cycleGraph 4 ⊑ G := by
      have hc := cycle_of_list G L hLnd (by omega) ?_
      · rw [hLlen] at hc; exact hc
      · intro ⟨x, hx⟩
        rw [hLlen] at hx
        by_cases hx3 : x < 3
        · have hmod : (x + 1) % L.length = x + 1 := Nat.mod_eq_of_lt (by omega)
          have ha := hLadj x (by omega)
          simpa only [hmod] using ha
        · have hx_eq : x = 3 := by omega
          have hmod : (x + 1) % L.length = 0 := by rw [hx_eq, hLlen]
          simp only [hx_eq] at *
          have h1' : L[3]'(by omega) = e (r, j) := hL3 (by omega)
          have h2' : L[(3 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e (r, i) := by
            simpa only [hmod] using hL0 (by omega)
          rw [h1', h2']
          exact hadj.symm
    exact hno4 hcyc
  · right
    have hji : j - i = 5 := Fin.ext h5
    have hij : i - j = 1 := by
      calc i - j = -(j - i) := by abel
        _ = -(5 : Fin 6) := by rw [hji]
        _ = 1 := by decide
    calc i = (i - j) + j := by abel
      _ = j + 1 := by rw [hij]; abel

/-- Two-edge lemma: when `C_4` and `C_8` are absent, two distinct hexagons cannot have two
distinct edges whose endpoints in `r1` share the same color. -/
private lemma two_edge_of_no_C4_C8 {V : Type} {q : ℕ} (G : SimpleGraph V) (c : G.Coloring Bool)
    (e : (Fin q × Fin 6) ≃ V) (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (hno4 : ¬ cycleGraph 4 ⊑ G) (hno8 : ¬ cycleGraph 8 ⊑ G)
    (r1 r2 : Fin q) (a1 a2 b1 b2 : Fin 6) (hne : r1 ≠ r2)
    (hadj1 : G.Adj (e (r1, a1)) (e (r2, b1))) (hadj2 : G.Adj (e (r1, a2)) (e (r2, b2)))
    (hcolA : c (e (r1, a1)) = c (e (r1, a2))) : a1 = a2 ∧ b1 = b2 := by
  have hcolB : c (e (r2, b1)) = c (e (r2, b2)) := by
    have h1 := c.valid hadj1
    have h2 := c.valid hadj2
    cases hc1 : c (e (r1, a1)) <;> cases hc2 : c (e (r2, b1)) <;>
      cases hc3 : c (e (r2, b2)) <;> simp_all
  have hdist2 : ∀ (r : Fin q) (x y : Fin 6), x ≠ y → c (e (r, x)) = c (e (r, y)) →
      ((y - x).val = 2 ∨ (x - y).val = 2) ∧ ((y - x).val = 4 ∨ (x - y).val = 4) := by
    intro r x y hxy hce
    have hev := (color_hex_iff G c e hhex r x y).mp hce
    have hnz : y - x ≠ 0 := fun h0 => hxy (eq_of_sub_eq_zero h0).symm
    have hneg : x - y = -(y - x) := by abel
    rw [hneg]
    exact fin6_dist_even (y - x) hnz hev
  by_cases ha : a1 = a2
  · refine ⟨ha, ?_⟩
    by_contra hb
    subst ha
    have ⟨h2, _⟩ := hdist2 r2 b1 b2 hb hcolB
    obtain ⟨P, hPlen, hPnd, hPhex, hP0, hP2, hPadj⟩ :=
      exists_hex_path G e hhex r2 b1 b2 2 (by tauto)
    let L : List V := e (r1, a1) :: P
    have hLlen : L.length = 4 := by simp [L, hPlen]
    have hLnd : L.Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hm => hne (by simpa using hPhex _ hm), hPnd⟩
    have hcyc : cycleGraph 4 ⊑ G := by
      have hc := cycle_of_list G L hLnd (by omega) ?_
      · rw [hLlen] at hc; exact hc
      · intro ⟨x, hx⟩
        rw [hLlen] at hx
        interval_cases x
        · have hmod : (0 + 1) % L.length = 1 := by rw [hLlen]
          have h0 : L[0]'(by omega) = e (r1, a1) := rfl
          have h1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e (r2, b1) := by
            simp only [hmod, L, List.getElem_cons_succ]; exact hP0 (by omega)
          rw [h0, h1]; exact hadj1
        · have hmod : (1 + 1) % L.length = 2 := by rw [hLlen]
          simpa only [hmod, L, List.getElem_cons_succ] using hPadj 0 (by omega)
        · have hmod : (2 + 1) % L.length = 3 := by rw [hLlen]
          simpa only [hmod, L, List.getElem_cons_succ] using hPadj 1 (by omega)
        · have hmod : (3 + 1) % L.length = 0 := by rw [hLlen]
          have h3 : L[3]'(by omega) = e (r2, b2) := by
            simp only [L, List.getElem_cons_succ]; exact hP2 (by omega)
          have h0 : L[(3 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e (r1, a1) := by
            simp only [hmod, L, List.getElem_cons_zero]
          rw [h3, h0]; exact hadj2.symm
    exact hno4 hcyc
  · by_cases hb : b1 = b2
    · exfalso
      subst hb
      have ⟨h2, _⟩ := hdist2 r1 a1 a2 ha hcolA
      obtain ⟨P, hPlen, hPnd, hPhex, hP0, hP2, hPadj⟩ :=
        exists_hex_path G e hhex r1 a1 a2 2 (by tauto)
      let L : List V := e (r2, b1) :: P
      have hLlen : L.length = 4 := by simp [L, hPlen]
      have hLnd : L.Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun hm => hne (by simpa using (hPhex _ hm).symm), hPnd⟩
      have hcyc : cycleGraph 4 ⊑ G := by
        have hc := cycle_of_list G L hLnd (by omega) ?_
        · rw [hLlen] at hc; exact hc
        · intro ⟨x, hx⟩
          rw [hLlen] at hx
          interval_cases x
          · have hmod : (0 + 1) % L.length = 1 := by rw [hLlen]
            have h0 : L[0]'(by omega) = e (r2, b1) := rfl
            have h1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e (r1, a1) := by
              simp only [hmod, L, List.getElem_cons_succ]; exact hP0 (by omega)
            rw [h0, h1]; exact hadj1.symm
          · have hmod : (1 + 1) % L.length = 2 := by rw [hLlen]
            simpa only [hmod, L, List.getElem_cons_succ] using hPadj 0 (by omega)
          · have hmod : (2 + 1) % L.length = 3 := by rw [hLlen]
            simpa only [hmod, L, List.getElem_cons_succ] using hPadj 1 (by omega)
          · have hmod : (3 + 1) % L.length = 0 := by rw [hLlen]
            have h3 : L[3]'(by omega) = e (r1, a2) := by
              simp only [L, List.getElem_cons_succ]; exact hP2 (by omega)
            have h0 : L[(3 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e (r2, b1) := by
              simp only [hmod, L, List.getElem_cons_zero]
            rw [h3, h0]; exact hadj2
      exact hno4 hcyc
    · exfalso
      have ⟨ha2, _⟩ := hdist2 r1 a1 a2 ha hcolA
      have ⟨_, hb4⟩ := hdist2 r2 b2 b1 (Ne.symm hb) hcolB.symm
      let R : Fin 2 → Fin q := ![r1, r2]
      have hR : Injective R := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R]
      let A : Fin 2 → Fin 6 := ![a1, b2]
      let B : Fin 2 → Fin 6 := ![a2, b1]
      have hbr : ∀ j : Fin 2,
          G.Adj (e (R j, B j))
            (e (R ⟨(j.val + 1) % 2, Nat.mod_lt _ (by decide)⟩,
                A ⟨(j.val + 1) % 2, Nat.mod_lt _ (by decide)⟩)) := by
        intro j; fin_cases j
        · exact hadj2
        · exact hadj1.symm
      let len : Fin 2 → ℕ := ![2, 4]
      have hlen : ∀ j : Fin 2, len j = (B j - A j).val ∨ len j = (A j - B j).val := by
        intro j; fin_cases j
        · simpa [len, A, B, eq_comm] using ha2
        · simpa [len, A, B, eq_comm] using hb4
      have hsum : 2 + ∑ j : Fin 2, len j = 8 := by
        simp [len, Fin.sum_univ_two]
      obtain ⟨_, _, _, _, hcyc⟩ :=
        cycle_of_hex_ring G e hhex le_rfl R hR A B hbr len hlen (by omega)
      rw [hsum] at hcyc
      exact hno8 hcyc

/-- Build an alternating first-return hexagon ring of length `m ≥ 3`. -/
private lemma exists_alt_ring {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) (s t : V) (q : ℕ) (e : (Fin q × Fin 6) ≃ V)
    (hhex : ∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1)))
    (exists_ext_nbr : ∀ (r : Fin q) (i : Fin 6), e (r, i) ≠ s → e (r, i) ≠ t →
      ∃ (r' : Fin q) (j : Fin 6), r' ≠ r ∧ G.Adj (e (r, i)) (e (r', j)))
    (not_both_to : ∀ (r1 r2 : Fin q) (a1 a2 : Fin 6), r1 ≠ r2 → a1 ≠ a2 →
      c (e (r1, a1)) = c (e (r1, a2)) →
      ¬ ((∃ b1, G.Adj (e (r1, a1)) (e (r2, b1))) ∧ (∃ b2, G.Adj (e (r1, a2)) (e (r2, b2)))))
    (hq2 : 2 ≤ q) :
    ∃ (m : ℕ) (hm3 : 3 ≤ m) (R : Fin m → Fin q) (A B : Fin m → Fin 6),
      m ≤ q ∧ Injective R ∧
      (∀ j : Fin m,
        G.Adj (e (R j, B j))
          (e (R ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
              A ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩))) ∧
      ∃ parity : Bool, ∀ j : Fin m, 1 ≤ j.val →
        if decide (j.val % 2 = 1) = parity then
          (B j - A j).val = 1 ∨ (B j - A j).val = 5
        else
          (B j - A j).val = 2 ∨ (B j - A j).val = 4 := by
  let r_s : Fin q := (e.symm s).1
  let r_t : Fin q := (e.symm t).1
  have step0_exists : ∃ (b0 : Fin 6) (r1 : Fin q) (a1 : Fin 6),
      G.Adj (e (r_s, b0)) (e (r1, a1)) ∧ r1 ≠ r_s ∧ r1 ≠ r_t := by
    by_cases hst : r_s = r_t
    · have hex : ∃ i : Fin 6, e (r_s, i) ≠ s ∧ e (r_s, i) ≠ t := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin 6)).image (fun i => e (r_s, i)) ⊆ {s, t} := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          by_cases h1 : e (r_s, i) = s
          · simp [h1]
          · simp [hall i h1]
        have hinj : Injective (fun i : Fin 6 => e (r_s, i)) :=
          fun a b hab => congrArg Prod.snd (e.injective hab)
        have hc1 : ((Finset.univ : Finset (Fin 6)).image (fun i => e (r_s, i))).card = 6 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hc2 : ({s, t} : Finset V).card ≤ 2 := Finset.card_le_two
        have := Finset.card_le_card hsub
        omega
      obtain ⟨b0, hns, hnt⟩ := hex
      obtain ⟨r1, a1, hr1, hadj⟩ := exists_ext_nbr r_s b0 hns hnt
      exact ⟨b0, r1, a1, hadj, hr1, hst ▸ hr1⟩
    · let E3 : Finset (Fin 6) := {0, 2, 4}
      have hE3_card : E3.card = 3 := by decide
      have hev_col : ∀ i ∈ E3, ∀ j ∈ E3, c (e (r_s, i)) = c (e (r_s, j)) := fun i hi j hj =>
        (color_hex_iff G c e hhex r_s i j).mpr (fin6_even_sub_mod2 i hi j hj)
      have hbad_s : (E3.filter (fun i => e (r_s, i) = s)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        simp only [Finset.mem_filter] at hi hj
        exact congrArg Prod.snd (e.injective (hi.2.trans hj.2.symm))
      have hbad_t : (E3.filter (fun i => ∃ b, G.Adj (e (r_s, i)) (e (r_t, b)))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        simp only [Finset.mem_filter] at hi hj
        by_contra hne
        exact not_both_to r_s r_t i j hst hne (hev_col i hi.1 j hj.1) ⟨hi.2, hj.2⟩
      have hgood : (E3 \ (E3.filter (fun i => e (r_s, i) = s) ∪
          E3.filter (fun i => ∃ b, G.Adj (e (r_s, i)) (e (r_t, b))))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      obtain ⟨b0, hb0⟩ := hgood
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hb0
      have hns : e (r_s, b0) ≠ s := hb0.2.1 hb0.1
      have hnt : e (r_s, b0) ≠ t := fun ht =>
        hst (by simpa [r_t] using congrArg (fun v => (e.symm v).1) ht)
      have hno_t : ¬ ∃ b, G.Adj (e (r_s, b0)) (e (r_t, b)) := hb0.2.2 hb0.1
      obtain ⟨r1, a1, hr1, hadj⟩ := exists_ext_nbr r_s b0 hns hnt
      exact ⟨b0, r1, a1, hadj, hr1, fun heq => hno_t ⟨a1, heq ▸ hadj⟩⟩
  have odd_step : ∀ (rprev rn : Fin q) (bprev an : Fin 6),
      rn ≠ rprev → rn ≠ r_s → rn ≠ r_t → G.Adj (e (rprev, bprev)) (e (rn, an)) →
      ∃ (bn : Fin 6) (rnext : Fin q) (anext : Fin 6),
        ((bn - an).val = 1 ∨ (bn - an).val = 5) ∧
        rnext ≠ rn ∧ rnext ≠ rprev ∧ G.Adj (e (rn, bn)) (e (rnext, anext)) := by
    intro rprev rn bprev an hne hns hnt _
    have hcol : c (e (rn, an + 1)) = c (e (rn, an - 1)) := by
      rw [color_hex_iff G c e hhex]
      have h1 : (an - 1) - (an + 1) = 4 := by
        calc (an - 1) - (an + 1) = -(2 : Fin 6) := by abel
          _ = 4 := by decide
      rw [h1]; decide
    have hne1 : an + 1 ≠ an - 1 := by
      intro heq
      have h2 : (2 : Fin 6) = 0 := by
        calc (2 : Fin 6) = (an + 1) - (an - 1) := by abel
          _ = 0 := sub_eq_zero.mpr heq
      exact absurd h2 (by decide)
    have hnot := not_both_to rn rprev (an + 1) (an - 1) hne hne1 hcol
    have hpick : ∃ bn : Fin 6, ((bn - an).val = 1 ∨ (bn - an).val = 5) ∧
        ¬ ∃ u, G.Adj (e (rn, bn)) (e (rprev, u)) := by
      by_cases h1 : ∃ u, G.Adj (e (rn, an + 1)) (e (rprev, u))
      · refine ⟨an - 1, Or.inr ?_, fun h2 => hnot ⟨h1, h2⟩⟩
        have : (an - 1) - an = 5 := by
          calc (an - 1) - an = -(1 : Fin 6) := by abel
            _ = 5 := by decide
        rw [this]; decide
      · refine ⟨an + 1, Or.inl ?_, h1⟩
        have : (an + 1) - an = 1 := by abel
        rw [this]; decide
    obtain ⟨bn, hbd, hno_prev⟩ := hpick
    have hbn_s : e (rn, bn) ≠ s := fun h => hns (by simpa [r_s] using congrArg (fun v => (e.symm v).1) h)
    have hbn_t : e (rn, bn) ≠ t := fun h => hnt (by simpa [r_t] using congrArg (fun v => (e.symm v).1) h)
    obtain ⟨rnext, anext, hrn, hadj⟩ := exists_ext_nbr rn bn hbn_s hbn_t
    exact ⟨bn, rnext, anext, hbd, hrn, fun heq => hno_prev ⟨anext, heq ▸ hadj⟩, hadj⟩
  have even_step : ∀ (rprev rn : Fin q) (bprev an : Fin 6),
      rn ≠ rprev → rn ≠ r_s → G.Adj (e (rprev, bprev)) (e (rn, an)) →
      ∃ (bn : Fin 6) (rnext : Fin q) (anext : Fin 6),
        ((bn - an).val = 2 ∨ (bn - an).val = 4) ∧
        rnext ≠ rn ∧ rnext ≠ rprev ∧ rnext ≠ r_t ∧ G.Adj (e (rn, bn)) (e (rnext, anext)) := by
    intro rprev rn bprev an hne hns hin
    have hcol_p : c (e (rn, an)) = c (e (rn, an + 2)) := by
      rw [color_hex_iff G c e hhex]
      have hsub : an + 2 - an = 2 := by abel
      rw [hsub]; decide
    have hcol_m : c (e (rn, an)) = c (e (rn, an - 2)) := by
      rw [color_hex_iff G c e hhex]
      have : (an - 2) - an = 4 := by
        calc (an - 2) - an = -(2 : Fin 6) := by abel
          _ = 4 := by decide
      rw [this]; decide
    have hne_p : an ≠ an + 2 := by
      intro heq
      have : (2 : Fin 6) = 0 := by
        calc (2 : Fin 6) = (an + 2) - an := by abel
          _ = 0 := sub_eq_zero.mpr heq.symm
      exact absurd this (by decide)
    have hne_m : an ≠ an - 2 := by
      intro heq
      have : (4 : Fin 6) = 0 := by
        calc (4 : Fin 6) = -(2 : Fin 6) := by decide
          _ = (an - 2) - an := by abel
          _ = 0 := sub_eq_zero.mpr heq.symm
      exact absurd this (by decide)
    have hne_pm : an + 2 ≠ an - 2 := by
      intro heq
      have : (4 : Fin 6) = 0 := by
        calc (4 : Fin 6) = (an + 2) - (an - 2) := by abel
          _ = 0 := sub_eq_zero.mpr heq
      exact absurd this (by decide)
    have hno_prev_p : ¬ ∃ u, G.Adj (e (rn, an + 2)) (e (rprev, u)) := fun h =>
      not_both_to rn rprev an (an + 2) hne hne_p hcol_p ⟨⟨bprev, hin.symm⟩, h⟩
    have hno_prev_m : ¬ ∃ u, G.Adj (e (rn, an - 2)) (e (rprev, u)) := fun h =>
      not_both_to rn rprev an (an - 2) hne hne_m hcol_m ⟨⟨bprev, hin.symm⟩, h⟩
    have hd_p : (an + 2 - an).val = 2 := by
      have hsub : an + 2 - an = 2 := by abel
      rw [hsub]; decide
    have hd_m : (an - 2 - an).val = 4 := by
      have : an - 2 - an = 4 := by
        calc an - 2 - an = -(2 : Fin 6) := by abel
          _ = 4 := by decide
      rw [this]; decide
    by_cases hrt : rn = r_t
    · have hpick : ∃ bn : Fin 6, ((bn - an).val = 2 ∨ (bn - an).val = 4) ∧
          e (rn, bn) ≠ t ∧ ¬ ∃ u, G.Adj (e (rn, bn)) (e (rprev, u)) := by
        by_cases h1 : e (rn, an + 2) = t
        · refine ⟨an - 2, Or.inr hd_m, ?_, hno_prev_m⟩
          intro h2; exact hne_pm (congrArg Prod.snd (e.injective (h1.trans h2.symm)))
        · exact ⟨an + 2, Or.inl hd_p, h1, hno_prev_p⟩
      obtain ⟨bn, hbd, hnt, hno_prev⟩ := hpick
      have hbn_s : e (rn, bn) ≠ s := fun h => hns (by simpa [r_s] using congrArg (fun v => (e.symm v).1) h)
      obtain ⟨rnext, anext, hrn, hadj⟩ := exists_ext_nbr rn bn hbn_s hnt
      exact ⟨bn, rnext, anext, hbd, hrn, fun heq => hno_prev ⟨anext, heq ▸ hadj⟩, hrt ▸ hrn, hadj⟩
    · have hnot_t := not_both_to rn r_t (an + 2) (an - 2) hrt hne_pm (hcol_p.symm.trans hcol_m)
      have hpick : ∃ bn : Fin 6, ((bn - an).val = 2 ∨ (bn - an).val = 4) ∧
          (¬ ∃ u, G.Adj (e (rn, bn)) (e (rprev, u))) ∧
          (¬ ∃ u, G.Adj (e (rn, bn)) (e (r_t, u))) := by
        by_cases h1 : ∃ u, G.Adj (e (rn, an + 2)) (e (r_t, u))
        · exact ⟨an - 2, Or.inr hd_m, hno_prev_m, fun h2 => hnot_t ⟨h1, h2⟩⟩
        · exact ⟨an + 2, Or.inl hd_p, hno_prev_p, h1⟩
      obtain ⟨bn, hbd, hno_prev, hno_t⟩ := hpick
      have hbn_s : e (rn, bn) ≠ s := fun h => hns (by simpa [r_s] using congrArg (fun v => (e.symm v).1) h)
      have hbn_t : e (rn, bn) ≠ t := fun h => hrt (by simpa [r_t] using congrArg (fun v => (e.symm v).1) h)
      obtain ⟨rnext, anext, hrn, hadj⟩ := exists_ext_nbr rn bn hbn_s hbn_t
      exact ⟨bn, rnext, anext, hbd, hrn, fun heq => hno_prev ⟨anext, heq ▸ hadj⟩,
        fun heq => hno_t ⟨anext, heq ▸ hadj⟩, hadj⟩
  have grow : ∀ (fuel n : ℕ), 1 ≤ n → n + 1 + fuel = q + 1 →
      ∀ (Rp : Fin (n + 1) → Fin q) (Ap : Fin (n + 1) → Fin 6) (Bp : Fin n → Fin 6),
        Injective Rp → Rp ⟨0, by omega⟩ = r_s →
        (n % 2 = 1 → Rp ⟨n, by omega⟩ ≠ r_t) →
        (∀ i (hi : i < n), G.Adj (e (Rp ⟨i, by omega⟩, Bp ⟨i, hi⟩))
          (e (Rp ⟨i + 1, by omega⟩, Ap ⟨i + 1, by omega⟩))) →
        (∀ i (hi : 1 ≤ i) (hi' : i < n),
          if i % 2 = 1 then (Bp ⟨i, hi'⟩ - Ap ⟨i, by omega⟩).val = 1 ∨ (Bp ⟨i, hi'⟩ - Ap ⟨i, by omega⟩).val = 5
          else (Bp ⟨i, hi'⟩ - Ap ⟨i, by omega⟩).val = 2 ∨ (Bp ⟨i, hi'⟩ - Ap ⟨i, by omega⟩).val = 4) →
        ∃ (m : ℕ) (hm3 : 3 ≤ m) (R : Fin m → Fin q) (A B : Fin m → Fin 6),
          m ≤ q ∧ Injective R ∧
          (∀ j : Fin m,
            G.Adj (e (R j, B j))
              (e (R ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
                  A ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩))) ∧
          ∃ parity : Bool, ∀ j : Fin m, 1 ≤ j.val →
            if decide (j.val % 2 = 1) = parity then
              (B j - A j).val = 1 ∨ (B j - A j).val = 5
            else
              (B j - A j).val = 2 ∨ (B j - A j).val = 4 := by
    intro fuel
    induction fuel with
    | zero =>
      intro n _ hfuel Rp _ _ hRp _ _ _ _
      have hle := Fintype.card_le_of_injective Rp hRp
      simp only [Fintype.card_fin] at hle
      omega
    | succ fuel ih =>
      intro n hn hfuel Rp Ap Bp hRp hR0 hRt hEdges hSteps
      have hne_prev : Rp ⟨n, by omega⟩ ≠ Rp ⟨n - 1, by omega⟩ :=
        fun h => by have hv : n = n - 1 := congrArg Fin.val (hRp h); omega
      have hne_s : Rp ⟨n, by omega⟩ ≠ r_s := by
        rw [← hR0]
        intro h; have hv : n = 0 := congrArg Fin.val (hRp h); omega
      have hin : G.Adj (e (Rp ⟨n - 1, by omega⟩, Bp ⟨n - 1, by omega⟩))
          (e (Rp ⟨n, by omega⟩, Ap ⟨n, by omega⟩)) := by
        have h := hEdges (n - 1) (by omega)
        have hsub : n - 1 + 1 = n := by omega
        simpa only [hsub] using h
      have hstep_ex : ∃ (bn : Fin 6) (rnext : Fin q) (anext : Fin 6),
          (if n % 2 = 1 then (bn - Ap ⟨n, by omega⟩).val = 1 ∨ (bn - Ap ⟨n, by omega⟩).val = 5
           else (bn - Ap ⟨n, by omega⟩).val = 2 ∨ (bn - Ap ⟨n, by omega⟩).val = 4) ∧
          rnext ≠ Rp ⟨n, by omega⟩ ∧ rnext ≠ Rp ⟨n - 1, by omega⟩ ∧
          ((n + 1) % 2 = 1 → rnext ≠ r_t) ∧
          G.Adj (e (Rp ⟨n, by omega⟩, bn)) (e (rnext, anext)) := by
        by_cases hpar : n % 2 = 1
        · obtain ⟨bn, rnext, anext, hbd, h1, h2, hadj⟩ :=
            odd_step (Rp ⟨n - 1, by omega⟩) (Rp ⟨n, by omega⟩) (Bp ⟨n - 1, by omega⟩)
              (Ap ⟨n, by omega⟩) hne_prev hne_s (hRt hpar) hin
          exact ⟨bn, rnext, anext, by simpa [hpar] using hbd, h1, h2, fun h => by omega, hadj⟩
        · obtain ⟨bn, rnext, anext, hbd, h1, h2, h3, hadj⟩ :=
            even_step (Rp ⟨n - 1, by omega⟩) (Rp ⟨n, by omega⟩) (Bp ⟨n - 1, by omega⟩)
              (Ap ⟨n, by omega⟩) hne_prev hne_s hin
          exact ⟨bn, rnext, anext, by simpa [hpar] using hbd, h1, h2, fun _ => h3, hadj⟩
      obtain ⟨bn, rnext, anext, hbd, hne_n, hne_nm1, hnext_t, hadj_next⟩ := hstep_ex
      by_cases hhit : ∃ u : Fin (n + 1), Rp u = rnext
      · obtain ⟨u, hu⟩ := hhit
        have hu_le : u.val + 2 ≤ n := by
          have h1 : u.val ≠ n := fun h => hne_n (by rw [← hu]; exact congrArg Rp (Fin.ext h))
          have h2 : u.val ≠ n - 1 := fun h => hne_nm1 (by rw [← hu]; exact congrArg Rp (Fin.ext h))
          omega
        let m := n + 1 - u.val
        have hm3 : 3 ≤ m := by omega
        have hmq : m ≤ q := by
          have hle := Fintype.card_le_of_injective Rp hRp
          simp only [Fintype.card_fin] at hle
          omega
        let R : Fin m → Fin q := fun j => Rp ⟨u.val + j.val, by omega⟩
        have hR_inj : Injective R := fun j₁ j₂ hj =>
          Fin.ext (by have hv : u.val + j₁.val = u.val + j₂.val := congrArg Fin.val (hRp hj); omega)
        let A : Fin m → Fin 6 := fun j =>
          if j.val = 0 then anext else Ap ⟨u.val + j.val, by omega⟩
        let B : Fin m → Fin 6 := fun j =>
          if h : u.val + j.val < n then Bp ⟨u.val + j.val, h⟩ else bn
        refine ⟨m, hm3, R, A, B, hmq, hR_inj, ?_, decide ((u.val + 1) % 2 = 1), ?_⟩
        · intro j
          by_cases hlast : j.val + 1 < m
          · have hlt : u.val + j.val < n := by omega
            have hnv : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt hlast
            have hnz : j.val + 1 ≠ 0 := by omega
            simp only [R, A, B, dif_pos hlt, hnv, if_neg hnz]
            have hidx : u.val + (j.val + 1) = (u.val + j.val) + 1 := by omega
            have he := hEdges (u.val + j.val) hlt
            simpa only [hidx] using he
          · have hjeq : u.val + j.val = n := by omega
            have hnv : (j.val + 1) % m = 0 := by
              rw [show j.val + 1 = m by omega, Nat.mod_self]
            simp only [R, A, B, dif_neg (show ¬ u.val + j.val < n by omega), hnv, ↓reduceIte, add_zero]
            have hR0' : Rp ⟨u.val, by omega⟩ = rnext := by convert hu using 1
            have hRn' : Rp ⟨u.val + j.val, by omega⟩ = Rp ⟨n, by omega⟩ :=
              congrArg Rp (Fin.ext hjeq)
            rw [hR0', hRn']
            exact hadj_next
        · intro j hj
          have hnz : j.val ≠ 0 := by omega
          have hpar_iff : (decide (j.val % 2 = 1) = decide ((u.val + 1) % 2 = 1)) ↔
              (u.val + j.val) % 2 = 1 := by
            by_cases hu1 : (u.val + 1) % 2 = 1 <;> by_cases hj1 : j.val % 2 = 1 <;>
              simp [hu1, hj1] <;> omega
          by_cases hlt : u.val + j.val < n
          · simp only [A, B, if_neg hnz, dif_pos hlt]
            have hst := hSteps (u.val + j.val) (by omega) hlt
            by_cases hp : (u.val + j.val) % 2 = 1
            · simp only [hp, ↓reduceIte] at hst
              have hcond : decide (j.val % 2 = 1) = decide ((u.val + 1) % 2 = 1) := hpar_iff.mpr hp
              simp only [hcond, ↓reduceIte]; exact hst
            · simp only [hp, ↓reduceIte] at hst
              have hcond : decide (j.val % 2 = 1) ≠ decide ((u.val + 1) % 2 = 1) := fun h => hp (hpar_iff.mp h)
              simp only [hcond, ↓reduceIte]; exact hst
          · have hjeq : u.val + j.val = n := by omega
            simp only [A, B, if_neg hnz, dif_neg hlt]
            have hAp_eq : Ap ⟨u.val + j.val, by omega⟩ = Ap ⟨n, by omega⟩ :=
              congrArg Ap (Fin.ext hjeq)
            rw [hAp_eq]
            by_cases hp : n % 2 = 1
            · simp only [hp, ↓reduceIte] at hbd
              have hcond : decide (j.val % 2 = 1) = decide ((u.val + 1) % 2 = 1) :=
                hpar_iff.mpr (by omega)
              simp only [hcond, ↓reduceIte]; exact hbd
            · simp only [hp, ↓reduceIte] at hbd
              have hcond : decide (j.val % 2 = 1) ≠ decide ((u.val + 1) % 2 = 1) :=
                fun h => hp (by have := hpar_iff.mp h; omega)
              simp only [hcond, ↓reduceIte]; exact hbd
      · push Not at hhit
        let Rp' : Fin (n + 2) → Fin q := fun i =>
          if h : i.val < n + 1 then Rp ⟨i.val, h⟩ else rnext
        let Ap' : Fin (n + 2) → Fin 6 := fun i =>
          if h : i.val < n + 1 then Ap ⟨i.val, h⟩ else anext
        let Bp' : Fin (n + 1) → Fin 6 := fun i =>
          if h : i.val < n then Bp ⟨i.val, h⟩ else bn
        have hRp' : Injective Rp' := by
          intro i₁ i₂ heq
          by_cases h1 : i₁.val < n + 1 <;> by_cases h2 : i₂.val < n + 1
          · simp only [Rp', dif_pos h1, dif_pos h2] at heq
            have hv := hRp heq
            exact Fin.ext (by simpa [Fin.ext_iff] using hv)
          · simp only [Rp', dif_pos h1, dif_neg h2] at heq
            exact (hhit ⟨i₁.val, h1⟩ heq).elim
          · simp only [Rp', dif_neg h1, dif_pos h2] at heq
            exact (hhit ⟨i₂.val, h2⟩ heq.symm).elim
          · exact Fin.ext (by omega)
        apply ih (n + 1) (by omega) (by omega) Rp' Ap' Bp' hRp'
        · simp only [Rp', dif_pos (Nat.zero_lt_succ n), hR0]
        · intro hpar
          simpa only [Rp', dif_neg (show ¬ n + 1 < n + 1 by omega)] using hnext_t hpar
        · intro i hi
          by_cases hin' : i < n
          · simp only [Rp', Ap', Bp', dif_pos (show i < n + 1 by omega), dif_pos hin',
              dif_pos (show i + 1 < n + 1 by omega)]
            exact hEdges i hin'
          · have hieq : i = n := by omega
            subst i
            simp only [Rp', Ap', Bp', dif_pos (show n < n + 1 by omega),
              dif_neg (show ¬ n < n by omega), dif_neg (show ¬ n + 1 < n + 1 by omega)]
            exact hadj_next
        · intro i hi hi'
          by_cases hin' : i < n
          · simp only [Ap', Bp', dif_pos (show i < n + 1 by omega), dif_pos hin']
            exact hSteps i hi hin'
          · have hieq : i = n := by omega
            subst i
            simp only [Ap', Bp', dif_pos (show n < n + 1 by omega),
              dif_neg (show ¬ n < n by omega)]
            exact hbd
  obtain ⟨b0, r1, a1, hadj0, hr1s, hr1t⟩ := step0_exists
  let Rp0 : Fin 2 → Fin q := ![r_s, r1]
  let Ap0 : Fin 2 → Fin 6 := ![0, a1]
  let Bp0 : Fin 1 → Fin 6 := ![b0]
  have hRp0 : Injective Rp0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm hr1s
    · exact absurd hij hr1s
    · rfl
  apply grow (q - 1) 1 le_rfl (by omega) Rp0 Ap0 Bp0 hRp0 rfl (fun _ => hr1t)
  · intro i hi
    have : i = 0 := by omega
    subst this; exact hadj0
  · intro i hi hi'; omega

/-- Main proof of the quantitative factor theorem. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Coloring Bool →
      ∀ (s t : V) (q : ℕ) (e : (Fin q × Fin 6) ≃ V),
      0 < q → (∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) →
      (∀ r (i : Fin 6), G.Adj (e (r, i)) (e (r, i + 1))) →
      ∃ k : ℕ, 2 ≤ k ∧ 2 ^ k ≤ 5 * q ∧ cycleGraph (2 ^ k) ⊑ G := by
  intro V _ G _ c s t q e hq hdeg hhex
  by_contra hno
  have hno4 : ¬ cycleGraph 4 ⊑ G := fun h => hno ⟨2, le_rfl, by omega, h⟩
  have no_chord := no_chord_of_no_C4 G c e hhex hno4
  have exists_ext_nbr : ∀ (r : Fin q) (i : Fin 6), e (r, i) ≠ s → e (r, i) ≠ t →
      ∃ (r' : Fin q) (j : Fin 6), r' ≠ r ∧ G.Adj (e (r, i)) (e (r', j)) := by
    intro r i hns hnt
    have hd : 3 ≤ (G.neighborFinset (e (r, i))).card := by
      rw [card_neighborFinset_eq_degree]; exact hdeg _ hns hnt
    let pair : Finset V := {e (r, i + 1), e (r, i - 1)}
    have hpc : pair.card ≤ 2 := Finset.card_le_two
    have hdiff : (G.neighborFinset (e (r, i)) \ pair).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : G.neighborFinset (e (r, i)) ⊆ pair := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw⟩ := hdiff
    rw [Finset.mem_sdiff, mem_neighborFinset] at hw
    obtain ⟨hadj, hnp⟩ := hw
    refine ⟨(e.symm w).1, (e.symm w).2, ?_, by simpa using hadj⟩
    intro hsame
    have hw_eq : w = e (r, (e.symm w).2) := by rw [← hsame]; simp
    rw [hw_eq] at hadj
    rcases no_chord r i (e.symm w).2 hadj with h1 | h1
    · exact hnp (by rw [hw_eq, h1]; simp [pair])
    · have h2 : (e.symm w).2 = i - 1 := by
        calc (e.symm w).2 = (e.symm w).2 + 1 - 1 := by abel
          _ = i - 1 := by rw [← h1]
      exact hnp (by rw [hw_eq, h2]; simp [pair])
  have hq2 : 2 ≤ q := by
    let r0 : Fin q := ⟨0, hq⟩
    have hcard : ((Finset.univ : Finset (Fin 6)).filter
        (fun i => e (r0, i) ≠ s ∧ e (r0, i) ≠ t)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : (Finset.univ : Finset (Fin 6)).image (fun i => e (r0, i)) ⊆ {s, t} := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        have hi : i ∉ Finset.univ.filter (fun i => e (r0, i) ≠ s ∧ e (r0, i) ≠ t) := by
          rw [hemp]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hi
        rcases hi with h | h <;> simp [h]
      have hinj : Injective (fun i : Fin 6 => e (r0, i)) :=
        fun a b hab => congrArg Prod.snd (e.injective hab)
      have hc1 : ((Finset.univ : Finset (Fin 6)).image (fun i => e (r0, i))).card = 6 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hc2 : ({s, t} : Finset V).card ≤ 2 := Finset.card_le_two
      have := Finset.card_le_card hsub
      omega
    obtain ⟨i0, hi0⟩ := hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0
    obtain ⟨r1, _, hr1, _⟩ := exists_ext_nbr r0 i0 hi0.1 hi0.2
    by_contra hlt
    exact hr1 (Fin.ext (by have := r1.isLt; have := r0.isLt; omega))
  have hno8 : ¬ cycleGraph 8 ⊑ G := fun h => hno ⟨3, by decide, by omega, h⟩
  have not_both_to : ∀ (r1 r2 : Fin q) (a1 a2 : Fin 6), r1 ≠ r2 → a1 ≠ a2 →
      c (e (r1, a1)) = c (e (r1, a2)) →
      ¬ ((∃ b1, G.Adj (e (r1, a1)) (e (r2, b1))) ∧ (∃ b2, G.Adj (e (r1, a2)) (e (r2, b2)))) := by
    rintro r1 r2 a1 a2 hne ha hcol ⟨⟨b1, h1⟩, ⟨b2, h2⟩⟩
    exact ha (two_edge_of_no_C4_C8 G c e hhex hno4 hno8 r1 r2 a1 a2 b1 b2 hne h1 h2 hcol).1
  obtain ⟨m, hm3, R, A, B, hmq, hR, hbridge, parity, halt⟩ :=
    exists_alt_ring G c s t q e hhex exists_ext_nbr not_both_to hq2
  let p (j : Fin m) : ℕ := min (B j - A j).val (A j - B j).val
  let qv (j : Fin m) : ℕ := max (B j - A j).val (A j - B j).val
  let Δ (j : Fin m) : ℕ := qv j - p j
  have hp_mem : ∀ j : Fin m, p j = (B j - A j).val ∨ p j = (A j - B j).val := fun j =>
    min_choice _ _
  have hq_mem : ∀ j : Fin m, qv j = (B j - A j).val ∨ qv j = (A j - B j).val := fun j =>
    max_choice _ _
  have hp0_bound : p ⟨0, by omega⟩ ≤ 3 ∧ qv ⟨0, by omega⟩ ≤ 5 ∧
      p ⟨0, by omega⟩ ≤ qv ⟨0, by omega⟩ ∧ 2 * p ⟨0, by omega⟩ ≤ qv ⟨0, by omega⟩ + 3 ∧
      (Δ ⟨0, by omega⟩ = 0 ∨ Δ ⟨0, by omega⟩ = 2 ∨ Δ ⟨0, by omega⟩ = 4) := by
    have hneg : A ⟨0, by omega⟩ - B ⟨0, by omega⟩ = -(B ⟨0, by omega⟩ - A ⟨0, by omega⟩) := by abel
    have hab : (A ⟨0, by omega⟩ - B ⟨0, by omega⟩).val =
        if (B ⟨0, by omega⟩ - A ⟨0, by omega⟩).val = 0 then 0
        else 6 - (B ⟨0, by omega⟩ - A ⟨0, by omega⟩).val := by
      rw [hneg]; exact fin6_neg_val _
    have hba : (B ⟨0, by omega⟩ - A ⟨0, by omega⟩).val < 6 := (B ⟨0, by omega⟩ - A ⟨0, by omega⟩).isLt
    dsimp only [p, qv, Δ]
    rw [hab]; split_ifs <;> omega
  have hstep_vals : ∀ j : Fin m, 1 ≤ j.val →
      if decide (j.val % 2 = 1) = parity then p j = 1 ∧ qv j = 5 ∧ Δ j = 4
      else p j = 2 ∧ qv j = 4 ∧ Δ j = 2 := by
    intro j hj
    have h := halt j hj
    have hneg : A j - B j = -(B j - A j) := by abel
    dsimp only [p, qv, Δ]
    rw [hneg]
    by_cases hc : decide (j.val % 2 = 1) = parity
    · simp only [hc, ↓reduceIte] at h ⊢
      obtain ⟨h1, h2⟩ := fin6_min_max_15 (B j - A j) h
      exact ⟨h1, h2, by omega⟩
    · simp only [hc, ↓reduceIte] at h ⊢
      obtain ⟨h1, h2⟩ := fin6_min_max_24 (B j - A j) h
      exact ⟨h1, h2, by omega⟩
  let S_pos : Finset (Fin m) := Finset.univ.filter (fun j => 1 ≤ j.val)
  let S2 : Finset (Fin m) := S_pos.filter (fun j => decide (j.val % 2 = 1) ≠ parity)
  let S1 : Finset (Fin m) := S_pos.filter (fun j => decide (j.val % 2 = 1) = parity)
  have hSpos_card : S_pos.card = m - 1 := by
    have hcomp : S_pos = Finset.univ.erase ⟨0, by omega⟩ := by
      ext j; simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_erase, ne_eq, Fin.ext_iff]
      constructor <;> intro h <;> omega
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hS_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hS_union : S1 ∪ S2 = S_pos := by
    ext j; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    tauto
  have hk12_sum : S1.card + S2.card = m - 1 := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union, hSpos_card]
  have hk2_pos : 1 ≤ S2.card := by
    cases parity
    · exact Finset.card_pos.mpr ⟨⟨1, by omega⟩, by simp [S2, S_pos]⟩
    · exact Finset.card_pos.mpr ⟨⟨2, by omega⟩, by simp [S2, S_pos]⟩
  have hk2_le : 2 * S2.card ≤ m := by
    let f : Fin m → ℕ := fun j => (j.val - 1) / 2
    have hsub : S2.image f ⊆ Finset.range (m / 2) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      simp only [S2, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_range]
      dsimp only [f]
      have hjlt := j.isLt
      cases parity
      · have hj1 : j.val % 2 = 1 := by simpa using hj.2
        omega
      · have hj0 : j.val % 2 ≠ 1 := by simpa using hj.2
        omega
    have hinj : Set.InjOn f (S2 : Set (Fin m)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, S2, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp only [f] at heq
      apply Fin.ext
      cases parity
      · have h1 : j₁.val % 2 = 1 := by simpa using hj₁.2
        have h2 : j₂.val % 2 = 1 := by simpa using hj₂.2
        omega
      · have h1 : j₁.val % 2 ≠ 1 := by simpa using hj₁.2
        have h2 : j₂.val % 2 ≠ 1 := by simpa using hj₂.2
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  let L_min := m + ∑ j : Fin m, p j
  let L_max := m + ∑ j : Fin m, qv j
  have hsum_split : ∀ g : Fin m → ℕ, ∑ j : Fin m, g j =
      g ⟨0, by omega⟩ + (∑ j ∈ S1, g j) + (∑ j ∈ S2, g j) := by
    intro g
    have h0 : (Finset.univ : Finset (Fin m)) = insert ⟨0, by omega⟩ S_pos := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, S_pos, Finset.mem_filter, true_and,
        Fin.ext_iff]
      constructor
      · intro _; by_cases h : j.val = 0
        · exact Or.inl h
        · exact Or.inr (by omega)
      · intro _; trivial
    have h0not : (⟨0, by omega⟩ : Fin m) ∉ S_pos := by simp [S_pos]
    rw [h0, Finset.sum_insert h0not, ← hS_union, Finset.sum_union hS_disj, add_assoc]
  have hLmin_eq : L_min = 2 * m - 1 + p ⟨0, by omega⟩ + S2.card := by
    dsimp only [L_min]
    rw [hsum_split p]
    have hs1 : ∑ j ∈ S1, p j = S1.card := by
      calc ∑ j ∈ S1, p j = ∑ _j ∈ S1, 1 := Finset.sum_congr rfl fun j hj => by
            simp only [S1, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h := hstep_vals j hj.1; simp only [hj.2, ↓reduceIte] at h; exact h.1
        _ = S1.card := by simp
    have hs2 : ∑ j ∈ S2, p j = 2 * S2.card := by
      calc ∑ j ∈ S2, p j = ∑ _j ∈ S2, 2 := Finset.sum_congr rfl fun j hj => by
            simp only [S2, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h := hstep_vals j hj.1; simp only [hj.2, ↓reduceIte] at h; exact h.1
        _ = 2 * S2.card := by simp [mul_comm]
    rw [hs1, hs2]; omega
  have hLmax_eq : L_max = 6 * m - 5 + qv ⟨0, by omega⟩ - S2.card := by
    dsimp only [L_max]
    rw [hsum_split qv]
    have hs1 : ∑ j ∈ S1, qv j = 5 * S1.card := by
      calc ∑ j ∈ S1, qv j = ∑ _j ∈ S1, 5 := Finset.sum_congr rfl fun j hj => by
            simp only [S1, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h := hstep_vals j hj.1; simp only [hj.2, ↓reduceIte] at h; exact h.2.1
        _ = 5 * S1.card := by simp [mul_comm]
    have hs2 : ∑ j ∈ S2, qv j = 4 * S2.card := by
      calc ∑ j ∈ S2, qv j = ∑ _j ∈ S2, 4 := Finset.sum_congr rfl fun j hj => by
            simp only [S2, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h := hstep_vals j hj.1; simp only [hj.2, ↓reduceIte] at h; exact h.2.1
        _ = 4 * S2.card := by simp [mul_comm]
    rw [hs1, hs2]; omega
  have hLmin_ge6 : 6 ≤ L_min := by omega
  have hLmin_even : Even L_min := by
    obtain ⟨l, hlen_l, _, hadj_l, _⟩ :=
      cycle_of_hex_ring G e hhex (by omega) R hR A B hbridge p hp_mem (by omega)
    have hev := even_length_of_cycle_list G c l (by omega) hadj_l
    rwa [hlen_l] at hev
  have hpow2 : ∃ k : ℕ, 2 ≤ k ∧ L_min ≤ 2 ^ k ∧ 2 ^ k ≤ L_max ∧ 2 ^ k ≤ 5 * m := by
    by_cases hm4 : 4 ≤ m
    · have hR1 : L_min ≤ min L_max (5 * m) := by omega
      have hR2 : 2 * L_min - 4 ≤ min L_max (5 * m) := by omega
      obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_range L_min (min L_max (5 * m))
        hLmin_even hLmin_ge6 hR1 hR2
      exact ⟨k, hk2, hlo, le_trans hhi (min_le_left _ _), le_trans hhi (min_le_right _ _)⟩
    · have hm_eq : m = 3 := by omega
      have hk2_eq : S2.card = 1 := by omega
      obtain ⟨t, ht⟩ := hLmin_even
      have hp0_le2 : p ⟨0, by omega⟩ ≤ 2 := by omega
      exact ⟨3, by decide, by omega, by omega, by omega⟩
  obtain ⟨k, hk2, hlo, hhi_max, hhi_5m⟩ := hpow2
  have hdiff_even : 2 ∣ (2 ^ k - L_min) := by
    have hev2k : Even (2 ^ k) := by
      have : k = (k - 1) + 1 := by omega
      rw [this, pow_succ]; exact ⟨2 ^ (k - 1), by ring⟩
    obtain ⟨a, ha⟩ := hev2k
    obtain ⟨b, hb⟩ := hLmin_even
    exact ⟨a - b, by omega⟩
  obtain ⟨s_val, hs_val⟩ := hdiff_even
  let Δlist : List ℕ := (List.finRange m).map Δ
  have hΔlist_len : Δlist.length = m := by simp [Δlist]
  have hΔlist_sum : Δlist.sum = ∑ j : Fin m, Δ j := by
    simp only [Δlist, ← Fin.sum_univ_def]
  have hΔsum_eq : ∑ j : Fin m, Δ j = L_max - L_min := by
    have hadd : ∑ j : Fin m, p j + ∑ j : Fin m, Δ j = ∑ j : Fin m, qv j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : p j ≤ qv j := min_le_max
      dsimp only [Δ]; omega
    dsimp only [L_min, L_max]; omega
  have hΔ_mem : ∀ x ∈ Δlist, x = 0 ∨ x = 2 ∨ x = 4 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    by_cases hj0 : j.val = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [this]; exact hp0_bound.2.2.2.2
    · have h := hstep_vals j (by omega)
      split_ifs at h
      · exact Or.inr (Or.inr h.2.2)
      · exact Or.inr (Or.inl h.2.2)
  have h2_mem : 2 ∈ Δlist := by
    obtain ⟨j2, hj2⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
    rw [List.mem_map]
    refine ⟨j2, List.mem_finRange j2, ?_⟩
    simp only [S2, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj2
    have h := hstep_vals j2 hj2.1
    simp only [hj2.2, ↓reduceIte] at h
    exact h.2.2
  obtain ⟨f, hf⟩ := subset_sum_two_four Δlist hΔ_mem h2_mem s_val (by omega)
  let choice (j : Fin m) : ℕ :=
    if f ⟨j.val, by omega⟩ then qv j else p j
  have hchoice_mem : ∀ j : Fin m, choice j = (B j - A j).val ∨ choice j = (A j - B j).val := by
    intro j; dsimp only [choice]; split_ifs
    · exact hq_mem j
    · exact hp_mem j
  have hchoice_sum : m + ∑ j : Fin m, choice j = 2 ^ k := by
    have hsplit : ∀ j : Fin m, choice j = p j + if f ⟨j.val, by omega⟩ then Δ j else 0 := by
      intro j; dsimp only [choice, Δ]
      have hle : p j ≤ qv j := min_le_max
      split_ifs <;> omega
    have hsum_c : ∑ j : Fin m, choice j =
        ∑ j : Fin m, p j + ∑ j : Fin m, (if f ⟨j.val, by omega⟩ then Δ j else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hsplit j
    have hf_eq : (∑ j : Fin m, if f ⟨j.val, by omega⟩ then Δ j else 0) = 2 * s_val := by
      rw [← hf]
      refine Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin Δlist.length))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => ?_)
      simp only [Δlist, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hsum_c, hf_eq]
    dsimp only [L_min] at hs_val hlo
    omega
  obtain ⟨_, _, _, _, hcyc⟩ :=
    cycle_of_hex_ring G e hhex (by omega) R hR A B hbridge choice hchoice_mem (by omega)
  rw [hchoice_sum] at hcyc
  exact hno ⟨k, hk2, by omega, hcyc⟩

end Erdos64FactorProof

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 :=
  Erdos64FactorProof.main

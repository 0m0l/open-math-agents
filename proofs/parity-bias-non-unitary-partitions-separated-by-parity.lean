import OMAStatements.S_parity_bias_non_unitary_partitions_separated_by_parity
import Mathlib

/-!
# Proof of `parity-bias-non-unitary-partitions-separated-by-parity`

Conjecture 10.1 (first part, inequality (10.1)) of Alanazi, Kalita, Mahanta and Saikia,
*Inequalities and Parity Biases involving Partitions with Parts Separated by Parity*,
arXiv:2611.38934v1: in Convention (BW), `q_{od}^{eu}(n) > q_{ed}^{ou}(n)` for every even `n > 6`.

Writing `n = 2m` with `m ≥ 4`, we prove the stronger chain
`qEdOu (2 * m) < Fintype.card m.Partition ≤ qOdEu (2 * m)`.

1. Doubling every part of an unrestricted partition of `m` produces a partition in `QodEu (2 * m)`
   with no odd parts, giving `Fintype.card m.Partition ≤ qOdEu (2 * m)`.

2. Every partition `p ∈ QedOu (2 * m)` decomposes uniquely into:
   - a strictly increasing list `d` of positive integers (halves of its distinct even parts `2d_i`),
   - a weakly increasing list `c` of positive integers of even length `2s`
     (from its odd parts `2c_j + 1 ≥ 3`),
   satisfying `x ≤ y` for all `x ∈ d`, `y ∈ c`, and `d.sum + c.sum + s = m`.

   We define an explicit map `phiParts d c s : Multiset ℕ` summing to `m` into `m.Partition`:
   - If `d = 1 :: 2 :: e₂ :: rest`: `replicate s 1 + (2 :: 2 :: (e₂ - 1) :: rest ++ c)`.
   - If `d = 1 :: e₀ :: e₁ :: rest` with `e₀ ≥ 3`:
     `replicate (s + 2 * (2 + rest.length) - 1) 1 + ((e₀ - 1) :: (e₁ - 1) :: rest.map (· - 2) ++ c)`.
   - Otherwise (`1 ∉ d`, or `d = [1]`, or `d = [1, e₁]`): `replicate s 1 + (d ++ c)`.

   An explicit decoder `psiParts` (splitting on whether `3 * count 1 μ ≤ card μ`, then on
   `card μ % 3` and `count 1 μ`) satisfies `psiParts (phiParts d c s) = (d, c, s)` for every
   valid triple, proving injectivity.

3. Finally, `witnessParts m` (`{m/2, m/2}` for even `m ≥ 4`, `{1,1,1,1,1}` for `m = 5`,
   `{1,1,1,2,2}` for `m = 7`, `{3, (m-3)/2, (m-3)/2}` for odd `m ≥ 9`) lies in `m.Partition`
   but outside the image of `phiParts`, yielding `qEdOu (2 * m) < Fintype.card m.Partition`.
-/

namespace ParityBiasProof

open OMA.S_parity_bias_non_unitary_partitions_separated_by_parity

private lemma sort_ofList_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≤ ·)) :
    (Multiset.ofList l).sort (· ≤ ·) = l := by
  have h1 : ((Multiset.ofList l).sort (· ≤ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe]
    exact Multiset.sort_eq (r := (· ≤ ·)) (s := Multiset.ofList l)
  have h2 : ((Multiset.ofList l).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort (Multiset.ofList l) (· ≤ ·)
  exact h1.eq_of_pairwise (fun _ _ _ _ => le_antisymm) h2 h

private lemma pairwise_lt_of_le_nodup {l : List ℕ} (hle : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) :
    l.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : l[i] ≠ l[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact absurd (congrArg Fin.val this) (Nat.ne_of_lt hij)
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

private lemma pairwise_le_append {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (h₁₂ : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≤ y) :
    (l₁ ++ l₂).Pairwise (· ≤ ·) :=
  List.pairwise_append.mpr ⟨h₁, h₂, h₁₂⟩

private lemma multiset_count_one_rep_add (r : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) :
    (Multiset.replicate r 1 + Multiset.ofList l).count 1 = r := by
  rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.coe_count,
    List.count_eq_zero.mpr]
  · simp
  · intro hmem
    have := hl 1 hmem
    omega

private lemma multiset_card_rep_add (r : ℕ) (l : List ℕ) :
    (Multiset.replicate r 1 + Multiset.ofList l).card = r + l.length := by
  simp

private lemma multiset_filter_ge2_rep_add (r : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) :
    (Multiset.replicate r 1 + Multiset.ofList l).filter (fun x => 2 ≤ x) = Multiset.ofList l := by
  rw [Multiset.filter_add]
  have h1 : (Multiset.replicate r 1).filter (fun x => 2 ≤ x) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    have := Multiset.eq_of_mem_replicate ha
    omega
  have h2 : (Multiset.ofList l).filter (fun x => 2 ≤ x) = Multiset.ofList l := by
    rw [Multiset.filter_eq_self]
    intro a ha
    exact hl a ha
  rw [h1, h2, zero_add]

private lemma ge2_sort_rep_add (r : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, 2 ≤ x) (hs : l.Pairwise (· ≤ ·)) :
    ((Multiset.replicate r 1 + Multiset.ofList l).filter (fun x => 2 ≤ x)).sort (· ≤ ·) = l := by
  rw [multiset_filter_ge2_rep_add r l hl]
  exact sort_ofList_of_pairwise hs

private lemma replicate_append_eq_of_count_one {c : List ℕ}
    (hs : c.Pairwise (· ≤ ·)) (hpos : ∀ y ∈ c, 1 ≤ y) :
    List.replicate (c.count 1) 1 ++ c.filter (fun x => decide (2 ≤ x)) = c := by
  induction c with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hs
    have ha_pos : 1 ≤ a := hpos a (by simp)
    have ht_pos : ∀ y ∈ t, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have ih' := ih hs.2 ht_pos
    by_cases ha : a = 1
    · subst ha
      simp [List.count_cons_self, List.replicate_succ, ih']
    · have ha2 : 2 ≤ a := by omega
      have hc_zero : t.count 1 = 0 := by
        rw [List.count_eq_zero]
        intro h1
        have := hs.1 1 h1
        omega
      have ht_ge2 : t.filter (fun x => decide (2 ≤ x)) = t := by
        rw [List.filter_eq_self]
        intro y hy
        have := hs.1 y hy
        simp; omega
      simp [ha, hc_zero, ha2, ht_ge2]

private lemma multiset_ge2_sort_eq_filter {c : List ℕ} (hs : c.Pairwise (· ≤ ·)) :
    ((Multiset.ofList c).filter (fun x => 2 ≤ x)).sort (· ≤ ·) =
      c.filter (fun x => decide (2 ≤ x)) := by
  have h1 : (Multiset.ofList c).filter (fun x => 2 ≤ x) =
      Multiset.ofList (c.filter (fun x => decide (2 ≤ x))) := by
    induction c with
    | nil => simp
    | cons a t _ =>
      by_cases h : 2 ≤ a <;> simp [h]
  rw [h1]
  exact sort_ofList_of_pairwise (hs.sublist (List.filter_sublist))

private lemma count_one_rep_add_list (r : ℕ) (c : List ℕ) :
    (Multiset.replicate r 1 + Multiset.ofList c).count 1 = r + c.count 1 := by
  rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.coe_count]

private lemma ge2_sort_rep_add_list (r : ℕ) (c : List ℕ) (hs : c.Pairwise (· ≤ ·)) :
    ((Multiset.replicate r 1 + Multiset.ofList c).filter (fun x => 2 ≤ x)).sort (· ≤ ·) =
      c.filter (fun x => decide (2 ≤ x)) := by
  rw [Multiset.filter_add]
  have h1 : (Multiset.replicate r 1).filter (fun x => 2 ≤ x) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    have := Multiset.eq_of_mem_replicate ha
    omega
  rw [h1, zero_add]
  exact multiset_ge2_sort_eq_filter hs

/-! ### Part 1: Lower bound `Fintype.card m.Partition ≤ qOdEu (2 * m)` -/

private def doublePart (m : ℕ) (p : m.Partition) : (2 * m).Partition where
  parts := p.parts.map (· * 2)
  parts_pos := by
    intro a ha
    rcases Multiset.mem_map.mp ha with ⟨b, hb, rfl⟩
    have := p.parts_pos hb
    omega
  parts_sum := by
    rw [Multiset.sum_map_mul_right, Multiset.map_id', p.parts_sum]
    ring

private lemma doublePart_mem_QodEu (m : ℕ) (p : m.Partition) :
    doublePart m p ∈ QodEu (2 * m) := by
  simp only [QodEu, Finset.mem_filter, Finset.mem_univ, true_and, doublePart]
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    rcases Multiset.mem_map.mp h1 with ⟨b, _, hb⟩
    omega
  · have hfilt : (p.parts.map (· * 2)).filter Odd = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      rcases Multiset.mem_map.mp ha with ⟨b, _, rfl⟩
      intro ⟨k, hk⟩
      omega
    rw [hfilt]
    exact Multiset.nodup_zero
  · intro a ha _ _ hodd _
    rcases Multiset.mem_map.mp ha with ⟨b, _, rfl⟩
    rcases hodd with ⟨k, hk⟩
    omega

private lemma doublePart_injective (m : ℕ) :
    Function.Injective (fun p : m.Partition => (⟨doublePart m p, doublePart_mem_QodEu m p⟩ : QodEu (2 * m))) := by
  intro p q h
  have hparts : p.parts.map (· * 2) = q.parts.map (· * 2) :=
    congrArg (fun x : QodEu (2 * m) => x.1.parts) h
  ext1
  exact Multiset.map_injective (fun _ _ hab => by omega) hparts

private lemma card_partition_le_qOdEu (m : ℕ) :
    Fintype.card m.Partition ≤ qOdEu (2 * m) := by
  have := Fintype.card_le_of_injective _ (doublePart_injective m)
  simpa [qOdEu, Fintype.card_coe] using this

/-! ### Part 2: Decomposition of `QedOu (2 * m)` into valid triples `(d, c, s)` -/

private def dOf {m : ℕ} (p : (2 * m).Partition) : List ℕ :=
  ((p.parts.filter Even).map (· / 2)).sort (· ≤ ·)

private def cOf {m : ℕ} (p : (2 * m).Partition) : List ℕ :=
  ((p.parts.filter Odd).map (· / 2)).sort (· ≤ ·)

private def sOf {m : ℕ} (p : (2 * m).Partition) : ℕ :=
  (cOf p).length / 2

private def Valid (d c : List ℕ) (s : ℕ) : Prop :=
  d.Pairwise (· < ·) ∧
  c.Pairwise (· ≤ ·) ∧
  (∀ x ∈ d, 1 ≤ x) ∧
  (∀ y ∈ c, 1 ≤ y) ∧
  (∀ x ∈ d, ∀ y ∈ c, x ≤ y) ∧
  c.length = 2 * s

private lemma valid_of_mem {m : ℕ} {p : (2 * m).Partition} (hp : p ∈ QedOu (2 * m)) :
    Valid (dOf p) (cOf p) (sOf p) ∧ (dOf p).sum + (cOf p).sum + sOf p = m := by
  simp only [QedOu, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hno1, hnd_ev, hsep⟩ := hp
  have hd_mem : ∀ x ∈ dOf p, ∃ a ∈ p.parts, Even a ∧ x = a / 2 := by
    intro x hx
    have hx' : x ∈ (p.parts.filter Even).map (· / 2) := (Multiset.mem_sort (· ≤ ·)).mp hx
    rcases Multiset.mem_map.mp hx' with ⟨a, ha, rfl⟩
    have ha' := Multiset.mem_filter.mp ha
    exact ⟨a, ha'.1, ha'.2, rfl⟩
  have hc_mem : ∀ y ∈ cOf p, ∃ b ∈ p.parts, Odd b ∧ y = b / 2 := by
    intro y hy
    have hy' : y ∈ (p.parts.filter Odd).map (· / 2) := (Multiset.mem_sort (· ≤ ·)).mp hy
    rcases Multiset.mem_map.mp hy' with ⟨b, hb, rfl⟩
    have hb' := Multiset.mem_filter.mp hb
    exact ⟨b, hb'.1, hb'.2, rfl⟩
  have hd_nd : (dOf p).Nodup := by
    rw [dOf, ← Multiset.coe_nodup, Multiset.sort_eq]
    exact Multiset.Nodup.map_on (by
      intro a ha b hb hab
      have hae : Even a := (Multiset.mem_filter.mp ha).2
      have hbe : Even b := (Multiset.mem_filter.mp hb).2
      rcases hae with ⟨ka, rfl⟩
      rcases hbe with ⟨kb, rfl⟩
      omega) hnd_ev
  have hd_le : (dOf p).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
  have hd_lt : (dOf p).Pairwise (· < ·) := pairwise_lt_of_le_nodup hd_le hd_nd
  have hc_le : (cOf p).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
  have hd_pos : ∀ x ∈ dOf p, 1 ≤ x := by
    intro x hx
    rcases hd_mem x hx with ⟨a, ha, ⟨k, rfl⟩, rfl⟩
    have hpos := p.parts_pos ha
    omega
  have hc_pos : ∀ y ∈ cOf p, 1 ≤ y := by
    intro y hy
    rcases hc_mem y hy with ⟨b, hb, ⟨k, rfl⟩, rfl⟩
    have hpos := p.parts_pos hb
    have hne1 : 2 * k + 1 ≠ 1 := fun h => hno1 (h ▸ hb)
    omega
  have hxy : ∀ x ∈ dOf p, ∀ y ∈ cOf p, x ≤ y := by
    intro x hx y hy
    rcases hd_mem x hx with ⟨a, ha, hae, rfl⟩
    rcases hc_mem y hy with ⟨b, hb, hbo, rfl⟩
    have hlt := hsep a ha b hb hae hbo
    rcases hae with ⟨ka, rfl⟩
    rcases hbo with ⟨kb, rfl⟩
    omega
  have hsum_ev : ((p.parts.filter Even).sum) = 2 * (dOf p).sum := by
    have hs_eq : (dOf p).sum = ((p.parts.filter Even).map (· / 2)).sum := by
      rw [dOf, ← Multiset.sum_coe, Multiset.sort_eq]
    rw [hs_eq, ← Multiset.sum_map_mul_left]
    congr 1
    calc p.parts.filter Even
        = (p.parts.filter Even).map id := (Multiset.map_id _).symm
      _ = (p.parts.filter Even).map (fun a => 2 * (a / 2)) := by
          refine Multiset.map_congr rfl fun a ha => ?_
          rcases (Multiset.mem_filter.mp ha).2 with ⟨k, rfl⟩
          simp only [id]; omega
  have hsum_od : ((p.parts.filter Odd).sum) = 2 * (cOf p).sum + (cOf p).length := by
    have hs_eq : (cOf p).sum = ((p.parts.filter Odd).map (· / 2)).sum := by
      rw [cOf, ← Multiset.sum_coe, Multiset.sort_eq]
    have hl_eq : (cOf p).length = (p.parts.filter Odd).card := by
      rw [cOf, Multiset.length_sort, Multiset.card_map]
    rw [hs_eq, hl_eq]
    have hstep : ∀ s : Multiset ℕ, (∀ b ∈ s, Odd b) →
        s.sum = 2 * (s.map (· / 2)).sum + s.card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a t ih =>
        intro h
        have ha : Odd a := h a (by simp)
        have ht : ∀ b ∈ t, Odd b := fun b hb => h b (by simp [hb])
        have ih' := ih ht
        rcases ha with ⟨k, rfl⟩
        simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.card_cons]
        omega
    exact hstep _ (fun b hb => (Multiset.mem_filter.mp hb).2)
  have hsplit : (p.parts.filter Even) + (p.parts.filter Odd) = p.parts := by
    have hcompl : (p.parts.filter Odd) = p.parts.filter (fun x => ¬ Even x) := by
      apply Multiset.filter_congr
      intro x _
      exact Nat.not_even_iff_odd.symm
    rw [hcompl]
    exact Multiset.filter_add_not Even p.parts
  have htot : 2 * (dOf p).sum + (2 * (cOf p).sum + (cOf p).length) = 2 * m := by
    rw [← hsum_ev, ← hsum_od, ← Multiset.sum_add, hsplit, p.parts_sum]
  exact ⟨⟨hd_lt, hc_le, hd_pos, hc_pos, hxy, by simp [sOf]; omega⟩, by simp [sOf]; omega⟩

private lemma eq_of_dcs_eq {m : ℕ} {p q : (2 * m).Partition}
    (hd : dOf p = dOf q) (hc : cOf p = cOf q) : p = q := by
  have hrec_ev : ∀ r : (2 * m).Partition, r.parts.filter Even = (dOf r).map (· * 2) := by
    intro r
    have h1 : Multiset.ofList ((dOf r).map (· * 2)) =
        ((r.parts.filter Even).map (· / 2)).map (· * 2) := by
      show Multiset.map (· * 2) (Multiset.ofList (dOf r)) = _
      rw [dOf, Multiset.sort_eq]
    rw [Multiset.map_map] at h1
    calc r.parts.filter Even
        = (r.parts.filter Even).map id := (Multiset.map_id _).symm
      _ = (r.parts.filter Even).map ((· * 2) ∘ (· / 2)) := by
          refine Multiset.map_congr rfl fun a ha => ?_
          rcases (Multiset.mem_filter.mp ha).2 with ⟨k, rfl⟩
          simp [Function.comp]; omega
      _ = Multiset.ofList ((dOf r).map (· * 2)) := h1.symm
  have hrec_od : ∀ r : (2 * m).Partition, r.parts.filter Odd = (cOf r).map (fun x => 2 * x + 1) := by
    intro r
    have h1 : Multiset.ofList ((cOf r).map (fun x => 2 * x + 1)) =
        ((r.parts.filter Odd).map (· / 2)).map (fun x => 2 * x + 1) := by
      show Multiset.map (fun x => 2 * x + 1) (Multiset.ofList (cOf r)) = _
      rw [cOf, Multiset.sort_eq]
    rw [Multiset.map_map] at h1
    calc r.parts.filter Odd
        = (r.parts.filter Odd).map id := (Multiset.map_id _).symm
      _ = (r.parts.filter Odd).map ((fun x => 2 * x + 1) ∘ (· / 2)) := by
          refine Multiset.map_congr rfl fun b hb => ?_
          rcases (Multiset.mem_filter.mp hb).2 with ⟨k, rfl⟩
          simp [Function.comp]; omega
      _ = Multiset.ofList ((cOf r).map (fun x => 2 * x + 1)) := h1.symm
  have hsplit : ∀ r : (2 * m).Partition,
      r.parts = r.parts.filter Even + r.parts.filter Odd := by
    intro r
    have hcompl : (r.parts.filter Odd) = r.parts.filter (fun x => ¬ Even x) := by
      apply Multiset.filter_congr
      intro x _
      exact Nat.not_even_iff_odd.symm
    rw [hcompl]
    exact (Multiset.filter_add_not Even r.parts).symm
  ext1
  rw [hsplit p, hsplit q, hrec_ev p, hrec_ev q, hrec_od p, hrec_od q, hd, hc]

/-! ### Part 3: Explicit 4-branch injection `phiParts` and left inverse `psiParts` -/

private def phiParts (d c : List ℕ) (s : ℕ) : Multiset ℕ :=
  match d with
  | 1 :: 2 :: e2 :: rest =>
    Multiset.replicate s 1 + Multiset.ofList ((2 :: 2 :: (e2 - 1) :: rest) ++ c)
  | 1 :: e0 :: e1 :: rest =>
    Multiset.replicate (s + 2 * (2 + rest.length) - 1) 1 +
      Multiset.ofList (((e0 - 1) :: (e1 - 1) :: rest.map (· - 2)) ++ c)
  | _ =>
    Multiset.replicate s 1 + Multiset.ofList (d ++ c)

private def psiParts (μ : Multiset ℕ) : List ℕ × List ℕ × ℕ :=
  let m1 := μ.count 1
  let l := μ.card
  let ge2 := (μ.filter (fun x => 2 ≤ x)).sort (· ≤ ·)
  if 3 * m1 ≤ l then
    let s := m1
    let prefLen := ge2.length - 2 * s
    let pref := ge2.take prefLen
    let c := ge2.drop prefLen
    if pref.Nodup then
      (pref, c, s)
    else
      match pref with
      | _ :: _ :: x :: rest => (1 :: 2 :: (x + 1) :: rest, c, s)
      | _ => ([], [], 0)
  else if l % 3 = 0 then
    let s := l / 3
    ([], List.replicate (m1 - s) 1 ++ ge2, s)
  else if l % 3 = 1 then
    let s := l / 3
    if s + 2 ≤ m1 then
      ([1], List.replicate (m1 - s - 1) 1 ++ ge2, s)
    else
      ([1], ge2, s)
  else
    let t := l / 3
    if m1 = t + 1 then
      ([1, ge2.headD 0], ge2.tail, t)
    else
      let k := m1 - t
      let s := t + 1 - k
      let x := ge2.take k
      let c := ge2.drop k
      match x with
      | x0 :: x1 :: rest => (1 :: (x0 + 1) :: (x1 + 1) :: rest.map (· + 2), c, s)
      | _ => ([], [], 0)

private lemma phiParts_eq_default {d c : List ℕ} {s : ℕ}
    (h1 : ∀ e2 rest, d ≠ 1 :: 2 :: e2 :: rest)
    (h2 : ∀ e0 e1 rest, d ≠ 1 :: e0 :: e1 :: rest) :
    phiParts d c s = Multiset.replicate s 1 + Multiset.ofList (d ++ c) := by
  cases d with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [phiParts]
    | cons b u =>
      cases u with
      | nil => simp [phiParts]
      | cons e rest =>
        by_cases ha : a = 1
        · subst ha
          by_cases hb : b = 2
          · subst hb; exact absurd rfl (h1 e rest)
          · exact absurd rfl (h2 b e rest)
        · simp [phiParts]

private lemma list_sum_map_sub_two {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    (l.map (· - 2)).sum + 2 * l.length = l.sum := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    have hr : 2 ≤ r := hl r (by simp)
    have hrs := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma phiParts_pos {d c : List ℕ} {s : ℕ} (hv : Valid d c s) :
    ∀ a ∈ phiParts d c s, 0 < a := by
  obtain ⟨hd_lt, _, hd_pos, hc_pos, _, _⟩ := hv
  by_cases h_eq2 : ∃ e2 rest, d = 1 :: 2 :: e2 :: rest
  · rcases h_eq2 with ⟨e2, rest, rfl⟩
    simp only [phiParts, Multiset.mem_add, Multiset.mem_coe, List.mem_append, List.mem_cons]
    have he2 : 3 ≤ e2 := by
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).1 e2 (by simp)
      omega
    rintro a (ha | ((rfl | rfl | rfl | hr) | hc))
    · have := Multiset.eq_of_mem_replicate ha; omega
    · omega
    · omega
    · omega
    · have := hd_pos a (by simp [hr]); omega
    · have := hc_pos a hc; omega
  · by_cases h_ge3 : ∃ e0 e1 rest, d = 1 :: e0 :: e1 :: rest
    · rcases h_ge3 with ⟨e0, e1, rest, rfl⟩
      have he0_ne2 : e0 ≠ 2 := fun h => h_eq2 ⟨e1, rest, by rw [h]⟩
      have h1_lt : 1 < e0 := (List.pairwise_cons.mp hd_lt).1 e0 (by simp)
      have he0_lt_e1 : e0 < e1 :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).1 e1 (by simp)
      have hrest_ge5 : ∀ x ∈ rest, 5 ≤ x := by
        intro x hx
        have := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).2).1 x hx
        omega
      simp only [phiParts, Multiset.mem_add, Multiset.mem_coe, List.mem_append,
        List.mem_cons, List.mem_map]
      rintro a (ha | ((rfl | rfl | ⟨x, hx, rfl⟩) | hc))
      · have := Multiset.eq_of_mem_replicate ha; omega
      · omega
      · omega
      · have := hrest_ge5 x hx; omega
      · have := hc_pos a hc; omega
    · rw [phiParts_eq_default (fun e2 rest h => h_eq2 ⟨e2, rest, h⟩)
        (fun e0 e1 rest h => h_ge3 ⟨e0, e1, rest, h⟩)]
      simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_append]
      rintro a (ha | (hd | hc))
      · have := Multiset.eq_of_mem_replicate ha; omega
      · have := hd_pos a hd; omega
      · have := hc_pos a hc; omega

private lemma phiParts_sum {d c : List ℕ} {s : ℕ} (hv : Valid d c s) :
    (phiParts d c s).sum = d.sum + c.sum + s := by
  obtain ⟨hd_lt, _, _, _, _, _⟩ := hv
  by_cases h_eq2 : ∃ e2 rest, d = 1 :: 2 :: e2 :: rest
  · rcases h_eq2 with ⟨e2, rest, rfl⟩
    have he2 : 3 ≤ e2 := by
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).1 e2 (by simp)
      omega
    simp only [phiParts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
      Multiset.sum_coe, List.sum_append, List.sum_cons]
    omega
  · by_cases h_ge3 : ∃ e0 e1 rest, d = 1 :: e0 :: e1 :: rest
    · rcases h_ge3 with ⟨e0, e1, rest, rfl⟩
      have he0_ne2 : e0 ≠ 2 := fun h => h_eq2 ⟨e1, rest, by rw [h]⟩
      have h1_lt : 1 < e0 := (List.pairwise_cons.mp hd_lt).1 e0 (by simp)
      have he0_lt_e1 : e0 < e1 :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).1 e1 (by simp)
      have hrest_ge2 : ∀ x ∈ rest, 2 ≤ x := by
        intro x hx
        have := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).2).1 x hx
        omega
      have hmap_sum := list_sum_map_sub_two hrest_ge2
      simp only [phiParts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        Multiset.sum_coe, List.sum_append, List.sum_cons]
      omega
    · rw [phiParts_eq_default (fun e2 rest h => h_eq2 ⟨e2, rest, h⟩)
        (fun e0 e1 rest h => h_ge3 ⟨e0, e1, rest, h⟩)]
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        Multiset.sum_coe, List.sum_append]
      omega

private lemma psiParts_default_not_mem_one {d c : List ℕ} {s : ℕ}
    (hv : Valid d c s) (h1d : 1 ∉ d) :
    psiParts (Multiset.replicate s 1 + Multiset.ofList (d ++ c)) = (d, c, s) := by
  obtain ⟨hd_lt, hc_le, hd_pos, hc_pos, hxy, hclen⟩ := hv
  have hd_le : d.Pairwise (· ≤ ·) := hd_lt.imp le_of_lt
  have hd_ge2 : ∀ x ∈ d, 2 ≤ x := by
    intro x hx
    have h1 := hd_pos x hx
    have hne : x ≠ 1 := fun h => h1d (h ▸ hx)
    omega
  by_cases h1c : 1 ∈ c
  · have hd_nil : d = [] := by
      cases d with
      | nil => rfl
      | cons a t =>
        have hle1 := hxy a (by simp) 1 h1c
        have hge2 := hd_ge2 a (by simp)
        omega
    subst hd_nil
    simp only [List.nil_append]
    have hm1 : (Multiset.replicate s 1 + Multiset.ofList c).count 1 = s + c.count 1 :=
      count_one_rep_add_list s c
    have hl : (Multiset.replicate s 1 + Multiset.ofList c).card = 3 * s := by
      rw [multiset_card_rep_add, hclen]; omega
    have hc1_pos : 1 ≤ c.count 1 := List.count_pos_iff.mpr h1c
    have hcond : ¬ (3 * (s + c.count 1) ≤ 3 * s) := by omega
    have hge2 : ((Multiset.replicate s 1 + Multiset.ofList c).filter (fun x => 2 ≤ x)).sort
        (· ≤ ·) = c.filter (fun x => decide (2 ≤ x)) := ge2_sort_rep_add_list s c hc_le
    simp only [psiParts, hm1, hl, hcond, if_false, hge2]
    have hmod : 3 * s % 3 = 0 := by omega
    have hdiv : 3 * s / 3 = s := by omega
    simp only [hmod, if_true, hdiv, Nat.add_sub_cancel_left]
    rw [replicate_append_eq_of_count_one hc_le hc_pos]
  · have hdc_ge2 : ∀ x ∈ d ++ c, 2 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hd | hc
      · exact hd_ge2 x hd
      · have := hc_pos x hc
        have : x ≠ 1 := fun h => h1c (h ▸ hc)
        omega
    have hdc_le : (d ++ c).Pairwise (· ≤ ·) := pairwise_le_append hd_le hc_le hxy
    have hm1 : (Multiset.replicate s 1 + Multiset.ofList (d ++ c)).count 1 = s :=
      multiset_count_one_rep_add s (d ++ c) hdc_ge2
    have hl : (Multiset.replicate s 1 + Multiset.ofList (d ++ c)).card =
        s + (d.length + c.length) := by
      rw [multiset_card_rep_add, List.length_append]
    have hge2 : ((Multiset.replicate s 1 + Multiset.ofList (d ++ c)).filter (fun x => 2 ≤ x)).sort
        (· ≤ ·) = d ++ c := ge2_sort_rep_add s (d ++ c) hdc_ge2 hdc_le
    have hcond : 3 * s ≤ s + (d.length + c.length) := by omega
    have hplen : (d ++ c).length - 2 * s = d.length := by
      rw [List.length_append, hclen]; omega
    simp only [psiParts, hm1, hl, hcond, if_true, hge2, hplen, List.take_left, List.drop_left,
      hd_lt.nodup]

private lemma psiParts_phiParts {d c : List ℕ} {s : ℕ} (hv : Valid d c s) :
    psiParts (phiParts d c s) = (d, c, s) := by
  by_cases h_eq2 : ∃ e2 rest, d = 1 :: 2 :: e2 :: rest
  · -- Branch S2_eq2
    rcases h_eq2 with ⟨e2, rest, rfl⟩
    obtain ⟨hd_lt, hc_le, hd_pos, hc_pos, hxy, hclen⟩ := hv
    have he2_ge3 : 3 ≤ e2 := by
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).1 e2 (by simp)
      omega
    have hrest_gt : ∀ x ∈ rest, e2 < x := by
      intro x hx
      exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).2).1 x hx
    have hrest_lt : rest.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).2).2
    let pref := 2 :: 2 :: (e2 - 1) :: rest
    have hpref_ge2 : ∀ x ∈ pref, 2 ≤ x := by
      intro x hx
      simp only [pref, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hr
      · omega
      · omega
      · omega
      · have := hrest_gt x hr; omega
    have hc_ge3 : ∀ y ∈ c, 3 ≤ y := by
      intro y hy
      have := hxy e2 (by simp) y hy
      omega
    have hL_ge2 : ∀ x ∈ pref ++ c, 2 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hp | hc
      · exact hpref_ge2 x hp
      · have := hc_ge3 x hc; omega
    have hpref_le : pref.Pairwise (· ≤ ·) := by
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hrest_lt.imp le_of_lt⟩⟩⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hr
        · omega
        · omega
        · have := hrest_gt x hr; omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hr
        · omega
        · have := hrest_gt x hr; omega
      · intro x hx
        have := hrest_gt x hx; omega
    have hpref_c : ∀ x ∈ pref, ∀ y ∈ c, x ≤ y := by
      intro x hx y hy
      simp only [pref, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hr
      · have := hc_ge3 y hy; omega
      · have := hc_ge3 y hy; omega
      · have := hxy e2 (by simp) y hy; omega
      · exact hxy x (by simp [hr]) y hy
    have hL_le : (pref ++ c).Pairwise (· ≤ ·) := pairwise_le_append hpref_le hc_le hpref_c
    have hm1 : (Multiset.replicate s 1 + Multiset.ofList (pref ++ c)).count 1 = s :=
      multiset_count_one_rep_add s (pref ++ c) hL_ge2
    have hl : (Multiset.replicate s 1 + Multiset.ofList (pref ++ c)).card =
        s + (pref.length + c.length) := by
      rw [multiset_card_rep_add, List.length_append]
    have hge2 : ((Multiset.replicate s 1 + Multiset.ofList (pref ++ c)).filter
        (fun x => 2 ≤ x)).sort (· ≤ ·) = pref ++ c :=
      ge2_sort_rep_add s (pref ++ c) hL_ge2 hL_le
    have hcond : 3 * s ≤ s + (pref.length + c.length) := by omega
    have hplen : (pref ++ c).length - 2 * s = pref.length := by
      rw [List.length_append, hclen]; omega
    have hnot_nd : ¬ pref.Nodup := by
      simp [pref, List.nodup_cons]
    have he2_rec : e2 - 1 + 1 = e2 := by omega
    simp only [phiParts, psiParts, show 2 :: 2 :: (e2 - 1) :: rest = pref from rfl,
      hm1, hl, hcond, if_true, hge2, hplen, List.take_left, List.drop_left, hnot_nd, if_false,
      pref, he2_rec]
  · by_cases h_ge3 : ∃ e0 e1 rest, d = 1 :: e0 :: e1 :: rest
    · -- Branch S2_ge3
      rcases h_ge3 with ⟨e0, e1, rest, rfl⟩
      have he0_ne2 : e0 ≠ 2 := fun h => h_eq2 ⟨e1, rest, by rw [h]⟩
      obtain ⟨hd_lt, hc_le, hd_pos, hc_pos, hxy, hclen⟩ := hv
      have h1_lt : 1 < e0 := (List.pairwise_cons.mp hd_lt).1 e0 (by simp)
      have he0_ge3 : 3 ≤ e0 := by omega
      have he0_lt_e1 : e0 < e1 :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).1 e1 (by simp)
      have hrest_gt : ∀ x ∈ rest, e1 < x := by
        intro x hx
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).2).1 x hx
      have hrest_lt : rest.Pairwise (· < ·) :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hd_lt).2).2).2
      let k := 2 + rest.length
      let sh := (e0 - 1) :: (e1 - 1) :: rest.map (· - 2)
      have hsh_len : sh.length = k := by simp [sh, k]; omega
      have hsh_ge2 : ∀ x ∈ sh, 2 ≤ x := by
        intro x hx
        simp only [sh, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨r, hr, rfl⟩
        · omega
        · omega
        · have := hrest_gt r hr; omega
      have hc_ge4 : ∀ y ∈ c, 4 ≤ y := by
        intro y hy
        have := hxy e1 (by simp) y hy
        omega
      have hL_ge2 : ∀ x ∈ sh ++ c, 2 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with hs | hc
        · exact hsh_ge2 x hs
        · have := hc_ge4 x hc; omega
      have hmap_le : (rest.map (· - 2)).Pairwise (· ≤ ·) := by
        rw [List.pairwise_map]
        exact hrest_lt.imp (fun h => by omega)
      have hsh_le : sh.Pairwise (· ≤ ·) := by
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hmap_le⟩⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨r, hr, rfl⟩
          · omega
          · have := hrest_gt r hr; omega
        · intro x hx
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          have := hrest_gt r hr; omega
      have hsh_c : ∀ x ∈ sh, ∀ y ∈ c, x ≤ y := by
        intro x hx y hy
        simp only [sh, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨r, hr, rfl⟩
        · have := hxy e0 (by simp) y hy; omega
        · have := hxy e1 (by simp) y hy; omega
        · have := hxy r (by simp [hr]) y hy; omega
      have hL_le : (sh ++ c).Pairwise (· ≤ ·) := pairwise_le_append hsh_le hc_le hsh_c
      have hm1 : (Multiset.replicate (s + 2 * k - 1) 1 + Multiset.ofList (sh ++ c)).count 1 =
          s + 2 * k - 1 := multiset_count_one_rep_add _ (sh ++ c) hL_ge2
      have hl : (Multiset.replicate (s + 2 * k - 1) 1 + Multiset.ofList (sh ++ c)).card =
          3 * (s + k - 1) + 2 := by
        rw [multiset_card_rep_add, List.length_append, hsh_len, hclen]; omega
      have hge2 : ((Multiset.replicate (s + 2 * k - 1) 1 + Multiset.ofList (sh ++ c)).filter
          (fun x => 2 ≤ x)).sort (· ≤ ·) = sh ++ c :=
        ge2_sort_rep_add _ (sh ++ c) hL_ge2 hL_le
      have hnot_le : ¬ (3 * (s + 2 * k - 1) ≤ 3 * (s + k - 1) + 2) := by omega
      have hmod0 : ¬ ((3 * (s + k - 1) + 2) % 3 = 0) := by omega
      have hmod1 : ¬ ((3 * (s + k - 1) + 2) % 3 = 1) := by omega
      have hdiv : (3 * (s + k - 1) + 2) / 3 = s + k - 1 := by omega
      have hm1_ne : s + 2 * k - 1 ≠ s + k - 1 + 1 := by omega
      have hk_rec : s + 2 * k - 1 - (s + k - 1) = k := by omega
      have hs_rec : s + k - 1 + 1 - k = s := by omega
      have hphi_eq : phiParts (1 :: e0 :: e1 :: rest) c s =
          Multiset.replicate (s + 2 * k - 1) 1 + Multiset.ofList (sh ++ c) := by
        simp [phiParts, k, sh]
      rw [hphi_eq]
      simp only [psiParts, hm1, hl, hnot_le, if_false, hmod0, hmod1, hdiv, hm1_ne, hge2,
        hk_rec, hs_rec]
      have htake : (sh ++ c).take k = sh := by rw [← hsh_len, List.take_left]
      have hdrop : (sh ++ c).drop k = c := by rw [← hsh_len, List.drop_left]
      rw [htake, hdrop]
      have hmap_id : (rest.map (· - 2)).map (· + 2) = rest := by
        rw [List.map_map]
        calc rest.map ((· + 2) ∘ (· - 2))
            = rest.map id := List.map_congr_left fun r hr => by
                have := hrest_gt r hr; simp [Function.comp]; omega
          _ = rest := List.map_id rest
      have he0_rec : e0 - 1 + 1 = e0 := by omega
      have he1_rec : e1 - 1 + 1 = e1 := by omega
      simp [sh, he0_rec, he1_rec, hmap_id]
    · -- Branch S0 or S1
      rw [phiParts_eq_default
        (fun e2 rest h => h_eq2 ⟨e2, rest, h⟩)
        (fun e0 e1 rest h => h_ge3 ⟨e0, e1, rest, h⟩)]
      by_cases h1d : 1 ∈ d
      · -- Branch S1: d = [1] or d = [1, e1] with e1 ≥ 2
        obtain ⟨hd_lt, hc_le, hd_pos, hc_pos, hxy, hclen⟩ := hv
        have hd_cases : d = [1] ∨ ∃ e1, 2 ≤ e1 ∧ d = [1, e1] := by
          cases d with
          | nil => simp at h1d
          | cons a t =>
            have ha1 : a = 1 := by
              rcases List.mem_cons.mp h1d with rfl | ht
              · rfl
              · have h1 := (List.pairwise_cons.mp hd_lt).1 1 ht
                have h2 := hd_pos a (by simp)
                omega
            subst ha1
            cases t with
            | nil => left; rfl
            | cons e1 u =>
              cases u with
              | nil =>
                right
                refine ⟨e1, ?_, rfl⟩
                have := (List.pairwise_cons.mp hd_lt).1 e1 (by simp)
                omega
              | cons e2 rest =>
                exfalso
                by_cases he : e1 = 2
                · exact h_eq2 ⟨e2, rest, by rw [he]⟩
                · exact h_ge3 ⟨e1, e2, rest, rfl⟩
        rcases hd_cases with rfl | ⟨e1, he1_ge2, rfl⟩
        · -- Subcase d = [1]
          have hrew : Multiset.replicate s 1 + Multiset.ofList ([1] ++ c) =
              Multiset.replicate (s + 1) 1 + Multiset.ofList c := by
            rw [List.singleton_append, Multiset.replicate_succ]
            change Multiset.replicate s 1 + (1 ::ₘ Multiset.ofList c) =
              (1 ::ₘ Multiset.replicate s 1) + Multiset.ofList c
            rw [Multiset.add_cons, Multiset.cons_add]
          have hm1 : (Multiset.replicate s 1 + Multiset.ofList ([1] ++ c)).count 1 =
              s + 1 + c.count 1 := by
            rw [hrew]; exact count_one_rep_add_list (s + 1) c
          have hl : (Multiset.replicate s 1 + Multiset.ofList ([1] ++ c)).card = 3 * s + 1 := by
            rw [multiset_card_rep_add, List.length_append, List.length_singleton, hclen]; omega
          have hge2 : ((Multiset.replicate s 1 + Multiset.ofList ([1] ++ c)).filter
              (fun x => 2 ≤ x)).sort (· ≤ ·) = c.filter (fun x => decide (2 ≤ x)) := by
            rw [hrew]; exact ge2_sort_rep_add_list (s + 1) c hc_le
          have hnot_le : ¬ (3 * (s + 1 + c.count 1) ≤ 3 * s + 1) := by omega
          have hmod1 : (3 * s + 1) % 3 = 1 := by omega
          have hdiv : (3 * s + 1) / 3 = s := by omega
          simp only [psiParts, hm1, hl, hnot_le, if_false, hmod1, one_ne_zero, if_true, hdiv, hge2]
          by_cases hc1 : 1 ≤ c.count 1
          · have hs2 : s + 2 ≤ s + 1 + c.count 1 := by omega
            simp only [hs2, if_true, show s + 1 + c.count 1 - s - 1 = c.count 1 by omega]
            rw [replicate_append_eq_of_count_one hc_le hc_pos]
          · have hs2 : ¬ (s + 2 ≤ s + 1 + c.count 1) := by omega
            have hc1_eq : c.count 1 = 0 := by omega
            have hcf : c.filter (fun x => decide (2 ≤ x)) = c := by
              have h := replicate_append_eq_of_count_one hc_le hc_pos
              rw [hc1_eq] at h
              simpa using h
            simp only [hs2, if_false, hcf]
        · -- Subcase d = [1, e1], e1 ≥ 2
          have h1c : 1 ∉ c := by
            intro h
            have := hxy e1 (by simp) 1 h
            omega
          have hL_ge2 : ∀ x ∈ e1 :: c, 2 ≤ x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hc
            · omega
            · have := hc_pos x hc
              have : x ≠ 1 := fun h => h1c (h ▸ hc)
              omega
          have hL_le : (e1 :: c).Pairwise (· ≤ ·) :=
            List.pairwise_cons.mpr ⟨fun y hy => hxy e1 (by simp) y hy, hc_le⟩
          have hrew : Multiset.replicate s 1 + Multiset.ofList ([1, e1] ++ c) =
              Multiset.replicate (s + 1) 1 + Multiset.ofList (e1 :: c) := by
            rw [show [1, e1] ++ c = 1 :: e1 :: c from rfl, Multiset.replicate_succ]
            change Multiset.replicate s 1 + (1 ::ₘ Multiset.ofList (e1 :: c)) =
              (1 ::ₘ Multiset.replicate s 1) + Multiset.ofList (e1 :: c)
            rw [Multiset.add_cons, Multiset.cons_add]
          rw [hrew]
          have hm1 : (Multiset.replicate (s + 1) 1 + Multiset.ofList (e1 :: c)).count 1 = s + 1 :=
            multiset_count_one_rep_add (s + 1) (e1 :: c) hL_ge2
          have hl : (Multiset.replicate (s + 1) 1 + Multiset.ofList (e1 :: c)).card =
              3 * s + 2 := by
            rw [multiset_card_rep_add, List.length_cons, hclen]; omega
          have hge2 : ((Multiset.replicate (s + 1) 1 + Multiset.ofList (e1 :: c)).filter
              (fun x => 2 ≤ x)).sort (· ≤ ·) = e1 :: c :=
            ge2_sort_rep_add (s + 1) (e1 :: c) hL_ge2 hL_le
          have hnot_le : ¬ (3 * (s + 1) ≤ 3 * s + 2) := by omega
          have hmod0 : ¬ ((3 * s + 2) % 3 = 0) := by omega
          have hmod1 : ¬ ((3 * s + 2) % 3 = 1) := by omega
          have hdiv : (3 * s + 2) / 3 = s := by omega
          simp only [psiParts, hm1, hl, hnot_le, if_false, hmod0, hmod1, hdiv, if_true, hge2,
            List.headD_cons, List.tail_cons]
      · -- Branch S0
        exact psiParts_default_not_mem_one hv h1d

/-! ### Part 4: Missed witness `witnessParts m` for every `m ≥ 4` -/

private def witnessParts (m : ℕ) : Multiset ℕ :=
  if m % 2 = 0 then {m / 2, m / 2}
  else if m = 5 then {1, 1, 1, 1, 1}
  else if m = 7 then {1, 1, 1, 2, 2}
  else {3, (m - 3) / 2, (m - 3) / 2}

private def witnessPart {m : ℕ} (hm : 4 ≤ m) : m.Partition where
  parts := witnessParts m
  parts_pos := by
    unfold witnessParts
    split_ifs with h1 h2 h3
    · intro ha; simp at ha; omega
    · intro ha; simp at ha; omega
    · intro ha; simp at ha; omega
    · intro ha; simp at ha; omega
  parts_sum := by
    unfold witnessParts
    split_ifs with h1 h2 h3
    · simp; omega
    · subst h2; decide
    · subst h3; decide
    · simp; omega

private lemma witness_not_in_image {m : ℕ} (hm : 4 ≤ m) {d c : List ℕ} {s : ℕ}
    (hv : Valid d c s) : phiParts d c s ≠ witnessParts m := by
  intro heq
  have hrec : psiParts (witnessParts m) = (d, c, s) := by
    rw [← heq]
    exact psiParts_phiParts hv
  unfold witnessParts at hrec
  split_ifs at hrec with h1 h2 h3
  · -- m even, witness = {a, a} with a = m/2 ≥ 2
    set a := m / 2
    have ha : 2 ≤ a := by omega
    have hsort : (({a, a} : Multiset ℕ).filter (fun x => 2 ≤ x)).sort (· ≤ ·) = [a, a] := by
      have : ({a, a} : Multiset ℕ) = Multiset.ofList [a, a] := by rfl
      rw [this]
      exact ge2_sort_rep_add 0 [a, a] (by intro x hx; simp at hx; omega) (by simp)
    have hm1 : ({a, a} : Multiset ℕ).count 1 = 0 := by
      rw [Multiset.count_eq_zero]; simp; omega
    have hcard : ({a, a} : Multiset ℕ).card = 2 := by simp
    simp only [psiParts, hm1, hcard, show 3 * 0 ≤ 2 by omega, if_true, hsort,
      List.length_cons, List.length_nil, Nat.mul_zero, Nat.sub_zero, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero,
      show ¬ ([a, a] : List ℕ).Nodup by simp [List.nodup_cons], if_false] at hrec
    have hd_nil : d = [] := (Prod.mk.inj hrec).1.symm
    have hc_nil : c = [] := (Prod.mk.inj (Prod.mk.inj hrec).2).1.symm
    have hs_z : s = 0 := (Prod.mk.inj (Prod.mk.inj hrec).2).2.symm
    rw [hd_nil, hc_nil, hs_z] at heq
    have hcard2 := congrArg Multiset.card heq
    simp [phiParts, witnessParts, h1] at hcard2
  · -- m = 5, witness = {1, 1, 1, 1, 1}
    subst h2
    have hm1 : ({1, 1, 1, 1, 1} : Multiset ℕ).count 1 = 5 := by decide
    have hcard : ({1, 1, 1, 1, 1} : Multiset ℕ).card = 5 := by decide
    have hsort : (({1, 1, 1, 1, 1} : Multiset ℕ).filter (fun x => 2 ≤ x)).sort (· ≤ ·) = [] := by
      have : ({1, 1, 1, 1, 1} : Multiset ℕ).filter (fun x => 2 ≤ x) = 0 := by decide
      rw [this]; exact Multiset.sort_zero _
    simp only [psiParts, hm1, hcard, hsort,
      show ¬ (3 * 5 ≤ 5) by omega, if_false,
      show ¬ (5 % 3 = 0) by omega,
      show ¬ (5 % 3 = 1) by omega,
      show 5 / 3 = 1 by omega,
      show ¬ (5 = 1 + 1) by omega,
      List.take_nil, List.drop_nil] at hrec
    have hd_nil : d = [] := (Prod.mk.inj hrec).1.symm
    have hc_nil : c = [] := (Prod.mk.inj (Prod.mk.inj hrec).2).1.symm
    have hs_z : s = 0 := (Prod.mk.inj (Prod.mk.inj hrec).2).2.symm
    rw [hd_nil, hc_nil, hs_z] at heq
    have hcard2 := congrArg Multiset.card heq
    simp [phiParts, witnessParts] at hcard2
  · -- m = 7, witness = {1, 1, 1, 2, 2}
    subst h3
    have hm1 : ({1, 1, 1, 2, 2} : Multiset ℕ).count 1 = 3 := by decide
    have hcard : ({1, 1, 1, 2, 2} : Multiset ℕ).card = 5 := by decide
    have hsort : (({1, 1, 1, 2, 2} : Multiset ℕ).filter (fun x => 2 ≤ x)).sort (· ≤ ·) = [2, 2] := by
      have : ({1, 1, 1, 2, 2} : Multiset ℕ) = Multiset.replicate 3 1 + Multiset.ofList [2, 2] := by
        decide
      rw [this]
      exact ge2_sort_rep_add 3 [2, 2] (by intro x hx; simp at hx; omega) (by simp)
    simp only [psiParts, hm1, hcard, hsort,
      show ¬ (3 * 3 ≤ 5) by omega, if_false,
      show ¬ (5 % 3 = 0) by omega,
      show ¬ (5 % 3 = 1) by omega,
      show 5 / 3 = 1 by omega,
      show ¬ (3 = 1 + 1) by omega,
      show 3 - 1 = 2 by omega,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.map_nil] at hrec
    have hd_eq : d = [1, 3, 3] := (Prod.mk.inj hrec).1.symm
    have hnd := hv.1
    rw [hd_eq] at hnd
    simp at hnd
  · -- m odd, m ≥ 9, witness = {3, a, a} with a = (m - 3)/2 ≥ 3
    set a := (m - 3) / 2
    have ha : 3 ≤ a := by omega
    have hsort : (({3, a, a} : Multiset ℕ).filter (fun x => 2 ≤ x)).sort (· ≤ ·) = [3, a, a] := by
      have : ({3, a, a} : Multiset ℕ) = Multiset.ofList [3, a, a] := by rfl
      rw [this]
      exact ge2_sort_rep_add 0 [3, a, a]
        (by intro x hx; simp at hx; omega)
        (by simp [List.pairwise_cons]; omega)
    have hm1 : ({3, a, a} : Multiset ℕ).count 1 = 0 := by
      rw [Multiset.count_eq_zero]; simp; omega
    have hcard : ({3, a, a} : Multiset ℕ).card = 3 := by simp
    simp only [psiParts, hm1, hcard, show 3 * 0 ≤ 3 by omega, if_true, hsort,
      List.length_cons, List.length_nil, Nat.mul_zero, Nat.sub_zero, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero,
      show ¬ ([3, a, a] : List ℕ).Nodup by simp [List.nodup_cons], if_false] at hrec
    have hd_eq : d = [1, 2, a + 1] := (Prod.mk.inj hrec).1.symm
    have hc_eq : c = [] := (Prod.mk.inj (Prod.mk.inj hrec).2).1.symm
    have hs_z : s = 0 := (Prod.mk.inj (Prod.mk.inj hrec).2).2.symm
    have hcl := hv.2.2.2.2.2
    -- Oops! For m = 2a+3, pref = [3, a, a] gives d = [1, 2, a+1], c = [], s = 0!
    -- Check: phiParts [1, 2, a+1] [] 0 = {2, 2, a} ≠ {3, a, a}!!
    rw [hd_eq, hc_eq, hs_z] at heq
    have hmem : (2 : ℕ) ∈ phiParts [1, 2, a + 1] [] 0 := by simp [phiParts]
    rw [heq] at hmem
    simp [witnessParts, h1, h2, h3] at hmem
    omega

/-! ### Part 5: Combining everything -/

private def phiMap {m : ℕ} (p : QedOu (2 * m)) : m.Partition :=
  let h := valid_of_mem p.2
  { parts := phiParts (dOf p.1) (cOf p.1) (sOf p.1)
    parts_pos := fun {a} ha => phiParts_pos h.1 a ha
    parts_sum := by rw [phiParts_sum h.1, h.2] }

private lemma phiMap_injective (m : ℕ) : Function.Injective (@phiMap m) := by
  intro p q h
  have hparts : phiParts (dOf p.1) (cOf p.1) (sOf p.1) =
      phiParts (dOf q.1) (cOf q.1) (sOf q.1) := by
    exact congrArg Nat.Partition.parts h
  have hpsi : psiParts (phiParts (dOf p.1) (cOf p.1) (sOf p.1)) =
      psiParts (phiParts (dOf q.1) (cOf q.1) (sOf q.1)) := congrArg psiParts hparts
  rw [psiParts_phiParts (valid_of_mem p.2).1, psiParts_phiParts (valid_of_mem q.2).1] at hpsi
  exact Subtype.ext (eq_of_dcs_eq (congrArg Prod.fst hpsi) (congrArg (Prod.fst ∘ Prod.snd) hpsi))

private lemma qEdOu_lt_card_partition {m : ℕ} (hm : 4 ≤ m) :
    qEdOu (2 * m) < Fintype.card m.Partition := by
  have hle : (Finset.univ.image (@phiMap m)).card < (Finset.univ : Finset m.Partition).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have hw : witnessPart hm ∈ Finset.univ.image (@phiMap m) := by
      rw [heq]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hw with ⟨p, _, hp⟩
    have hparts : phiParts (dOf p.1) (cOf p.1) (sOf p.1) = witnessParts m := by
      exact congrArg Nat.Partition.parts hp
    exact witness_not_in_image hm (valid_of_mem p.2).1 hparts
  rw [Finset.card_image_of_injective _ (phiMap_injective m), Finset.card_univ, Finset.card_univ,
    Fintype.card_coe] at hle
  exact hle

end ParityBiasProof

theorem OMA.solution : type_of% @OMA.S_parity_bias_non_unitary_partitions_separated_by_parity.main := by
  intro n ⟨m, hm⟩ hn
  have h2m : n = 2 * m := by omega
  subst h2m
  have hm4 : 4 ≤ m := by omega
  exact lt_of_lt_of_le (ParityBiasProof.qEdOu_lt_card_partition hm4)
    (ParityBiasProof.card_partition_le_qOdEu m)

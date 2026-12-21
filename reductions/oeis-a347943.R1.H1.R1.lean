import OMAReductions.R_oeis_a347943_R1

-- Reduction oeis-a347943.R1.H1.R1 of step oeis-a347943.R1.H1
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a347943_R1_H1_R1

open OMA.S_oeis_a347943 OMA.R_oeis_a347943_R1

/-- No extra representation of the first offset passes the window and parity tests. -/
def H1 : Prop := ∀ i m k : ℕ, 70 ≤ i → 5 ≤ m → m ≤ k → k < i →
  let L := Nat.sqrt (6 * i) + 2
  let B := Nat.log 2 (2 * L) + 1
  let P := fun n : ℕ => ∃ t : ℤ, 2 * (n : ℤ) = t * (3 * t - 1)
  i < k + L → i < m + 5 + B * L →
  q i + 1 ≤ 2 * q k → q i - q (i - 1) + 1 ≤ q m →
  (5 ≤ i - k → (i - k - 4) * q k < 2 * L * q m) →
  ((P m ↔ P k) ↔ P i) →
  q m + q k ≠ q i + 1

/-- The second offset has no diagonal with the required residue modulo four. -/
def H2 : Prop := ∀ i m : ℕ, 70 ≤ i →
  let L := Nat.sqrt (6 * i) + 2
  let P := fun n : ℕ => ∃ t : ℤ, 2 * (n : ℤ) = t * (3 * t - 1)
  ¬ P i → 5 ≤ m → m < i →
  i < m + L → (P m ↔ q i % 4 = 0) → 2 * q m ≠ q i + 2

/-- At the second offset the larger index of a surviving strict pair is unique. -/
def H3 : Prop := ∀ i : ℕ, 70 ≤ i →
  let L := Nat.sqrt (6 * i) + 2
  let B := Nat.log 2 (2 * L) + 1
  let P := fun n : ℕ => ∃ t : ℤ, 2 * (n : ℤ) = t * (3 * t - 1)
  let hit := fun k : ℕ => ∃ m : ℕ, 5 ≤ m ∧ m < k ∧ k < i ∧
    i < k + L ∧ i < m + 5 + B * L ∧
    q i + 2 ≤ 2 * q k ∧ q i - q (i - 1) + 2 ≤ q m ∧
    (5 ≤ i - k → (i - k - 4) * q k < 2 * L * q m) ∧
    ((P m ↔ P k) ↔ ¬ P i) ∧
    q m + q k = q i + 2
  ∀ k l, hit k → hit l → k = l

section

private def isPentagonal (n : ℕ) : Prop :=
  ∃ k : ℤ, 2 * (n : ℤ) = k * (3 * k - 1)

private def winL (i : ℕ) : ℕ := Nat.sqrt (6 * i) + 2

private def winB (L : ℕ) : ℕ := Nat.log 2 (2 * L) + 1

open Finset Nat.Partition
open PowerSeries PowerSeries.WithPiTopology

private theorem parity (n : ℕ) : isPentagonal n ↔ q n % 2 = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have gf : PowerSeries.mk (fun j => (q j : ZMod 2)) = pentagonalSeries (ZMod 2) := by
    unfold q
    simp_rw [← countRestricted_two]
    rw [powerSeriesMk_card_countRestricted_eq_tprod (ZMod 2) (by decide : 0 < 2),
      ← tprod_one_sub_X_pow (ZMod 2)]
    apply tprod_congr
    intro i
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_zero, pow_zero, mul_one]
    ext1 j
    rw [map_sub, map_add, CharTwo.sub_eq_add]
  have h := coeff_pentagonalSeries_eq_zero_iff (ZMod 2) (n := n)
  rw [← gf, coeff_mk, ZMod.natCast_eq_zero_iff] at h
  have e : isPentagonal n ↔ n ∈ Set.range pentagonal := by
    constructor
    · rintro ⟨k,hk⟩
      have := two_mul_natCast_pentagonal k
      exact ⟨k, by omega⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k, two_mul_natCast_pentagonal k⟩
  rw [e]
  have h2 : ¬ (2 ∣ q n) ↔ q n % 2 = 1 := by omega
  rw [← h2, h, not_not]

-- Finite sets of positive parts bounded by r.
private def D (n r : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 r).powerset.filter fun s => s.sum id = n

private theorem memD {s : Finset ℕ} {n r : ℕ} :
    s ∈ D n r ↔ s ⊆ Icc 1 r ∧ s.sum id = n := by
  simp [D]

private theorem part_le {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ s.sum id :=
  single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

private theorem cardD {n r : ℕ} (hn : n ≤ r) : (D n r).card = q n := by
  unfold q
  apply card_bij (fun s hs => (⟨s.val, fun hx =>
    (mem_Icc.mp ((memD.mp hs).1 (show _ ∈ s from hx))).1,
    by rw [sum_val, (memD.mp hs).2]⟩ : Nat.Partition n))
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, s.nodup⟩
  · intro s _ t _ h
    exact Finset.val_inj.mp (congrArg Nat.Partition.parts h)
  · intro p hp
    let s : Finset ℕ := ⟨p.parts, (mem_filter.mp hp).2⟩
    have hsum : s.sum id = n := by rw [← sum_val]; exact p.parts_sum
    refine ⟨s, memD.mpr ⟨?_, hsum⟩, Nat.Partition.ext rfl⟩
    intro x hx
    exact mem_Icc.mpr ⟨p.parts_pos hx, (part_le hx).trans (hsum.le.trans hn)⟩

private theorem splitD (n r : ℕ) : (D n (r+1)).card =
    (D n r).card + if r+1 ≤ n then (D (n-(r+1)) r).card else 0 := by
  let S := D n (r+1)
  have a₀ : S.filter (fun s => r+1 ∉ s) = D n r := by
    ext s
    simp only [S, mem_filter, memD, subset_iff, mem_Icc]
    constructor
    · rintro ⟨⟨h,e⟩,ha⟩
      refine ⟨fun x hx => ?_, e⟩
      have := h hx
      have : x ≠ r+1 := by rintro rfl; contradiction
      omega
    · rintro ⟨h,e⟩
      exact ⟨⟨fun x hx => by have := h hx; omega, e⟩, fun hx => by have := h hx; omega⟩
  have a₁ : (S.filter (fun s => r+1 ∈ s)).card =
      if r+1 ≤ n then (D (n-(r+1)) r).card else 0 := by
    split_ifs with hn
    · symm
      apply card_bij (fun s _ => insert (r+1) s)
      · intro s hs
        obtain ⟨h,e⟩ := memD.mp hs
        have ha : r+1 ∉ s := fun hx => by have := mem_Icc.mp (h hx); omega
        refine mem_filter.mpr ⟨memD.mpr ⟨?_, ?_⟩, mem_insert_self ..⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · simp
          · have := mem_Icc.mp (h hx)
            exact mem_Icc.mpr (by omega)
        · rw [sum_insert ha, e, id_eq]; omega
      · intro s hs t ht he
        have h : ∀ u ∈ D (n-(r+1)) r, r+1 ∉ u := by
          intro u hu hx
          have := mem_Icc.mp ((memD.mp hu).1 hx)
          omega
        simpa [h s hs, h t ht] using congrArg (fun u : Finset ℕ => u.erase (r+1)) he
      · intro s hs
        obtain ⟨hu,hx⟩ := mem_filter.mp hs
        obtain ⟨h,e⟩ := memD.mp hu
        refine ⟨s.erase (r+1), memD.mpr ⟨?_, ?_⟩, insert_erase hx⟩
        · intro x hmem
          obtain ⟨hne,hm⟩ := mem_erase.mp hmem
          have := mem_Icc.mp (h hm)
          exact mem_Icc.mpr (by omega)
        · have ht := add_sum_erase s id hx
          change (r + 1) + (s.erase (r + 1)).sum id = s.sum id at ht
          omega
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hu,hx⟩ := mem_filter.mp hs
      exact hn ((part_le hx).trans_eq (memD.mp hu).2)
  have h := card_filter_add_card_filter_not (s := S) (p := fun s => r+1 ∈ s)
  rw [a₀, a₁, add_comm] at h
  exact h.symm

-- Coefficients beyond the end of a polynomial are zero.
private def atDeg : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n+1 => atDeg l n

private def plus : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: t => (a+b) :: plus l t

private theorem plus_coeff (l t : List ℕ) (n : ℕ) :
    atDeg (plus l t) n = atDeg l n + atDeg t n := by
  induction l generalizing t n with
  | nil => simp [plus, atDeg]
  | cons a l ih => cases t <;> cases n <;> simp [plus, atDeg, ih]

private theorem shift_coeff (r n : ℕ) (l : List ℕ) :
    atDeg (List.replicate r 0 ++ l) n = if r ≤ n then atDeg l (n-r) else 0 := by
  induction r generalizing n with
  | zero => simp
  | succ r ih => cases n <;> simp [List.replicate_succ, atDeg, ih]

private def table : ℕ → List ℕ
  | 0 => [1]
  | r+1 => let l := table r; plus l (List.replicate (r+1) 0 ++ l)

private theorem table_eq (r n : ℕ) : (D n r).card = atDeg (table r) n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => decide
    | succ n => simp [D, table, atDeg]
  | succ r ih => simp only [splitD n r, table, plus_coeff, shift_coeff, ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem values : q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 1 ∧ q 3 = 2 ∧ q 4 = 2 ∧
    q 20 = 64 ∧ q 69 = 27130 := by
  have h (n : ℕ) : q n = atDeg (table n) n :=
    (cardD (le_refl n)).symm.trans (table_eq n n)
  simp only [h]
  decide +kernel

private def peak (s : Finset ℕ) := if h : s.Nonempty then s.max' h else 0

private theorem peak_spec {s : Finset ℕ} {n : ℕ} (hs : s ∈ D n n) (hn : 0 < n) :
    peak s ∈ s ∧ ∀ x ∈ s.erase (peak s), x < peak s := by
  have h : s.Nonempty := by
    by_contra he
    have e := (memD.mp hs).2
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at e
    omega
  rw [peak, dif_pos h]
  refine ⟨max'_mem _ _, ?_⟩
  intro x hx
  obtain ⟨hne,hm⟩ := mem_erase.mp hx
  exact lt_of_le_of_ne (s.le_max' x hm) hne

private def marks (L : ℕ) (s : Finset ℕ) :=
  (((range (L+1) \ s).erase 0).erase ((peak s + L) / 2))

private theorem erase_cost (s : Finset ℕ) (x L : ℕ) (h : ∀ t ∈ s, t ≤ L) :
    s.sum id ≤ (s.erase x).sum id + L := by
  by_cases hx : x ∈ s
  · have e := add_sum_erase s id hx
    have := h x hx
    change x + (s.erase x).sum id = s.sum id at e
    omega
  · simp [hx]

private theorem supply {i n L : ℕ} (hi : n ≤ i) (hl : 6*i ≤ L*(L-1))
    {s : Finset ℕ} (hs : s ∈ D n n) : 2*i ≤ (marks L s).sum id := by
  let R := range (L+1)
  have sub : R ⊆ (R \ s) ∪ s := by
    intro x hx
    by_cases h : x ∈ s <;> simp [hx,h]
  have h := sum_le_sum_of_subset_of_nonneg sub (f := id) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union sdiff_disjoint, (memD.mp hs).2] at h
  change R.sum id ≤ (R \ s).sum id + n at h
  have hzero : (R \ s).sum id = ((R \ s).erase 0).sum id := by
    by_cases hz : 0 ∈ R \ s
    · simpa using (add_sum_erase (R \ s) id hz).symm
    · simp [hz]
  have h₁ := erase_cost ((R \ s).erase 0) ((peak s + L)/2) L (fun t ht =>
    Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp (mem_erase.mp ht).2).1))
  have ht : R.sum id * 2 = (L+1)*L := by
    simpa [R, id_eq] using sum_range_id_mul_two (L+1)
  have hb : L*(L-1) + 2*L = (L+1)*L := by
    cases L with
    | zero => simp
    | succ l => rw [Nat.succ_sub_one]; ring
  change 2*i ≤ (((R \ s).erase 0).erase ((peak s + L)/2)).sum id
  omega

private def raised (L t : ℕ) (s : Finset ℕ) :=
  insert (peak s + L - t) (s.erase (peak s))

private theorem raise_spec {n L t : ℕ} {s : Finset ℕ} (hn : 0 < n)
    (hs : s ∈ D n n) (ht : t ∈ marks L s) :
    insert t (raised L t s) ∈ D (n+L) (n+L) ∧ t ∉ raised L t s ∧
    peak (raised L t s) = peak s + L - t ∧
    (raised L t s).erase (peak s + L - t) = s.erase (peak s) ∧ t ≤ L := by
  obtain ⟨ha,hb⟩ := peak_spec hs hn
  obtain ⟨h,he⟩ := memD.mp hs
  obtain ⟨hd,ht⟩ := mem_erase.mp ht
  obtain ⟨hz,ht⟩ := mem_erase.mp ht
  obtain ⟨hr,hs'⟩ := mem_sdiff.mp ht
  have hl := mem_range.mp hr
  have hp := mem_Icc.mp (h ha)
  let y := peak s + L - t
  let B := s.erase (peak s)
  have hy : y ∉ B := by
    intro hy
    have hlt : peak s + L - t < peak s := hb y hy
    omega
  have ht' : t ∉ raised L t s := by
    unfold raised
    intro hm
    rcases mem_insert.mp hm with eq | hm
    · omega
    · exact hs' (mem_erase.mp hm).2
  refine ⟨?_, ht', ?_, erase_insert hy, by omega⟩
  · refine memD.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_Icc.mpr (by omega)
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr (by omega)
      · have := mem_Icc.mp (h (mem_erase.mp hx).2)
        exact mem_Icc.mpr (by omega)
    · have e := add_sum_erase s id ha
      rw [sum_insert ht', raised, sum_insert hy]
      change peak s + (s.erase (peak s)).sum id = s.sum id at e
      change t + ((peak s + L - t) + (s.erase (peak s)).sum id) = n + L
      omega
  · have hm : y ∈ raised L t s := mem_insert_self ..
    rw [peak, dif_pos (show (raised L t s).Nonempty from ⟨y,hm⟩)]
    apply le_antisymm _ (le_max' _ _ hm)
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with hxy | hx
    · exact hxy.le
    · have := hb x hx
      omega

private abbrev Marked := Σ _ : Finset ℕ, ℕ

private def send (L : ℕ) (p : Marked) : Marked :=
  ⟨insert p.2 (raised L p.2 p.1), p.2⟩

set_option maxHeartbeats 800000 in
private theorem doubling {n i L : ℕ} (hn : 0 < n) (hi : n+L ≤ i)
    (hl : 6*i ≤ L*(L-1)) : 2*q n ≤ q (n+L) := by
  let S : Finset Marked := (D n n).sigma (marks L)
  let T : Finset Marked := (D (n+L) (n+L)).sigma (fun s => s)
  let w : Marked → ℕ := fun p => p.2
  have sub : S.image (send L) ⊆ T := by
    intro p hp
    obtain ⟨⟨s,t⟩,hst,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,ht⟩ : s ∈ D n n ∧ t ∈ marks L s := mem_sigma.mp hst
    exact mem_sigma.mpr ⟨(raise_spec hn hs ht).1, mem_insert_self ..⟩
  have inj : Set.InjOn (send L) ↑S := by
    rintro ⟨s,t⟩ hs ⟨u,v⟩ hu he
    have et : t = v := congrArg w he
    subst v
    obtain ⟨hs,ht⟩ : s ∈ D n n ∧ t ∈ marks L s := mem_sigma.mp hs
    obtain ⟨hu,hv⟩ : u ∈ D n n ∧ t ∈ marks L u := mem_sigma.mp hu
    obtain ⟨_,a,b,c,d⟩ := raise_spec hn hs ht
    obtain ⟨_,a',b',c',_⟩ := raise_spec hn hu hv
    have er : insert t (raised L t s) = insert t (raised L t u) := congrArg Sigma.fst he
    have eq : raised L t s = raised L t u := by
      simpa [a,a'] using congrArg (fun z : Finset ℕ => z.erase t) er
    have ep : peak s = peak u := by
      rw [eq] at b
      omega
    have eb : s.erase (peak s) = u.erase (peak u) := by
      rw [← c, ← c', eq, ep]
    have es : s = u := calc
      s = insert (peak s) (s.erase (peak s)) := (insert_erase (peak_spec hs hn).1).symm
      _ = insert (peak u) (u.erase (peak u)) := by rw [eb,ep]
      _ = u := insert_erase (peak_spec hu hn).1
    rw [es]
  have total : q n * (2*i) ≤ q (n+L) * (n+L) := calc
    q n * (2*i) = ∑ _s ∈ D n n, 2*i := by simp [cardD (le_refl n)]
    _ ≤ S.sum w := by
      unfold S
      rw [sum_sigma]
      exact sum_le_sum fun _ hs => supply (by omega : n ≤ i) hl hs
    _ = (S.image (send L)).sum w := by rw [sum_image inj]; rfl
    _ ≤ T.sum w := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ _s ∈ D (n+L) (n+L), (n + L) := by
      unfold T
      rw [sum_sigma]
      exact sum_congr rfl fun _ hs => (memD.mp hs).2
    _ = _ := by simp [cardD (le_refl (n+L))]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < i by omega)
  rw [mul_comm 2 (q n), mul_assoc]
  exact total.trans (Nat.mul_le_mul_left _ hi)

-- The gap counts odd partitions without ones. Reconstruct the private
-- comparison from the parent reduction to use it on whole blocks.
private theorem memOdds {n : ℕ} (p : Nat.Partition n) :
    p ∈ odds n ↔ ∀ x ∈ p.parts, ¬ Even x := by
  simp [odds, restricted]

private def noOnes (n : ℕ) := (odds n).filter (fun p ↦ 1 ∉ p.parts)

private def appendParts {n t : ℕ} (extra : Multiset ℕ)
    (pos : ∀ x ∈ extra, 0 < x) (total : n + extra.sum = t)
    (p : Nat.Partition n) : Nat.Partition t where
  parts := p.parts + extra
  parts_pos hx := by
    rcases Multiset.mem_add.mp hx with h | h
    · exact p.parts_pos h
    · exact pos _ h
  parts_sum := by rw [Multiset.sum_add, p.parts_sum, total]

private theorem append_injective {n t : ℕ} (s : Multiset ℕ) (pos total) :
    Function.Injective (appendParts (n := n) (t := t) s pos total) := by
  intro p p' h
  exact Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h))

private theorem appendOdd {n t : ℕ} (s : Multiset ℕ) (pos total)
    (odd : ∀ x ∈ s, ¬ Even x) {p : Nat.Partition n} (hp : p ∈ odds n) :
    appendParts (t := t) s pos total p ∈ odds t := by
  apply (memOdds _).2
  intro x hx
  rcases Multiset.mem_add.mp hx with h | h
  · exact (memOdds _).1 hp _ h
  · exact odd _ h

private theorem q_eq_odds (n : ℕ) : q n = (odds n).card :=
  (card_odds_eq_card_distincts n).symm

private theorem q_add_gap (n : ℕ) : q n + (noOnes (n + 1)).card = q (n + 1) := by
  rw [q_eq_odds, q_eq_odds]
  let pos : ∀ x ∈ ({1} : Multiset ℕ), 0 < x := by simp
  let total : n + ({1} : Multiset ℕ).sum = n + 1 := by simp
  have ho : ∀ x ∈ ({1} : Multiset ℕ), ¬ Even x := by simp
  have h : (odds n).card = ((odds (n+1)).filter (fun p ↦ 1 ∈ p.parts)).card := by
    apply Finset.card_bij (fun p _ ↦ appendParts {1} pos total p)
    · intro p hp
      exact Finset.mem_filter.mpr ⟨appendOdd _ _ _ ho hp, by simp [appendParts]⟩
    · intro p _ p' _ h
      exact append_injective _ _ _ h
    · intro p hp
      obtain ⟨odd, h1⟩ := Finset.mem_filter.mp hp
      have he := Multiset.cons_erase h1
      let r : Nat.Partition n :=
        ⟨p.parts.erase 1, fun h ↦ p.parts_pos (Multiset.mem_of_mem_erase h), by
          have h := congrArg Multiset.sum he
          rw [Multiset.sum_cons, p.parts_sum] at h
          omega⟩
      refine ⟨r, (memOdds _).2 (fun x hx ↦ (memOdds _).1 odd x (Multiset.mem_of_mem_erase hx)), ?_⟩
      apply Nat.Partition.ext
      change p.parts.erase 1 + {1} = p.parts
      rw [Multiset.add_comm, Multiset.singleton_add]
      exact he
  rw [h]
  exact Finset.card_filter_add_card_filter_not (p := fun p : Nat.Partition (n+1) ↦ 1 ∈ p.parts)

private theorem exists_extra {d : ℕ} (hd : 5 ≤ d) :
    ∃ s : Multiset ℕ, s.sum = d ∧ ∀ x ∈ s, 3 ≤ x ∧ ¬ Even x := by
  by_cases he : Even d
  · refine ⟨{3, d-3}, ?_, ?_⟩
    · simp
      omega
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · decide
      · obtain ⟨k, hk⟩ := he
        constructor
        · omega
        · rintro ⟨l, hl⟩
          omega
  · exact ⟨{d}, by simp, by simpa using And.intro (by omega : 3 ≤ d) he⟩

private theorem noOnes_le {j t : ℕ} (hj : j+5 ≤ t) :
    (noOnes j).card ≤ (noOnes t).card := by
  obtain ⟨s, hs, hp⟩ := exists_extra (d := t-j) (by omega)
  let pos : ∀ x ∈ s, 0 < x := fun x hx ↦ lt_of_lt_of_le (by decide : 0 < 3) (hp x hx).1
  let total : j + s.sum = t := by omega
  apply Finset.card_le_card_of_injOn (appendParts s pos total)
  · intro p h
    obtain ⟨hodd, h1⟩ := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    refine ⟨appendOdd _ _ _ (fun x hx ↦ (hp x hx).2) hodd, ?_⟩
    intro hmem
    rcases Multiset.mem_add.mp hmem with h | h
    · exact h1 h
    · have := (hp 1 h).1
      omega
  · exact (append_injective _ _ _).injOn

private theorem block_sum (x d t : ℕ) (h : x+d+5 ≤ t) :
    q (x+d) ≤ q x + d * (q t - q (t-1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₀ := ih (by omega)
    have h₁ := noOnes_le (j := x+d+1) (t := t) (by omega)
    have h₂ := q_add_gap (x+d)
    have h₃ := q_add_gap (t-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h₃
    rw [Nat.succ_mul, ← add_assoc]
    omega

private theorem block_bound {z t i L : ℕ} (hz : L < z) (hi : z ≤ i)
    (ht : z+5 ≤ t) (hl : 6*i ≤ L*(L-1)) :
    q z ≤ 2*L*(q t - q (t-1)) := by
  have h := doubling (n := z-L) (by omega) (by omega) hl
  have g := block_sum (z-L) L t (by omega)
  rw [Nat.sub_add_cancel hz.le] at h g
  rw [mul_assoc]
  omega

private theorem iterate_bound {m i L : ℕ} (hm : 0 < m) (hl : 6*i ≤ L*(L-1))
    (b : ℕ) (h : m+b*L ≤ i) : 2^b*q m ≤ q (m+b*L) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, ← add_assoc] at h ⊢
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (doubling (by omega) h hl)

private theorem lower_sum {k i L : ℕ} (hk : L < k) (hki : k ≤ i)
    (hl : 6*i ≤ L*(L-1)) (d : ℕ) :
    d*q k + 2*L*q (k+4) ≤ 2*L*q (k+4+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := block_bound hk hki (t := k+4+d+1) (by omega) hl
    rw [Nat.add_sub_cancel, Nat.mul_sub] at h
    have hm := Nat.mul_le_mul_left (2*L) (q_monotone (show k+4+d ≤ k+4+d+1 by omega))
    rw [Nat.succ_mul, ← add_assoc]
    omega

private theorem lengths {i : ℕ} (hi : 70 ≤ i) :
    6*i ≤ winL i * (winL i - 1) ∧ 2*winL i ≤ i := by
  unfold winL
  rw [show Nat.sqrt (6*i) + 2 - 1 = Nat.sqrt (6*i) + 1 by omega]
  constructor
  · have h := Nat.lt_succ_sqrt' (6*i)
    rw [Nat.succ_eq_add_one] at h
    nlinarith
  · by_contra! h
    have hs := Nat.sqrt_le' (6*i)
    have hx : 30 ≤ Nat.sqrt (6*i) := by omega
    have : 30 * Nat.sqrt (6*i) ≤ Nat.sqrt (6*i)^2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ hx
    omega

private theorem gap_large {t : ℕ} (ht : 24 ≤ t) : q t + 4 ≤ q (t+1) := by
  have h := gap_bound (j := 20) (i := t) (by omega)
  have hv := values.2.2.2.2.2.1
  omega

private theorem small {m : ℕ} (hm : m < 5) : q m = 1 ∨ q m = 2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := values
  interval_cases m <;> simp [h₀,h₁,h₂,h₃,h₄]

private theorem window {i m k c : ℕ} (hi : 70 ≤ i) (hc : 0 < c)
    (hm : m ≤ k) (hk : k < i) (he : q m + q k = q i + c) :
    5 ≤ m ∧ i < k + winL i ∧ i < m + 5 + winB (winL i) * winL i ∧
    q i + c ≤ 2 * q k ∧ q i - q (i - 1) + c ≤ q m ∧
    (5 ≤ i-k → (i-k-4)*q k < 2*winL i*q m) := by
  obtain ⟨hl,hw⟩ := lengths hi
  have h₀ := q_monotone hm
  have h₁ := q_monotone (show k ≤ i-1 by omega)
  have h₂ := gap_large (t := i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h₂
  have hm₀ : 5 ≤ m := by
    by_contra! h
    have := small h
    omega
  have hnear : i < k + winL i := by
    by_contra! h
    have hdouble := doubling (n := k) (by omega) h hl
    have := q_monotone h
    omega
  have hp : 0 < winL i := by unfold winL; omega
  refine ⟨hm₀,hnear,?_,by omega,by omega,?_⟩
  · by_contra! h
    have g := block_bound (z := i-5) (t := i) (by omega) (by omega) (by omega) hl
    have u := iterate_bound (m := m) (by omega) hl (winB (winL i)) (by omega)
    have v := q_monotone (show m + winB (winL i)*winL i ≤ i-5 by omega)
    have w : 2*winL i ≤ 2^winB (winL i) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*winL i)).le
    have hscale := Nat.mul_le_mul_right (q m) w
    have := Nat.mul_lt_mul_of_pos_left (show q i - q (i-1) < q m by omega)
      (show 0 < 2*winL i by omega)
    omega
  · intro hd
    have g := lower_sum (k := k) (by omega) hk.le hl (i-k-4)
    rw [show k+4+(i-k-4) = i by omega] at g
    have u := Nat.mul_le_mul_left (2*winL i) (q_monotone (show k ≤ k+4 by omega))
    have v := Nat.mul_lt_mul_of_pos_left (show q i < q m + q k by omega)
      (show 0 < 2*winL i by omega)
    rw [mul_add] at v
    omega

private theorem xor_test {i m k c : ℕ} (he : q m + q k = q i + c) :
    ((isPentagonal m ↔ isPentagonal k) ↔ (q i + c) % 2 = 0) := by
  rw [parity, parity]
  omega

private theorem no_first (h : H1) {i m k : ℕ} (hi : 70 ≤ i) (hm : m ≤ k)
    (hk : k < i) (he : q m + q k = q i + 1) : False := by
  obtain ⟨a,b,c,d,e,f⟩ := window hi (by decide : 0 < 1) hm hk he
  refine h i m k hi a hm hk b c d e f ?_ he
  change ((isPentagonal m ↔ isPentagonal k) ↔ isPentagonal i)
  rw [xor_test he, parity]
  omega

private theorem strict_second (h : H2) {i m k : ℕ} (hi : 70 ≤ i) (hm : m ≤ k)
    (hk : k < i) (he : q m + q k = q i + 2) : m < k := by
  obtain ⟨a,b,_⟩ := window hi (by decide : 0 < 2) hm hk he
  by_contra! hkm
  have eq : m = k := by omega
  subst k
  exact h i m hi (by change ¬ isPentagonal i; rw [parity]; omega) a hk b
    (by change isPentagonal m ↔ q i % 4 = 0; rw [parity]; omega) (by omega)

private theorem unique_second (h : H3) {i m k u v : ℕ} (hi : 70 ≤ i)
    (hm : m < k) (hk : k < i) (he : q m + q k = q i + 2)
    (hu : u < v) (hv : v < i) (hf : q u + q v = q i + 2) : m = u ∧ k = v := by
  obtain ⟨a,b,c,d,e,f⟩ := window hi (by decide : 0 < 2) hm.le hk he
  obtain ⟨a',b',c',d',e',f'⟩ := window hi (by decide : 0 < 2) hu.le hv hf
  have eq : k = v := h i hi k v
    ⟨m,a,hm,hk,b,c,d,e,f,by change ((isPentagonal m ↔ isPentagonal k) ↔ ¬ isPentagonal i); rw [xor_test he, parity]; omega,he⟩
    ⟨u,a',hu,hv,b',c',d',e',f',by change ((isPentagonal u ↔ isPentagonal v) ↔ ¬ isPentagonal i); rw [xor_test hf, parity]; omega,hf⟩
  subst v
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy m u with hl | hl | hl
  · have := q_tail_strict (by omega : 4 ≤ m) hl
    omega
  · exact hl
  · have := q_tail_strict (by omega : 4 ≤ u) hl
    omega

private theorem plateau (x : ℕ) :
    (q x = 1 ↔ x = 0 ∨ x = 1 ∨ x = 2) ∧ (q x = 2 ↔ x = 3 ∨ x = 4) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := values
  by_cases hx : x < 5
  · interval_cases x <;> simp [h₀,h₁,h₂,h₃,h₄]
  · have := q_tail_strict (le_refl 4) (show 4 < x by omega)
    omega

private theorem locate {x y i c : ℕ} (hi : 70 ≤ i) (hc : c ≤ 2)
    (h : q x + q y = q i + c) :
    (x = i ∧ q y = c) ∨ (y = i ∧ q x = c) ∨ (x < i ∧ y < i) := by
  have h₀ := gap_large (t := i) (by omega)
  have hx : x ≤ i := by
    by_contra! he
    have := q_monotone (show i+1 ≤ x by omega)
    omega
  have hy : y ≤ i := by
    by_contra! he
    have := q_monotone (show i+1 ≤ y by omega)
    omega
  rcases hx.eq_or_lt with rfl | hxl
  · exact Or.inl ⟨rfl,by omega⟩
  rcases hy.eq_or_lt with rfl | hyl
  · exact Or.inr (Or.inl ⟨rfl,by omega⟩)
  exact Or.inr (Or.inr ⟨hxl,hyl⟩)

private theorem first_count (h : H1) {i : ℕ} (hi : 70 ≤ i) : a (q i + 1) = 6 := by
  let S : Finset (ℕ × ℕ) := {(i,0),(i,1),(i,2),(0,i),(1,i),(2,i)}
  have eq : {p : ℕ × ℕ | q p.1 + q p.2 = q i + 1} = ↑S := by
    ext ⟨x,y⟩
    change q x + q y = q i + 1 ↔ (x,y) ∈ S
    simp only [S, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro he
      rcases locate hi (by decide : 1 ≤ 2) he with ⟨rfl,hx⟩ | ⟨rfl,hx⟩ | ⟨hx,hy⟩
      · rw [(plateau _).1] at hx
        omega
      · rw [(plateau _).1] at hx
        omega
      · rcases le_total x y with hxy | hxy
        · exact (no_first h hi hxy hy he).elim
        · exact (no_first h hi hxy hx (by omega)).elim
    · obtain ⟨h₀,h₁,h₂,_⟩ := values
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> omega
  rw [a, eq, Set.ncard_coe_finset]
  simp [S, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

private def extra (i m k : ℕ) := m < k ∧ k < i ∧ q m + q k = q i + 2

private theorem second_set (h : H2) {i : ℕ} (hi : 70 ≤ i) (x y : ℕ) :
    q x + q y = q i + 2 ↔
    (x = i ∧ y = 3) ∨ (x = i ∧ y = 4) ∨ (x = 3 ∧ y = i) ∨ (x = 4 ∧ y = i) ∨
    extra i x y ∨ extra i y x := by
  constructor
  · intro he
    rcases locate hi (le_refl 2) he with ⟨rfl,hx⟩ | ⟨rfl,hx⟩ | ⟨hx,hy⟩
    · rw [(plateau _).2] at hx
      simp; tauto
    · rw [(plateau _).2] at hx
      simp; tauto
    · right; right; right; right
      rcases le_total x y with hxy | hxy
      · exact Or.inl ⟨strict_second h hi hxy hy he,hy,he⟩
      · have e : q y + q x = q i + 2 := by omega
        exact Or.inr ⟨strict_second h hi hxy hx e,hx,e⟩
  · obtain ⟨_,_,_,h₃,h₄,_⟩ := values
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,he⟩) <;> omega

private theorem second_count (h : H2) (u : H3) {i : ℕ} (hi : 70 ≤ i) :
    a (q i + 2) = 4 ∨ a (q i + 2) = 6 := by
  have hi₃ : i ≠ 3 := by omega
  have hi₄ : i ≠ 4 := by omega
  by_cases ex : ∃ m k, extra i m k
  · right
    obtain ⟨m,k,hm,hk,he⟩ := ex
    have uniq (x y : ℕ) : extra i x y ↔ x = m ∧ y = k := by
      constructor
      · rintro ⟨hx,hy,hxy⟩
        exact unique_second u hi hx hy hxy hm hk he
      · rintro ⟨rfl,rfl⟩
        exact ⟨hm,hk,he⟩
    let S : Finset (ℕ × ℕ) := {(i,3),(i,4),(3,i),(4,i),(m,k),(k,m)}
    have eq : {p : ℕ × ℕ | q p.1 + q p.2 = q i + 2} = ↑S := by
      ext ⟨x,y⟩
      change q x + q y = q i + 2 ↔ (x,y) ∈ S
      simp only [second_set h hi, uniq, S, mem_insert, mem_singleton, Prod.mk.injEq]
      exact or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr_right and_comm))))
    rw [a, eq, Set.ncard_coe_finset]
    have hm5 : 5 ≤ m := (window hi (by decide : 0 < 2) hm.le hk he).1
    dsimp only [S]
    repeat rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_singleton]
  · left
    push Not at ex
    let S : Finset (ℕ × ℕ) := {(i,3),(i,4),(3,i),(4,i)}
    have eq : {p : ℕ × ℕ | q p.1 + q p.2 = q i + 2} = ↑S := by
      ext ⟨x,y⟩
      change q x + q y = q i + 2 ↔ (x,y) ∈ S
      simp [second_set h hi, ex, S]
    rw [a, eq, Set.ncard_coe_finset]
    simp [S,hi₃,hi₄]

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a347943_R1.H1 := by
  intro h₁ h₂ h₃ i j _ hj ht
  have hc := small hj
  have hi : 70 ≤ i := by
    by_contra! h
    have hle := q_monotone (show i ≤ 69 by omega)
    have := values.2.2.2.2.2.2
    omega
  rcases hc with he | he
  · rw [he, first_count h₁ hi]
    decide
  · rw [he]
    rcases second_count h₂ h₃ hi with h | h <;> rw [h] <;> decide

end OMA.R_oeis_a347943_R1_H1_R1

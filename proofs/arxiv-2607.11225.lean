import OMAStatements.S_arxiv_2607_11225

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

/-!
The block containing the current vertex extends to the next vertex exactly when the next
label satisfies the comparison with the current root. The resulting root map preserves
label order along the directed edges of the fence.

For a prefix of size `N` with current root of rank `r`, the permutation sum is weighted
by the kernel `choose (r + j) j / choose (N + j) j`. Inserting the next label at each
possible rank gives a recurrence for these moments. For order-preserving maps the
corresponding weight is `choose k j`, where `k` is the last color. Pascal's identity
matches the recurrences after scaling the permutation moment by `choose (t - 1) j`
and the map moment by `N!`. Taking `j = 0` gives the identity.
-/

namespace OMA.P_arxiv_2607_11225

open S_arxiv_2607_11225 Finset
open scoped BigOperators

private def stays (D : Finset ℕ) (u v i : ℕ) : Prop :=
  if i + 1 ∈ D then u < v else v < u

private instance (D : Finset ℕ) (u v i : ℕ) : Decidable (stays D u v i) := by
  unfold stays
  split <;> infer_instance

private def root (D : Finset ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if stays D (a (root D a i)) (a (i + 1)) (i + 1)
      then root D a i else i + 1

private def blocks (D : Finset ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => if stays D (a (root D a i)) (a (i + 1)) (i + 1)
      then blocks D a i else blocks D a i + 1

private theorem root_le (D : Finset ℕ) (a : ℕ → ℕ) (i : ℕ) : root D a i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [root]; split <;> omega

private theorem root_mono (D : Finset ℕ) (a : ℕ → ℕ) : Monotone (root D a) :=
  monotone_nat_of_le_succ fun i => by
    have := root_le D a i
    rw [root]; split <;> omega

private theorem root_root (D : Finset ℕ) (a : ℕ → ℕ) (i : ℕ) :
    root D a (root D a i) = root D a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    nth_rw 1 3 [root]
    split <;> simp_all [root]

private def labels {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (σ ⟨i, h⟩).val else 0

private def rootFin {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  ⟨root D (labels σ) i, (root_le D (labels σ) i).trans_lt i.isLt⟩

private theorem labels_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    labels σ i = (σ i).val := dif_pos i.isLt

private theorem rt_le {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rootFin D σ i ≤ i := root_le D (labels σ) i

private theorem rt_idem {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rootFin D σ (rootFin D σ i) = rootFin D σ i :=
  Fin.ext (root_root D (labels σ) i)

private theorem rt_step {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : j.val = i.val + 1) :
    rootFin D σ j =
      if stays D (σ (rootFin D σ i)).val (σ j).val j.val then rootFin D σ i else j := by
  apply Fin.ext
  have hr := labels_val σ (rootFin D σ i)
  have hj := labels_val σ j
  change labels σ (root D (labels σ) i.val) = _ at hr
  change root D (labels σ) j.val = _
  conv_lhs => rw [h, root, ← h, hr, hj]
  split <;> rfl

private def fiber {n : ℕ} (r : Fin n → Fin n) (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun y => r y = x)

@[simp] private theorem mem_fiber {n : ℕ} {r : Fin n → Fin n} {x y : Fin n} :
    y ∈ fiber r x ↔ r y = x := by simp [fiber]

private def roots {n : ℕ} (r : Fin n → Fin n) : Finset (Fin n) :=
  univ.filter (fun x => r x = x)

@[simp] private theorem mem_roots {n : ℕ} {r : Fin n → Fin n} {x : Fin n} :
    x ∈ roots r ↔ r x = x := by simp [roots]

private def partition {n : ℕ} (r : Fin n → Fin n) (hr : ∀ i, r (r i) = r i) :
    Finpartition (univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique ((roots r).image (fiber r)) (fun _ _ => subset_univ _) (by
    intro i _
    refine ⟨fiber r (r i), ⟨mem_image.mpr ⟨r i, mem_roots.mpr (hr i), rfl⟩, mem_fiber.mpr rfl⟩, ?_⟩
    rintro B ⟨hB, hi⟩
    rcases mem_image.mp hB with ⟨x, _, rfl⟩
    rw [mem_fiber.mp hi]) (by
      intro h
      rcases mem_image.mp h with ⟨x, hx, he⟩
      have := mem_fiber.mpr (mem_roots.mp hx)
      rw [he] at this
      simp at this)

private theorem partition_card {n : ℕ} (r : Fin n → Fin n) (hr : ∀ i, r (r i) = r i) :
    (partition r hr).parts.card = (roots r).card := by
  change ((roots r).image (fiber r)).card = _
  apply card_image_of_injOn
  intro x hx y _ h
  have he : x ∈ fiber r x := mem_fiber.mpr (mem_roots.mp hx)
  rw [h] at he
  exact (mem_roots.mp hx).symm.trans (mem_fiber.mp he)

private theorem scan_block {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : rootFin D σ x = x) : IsBlock D σ (fiber (rootFin D σ) x) := by
  let r := rootFin D σ
  have hx' : x ∈ fiber r x := mem_fiber.mpr hx
  refine ⟨⟨x, hx'⟩, ?_, x, hx', ?_, ?_⟩
  · intro a ha c hc b hab hbc
    rw [mem_fiber] at *
    exact Fin.ext ((le_antisymm (root_mono D (labels σ) hbc |>.trans_eq (congrArg Fin.val hc))
      ((congrArg Fin.val ha).symm.trans_le (root_mono D (labels σ) hab))))
  · intro y hy
    simpa only [mem_fiber.mp hy] using rt_le D σ y
  · intro y hy hyx
    have hxy : x < y := lt_of_le_of_ne (by simpa only [mem_fiber.mp hy] using rt_le D σ y) hyx.symm
    let i : Fin n := ⟨y.val - 1, by have := y.isLt; omega⟩
    have hi : y.val = i.val + 1 := by
      have : x.val < y.val := hxy
      dsimp [i]
      omega
    have hs := rt_step D σ hi
    rw [show rootFin D σ y = x from mem_fiber.mp hy] at hs
    split at hs
    next h =>
      rw [← hs] at h
      dsimp [stays] at h
      unfold IsDescent
      split at h <;> simp_all
    next => exact (hyx hs.symm).elim

private theorem scan_valid {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) :
    IsValidBlockPartition D σ (partition (rootFin D σ) (rt_idem D σ)) := by
  let r := rootFin D σ
  have cover_le : ∀ {i j : Fin n}, Cover D i j → σ (r i) ≤ σ (r j) := by
    intro i j hc
    rcases hc with ⟨h, hd⟩ | ⟨h, hd⟩
    · have hstep := rt_step D σ h
      change r j = _ at hstep
      unfold IsDescent at hd
      simp only [stays, if_neg hd] at hstep
      split at hstep
      · rw [hstep]
      · rw [hstep]
        exact le_of_not_gt (by assumption)
    · have hstep := rt_step D σ h
      change r i = _ at hstep
      unfold IsDescent at hd
      simp only [stays, if_pos hd] at hstep
      split at hstep
      · rw [hstep]
      · rw [hstep]
        exact le_of_not_gt (by assumption)
  refine ⟨?_, ?_⟩
  · intro B hB
    change B ∈ (roots r).image (fiber r) at hB
    rcases mem_image.mp hB with ⟨x, hx, rfl⟩
    exact scan_block D σ (mem_roots.mp hx)
  · intro B hB C hC hBC hc x hx y hy xmin ymin
    change B ∈ (roots r).image (fiber r) at hB
    change C ∈ (roots r).image (fiber r) at hC
    rcases mem_image.mp hB with ⟨u, hu, rfl⟩
    rcases mem_image.mp hC with ⟨v, hv, rfl⟩
    have hxu : x = u := le_antisymm (xmin u (mem_fiber.mpr (mem_roots.mp hu)))
      (by simpa only [mem_fiber.mp hx] using (show r x ≤ x from rt_le D σ x))
    have hyv : y = v := le_antisymm (ymin v (mem_fiber.mpr (mem_roots.mp hv)))
      (by simpa only [mem_fiber.mp hy] using (show r y ≤ y from rt_le D σ y))
    rcases hc with ⟨i, hi, j, hj, hij, _⟩
    have path_le {a b : Fin n} (hab : PLE D a b) : σ (r a) ≤ σ (r b) := by
      induction hab with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans (cover_le h)
    have hle := path_le hij
    rw [mem_fiber.mp hi, mem_fiber.mp hj] at hle
    rw [hxu, hyv]
    exact lt_of_le_of_ne hle (fun he => hBC (congrArg (fiber r) (σ.injective he)))

private theorem part_mem_univ {n : ℕ} (Q : Finpartition (univ : Finset (Fin n))) (i : Fin n) :
    Q.part i ∈ Q.parts := Q.part_mem.mpr (mem_univ i)

private theorem mem_part_univ {n : ℕ} (Q : Finpartition (univ : Finset (Fin n))) (i : Fin n) :
    i ∈ Q.part i := Q.mem_part_self.mpr (mem_univ i)

private theorem valid_eq_scan {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (univ : Finset (Fin n))) (hQ : IsValidBlockPartition D σ Q) :
    Q = partition (rootFin D σ) (rt_idem D σ) := by
  classical
  let r (i : Fin n) := (Q.part i).min' ⟨i, mem_part_univ Q i⟩
  have rmem (i : Fin n) : r i ∈ Q.part i := min'_mem _ _
  have rmin (i x : Fin n) (hx : x ∈ Q.part i) : r i ≤ x := min'_le _ _ hx
  have rpart {i j : Fin n} (h : Q.part i = Q.part j) : r i = r j := by
    exact le_antisymm (rmin i _ (h ▸ rmem j)) (rmin j _ (h ▸ rmem i))
  have ineq (j : Fin n) (hj : j ≠ r j) :
      stays D (σ (r j)).val (σ j).val j.val := by
    obtain ⟨_, _, x, hx, hmin, hineq⟩ := hQ.1 _ (part_mem_univ Q j)
    have hxr : x = r j := le_antisymm (hmin _ (rmem j)) (rmin _ _ hx)
    subst x
    have := hineq j (mem_part_univ Q j) hj
    by_cases hd : IsDescent D j
    · have hd' : j.val + 1 ∈ D := hd
      simpa [stays, hd'] using this.2 hd
    · exact (show _ from by
        have hnd : j.val + 1 ∉ D := hd
        simpa [stays, hnd] using this.1 hd)
  have step {i j : Fin n} (h : j.val = i.val + 1) :
      r j = if stays D (σ (r i)).val (σ j).val j.val then r i else j := by
    have hij : i ≠ j := fun e => by rw [e] at h; omega
    by_cases hp : Q.part i = Q.part j
    · have he := rpart hp
      have hne : j ≠ r j := fun e => by
        have hh : (r j).val ≤ i.val := he ▸ rmin i i (mem_part_univ Q i)
        omega
      have hs := ineq j hne
      rw [← he] at hs
      rw [if_pos hs, he]
    · have hrj : r j = j := by
        refine le_antisymm (rmin j j (mem_part_univ Q j)) ?_
        by_contra! hlt
        have hle : r j ≤ i := by
          change (r j).val ≤ i.val
          have : (r j).val < j.val := hlt
          omega
        have hip : i ∈ Q.part j := (hQ.1 _ (part_mem_univ Q j)).2.1 _
          (rmem j) _ (mem_part_univ Q j) _ hle (by exact Nat.le_of_lt (by omega))
        exact hp (Q.part_eq_of_mem (part_mem_univ Q j) hip)
      have hs : ¬ stays D (σ (r i)).val (σ j).val j.val := by
        by_cases hd : IsDescent D j
        · have hc : Cover D j i := Or.inr ⟨h, hd⟩
          have hl := hQ.2 _ (part_mem_univ Q j) _ (part_mem_univ Q i) (Ne.symm hp)
            ⟨j, mem_part_univ Q j, i, mem_part_univ Q i, Relation.ReflTransGen.single hc,
              hij.symm⟩ _ (rmem j) _ (rmem i) (rmin j) (rmin i)
          rw [hrj] at hl
          have hd' : j.val + 1 ∈ D := hd
          simp [stays, hd', not_lt.mpr hl.le]
        · have hc : Cover D i j := Or.inl ⟨h, hd⟩
          have hl := hQ.2 _ (part_mem_univ Q i) _ (part_mem_univ Q j) hp
            ⟨i, mem_part_univ Q i, j, mem_part_univ Q j, Relation.ReflTransGen.single hc,
              hij⟩ _ (rmem i) _ (rmem j) (rmin i) (rmin j)
          rw [hrj] at hl
          have hd' : j.val + 1 ∉ D := hd
          simp [stays, hd', not_lt.mpr hl.le]
      rwa [if_neg hs]
  have req (i : Fin n) : r i = rootFin D σ i := by
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero =>
      apply Fin.ext
      have hh : (r ⟨0, hk⟩).val ≤ 0 := rmin _ _ (mem_part_univ Q _)
      exact Nat.eq_zero_of_le_zero hh
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      let j : Fin n := ⟨k+1, hk⟩
      change r j = rootFin D σ j
      rw [step (i := i) rfl, rt_step D σ (i := i) rfl, ih i.isLt]
  have part_eq (i : Fin n) : Q.part i = fiber (rootFin D σ) (rootFin D σ i) := by
    ext j
    rw [mem_fiber, ← req, ← req]
    refine ⟨fun h => rpart (Q.part_eq_of_mem (part_mem_univ Q i) h), ?_⟩
    intro h
    have hh := Q.eq_of_mem_parts (part_mem_univ Q j) (part_mem_univ Q i) (rmem j)
      (h.symm ▸ rmem i)
    rw [← hh]
    exact mem_part_univ Q j
  apply Finpartition.ext
  ext B
  change B ∈ Q.parts ↔ B ∈ (roots (rootFin D σ)).image (fiber (rootFin D σ))
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hi, part_eq]
    exact mem_image.mpr ⟨_, mem_roots.mpr (rt_idem D σ i), rfl⟩
  · intro hB
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    have h := part_mem_univ Q i
    rwa [part_eq, mem_roots.mp hi] at h

private theorem bl_scan {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) :
    bl D σ = (roots (rootFin D σ)).card := by
  have h : {k | ∃ Q : Finpartition (univ : Finset (Fin n)),
    IsValidBlockPartition D σ Q ∧ Q.parts.card = k} =
      {(roots (rootFin D σ)).card} := by
    ext k
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [valid_eq_scan D σ Q hQ, partition_card]
      rfl
    · intro hk
      obtain rfl : k = (roots (rootFin D σ)).card := hk
      exact ⟨_, scan_valid D σ, partition_card _ _⟩
  rw [bl, h, csInf_singleton]

private theorem blocks_sum (D : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) :
    blocks D a k = ∑ i ∈ range (k + 1), if root D a i = i then 1 else 0 := by
  induction k with
  | zero => rw [blocks, sum_range_succ, sum_range_zero, zero_add, root, if_pos rfl]
  | succ k ih =>
    rw [sum_range_succ, blocks, ih, root]
    have h := root_le D a k
    split <;> simp_all [show root D a k ≠ k+1 by omega]

private theorem bl_blocks {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    bl D σ = blocks D (labels σ) n := by
  rw [bl_scan, blocks_sum, roots]
  have h : (∑ x : Fin (n+1), (if rootFin D σ x = x then 1 else 0 : ℕ)) =
      (univ.filter (fun x => rootFin D σ x = x)).card := sum_boole _ _
  rw [← h, ← Fin.sum_univ_eq_sum_range
    (fun i => (if root D (labels σ) i = i then 1 else 0 : ℕ))]
  apply sum_congr rfl
  intro i _
  simp [rootFin, Fin.ext_iff]

private def insertPerm {n : ℕ} (p : Equiv.Perm (Fin n) × Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' (Fin.last n)).trans (p.1.optionCongr.trans (finSuccEquiv' p.2).symm)

@[simp] private theorem insertPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin (n+1)) :
    insertPerm (σ, s) (Fin.last n) = s := by simp [insertPerm]

@[simp] private theorem insertPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin (n+1))
    (i : Fin n) : insertPerm (σ, s) i.castSucc = s.succAbove (σ i) := by
  simp [insertPerm, finSuccEquiv'_last_apply_castSucc]

private noncomputable def permInsertEquiv (n : ℕ) :
    (Equiv.Perm (Fin n) × Fin (n+1)) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective insertPerm (by
    constructor
    · rintro ⟨σ, s⟩ ⟨τ, u⟩ h
      have hsu : s = u := by simpa using congrArg (fun e : Equiv.Perm _ => e (Fin.last n)) h
      subst u
      congr 1
      apply Equiv.ext
      intro i
      simpa using congrArg (fun e : Equiv.Perm _ => e i.castSucc) h
    · intro τ
      let s := τ (Fin.last n)
      let e := (finSuccEquiv' (Fin.last n)).symm.trans (τ.trans (finSuccEquiv' s))
      have he : e none = none := by simp [e, s]
      have hsome (i : Fin n) : ∃ j, e (some i) = some j := by
        cases hh : e (some i) with
        | none =>
          have := e.injective (hh.trans he.symm)
          contradiction
        | some j => exact ⟨j, rfl⟩
      have hcongr : e.removeNone.optionCongr = e := by
        apply Equiv.ext
        intro x
        cases x with
        | none => exact he.symm
        | some i => exact e.removeNone_some (hsome i)
      refine ⟨(e.removeNone, s), ?_⟩
      apply Equiv.ext
      intro i
      simp [insertPerm, hcongr, e])

private def lifted (s r : ℕ) : ℕ := if s ≤ r then r + 1 else r

private theorem val_succAbove {n : ℕ} (s : Fin (n+1)) (r : Fin n) :
    (s.succAbove r).val = lifted s.val r.val := by
  by_cases h : s.val ≤ r.val
  · rw [Fin.succAbove_of_le_castSucc _ _ h, lifted, if_pos h]
    rfl
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.lt_of_not_ge h), lifted, if_neg h]
    rfl

private theorem lifted_lt (s u v : ℕ) : lifted s u < lifted s v ↔ u < v := by
  unfold lifted
  split <;> split <;> omega

private theorem scan_congr (D : Finset ℕ) (a b : ℕ → ℕ) (k : ℕ)
    (h : ∀ i ≤ k, ∀ j ≤ k, (b i < b j ↔ a i < a j)) :
    root D b k = root D a k ∧ blocks D b k = blocks D a k := by
  induction k with
  | zero => simp [root, blocks]
  | succ k ih =>
    obtain ⟨hr, hb⟩ := ih (fun i hi j hj => h i (by omega) j (by omega))
    have hrk := root_le D a k
    have hc : stays D (b (root D a k)) (b (k+1)) (k+1) ↔
        stays D (a (root D a k)) (a (k+1)) (k+1) := by
      unfold stays
      split
      · exact h _ (by omega) _ le_rfl
      · exact h _ le_rfl _ (by omega)
    simp only [root, blocks, hr, hb, hc, and_self]

private theorem labels_insert {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (s : Fin (n+2)) (k : ℕ) (hk : k ≤ n) :
    labels (insertPerm (σ, s)) k = lifted s.val (labels σ k) := by
  let x : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  change labels (insertPerm (σ, s)) x.castSucc = _
  rw [labels_val, insertPerm_castSucc, val_succAbove]
  congr 1
  exact (labels_val σ x).symm

private theorem prefix_insert {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (n+1)))
    (s : Fin (n+2)) :
    root D (labels (insertPerm (σ, s))) n = root D (labels σ) n ∧
    blocks D (labels (insertPerm (σ, s))) n = blocks D (labels σ) n := by
  apply scan_congr
  intro i hi j hj
  rw [labels_insert σ s i hi, labels_insert σ s j hj, lifted_lt]

private abbrev rank {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (n+1))) : ℕ :=
  labels σ (root D (labels σ) n)

private theorem rank_le {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    rank D σ ≤ n := by
  have h := root_le D (labels σ) n
  exact Nat.lt_succ_iff.mp (by simpa [rank, labels, Nat.lt_succ_iff.mpr h] using
    (σ ⟨_, Nat.lt_succ_iff.mpr h⟩).isLt)

private theorem inserted_state {n : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (n+1)))
    (s : Fin (n+2)) :
    let q := insertPerm (σ,s)
    let r := rank D σ
    let h := stays D (lifted s.val r) s.val (n+1)
    rank D q = (if h then lifted s.val r else s.val) ∧
    blocks D (labels q) (n+1) = blocks D (labels σ) n + (if h then 0 else 1) := by
  dsimp only
  have hs : labels (insertPerm (σ,s)) (n+1) = s.val := by
    change labels (insertPerm (σ,s)) (Fin.last (n+1)) = _
    rw [labels_val, insertPerm_last]
  obtain ⟨hr, hb⟩ := prefix_insert D σ s
  rw [rank, root, blocks, hr, hb, hs, labels_insert σ s _ (root_le D (labels σ) n)]
  by_cases h : stays D (lifted s.val (rank D σ)) s.val (n+1)
  · simp only [rank] at h ⊢
    simp only [if_pos h, add_zero, labels_insert σ s _ (root_le D (labels σ) n), and_self]
  · simp only [rank] at h ⊢
    simp only [if_neg h, hs, and_self]

private theorem split_sum {N r : ℕ} (hr : r < N) (f g : ℕ → ℚ) :
    (∑ s : Fin N, if s.val ≤ r then f s.val else g s.val) =
      (∑ s ∈ range (r+1), f s) +
        ((∑ s ∈ range N, g s) - ∑ s ∈ range (r+1), g s) := by
  rw [Fin.sum_univ_eq_sum_range (fun s => if s ≤ r then f s else g s)]
  rw [← sum_range_add_sum_Ico _ (show r+1 ≤ N by omega),
    ← sum_range_add_sum_Ico g (show r+1 ≤ N by omega)]
  have he (s : ℕ) (hs : s ∈ range (r+1)) : (if s ≤ r then f s else g s) = f s :=
    if_pos (by have := mem_range.mp hs; omega)
  have he' (s : ℕ) (hs : s ∈ Ico (r+1) N) : (if s ≤ r then f s else g s) = g s :=
    if_neg (by have := (mem_Ico.mp hs).1; omega)
  rw [sum_congr rfl he, sum_congr rfl he']
  ring

private theorem hockey (k j : ℕ) :
    (∑ s ∈ range k, ((s+j).choose j : ℚ)) = ((k+j).choose (j+1) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show k+1+j = (k+j)+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
    ring

private theorem hockey' (k j : ℕ) :
    (∑ s ∈ range k, (s.choose j : ℚ)) = (k.choose (j+1) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add, add_comm]

private abbrev C (n j : ℕ) : ℚ := ((n+j).choose j : ℚ)

private theorem c_ne (n j : ℕ) : C n j ≠ 0 := by
  exact_mod_cast Nat.choose_ne_zero (show j ≤ n+j by omega)

private theorem c_j (n j : ℕ) :
    ((j : ℚ)+1) * C n (j+1) = ((n : ℚ)+j+1) * C n j := by
  have h : ((n : ℚ)+j+1)*C n j = C n (j+1)*((j:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n+j) j
  linear_combination -h

private theorem c_n (n j : ℕ) :
    ((n : ℚ)+1) * C (n+1) j = ((n : ℚ)+j+1) * C n j := by
  have h := Nat.choose_mul_succ_eq (n+j) j
  rw [show n+j+1-j = n+1 by omega, show n+j+1 = n+1+j by omega] at h
  have h' : C n j * ((n:ℚ)+1+j) = C (n+1) j * ((n:ℚ)+1) := by exact_mod_cast h
  linear_combination -h'

private def kernel (n r j : ℕ) : ℚ := C r j / C n j

private theorem c_n_eq (n j : ℕ) :
    C (n+1) j = ((n:ℚ)+j+1)*C n j / ((n:ℚ)+1) := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact c_n n j

private theorem c_j_eq (n j : ℕ) :
    C n (j+1) = ((n:ℚ)+j+1)*C n j / ((j:ℚ)+1) := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact c_j n j

private theorem kernel_next (n r j : ℕ) :
    kernel (n+1) r j = ((n:ℚ)+1) / ((n:ℚ)+j+1) * kernel n r j := by
  unfold kernel
  rw [c_n_eq]
  have h : ((n:ℚ)+j+1) ≠ 0 := by positivity
  field_simp [c_ne]

private theorem kernel_j (n r j : ℕ) :
    kernel n r (j+1) = ((r:ℚ)+j+1) / ((n:ℚ)+j+1) * kernel n r j := by
  unfold kernel
  rw [c_j_eq r, c_j_eq n]
  have h : ((n:ℚ)+j+1) ≠ 0 := by positivity
  field_simp [c_ne]

private theorem kernel_prefix (n r j : ℕ) :
    (∑ s ∈ range (r+1), kernel (n+1) s j) =
      (((n:ℚ)+1) / ((j:ℚ)+1)) * kernel n r (j+1) := by
  unfold kernel
  rw [← sum_div, hockey, show r+1+j = r+(j+1) by omega]
  have nj : ((n:ℚ)+1) ≠ 0 := by positivity
  have jj : ((j:ℚ)+1) ≠ 0 := by positivity
  have h := (c_n n j).trans (c_j n j).symm
  have he : C (n+1) j = (((j:ℚ)+1) * C n (j+1)) / ((n:ℚ)+1) := by
    apply (eq_div_iff nj).2
    simpa [mul_comm] using h
  rw [he]
  field_simp [c_ne, nj, jj]

private theorem kernel_total (n j : ℕ) :
    (∑ s ∈ range (n+1), kernel (n+1) s j) = ((n:ℚ)+1) / ((j:ℚ)+1) := by
  rw [kernel_prefix, kernel, div_self (c_ne n (j+1)), mul_one]

private theorem step_kernel (n r j : ℕ) (hr : r < n) (t : ℚ) (d : Prop) [Decidable d] :
    (∑ s : Fin (n+1), if s.val ≤ r then
        (if d then t * kernel (n+1) s.val j else kernel (n+1) (r+1) j)
      else (if d then kernel (n+1) r j else t * kernel (n+1) s.val j)) =
      ((n:ℚ)+1) * (if d then kernel n r j + (t / ((j:ℚ)+1) - 1) * kernel n r (j+1)
        else t / ((j:ℚ)+1) * kernel n r 0 + (1 - t / ((j:ℚ)+1)) * kernel n r (j+1)) := by
  rw [split_sum (by omega : r < n+1)
    (fun s => if d then t * kernel (n+1) s j else kernel (n+1) (r+1) j)
    (fun s => if d then kernel (n+1) r j else t * kernel (n+1) s j)]
  have hk : kernel n r 0 = 1 := by simp [kernel, C]
  have htotal : (∑ s ∈ range (n+1), kernel (n+1) s j) = ((n:ℚ)+1) / ((j:ℚ)+1) :=
    kernel_total n j
  have hp := kernel_prefix n r j
  by_cases hd : d
  · simp only [if_pos hd, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    rw [hp, kernel_next, kernel_j]
    have hn : ((n:ℚ)+j+1) ≠ 0 := by positivity
    field_simp
    ring
  · simp only [if_neg hd, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, hp, htotal, hk]
    have he : ((r:ℚ)+1) * kernel (n+1) (r+1) j =
        ((n:ℚ)+1) * kernel n r (j+1) := by
      rw [kernel_next, kernel_j]
      unfold kernel
      rw [c_n_eq r]
      have h : ((n:ℚ)+j+1) ≠ 0 := by positivity
      field_simp [c_ne]
    rw [he]
    ring

private noncomputable def permMoment (D : Finset ℕ) (t : ℚ) (n j : ℕ) : ℚ :=
  ∑ σ : Equiv.Perm (Fin (n+1)), t ^ blocks D (labels σ) n * kernel (n+1) (rank D σ) j

private theorem permMoment_step (D : Finset ℕ) (t : ℚ) (n j : ℕ) :
    permMoment D t (n+1) j = ((n:ℚ)+2) *
      (if n+2 ∈ D then permMoment D t n j + (t / ((j:ℚ)+1) - 1) * permMoment D t n (j+1)
        else t / ((j:ℚ)+1) * permMoment D t n 0 + (1 - t / ((j:ℚ)+1)) * permMoment D t n (j+1)) := by
  unfold permMoment
  rw [← (permInsertEquiv (n+1)).sum_comp, Fintype.sum_prod_type]
  have inner (σ : Equiv.Perm (Fin (n+1))) :
      (∑ s : Fin (n+2),
        t ^ blocks D (labels (insertPerm (σ, s))) (n+1) *
          kernel (n+2) (rank D (insertPerm (σ, s))) j) =
        t ^ blocks D (labels σ) n * (((n:ℚ)+1)+1) *
          (if n+2 ∈ D then kernel (n+1) (rank D σ) j +
              (t / ((j:ℚ)+1) - 1) * kernel (n+1) (rank D σ) (j+1)
            else t / ((j:ℚ)+1) * kernel (n+1) (rank D σ) 0 +
              (1 - t / ((j:ℚ)+1)) * kernel (n+1) (rank D σ) (j+1)) := by
    have hh := step_kernel (n+1) (rank D σ) j (Nat.lt_succ_of_le (rank_le D σ)) t (n+2 ∈ D)
    push_cast at hh
    rw [mul_assoc, ← hh, mul_sum]
    apply sum_congr rfl
    intro s _
    have hs := inserted_state D σ s
    dsimp only at hs
    rw [hs.1, hs.2]
    by_cases h : s.val ≤ rank D σ
    · have hlt : s.val < rank D σ + 1 := by omega
      by_cases hd : n+2 ∈ D
      · have hn : ¬ rank D σ + 1 < s.val := by omega
        simp [stays, lifted, h, hd, hn, pow_succ, mul_assoc]
      · simp [stays, lifted, h, hd, hlt]
    · have hlt : rank D σ < s.val := by omega
      by_cases hd : n+2 ∈ D
      · simp [stays, lifted, h, hd, hlt]
      · have hn : ¬ s.val < rank D σ := by omega
        simp [stays, lifted, h, hd, hn, pow_succ, mul_assoc]
  change (∑ σ : Equiv.Perm (Fin (n+1)), ∑ s : Fin (n+2),
    t ^ blocks D (labels (insertPerm (σ, s))) (n+1) *
      kernel (n+2) (rank D (insertPerm (σ, s))) j) = _
  simp_rw [inner]
  have regroup (a b c : ℚ) (U V : Equiv.Perm (Fin (n+1)) → ℚ) :
      c * (a * (∑ σ, U σ) + b * (∑ σ, V σ)) =
        ∑ σ, c * (a * U σ + b * V σ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  by_cases hd : n+2 ∈ D
  · simp only [if_pos hd]
    nth_rw 1 [← one_mul (∑ σ : Equiv.Perm (Fin (n+1)),
      t ^ blocks D (labels σ) n * kernel (n+1) (rank D σ) j)]
    rw [regroup]
    apply sum_congr rfl
    intro σ _
    ring
  · simp only [if_neg hd]
    rw [regroup]
    apply sum_congr rfl
    intro σ _
    ring

private def Walk {n t : ℕ} (D : Finset ℕ) (f : Fin n → Fin t) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    (if j.val + 1 ∈ D then f j ≤ f i else f i ≤ f j)

private theorem walk_iff {n t : ℕ} (D : Finset ℕ) (f : Fin n → Fin t) :
    Walk D f ↔ ∀ x y, PLE D x y → f x ≤ f y := by
  constructor
  · intro h x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ hc ih =>
      apply ih.trans
      rcases hc with ⟨he, hd⟩ | ⟨he, hd⟩
      · simpa only [if_neg (show _ ∉ D from hd)] using h _ _ he
      · simpa only [if_pos (show _ ∈ D from hd)] using h _ _ he
  · intro h i j he
    split
    · exact h _ _ (Relation.ReflTransGen.single (Or.inr ⟨he, by assumption⟩))
    · exact h _ _ (Relation.ReflTransGen.single (Or.inl ⟨he, by assumption⟩))

private theorem walk_snoc {n t : ℕ} (D : Finset ℕ) (f : Fin (n+1) → Fin t) (b : Fin t) :
    Walk D (Fin.snoc f b) ↔ Walk D f ∧
      (if n+2 ∈ D then b ≤ f (Fin.last n) else f (Fin.last n) ≤ b) := by
  constructor
  · intro h
    refine ⟨fun i j he => ?_, ?_⟩
    · simpa using h i.castSucc j.castSucc he
    · simpa using h (Fin.last n).castSucc (Fin.last (n+1)) rfl
  · rintro ⟨h, hb⟩ i j he
    revert he
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro he
      have hi : i = (Fin.last n).castSucc := Fin.ext (by
        change n+1 = i.val+1 at he
        change i.val = n
        omega)
      subst i
      simpa using hb
    · intro he
      have hil : i ≠ Fin.last (n+1) := by
        intro hcontra
        subst i
        have := j.isLt
        change j.val = n+1+1 at he
        omega
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hil
      simpa using h i j he

private noncomputable local instance {n t : ℕ} (D : Finset ℕ) (f : Fin n → Fin t) :
    Decidable (Walk D f) := Classical.propDecidable _

private noncomputable def mapMoment (D : Finset ℕ) (t n j : ℕ) : ℚ :=
  ∑ f : Fin (n+1) → Fin t, if Walk D f then ((f (Fin.last n)).val.choose j : ℚ) else 0

private theorem color_step (m : ℕ) (k : Fin (m+1)) (j : ℕ) (d : Prop) [Decidable d] :
    (∑ b : Fin (m+1), if (if d then b ≤ k else k ≤ b) then (b.val.choose j : ℚ) else 0) =
      if d then (k.val.choose j : ℚ) + (k.val.choose (j+1) : ℚ)
      else ((m+1).choose (j+1) : ℚ) - (k.val.choose (j+1) : ℚ) := by
  by_cases hd : d
  · simp only [if_pos hd]
    change (∑ b : Fin (m+1), if b.val ≤ k.val then (b.val.choose j : ℚ) else 0) = _
    rw [split_sum k.isLt (fun b => (b.choose j : ℚ)) (fun _ => 0), hockey', Nat.choose_succ_succ',
      Nat.cast_add]
    simp
  · simp only [if_neg hd]
    change (∑ b : Fin (m+1), if k.val ≤ b.val then (b.val.choose j : ℚ) else 0) = _
    calc
      _ = ∑ b : Fin (m+1), ((b.val.choose j : ℚ) -
          if b.val < k.val then (b.val.choose j : ℚ) else 0) := by
        apply sum_congr rfl
        intro b _
        by_cases h : k.val ≤ b.val <;> simp [h, Nat.lt_of_not_ge, Nat.not_lt_of_ge]
      _ = _ := by
        rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun b => (b.choose j : ℚ)), hockey']
        congr 1
        by_cases h : k.val = 0
        · simp [h]
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h
          have hr' : r < m+1 := by have := k.isLt; omega
          simp only [hr, Nat.lt_succ_iff]
          rw [split_sum hr' (fun b => (b.choose j : ℚ)) (fun _ => 0), hockey']
          simp

private theorem mapMoment_step (D : Finset ℕ) (m n j : ℕ) :
    mapMoment D (m+1) (n+1) j =
      if n+2 ∈ D then mapMoment D (m+1) n j + mapMoment D (m+1) n (j+1)
      else ((m+1).choose (j+1) : ℚ) * mapMoment D (m+1) n 0 - mapMoment D (m+1) n (j+1) := by
  let e := (Equiv.prodComm (Fin (n+1) → Fin (m+1)) (Fin (m+1))).trans
    (Fin.snocEquiv (fun _ : Fin (n+2) => Fin (m+1)))
  unfold mapMoment
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ f : Fin (n+1) → Fin (m+1), ∑ b : Fin (m+1),
     if Walk D (Fin.snoc f b) then ((Fin.snoc (α := fun _ => Fin (m+1)) f b (Fin.last (n+1))).val.choose j : ℚ)
     else 0) = _
  have inner (f : Fin (n+1) → Fin (m+1)) :
      (∑ b : Fin (m+1),
        if Walk D (Fin.snoc f b) then ((Fin.snoc (α := fun _ => Fin (m+1)) f b (Fin.last (n+1))).val.choose j : ℚ) else 0) =
      if Walk D f then
        (if n+2 ∈ D then ((f (Fin.last n)).val.choose j : ℚ) + ((f (Fin.last n)).val.choose (j+1) : ℚ)
          else ((m+1).choose (j+1) : ℚ) - ((f (Fin.last n)).val.choose (j+1) : ℚ))
      else 0 := by
    by_cases h : Walk D f
    · simp only [walk_snoc, h, true_and, if_pos, Fin.snoc_last]
      exact color_step m (f (Fin.last n)) j (n+2 ∈ D)
    · simp [walk_snoc, h]
  simp_rw [inner]
  by_cases hd : n+2 ∈ D
  · simp only [if_pos hd, ← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    split <;> simp_all
  · simp only [if_neg hd, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    split <;> simp_all

private theorem walk_one {t : ℕ} (D : Finset ℕ) (f : Fin 1 → Fin t) : Walk D f := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem mapMoment_base (D : Finset ℕ) (t j : ℕ) :
    mapMoment D t 0 j = (t.choose (j+1) : ℚ) := by
  let e : Fin t ≃ (Fin 1 → Fin t) :=
    { toFun := fun b _ => b
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext (fun i => congrArg f (Subsingleton.elim 0 i)) }
  unfold mapMoment
  rw [← e.sum_comp]
  simp only [walk_one, if_true]
  change (∑ b : Fin t, (b.val.choose j : ℚ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun b => (b.choose j : ℚ)), hockey']

private theorem permMoment_base (D : Finset ℕ) (t : ℚ) (j : ℕ) :
    permMoment D t 0 j = t / ((j : ℚ)+1) := by
  have hu : ∀ σ : Equiv.Perm (Fin 1), rank D σ = 0 := fun σ =>
    Nat.eq_zero_of_le_zero (rank_le D σ)
  let : Unique (Equiv.Perm (Fin 1)) :=
    ⟨⟨Equiv.refl _⟩, fun σ => Equiv.ext (fun i => Subsingleton.elim _ _)⟩
  have he : (1+j).choose j = j+1 := by rw [Nat.add_comm, Nat.choose_succ_self_right]
  simp [permMoment, hu, kernel, C, he, blocks, div_eq_mul_inv]

private theorem choose_ratio (m j : ℕ) :
    (m.choose j : ℚ) * ((m+1 : ℕ) : ℚ) / ((j : ℚ)+1) = ((m+1).choose (j+1) : ℚ) := by
  apply (div_eq_iff (by positivity)).2
  have h : ((m : ℚ)+1) * (m.choose j : ℚ) = ((m+1).choose (j+1) : ℚ) * ((j:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m j
  push_cast
  rwa [mul_comm (m.choose j : ℚ)]

private theorem moments (D : Finset ℕ) (m n j : ℕ) :
    (m.choose j : ℚ) * permMoment D (↑(m+1) : ℚ) n j =
      ((n+1).factorial : ℚ) * mapMoment D (m+1) n j := by
  induction n generalizing j with
  | zero =>
    rw [permMoment_base, mapMoment_base]
    simpa [mul_div_assoc] using choose_ratio m j
  | succ n ih =>
    rw [permMoment_step, mapMoment_step, Nat.factorial_succ, Nat.cast_mul]
    have hfac : ((n+1+1 : ℕ) : ℚ) = (n:ℚ)+2 := by push_cast; ring
    rw [hfac]
    have ht : (m.choose j : ℚ) * ((↑(m+1) : ℚ) / ((j : ℚ)+1)) =
        ((m+1).choose (j+1) : ℚ) := by rw [← mul_div_assoc, choose_ratio]
    have hs : ((m+1).choose (j+1) : ℚ) =
        (m.choose j : ℚ) + (m.choose (j+1) : ℚ) := by rw [Nat.choose_succ_succ', Nat.cast_add]
    by_cases hd : n+2 ∈ D
    · simp only [if_pos hd]
      linear_combination
        ((n:ℚ)+2) * (ih j + ih (j+1)) +
        ((n:ℚ)+2) * permMoment D (↑(m+1) : ℚ) n (j+1) * (ht + hs)
    · simp only [if_neg hd]
      have h0 := ih 0
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
      linear_combination
        ((n:ℚ)+2) * (((m+1).choose (j+1) : ℚ) * h0 - ih (j+1)) +
        ((n:ℚ)+2) * ((permMoment D (↑(m+1) : ℚ) n 0 -
          permMoment D (↑(m+1) : ℚ) n (j+1)) * ht -
          permMoment D (↑(m+1) : ℚ) n (j+1) * hs)

private theorem mapMoment_zero (D : Finset ℕ) (t n : ℕ) :
    mapMoment D t n 0 = (orderPoly (n := n+1) D t : ℚ) := by
  classical
  have he : {f : Fin (n+1) → Fin t // Walk D f} ≃
      {f : Fin (n+1) → Fin t // ∀ x y, PLE D x y → f x ≤ f y} :=
    Equiv.subtypeEquivRight (walk_iff D)
  rw [orderPoly, ← Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold mapMoment
  simpa only [Nat.choose_zero_right, Nat.cast_one] using
    (sum_boole (R := ℚ) (Walk D) (univ : Finset (Fin (n+1) → Fin t)))

private theorem blocks_pos (D : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) : 0 < blocks D a n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [blocks]; split <;> omega

theorem identity (n : ℕ) (D : Finset ℕ) (t : ℕ) :
    n.factorial * orderPoly (n := n) D t = ∑ σ : Equiv.Perm (Fin n), t ^ bl D σ := by
  classical
  cases n with
  | zero =>
    let : Unique (Equiv.Perm (Fin 0)) :=
      ⟨⟨Equiv.refl _⟩, fun σ => Equiv.ext (fun i => i.elim0)⟩
    let : Unique {f : Fin 0 → Fin t // ∀ x y, PLE D x y → f x ≤ f y} :=
      ⟨⟨⟨Fin.elim0, fun x => x.elim0⟩⟩, fun f => Subtype.ext (funext fun i => i.elim0)⟩
    simp [orderPoly, bl_scan, roots]
  | succ n =>
    cases t with
    | zero =>
      let : IsEmpty {f : Fin (n+1) → Fin 0 // ∀ x y, PLE D x y → f x ≤ f y} :=
        ⟨fun f => (f.val (Fin.last n)).elim0⟩
      rw [orderPoly, Nat.card_of_isEmpty, mul_zero]
      symm
      apply sum_eq_zero
      intro σ _
      rw [bl_blocks, zero_pow (Nat.ne_of_gt (blocks_pos D _ _))]
    | succ m =>
      have h := (moments D m n 0).symm
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mapMoment_zero, permMoment,
        kernel, C, Nat.add_zero, div_self (one_ne_zero : (1:ℚ) ≠ 0), mul_one, ← bl_blocks] at h
      exact_mod_cast h

end OMA.P_arxiv_2607_11225

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_11225.main := by
  intro n D _ t
  exact OMA.P_arxiv_2607_11225.identity n D t

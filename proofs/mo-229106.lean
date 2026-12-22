import OMAStatements.S_mo_229106

open OMA.S_mo_229106

noncomputable def box (d r : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r).filter (fun x => ∑ i, |x i| ≤ (r : ℤ))

lemma mem_box {d r : ℕ} {x : Fin d → ℤ} : x ∈ box d r ↔ ∑ i, |x i| ≤ (r : ℤ) := by
  simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have : |x i| ≤ ∑ i, |x i| :=
      Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    exact abs_le.mp (le_trans this h)

lemma fibre {d r : ℕ} {j : ℤ} (hj : |j| ≤ (r : ℤ)) :
    (box (d + 1) r).filter (fun x => x 0 = j) =
      (box d (r - j.natAbs)).map ⟨Fin.cons j, Fin.cons_right_injective (α := fun _ : Fin (d + 1) => ℤ) j⟩ := by
  have hjn : j.natAbs ≤ r := by rw [abs_le] at hj; omega
  have hcast : (((r - j.natAbs : ℕ)) : ℤ) = (r : ℤ) - |j| := by
    rw [Nat.cast_sub hjn, Int.natCast_natAbs]
  ext x
  simp only [Finset.mem_filter, Finset.mem_map, mem_box, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Fin.tail x, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, h2] at h1
      rw [hcast]
      have : ∑ i : Fin d, |Fin.tail x i| = ∑ i : Fin d, |x i.succ| := rfl
      rw [this]
      linarith
    · rw [← h2]
      exact Fin.cons_self_tail x
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, by simp⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hcast] at hy
    linarith

lemma sum_Icc_natAbs (F : ℕ → ℕ) (r : ℕ) :
    ∑ j ∈ Finset.Icc (-(r : ℤ)) r, F j.natAbs = F 0 + 2 * ∑ a ∈ Finset.range r, F (a + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hI : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
        insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) r)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

lemma hock (r k : ℕ) : ∑ i ∈ Finset.range r, i.choose k = r.choose (k + 1) := by
  induction r with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ']; ring

lemma count_succ (d r : ℕ) :
    count (d + 1) r = count d r + 2 * ∑ i ∈ Finset.range r, count d i := by
  have h1 : ∑ i ∈ Finset.range r, count d i =
      ∑ k ∈ Finset.range (d + 1), 2 ^ k * d.choose k * r.choose (k + 1) := by
    unfold count
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hock]
  rw [h1]
  unfold count
  have h2 : ∑ k ∈ Finset.range (d + 1), 2 ^ (k + 1) * d.choose (k + 1) * r.choose (k + 1) =
      ∑ k ∈ Finset.range d, 2 ^ (k + 1) * d.choose (k + 1) * r.choose (k + 1) := by
    rw [Finset.sum_range_succ]
    simp
  have h3 : ∑ k ∈ Finset.range (d + 1), 2 ^ (k + 1) * d.choose k * r.choose (k + 1) =
      2 * ∑ k ∈ Finset.range (d + 1), 2 ^ k * d.choose k * r.choose (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_range_succ' (fun k => 2 ^ k * (d + 1).choose k * r.choose k) (d + 1),
    Finset.sum_range_succ' (fun k => 2 ^ k * d.choose k * r.choose k) d]
  simp only [Nat.choose_succ_succ', mul_add, add_mul, Finset.sum_add_distrib]
  rw [h2, h3]
  simp
  ring

lemma card_box (d : ℕ) : ∀ r : ℕ, (box d r).card = count d r := by
  induction d with
  | zero => intro r; simp [box, count]
  | succ d ih =>
    intro r
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.Icc (-(r : ℤ)) r)]
    · have h : ∀ j ∈ Finset.Icc (-(r : ℤ)) r,
          ((box (d + 1) r).filter (fun x => x 0 = j)).card = count d (r - j.natAbs) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [fibre (abs_le.mpr hj), Finset.card_map, ih]
      have hs : ∑ a ∈ Finset.range r, count d (r - (a + 1)) =
          ∑ i ∈ Finset.range r, count d i := by
        rw [← Finset.sum_range_reflect (fun i => count d i) r]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        congr 1
        omega
      rw [Finset.sum_congr rfl h, sum_Icc_natAbs (fun a => count d (r - a)) r, count_succ, hs]
      simp
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      rw [mem_box] at hx
      have : |x 0| ≤ ∑ i, |x i| :=
        Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ 0)
      exact Finset.mem_Icc.mpr (abs_le.mp (le_trans this hx))

theorem OMA.solution : type_of% @OMA.S_mo_229106.main := by
  intro d r
  have hset : ∀ d r : ℕ, {x : Fin d → ℤ | ∑ i, |x i| ≤ (r : ℤ)} = ↑(box d r) := by
    intro d r
    ext x
    simp [mem_box]
  refine ⟨?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset, card_box]
  · intro j hj
    have hjn : j.natAbs ≤ r := by rw [abs_le] at hj; omega
    have h := fibre (d := d) hj
    have e : {x : Fin (d + 1) → ℤ | ∑ i, |x i| ≤ (r : ℤ) ∧ x 0 = j} =
        ↑((box (d + 1) r).filter (fun x => x 0 = j)) := by
      ext x
      simp [mem_box]
    rw [e, Set.ncard_coe_finset, h, Finset.card_map, card_box]

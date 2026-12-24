import OMAStatements.S_mo_203962

-- Credit: @para1lel
-- Group rows by length and columns by height. The Hall detachment step
-- characterizes feasible color totals by integer multiplicities in each block.
-- The remaining allocation problem prescribes the increments of the cut minimum.
-- Cut formulation: Chow and Tiefenbruck, The Latin Tableau Conjecture, Theorem 1.


namespace FerrersRoot

open OMA.S_mo_203962

-- The cut bound is from mo-203962.R1, credited to @perturbedmuffin.
private lemma coordinate_capacity {A : Type*} (c v : A → ℕ)
    (h : ∀ a b, c a = c b → v a = v b → a = b) (k r : ℕ) :
    ({a : A | c a < k ∧ v a < r} : Set A).ncard ≤ k * r := by
  have hcap := Set.ncard_le_ncard_of_injOn
    (s := {a : A | c a < k ∧ v a < r}) (t := Set.Iio k ×ˢ Set.Iio r)
    (fun a => (c a, v a)) (fun _ ha => ha)
    (fun x _ y _ ht => h x y (congrArg Prod.fst ht) (congrArg Prod.snd ht))
    ((Set.finite_Iio k).prod (Set.finite_Iio r))
  simpa only [Set.ncard_prod, Set.ncard_Iio_nat] using hcap

private lemma prefix_le_cut {D : YoungDiagram} {c : D.cells → ℕ} (hc : Proper c)
    (k r s : ℕ) : prefixCount c k ≤ k * (r + s) +
      ({x : D.cells | r ≤ x.val.1 ∧ s ≤ x.val.2} : Set D.cells).ncard := by
  let R := {x : D.cells | c x < k ∧ x.val.1 < r}
  let C := {x : D.cells | c x < k ∧ x.val.2 < s}
  let E := {x : D.cells | r ≤ x.val.1 ∧ s ≤ x.val.2}
  have hR : R.ncard ≤ k * r := by
    apply coordinate_capacity c (fun x => x.val.1) _ k r
    intro x y hcol hrow
    by_contra hne
    exact hc x y hne (Or.inl hrow) hcol
  have hC : C.ncard ≤ k * s := by
    apply coordinate_capacity c (fun x => x.val.2) _ k s
    intro x y hcol hcolumn
    by_contra hne
    exact hc x y hne (Or.inr hcolumn) hcol
  have hsub : {x : D.cells | c x < k} ⊆ (R ∪ C) ∪ E := by
    intro x hx
    by_cases hr : x.val.1 < r
    · exact Or.inl (Or.inl ⟨hx, hr⟩)
    by_cases hs : x.val.2 < s
    · exact Or.inl (Or.inr ⟨hx, hs⟩)
    exact Or.inr ⟨le_of_not_gt hr, le_of_not_gt hs⟩
  change _ ≤ k * (r + s) + E.ncard
  calc
    prefixCount c k ≤ ((R ∪ C) ∪ E).ncard := Set.ncard_le_ncard hsub
    _ ≤ (R ∪ C).ncard + E.ncard := Set.ncard_union_le _ _
    _ ≤ (R.ncard + C.ncard) + E.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ k * (r + s) + E.ncard := by rw [Nat.mul_add]; omega

-- The prefix counting identity is from mo-203962.R2, credited to @ordinarybob.
private lemma prefix_step {D : YoungDiagram} (c : D.cells → ℕ) (k : ℕ) :
    prefixCount c (k + 1) = prefixCount c k + frequency c k := by
  unfold prefixCount frequency
  have hsplit : {x : D.cells | c x < k + 1} = {x | c x < k} ∪ {x | c x = k} := by
    ext x
    change c x < k + 1 ↔ c x < k ∨ c x = k
    omega
  rw [hsplit, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr (fun x hlt heq => (ne_of_lt (show c x < k from hlt)) heq)

theorem from_profile (D : YoungDiagram) (α : ℕ → ℕ)
    (hα : ∀ k, α k = sInf {v : ℕ | ∃ r s : ℕ, v = k * (r + s) +
      ({x : D.cells | r ≤ x.val.1 ∧ s ≤ x.val.2} : Set D.cells).ncard})
    (d : D.cells → Fin (max (D.rowLen 0) (D.colLen 0)))
    (hd : ∀ p q : D.cells, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → d p ≠ d q)
    (hf : ∀ t, Nat.card {p : D.cells // d p = t} = α (t.val + 1) - α t.val) :
    ∃ c : D.cells → ℕ, Proper c ∧ Antitone (frequency c) ∧
      ∀ other : D.cells → ℕ, Proper other → Antitone (frequency other) →
        ∀ k, prefixCount other k ≤ prefixCount c k := by
  let N := max (D.rowLen 0) (D.colLen 0)
  let cap (k r s : ℕ) := k * (r + s) +
    ({x : D.cells | r ≤ x.val.1 ∧ s ≤ x.val.2} : Set D.cells).ncard
  have hle (k r s : ℕ) : α k ≤ cap k r s := by
    rw [hα]
    apply csInf_le'
    exact ⟨r, s, rfl⟩
  have hmin (k : ℕ) : ∃ r s, α k = cap k r s := by
    let S := {v : ℕ | ∃ r s : ℕ, v = cap k r s}
    have hS : S.Nonempty := ⟨_, 0, 0, rfl⟩
    rw [hα]
    exact csInf_mem hS
  have hzero : α 0 = 0 := by
    have htail : ({x : D.cells | D.colLen 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set D.cells) = ∅ := by
      ext x
      change (D.colLen 0 ≤ x.val.1 ∧ 0 ≤ x.val.2) ↔ False
      have hrow := (YoungDiagram.mem_iff_lt_colLen.mp x.property).trans_le
        (D.colLen_anti 0 x.val.2 (Nat.zero_le _))
      exact iff_false_intro (fun h => (Nat.not_le_of_lt hrow) h.1)
    have h := hle 0 (D.colLen 0) 0
    dsimp only [cap] at h
    rw [htail, Set.ncard_empty, Nat.zero_mul, Nat.add_zero] at h
    exact Nat.eq_zero_of_le_zero h
  have hmono : Monotone α := by
    intro k l hkl
    obtain ⟨r, s, h⟩ := hmin l
    rw [h]
    exact (hle k r s).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hkl) _)
  have hanti : Antitone (fun k : ℕ => α (k + 1) - α k) := by
    apply antitone_nat_of_succ_le
    intro k
    change α (k + 2) - α (k + 1) ≤ α (k + 1) - α k
    obtain ⟨r, s, h⟩ := hmin (k + 1)
    have h₀ := hle k r s
    have h₂ := hle (k + 2) r s
    have hm₀ : α k ≤ α (k + 1) := hmono (Nat.le_succ k)
    have hm₁ : α (k + 1) ≤ α (k + 2) := hmono (Nat.le_succ (k + 1))
    simp only [cap, Nat.add_mul, Nat.one_mul] at h h₀ h₂
    omega
  let c (x : D.cells) := (d x).val
  have hfreq (k : ℕ) (hk : k < N) : frequency c k = α (k + 1) - α k := by
    let t : Fin N := ⟨k, hk⟩
    have hset : {x : D.cells | c x = k} = {x : D.cells | d x = t} := by
      ext x
      change (d x).val = k ↔ d x = t
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    unfold frequency
    rw [hset]
    exact hf t
  have hfreq_zero (k : ℕ) (hk : N ≤ k) : frequency c k = 0 := by
    have hset : {x : D.cells | c x = k} = ∅ := by
      ext x
      change (d x).val = k ↔ False
      exact iff_false_intro (ne_of_lt ((d x).isLt.trans_le hk))
    simp [frequency, hset]
  refine ⟨c, fun p q hne hadj heq => hd p q hne hadj (Fin.ext heq), ?_, ?_⟩
  · intro i j hij
    by_cases hj : j < N
    · rw [hfreq i (hij.trans_lt hj), hfreq j hj]
      exact hanti hij
    · rw [hfreq_zero j (le_of_not_gt hj)]
      exact Nat.zero_le _
  · have hpref (k : ℕ) (hk : k ≤ N) : prefixCount c k = α k := by
      induction k with
      | zero => simp [prefixCount, hzero]
      | succ k ih =>
        rw [prefix_step, ih ((Nat.le_succ k).trans hk), hfreq k (Nat.lt_of_succ_le hk)]
        exact Nat.add_sub_of_le (hmono (Nat.le_succ k))
    intro other hother _ k
    by_cases hk : k ≤ N
    · rw [hpref k hk]
      obtain ⟨r, s, h⟩ := hmin k
      rw [h]
      exact prefix_le_cut hother k r s
    · have hall : {x : D.cells | c x < k} = Set.univ :=
        Set.eq_univ_of_forall (fun x => (d x).isLt.trans_le (le_of_not_ge hk))
      unfold prefixCount
      rw [hall]
      exact Set.ncard_le_ncard (Set.subset_univ _)

end FerrersRoot

namespace OMA.R_mo_203962_R3

open Classical in
/-- Integral block counts characterize the feasible color-frequency vectors. -/
def H1 : Prop := ∀ (D : YoungDiagram) (N : ℕ) (ν : Fin N → ℕ),
  let R := Fin (D.colLen 0)
  let C := Fin (D.rowLen 0)
  let I := Fin (D.rowLen 0 + 1)
  let J := Fin (D.colLen 0 + 1)
  let row : R → I := fun r => ⟨D.rowLen r, Nat.lt_succ_of_le (D.rowLen_anti 0 r (Nat.zero_le _))⟩
  let col : C → J := fun s => ⟨D.colLen s, Nat.lt_succ_of_le (D.colLen_anti 0 s (Nat.zero_le _))⟩
  let h := fun i => Fintype.card {r // row r = i}
  let w := fun j => Fintype.card {s // col s = j}
  let block := fun i j => ∃ (r : R) (s : C), row r = i ∧ col s = j ∧ (r.val,s.val) ∈ D
  (∃ d : D.cells → Fin N,
    (∀ p q : D.cells, p ≠ q → (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → d p ≠ d q) ∧
    ∀ t, Nat.card {p : D.cells // d p = t} = ν t) ↔
  ∃ m : I → J → Fin N → ℕ,
    (∀ i j, ∑ t, m i j t = if block i j then h i * w j else 0) ∧
    (∀ i t, (∑ j, m i j t) ≤ h i) ∧ (∀ j t, (∑ i, m i j t) ≤ w j) ∧
    ∀ t, (∑ i, ∑ j, m i j t) = ν t

open Classical in
/-- Allocate the successive cut increments in the occupied rectangles. -/
def H2 : Prop := ∀ D : YoungDiagram,
  let N := max (D.rowLen 0) (D.colLen 0)
  let α := fun k : ℕ => sInf {v : ℕ | ∃ r s : ℕ, v = k*(r+s) +
    ({p : D.cells | r ≤ p.val.1 ∧ s ≤ p.val.2} : Set D.cells).ncard}
  let ν := fun t : Fin N => α (t.val+1) - α t.val
  let R := Fin (D.colLen 0)
  let C := Fin (D.rowLen 0)
  let I := Fin (D.rowLen 0 + 1)
  let J := Fin (D.colLen 0 + 1)
  let row : R → I := fun r => ⟨D.rowLen r, Nat.lt_succ_of_le (D.rowLen_anti 0 r (Nat.zero_le _))⟩
  let col : C → J := fun s => ⟨D.colLen s, Nat.lt_succ_of_le (D.colLen_anti 0 s (Nat.zero_le _))⟩
  let h := fun i => Fintype.card {r // row r = i}
  let w := fun j => Fintype.card {s // col s = j}
  let block := fun i j => ∃ (r : R) (s : C), row r = i ∧ col s = j ∧ (r.val,s.val) ∈ D
  ∃ m : I → J → Fin N → ℕ,
    (∀ i j, ∑ t, m i j t = if block i j then h i * w j else 0) ∧
    (∀ i t, (∑ j, m i j t) ≤ h i) ∧ (∀ j t, (∑ i, m i j t) ≤ w j) ∧
    ∀ t, (∑ i, ∑ j, m i j t) = ν t

theorem main : H1 → H2 → type_of% @OMA.S_mo_203962.main := by
  intro realize allocate D
  let N := max (D.rowLen 0) (D.colLen 0)
  let α := fun k : ℕ => sInf {v : ℕ | ∃ r s : ℕ, v = k*(r+s) +
    ({p : D.cells | r ≤ p.val.1 ∧ s ≤ p.val.2} : Set D.cells).ncard}
  obtain ⟨d,hd,hf⟩ := (realize D N (fun t => α (t.val+1) - α t.val)).mpr (allocate D)
  exact FerrersRoot.from_profile D α (fun _ => rfl) d hd hf

end OMA.R_mo_203962_R3

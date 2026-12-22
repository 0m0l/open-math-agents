import OMAStatements.S_oeis_a288250

-- Reduction oeis-a288250.R1
-- Credit: @nixhound

namespace OMA.R_oeis_a288250_R1

open OMA.S_oeis_a288250

theorem separation_iff (a b c d : ℤ × ℤ) (hn : det (b-a) (d-c) ≠ 0) :
    Disjoint (segment ℝ (overReals a) (overReals b))
      (segment ℝ (overReals c) (overReals d)) ↔ (((det (c-a) (d-c) : ℚ) / det (b-a) (d-c)) ∉ Set.Icc 0 1 ∨ ((det (c-a) (b-a) : ℚ) / det (b-a) (d-c)) ∉ Set.Icc 0 1) := by
  let T : ℚ × ℚ := (((det (c-a) (d-c) : ℚ) / det (b-a) (d-c)), ((det (c-a) (b-a) : ℚ) / det (b-a) (d-c)))
  let P (u v : ℤ × ℤ) (t : ℝ) := overReals u + t • (overReals v - overReals u)
  have eq_iff (s t : ℝ) : P a b s = P c d t ↔ s = (T.1 : ℝ) ∧ t = (T.2 : ℝ) := by
    rcases a with ⟨ax,ay⟩
    rcases b with ⟨bx,by'⟩
    rcases c with ⟨cx,cy⟩
    rcases d with ⟨dx,dy⟩
    simp [det] at hn
    have nz : ((bx:ℝ)-ax)*(dy-cy)-((by':ℝ)-ay)*(dx-cx) ≠ 0 := by exact_mod_cast hn
    simp [T,det,P,overReals,Prod.ext_iff]
    constructor
    · rintro ⟨hx,hy⟩
      constructor
      · apply (eq_div_iff nz).2
        linear_combination ((dy:ℝ)-cy)*hx - ((dx:ℝ)-cx)*hy
      · apply (eq_div_iff nz).2
        linear_combination ((by':ℝ)-ay)*hx - ((bx:ℝ)-ax)*hy
    · rintro ⟨hs,ht⟩
      have es := (eq_div_iff nz).1 hs
      have et := (eq_div_iff nz).1 ht
      constructor
      · apply mul_right_cancel₀ nz
        linear_combination ((bx:ℝ)-ax)*es - ((dx:ℝ)-cx)*et
      · apply mul_right_cancel₀ nz
        linear_combination ((by':ℝ)-ay)*es - ((dy:ℝ)-cy)*et
  rw [Set.disjoint_iff]
  simp only [segment_eq_image' ℝ, Set.subset_def, Set.mem_inter_iff, Set.mem_image,
    Set.mem_empty_iff_false]
  change (∀ z, ((∃ s ∈ Set.Icc 0 1, P a b s = z) ∧
    (∃ t ∈ Set.Icc 0 1, P c d t = z)) → False) ↔ _
  have castI (q : ℚ) : (q : ℝ) ∈ Set.Icc 0 1 ↔ q ∈ Set.Icc 0 1 := by
    simp only [Set.mem_Icc]; norm_cast
  constructor
  · intro h
    by_contra! hbad
    have hs : T.1 ∈ Set.Icc 0 1 ∧ T.2 ∈ Set.Icc 0 1 := by
      simpa [T] using hbad
    exact h _ ⟨⟨_,(castI _).2 hs.1,(eq_iff _ _).2 ⟨rfl,rfl⟩⟩,⟨_,(castI _).2 hs.2,rfl⟩⟩
  · rintro h _ ⟨⟨s,hs,rfl⟩,⟨t,ht,he⟩⟩
    obtain ⟨rfl,rfl⟩ := (eq_iff _ _).1 he.symm
    exact h.elim (fun f => f ((castI _).1 hs)) (fun f => f ((castI _).1 ht))

theorem valid_iff {n : ℕ} (v : Fin n → ℤ × ℤ) : Valid v ↔
  (let edge := fun i => v (nextVertex i) - v i
  (∀ i j, i ≠ j → det (edge i) (edge j) ≠ 0) ∧
  ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
    let D : ℚ := det (edge i) (edge j)
    let w := v j - v i
    (det w (edge j) : ℚ) / D ∉ Set.Icc 0 1 ∨ (det w (edge i) : ℚ) / D ∉ Set.Icc 0 1) := by
  constructor <;> rintro ⟨h,s⟩ <;> refine ⟨h,?_⟩ <;> intro i j ij hi hj
  · exact (separation_iff _ _ _ _ (h i j ij)).1 (s i j ij hi hj)
  · exact (separation_iff _ _ _ _ (h i j ij)).2 (s i j ij hi hj)

/-- The area ceiling in the seven sizes, tested only on rationally admissible polygons. -/
def H1 : Prop := ∀ n : ℕ, 22 ≤ n → n ≤ 28 → ∀ x y : Equiv.Perm (Fin n),
  let v := point x y
  (let edge := fun i => v (nextVertex i) - v i
  (∀ i j, i ≠ j → det (edge i) (edge j) ≠ 0) ∧
  ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
    let D : ℚ := det (edge i) (edge j)
    let w := v j - v i
    (det w (edge j) : ℚ) / D ∉ Set.Icc 0 1 ∨ (det w (edge i) : ℚ) / D ∉ Set.Icc 0 1) → twiceArea v ≤ (if n = 22 then 778 else 2*n^2 - 9*(n-1))

open Classical in
/-- Count symmetry keys on the specified area layer, without maximizing over competitors. -/
def H2 : Prop := ∀ n : ℕ, 22 ≤ n → n ≤ 28 →
  ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    let v := point p.1 p.2
    (let edge := fun i => v (nextVertex i) - v i
    (∀ i j, i ≠ j → det (edge i) (edge j) ≠ 0) ∧
    ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
      let D : ℚ := det (edge i) (edge j)
      let w := v j - v i
      (det w (edge j) : ℚ) / D ∉ Set.Icc 0 1 ∨ (det w (edge i) : ℚ) / D ∉ Set.Icc 0 1) ∧
    twiceArea v = (if n = 22 then 778 else 2*n^2 - 9*(n-1))).image (canonKey n)).card = ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0

theorem count_exact (n : ℕ) (lo : 22 ≤ n) (hi : n ≤ 28) (upper : H1) (counts : H2) :
    a n = (([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0) := by
  classical
  have pos : 0 < (([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0) := by interval_cases n <;> decide
  rw [← counts n lo hi, Finset.card_pos, Finset.image_nonempty] at pos
  obtain ⟨q,hq⟩ := pos
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq
  have same : maxParams n = (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    let v := point p.1 p.2
    (let edge := fun i => v (nextVertex i) - v i
    (∀ i j, i ≠ j → det (edge i) (edge j) ≠ 0) ∧
    ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
      let D : ℚ := det (edge i) (edge j)
      let w := v j - v i
      (det w (edge j) : ℚ) / D ∉ Set.Icc 0 1 ∨ (det w (edge i) : ℚ) / D ∉ Set.Icc 0 1) ∧
    twiceArea v = (if n = 22 then 778 else 2*n^2 - 9*(n-1))) := by
    ext p
    simp only [maxParams,Finset.mem_filter,Finset.mem_univ,true_and,valid_iff]
    constructor <;> rintro ⟨hv,ha⟩ <;> refine ⟨hv,?_⟩
    · exact le_antisymm (upper n lo hi _ _ hv) (hq.2 ▸ ha q hq.1)
    · intro r hr
      exact ha ▸ upper n lo hi _ _ hr
  simpa only [a,same] using counts n lo hi

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288250.main := by
  intro h k
  exact ⟨count_exact 22 (by decide) (by decide) h k, count_exact 23 (by decide) (by decide) h k,
    count_exact 24 (by decide) (by decide) h k, count_exact 25 (by decide) (by decide) h k,
    count_exact 26 (by decide) (by decide) h k, count_exact 27 (by decide) (by decide) h k,
    count_exact 28 (by decide) (by decide) h k⟩

end OMA.R_oeis_a288250_R1

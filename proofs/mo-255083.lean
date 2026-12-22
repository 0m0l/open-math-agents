import OMAStatements.S_mo_255083

open OMA.S_mo_255083

namespace OMA.P_mo_255083

abbrev Q : ℤ → Type := fun _ => ℚ
abbrev V := DirectSum ℤ Q

def mm (c : ℚ) (r : ℕ) : MultilinearMap ℚ (fun _ : Fin r => V) V :=
  (if r = 3 then c else 0) • (DirectSum.lof ℚ ℤ Q (-1)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℚ (Fin r) ℚ).compLinearMap
      (fun _ => DirectSum.component ℚ ℤ Q 0))

lemma mm_apply (c : ℚ) (r : ℕ) (w : Fin r → V) :
    mm c r w = (if r = 3 then c else 0) • DirectSum.of Q (-1) (∏ i, w i 0) := by
  simp only [mm, MultilinearMap.smul_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, DirectSum.lof_eq_of]
  rfl

lemma mm_zero0 (c : ℚ) (r : ℕ) (w : Fin r → V) : (mm c r w) 0 = 0 := by
  rw [mm_apply, DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by norm_num), smul_zero]

lemma mm_coord (c : ℚ) (r : ℕ) (w : Fin r → V) (i : Fin r) (h : w i 0 = 0) : mm c r w = 0 := by
  rw [mm_apply, Finset.prod_eq_zero (Finset.mem_univ i) h]
  simp

lemma mm_ne (c : ℚ) (r : ℕ) (h : r ≠ 3) : mm c r = 0 := by
  refine MultilinearMap.ext fun w => ?_
  rw [mm_apply, if_neg h, zero_smul]
  rfl

def alg (c : ℚ) : AInfinityAlgebra ℚ Q where
  m := mm c
  homogeneous := by
    intro r _ d a e he
    rw [mm_apply, DirectSum.smul_apply]
    by_cases h3 : r = 3
    swap
    · simp [h3]
    subst h3
    by_cases hd : ∀ i, d i = 0
    · rw [DirectSum.of_eq_of_ne _ _ _ ?_, smul_zero]
      intro h
      apply he
      subst h
      simp [hd]
    · push_neg at hd
      obtain ⟨i, hi⟩ := hd
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi))]
      simp
  stasheff := by
    intro n _ d a v
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro s hs
    simp only [Finset.mem_range] at hr
    dsimp only
    rw [mm_coord c (r + 1 + (n - r - s)) _ ⟨r, by omega⟩ ?_, smul_zero]
    simp [splice, mm_zero0]

lemma alg_m (c : ℚ) : (alg c).m = mm c := rfl

def F1 : MultilinearMap ℚ (fun _ : Fin 1 => V) V :=
  MultilinearMap.ofSubsingleton ℚ V V (0 : Fin 1) ((2 : ℚ) • LinearMap.id)

lemma F1_apply (w : Fin 1 → V) : F1 w = (2 : ℚ) • w 0 := rfl

def ff : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V
  | 1 => F1
  | _ => 0

lemma ff_ne (r : ℕ) (h : r ≠ 1) : ff r = 0 := by
  rcases r with _ | _ | r
  · rfl
  · exact absurd rfl h
  · rfl

theorem comp_sum : ∀ n : ℕ, ∀ c ∈ compositions n, c.sum = n
  | 0 => by intro c hc; simp [compositions] at hc; subst hc; rfl
  | n + 1 => by
    intro c hc
    simp only [compositions, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨i, _, rest, hrest, rfl⟩ := hc
    have := comp_sum (n - i.1) rest hrest
    have hi := i.2
    simp only [List.sum_cons]
    omega
decreasing_by all_goals (have := i.2; omega)

lemma slice_zero {n : ℕ} (v : Fin n → V) : slice v 0 n = v := by
  funext j
  simp [slice, extVec, j.2]

lemma eval1 (κ : ℚ) (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V)
    (hG : ∀ w : Fin 1 → V, G 1 w = κ • w 0) :
    ∀ (k : ℕ) (hk : k = 1) (w : Fin k → V), G k w = κ • w ⟨0, by omega⟩ := by
  rintro k rfl w
  exact hG w

lemma comp3 : compositions 3 = [[1, 1, 1], [1, 2], [2, 1], [3]] := by
  simp [compositions, List.finRange_succ]


lemma term_zero (c : ℚ) (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V) {n r s t : ℕ}
    (v : Fin n → V) (hs : s ≠ 3) (z : ℤ) :
    z • G (r + 1 + t) (splice v r s t (mm c s (slice v r s))) = 0 := by
  rw [mm_ne c s hs, MultilinearMap.zero_apply,
    (G _).map_coord_zero ⟨r, by omega⟩ (by simp [splice]), smul_zero]

lemma lhs3 (c κ : ℚ) (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V)
    (hG : ∀ w : Fin 1 → V, G 1 w = κ • w 0) (d : Fin 3 → ℤ) (v : Fin 3 → V) :
    (∑ r ∈ Finset.range 3, ∑ s ∈ Finset.Icc 1 (3 - r),
      signZ (((r * s + (3 - r - s) : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
        G (r + 1 + (3 - r - s)) (splice v r s (3 - r - s) (mm c s (slice v r s))))
      = κ • mm c 3 v := by
  rw [Finset.sum_eq_single_of_mem 0 (by simp), Finset.sum_eq_single_of_mem 3 (by simp)]
  · show signZ (((0 * 3 + 0 : ℕ) : ℤ) + (2 - ((3 : ℕ) : ℤ)) * ∑ j : Fin 0, extDeg d j.1) •
      G 1 (splice v 0 3 0 (mm c 3 (slice v 0 3))) = _
    rw [hG, slice_zero]
    simp [signZ, splice]
  · intro s _ hs3
    exact term_zero c G v hs3 _
  · intro r hr hr0
    apply Finset.sum_eq_zero
    intro s hs
    simp only [Finset.mem_range, Finset.mem_Icc] at hr hs
    exact term_zero c G v (by omega) _

lemma lhsF (c : ℚ) (n : ℕ) (hn : 1 ≤ n) (d : Fin n → ℤ) (v : Fin n → V) :
    (∑ r ∈ Finset.range n, ∑ s ∈ Finset.Icc 1 (n - r),
      signZ (((r * s + (n - r - s) : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
        ff (r + 1 + (n - r - s)) (splice v r s (n - r - s) (mm c s (slice v r s))))
      = (2 : ℚ) • mm c n v := by
  rw [Finset.sum_eq_single_of_mem 0 (by simp; omega),
    Finset.sum_eq_single_of_mem n (by simp; omega)]
  · have e : n - 0 - n = 0 := by omega
    rw [e]
    show signZ (((0 * n + 0 : ℕ) : ℤ) + (2 - (n : ℤ)) * ∑ j : Fin 0, extDeg d j.1) •
      F1 (splice v 0 n 0 (mm c n (slice v 0 n))) = _
    rw [F1_apply, slice_zero]
    simp [signZ, splice]
  · intro s hs hsn
    simp only [Finset.mem_Icc] at hs
    rw [ff_ne _ (by omega), MultilinearMap.zero_apply, smul_zero]
  · intro r hr hr0
    apply Finset.sum_eq_zero
    intro s hs
    rw [ff_ne _ (by omega), MultilinearMap.zero_apply, smul_zero]

lemma prod3 (F : Fin [1, 1, 1].length → ℚ) :
    ∏ p, F p = F ⟨0, by simp⟩ * F ⟨1, by simp⟩ * F ⟨2, by simp⟩ := Fin.prod_univ_three F

lemma rhs3 (c' κ : ℚ) (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V)
    (hG : ∀ w : Fin 1 → V, G 1 w = κ • w 0) (d : Fin 3 → ℤ) (v : Fin 3 → V) :
    ((compositions 3).map fun c =>
        signZ (∑ vIdx : Fin c.length, ∑ uIdx : Fin c.length,
            if uIdx.1 < vIdx.1 then
              ((c.get vIdx : ℤ) - 1) *
                ((c.get uIdx : ℤ) + ∑ j : Fin (c.get uIdx), extDeg d ((c.take uIdx.1).sum + j.1))
            else 0) •
          mm c' c.length (fun p : Fin c.length =>
            G (c.get p) (fun j : Fin (c.get p) => extVec v ((c.take p.1).sum + j.1)))).sum
      = (c' * κ ^ 3) • DirectSum.of Q (-1) (∏ i, v i 0) := by
  rw [comp3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [mm_ne c' [1, 2].length (by decide), mm_ne c' [2, 1].length (by decide),
    mm_ne c' [3].length (by decide)]
  simp only [MultilinearMap.zero_apply, smul_zero, add_zero]
  have hget : ∀ p : Fin [1, 1, 1].length, [1, 1, 1].get p = 1 := by
    intro p; fin_cases p <;> rfl
  have hsign : ∀ (a b : Fin [1, 1, 1].length) (x : ℤ),
      (if b.1 < a.1 then ((([1, 1, 1].get a : ℕ) : ℤ) - 1) * x else 0) = 0 := by
    intro a b x; rw [hget a]; simp
  simp only [hsign, Finset.sum_const_zero]
  rw [mm_apply, if_pos (show [1, 1, 1].length = 3 by decide)]
  rw [Finset.prod_congr rfl (fun p _ => by rw [eval1 κ G hG _ (hget p)])]
  rw [prod3]
  simp [signZ, extVec, Fin.prod_univ_three]
  rw [← DirectSum.lof_eq_of ℚ, ← DirectSum.lof_eq_of ℚ, ← LinearMap.map_smul, ← LinearMap.map_smul]
  congr 1
  simp only [smul_eq_mul, DirectSum.smul_apply]
  ring

lemma rhs_ne (c' : ℚ) (G : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V)
    (hG : ∀ k, k ≠ 1 → G k = 0) (n : ℕ) (hn : n ≠ 3) (d : Fin n → ℤ) (v : Fin n → V) :
    ((compositions n).map fun c =>
        signZ (∑ vIdx : Fin c.length, ∑ uIdx : Fin c.length,
            if uIdx.1 < vIdx.1 then
              ((c.get vIdx : ℤ) - 1) *
                ((c.get uIdx : ℤ) + ∑ j : Fin (c.get uIdx), extDeg d ((c.take uIdx.1).sum + j.1))
            else 0) •
          mm c' c.length (fun p : Fin c.length =>
            G (c.get p) (fun j : Fin (c.get p) => extVec v ((c.take p.1).sum + j.1)))).sum
      = 0 := by
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  by_cases hl : c.length = 3
  · obtain ⟨p, hp⟩ : ∃ p : Fin c.length, c.get p ≠ 1 := by
      by_contra H
      push_neg at H
      have hs := comp_sum n c hc
      obtain ⟨a1, b1, c1, rfl⟩ := List.length_eq_three.mp hl
      have h0 := H ⟨0, by simp⟩
      have h1 := H ⟨1, by simp⟩
      have h2 := H ⟨2, by simp⟩
      simp at h0 h1 h2 hs
      omega
    rw [mm_coord c' _ _ p (by rw [hG _ hp]; rfl), smul_zero]
  · rw [mm_ne c' _ hl, MultilinearMap.zero_apply, smul_zero]

def mor : AInfinityMorphism (alg 1) (alg (1 / 4)) where
  f := ff
  homogeneous := by
    intro r _ d a e he
    by_cases h1 : r = 1
    · subst h1
      show (F1 _) e = 0
      rw [F1_apply, DirectSum.smul_apply, DirectSum.of_eq_of_ne, smul_zero]
      simpa using he
    · rw [ff_ne r h1]
      rfl
  compat := by
    intro n hn d a
    simp only [alg_m]
    rw [lhsF 1 n hn]
    by_cases hn3 : n = 3
    · subst hn3
      rw [rhs3 (1 / 4) 2 ff F1_apply, mm_apply, if_pos rfl, smul_smul]
      norm_num
    · rw [rhs_ne (1 / 4) ff ff_ne n hn3, mm_ne 1 n hn3, MultilinearMap.zero_apply, smul_zero]

lemma mor_iso : mor.IsIso := by
  constructor
  · intro x y h
    change (2 : ℚ) • x = (2 : ℚ) • y at h
    exact smul_right_injective V (two_ne_zero) h
  · intro y
    refine ⟨(1 / 2 : ℚ) • y, ?_⟩
    change (2 : ℚ) • ((1 / 2 : ℚ) • y) = y
    rw [smul_smul]
    norm_num

end OMA.P_mo_255083

open OMA.P_mo_255083 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255083.main) := by
  intro h
  obtain ⟨g, -, hg1, -⟩ := h ℚ Q (alg 1) (alg (1 / 4)) 2 le_rfl (mm_ne 1 1 (by norm_num))
    (mm_ne (1 / 4) 1 (by norm_num)) ⟨mor, mor_iso⟩ (by
      intro r h2 h3
      obtain rfl : r = 2 := by omega
      show mm 1 2 = mm (1 / 4) 2
      rw [mm_ne _ _ (by norm_num), mm_ne _ _ (by norm_num)])
  have hG : ∀ w : Fin 1 → V, g.f 1 w = (1 : ℚ) • w 0 := fun w => by
    rw [one_smul, show w = fun _ => w 0 from funext fun i => congrArg w (Subsingleton.elim i 0)]
    exact hg1 _
  have hc := g.compat 3 (by norm_num) (fun _ => 0) (fun _ => (1 : ℚ))
  simp only [alg_m] at hc
  rw [lhs3 1 1 g.f hG, rhs3 (1 / 4) 1 g.f hG, mm_apply, if_pos rfl] at hc
  simp only [DirectSum.of_eq_same, Finset.prod_const_one, one_smul] at hc
  have := congrArg (fun x : V => x (-1)) hc
  simp only [DirectSum.smul_apply, DirectSum.of_eq_same] at this
  norm_num at this

import OMAStatements.S_mo_296515

open Polynomial Finset
open scoped BigOperators

namespace OMA.P_mo_296515

open OMA.S_mo_296515

private theorem eval_restrict {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (k : Fin m → ℤ)
    (a : ℚ) :
    (restrict P k).eval a = MvPolynomial.eval (fun i => (rayPoly k i).eval a) P := by
  change Polynomial.evalRingHom a (MvPolynomial.eval₂ Polynomial.C (rayPoly k) P) = _
  rw [MvPolynomial.hom_eval₂]
  have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℚ := by
    apply RingHom.ext
    intro x
    simp
  rw [h, MvPolynomial.eval₂_id]
  rfl

private theorem rayPoly_eval_nat {m : ℕ} (k : Fin m → ℤ) (j : ℕ) (i : Fin m) :
    (rayPoly k i).eval (j : ℚ) = (ray k j i : ℚ) := by
  by_cases h : 0 ≤ k i
  · have hk : ((k i).toNat : ℤ) = k i := Int.toNat_of_nonneg h
    have hk' : ((k i).toNat : ℚ) = (k i : ℚ) := by exact_mod_cast hk
    simp only [rayPoly, ray, if_pos h, eval_C, hk']
  · have hk : ((-k i).toNat : ℤ) = -k i := Int.toNat_of_nonneg (by omega)
    have hk' : ((-k i).toNat : ℚ) = -(k i : ℚ) := by exact_mod_cast hk
    simp only [rayPoly, ray, if_neg h, eval_mul, eval_X, eval_C, Nat.cast_mul, hk']

private theorem rayPoly_eval_neg_one {m : ℕ} (k : Fin m → ℤ) (i : Fin m) :
    (rayPoly k i).eval (-1) = (k i : ℚ) := by
  by_cases h : 0 ≤ k i <;> simp [rayPoly, h]

private theorem lattice_nsmul {n : ℕ} (w : ℕ) (a : Lattice n) :
    lattice (w • a) = (w : ℝ) • lattice a := by
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]

private theorem ncard_translate {n m : ℕ} (Q : Fin m → Set (Point n))
    (v : Fin m → Lattice n) (w : Fin m → ℕ) :
    (latticePoints Q v w).ncard = (latticePoints Q (fun _ => 0) w).ncard := by
  let shift : Lattice n := ∑ i, w i • v i
  have hshift : lattice shift = ∑ i, (w i : ℝ) • lattice (v i) := by
    simp only [shift, map_sum, lattice_nsmul]
  have hmem (x : Lattice n) : x ∈ latticePoints Q v w ↔
      x + shift ∈ latticePoints Q (fun _ => 0) w := by
    simp only [latticePoints, Set.mem_ofPred_eq, map_zero, sub_zero, map_add, hshift]
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y, hy, ?_⟩
      rw [h]
      simp only [smul_sub, Finset.sum_sub_distrib, sub_add_cancel]
    · rintro ⟨y, hy, h⟩
      refine ⟨y, hy, ?_⟩
      simp only [smul_sub, Finset.sum_sub_distrib]
      exact eq_sub_of_add_eq h
  refine Set.ncard_congr' {
    toFun := fun x => ⟨x.val + shift, (hmem x.val).mp x.property⟩
    invFun := fun x => ⟨x.val - shift, (hmem (x.val - shift)).mpr (by
      rw [sub_add_cancel]
      exact x.property)⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val shift)
    right_inv := fun x => Subtype.ext (sub_add_cancel x.val shift) }

private theorem latticePoints_finite {n m : ℕ} (Q : Fin m → Set (Point n))
    (v : Fin m → Lattice n) (w : Fin m → ℕ) (hc : ∀ i, IsCompact (Q i)) :
    (latticePoints Q v w).Finite := by
  let f (y : Fin m → Point n) : Point n :=
    ∑ i, (w i : ℝ) • (y i - lattice (v i))
  let K := f '' Set.pi Set.univ Q
  have hK : IsCompact K := (isCompact_univ_pi hc).image (by fun_prop)
  have coord (i : Fin n) : Continuous (fun x : Point n => x i) := continuous_apply i
  choose lo hlo using fun i => hK.bddBelow_image (coord i).continuousOn
  choose hi hhi using fun i => hK.bddAbove_image (coord i).continuousOn
  let box := Fintype.piFinset (fun i : Fin n => Finset.Icc (⌊lo i⌋ : ℤ) ⌈hi i⌉)
  refine box.finite_toSet.subset ?_
  intro x hx
  obtain ⟨y, hy, heq⟩ := hx
  have hxK : lattice x ∈ K := ⟨y, by simpa [Set.mem_pi] using hy, heq.symm⟩
  change x ∈ box
  rw [Fintype.mem_piFinset]
  intro i
  have hm : (x i : ℝ) ∈ (fun z : Point n => z i) '' K := ⟨lattice x, hxK, rfl⟩
  have hlow : lo i ≤ (x i : ℝ) := hlo i hm
  have hhigh : (x i : ℝ) ≤ hi i := hhi i hm
  exact Finset.mem_Icc.mpr
    ⟨by exact_mod_cast (Int.floor_le (lo i)).trans hlow,
     by exact_mod_cast hhigh.trans (Int.le_ceil (hi i))⟩

private theorem latticePoints_ray_mono {n m : ℕ} (Q : Fin m → Set (Point n))
    (v : Fin m → Lattice n) (hc : ∀ i, Convex ℝ (Q i)) (hv : ∀ i, lattice (v i) ∈ Q i)
    (k : Fin m → ℤ) : Monotone (fun j => latticePoints Q v (ray k j)) := by
  intro j l hjl
  change latticePoints Q v (ray k j) ⊆ latticePoints Q v (ray k l)
  intro x hx
  obtain ⟨y, hy, heq⟩ := hx
  let z (i : Fin m) : Point n :=
    if 0 ≤ k i then y i else (j / (l : ℝ)) • y i + (1 - j / (l : ℝ)) • lattice (v i)
  have ha : 0 ≤ (j : ℝ) / (l : ℝ) := by positivity
  have hb : (j : ℝ) / (l : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · exact (div_le_iff₀ (by exact_mod_cast hl)).2 (by exact_mod_cast hjl.trans_eq (Nat.one_mul l).symm)
  refine ⟨z, fun i => ?_, heq.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · by_cases h : 0 ≤ k i
    · simpa [z, h] using hy i
    · simpa only [z, if_neg h] using hc i (hy i) (hv i) ha (sub_nonneg.mpr hb) (by ring)
  · by_cases h : 0 ≤ k i
    · simp [ray, z, h]
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · have hj : j = 0 := Nat.eq_zero_of_le_zero hjl
        simp [ray, h, hj]
      · have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
        ext a
        simp only [ray, h, if_false, z, Nat.cast_mul, Pi.smul_apply, Pi.sub_apply,
          Pi.add_apply, smul_eq_mul]
        field_simp; ring

private theorem signed_differences (p : Polynomial ℚ) (d : ℕ) (hd : p.natDegree ≤ d) :
    p.eval (-1) = ∑ j ∈ range (d + 1), (-1 : ℚ) ^ j * (d.choose j : ℚ) *
      (p.eval (j : ℚ) - if j = 0 then 0 else p.eval ((j : ℚ) - 1)) := by
  let f (x : ℚ) := p.eval (x - 1)
  let g (x : ℚ) := if x = 0 then 0 else f x
  have hzero : (fwdDiff (1 : ℚ))^[d + 1] f 0 = 0 := by
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      (P := p) (Nat.lt_succ_of_le hd)) (0 + (-1 : ℚ))
    simpa only [f, sub_eq_add_neg, Pi.zero_apply] using
      (fwdDiff_iter_comp_add (1 : ℚ) p.eval (-1) (d + 1) 0).trans hz
  have hfull : (fwdDiff (1 : ℚ))^[d + 1] g 0 = (-1 : ℚ) ^ d * p.eval (-1) := by
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ']
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at hzero
    simp only [zero_add, nsmul_eq_mul, mul_one, Nat.cast_zero, Nat.choose_zero_right,
      Nat.cast_one, g, if_pos rfl, zsmul_zero, add_zero]
    simp only [zero_add, nsmul_eq_mul, mul_one, Nat.cast_zero, Nat.choose_zero_right,
      Nat.cast_one] at hzero
    have htail :
        (∑ j ∈ range (d + 1), ((-1 : ℤ) ^ (d + 1 - (j + 1)) * ((d + 1).choose (j + 1) : ℤ)) •
          (if ((j + 1 : ℕ) : ℚ) = 0 then 0 else f ((j + 1 : ℕ) : ℚ))) =
        (∑ j ∈ range (d + 1), ((-1 : ℤ) ^ (d + 1 - (j + 1)) * ((d + 1).choose (j + 1) : ℤ)) •
          f ((j + 1 : ℕ) : ℚ)) := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : (((j + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      simp only [if_neg hj]
    rw [htail]
    rw [eq_neg_of_add_eq_zero_left hzero]
    simp [f, zsmul_eq_mul, pow_succ]
  have hD : (fwdDiff (1 : ℚ))^[d] (fwdDiff 1 g) 0 = (-1 : ℚ) ^ d * p.eval (-1) := by
    rw [← Function.iterate_succ_apply, hfull]
  rw [fwdDiff_iter_eq_sum_shift] at hD
  have hterm (j : ℕ) (hj : j ∈ range (d + 1)) :
      ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ)) •
        fwdDiff (1 : ℚ) g (0 + j • (1 : ℚ)) =
      (-1 : ℚ) ^ d * ((-1 : ℚ) ^ j * (d.choose j : ℚ) *
        (p.eval (j : ℚ) - if j = 0 then 0 else p.eval ((j : ℚ) - 1))) := by
    have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    have hpow : (-1 : ℚ) ^ (d - j) = (-1 : ℚ) ^ d * (-1 : ℚ) ^ j := by
      have hdj : (-1 : ℚ) ^ d = (-1 : ℚ) ^ (d - j) * (-1 : ℚ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjd]
      rw [hdj, mul_assoc, ← mul_pow]
      norm_num
    have hval : fwdDiff (1 : ℚ) g (0 + j • (1 : ℚ)) =
        p.eval (j : ℚ) - if j = 0 then 0 else p.eval ((j : ℚ) - 1) := by
      have hpos : (j : ℚ) + 1 ≠ 0 := by positivity
      simp [fwdDiff, g, f, nsmul_eq_mul, hpos]
    rw [hval]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hD
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hD).symm

private theorem shell_count {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n)
    (hcompact : ∀ i, IsCompact (Q i)) (hconvex : ∀ i, Convex ℝ (Q i))
    (hv : ∀ i, lattice (v i) ∈ Q i) (P : MvPolynomial (Fin m) ℚ)
    (hP : ∀ w : Fin m → ℕ, MvPolynomial.eval (fun i => (w i : ℚ)) P =
      ((latticePoints Q (fun _ => 0) w).ncard : ℚ))
    (k : Fin m → ℤ) (j : ℕ) :
    ((shell Q v k j).ncard : ℚ) = (restrict P k).eval (j : ℚ) -
      if j = 0 then 0 else (restrict P k).eval ((j : ℚ) - 1) := by
  have eval_step (a : ℕ) :
      (restrict P k).eval (a : ℚ) = ((latticePoints Q v (ray k a)).ncard : ℚ) := by
    rw [eval_restrict]
    simp_rw [rayPoly_eval_nat]
    rw [hP, ← ncard_translate Q v]
  cases j with
  | zero =>
    simp only [shell, if_true, sub_zero]
    exact (eval_step 0).symm
  | succ j =>
    have hcast : ((j + 1 : ℕ) : ℚ) - 1 = (j : ℚ) := by push_cast; ring
    simp only [shell, Nat.add_one_ne_zero, if_false, hcast, eval_step]
    exact Set.cast_ncard_sdiff (latticePoints_ray_mono Q v hconvex hv k (Nat.le_succ j))
      (latticePoints_finite Q v (ray k (j + 1)) hcompact)

private theorem shell_formula : ShellFormula := by
  intro n m Q v hcompact hconvex hv P hP k d hd
  have heval := eval_restrict P k (-1)
  simp_rw [rayPoly_eval_neg_one] at heval
  rw [← heval, signed_differences (restrict P k) d hd]
  apply Finset.sum_congr rfl
  intro j _
  rw [shell_count Q v hcompact hconvex hv P hP k j]

private theorem cast_natAbs {k : ℤ} (neg : Bool) (h : (k < 0) ↔ neg = true) :
    (k.natAbs : ℝ) = if neg then -(k : ℝ) else (k : ℝ) := by
  cases neg
  · have hk : 0 ≤ k := by simpa using h
    simp [Nat.cast_natAbs, abs_of_nonneg hk]
  · have hk : k < 0 := by simpa using h
    simp [Nat.cast_natAbs, abs_of_neg hk]

private theorem reflect_sum {n m : ℕ} (k : Fin m → ℤ) (y : Fin m → Point n) :
    (∑ i, (k i : ℝ) • (if k i < 0 then -y i else y i)) =
      ∑ i, ((k i).natAbs : ℝ) • y i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : k i < 0
  · simpa [h, smul_neg, neg_smul] using congrArg (fun a : ℝ => a • y i)
      (cast_natAbs true (by simp [h])).symm
  · simpa [h] using congrArg (fun a : ℝ => a • y i)
      (cast_natAbs false (by simp [h])).symm

private theorem signed_closed {n m : ℕ} (Q : Fin m → Set (Point n)) (k : Fin m → ℤ) :
    signedPoints Q k (fun _ => false) =
      latticePoints (reflected Q k) (fun _ => 0) (fun i => (k i).natAbs) := by
  ext x
  constructor
  · rintro ⟨y, hy, heq⟩
    let z (i : Fin m) := if k i < 0 then -y i else y i
    refine ⟨z, fun i => ?_, ?_⟩
    · have hi : y i ∈ Q i := by simpa using hy i
      by_cases h : k i < 0
      · exact (by simpa [reflected, z, h] using Set.mem_image_of_mem (fun w : Point n => -w) hi)
      · simpa [reflected, z, h] using hi
    · simp only [map_zero, sub_zero]
      rw [heq, ← reflect_sum k z]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : k i < 0 <;> simp [z, h]
  · rintro ⟨z, hz, heq⟩
    refine ⟨fun i => if k i < 0 then -z i else z i, fun i => ?_, ?_⟩
    · have hi := hz i
      by_cases h : k i < 0
      · rw [reflected, if_pos h] at hi
        obtain ⟨w, hw, hwz⟩ := hi
        simp [h, ← hwz, hw]
      · simpa [reflected, h] using hi
    · simp only [map_zero, sub_zero] at heq
      exact heq.trans (reflect_sum k z).symm

private theorem signed_subset_closed {n m : ℕ} (Q : Fin m → Set (Point n)) (k : Fin m → ℤ)
    (opened : Fin m → Bool) : signedPoints Q k opened ⊆ signedPoints Q k (fun _ => false) := by
  rintro x ⟨y, hy, heq⟩
  refine ⟨y, fun i => ?_, heq⟩
  have hi := hy i
  cases h : opened i
  · simpa [h] using hi
  · simpa using intrinsicInterior_subset (𝕜 := ℝ) (s := Q i) (by simpa [h] using hi)

private theorem reflected_formula : ReflectedFormula := by
  intro n m Q hcompact k opened R hR
  have hreflect (i : Fin m) : IsCompact (reflected Q k i) := by
    by_cases hi : k i < 0
    · simpa [reflected, hi] using (hcompact i).image (continuous_neg (G := Point n))
    · simpa [reflected, hi] using hcompact i
  have hfin : (signedPoints Q k (fun _ => false)).Finite := by
    rw [signed_closed]
    exact latticePoints_finite _ _ _ hreflect
  have heq : ((signedPoints Q k (fun _ => false)).ncard : ℚ) =
      MvPolynomial.eval (fun i => ((k i).natAbs : ℚ)) R := by
    rw [signed_closed, hR]
  refine ⟨hfin.subset (signed_subset_closed Q k opened), ?_, heq⟩
  rw [← heq]
  exact_mod_cast Set.ncard_le_ncard (signed_subset_closed Q k opened) hfin

private theorem square_ambient_interior (a : ℕ) (i : Fin 2) :
    interior (square a i) =
      Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) (a : ℝ)) := by
  unfold square
  rw [interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

private theorem square_full_dim (a : ℕ) (ha : 0 < a) (i : Fin 2) :
    (interior (square a i)).Nonempty := by
  have hreal : (0 : ℝ) < a := by exact_mod_cast ha
  rw [square_ambient_interior]
  refine ⟨fun _ => (a : ℝ) / 2, ?_⟩
  exact Set.mem_pi.mpr fun _ _ => ⟨by linarith, by linarith⟩

private theorem square_interior (a : ℕ) (ha : 0 < a) (i : Fin 2) :
    intrinsicInterior ℝ (square a i) =
      Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) (a : ℝ)) := by
  have hconv : Convex ℝ (square a i) := convex_pi fun _ _ => convex_Icc _ _
  have hspan : affineSpan ℝ (square a i) = ⊤ := by
    exact hconv.interior_nonempty_iff_affineSpan_eq_top.mp (square_full_dim a ha i)
  rw [← square_ambient_interior]
  apply Set.Subset.antisymm _ interior_subset_intrinsicInterior
  apply interior_maximal intrinsicInterior_subset
  have hopen_span : IsOpen ((affineSpan ℝ (square a i)) : Set (Point 2)) := by
    rw [hspan, AffineSubspace.top_coe]
    exact isOpen_univ
  exact hopen_span.isOpenMap_subtype_val _ isOpen_interior

private theorem square_lattice_polytope (a : ℕ) (i : Fin 2) :
    ∃ V : Finset (Lattice 2), convexHull ℝ (lattice '' (V : Set (Lattice 2))) = square a i := by
  let V := Fintype.piFinset (fun _ : Fin 2 => ({0, (a : ℤ)} : Finset ℤ))
  have hV : lattice '' (V : Set (Lattice 2)) =
      Set.pi Set.univ (fun _ : Fin 2 => ({0, (a : ℝ)} : Set ℝ)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine Set.mem_pi.mpr fun j _ => ?_
      have hj := Fintype.mem_piFinset.mp (show z ∈ V from hz) j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      change (z j : ℝ) ∈ ({0, (a : ℝ)} : Set ℝ)
      rcases hj with hj | hj <;> simp [hj]
    · intro hx
      let z : Lattice 2 := fun j => if x j = 0 then 0 else a
      refine ⟨z, Fintype.mem_piFinset.mpr (fun j => ?_), ?_⟩
      · by_cases hj : x j = 0 <;> simp [z, hj]
      · ext j
        have hj := Set.mem_pi.mp hx j (Set.mem_univ _)
        change (z j : ℝ) = x j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
        rcases hj with hj | hj
        · simp [z, hj]
        · by_cases h : x j = 0
          · simp [z, h]
          · simpa only [z, if_neg h, Int.cast_natCast] using hj.symm
  refine ⟨V, ?_⟩
  rw [hV, convexHull_pi]
  simp only [square, convexHull_pair, segment_eq_Icc (Nat.cast_nonneg a)]

private theorem ordinary_square_points (a : ℕ) (w : Fin 2 → ℕ) :
    latticePoints (square a) (fun _ => 0) w =
      Set.Icc (fun _ => (0 : ℤ)) (fun _ => ((w 0 + w 1) * a : ℕ)) := by
  ext x
  have hlattice (j : Fin 2) : lattice x j = (x j : ℝ) := rfl
  constructor
  · rintro ⟨y, hy, heq⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    all_goals
      have h0 := Set.mem_pi.mp (hy 0) j (Set.mem_univ _)
      have h1 := Set.mem_pi.mp (hy 1) j (Set.mem_univ _)
      have hh := congrFun heq j
      simp only [Fin.sum_univ_two, map_zero, sub_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hlattice] at hh
    · exact_mod_cast (show (0 : ℝ) ≤ x j by
        rw [hh]; exact add_nonneg (mul_nonneg (by positivity) h0.1)
          (mul_nonneg (by positivity) h1.1))
    · have hub : (x j : ℝ) ≤ ((w 0 : ℝ) + w 1) * a := by
        rw [hh, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h0.2 (by positivity))
          (mul_le_mul_of_nonneg_left h1.2 (by positivity))
      exact_mod_cast hub
  · rintro ⟨hlo, hhi⟩
    let t : ℝ := (w 0 : ℝ) + w 1
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hhi' (j : Fin 2) : (x j : ℝ) ≤ t * a := by
      dsimp [t]
      exact_mod_cast hhi j
    have hlo' (j : Fin 2) : (0 : ℝ) ≤ x j := by exact_mod_cast hlo j
    let y : Point 2 := fun j => (x j : ℝ) / t
    refine ⟨fun _ => y, fun _ => Set.mem_pi.mpr fun j _ => ⟨div_nonneg (hlo' j) ht, ?_⟩, ?_⟩
    · change (x j : ℝ) / t ≤ a
      rcases ht.eq_or_lt with h | h
      · simp [← h]
      · exact (div_le_iff₀ h).2 (by simpa [mul_comm] using hhi' j)
    · ext j
      simp only [Fin.sum_univ_two, map_zero, sub_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hlattice, y, ← add_mul]
      change (x j : ℝ) = t * ((x j : ℝ) / t)
      rcases ht.eq_or_lt with h | h
      · have hz := hhi' j
        rw [← h, zero_mul] at hz
        rw [← h, zero_mul]
        exact le_antisymm hz (hlo' j)
      · field_simp

private noncomputable def square_poly (a : ℕ) : MvPolynomial (Fin 2) ℚ :=
  (1 + MvPolynomial.C (a : ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ 2

private theorem square_counts (a : ℕ) : Counts (square a) (square_poly a) := by
  intro w
  rw [ordinary_square_points]
  let b := (w 0 + w 1) * a
  have hc : (Finset.Icc (0 : Lattice 2) (fun _ => (b : ℤ))).card = (b + 1)^2 := by
    have hcast : ((b : ℤ) + 1).toNat = b + 1 := by omega
    rw [Pi.card_Icc]
    simp [Int.card_Icc, hcast]
  change MvPolynomial.eval _ (square_poly a) = ((Set.Icc (0 : Lattice 2) (fun _ => (b : ℤ))).ncard : ℚ)
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, hc]
  simp [square_poly, b, Nat.cast_add, Nat.cast_mul]
  ring

private theorem mixed_square_points (a : ℕ) (ha : 0 < a) (opened : Fin 2 → Bool) :
    signedPoints (square a) mixed opened =
      if opened 0 || opened 1 then
        Set.pi Set.univ (fun _ => Set.Ioo (-(a : ℤ)) (a : ℤ))
      else Set.pi Set.univ (fun _ => Set.Icc (-(a : ℤ)) (a : ℤ)) := by
  have han : (0 : ℝ) < a := by exact_mod_cast ha
  have hd (y : Fin 2 → Point 2) :
      (∑ i, (mixed i : ℝ) • y i) = y 0 - y 1 := by
    simp [Fin.sum_univ_two, mixed, sub_eq_add_neg]
  have hb (x : Lattice 2) (i : Fin 2) : lattice x i = (x i : ℝ) := rfl
  have hmem (i : Fin 2) (y : Point 2) :
      y ∈ (if opened i then intrinsicInterior ℝ (square a i) else square a i) ↔
        ∀ j, if opened i then (0 : ℝ) < y j ∧ y j < a else (0 : ℝ) ≤ y j ∧ y j ≤ a := by
    cases opened i
    · simp only [Bool.false_eq_true, if_false, square, Set.mem_pi, Set.mem_univ,
        true_implies, Set.mem_Icc]
    · simp only [if_true, square_interior a ha, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_Ioo]
  ext x
  simp only [signedPoints, Set.mem_ofPred_eq, hd]
  cases h0 : opened 0 <;> cases h1 : opened 1 <;>
    simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true,
      Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_Ioo]
  all_goals
    constructor
    · rintro ⟨y, hy, heq⟩ j
      have hy0 := (hmem 0 (y 0)).mp (hy 0) j
      have hy1 := (hmem 1 (y 1)).mp (hy 1) j
      simp only [h0, h1, Bool.false_eq_true, if_false, if_true] at hy0 hy1
      have hh := congrFun heq j
      simp only [hb, Pi.sub_apply] at hh
      constructor
      · first
        | exact_mod_cast (show -(a : ℝ) ≤ (x j : ℝ) by linarith [hy0.1, hy1.2])
        | exact_mod_cast (show -(a : ℝ) < (x j : ℝ) by linarith [hy0.1, hy1.2])
      · first
        | exact_mod_cast (show (x j : ℝ) ≤ (a : ℝ) by linarith [hy0.2, hy1.1])
        | exact_mod_cast (show (x j : ℝ) < (a : ℝ) by linarith [hy0.2, hy1.1])
    · intro hx
      let y : Fin 2 → Point 2 :=
        ![fun j => ((a : ℝ) + x j) / 2, fun j => ((a : ℝ) - x j) / 2]
      refine ⟨y, fun i => (hmem i (y i)).mpr (fun j => ?_), ?_⟩
      · have hlo := (hx j).1
        have hhi := (hx j).2
        have hlo' : (-(a : ℝ)) ≤ (x j : ℝ) := by first | exact_mod_cast hlo | exact_mod_cast (le_of_lt hlo)
        have hhi' : (x j : ℝ) ≤ (a : ℝ) := by first | exact_mod_cast hhi | exact_mod_cast (le_of_lt hhi)
        try have hloStrict : -(a : ℝ) < (x j : ℝ) := by exact_mod_cast hlo
        try have hhiStrict : (x j : ℝ) < a := by exact_mod_cast hhi
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, y, h0, h1,
            Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith
      · ext j
        simp only [hb, y, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring

private theorem pi_box_card (a : ℕ) (o : Bool) :
    (Set.pi Set.univ (fun _ : Fin 2 =>
      if o then Set.Ioo (-(a : ℤ)) (a : ℤ) else Set.Icc (-(a : ℤ)) (a : ℤ))).ncard =
      if o then ((2 * (a : ℤ) - 1).toNat)^2 else ((2 * (a : ℤ) + 1).toNat)^2 := by
  cases o
  · let f := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(a : ℤ)) (a : ℤ))
    have heq : Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(a : ℤ)) (a : ℤ)) =
        (↑f : Set (Lattice 2)) := by
      ext x
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
        f, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_Icc]
    simp only [Bool.false_eq_true, if_false]
    rw [heq, Set.ncard_coe_finset]
    simp only [f, Fintype.card_piFinset_const, Int.card_Icc]
    congr 2
    ring
  · let f := Fintype.piFinset (fun _ : Fin 2 => Finset.Ioo (-(a : ℤ)) (a : ℤ))
    have heq : Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-(a : ℤ)) (a : ℤ)) =
        (↑f : Set (Lattice 2)) := by
      ext x
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
        f, Fintype.mem_piFinset, Finset.mem_Ioo, Set.mem_Ioo]
    simp only [if_true]
    rw [heq, Set.ncard_coe_finset]
    simp only [f, Fintype.card_piFinset_const, Int.card_Ioo]
    congr 2
    ring

private theorem mixed_counterexample : MixedCounterexample := by
  refine ⟨fun a ha i => ⟨square_lattice_polytope a i, square_full_dim a ha i⟩, ?_⟩
  refine ⟨square_poly 1, square_poly 2, square_counts 1, square_counts 2, ?_, ?_, ?_⟩
  · norm_num [square_poly, mixed]
  · norm_num [square_poly, mixed]
  · intro opened
    rw [mixed_square_points 1 (by decide), mixed_square_points 2 (by decide)]
    cases h : (opened 0 || opened 1) <;> simp only [if_true, Bool.false_eq_true, if_false]
    · simpa using And.intro (pi_box_card 1 false) (pi_box_card 2 false)
    · simpa using And.intro (pi_box_card 1 true) (pi_box_card 2 true)

end OMA.P_mo_296515

open OMA.S_mo_296515 OMA.P_mo_296515 in
theorem OMA.solution : type_of% @OMA.S_mo_296515.main :=
  ⟨shell_formula, reflected_formula, mixed_counterexample⟩

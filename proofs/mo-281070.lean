import OMAStatements.S_mo_281070

open OMA.S_mo_281070

namespace BigBracket

def D (i j a c : Fin 9) : ℤ := if i = a then if j = c then 1 else 0 else 0

lemma entry (x y : Cochains) (a c : Fin 9) :
    (∑ i, ∑ j, x i * y j * (D i j a c : ℚ)) = x a * y c := by
  simp [D, apply_ite, Finset.sum_ite_irrel]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma tableW : ∀ i j k : Fin 9,
    wedgeCoeff (monomialMask i) (monomialMask j) (monomialMask k) =
    (![0, 0, 0, 0, 0, 0, 0, 0,
    -D i j 0 4 + D i j 1 3 + D i j 3 1 - D i j 4 0] : Fin 9 → ℤ) k := by
  decide +kernel

def w (x y : Cochains) : Cochains :=
  ![0, 0, 0, 0, 0, 0, 0, 0,
    -x 0 * y 4 + x 1 * y 3 + x 3 * y 1 - x 4 * y 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma evalW (x y : Cochains) :
    evaluate wedgeCoeff x y = w x y := by
  funext k
  fin_cases k <;>
    simp [evaluate, tableW, w, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, entry]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma tableB : ∀ i j k : Fin 9,
    bracketCoeff (monomialMask i) (monomialMask j) (monomialMask k) =
    (![-D i j 1 3 + D i j 3 1,
    -D i j 0 1 + D i j 1 0 - D i j 1 4 + D i j 4 1,
    -D i j 1 5 - D i j 2 4 + D i j 4 2 + D i j 5 1,
    D i j 0 3 - D i j 3 0 + D i j 3 4 - D i j 4 3,
    D i j 1 3 - D i j 3 1,
    D i j 0 5 + D i j 2 3 - D i j 3 2 - D i j 5 0,
    D i j 3 7 - D i j 4 6 + D i j 6 4 - D i j 7 3,
    -D i j 0 7 + D i j 1 6 - D i j 6 1 + D i j 7 0,
    0] : Fin 9 → ℤ) k := by
  simp only [bracketCoeff, Fin.sum_univ_two]
  decide +kernel

def b (x y : Cochains) : Cochains :=
  ![-x 1 * y 3 + x 3 * y 1,
    -x 0 * y 1 + x 1 * y 0 - x 1 * y 4 + x 4 * y 1,
    -x 1 * y 5 - x 2 * y 4 + x 4 * y 2 + x 5 * y 1,
    x 0 * y 3 - x 3 * y 0 + x 3 * y 4 - x 4 * y 3,
    x 1 * y 3 - x 3 * y 1,
    x 0 * y 5 + x 2 * y 3 - x 3 * y 2 - x 5 * y 0,
    x 3 * y 7 - x 4 * y 6 + x 6 * y 4 - x 7 * y 3,
    -x 0 * y 7 + x 1 * y 6 - x 6 * y 1 + x 7 * y 0,
    0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma evalB (x y : Cochains) :
    evaluate bracketCoeff x y = b x y := by
  funext k
  fin_cases k <;>
    simp [evaluate, tableB, b, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, entry]

abbrev Op := Cohomology →ₗ[ℚ] Cohomology →ₗ[ℚ] Cohomology

noncomputable def op (c : ℕ → ℕ → ℕ → ℤ) : Op :=
  LinearMap.mk₂ ℚ (fun x y => coordinates.symm (evaluate c (coordinates x) (coordinates y)))
    (by
      intro x y z
      apply coordinates.injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      funext k
      simp [evaluate, add_mul, Finset.sum_add_distrib])
    (by
      intro a x y
      apply coordinates.injective
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      funext k
      simp [evaluate, mul_assoc, Finset.mul_sum])
    (by
      intro x y z
      apply coordinates.injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      funext k
      simp [evaluate, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro a x y
      apply coordinates.injective
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      funext k
      simp [evaluate, mul_assoc, mul_left_comm, Finset.mul_sum])

lemma coord (c : ℕ → ℕ → ℕ → ℤ) (x y : Cohomology) :
    coordinates (op c x y) = evaluate c (coordinates x) (coordinates y) :=
  coordinates.apply_symm_apply _

lemma graded (c : ℕ → ℕ → ℕ → ℤ) (n : ℤ)
    (hc : ∀ i j k : Fin 9, c (monomialMask i) (monomialMask j) (monomialMask k) = 0 ∨
      degree k = degree i + degree j - n)
    {p q : ℤ} {x y : Cochains} (hx : Homogeneous p x) (hy : Homogeneous q y) :
    Homogeneous (p + q - n) (evaluate c x y) := by
  intro k hk
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : degree i = p
  · by_cases hj : degree j = q
    · have h := (hc i j k).resolve_right (by simpa [hi, hj] using hk)
      simp [h]
    · simp [hy j hj]
  · simp [hx i hi]

lemma signed {p q : ℤ} {x y : Cochains} (hx : Homogeneous p x) (hy : Homogeneous q y)
    (v : Cochains)
    (hv : x 0 = 0 → x 1 = 0 → x 3 = 0 → x 4 = 0 →
          y 0 = 0 → y 1 = 0 → y 3 = 0 → y 4 = 0 → v = 0) :
    koszulSign p q • v = v := by
  unfold koszulSign
  split
  · simp
  · rename_i h
    have hp : (2 : ℤ) ≠ p := by
      rintro rfl
      exact h (by omega)
    have hq : (2 : ℤ) ≠ q := by
      rintro rfl
      exact h (by omega)
    rw [hv (hx 0 hp) (hx 1 hp) (hx 3 hp) (hx 4 hp)
      (hy 0 hq) (hy 1 hq) (hy 3 hq) (hy 4 hq), smul_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma sign0 {p q : ℤ} {x y : Cochains} (hx : Homogeneous p x) (hy : Homogeneous q y) :
    koszulSign p q • w y x = w y x := by
  apply signed hx hy
  intro a c d e f g h l
  funext k
  fin_cases k <;> simp [w, a, c, d, e, f, g, h, l]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma sign1 {p q : ℤ} {x y : Cochains} (hx : Homogeneous p x) (hy : Homogeneous q y) :
    koszulSign p q • b y x = b y x := by
  apply signed hx hy
  intro a c d e f g h l
  funext k
  fin_cases k <;> simp [b, a, c, d, e, f, g, h, l]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma sign2 {p q : ℤ} {x y : Cochains} (hx : Homogeneous p x) (hy : Homogeneous q y) (z : Cochains) :
    koszulSign p q • b y (b x z) = b y (b x z) := by
  apply signed hx hy
  intro a c d e f g h l
  funext k
  fin_cases k <;> simp [b, a, c, d, e, f, g, h, l]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma sign3 {p q : ℤ} {x y : Cochains} (hx : Homogeneous p x) (hy : Homogeneous q y) (z : Cochains) :
    koszulSign p q • w y (b x z) = w y (b x z) := by
  apply signed hx hy
  intro a c d e f g h l
  funext k
  fin_cases k <;> simp [w, b, a, c, d, e, f, g, h, l]

end BigBracket

open BigBracket

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_281070.main := by
  refine ⟨op wedgeCoeff, op bracketCoeff, ?_, coord _, coord _, ?_, ?_⟩
  · constructor
    · intro p q x y hx hy
      rw [coord]
      simpa only [sub_zero] using graded wedgeCoeff 0 (by decide +kernel) hx hy
    · intro p q x y hx hy
      rw [coord]
      apply graded bracketCoeff 2 _ hx hy
      simp only [bracketCoeff, Fin.sum_univ_two]
      decide +kernel
    · intro p q x y hx hy
      apply coordinates.injective
      simp only [coord, evalW, map_smul, sign0 hx hy]
      funext k
      fin_cases k <;> simp [w] <;> ring
    · intro x y z
      apply coordinates.injective
      simp only [coord, evalW]
      funext k
      fin_cases k <;> simp [w]
    · intro p q x y hx hy
      apply coordinates.injective
      simp only [coord, evalB, map_neg, map_smul, sign1 hx hy]
      funext k
      fin_cases k <;> simp [b] <;> ring
    · intro p q r x y z hx hy _
      apply coordinates.injective
      simp only [coord, evalB, map_add, map_smul, sign2 hx hy]
      funext k
      fin_cases k <;> simp [b] <;> ring
    · intro p q r x y z hx hy _
      apply coordinates.injective
      simp only [coord, evalB, evalW, map_add, map_smul, sign3 hx hy]
      funext k
      fin_cases k <;> simp [w, b] <;> ring
  · refine ⟨coordinates.symm ![1,0,0,0,0,0,0,0,0],
      coordinates.symm ![0,0,0,0,1,0,0,0,0], ?_⟩
    intro h
    have e := congrArg (fun t => coordinates t 8) h
    norm_num [coord, evalW, w] at e
    change -(1 : ℚ) = 0 at e
    norm_num at e
  · refine ⟨coordinates.symm ![1,0,0,0,0,0,0,0,0],
      coordinates.symm ![0,1,0,0,0,0,0,0,0], ?_⟩
    intro h
    have e := congrArg (fun t => coordinates t 1) h
    norm_num [coord, evalB, b] at e
    change -(1 : ℚ) + 0 = 0 at e
    norm_num at e

import OMAStatements.S_mo_332689

open Matrix
open OMA.S_mo_332689

namespace MO332689

variable {K : Type} [Field K] [CharP K 2]

private abbrev sq (x : K) := frobenius K 2 x

private theorem adj_mul (X Y : Mat K) : adj (X * Y) = adj Y * adj X := by
  simp only [adj, Matrix.map_mul, Matrix.transpose_mul]

private theorem adj_one : adj (1 : Mat K) = 1 := by
  simp [adj, Matrix.map_one]

private theorem adj_diag (d : Fin 3 → K) :
    adj (diagonal d) = diagonal (fun i => sq (d i)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [adj]
  · simp [adj, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

private def quartic (X : Mat K) := adj (adj X)

private theorem quartic_mul (X Y : Mat K) : quartic (X * Y) = quartic X * quartic Y := by
  simp only [quartic, adj_mul]

private theorem quartic_diag (d : Fin 3 → K) :
    quartic (diagonal d) = diagonal (fun i => d i ^ 4) := by
  simp only [quartic, adj_diag, frobenius_def, ← pow_mul]

omit [CharP K 2] in
private theorem inv_right {B : Mat K} (h : B.det ≠ 0) : B * B⁻¹ = 1 :=
  Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr h)

omit [CharP K 2] in
private theorem inv_left {B : Mat K} (h : B.det ≠ 0) : B⁻¹ * B = 1 :=
  Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr h)

private theorem cancel_left {B X Y : Mat K} (h : B.det ≠ 0)
    (e : B * X = B * Y) : X = Y := by
  simpa only [← mul_assoc, inv_left h, one_mul] using congrArg (B⁻¹ * ·) e

private theorem cancel_right {B X Y : Mat K} (h : B.det ≠ 0)
    (e : X * B = Y * B) : X = Y := by
  simpa only [mul_assoc, inv_right h, mul_one] using congrArg (· * B⁻¹) e

private theorem conj_basis {B : Mat K} (h : B.det ≠ 0) (X : Mat K) :
    conjugate B X * B = B * X := by
  simp only [conjugate, mul_assoc, inv_left h, mul_one]

private theorem conj_inv {B : Mat K} (h : B.det ≠ 0) (X : Mat K) :
    conjugate B (conjugate B⁻¹ X) = X := by
  have hh : (B⁻¹)⁻¹ = B := Matrix.inv_eq_left_inv (inv_right h)
  simp only [conjugate, hh, mul_assoc, ← mul_assoc B B⁻¹, inv_right h, one_mul, mul_one]

private theorem conj_det {B : Mat K} (h : B.det ≠ 0) (X : Mat K) :
    (conjugate B X).det = X.det := by
  have e := congrArg Matrix.det (conj_basis h X)
  simp only [Matrix.det_mul] at e
  exact mul_right_cancel₀ h (e.trans (mul_comm _ _))

private theorem conj_mul {B : Mat K} (h : B.det ≠ 0) (X Y : Mat K) :
    conjugate B (X * Y) = conjugate B X * conjugate B Y := by
  simp only [conjugate, mul_assoc, ← mul_assoc B⁻¹ B, inv_left h, one_mul]

private theorem conj_one {B : Mat K} (h : B.det ≠ 0) :
    conjugate B 1 = 1 := by
  simp [conjugate, inv_right h]

private theorem conj_pow {B : Mat K} (h : B.det ≠ 0) (X : Mat K) (n : ℕ) :
    conjugate B (X ^ n) = conjugate B X ^ n := by
  induction n with
  | zero => simp [conj_one h]
  | succ n ih => simp only [pow_succ, conj_mul h, ih]

private theorem conj_scalar {B : Mat K} (h : B.det ≠ 0) (a : K) :
    conjugate B (Matrix.scalar (Fin 3) a) = Matrix.scalar (Fin 3) a := by
  change B * Matrix.scalar (Fin 3) a * B⁻¹ = _
  rw [← (Matrix.scalar_commute a (mul_comm a) B).eq, mul_assoc, inv_right h, mul_one]

private theorem adj_cancel_left {B X Y : Mat K} (h : B.det ≠ 0) :
    adj B * X = adj B * Y → X = Y := by
  intro e
  have h' : adj B⁻¹ * adj B = 1 := by
    rw [← adj_mul, inv_right h, adj_one]
  simpa only [← mul_assoc, h', one_mul] using congrArg (adj B⁻¹ * ·) e

private def perm (p : Fin 3 ≃ Fin 3) : Mat K :=
  fun i j => if p i = j then 1 else 0

omit [CharP K 2] in
private theorem perm_mul (p : Fin 3 ≃ Fin 3) (Z : Mat K) (i j : Fin 3) :
    (perm (K := K) p * Z) i j = Z (p i) j := by
  simp [Matrix.mul_apply, perm, ite_mul, eq_comm]

omit [CharP K 2] in
private theorem mul_perm (p : Fin 3 ≃ Fin 3) (Z : Mat K) (i j : Fin 3) :
    (Z * perm (K := K) p) i (p j) = Z i j := by
  simp [Matrix.mul_apply, perm, mul_ite, p.injective.eq_iff]

private theorem inv_basis {B : Mat K} (h : B.det ≠ 0) :
    (B⁻¹).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (inv_right h)

private theorem torus_iff {B X : Mat K} (h : B.det ≠ 0) (hx : X.det = 1) :
    X ∈ torus B ↔ ∃ d, conjugate B⁻¹ X = diagonal d := by
  have hi := inv_basis h
  have hh : (B⁻¹)⁻¹ = B := Matrix.inv_eq_left_inv (inv_right h)
  have e (D : Mat K) : conjugate B⁻¹ (conjugate B D) = D := by
    simpa only [hh] using conj_inv hi D
  constructor
  · rintro ⟨d, _, rfl⟩
    exact ⟨d, e _⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_, ?_⟩
    · rw [← Matrix.det_diagonal, ← hd, conj_det hi, hx]
    · rw [← hd, conj_inv h]

private theorem in_basis_pair {B X Y : Mat K} (h : B.det ≠ 0) :
    adj (conjugate B X) * conjugate B Y = 1 ↔
      adj X * (adj B * B) * Y = adj B * B := by
  have e : adj B * (adj (conjugate B X) * conjugate B Y) * B =
      adj X * (adj B * B) * Y := by
    calc
      _ = adj (conjugate B X * B) * (conjugate B Y * B) := by
        simp only [adj_mul, mul_assoc]
      _ = _ := by simp only [conj_basis h, adj_mul, mul_assoc]
  constructor
  · intro he
    rw [← e, he, mul_one]
  · intro he
    apply adj_cancel_left h
    apply cancel_right h
    simpa only [mul_one] using e.trans he

omit [CharP K 2] in
private theorem prod_ne {d : Fin 3 → K} (h : (∏ i, d i) = 1) (i : Fin 3) : d i ≠ 0 := by
  intro e
  rw [Finset.prod_eq_zero (Finset.mem_univ i) e] at h
  exact zero_ne_one h

omit [CharP K 2] in
private theorem diagonal_of_off {Z : Mat K} (h : ∀ i j, i ≠ j → Z i j = 0) :
    Z = diagonal (fun i => Z i i) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp
  · simp [diagonal_apply_ne _ e, h i j e]

private theorem stable_torus {B : Mat K} (hb : B.det ≠ 0) (p : Fin 3 ≃ Fin 3)
    (gram : adj B * B = perm p) : stable (torus B) := by
  intro X Y hx hy hf
  let U := conjugate B⁻¹ X
  let V := conjugate B⁻¹ Y
  have he := (in_basis_pair (X := U) (Y := V) hb).mp (by
    dsimp only [U, V]
    simpa only [conj_inv hb] using hf)
  rw [gram] at he
  rw [torus_iff hb hx, torus_iff hb hy]
  change (∃ d, U = diagonal d) ↔ ∃ d, V = diagonal d
  constructor
  · rintro ⟨d, hd⟩
    have hp : (∏ i, d i) = 1 := by
      rw [← Matrix.det_diagonal, ← hd, conj_det (inv_basis hb), hx]
    rw [hd, adj_diag, mul_assoc] at he
    refine ⟨_, diagonal_of_off (fun i j hij => ?_)⟩
    have hh := congrArg (fun M : Mat K => M (p.symm i) j) he
    simp only [Matrix.diagonal_mul, perm_mul, Equiv.apply_symm_apply, perm,
      if_neg hij] at hh
    exact (mul_eq_zero.mp hh).resolve_left (fun h => prod_ne hp _ ((frobenius K 2).injective
      (h.trans (map_zero _).symm)))
  · rintro ⟨d, hd⟩
    have hp : (∏ i, d i) = 1 := by
      rw [← Matrix.det_diagonal, ← hd, conj_det (inv_basis hb), hy]
    rw [hd] at he
    have hdiag : adj U = diagonal (fun i => adj U i i) := by
      apply diagonal_of_off
      intro i j hij
      have hh := congrArg (fun M : Mat K => M i (p j)) he
      simp only [Matrix.mul_diagonal, mul_perm, perm, p.injective.eq_iff, if_neg hij] at hh
      exact (mul_eq_zero.mp hh).resolve_right (prod_ne hp _)
    refine ⟨_, diagonal_of_off (fun i j hij => ?_)⟩
    have hh := congrArg (fun M : Mat K => M j i) hdiag
    apply (frobenius K 2).injective
    simpa [adj, diagonal_apply_ne _ (Ne.symm hij)] using hh

private theorem rat_coords {B : Mat K} (hb : B.det ≠ 0) (p : Fin 3 ≃ Fin 3)
    (gram : adj B * B = perm p) {d : Fin 3 → K}
    (h : rational (conjugate B (diagonal d))) :
    ∀ i, d i ^ 2 * d (p i) = 1 := by
  intro i
  have e := (in_basis_pair hb).mp h.2
  rw [gram, adj_diag] at e
  have hh := congrArg (fun M : Mat K => M i (p i)) e
  simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, perm, frobenius_def] using hh

private def swap : Fin 3 ≃ Fin 3 where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def cycle : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

omit [CharP K 2] in
private theorem equal_components {a b c : K} (h : a * b * c = 1)
    (e : a ^ 2 * b = 1) : a = c := by
  have nz : a * b ≠ 0 := by
    intro z
    rw [z, zero_mul] at h
    exact zero_ne_one h
  apply mul_left_cancel₀ nz
  calc
    a * b * a = a ^ 2 * b := by ring
    _ = 1 := e
    _ = a * b * c := h.symm

private theorem fixed_scalar {B : Mat K} (hb : B.det ≠ 0) (p : Fin 3 ≃ Fin 3)
    (hp : p = swap ∨ p = cycle) (gram : adj B * B = perm p) :
    {X | X ∈ torus B ∧ rational X} =
      {X | ∃ a : K, a ^ 3 = 1 ∧ X = Matrix.scalar (Fin 3) a} := by
  ext X
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hr⟩
    have e := rat_coords hb p gram hr
    rw [Fin.prod_univ_three] at hd
    have h0 : d 0 ^ 2 * d 1 = 1 := by
      rcases hp with rfl | rfl <;> exact e 0
    have h02 := equal_components hd h0
    have h10 : d 1 = d 0 := by
      rcases hp with rfl | rfl
      · have h1 : d 1 ^ 2 * d 0 = 1 := e 1
        exact (equal_components (by linear_combination hd) h1).trans h02.symm
      · have h1 : d 1 ^ 2 * d 2 = 1 := e 1
        exact equal_components (by linear_combination hd) h1
    have dc : d = fun _ => d 0 := by
      funext i
      fin_cases i
      · rfl
      · exact h10
      · exact h02.symm
    refine ⟨d 0, ?_, ?_⟩
    · rw [h10] at h0
      linear_combination h0
    · rw [dc, ← Matrix.scalar_apply, conj_scalar hb]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨fun _ => a, ?_, ?_⟩, ?_⟩
    · rw [Fin.prod_univ_three]
      linear_combination ha
    · rw [← Matrix.scalar_apply, conj_scalar hb]
    · rw [rational, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_three,
        adj_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      constructor
      · linear_combination ha
      · congr 1
        funext i
        change a ^ 2 * a = 1
        linear_combination ha

/-- A basis whose unitary Gram matrix is the transposition of the first two indices. -/
private def B (w : K) : Mat K :=
  !![1, w, 0; 1, w ^ 2, 0; 0, 0, 1]

/-- A basis whose unitary Gram matrix is a three-cycle. -/
private def C (r w : K) : Mat K :=
  !![1, 1, 1; r, r * w ^ 2, r * w; r ^ 2, r ^ 2 * w, r ^ 2 * w ^ 2]

private theorem gram_det {A : Mat K} {p : Fin 3 ≃ Fin 3} (hp : p = swap ∨ p = cycle)
    (h : adj A * A = perm p) : A.det ≠ 0 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul] at e
  have hn : (perm (K := K) p).det ≠ 0 := by
    rcases hp with rfl | rfl
    · simp [Matrix.det_fin_three, perm, swap]
    · simp [Matrix.det_fin_three, perm, cycle]
  exact fun z => hn (by rw [← e, z, mul_zero])

private theorem char_two : (1 : K) + 1 = 0 := by
  simpa only [one_add_one_eq_two, Nat.cast_ofNat] using CharP.cast_eq_zero K 2

omit [CharP K 2] in
private theorem reduce_cube {w : K} (hw : w ^ 3 = 1) (n : ℕ) :
    w ^ n = w ^ (n % 3) := by
  calc
    w ^ n = w ^ (n % 3 + 3 * (n / 3)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, hw, one_pow, mul_one]

private theorem gram_B {w : K} (hw : w ^ 2 + w + 1 = 0) (hw3 : w ^ 3 = 1) :
    adj (B w) * B w = perm swap := by
  have htwo : (1 : K) + 1 = 0 := char_two
  have hw_sum : w ^ 2 + w = 1 := by linear_combination hw - htwo
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, frobenius_def, Matrix.mul_apply, Fin.sum_univ_three, B, perm, swap] <;>
    ring_nf <;>
    (try simp only [hw3, reduce_cube hw3 4, reduce_cube hw3 6]) <;> norm_num <;>
    first | linear_combination hw_sum | linear_combination htwo | linear_combination htwo * w

private theorem gram_C {r w : K} (hr : r ^ 3 = w) (hw : w ^ 2 + w + 1 = 0)
    (hw3 : w ^ 3 = 1) : adj (C r w) * C r w = perm cycle := by
  have htwo : (1 : K) + 1 = 0 := char_two
  have h6 : r ^ 6 = w ^ 2 := by rw [show 6 = 3 * 2 by decide, pow_mul, hr]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, frobenius_def, Matrix.mul_apply, Fin.sum_univ_three, C, perm, cycle] <;>
    ring_nf <;> (try simp only [hr, h6]) <;> ring_nf <;>
    (try simp only [reduce_cube hw3 8, reduce_cube hw3 7, reduce_cube hw3 6, reduce_cube hw3 5,
      reduce_cube hw3 4, hw3]) <;> norm_num <;>
    first | linear_combination hw | linear_combination htwo

private theorem quartic_B {w : K} (hb : (B w).det ≠ 0)
    (gram : adj (B w) * B w = perm swap) : quartic (B w) = B w := by
  apply adj_cancel_left hb
  rw [quartic, ← adj_mul, gram]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj, perm, swap]

private theorem quartic_C {r w : K} (hc : (C r w).det ≠ 0)
    (gram : adj (C r w) * C r w = perm cycle) :
    quartic (C r w) = C r w * perm cycle := by
  apply adj_cancel_left hc
  rw [quartic, ← adj_mul, ← mul_assoc, gram]
  ext i j
  rw [perm_mul]
  fin_cases i <;> fin_cases j <;> simp [adj, perm, cycle]

private theorem quartic_rational {G : Mat K} (h : rational G) : quartic G = G := by
  have hG : G.det ≠ 0 := by rw [h.1]; exact one_ne_zero
  have hh : G⁻¹ = adj G := Matrix.inv_eq_left_inv h.2
  have hg : G * adj G = 1 := hh ▸ inv_right hG
  have e := congrArg adj h.2
  rw [adj_mul, adj_one] at e
  calc
    quartic G = (G * adj G) * quartic G := by rw [hg, one_mul]
    _ = G := by rw [mul_assoc, quartic, e, mul_one]

private theorem quartic_conj {A X : Mat K} (ha : A.det ≠ 0)
    (hA : quartic A = A) (hX : quartic X = X) :
    quartic (conjugate A X) = conjugate A X := by
  apply cancel_right ha
  have e := congrArg quartic (conj_basis ha X)
  rw [quartic_mul, quartic_mul, hA, hX] at e
  rwa [conj_basis ha]

private theorem conj_injective {A : Mat K} (ha : A.det ≠ 0) :
    Function.Injective (conjugate A) := by
  intro X Y h
  apply cancel_left ha
  rw [← conj_basis ha X, ← conj_basis ha Y, h]

omit [CharP K 2] in
private theorem fourth_of_cube {x : K} (h : x ^ 3 = 1) : x ^ 4 = x := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, h, one_mul]

/-- The quartic Frobenius cycles the three eigenlines of the second torus. -/
private theorem cycling_scalar {A : Mat K} (ha : A.det ≠ 0)
    (hA : quartic A = A * perm cycle) (d : Fin 3 → K)
    (hq : quartic (conjugate A (diagonal d)) = conjugate A (diagonal d))
    (hc : conjugate A (diagonal d) ^ 3 = 1) :
    ∃ a : K, conjugate A (diagonal d) = Matrix.scalar (Fin 3) a := by
  have hpow : diagonal d ^ 3 = 1 := by
    apply conj_injective ha
    rwa [conj_pow ha, conj_one ha]
  have hd : ∀ i, d i ^ 3 = 1 := by
    rw [diagonal_pow, ← Matrix.diagonal_one] at hpow
    intro i
    exact congrFun (Matrix.diagonal_injective hpow) i
  have hD : quartic (diagonal d) = diagonal d := by
    rw [quartic_diag]
    congr 1
    funext i
    exact fourth_of_cube (hd i)
  have e := congrArg quartic (conj_basis ha (diagonal d))
  rw [quartic_mul, quartic_mul, hq, hA, hD,
    ← mul_assoc (conjugate A (diagonal d)), conj_basis ha] at e
  repeat rw [mul_assoc A] at e
  have eq := cancel_left ha e
  have hp (i : Fin 3) : d i = d (cycle i) := by
    have entry := congrArg (fun M : Mat K => M i (cycle i)) eq
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, perm] using entry
  have h01 : d 0 = d 1 := hp 0
  have h12 : d 1 = d 2 := hp 1
  have hconst : d = fun _ => d 0 := by
    funext i
    fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
  exact ⟨d 0, by rw [hconst, ← Matrix.scalar_apply, conj_scalar ha]⟩

private theorem not_conjugate {r w : K} (hw1 : w ≠ 1) (hw3 : w ^ 3 = 1)
    (hb : (B w).det ≠ 0) (hc : (C r w).det ≠ 0)
    (gb : adj (B w) * B w = perm swap) (gc : adj (C r w) * C r w = perm cycle) :
    ¬ ∃ g : Mat K, rational g ∧ ∀ X : Mat K,
          X ∈ torus (B w) ↔ conjugate g X ∈ torus (C r w) := by
  rintro ⟨g, hg, h⟩
  let d : Fin 3 → K := ![1, w, w ^ 2]
  let X := conjugate (B w) (diagonal d)
  have hdprod : (∏ i, d i) = 1 := by
    rw [Fin.prod_univ_three]
    change 1 * w * w ^ 2 = 1
    linear_combination hw3
  have hd3 (i : Fin 3) : d i ^ 3 = 1 := by
    fin_cases i
    · change (1 : K) ^ 3 = 1
      simp
    · exact hw3
    · change (w ^ 2) ^ 3 = 1
      rw [← pow_mul, mul_comm 2 3, pow_mul, hw3, one_pow]
  have hx3 : X ^ 3 = 1 := by
    change conjugate (B w) (diagonal d) ^ 3 = 1
    rw [← conj_pow hb, diagonal_pow]
    have e : d ^ 3 = (fun _ => (1 : K)) := funext hd3
    rw [e, Matrix.diagonal_one, conj_one hb]
  have hxq : quartic X = X := by
    apply quartic_conj hb (quartic_B hb gb)
    rw [quartic_diag]
    congr 1
    exact funext (fun i => fourth_of_cube (hd3 i))
  obtain ⟨e, _, he⟩ := (h X).mp ⟨d, hdprod, rfl⟩
  have hg0 : g.det ≠ 0 := by rw [hg.1]; exact one_ne_zero
  have hyq : quartic (conjugate g X) = conjugate g X :=
    quartic_conj hg0 (quartic_rational hg) hxq
  have hy3 : conjugate g X ^ 3 = 1 := by rw [← conj_pow hg0, hx3, conj_one hg0]
  rw [he] at hyq hy3
  obtain ⟨a, ha⟩ := cycling_scalar hc (quartic_C hc gc) e hyq hy3
  have hxscalar : X = Matrix.scalar (Fin 3) a := by
    apply conj_injective hg0
    rw [he, ha, conj_scalar hg0]
  have hdscalar : diagonal d = Matrix.scalar (Fin 3) a := by
    apply conj_injective hb
    exact hxscalar.trans (conj_scalar hb a).symm
  rw [Matrix.scalar_apply] at hdscalar
  have e0 : (1 : K) = a := congrFun (Matrix.diagonal_injective hdscalar) 0
  have e1 : w = a := congrFun (Matrix.diagonal_injective hdscalar) 1
  exact hw1 (e1.trans e0.symm)

omit [CharP K 2] in
private theorem roots [IsAlgClosed K] :
    ∃ r w : K, r ^ 3 = w ∧ w ^ 2 + w + 1 = 0 := by
  open Polynomial in
  let P : K[X] := X ^ 2 + X + 1
  have hP : P.degree ≠ 0 := by
    intro h
    have hc : P.coeff 2 = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      rw [h]
      decide
    simp [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one] at hc
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root P hP
  let Q : Polynomial K := Polynomial.X ^ 3 - Polynomial.C w
  have hQn : Q.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  have hQ : Q.degree ≠ 0 := by
    intro h
    have hnat : Q.natDegree = 0 := by
      change Q.degree.unbotD 0 = 0
      rw [h]
      rfl
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hQ
  refine ⟨r, w, ?_, ?_⟩
  · exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot, Q] using hr)
  · simpa [Polynomial.IsRoot, P] using hw

end MO332689

open MO332689 in
theorem OMA.solution : type_of% @OMA.S_mo_332689.main := by
  intro K _ _ _
  obtain ⟨r, w, hr, hw⟩ := roots (K := K)
  have htwo : (1 : K) + 1 = 0 := char_two
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw1 : w ≠ 1 := by
    intro e
    rw [e, one_pow, htwo, zero_add] at hw
    exact one_ne_zero hw
  have gb := gram_B hw hw3
  have gc := gram_C hr hw hw3
  have hb := gram_det (Or.inl rfl) gb
  have hc := gram_det (Or.inr rfl) gc
  refine ⟨B w, C r w, hb, hc, stable_torus hb swap gb, stable_torus hc cycle gc, ?_,
    not_conjugate hw1 hw3 hb hc gb gc⟩
  exact (fixed_scalar hb swap (Or.inl rfl) gb).trans
    (fixed_scalar hc cycle (Or.inr rfl) gc).symm

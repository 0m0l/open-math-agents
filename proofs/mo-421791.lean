import OMAStatements.S_mo_421791
import Mathlib


namespace OMA.Aux421791

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

def E0 : WeierstrassCurve.Affine ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 8 }

theorem EL_eq_iff {L : Type*} [Field L] [Algebra ℚ L] (x y : L) :
    (E0⁄L).Equation x y ↔ y ^ 2 = x ^ 3 + 8 := by
  rw [equation_iff]; simp [E0, map_ofNat]

theorem EL_Δ {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] : (E0⁄L).Δ ≠ 0 := by
  simp [E0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, map_ofNat]


abbrev E : WeierstrassCurve.Affine ℚ := E0⁄ℚ

section coeffs
variable {L : Type*} [Field L] [Algebra ℚ L]
@[simp] theorem EL_a1 : (E0⁄L).a₁ = 0 := by simp [E0]
@[simp] theorem EL_a2 : (E0⁄L).a₂ = 0 := by simp [E0]
@[simp] theorem EL_a3 : (E0⁄L).a₃ = 0 := by simp [E0]
@[simp] theorem EL_a4 : (E0⁄L).a₄ = 0 := by simp [E0]
end coeffs

theorem v2two : padicValRat 2 (2 : ℚ) = 1 := by
  have := padicValRat.self (p := 2) (by norm_num); exact_mod_cast this

theorem v2three : padicValRat 2 (3 : ℚ) = 0 := by
  have : padicValRat 2 ((3 : ℕ) : ℚ) = padicValNat 2 3 := padicValRat.of_nat
  rw [show ((3 : ℕ) : ℚ) = 3 by norm_num] at this
  rw [this]; norm_num [padicValNat.eq_zero_of_not_dvd]

theorem E_eq_iff (x y : ℚ) : E.Equation x y ↔ y ^ 2 = x ^ 3 + 8 := EL_eq_iff x y

theorem E_Δ : E.Δ ≠ 0 := EL_Δ

theorem E_ns {x y : ℚ} (h : y ^ 2 = x ^ 3 + 8) : E.Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero E_Δ).1 ((E_eq_iff x y).2 h)

theorem val_y {x y : ℚ} (h : y ^ 2 = x ^ 3 + 8) (hx : padicValRat 2 x < 0) :
    y ≠ 0 ∧ 2 * padicValRat 2 y = 3 * padicValRat 2 x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h3 : padicValRat 2 (x ^ 3) = 3 * padicValRat 2 x := by
    rw [padicValRat.pow x]; push_cast; ring
  have h8 : padicValRat 2 (8 : ℚ) = 3 := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, padicValRat.pow (2:ℚ), v2two]; norm_num
  have hsum : x ^ 3 + 8 ≠ 0 := by
    intro h0
    have : x ^ 3 = -8 := by linarith
    have := congrArg (padicValRat 2) this
    rw [h3, padicValRat.neg, h8] at this; omega
  have hv : padicValRat 2 (x ^ 3 + 8) = 3 * padicValRat 2 x := by
    rw [padicValRat.add_eq_of_lt hsum (pow_ne_zero 3 hx0) (by norm_num) (by rw [h3, h8]; omega), h3]
  have hy0 : y ≠ 0 := by rintro rfl; apply hsum; rw [← h]; ring
  refine ⟨hy0, ?_⟩
  rw [← hv, ← h, padicValRat.pow y]; push_cast; ring

theorem dbl_val {x y : ℚ} (h : E.Nonsingular x y) (hx : padicValRat 2 x < 0) :
    ∃ x' y' h', Point.some x y h + Point.some x y h = Point.some x' y' h' ∧
      padicValRat 2 x' = padicValRat 2 x - 2 := by
  have heq : y ^ 2 = x ^ 3 + 8 := (E_eq_iff x y).1 h.1
  obtain ⟨hy0, hvy⟩ := val_y heq hx
  have hne : y ≠ E.negY x y := by
    simp only [negY, EL_a1, EL_a3]; intro h'; apply hy0; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hne, ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [slope_of_Y_ne rfl hne]
  simp only [addX, negY, EL_a1, EL_a2, EL_a3, EL_a4]
  have e1 : (3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y) / (y - (-y - 0 * x - 0)) = 3 * x ^ 2 / (2 * y) := by
    congr 1 <;> ring
  rw [e1]
  set l := 3 * x ^ 2 / (2 * y) with hl
  have hl0 : l ≠ 0 := by positivity
  have hvl : padicValRat 2 l = 2 * padicValRat 2 x - 1 - padicValRat 2 y := by
    rw [hl, padicValRat.div (by positivity) (by positivity), padicValRat.mul (by norm_num) (by positivity),
      padicValRat.mul (by norm_num) hy0, padicValRat.pow x]
    rw [v2three, v2two]; push_cast; ring
  have hvl2 : padicValRat 2 (l ^ 2) = padicValRat 2 x - 2 := by
    rw [padicValRat.pow l, hvl]; push_cast; omega
  have hv2x : padicValRat 2 (-x - x) = padicValRat 2 x + 1 := by
    rw [show -x - x = -2 * x by ring, padicValRat.mul (by norm_num) hx0, padicValRat.neg, v2two]; ring
  have hsum : l ^ 2 + (-x - x) ≠ 0 := by
    intro h0
    have : l ^ 2 = 2 * x := by linarith
    have := congrArg (padicValRat 2) this
    rw [hvl2, padicValRat.mul (by norm_num) hx0, v2two] at this; omega
  have : l ^ 2 + 0 * l - 0 - x - x = l ^ 2 + (-x - x) := by ring
  rw [this, padicValRat.add_eq_of_lt hsum (pow_ne_zero 2 hl0) (by intro h0; apply hx0; linarith)
    (by rw [hvl2, hv2x]; omega), hvl2]


theorem T_eq : ((13 / 8 : ℚ)) ^ 2 = (-7 / 4) ^ 3 + 8 := by norm_num

noncomputable def T : E.Point := Point.some (-7 / 4) (13 / 8) (E_ns T_eq)

theorem pow2_T : ∀ k : ℕ, ∃ x y h, (2 ^ k) • T = Point.some x y h ∧
    padicValRat 2 x = -2 - 2 * (k : ℤ) := by
  intro k
  induction k with
  | zero =>
    refine ⟨-7 / 4, 13 / 8, E_ns T_eq, by simp [T], ?_⟩
    rw [padicValRat.div (by norm_num) (by norm_num), padicValRat.neg,
      show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow (2:ℚ), v2two]
    have : padicValRat 2 (7 : ℚ) = 0 := by
      have : padicValRat 2 ((7 : ℕ) : ℚ) = padicValNat 2 7 := padicValRat.of_nat
      rw [show ((7 : ℕ) : ℚ) = 7 by norm_num] at this
      rw [this]; norm_num [padicValNat.eq_zero_of_not_dvd]
    rw [this]; norm_num
  | succ k ih =>
    obtain ⟨x, y, h, hT, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_val h (by rw [hv]; omega)
    refine ⟨x', y', h', ?_, by rw [hv', hv]; push_cast; ring⟩
    rw [pow_succ, mul_comm, mul_smul, two_smul, hT, hd]

theorem T_nontors (n : ℕ) (hn : 1 ≤ n) : n • T ≠ 0 := by
  intro h
  have key : ∀ k : ℕ, (2 ^ k) • T = (2 ^ k % n) • T := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div (2 ^ k) n]
    rw [add_smul, mul_comm, mul_smul, h, nsmul_zero, add_zero]
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨2 ^ k % n, Nat.mod_lt _ (by omega)⟩ : Fin n))
  simp only [Fin.mk.injEq] at he
  have e : (2 ^ a) • T = (2 ^ b) • T := by rw [key a, key b, he]
  obtain ⟨x, y, h1, hx1, hv1⟩ := pow2_T a
  obtain ⟨x', y', h2, hx2, hv2⟩ := pow2_T b
  rw [hx1, hx2] at e
  simp only [Point.some.injEq] at e
  rw [e.1] at hv1
  rw [hv1] at hv2
  omega

def fpoly {R : Type*} [CommRing R] (z w : R) : R :=
  16 * z ^ 2 * w ^ 2 + 56 * z ^ 2 * w + 56 * z * w ^ 2 + 49 * z ^ 2 + 49 * w ^ 2 - 98 * z * w
    - 512 * z - 512 * w + 896

def Upoly {R : Type*} [CommRing R] (z w : R) : R :=
  -4 * (4 * z + 7) ^ 2 * w - 112 * z ^ 2 + 196 * z + 1024

theorem key_id {R : Type*} [CommRing R] (z w : R) :
    Upoly z w ^ 2 - 43264 * (z ^ 3 + 8) = 16 * (4 * z + 7) ^ 2 * fpoly z w := by
  unfold Upoly fpoly; ring

theorem fpoly_symm {R : Type*} [CommRing R] (z w : R) : fpoly z w = fpoly w z := by
  unfold fpoly; ring

/-- X^3 + 8 is not a square in RatFunc ℂ -/
theorem sqrt_of_curve {K : Type*} [Field K] [CharZero K] {z w : K} (h : fpoly z w = 0) :
    (Upoly z w / 208) ^ 2 = z ^ 3 + 8 := by
  have := key_id z w
  rw [h, mul_zero, sub_eq_zero] at this
  rw [div_pow, this]; ring

theorem map_fpoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z w : R) :
    φ (fpoly z w) = fpoly (φ z) (φ w) := by
  simp [fpoly, map_ofNat]

section pts
variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [DecidableEq L]

def px : (E0⁄L).Point → L
  | .zero => 0
  | .some x _ _ => x

noncomputable def TL : (E0⁄L).Point := Point.map (Algebra.ofId ℚ L) T

theorem TL_eq : (TL : (E0⁄L).Point) = Point.some (-7 / 4) (13 / 8)
    ((equation_iff_nonsingular_of_Δ_ne_zero EL_Δ).1 ((EL_eq_iff _ _).2 (by norm_num))) := by
  simp [TL, T, Point.map_some]

theorem ns_of {x y : L} (h : y ^ 2 = x ^ 3 + 8) : (E0⁄L).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero EL_Δ).1 ((EL_eq_iff x y).2 h)

theorem add_T_x {z w : L} (hf : fpoly z w = 0) (hz : z ≠ -7 / 4) :
    px (Point.some z (Upoly z w / 208) (ns_of (sqrt_of_curve hf)) + TL) = w := by
  rw [TL_eq, Point.add_of_X_ne hz]
  simp only [px, addX, EL_a1, EL_a2, slope_of_X_ne hz]
  have hz' : z + 7 / 4 ≠ 0 := by intro h; apply hz; linear_combination h
  have hzz : z - -7 / 4 ≠ 0 := by intro h; apply hz; linear_combination h
  have h4 : (4 * z + 7) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h; apply hz; linear_combination h / 4)
  have h4' : 49 + z * 56 + z ^ 2 * 16 ≠ 0 := by convert h4 using 1; ring
  have h4'' : 16 * z ^ 2 + 56 * z + 49 ≠ 0 := by convert h4 using 1; ring
  rw [← sub_eq_zero]
  calc _ = fpoly z w / 169 := by
        have h7 : 4 * z - -7 ≠ 0 := by intro h; apply hz; linear_combination h / 4
        unfold fpoly Upoly; field_simp; ring
    _ = 0 := by rw [hf, zero_div]


theorem map_TL (f : L →ₐ[ℚ] L) : Point.map f (TL : (E0⁄L).Point) = TL := by
  unfold TL; rw [Point.map_map]
  have : f.comp (Algebra.ofId ℚ L) = Algebra.ofId ℚ L := Subsingleton.elim _ _
  rw [this]

theorem px_map (f : L →ₐ[ℚ] L) (R : (E0⁄L).Point) : px (Point.map f R) = f (px R) := by
  cases R with
  | zero => simp [px, Point.map_zero]; rfl
  | some x y h => rfl

theorem map_eq_or_neg (f : L →ₐ[ℚ] L) (R : (E0⁄L).Point) (hR : f (px R) = px R) :
    Point.map f R = R ∨ Point.map f R = -R := by
  cases R with
  | zero => left; rfl
  | some x y h =>
    simp only [px] at hR
    have hy : y ^ 2 = x ^ 3 + 8 := (EL_eq_iff x y).1 h.1
    have hfy : (f y) ^ 2 = y ^ 2 := by rw [← map_pow, hy]; simp [hR, map_ofNat]
    have : (f y - y) * (f y + y) = 0 := by linear_combination hfy
    rw [Point.map_some, Point.neg_some]
    rcases mul_eq_zero.1 this with h1 | h1
    · left; simp only [Point.some.injEq]; exact ⟨hR, by linear_combination h1⟩
    · right; simp only [Point.some.injEq, negY, EL_a1, EL_a3]
      exact ⟨hR, by linear_combination h1⟩

theorem TL_nontors (n : ℕ) (hn : 1 ≤ n) : n • (TL : (E0⁄L).Point) ≠ 0 := by
  intro h
  apply T_nontors n hn
  apply Point.map_injective (Algebra.ofId ℚ L)
  rw [map_nsmul]; exact h


omit [DecidableEq L] in
theorem normal_L [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L] : Normal ℚ L :=
  normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩

omit [DecidableEq L] in
theorem exists_moving [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L] (K : IntermediateField ℚ L) (x : L) (hx : x ∉ K) :
    ∃ σ : L ≃ₐ[K] L, σ x ≠ x := by
  have := normal_L (L := L)
  have hint : IsIntegral K x := (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top
  have h2 : 2 ≤ (minpoly K x).natDegree := by
    rw [minpoly.two_le_natDegree_iff hint]
    rintro ⟨k, rfl⟩; exact hx k.2
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hcard := card_rootSet_eq_natDegree (K := L) hsep (IsAlgClosed.splits _)
  have hxr : x ∈ (minpoly K x).rootSet L := by
    rw [mem_rootSet]; exact ⟨minpoly.ne_zero hint, minpoly.aeval K x⟩
  obtain ⟨⟨y, hy⟩, hyx⟩ : ∃ y : (minpoly K x).rootSet L, y ≠ ⟨x, hxr⟩ := by
    by_contra hall; simp only [not_exists, ne_eq, not_not] at hall
    have : Fintype.card ((minpoly K x).rootSet L) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a b => (hall a).trans (hall b).symm
    omega
  have hy' : y ≠ x := fun h => hyx (Subtype.ext h)
  rw [mem_rootSet] at hy
  have hmin : minpoly K y = minpoly K x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy.2 (minpoly.monic hint)).symm
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := L)).1 hmin
  have h3 : σ • x = y := hσ
  exact ⟨σ, by change σ • x ≠ x; rw [h3]; exact hy'⟩


theorem nsmul_TL_inj {a b : ℕ} (hab : a ≠ b) (h : a • (TL : (E0⁄L).Point) = b • TL) : False := by
  rcases lt_or_gt_of_ne hab with h1 | h1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h1
    rw [add_assoc, add_nsmul, left_eq_add] at h
    exact TL_nontors (k + 1) (by omega) h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h1
    rw [add_assoc, add_nsmul, eq_comm, left_eq_add] at h
    exact TL_nontors (k + 1) (by omega) h

theorem galois [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L] (z w : L) (hf : fpoly z w = 0)
    (hz : z ≠ -7 / 4)
    (hzw : w ∉ IntermediateField.adjoin ℚ {z}) (hwz : z ∉ IntermediateField.adjoin ℚ {w}) : False := by
  set y := Upoly z w / 208
  have hy : y ^ 2 = z ^ 3 + 8 := sqrt_of_curve hf
  set P : (E0⁄L).Point := Point.some z y (ns_of hy)
  have hPT : px (P + TL) = w := add_T_x hf hz
  obtain ⟨σ, hσ⟩ := exists_moving (IntermediateField.adjoin ℚ {z}) w hzw
  obtain ⟨τ, hτ⟩ := exists_moving (IntermediateField.adjoin ℚ {w}) z hwz
  let s : L →ₐ[ℚ] L := ((σ.restrictScalars ℚ : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L)
  let t : L →ₐ[ℚ] L := ((τ.restrictScalars ℚ : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L)
  have hsz : s z = z := by
    have := σ.commutes ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
    exact this
  have htw : t w = w := by
    have := τ.commutes ⟨w, IntermediateField.mem_adjoin_simple_self ℚ w⟩
    exact this
  have hsw : s w ≠ w := hσ
  have htz : t z ≠ z := hτ
  have hsP : Point.map s P = -P := by
    rcases map_eq_or_neg s P (by simp only [P, px]; exact hsz) with h | h
    · exfalso; apply hsw
      have := px_map s (P + TL)
      rw [map_add, h, map_TL, hPT] at this
      exact this.symm
    · exact h
  have htP : Point.map t P = -P - 2 • TL := by
    rcases map_eq_or_neg t (P + TL) (by rw [hPT]; exact htw) with h | h
    · exfalso; apply htz
      rw [map_add, map_TL, add_left_inj] at h
      have := px_map t P
      rw [h] at this
      exact this.symm
    · rw [map_add, map_TL] at h
      rw [eq_sub_of_add_eq h, two_nsmul]; abel
  let ρ : L →ₐ[ℚ] L := t.comp s
  have hρP : Point.map ρ P = P + 2 • TL := by
    rw [← Point.map_map, hsP, map_neg, htP]; abel
  have hit : ∀ n : ℕ, ∃ g : L →ₐ[ℚ] L, Point.map g P = P + (2 * n) • TL := by
    intro n
    induction n with
    | zero => exact ⟨AlgHom.id ℚ L, by simp; cases P <;> rfl⟩
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨ρ.comp g, ?_⟩
      rw [← Point.map_map, hg, map_add, hρP, map_nsmul, map_TL, mul_add, add_nsmul]; abel
  choose G hG using hit
  have hzi : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hyi : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  have mem : ∀ (g : L →ₐ[ℚ] L) (x : L), IsIntegral ℚ x → g x ∈ (minpoly ℚ x).rootSet L := by
    intro g x hx
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hx, by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  let Φ : ℕ → (minpoly ℚ z).rootSet L × (minpoly ℚ y).rootSet L :=
    fun n => (⟨G n z, mem _ _ hzi⟩, ⟨G n y, mem _ _ hyi⟩)
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at he
  have hP : Point.map (G m) P = Point.map (G n) P := by
    simp only [P, Point.map_some, Point.some.injEq]; exact he
  rw [hG, hG, add_right_inj] at hP
  exact nsmul_TL_inj (by omega) hP

end pts

end OMA.Aux421791

namespace OMA.Aux421791

open Polynomial

theorem not_square (Y : RatFunc ℂ) : Y ^ 2 ≠ algebraMap ℂ[X] (RatFunc ℂ) (X ^ 3 + 8) := by
  intro h
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) Y
  have hd' : algebraMap ℂ[X] (RatFunc ℂ) d ≠ 0 := by
    intro h0; apply nonZeroDivisors.ne_zero hd
    exact (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (by rw [h0, map_zero])
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hd')] at h
  rw [← map_pow, ← map_pow, ← map_mul] at h
  have h2 := IsFractionRing.injective ℂ[X] (RatFunc ℂ) h
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hq : (X ^ 3 + 8 : ℂ[X]) ≠ 0 := by
    intro h0; have := congrArg (fun p => p.natDegree) h0
    simp at this
    rw [natDegree_add_eq_left_of_natDegree_lt] at this <;> simp at this ⊢
  have hdeg : (X ^ 3 + 8 : ℂ[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hn0 : n ≠ 0 := by
    rintro rfl; simp at h2; rcases h2 with h2 | h2
    · exact hq h2
    · exact hd0 h2
  have := congrArg natDegree h2
  rw [natDegree_pow, natDegree_mul hq (pow_ne_zero 2 hd0), natDegree_pow, hdeg] at this
  omega


theorem map_Upoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z w : R) :
    φ (Upoly z w) = Upoly (φ z) (φ w) := by
  simp [Upoly, map_ofNat]

noncomputable def pA : ℂ[X] := 16 * X ^ 2 + 56 * X + 49
noncomputable def pB : ℂ[X] := 56 * X ^ 2 - 98 * X - 512
noncomputable def pC : ℂ[X] := 49 * X ^ 2 - 512 * X + 896

theorem p_eq : fpoly (X : ℂ[X][X]) (C X) = C pA * X ^ 2 + C pB * X + C pC := by
  simp only [fpoly, pA, pB, pC, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

theorem p_prim : (fpoly (X : ℂ[X][X]) (C X)).IsPrimitive := by
  intro r hr
  rw [p_eq, C_dvd_iff_dvd_coeff] at hr
  have h2 := hr 2
  have h0 := hr 0
  have c2 : (C pA * X ^ 2 + C pB * X + C pC).coeff 2 = pA := by simp [coeff_X, coeff_C]
  have c0 : (C pA * X ^ 2 + C pB * X + C pC).coeff 0 = pC := by simp [coeff_X, coeff_C]
  rw [c2] at h2; rw [c0] at h0
  by_contra hu
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [zero_dvd_iff] at h2
    have := congrArg (eval 0) h2; simp [pA] at this
  have hdeg : r.degree ≠ 0 := fun h => hu (isUnit_iff_degree_eq_zero.2 h)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root r hdeg
  have e2 : pA.eval α = 0 := by obtain ⟨q, hq⟩ := h2; rw [hq, eval_mul, hα, zero_mul]
  have e0 : pC.eval α = 0 := by obtain ⟨q, hq⟩ := h0; rw [hq, eval_mul, hα, zero_mul]
  simp [pA, pC] at e2 e0
  have : (4 * α + 7) ^ 2 = 0 := by linear_combination e2
  have hα' : α = -7 / 4 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this; linear_combination this / 4
  rw [hα'] at e0; norm_num at e0

theorem p_irred_K : Irreducible ((fpoly (X : ℂ[X][X]) (C X)).map (algebraMap ℂ[X] (RatFunc ℂ))) := by
  set φ := algebraMap ℂ[X] (RatFunc ℂ)
  have hA : φ pA ≠ 0 := by
    intro h; rw [map_eq_zero_iff φ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))] at h
    have := congrArg (eval 0) h; simp [pA] at this
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [p_eq]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
    rw [natDegree_quadratic hA]; simp
  · intro r hr
    have : fpoly r (φ X) = 0 := by
      rw [IsRoot] at hr
      rw [← hr, show map φ (fpoly X (C X)) = mapRingHom φ (fpoly X (C X)) from rfl, map_fpoly,
        coe_mapRingHom, map_X, map_C, ← coe_evalRingHom, map_fpoly]
      simp
    rw [fpoly_symm] at this
    have := sqrt_of_curve this
    apply not_square (Upoly (φ X) r / 208)
    rw [this]; simp [φ, map_ofNat]


theorem p_irred : Irreducible (fpoly (X : ℂ[X][X]) (C X)) :=
  (p_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)).2 p_irred_K

noncomputable def e2 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] ℂ[X] :=
  (MvPolynomial.finSuccEquiv ℂ 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))

noncomputable def Φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] ℂ[X][X] :=
  (MvPolynomial.finSuccEquiv ℂ 1).trans (Polynomial.mapAlgEquiv e2)

theorem Φ0 : Φ (MvPolynomial.X 0) = X := by
  simp [Φ, MvPolynomial.finSuccEquiv_X_zero]

theorem Φ1 : Φ (MvPolynomial.X 1) = C X := by
  show Φ (MvPolynomial.X (Fin.succ (0 : Fin 1))) = C X
  unfold Φ; rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ]
  simp [e2, MvPolynomial.finSuccEquiv_X_zero]

theorem fC_irred : Irreducible (fpoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (MvPolynomial.X 1)) := by
  rw [← MulEquiv.irreducible_iff (Φ.toRingEquiv.toMulEquiv)]
  have : Φ.toRingEquiv.toMulEquiv (fpoly (MvPolynomial.X 0) (MvPolynomial.X 1)) =
      fpoly (X : ℂ[X][X]) (C X) := by
    change Φ.toRingEquiv.toRingHom _ = _
    rw [map_fpoly]; simp [Φ0, Φ1]
  rw [this]; exact p_irred


def IsConst (W : RatFunc ℂ) : Prop := ∃ c : ℂ, W = algebraMap ℂ (RatFunc ℂ) c

theorem const_of_root (q : ℂ[X]) (hq : q ≠ 0) (W : RatFunc ℂ) (h : aeval W q = 0) : IsConst W := by
  have hint : IsIntegral ℂ W := (IsAlgebraic.isIntegral ⟨q, hq, h⟩)
  have hirr := minpoly.irreducible hint
  have := minpoly.mem_range_of_degree_eq_one ℂ W (IsAlgClosed.degree_eq_one_of_irreducible ℂ hirr)
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

theorem X_not_const : ¬ IsConst (RatFunc.X : RatFunc ℂ) := by
  rintro ⟨c, hc⟩
  rw [← RatFunc.algebraMap_X, IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)] at hc
  have := IsFractionRing.injective ℂ[X] (RatFunc ℂ) hc
  have := congrArg natDegree this
  simp at this

theorem fermat_const (A B : RatFunc ℂ) (h : A ^ 3 + B ^ 3 = 1) : IsConst A := by
  by_cases hA : A = 0
  · exact ⟨0, by simp [hA]⟩
  by_cases hB : B = 0
  · rw [hB] at h
    apply const_of_root (X ^ 3 - 1) (by
      intro h0; have := congrArg natDegree h0; rw [natDegree_sub_eq_left_of_natDegree_lt] at this
        <;> simp at this ⊢) A
    simp; linear_combination h
  obtain ⟨a, d1, hd1, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) A
  obtain ⟨b, d2, hd2, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) B
  set φ := algebraMap ℂ[X] (RatFunc ℂ)
  have hinj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hd1' : d1 ≠ 0 := nonZeroDivisors.ne_zero hd1
  have hd2' : d2 ≠ 0 := nonZeroDivisors.ne_zero hd2
  have hφ1 : φ d1 ≠ 0 := by rw [map_ne_zero_iff φ hinj]; exact hd1'
  have hφ2 : φ d2 ≠ 0 := by rw [map_ne_zero_iff φ hinj]; exact hd2'
  have ha : a ≠ 0 := by rintro rfl; simp at hA
  have hb : b ≠ 0 := by rintro rfl; simp at hB
  have key : (a * d2) ^ 3 + (b * d1) ^ 3 = (d1 * d2) ^ 3 := by
    apply hinj
    simp only [map_add, map_pow, map_mul]
    field_simp at h
    linear_combination h
  obtain ⟨g, a', b', c', ⟨h1, h2, h3⟩, u1, u2, u3⟩ :=
    fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3) le_rfl (by norm_num)
      (a * d2) (b * d1) (d1 * d2) (mul_ne_zero ha hd2') (mul_ne_zero hb hd1') (mul_ne_zero hd1' hd2') key
  obtain ⟨r1, -, hr1⟩ := Polynomial.isUnit_iff.1 u1
  obtain ⟨r3, hr3u, hr3⟩ := Polynomial.isUnit_iff.1 u3
  have hg : g ≠ 0 := by rintro rfl; rw [mul_zero] at h3; exact mul_ne_zero hd1' hd2' h3
  refine ⟨r1 / r3, ?_⟩
  have : φ a / φ d1 = φ (a * d2) / φ (d1 * d2) := by
    rw [map_mul, map_mul]; field_simp
  rw [this, h1, h3, ← hr1, ← hr3, map_mul, map_mul]
  have hgφ : φ g ≠ 0 := by rw [map_ne_zero_iff φ hinj]; exact hg
  have hr3' : r3 ≠ 0 := hr3u.ne_zero
  rw [mul_div_mul_right _ _ hgφ, map_div₀, IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ),
    IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) r3]
  rfl


theorem fermat_from_curve (Z W : RatFunc ℂ) (h : fpoly Z W = 0) (hZ : ¬ IsConst Z) : False := by
  have hY := sqrt_of_curve h
  set Y := Upoly Z W / 208
  have hZ0 : Z ≠ 0 := fun h0 => hZ ⟨0, by simp [h0]⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / 54 : ℂ) (by norm_num : 0 < 2)
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 3)
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hκ0 : κ ≠ 0 := by rintro rfl; simp at hκ; exact hc0 hκ.symm
  set ι := algebraMap ℂ (RatFunc ℂ)
  have hcR : (ι c) ^ 2 = -1 / 54 := by rw [← map_pow, hc, map_div₀, map_neg, map_one, map_ofNat]
  have hκR : (ι κ) ^ 3 = ι c := by rw [← map_pow, hκ]
  have hκR0 : ι κ ≠ 0 := by simpa [ι] using hκ0
  set A := (36 * ι c + Y) / (6 * Z) / ι κ
  set B := (36 * ι c - Y) / (6 * Z) / ι κ
  have hAB : A ^ 3 + B ^ 3 = 1 := by
    have hcR0 : ι c ≠ 0 := by simpa [ι] using hc0
    simp only [A, B]
    field_simp
    rw [hκR]
    linear_combination (216 * ι c) * hY + 93312 * ι c * hcR
  obtain ⟨a, ha⟩ := fermat_const A B hAB
  obtain ⟨b, hb⟩ := fermat_const B A (by rw [add_comm]; exact hAB)
  have hcR0 : ι c ≠ 0 := by simpa [ι] using hc0
  have hsum : A + B = 12 * ι c / (Z * ι κ) := by
    simp only [A, B]; field_simp; ring
  have hs0 : A + B ≠ 0 := by rw [hsum]; exact div_ne_zero (by simp [hcR0]) (mul_ne_zero hZ0 hκR0)
  apply hZ
  refine ⟨12 * c / ((a + b) * κ), ?_⟩
  have hab : ι a + ι b ≠ 0 := by rw [← ha, ← hb]; exact hs0
  rw [ha, hb] at hsum
  change Z = ι (12 * c / ((a + b) * κ))
  rw [map_div₀, map_mul, map_mul, map_add, map_ofNat, eq_div_iff (mul_ne_zero hab hκR0)]
  field_simp at hsum
  linear_combination hsum


theorem quad_coeff (a b c : ℂ) : (C a * X ^ 2 + C b * X + C c).coeff 2 = a ∧
    (C a * X ^ 2 + C b * X + C c).coeff 0 = c := by
  constructor <;> simp [coeff_X, coeff_C]

theorem q_eq (z0 : ℂ) : fpoly (C z0) (X : ℂ[X]) = C (16 * z0 ^ 2 + 56 * z0 + 49) * X ^ 2 +
    C (56 * z0 ^ 2 - 98 * z0 - 512) * X + C (49 * z0 ^ 2 - 512 * z0 + 896) := by
  simp only [fpoly, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

theorem const_root_poly (z0 : ℂ) (W : RatFunc ℂ) (h : fpoly (algebraMap ℂ (RatFunc ℂ) z0) W = 0) :
    IsConst W := by
  set q : ℂ[X] := fpoly (C z0) X
  have hq : aeval W q = 0 := by
    rw [← h]; simp only [q, ← coe_aeval_eq_eval, aeval_def]
    rw [show eval₂ (algebraMap ℂ (RatFunc ℂ)) W (fpoly (C z0) X) =
      (eval₂RingHom (algebraMap ℂ (RatFunc ℂ)) W) (fpoly (C z0) X) from rfl, map_fpoly]
    simp
  apply const_of_root q _ W hq
  intro h0
  have e2 : q.coeff 2 = 16 * z0 ^ 2 + 56 * z0 + 49 := by
    simp only [q, q_eq]; exact (quad_coeff _ _ _).1
  have e0 : q.coeff 0 = 49 * z0 ^ 2 - 512 * z0 + 896 := by
    simp only [q, q_eq]; exact (quad_coeff _ _ _).2
  rw [h0] at e2 e0; simp at e2 e0
  have : (4 * z0 + 7) ^ 2 = 0 := by linear_combination -e2
  have hz : z0 = -7 / 4 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this; linear_combination this / 4
  rw [hz] at e0; norm_num at e0

theorem nonrational :
    ¬ Nonempty (FractionRing (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span {fpoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (MvPolynomial.X 1)}) ≃ₐ[ℂ] RatFunc ℂ) := by
  rintro ⟨e⟩
  set I := Ideal.span {fpoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (MvPolynomial.X 1)}
  set Aq := MvPolynomial (Fin 2) ℂ ⧸ I
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] RatFunc ℂ :=
    (e.toAlgHom.comp (IsScalarTower.toAlgHom ℂ Aq (FractionRing Aq))).comp (Ideal.Quotient.mkₐ ℂ I)
  have hψf : fpoly (ψ (MvPolynomial.X 0)) (ψ (MvPolynomial.X 1)) = 0 := by
    have h := map_fpoly ψ.toRingHom (MvPolynomial.X 0) (MvPolynomial.X 1)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [← h]
    show e (algebraMap Aq (FractionRing Aq) (Ideal.Quotient.mk I _)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), map_zero, map_zero]
  by_cases hZ : IsConst (ψ (MvPolynomial.X 0))
  · obtain ⟨c0, hc0⟩ := hZ
    obtain ⟨c1, hc1⟩ := const_root_poly c0 _ (by rw [← hc0]; exact hψf)
    -- everything is constant
    have hall : ∀ p, ψ p = algebraMap ℂ (RatFunc ℂ) (MvPolynomial.eval ![c0, c1] p) := by
      intro p
      have : ψ = (Algebra.ofId ℂ (RatFunc ℂ)).comp (MvPolynomial.aeval ![c0, c1]) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i
        · simp [hc0]
        · simp [hc1]
      rw [this]; simp [MvPolynomial.aeval_eq_eval]
    apply X_not_const
    obtain ⟨x, hx⟩ := e.surjective RatFunc.X
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Aq) x
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, hpb⟩ := Ideal.Quotient.mk_surjective (b : Aq)
    have hb := IsLocalization.mk'_spec (FractionRing Aq) (Ideal.Quotient.mk I pa) b
    have hb2 := congrArg e hb
    rw [map_mul, hx] at hb2
    have ea : e (algebraMap Aq (FractionRing Aq) (Ideal.Quotient.mk I pa)) = ψ pa := rfl
    have eb : e (algebraMap Aq (FractionRing Aq) (b : Aq)) = ψ pb := by rw [← hpb]; rfl
    rw [ea, eb, hall, hall] at hb2
    have hu : IsUnit (algebraMap Aq (FractionRing Aq) (b : Aq)) := IsLocalization.map_units _ b
    have hu2 : (algebraMap ℂ (RatFunc ℂ) (MvPolynomial.eval ![c0, c1] pb)) ≠ 0 := by
      rw [← hall, ← eb]; exact (hu.map e).ne_zero
    refine ⟨MvPolynomial.eval ![c0, c1] pa / MvPolynomial.eval ![c0, c1] pb, ?_⟩
    rw [map_div₀, eq_div_iff hu2, hb2]
  · exact fermat_from_curve _ _ hψf hZ

end OMA.Aux421791

namespace OMA.Aux421791

theorem adj_bot (x y : ℂ) (h : x ∈ IntermediateField.adjoin ℚ ({y} : Set ℂ)) :
    x ∈ IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({y} : Set ℂ) := by
  have hle : IntermediateField.adjoin ℚ ({y} : Set ℂ) ≤
      (IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({y} : Set ℂ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self _ y
  exact hle h

theorem rat_mem (q : ℚ) (y : ℂ) :
    (q : ℂ) ∈ IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({y} : Set ℂ) := by
  apply adj_bot
  have := (IntermediateField.adjoin ℚ ({y} : Set ℂ)).algebraMap_mem q
  simpa using this

theorem rat_fibre {z w : ℂ} (hf : fpoly z w = 0) (hz : z = -7 / 4) : w = ((31073 / 2704 : ℚ) : ℂ) := by
  subst hz; unfold fpoly at hf; push_cast; linear_combination (-1 / 169 : ℂ) * hf

noncomputable abbrev Lq : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

theorem hyp_C (z w : ℂ) (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) (hf : fpoly z w = 0) :
    z ∈ IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({w} : Set ℂ) ∨
      w ∈ IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({z} : Set ℂ) := by
  by_cases hz7 : z = -7 / 4
  · right; rw [rat_fibre hf hz7]; exact rat_mem _ _
  by_cases hw7 : w = -7 / 4
  · left; rw [rat_fibre ((fpoly_symm w z).trans hf) hw7]; exact rat_mem _ _
  by_contra hcon
  simp only [not_or] at hcon
  classical
    have i1 : IsAlgClosure ℚ Lq := algebraicClosure.isAlgClosure ℚ ℂ
    have i2 : Algebra.IsAlgebraic ℚ Lq := algebraicClosure.isAlgebraic ℚ ℂ
    have : IsAlgClosed Lq := IsAlgClosure.isAlgClosed ℚ
  have hzL : z ∈ Lq := mem_algebraicClosure_iff.2 hz
  have hwL : w ∈ Lq := mem_algebraicClosure_iff.2 hw
  let z' : Lq := ⟨z, hzL⟩
  let w' : Lq := ⟨w, hwL⟩
  have hinj : Function.Injective (algebraMap Lq ℂ) := (algebraMap Lq ℂ).injective
  apply galois z' w'
  · apply hinj; rw [map_fpoly, map_zero]; exact hf
  · intro h; apply hz7; have := congrArg (algebraMap Lq ℂ) h
    rw [map_div₀, map_neg, map_ofNat, map_ofNat] at this; exact this
  · intro h; apply hcon.2; apply adj_bot
    have := (IntermediateField.mem_map _ (f := Lq.val)).2 ⟨w', h, rfl⟩
    erw [IntermediateField.adjoin_map, Set.image_singleton] at this; exact this
  · intro h; apply hcon.1; apply adj_bot
    have := (IntermediateField.mem_map _ (f := Lq.val)).2 ⟨z', h, rfl⟩
    erw [IntermediateField.adjoin_map, Set.image_singleton] at this; exact this

noncomputable instance nfBot : NumberField (⊥ : IntermediateField ℚ ℂ) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem disproof_core : ¬ (type_of% @OMA.S_mo_421791.main) := by
  intro H
  let f : MvPolynomial (Fin 2) (⊥ : IntermediateField ℚ ℂ) :=
    fpoly (MvPolynomial.X 0) (MvPolynomial.X 1)
  have hce : OMA.S_mo_421791.complexEquation ⊥ f =
      fpoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (MvPolynomial.X 1) := by
    unfold OMA.S_mo_421791.complexEquation
    rw [map_fpoly]
    simp
  have h := H ⊥ f (by rw [hce]; exact fC_irred) (by
    intro z w hz hw hev
    apply hyp_C z w hz hw
    rw [hce, map_fpoly] at hev
    simpa using hev)
  rw [hce] at h
  exact nonrational h

end OMA.Aux421791

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421791.main) := OMA.Aux421791.disproof_core

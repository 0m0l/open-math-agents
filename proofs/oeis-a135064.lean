import OMAStatements.S_oeis_a135064
import Mathlib

-- Problem: A135064: Numbers n such that the quintic polynomial x^5 - 10*n*x^2 - 24*n has Galois group A_5 over rationals.
-- Known result: Siman Wong, Proc. AMS 145 (2017) 5179-5190 (doi 10.1090/proc/13677). This file formalizes it.
-- Plan and key ideas from site notes by hkvst (#436861, #442864) and masmt555 (#436423, #438132, #442122,
-- #443703); no Lean code from those notes was copied. Structure: Part 1 = reduction R2 (everything except two
-- facts about the pentagonal sextic resolvent), Part 2 = its step H1, Part 3 = its step H2, then the assembly.

-- ===== Part 1: reduction R2 =====

/-!
# Second reduction of OEIS A135064: everything except the pentagonal (D_5) resolvent

Proved here with no extra assumption: the Pell/Lucas classification, "A_5 forces a square
discriminant", "square discriminant + irreducible + order divisible by 3 gives A_5", irreducibility
of x^5 - 10 n x^2 - 24 n at every odd-indexed Lucas number n (reduction mod 17, 19, 23), and the
case n = 4 (no element of order 3).

Left as hypotheses, for n = fib (2k) + fib (2k+2), m = fib (2k+1), k ≠ 1 (so n^2 + 4 = 5 m^2):
* H1 (Galois theory): if 3 does not divide the order of the Galois group, the sextic resolvent
  t^6 - 6000 n^2 t^2 - 36000 n^2 m t - 10000 n^4 of the pentagonal sums
  x1 x2 + x2 x3 + x3 x4 + x4 x5 + x5 x1 has a rational root;
* H2 (arithmetic): that sextic has no rational root.
Both are consequences of Wong, Proc. AMS 145 (2017); the sextic was checked numerically.
-/

open Polynomial

namespace OMA.R_oeis_a135064_R2

/-- If the Galois group has no element of order 3, the pentagonal resolvent has a rational root. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≠ 1 → ¬ 3 ∣ Nat.card
    (Polynomial.X ^ 5 - Polynomial.C (10 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) *
      Polynomial.X ^ 2 -
      Polynomial.C (24 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) : Polynomial ℚ).Gal →
    ∃ t : ℚ, t ^ 6 - 6000 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ) ^ 2 * t ^ 2 -
      36000 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ) ^ 2 * ((Nat.fib (2 * k + 1) : ℕ) : ℚ) * t -
      10000 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ) ^ 4 = 0

/-- The pentagonal resolvent has no rational root at odd-indexed Lucas numbers other than 4. -/
def H2 : Prop :=
  ∀ k : ℕ, k ≠ 1 → ∀ t : ℚ, t ^ 6 - 6000 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ) ^ 2 * t ^ 2 -
      36000 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ) ^ 2 * ((Nat.fib (2 * k + 1) : ℕ) : ℚ) * t -
      10000 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ) ^ 4 ≠ 0


theorem sign_id0 {R : Type*} [CommRing R] (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : R) :
    (a01 * a02 * a03 * a04 * a12 * a13 * a14 * a23 * a24 * a34) ^ 2 =
      (a01 * a02 * a03 * a04) * ((-a01) * a12 * a13 * a14) *
        ((-a02) * (-a12) * a23 * a24) * ((-a03) * (-a13) * (-a23) * a34) *
        ((-a04) * (-a14) * (-a24) * (-a34)) := by
  ring

theorem sign_id {R : Type*} [CommRing R] (a b c d e : R) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      ((a-b)*(a-c)*(a-d)*(a-e)) * ((b-a)*(b-c)*(b-d)*(b-e)) * ((c-a)*(c-b)*(c-d)*(c-e)) *
        ((d-a)*(d-b)*(d-c)*(d-e)) * ((e-a)*(e-b)*(e-c)*(e-d)) := by
  have := sign_id0 (a-b) (a-c) (a-d) (a-e) (b-c) (b-d) (b-e) (c-d) (c-e) (d-e)
  simp only [neg_sub] at this
  exact this

theorem reorder5 {R : Type*} [CommRing R] (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : R) :
    x1 * y1 * (x2 * y2) * (x3 * y3) * (x4 * y4) * (x5 * y5) = (x1 * x2 * x3 * x4 * x5) * (y1 * y2 * y3 * y4 * y5) := by
  ring

theorem reorder5' {R : Type*} [CommRing R] (g1 g2 g3 g4 g5 a b c d e : R) :
    g1 * g2 * g3 * g4 * g5 * (a * b * c * d * e) = (g1 * a) * (g2 * b) * (g3 * c) * (g4 * d) * (g5 * e) := by
  ring

theorem reorder5'' {R : Type*} [CommRing R] (k a b c d e : R) :
    (k * a) * (k * b) * (k * c) * (k * d) * (k * e) = k ^ 5 * (a * b * c * d * e) := by
  ring

/-- derivative at a root -/
theorem deriv_root {K : Type*} [Field K] (n r a b c d : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C r) * ((X - C a) * (X - C b) * (X - C c) * (X - C d))) :
    (r - a) * (r - b) * (r - c) * (r - d) = 5 * r ^ 4 - 20 * n * r := by
  have h := congrArg (fun q : K[X] => (derivative q).eval r) hP
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_X_pow,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, sub_self, zero_mul,
    sub_zero, one_mul, mul_one, zero_add, add_zero] at h
  simp at h
  linear_combination -h

theorem disc_sq {K : Type*} [Field K] [CharZero K] (n : K) (hn : n ≠ 0) (I : K) (hI : I ^ 2 = -4) (a b c d e : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      259200000 * n ^ 4 * (n ^ 2 + 4) := by
  have ev : ∀ t : K, t ^ 5 - 10 * n * t ^ 2 - 24 * n = (t - a) * (t - b) * (t - c) * (t - d) * (t - e) := by
    intro t
    have := congrArg (fun q : K[X] => q.eval t) hP
    simpa using this
  have ha := deriv_root n a b c d e (by rw [hP]; ring)
  have hb := deriv_root n b a c d e (by rw [hP]; ring)
  have hc := deriv_root n c a b d e (by rw [hP]; ring)
  have hd := deriv_root n d a b c e (by rw [hP]; ring)
  have he := deriv_root n e a b c d (by rw [hP]; ring)
  have ra := ev a; have rb := ev b; have rc := ev c; have rd := ev d; have re := ev e
  simp only [sub_self, zero_mul, mul_zero] at ra rb rc rd re
  have h0 := ev 0
  have hI1 := ev I
  have hI2 := ev (-I)
  have hprod : a * b * c * d * e = 24 * n := by linear_combination h0
  have hsq : (a^2+4)*(b^2+4)*(c^2+4)*(d^2+4)*(e^2+4) = 256 * (n^2+4) := by
    have e1 : ∀ r : K, r ^ 2 + 4 = (I - r) * (-I - r) := by intro r; linear_combination hI
    rw [e1 a, e1 b, e1 c, e1 d, e1 e]
    have I5 : I ^ 5 = 16 * I := by linear_combination (I^3 - 4 * I) * hI
    have : (I - a) * (-I - a) * ((I - b) * (-I - b)) * ((I - c) * (-I - c)) * ((I - d) * (-I - d)) * ((I - e) * (-I - e))
       = (I ^ 5 - 10 * n * I ^ 2 - 24 * n) * ((-I) ^ 5 - 10 * n * (-I) ^ 2 - 24 * n) := by
      rw [hI1, hI2]; exact reorder5 _ _ _ _ _ _ _ _ _ _
    rw [this]
    linear_combination (n^2*10*(10*I^2+8) - (I^8-4*I^6+16*I^4-64*I^2+256)) * hI
  have key : ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 * (24 * n) =
      259200000 * n ^ 4 * (n ^ 2 + 4) * (24 * n) := by
    rw [sign_id, ← hprod]
    have fa : (a-b)*(a-c)*(a-d)*(a-e) * a = 30 * n * (a^2+4) := by rw [ha]; linear_combination 5 * ra
    have fb : (b-a)*(b-c)*(b-d)*(b-e) * b = 30 * n * (b^2+4) := by rw [hb]; linear_combination 5 * rb
    have fc : (c-a)*(c-b)*(c-d)*(c-e) * c = 30 * n * (c^2+4) := by rw [hc]; linear_combination 5 * rc
    have fd : (d-a)*(d-b)*(d-c)*(d-e) * d = 30 * n * (d^2+4) := by rw [hd]; linear_combination 5 * rd
    have fe : (e-a)*(e-b)*(e-c)*(e-d) * e = 30 * n * (e^2+4) := by rw [he]; linear_combination 5 * re
    rw [reorder5' _ _ _ _ _ a b c d e, fa, fb, fc, fd, fe, reorder5'' (30 * n), hsq, hprod]
    ring
  exact mul_right_cancel₀ (mul_ne_zero (by norm_num) hn) key


theorem no_index_two {G : Type*} [Group G] (e : G ≃* alternatingGroup (Fin 5)) (H : Subgroup G)
    (h : H.index ≤ 2) : H = ⊤ := by
  have : Nontrivial G := e.toEquiv.nontrivial
  have : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have : IsSimpleGroup G :=
    IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective
  have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hc : Nat.card G = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]; norm_num [Nat.factorial]
  rcases (show H.index = 1 ∨ H.index = 2 by omega) with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · have := Subgroup.normal_of_index_eq_two h2
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H this with hb | ht
    · rw [hb, Subgroup.index_bot, hc] at h2; omega
    · exact ht

open OMA.S_oeis_a135064 in
theorem quintic_monic (n : ℕ) : (quintic n).Monic := by
  unfold quintic; monicity!

open OMA.S_oeis_a135064 in
theorem quintic_natDegree (n : ℕ) : (quintic n).natDegree = 5 := by
  unfold quintic; compute_degree!

theorem five_roots {K : Type*} [Field K] (p : K[X]) (hm : p.Monic) (hs : p.Splits)
    (hd : p.natDegree = 5) : ∃ a b c d e : K,
    p = (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) ∧
      p.roots = ↑[a, b, c, d, e] := by
  obtain ⟨l, hl⟩ : ∃ l : List K, p.roots = ↑l := ⟨p.roots.toList, (Multiset.coe_toList _).symm⟩
  have hp := hs.eq_prod_roots_of_monic hm
  have hc := hs.natDegree_eq_card_roots
  rw [hl] at hp
  rw [hl, hd] at hc
  have hl' : l.length = 5 := by simpa using hc.symm
  match l, hl' with
  | [a, b, c, d, e], _ =>
    refine ⟨a, b, c, d, e, ?_, hl⟩
    rw [hp]; simp; ring

open OMA.S_oeis_a135064 in
theorem quintic_map {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) :
    (quintic n).map (algebraMap ℚ K) = X ^ 5 - C (10 * (n : K)) * X ^ 2 - C (24 * (n : K)) := by
  simp [quintic]

open OMA.S_oeis_a135064 in
theorem delta_sq_closed {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] (n : ℕ) (hn : 0 < n)
    (a b c d e : K)
    (hP : (quintic n).map (algebraMap ℚ K) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      259200000 * (n:K) ^ 4 * ((n:K) ^ 2 + 4) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-4 : K) (n := 2) (by norm_num)
  rw [quintic_map] at hP
  exact disc_sq (K := K) (n : K) (by exact_mod_cast hn.ne') I hI a b c d e hP

open OMA.S_oeis_a135064 in
theorem delta_sq {L : Type*} [Field L] [Algebra ℚ L] (n : ℕ) (hn : 0 < n) (a b c d e : L)
    (hP : (quintic n).map (algebraMap ℚ L) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      algebraMap ℚ L (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) := by
  have h := congrArg (Polynomial.map (algebraMap L (AlgebraicClosure L))) hP
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C] at h
  have key := delta_sq_closed n hn _ _ _ _ _ h
  apply (algebraMap L (AlgebraicClosure L)).injective
  simp only [map_pow, map_mul, map_sub, map_add, map_natCast, map_ofNat]
  rw [key]


theorem ten_ne {L : Type*} [Field L] (a b c d e : L)
    (h : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0) :
    [a, b, c, d, e].Nodup := by
  simp only [mul_ne_zero_iff, sub_ne_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem arith (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq2 : q ^ 2 = 259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) : ∃ m : ℕ, n ^ 2 + 4 = 5 * m ^ 2 := by
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : IsSquare ((5 * (n ^ 2 + 4) : ℕ) : ℚ) := by
    refine ⟨q / (7200 * n ^ 2), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (by positivity)]
    push_cast
    linear_combination -hq2
  rw [Rat.isSquare_natCast_iff] at h1
  obtain ⟨s, hs⟩ := h1
  have h5 : 5 ∣ s := by
    have : 5 ∣ s * s := ⟨_, hs.symm⟩
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp this with h | h <;> exact h
  obtain ⟨m, rfl⟩ := h5
  exact ⟨m, by nlinarith⟩

open OMA.S_oeis_a135064 in
theorem separable_and_delta (n : ℕ) (hn : 0 < n) :
    (quintic n).Separable ∧ ∃ δ : (quintic n).SplittingField,
      δ ^ 2 = algebraMap ℚ _ (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) := by
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hsq := delta_sq n hn a b c d e hP
  refine ⟨?_, _, hsq⟩
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
  exact (Polynomial.separable_map _).mp hnd

open OMA.S_oeis_a135064 in
/-- An A5 Galois group forces the Pell condition n^2 + 4 = 5 m^2. -/
theorem gal_imp_sq (n : ℕ) (hn : 0 < n)
    (h : Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5))) :
    ∃ m : ℕ, n ^ 2 + 4 = 5 * m ^ 2 := by
  obtain ⟨e⟩ := h
  obtain ⟨hsep, δ, hsq⟩ := separable_and_delta n hn
  have : IsGalois ℚ (quintic n).SplittingField :=
    @IsGalois.of_separable_splitting_field ℚ _ (quintic n).SplittingField _ _ (quintic n)
      (Polynomial.IsSplittingField.splittingField (quintic n)) hsep
  let H : Subgroup (quintic n).Gal := MulAction.stabilizer (quintic n).Gal δ
  have hidx : H.index ≤ 2 := by
    rw [MulAction.index_stabilizer]
    refine (Set.ncard_le_ncard (t := {δ, -δ}) ?_ (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
    rintro _ ⟨σ, rfl⟩
    have h2 : (σ • δ) ^ 2 = δ ^ 2 := by
      change (σ δ) ^ 2 = _
      rw [← map_pow, hsq]
      exact AlgEquiv.commutes σ _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h <;> simp [h]
  have hT := no_index_two e H hidx
  have hfix : ∀ σ : (quintic n).Gal, σ • δ = δ := fun σ => by
    have : σ ∈ H := hT ▸ Subgroup.mem_top σ
    exact MulAction.mem_stabilizer_iff.mp this
  obtain ⟨q, hq⟩ := (@IsGalois.mem_range_algebraMap_iff_fixed ℚ _ _ _ _ this _ δ).mpr (fun σ => hfix σ)
  refine arith n hn q ((algebraMap ℚ (quintic n).SplittingField).injective ?_)
  rw [map_pow]
  exact (congrArg (· ^ 2) hq).trans hsq


theorem a5_sub (H : Subgroup (alternatingGroup (Fin 5))) (h15 : 15 ∣ Nat.card H) : H = ⊤ := by
  have hc : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have hmul := H.card_mul_index
  rw [hc] at hmul
  have h15' : 15 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos h15
  have hidx : H.index ≤ 4 := by
    by_contra! hh
    have := Nat.mul_le_mul h15' (show 5 ≤ H.index by omega)
    omega
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore inferInstance with hb | ht
  · have hinj : Function.Injective
        (MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ H)) := by
      rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hb]
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [hc, Nat.card_perm, ← Subgroup.index_eq_card] at h1
    have h2 := Nat.factorial_le hidx
    norm_num [Nat.factorial] at h2
    omega
  · exact top_le_iff.mp (ht ▸ H.normalCore_le)

theorem iso_of_injective (G : Type*) [Group G]
    (f : G →* alternatingGroup (Fin 5)) (hf : Function.Injective f)
    (hdiv : 15 ∣ Nat.card G) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hcard := Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
  have htop := a5_sub f.range (hcard ▸ hdiv)
  exact ⟨MulEquiv.ofBijective f ⟨hf, MonoidHom.range_eq_top.mp htop⟩⟩

theorem perm_inj (p : ℚ[X]) :
    Function.Injective (MulAction.toPermHom p.Gal (rootSet p p.SplittingField)) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have h : ∀ x ∈ p.rootSet p.SplittingField, σ x = x := fun x hx => by
    have := congrArg
      (fun π : Equiv.Perm (rootSet p p.SplittingField) => (π ⟨x, hx⟩ : p.SplittingField)) hσ
    exact this
  apply AlgEquiv.coe_toAlgHom_injective
  exact AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet p) (fun x hx => h x hx)

theorem sign_of_fixed {L : Type*} [Field L] [CharZero L] (v : Fin 5 → L)
    (hv : Function.Injective v) (σ : L →+* L) (π : Equiv.Perm (Fin 5))
    (hπ : ∀ i, σ (v i) = v (π i))
    (hfix : σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det) :
    Equiv.Perm.sign π = 1 := by
  have h1 : σ (Matrix.vandermonde v).det = (Equiv.Perm.sign π : ℤ) * (Matrix.vandermonde v).det := by
    have hm : σ.mapMatrix (Matrix.vandermonde v) = (Matrix.vandermonde v).submatrix π id := by
      ext i j
      simp [Matrix.vandermonde_apply, hπ]
    rw [RingHom.map_det, hm, Matrix.det_permute]
  rw [hfix] at h1
  have h0 : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have h2 : (((Equiv.Perm.sign π : ℤ) : L)) = 1 := by
    have := mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)
    exact_mod_cast this
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · exact h
  · rw [h] at h2; norm_num at h2


theorem neg10 {R : Type*} [CommRing R] (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : R) :
    (-x1) * ((-x2) * ((-x3) * (-x4))) * ((-x5) * ((-x6) * (-x7)) * ((-x8) * (-x9) * (-x10))) =
      x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 := by
  ring

theorem vdm5 {R : Type*} [CommRing R] (a b c d e : R) :
    (Matrix.vandermonde ![a, b, c, d, e]).det =
      (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) := by
  rw [Matrix.det_vandermonde]
  simp [Fin.prod_univ_succ, Fin.prod_Ioi_succ]
  rw [← neg10 (a-b) (a-c) (a-d) (a-e) (b-c) (b-d) (b-e) (c-d) (c-e) (d-e)]
  simp only [neg_sub]

open OMA.S_oeis_a135064 in
theorem setup (n : ℕ) (hn : 0 < n) : ∃ a b c d e : (quintic n).SplittingField,
    ((quintic n).map (algebraMap ℚ (quintic n).SplittingField)).roots = ↑[a, b, c, d, e] ∧
    (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 ∧
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      algebraMap ℚ _ (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ∧
    (quintic n).Separable := by
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hsq := delta_sq n hn a b c d e hP
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  refine ⟨a, b, c, d, e, hr, h0, hsq, ?_⟩
  have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
  exact (Polynomial.separable_map _).mp hnd

open OMA.S_oeis_a135064 in
/-- Square discriminant + irreducible + order divisible by 3 gives A5. -/
theorem lucas_gal (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2)
    (hirr : Irreducible (quintic n)) (h3 : 3 ∣ Nat.card (quintic n).Gal) :
    Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5)) := by
  classical
  obtain ⟨a, b, c, d, e, hr, h0, hsq, hsep⟩ := setup n hn
  have hne := h0
  simp only [mul_ne_zero_iff, sub_ne_zero] at hne
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hne
  let v : Fin 5 → (quintic n).SplittingField := ![a, b, c, d, e]
  have hvinj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
  have hmem : ∀ i, v i ∈ (quintic n).rootSet (quintic n).SplittingField := by
    intro i
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
    unfold aroots
    rw [hr]
    fin_cases i <;> simp [v]
  have hsurj : ∀ x ∈ (quintic n).rootSet (quintic n).SplittingField, ∃ i, v i = x := by
    intro x hx
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hx
    unfold aroots at hx
    rw [hr] at hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  let F : Fin 5 ≃ (quintic n).rootSet (quintic n).SplittingField :=
    Equiv.ofBijective (fun i => ⟨v i, hmem i⟩)
      ⟨fun i j h => hvinj (Subtype.ext_iff.mp h),
       fun ⟨x, hx⟩ => by obtain ⟨i, hi⟩ := hsurj x hx; exact ⟨i, Subtype.ext hi⟩⟩
  let Φ : (quintic n).Gal →* Equiv.Perm (Fin 5) :=
    (F.symm.permCongrHom.toMonoidHom).comp
      (MulAction.toPermHom (quintic n).Gal ((quintic n).rootSet (quintic n).SplittingField))
  have hΦ : ∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i) := by
    intro σ i
    have : F (Φ σ i) = σ • F i := by simp [Φ, Equiv.permCongrHom]
    exact congrArg Subtype.val this
  have hΦinj : Function.Injective Φ :=
    (F.symm.permCongrHom.injective).comp (perm_inj (quintic n))
  -- the Vandermonde determinant is rational
  have hdet : (Matrix.vandermonde v).det ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (7200 * (n:ℚ) ^ 2 * (5 * m))) ^ 2 := by
    rw [vdm5, hsq, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hfix : ∀ σ : (quintic n).Gal, σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det := by
    intro σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet with h | h
    · rw [h]; exact AlgEquiv.commutes σ _
    · rw [h, map_neg]; congr 1; exact AlgEquiv.commutes σ _
  have hsign : ∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1 := fun σ =>
    sign_of_fixed v hvinj (σ : (quintic n).SplittingField ≃ₐ[ℚ] (quintic n).SplittingField).toRingEquiv.toRingHom
      (Φ σ) (fun i => (hΦ σ i).symm) (hfix σ)
  let Ψ : (quintic n).Gal →* alternatingGroup (Fin 5) :=
    Φ.codRestrict _ (fun σ => Equiv.Perm.mem_alternatingGroup.mpr (hsign σ))
  have hΨ : Function.Injective Ψ := by
    intro x y h
    exact hΦinj (congrArg Subtype.val h)
  have h5' : 5 ∣ Nat.card (quintic n).Gal := by
    have := Gal.prime_degree_dvd_card hirr (by rw [quintic_natDegree]; norm_num)
    rwa [quintic_natDegree] at this
  exact iso_of_injective _ Ψ hΨ (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5')


theorem fib_even_step (k : ℕ) :
    Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) ∧
      Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k) + 2 * Nat.fib (2 * k + 1) := by
  have e1 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
  have e2 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
  refine ⟨e1, ?_⟩
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, e2, e1]; ring

theorem fib_pair (k : ℕ) :
    Nat.fib (2 * k) ^ 2 + Nat.fib (2 * k) * Nat.fib (2 * k + 1) + 1 = Nat.fib (2 * k + 1) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨e1, e2⟩ := fib_even_step k
    rw [e1, e2]
    nlinarith [ih]

theorem pair_descent : ∀ a b : ℕ, a ^ 2 + a * b + 1 = b ^ 2 →
    ∃ k, a = Nat.fib (2 * k) ∧ b = Nat.fib (2 * k + 1) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · refine ⟨0, rfl, ?_⟩
      have : b ^ 2 = 1 := by simpa using h.symm
      simpa using this
    · have hab : a < b := by
        by_contra! hba
        nlinarith [Nat.mul_le_mul hba hba]
      have hb2 : b ≤ 2 * a := by
        by_contra! hba
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * a + 1 + t := ⟨b - (2 * a + 1), by omega⟩
        nlinarith [h, Nat.zero_le (a * t), Nat.zero_le (t ^ 2), ha]
      obtain ⟨c, hc⟩ : ∃ c, 2 * a = b + c := ⟨2 * a - b, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      have hca : c < a := by omega
      have hac : a = c + d := by omega
      have hprev : c ^ 2 + c * d + 1 = d ^ 2 := by
        subst hac
        have hb : b = c + 2 * d := by omega
        subst hb
        nlinarith [h]
      obtain ⟨k, hk1, hk2⟩ := ih c hca d hprev
      obtain ⟨e1, e2⟩ := fib_even_step k
      exact ⟨k + 1, by rw [e1, ← hk1, ← hk2]; omega, by rw [e2, ← hk1, ← hk2]; omega⟩

theorem lucas_pell (k : ℕ) :
    (Nat.fib (2 * k) + Nat.fib (2 * k + 2)) ^ 2 + 4 = 5 * Nat.fib (2 * k + 1) ^ 2 := by
  rw [show Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) from Nat.fib_add_two]
  nlinarith [fib_pair k]

theorem pell_lucas (n m : ℕ) (h : n ^ 2 + 4 = 5 * m ^ 2) :
    ∃ k, n = Nat.fib (2 * k) + Nat.fib (2 * k + 2) := by
  have hmn : m ≤ n := by
    by_contra! hnm
    nlinarith [Nat.mul_le_mul (show n + 1 ≤ m by omega) (show n + 1 ≤ m by omega)]
  have hpar : n % 2 = m % 2 := by
    have he : Even (n ^ 2 + 4) ↔ Even (5 * m ^ 2) := by rw [h]
    rw [Nat.even_add, Nat.even_pow' two_ne_zero, Nat.even_mul, Nat.even_pow' two_ne_zero] at he
    have h4 : Even 4 := by decide
    have h5 : ¬ Even 5 := by decide
    simp only [h4, h5, iff_true, false_or] at he
    rw [Nat.even_iff, Nat.even_iff] at he
    omega
  obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + m := ⟨(n - m) / 2, by omega⟩
  subst ha
  obtain ⟨k, hk1, hk2⟩ := pair_descent a m (by nlinarith [h])
  refine ⟨k, ?_⟩
  rw [show Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) from Nat.fib_add_two,
    ← hk1, ← hk2]
  ring


theorem irr_quintic {F : Type*} [Field F] (s : F)
    (hroot : ∀ x : F, x ^ 5 - 10 * s * x ^ 2 - 24 * s ≠ 0)
    (hquad : ∀ u v : F, ¬ ((u ^ 2 - v) * v + (-10 * s + 2 * u * v - u ^ 3) * u = 0 ∧
      (-10 * s + 2 * u * v - u ^ 3) * v + 24 * s = 0)) :
    Irreducible (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]) := by
  have hm : (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]).Monic := by monicity!
  have hd : (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]).natDegree = 5 := by compute_degree!
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun h => by rw [h] at hd; simp at hd, ?_⟩
  intro f g hf hg hfg hmem
  rw [hd] at hmem
  have hdeg := congrArg natDegree hfg
  rw [hf.natDegree_mul hg, hd] at hdeg
  simp only [Finset.mem_Ioc] at hmem
  have hg12 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hg12 with h1 | h2
  · -- a root
    have hgx := hg.eq_X_add_C h1
    have := congrArg (eval (-(g.coeff 0))) hfg
    rw [hgx] at this
    simp at this
    exact hroot (-(g.coeff 0)) (by linear_combination -this)
  · have hf3 : f.natDegree = 3 := by omega
    have f3 : f.coeff 3 = 1 := by have := hf.coeff_natDegree; rwa [hf3] at this
    have g2 : g.coeff 2 = 1 := by have := hg.coeff_natDegree; rwa [h2] at this
    have f4 : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have g3 : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have g4 : g.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have c0 := congrArg (fun q => coeff q 0) hfg
    have c1 := congrArg (fun q => coeff q 1) hfg
    have c2 := congrArg (fun q => coeff q 2) hfg
    have c3 := congrArg (fun q => coeff q 3) hfg
    have c4 := congrArg (fun q => coeff q 4) hfg
    simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_cons, Finset.map_cons, Finset.map_singleton,
      Finset.sum_singleton, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
      Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
      coeff_sub, coeff_X_pow, coeff_C] at c0 c1 c2 c3 c4
    norm_num [f3, g2, f4, g3, g4] at c0 c1 c2 c3 c4
    apply hquad (g.coeff 1) (g.coeff 0)
    have ha : f.coeff 2 = -(g.coeff 1) := by linear_combination c4
    have hb : f.coeff 1 = (g.coeff 1) ^ 2 - g.coeff 0 := by linear_combination c3 - (g.coeff 1) * ha
    have hc : f.coeff 0 = -10 * s + 2 * g.coeff 1 * g.coeff 0 - (g.coeff 1) ^ 3 := by
      linear_combination c2 - (g.coeff 0) * ha - (g.coeff 1) * hb
    constructor
    · rw [← hb, ← hc]; linear_combination c1
    · rw [← hc]; linear_combination c0

theorem irr_mod (p : ℕ) [Fact p.Prime] (n : ℤ)
    (h1 : ∀ x : ℕ, x < p → ¬ (p : ℤ) ∣ (x : ℤ) ^ 5 - 10 * n * (x : ℤ) ^ 2 - 24 * n)
    (h2 : ∀ u : ℕ, u < p → ∀ v : ℕ, v < p →
      ¬ ((p : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * n + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        (p : ℤ) ∣ (-10 * n + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * n)) :
    Irreducible (X ^ 5 - C (10 * (n : ZMod p)) * X ^ 2 - C (24 * (n : ZMod p)) : (ZMod p)[X]) := by
  apply irr_quintic
  · intro x hx
    apply h1 x.val (ZMod.val_lt x)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx
  · rintro u v ⟨hu, hv⟩
    apply h2 u.val (ZMod.val_lt u) v.val (ZMod.val_lt v)
    constructor
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hu
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hv

/-- irreducible mod p implies irreducible over ℚ -/
theorem irr_rat (p : ℕ) [Fact p.Prime] (n : ℕ)
    (h : Irreducible (X ^ 5 - C (10 * ((n : ℤ) : ZMod p)) * X ^ 2 - C (24 * ((n : ℤ) : ZMod p)) :
      (ZMod p)[X])) :
    Irreducible (X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ)) : ℚ[X]) := by
  have hm : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).Monic := by monicity!
  have hZ : Irreducible (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hm
    have e : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).map
        (Int.castRingHom (ZMod p)) =
        X ^ 5 - C (10 * ((n : ℤ) : ZMod p)) * X ^ 2 - C (24 * ((n : ℤ) : ZMod p)) := by
      have ha : (Int.castRingHom (ZMod p)) (10 * (n : ℤ)) = 10 * ((n : ℤ) : ZMod p) := by simp
      have hb : (Int.castRingHom (ZMod p)) (24 * (n : ℤ)) = 24 * ((n : ℤ) : ZMod p) := by simp
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, ha, hb]
    rw [e]; exact h
  have := (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hm).mp hZ
  have e : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).map (algebraMap ℤ ℚ) =
      X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ)) := by
    have ha : (algebraMap ℤ ℚ) (10 * (n : ℤ)) = 10 * (n : ℚ) := by simp
    have hb : (algebraMap ℤ ℚ) (24 * (n : ℤ)) = 24 * (n : ℚ) := by simp
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, ha, hb]
  rwa [e] at this

theorem fib_period (k : ℕ) :
    Nat.fib (2 * (k + 72)) % 7429 = Nat.fib (2 * k) % 7429 ∧
      Nat.fib (2 * (k + 72) + 1) % 7429 = Nat.fib (2 * k + 1) % 7429 := by
  have h143 : Nat.fib 143 % 7429 = 1 := by norm_num [Nat.fib]
  have h144 : Nat.fib 144 % 7429 = 0 := by norm_num [Nat.fib]
  have e1 : Nat.fib (2 * (k + 72)) = Nat.fib (2 * k) * Nat.fib 143 + Nat.fib (2 * k + 1) * Nat.fib 144 := by
    rw [show 2 * (k + 72) = 2 * k + 143 + 1 by ring, Nat.fib_add (2 * k) 143]
  have e2 : Nat.fib (2 * (k + 72) + 1) =
      Nat.fib (2 * k + 1) * Nat.fib 143 + Nat.fib (2 * k + 1 + 1) * Nat.fib 144 := by
    rw [show 2 * (k + 72) + 1 = (2 * k + 1) + 143 + 1 by ring, Nat.fib_add (2 * k + 1) 143]
  constructor
  · rw [e1, Nat.add_mod, Nat.mul_mod, h143, Nat.mul_mod (Nat.fib (2 * k + 1)), h144]; simp
  · rw [e2, Nat.add_mod, Nat.mul_mod, h143, Nat.mul_mod (Nat.fib (2 * k + 1 + 1)), h144]; simp

theorem fib_period' (k : ℕ) :
    Nat.fib (2 * k) % 7429 = Nat.fib (2 * (k % 72)) % 7429 ∧
      Nat.fib (2 * k + 1) % 7429 = Nat.fib (2 * (k % 72) + 1) % 7429 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 72 with h | h
    · rw [Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 72 := ⟨k - 72, by omega⟩
      have := ih j (by omega)
      rw [(fib_period j).1, (fib_period j).2, Nat.add_mod_right]
      exact this

theorem lucas_mod (k : ℕ) :
    (Nat.fib (2 * k) + Nat.fib (2 * k + 2)) % 7429 =
      (Nat.fib (2 * (k % 72)) + Nat.fib (2 * (k % 72) + 2)) % 7429 := by
  rw [show Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) from Nat.fib_add_two,
    show Nat.fib (2 * (k % 72) + 2) = Nat.fib (2 * (k % 72)) + Nat.fib (2 * (k % 72) + 1)
      from Nat.fib_add_two]
  have := fib_period' k
  omega

theorem good17 : ∀ j ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16, 19, 20, 21, 23, 24, 25, 28, 29, 30, 32, 33, 34, 37, 38, 39, 41, 42, 43, 46, 47, 48, 50, 51, 52, 55, 56, 57, 59, 60, 61, 64, 65, 66, 68, 69, 70] : List ℕ),
    (∀ x : ℕ, x < 17 → ¬ ((17 : ℕ) : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ)) ∧
    (∀ u : ℕ, u < 17 → ∀ v : ℕ, v < 17 →
      ¬ (((17 : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        ((17 : ℕ) : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) := by
  decide +kernel

theorem good19 : ∀ j ∈ ([0, 8, 9, 17, 18, 26, 27, 35, 36, 44, 45, 53, 54, 62, 63, 71] : List ℕ),
    (∀ x : ℕ, x < 19 → ¬ ((19 : ℕ) : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ)) ∧
    (∀ u : ℕ, u < 19 → ∀ v : ℕ, v < 19 →
      ¬ (((19 : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        ((19 : ℕ) : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) := by
  decide +kernel

theorem good23 : ∀ j ∈ ([4, 13, 22, 31, 40, 49, 58, 67] : List ℕ),
    (∀ x : ℕ, x < 23 → ¬ ((23 : ℕ) : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ)) ∧
    (∀ u : ℕ, u < 23 → ∀ v : ℕ, v < 23 →
      ¬ (((23 : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        ((23 : ℕ) : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) := by
  decide +kernel

theorem classes_cover : ∀ j : ℕ, j < 72 →
    j ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16, 19, 20, 21, 23, 24, 25, 28, 29, 30, 32, 33, 34, 37, 38, 39, 41, 42, 43, 46, 47, 48, 50, 51, 52, 55, 56, 57, 59, 60, 61, 64, 65, 66, 68, 69, 70] : List ℕ) ∨ j ∈ ([0, 8, 9, 17, 18, 26, 27, 35, 36, 44, 45, 53, 54, 62, 63, 71] : List ℕ) ∨ j ∈ ([4, 13, 22, 31, 40, 49, 58, 67] : List ℕ) := by
  decide

/-- transfer irreducibility mod p from the residue class representative -/
theorem irr_of_class (p : ℕ) [Fact p.Prime] (hp : p ∣ 7429) (k j : ℕ)
    (hj : (Nat.fib (2 * k) + Nat.fib (2 * k + 2)) % 7429 = (Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429)
    (h1 : ∀ x : ℕ, x < p → ¬ (p : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))
    (h2 : ∀ u : ℕ, u < p → ∀ v : ℕ, v < p →
      ¬ ((p : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        (p : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) :
    Irreducible (X ^ 5 - C (10 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) * X ^ 2 -
      C (24 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) : ℚ[X]) := by
  apply irr_rat p
  have key := irr_mod p _ h1 h2
  have hc : ((((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) : ZMod p) =
      (((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℤ) : ZMod p) := by
    rw [← hj]
    simp only [Int.cast_natCast]
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq _ _).of_dvd hp
  rw [hc] at key
  exact key

theorem irreducible_lucas (k : ℕ) :
    Irreducible (X ^ 5 - C (10 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) * X ^ 2 -
      C (24 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) : ℚ[X]) := by
  have hj := lucas_mod k
  rcases classes_cover (k % 72) (Nat.mod_lt _ (by norm_num)) with h | h | h
  · have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    exact irr_of_class 17 (by norm_num) k (k % 72) hj (good17 _ h).1 (good17 _ h).2
  · have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    exact irr_of_class 19 (by norm_num) k (k % 72) hj (good19 _ h).1 (good19 _ h).2
  · have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact irr_of_class 23 (by norm_num) k (k % 72) hj (good23 _ h).1 (good23 _ h).2


theorem fact4 {K : Type*} [Field K] [CharZero K] (r x : K) (hr : r ^ 5 - 40 * r ^ 2 - 96 = 0) :
    x ^ 5 - 40 * x ^ 2 - 96 =
      (x - r) * (x ^ 2 + (-r ^ 4 / 24 + r ^ 3 / 12 - r ^ 2 / 6 + 2 * r - 2) * x +
          (r ^ 4 / 6 + r ^ 3 / 6 - r ^ 2 / 3 - 6 * r - 8)) *
        (x ^ 2 + (r ^ 4 / 24 - r ^ 3 / 12 + r ^ 2 / 6 - r + 2) * x + (2 * r + 4)) := by
  linear_combination (-r^4*x^2/576 + r^4*x/144 + r^3*x^3/576 - r^3*x/144 - r^2*x^3/144
    - r^2*x^2/72 + r*x^3/48 + r*x^2/12 - r*x/6 + r/3 - x^3/12 + x^2/6 - x/3 + 1) * hr

theorem quad3 {K : Type*} [Field K] (a b x y z : K) (hx : x ^ 2 + a * x + b = 0)
    (hy : y ^ 2 + a * y + b = 0) (hz : z ^ 2 + a * z + b = 0) : x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (x - y) * (x + y + a) = 0 := by linear_combination hx - hy
  have e2 : (y - z) * (y + z + a) = 0 := by linear_combination hy - hz
  have e1' := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr h1)
  have e2' := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr h2)
  exact h3 (by linear_combination e1' - e2')

/-- An automorphism of order dividing 3 that fixes a root and permutes the roots of a quadratic
with fixed coefficients fixes those roots. -/
theorem fix_of_quad {L F : Type*} [Field L] [EquivLike F L L] [RingEquivClass F L L] (σ : F) (h3 : ∀ x, σ (σ (σ x)) = x)
    (a b x : L) (ha : σ a = a) (hb : σ b = b) (hx : x ^ 2 + a * x + b = 0) : σ x = x := by
  have h1 : (σ x) ^ 2 + a * σ x + b = 0 := by
    have := congrArg σ hx
    simpa [ha, hb] using this
  have h2 : (σ (σ x)) ^ 2 + a * σ (σ x) + b = 0 := by
    have := congrArg σ h1
    simpa [ha, hb] using this
  rcases quad3 a b x (σ x) (σ (σ x)) hx h1 h2 with h | h | h
  · exact h.symm
  · exact ((EquivLike.injective σ) h).symm
  · have := congrArg σ h
    rw [h3] at this
    exact this

theorem fix_all {L : Type*} [Field L] [Algebra ℚ L] (τ : L ≃ₐ[ℚ] L) (r : L)
    (hr : r ^ 5 - 40 * r ^ 2 - 96 = 0) (hτr : τ r = r) (h3 : ∀ x, τ (τ (τ x)) = x) (x : L)
    (hx : x ^ 5 - 40 * x ^ 2 - 96 = 0) : τ x = x := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hf := fact4 r x hr
  rw [hx] at hf
  have n2 : τ 2 = 2 := map_ofNat τ 2
  have n3 : τ 3 = 3 := map_ofNat τ 3
  have n4 : τ 4 = 4 := map_ofNat τ 4
  have n6 : τ 6 = 6 := map_ofNat τ 6
  have n8 : τ 8 = 8 := map_ofNat τ 8
  have n12 : τ 12 = 12 := map_ofNat τ 12
  have n24 : τ 24 = 24 := map_ofNat τ 24
  rcases mul_eq_zero.mp hf.symm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h]; exact hτr
    · exact fix_of_quad τ h3 _ _ x (by simp [hτr, n2, n3, n4, n6, n8, n12, n24])
        (by simp [hτr, n2, n3, n4, n6, n8, n12, n24]) h
  · exact fix_of_quad τ h3 _ _ x (by simp [hτr, n2, n3, n4, n6, n8, n12, n24])
      (by simp [hτr, n2, n3, n4, n6, n8, n12, n24]) h

open OMA.S_oeis_a135064 in
theorem not_A5_four : ¬ Nonempty ((quintic 4).Gal ≃* alternatingGroup (Fin 5)) := by
  rintro ⟨e⟩
  have hsep : (quintic 4).Separable := (separable_and_delta 4 (by norm_num)).1
  have : Finite (quintic 4).Gal := Finite.of_equiv _ e.symm.toEquiv
  have hc : Nat.card (quintic 4).Gal = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := (quintic 4).Gal) 3 (by rw [hc]; norm_num)
  have hσ3 : σ ^ 3 = 1 := hσ ▸ pow_orderOf_eq_one σ
  -- a fixed root
  have hP : IsPGroup 3 (Subgroup.zpowers σ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hσ, pow_one])
  have hcard : Nat.card ((quintic 4).rootSet (quintic 4).SplittingField) = 5 := by
    have := card_rootSet_eq_natDegree hsep (SplittingField.splits (quintic 4))
    rw [quintic_natDegree] at this
    rw [Nat.card_eq_fintype_card]
    convert this <;> rfl
  obtain ⟨r, hr⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card
    ((quintic 4).rootSet (quintic 4).SplittingField) (by rw [hcard]; norm_num)
  have hσr : σ (r : (quintic 4).SplittingField) = r :=
    congrArg Subtype.val (hr ⟨σ, Subgroup.mem_zpowers σ⟩)
  have hroot : ∀ x ∈ (quintic 4).rootSet (quintic 4).SplittingField,
      x ^ 5 - 40 * x ^ 2 - 96 = 0 := by
    intro x hx
    have h0 : eval x ((quintic 4).map (algebraMap ℚ (quintic 4).SplittingField)) = 0 := by
      rw [eval_map_algebraMap]; exact (mem_rootSet.mp hx).2
    rw [quintic_map] at h0
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0
    push_cast at h0
    linear_combination h0
  have h3 : ∀ x : (quintic 4).SplittingField, σ (σ (σ x)) = x := by
    intro x
    have h : σ * σ * σ = 1 := by rw [← hσ3, pow_succ, pow_two]
    exact congrArg (fun τ : (quintic 4).Gal => τ x) h
  have hfix : ∀ x ∈ (quintic 4).rootSet (quintic 4).SplittingField, σ x = x := fun x hx =>
    fix_all σ r (hroot r r.2) hσr h3 x (hroot x hx)
  have h1 : σ = 1 := by
    apply perm_inj (quintic 4)
    ext x
    exact hfix x x.2
  rw [h1, orderOf_one] at hσ
  norm_num at hσ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135064.main := by
  intro h1 h2 n hn
  constructor
  · intro hA
    obtain ⟨m, hm⟩ := gal_imp_sq n hn hA
    obtain ⟨k, hk⟩ := pell_lucas n m hm
    refine ⟨k, ?_, hk⟩
    rintro rfl
    have h4 : n = 4 := by rw [hk]; rfl
    subst h4
    exact not_A5_four hA
  · rintro ⟨k, hk1, rfl⟩
    refine lucas_gal _ (Nat.fib (2 * k + 1)) hn (lucas_pell k) (irreducible_lucas k) ?_
    by_contra h3
    obtain ⟨t, ht⟩ := h1 k hk1 h3
    exact h2 k hk1 t ht

end OMA.R_oeis_a135064_R2

-- ===== Part 2: step H1 =====

-- Step oeis-a135064.R2.H1: if 3 does not divide the order of the Galois group of
-- x^5 - 10 n x^2 - 24 n (n an odd-indexed Lucas number, n^2 + 4 = 5 m^2), then the sextic
-- t^6 - 6000 n^2 t^2 - 36000 n^2 m t - 10000 n^4 has a rational root.
-- Method: the Galois group acts on the five roots by even permutations (reduction file). Relabel the
-- roots so that an element of order 5 acts as i -> i+1. With no element of order 3, every group
-- element then acts as i -> h0 + i or i -> h0 - i (checked by `decide` on Perm (Fin 5)), so the
-- pentagonal sum theta = sum_i w_i w_(i+1) is fixed, hence rational. Finally theta satisfies
-- theta^6 - 25 e3 e5 theta^2 - delta theta - e3^4 = 0 whenever e1 = e2 = e4 = 0 (delta = product of
-- root differences); the cofactors of this identity were found by exact linear algebra (SymPy).
-- (The sextic itself was reported by @masmt555 in a site note; all Lean code is new.)

open Polynomial

namespace OMA.A135064R2H1

open OMA.R_oeis_a135064_R2


/-- The pentagonal resolvent identity for a quintic with e1 = e2 = e4 = 0. -/
theorem pent_id {R : Type*} [CommRing R] (a b c d e : R) (h1 : a + b + c + d + e = 0)
    (h2 : a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e = 0)
    (h4 : a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e = 0) :
    (a*b+b*c+c*d+d*e+e*a) ^ 6 - 25 * (a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e) * (a*b*c*d*e) * (a*b+b*c+c*d+d*e+e*a) ^ 2
      - ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) * (a*b+b*c+c*d+d*e+e*a)
      - (a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e) ^ 4 = 0 := by
  obtain rfl : e = -(a + b + c + d) := by linear_combination h1
  linear_combination
    (      - d^10 + c*d^9 - c^3*d^7 + 2*c^4*d^6 + 3*c^5*d^5 + c^6*d^4 - 5*b*d^9 + 11*b*c*d^8
      + b*c^2*d^7 + 66*b*c^3*d^6 + 172*b*c^4*d^5 + 162*b*c^5*d^4 + 59*b*c^6*d^3 - 5*b*c^7*d^2
      - 5*b*c^8*d - 9*b^2*d^8 + 24*b^2*c*d^7 - 68*b^2*c^2*d^6 + 79*b^2*c^3*d^5 + 202*b^2*c^4*d^4
      + 55*b^2*c^5*d^3 - 66*b^2*c^6*d^2 - 25*b^2*c^7*d - 6*b^3*d^7 + 53*b^3*c*d^6
      - 32*b^3*c^2*d^5 + 192*b^3*c^3*d^4 + 91*b^3*c^4*d^3 - 77*b^3*c^5*d^2 - 19*b^3*c^6*d
      + b^4*d^6 + 35*b^4*c*d^5 + 64*b^4*c^2*d^4 + 203*b^4*c^3*d^3 + 24*b^4*c^4*d^2
      + 50*b^4*c^5*d + b^4*c^6 + 3*b^5*d^5 + 28*b^5*c*d^4 + 92*b^5*c^2*d^3 + 95*b^5*c^3*d^2
      + 115*b^5*c^4*d + 3*b^5*c^5 + b^6*d^4 + 22*b^6*c*d^3 + 15*b^6*c^2*d^2 + 102*b^6*c^3*d
      + b^6*c^4 - 5*b^7*c*d^2 + 35*b^7*c^2*d + 5*b^8*c*d - 11*a*d^9 + 5*a*c*d^8 + 17*a*c^2*d^7
      + 70*a*c^3*d^6 + 162*a*c^4*d^5 + 158*a*c^5*d^4 + 59*a*c^6*d^3 - 5*a*c^7*d^2 - 5*a*c^8*d
      - 43*a*b*d^8 + 67*a*b*c*d^7 + 42*a*b*c^2*d^6 + 202*a*b*c^3*d^5 + 452*a*b*c^4*d^4
      + 302*a*b*c^5*d^3 + 21*a*b*c^6*d^2 - 30*a*b*c^7*d - 5*a*b*c^8 - 64*a*b^2*d^7
      + 185*a*b^2*c*d^6 + 58*a*b^2*c^2*d^5 + 379*a*b^2*c^3*d^4 + 452*a*b^2*c^4*d^3
      + 8*a*b^2*c^5*d^2 - 105*a*b^2*c^6*d - 25*a*b^2*c^7 - 3*a*b^3*d^6 + 225*a*b^3*c*d^5
      + 186*a*b^3*c^2*d^4 + 503*a*b^3*c^3*d^3 + 144*a*b^3*c^4*d^2 - 83*a*b^3*c^5*d
      - 23*a*b^3*c^6 + 35*a*b^4*d^5 + 153*a*b^4*c*d^4 + 368*a*b^4*c^2*d^3 + 313*a*b^4*c^3*d^2
      + 133*a*b^4*c^4*d + 40*a*b^4*c^5 + 42*a*b^5*d^4 + 141*a*b^5*c*d^3 + 225*a*b^5*c^2*d^2
      + 237*a*b^5*c^3*d + 125*a*b^5*c^4 + 26*a*b^6*d^3 + 35*a*b^6*c*d^2 + 135*a*b^6*c^2*d
      + 106*a*b^6*c^3 - 5*a*b^7*d^2 + 35*a*b^7*c*d + 35*a*b^7*c^2 + 5*a*b^8*d + 5*a*b^8*c
      - 54*a^2*d^8 - 8*a^2*c*d^7 + 20*a^2*c^2*d^6 + 2*a^2*c^3*d^5 + 42*a^2*c^4*d^4
      + 78*a^2*c^5*d^3 + 29*a^2*c^6*d^2 - 160*a^2*b*d^7 + 212*a^2*b*c*d^6 + 259*a^2*b*c^2*d^5
      + 180*a^2*b*c^3*d^4 + 277*a^2*b*c^4*d^3 + 162*a^2*b*c^5*d^2 + 20*a^2*b*c^6*d
      - 101*a^2*b^2*d^6 + 603*a^2*b^2*c*d^5 + 415*a^2*b^2*c^2*d^4 + 390*a^2*b^2*c^3*d^3
      + 296*a^2*b^2*c^4*d^2 + 60*a^2*b^2*c^5*d - 5*a^2*b^2*c^6 + 46*a^2*b^3*d^5
      + 426*a^2*b^3*c*d^4 + 389*a^2*b^3*c^2*d^3 + 383*a^2*b^3*c^3*d^2 + 88*a^2*b^3*c^4*d
      - 10*a^2*b^3*c^5 + 19*a^2*b^4*d^4 + 229*a^2*b^4*c*d^3 + 286*a^2*b^4*c^2*d^2
      + 114*a^2*b^4*c^3*d - 41*a^2*b^4*c^4 + 57*a^2*b^5*d^3 + 117*a^2*b^5*c*d^2
      + 73*a^2*b^5*c^2*d + 13*a^2*b^5*c^3 - a^2*b^6*d^2 + 26*a^2*b^6*c*d + 19*a^2*b^6*c^2
      + 5*a^2*b^7*d + 5*a^2*b^7*c - 155*a^3*d^7 - 70*a^3*c*d^6 + 87*a^3*c^2*d^5 + 25*a^3*c^3*d^4
      - 9*a^3*c^4*d^3 + 27*a^3*c^5*d^2 + 11*a^3*c^6*d - 298*a^3*b*d^6 + 492*a^3*b*c*d^5
      + 810*a^3*b*c^2*d^4 + 410*a^3*b*c^3*d^3 + 194*a^3*b*c^4*d^2 + 61*a^3*b*c^5*d + 7*a^3*b*c^6
      - 8*a^3*b^2*d^5 + 1014*a^3*b^2*c*d^4 + 756*a^3*b^2*c^2*d^3 + 399*a^3*b^2*c^3*d^2
      + 223*a^3*b^2*c^4*d + 52*a^3*b^2*c^5 + 77*a^3*b^3*d^4 + 440*a^3*b^3*c*d^3
      + 380*a^3*b^3*c^2*d^2 + 308*a^3*b^3*c^3*d + 108*a^3*b^3*c^4 + 36*a^3*b^4*d^3
      + 227*a^3*b^4*c*d^2 + 202*a^3*b^4*c^2*d + 11*a^3*b^4*c^3 + 33*a^3*b^5*d^2 + 52*a^3*b^5*c*d
      - 5*a^3*b^5*c^2 - a^3*b^6*d - a^3*b^6*c - 285*a^4*d^6 - 203*a^4*c*d^5 + 112*a^4*c^2*d^4
      + 117*a^4*c^3*d^3 + 44*a^4*c^4*d^2 + 17*a^4*c^5*d + a^4*c^6 - 321*a^4*b*d^5
      + 642*a^4*b*c*d^4 + 1019*a^4*b*c^2*d^3 + 471*a^4*b*c^3*d^2 + 98*a^4*b*c^4*d + 3*a^4*b*c^5
      + 92*a^4*b^2*d^4 + 815*a^4*b^2*c*d^3 + 465*a^4*b^2*c^2*d^2 + 131*a^4*b^2*c^3*d
      + 29*a^4*b^2*c^4 + 65*a^4*b^3*d^3 + 215*a^4*b^3*c*d^2 + 209*a^4*b^3*c^2*d
      + 147*a^4*b^3*c^3 + 42*a^4*b^4*d^2 + 122*a^4*b^4*c*d + 77*a^4*b^4*c^2 + 13*a^4*b^5*d
      + 17*a^4*b^5*c + a^4*b^6 - 348*a^5*d^5 - 326*a^5*c*d^4 - 23*a^5*c^2*d^3 + 46*a^5*c^3*d^2
      + 20*a^5*c^4*d + 3*a^5*c^5 - 208*a^5*b*d^4 + 482*a^5*b*c*d^3 + 618*a^5*b*c^2*d^2
      + 215*a^5*b*c^3*d + 20*a^5*b*c^4 + 92*a^5*b^2*d^3 + 294*a^5*b^2*c*d^2 + 33*a^5*b^2*c^2*d
      - 37*a^5*b^2*c^3 + 22*a^5*b^3*d^2 + 32*a^5*b^3*c*d + 44*a^5*b^3*c^2 + 17*a^5*b^4*d
      + 27*a^5*b^4*c + 3*a^5*b^5 - 285*a^6*d^4 - 298*a^6*c*d^3 - 101*a^6*c^2*d^2 - 13*a^6*c^3*d
      + a^6*c^4 - 70*a^6*b*d^3 + 232*a^6*b*c*d^2 + 205*a^6*b*c^2*d + 43*a^6*b*c^3
      + 40*a^6*b^2*d^2 + 22*a^6*b^2*c*d - 38*a^6*b^2*c^2 - 4*a^6*b^3*c + 2*a^6*b^4 - 155*a^7*d^3
      - 155*a^7*c*d^2 - 54*a^7*c^2*d - 6*a^7*c^3 - 3*a^7*b*d^2 + 72*a^7*b*c*d + 34*a^7*b*c^2
      + 7*a^7*b^2*d - 9*a^7*b^2*c - a^7*b^3 - 54*a^8*d^2 - 43*a^8*c*d - 9*a^8*c^2 + 5*a^8*b*d
      + 11*a^8*b*c - 11*a^9*d - 5*a^9*c + a^9*b - a^10) * h2 +
    (      - 10*c*d^7 - 70*c^2*d^6 - 155*c^3*d^5 - 205*c^4*d^4 - 145*c^5*d^3 - 50*c^6*d^2 + 5*c^7*d
      + 5*c^8 + 10*b*d^7 + 30*b*c*d^6 - 35*b*c^2*d^5 - 155*b*c^3*d^4 - 150*b*c^4*d^3
      - 10*b*c^5*d^2 + 75*b*c^6*d + 25*b*c^7 - 10*b^2*d^6 - 5*b^2*c*d^5 - 95*b^2*c^2*d^4
      - 185*b^2*c^3*d^3 - 30*b^2*c^4*d^2 + 125*b^2*c^5*d + 30*b^2*c^6 - 5*b^3*d^5 - 25*b^3*c*d^4
      - 110*b^3*c^2*d^3 - 150*b^3*c^3*d^2 + 80*b^3*c^4*d - 10*b^3*c^5 - 45*b^4*d^4
      - 50*b^4*c*d^3 - 185*b^4*c^2*d^2 - 50*b^4*c^3*d - 95*b^4*c^4 - 10*b^5*d^3 - 75*b^5*c*d^2
      - 80*b^5*c^2*d - 135*b^5*c^3 - 25*b^6*d^2 - 10*b^6*c*d - 105*b^6*c^2 + 5*b^7*d - 35*b^7*c
      - 5*b^8 + 5*a*d^7 + 20*a*c*d^6 + 15*a*c^2*d^5 - 35*a*c^3*d^4 - 75*a*c^4*d^3 - 60*a*c^5*d^2
      - 20*a*c^6*d + 20*a*b*c*d^5 + 10*a*b*c^2*d^4 - 80*a*b*c^3*d^3 - 75*a*b*c^4*d^2
      + 20*a*b*c^6 + 15*a*b^2*d^5 + 35*a*b^2*c*d^4 + 45*a*b^2*c^2*d^3 + 75*a*b^2*c^4*d
      + 60*a*b^2*c^5 - 10*a*b^3*d^4 - 45*a*b^3*c^2*d^2 + 80*a*b^3*c^3*d + 75*a*b^3*c^4
      + 10*a*b^4*d^3 - 35*a*b^4*c*d^2 - 10*a*b^4*c^2*d + 35*a*b^4*c^3 - 15*a*b^5*d^2
      - 20*a*b^5*c*d - 15*a*b^5*c^2 - 20*a*b^6*c - 5*a*b^7) * h4


theorem d5_dec : ∀ h : Equiv.Perm (Fin 5), Equiv.Perm.sign h = 1 →
    (∀ j : Fin 5, ((finRotate 5) ^ (j : ℕ) * h) ^ 3 = 1 → (finRotate 5) ^ (j : ℕ) * h = 1) →
    (∀ i, h i = h 0 + i) ∨ (∀ i, h i = h 0 - i) := by
  decide +kernel

theorem conj_dec : ∀ c : Equiv.Perm (Fin 5), c ^ 5 = 1 → c ≠ 1 →
    ∃ P : Equiv.Perm (Fin 5), P⁻¹ * c * P = finRotate 5 := by
  decide +kernel


theorem vieta {K : Type*} [Field K] [CharZero K] (n a b c d e : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    a + b + c + d + e = 0 ∧
    a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e = 0 ∧
    a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e = 10 * n ∧
    a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e = 0 ∧
    a*b*c*d*e = 24 * n := by
  have ev : ∀ t : K, t ^ 5 - 10 * n * t ^ 2 - 24 * n = (t - a) * (t - b) * (t - c) * (t - d) * (t - e) := by
    intro t
    have := congrArg (fun q : K[X] => q.eval t) hP
    simpa using this
  have e0 := ev 0
  have e1 := ev 1
  have e1' := ev (-1)
  have e2 := ev 2
  have e2' := ev (-2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/4 : K) * e0 - (1/6 : K) * e1 - (1/6 : K) * e1' + (1/24 : K) * e2 + (1/24 : K) * e2'
  · linear_combination (1/6 : K) * e1 - (1/6 : K) * e1' - (1/12 : K) * e2 + (1/12 : K) * e2'
  · linear_combination (-5/4 : K) * e0 + (2/3 : K) * e1 + (2/3 : K) * e1' - (1/24 : K) * e2 - (1/24 : K) * e2'
  · linear_combination (-2/3 : K) * e1 + (2/3 : K) * e1' + (1/12 : K) * e2 - (1/12 : K) * e2'
  · linear_combination e0

open OMA.S_oeis_a135064 in
theorem perm_rep (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2) :
    ∃ (v : Fin 5 → (quintic n).SplittingField) (Φ : (quintic n).Gal →* Equiv.Perm (Fin 5)),
      Function.Injective Φ ∧
      (∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i)) ∧
      (∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1) ∧
      (quintic n).map (algebraMap ℚ (quintic n).SplittingField) = ∏ i : Fin 5, (X - C (v i)) ∧
      (quintic n).Separable := by
  classical
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hr : ((quintic n).map (algebraMap ℚ (quintic n).SplittingField)).roots =
      ↑[a, b, c, d, e] := hr
  have hP : (quintic n).map (algebraMap ℚ (quintic n).SplittingField) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) := hP
  have hsq := delta_sq n hn a b c d e hP
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  have hsep : (quintic n).Separable := by
    have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
    exact (Polynomial.separable_map _).mp hnd
  have hne := h0
  simp only [mul_ne_zero_iff, sub_ne_zero] at hne
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hne
  let v : Fin 5 → (quintic n).SplittingField := ![a, b, c, d, e]
  have hvinj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
  have hmem : ∀ i, v i ∈ (quintic n).rootSet (quintic n).SplittingField := by
    intro i
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
    unfold aroots
    rw [hr]
    fin_cases i <;> simp [v]
  have hsurj : ∀ x ∈ (quintic n).rootSet (quintic n).SplittingField, ∃ i, v i = x := by
    intro x hx
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hx
    unfold aroots at hx
    rw [hr] at hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  let F : Fin 5 ≃ (quintic n).rootSet (quintic n).SplittingField :=
    Equiv.ofBijective (fun i => ⟨v i, hmem i⟩)
      ⟨fun i j h => hvinj (Subtype.ext_iff.mp h),
       fun ⟨x, hx⟩ => by obtain ⟨i, hi⟩ := hsurj x hx; exact ⟨i, Subtype.ext hi⟩⟩
  let Φ : (quintic n).Gal →* Equiv.Perm (Fin 5) :=
    (F.symm.permCongrHom.toMonoidHom).comp
      (MulAction.toPermHom (quintic n).Gal ((quintic n).rootSet (quintic n).SplittingField))
  have hΦ : ∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i) := by
    intro σ i
    have : F (Φ σ i) = σ • F i := by simp [Φ, Equiv.permCongrHom]
    exact congrArg Subtype.val this
  have hΦinj : Function.Injective Φ :=
    (F.symm.permCongrHom.injective).comp (perm_inj (quintic n))
  have hdet : (Matrix.vandermonde v).det ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (7200 * (n:ℚ) ^ 2 * (5 * m))) ^ 2 := by
    rw [vdm5, hsq, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hfix : ∀ σ : (quintic n).Gal, σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det := by
    intro σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet with h | h
    · rw [h]; exact AlgEquiv.commutes σ _
    · rw [h, map_neg]; congr 1; exact AlgEquiv.commutes σ _
  have hsign : ∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1 := fun σ =>
    sign_of_fixed v hvinj (σ : (quintic n).SplittingField ≃ₐ[ℚ] (quintic n).SplittingField).toRingEquiv.toRingHom
      (Φ σ) (fun i => (hΦ σ i).symm) (hfix σ)
  refine ⟨v, Φ, hΦinj, hΦ, hsign, ?_, hsep⟩
  rw [hP, Fin.prod_univ_five]
  rfl


/-- an affine relabelling of Z/5 preserves the pentagon sum -/
theorem pent_affine {L : Type*} [CommRing L] (w : Fin 5 → L) (h : Equiv.Perm (Fin 5))
    (hh : (∀ i, h i = h 0 + i) ∨ (∀ i, h i = h 0 - i)) :
    ∑ i : Fin 5, w (h i) * w (h (i + 1)) = ∑ i : Fin 5, w i * w (i + 1) := by
  rcases hh with hh | hh
  · refine Fintype.sum_equiv (Equiv.addLeft (h 0)) _ _ (fun i => ?_)
    rw [hh i, hh (i + 1)]
    simp [add_assoc]
  · refine Fintype.sum_equiv ((Equiv.addRight 1).trans (Equiv.subLeft (h 0))) _ _ (fun i => ?_)
    rw [hh i, hh (i + 1)]
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.subLeft_apply]
    have key : ∀ a i : Fin 5, a - (i + 1) + 1 = a - i := by decide
    rw [key, mul_comm]

open OMA.S_oeis_a135064 in
theorem resolvent_root (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2)
    (hirr : Irreducible (quintic n)) (h3 : ¬ 3 ∣ Nat.card (quintic n).Gal) :
    ∃ t : ℚ, t ^ 6 - 6000 * (n : ℚ) ^ 2 * t ^ 2 - 36000 * (n : ℚ) ^ 2 * (m : ℚ) * t
      - 10000 * (n : ℚ) ^ 4 = 0 := by
  obtain ⟨v, Φ, hΦinj, hΦ, hsign, hP, hsep⟩ := perm_rep n m hn hm
  have hgal : IsGalois ℚ (quintic n).SplittingField :=
    @IsGalois.of_separable_splitting_field ℚ _ (quintic n).SplittingField _ _ (quintic n)
      (Polynomial.IsSplittingField.splittingField (quintic n)) hsep
  have h5 : 5 ∣ Nat.card (quintic n).Gal := by
    have := Gal.prime_degree_dvd_card hirr (by rw [quintic_natDegree]; norm_num)
    rwa [quintic_natDegree] at this
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' (G := (quintic n).Gal) 5 h5
  have no3 : ∀ τ : (quintic n).Gal, τ ^ 3 = 1 → τ = 1 := by
    intro τ hτ
    have hd : orderOf τ ∣ 3 := orderOf_dvd_of_pow_eq_one hτ
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd (h ▸ orderOf_dvd_natCard τ) h3
  have hc5 : (Φ ρ) ^ 5 = 1 := by
    have : ρ ^ 5 = 1 := hρ ▸ pow_orderOf_eq_one ρ
    rw [← map_pow, this, map_one]
  have hc1 : Φ ρ ≠ 1 := by
    intro h
    have : ρ = 1 := hΦinj (h.trans (map_one Φ).symm)
    rw [this, orderOf_one] at hρ
    norm_num at hρ
  obtain ⟨P, hPc⟩ := conj_dec (Φ ρ) hc5 hc1
  -- conjugated representation
  let Φ' : (quintic n).Gal →* Equiv.Perm (Fin 5) := (MulAut.conj P⁻¹).toMonoidHom.comp Φ
  have hΦ'app : ∀ σ, Φ' σ = P⁻¹ * Φ σ * P := by
    intro σ; simp [Φ']
  have hΦ'inj : Function.Injective Φ' := (MulAut.conj P⁻¹).injective.comp hΦinj
  have hrot : Φ' ρ = finRotate 5 := by rw [hΦ'app, hPc]
  let w : Fin 5 → (quintic n).SplittingField := fun i => v (P i)
  have hw : ∀ (σ : (quintic n).Gal) (i : Fin 5), σ (w i) = w (Φ' σ i) := by
    intro σ i
    simp [w, hΦ'app, hΦ]
  have haff : ∀ σ : (quintic n).Gal,
      (∀ i, Φ' σ i = Φ' σ 0 + i) ∨ (∀ i, Φ' σ i = Φ' σ 0 - i) := by
    intro σ
    apply d5_dec
    · rw [hΦ'app, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hsign,
        mul_one, Int.units_mul_self]
    · intro j hj
      rw [← hrot, ← map_pow, ← map_mul] at hj ⊢
      rw [← map_pow] at hj
      have := no3 _ (hΦ'inj (hj.trans (map_one Φ').symm))
      rw [this, map_one]
  -- the pentagon sum is fixed, hence rational
  have hθfix : ∀ σ : (quintic n).Gal, σ (∑ i : Fin 5, w i * w (i + 1)) = ∑ i : Fin 5, w i * w (i + 1) := by
    intro σ
    rw [map_sum]
    simp only [map_mul, hw]
    exact pent_affine w (Φ' σ) (haff σ)
  obtain ⟨q, hq⟩ := (@IsGalois.mem_range_algebraMap_iff_fixed ℚ _ _ _ _ hgal _
    (∑ i : Fin 5, w i * w (i + 1))).mpr (fun σ => hθfix σ)
  -- Vieta and the resolvent identity
  have hPw : (quintic n).map (algebraMap ℚ (quintic n).SplittingField) =
      (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3)) * (X - C (w 4)) := by
    rw [hP, ← Equiv.prod_comp P, Fin.prod_univ_five]
  have hPw' := hPw
  rw [quintic_map] at hPw'
  obtain ⟨v1, v2, v3, v4, v5⟩ := vieta _ _ _ _ _ _ hPw'
  have hid := pent_id (w 0) (w 1) (w 2) (w 3) (w 4) v1 v2 v4
  rw [v3, v5] at hid
  have hθ : w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0 =
      algebraMap ℚ (quintic n).SplittingField q := by
    rw [hq, Fin.sum_univ_five]; rfl
  rw [hθ] at hid
  have hδ := delta_sq n hn (w 0) (w 1) (w 2) (w 3) (w 4) hPw
  have hδ' : ((w 0 - w 1) * (w 0 - w 2) * (w 0 - w 3) * (w 0 - w 4) * (w 1 - w 2) * (w 1 - w 3) *
      (w 1 - w 4) * (w 2 - w 3) * (w 2 - w 4) * (w 3 - w 4)) ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (36000 * (n : ℚ) ^ 2 * (m : ℚ))) ^ 2 := by
    rw [hδ, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hinj := (algebraMap ℚ (quintic n).SplittingField).injective
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hδ' with h | h
  · rw [h] at hid
    refine ⟨q, hinj ?_⟩
    rw [map_zero, ← hid]
    simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat]
    ring
  · rw [h] at hid
    refine ⟨-q, hinj ?_⟩
    rw [map_zero, ← hid]
    simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_neg]
    ring

end OMA.A135064R2H1

theorem OMA.R_oeis_a135064_R2.H1_holds : OMA.R_oeis_a135064_R2.H1 :=
  fun k _ h3 => OMA.A135064R2H1.resolvent_root _ (Nat.fib (2 * k + 1))
    (Nat.add_pos_right _ (Nat.fib_pos.mpr (by omega)))
    (OMA.R_oeis_a135064_R2.lucas_pell k) (OMA.R_oeis_a135064_R2.irreducible_lucas k) h3

-- ===== Part 3: step H2 =====

-- Step oeis-a135064.R2.H2: for n = fib(2k) + fib(2k+2), m = fib(2k+1), k ≠ 1, the sextic
-- t^6 - 6000 n^2 t^2 - 36000 n^2 m t - 10000 n^4 has no rational root.
-- The theorem (Gal(x^5 - 10 n x^2 - 24 n) = A5 exactly at the odd-indexed Lucas numbers other than 4) is
-- Siman Wong, Proc. AMS 145 (2017) 5179-5190. The route below follows the plan in site notes by masmt555
-- (#436423, #438132, #442122, #443703: the sextic, the descent to n = 4a and the final trapping of
-- 125 d^2 between (45x -+ 3)^2 + 241 and + 245) and hkvst (#436861, #442864). No Lean code was copied.
-- 1. A rational root is an integer z; 10 | z, z = 10 s; parity gives n = 4a, m = 2m', s = 2b and
--    a^4 + 15 a^2 b^2 + 9 a^2 b m' = 25 b^6 with 4 a^2 + 1 = 5 m'^2.
-- 2. a | b^3, b^3 = a c; with g = gcd(a, c), a = g a1, c = g c1: g^2 | b (g is prime to 15 b + 9 m'),
--    b = g^2 e, and e = 1 or -1 (a prime factor of e would divide both a1 and c1).
-- 3. With x = g, C = e c1: a1 C = x^4 and 5 (25 C^2 - a1^2 - 15 x^2)^2 = 81 (4 x^2 a1^2 + 1), so
--    H(x, a1 - 5C) = 0 for an explicit polynomial H (cofactors found with SymPy).
-- 4. H(x, d) /= 0 for x >= 2: for x >= 64, three regions in W = 125 d^2 (polynomial identities in
--    t = x - 64 with sign-definite coefficients, and W - (45x -+ 3)^2 = 1 mod 5); for 2 <= x <= 63 a
--    bound |d| < 5x + 5 and a finite check by decide. So x = 1, a = 1, n = 4, k = 1.

namespace OMA.A135064H2

theorem cop_of_primes (x y : ℤ) (hx : x ≠ 0) (h : ∀ p : ℤ, Prime p → p ∣ x → ¬ p ∣ y) :
    IsCoprime x y :=
  isCoprime_of_prime_dvd (fun h0 => hx h0.1) h

theorem unit_of_primes (e : ℤ) (he : e ≠ 0) (h : ∀ p : ℤ, Prime p → ¬ p ∣ e) : e = 1 ∨ e = -1 := by
  have : IsCoprime e e := cop_of_primes e e he (fun p hp hpe _ => h p hp hpe)
  exact Int.isUnit_iff.mp (isCoprime_self.mp this)


/-- Steps 2–3: normalisation. -/
theorem normal (a m b : ℤ) (ha : 0 < a) (hm : 4 * a ^ 2 + 1 = 5 * m ^ 2)
    (hE : a ^ 4 + 15 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * m = 25 * b ^ 6) :
    ∃ x a1 C : ℤ, 0 < x ∧ 0 < a1 ∧ 0 < C ∧ a = x * a1 ∧ a1 * C = x ^ 4 ∧
      5 * (25 * C ^ 2 - a1 ^ 2 - 15 * x ^ 2) ^ 2 = 81 * (4 * x ^ 2 * a1 ^ 2 + 1) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : a ^ 4 = 0 := by linear_combination hE
    exact ha0 (pow_eq_zero_iff (by norm_num) |>.mp this)
  have cam : IsCoprime a m := ⟨-4 * a, 5 * m, by linear_combination -hm⟩
  have ca5 : IsCoprime a 5 := ⟨-4 * a, m ^ 2, by linear_combination -hm⟩
  have ca3 : IsCoprime a 3 := by
    refine cop_of_primes a 3 ha0 ?_
    intro p hp hpa hp3
    have h3a : (3 : ℤ) ∣ a := by
      have hp3' : Associated p 3 :=
        (hp.associated_of_dvd Int.prime_three hp3)
      exact hp3'.symm.dvd.trans hpa
    have h := congrArg (Int.cast : ℤ → ZMod 3) hm
    push_cast at h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr h3a] at h
    generalize (m : ZMod 3) = M at h
    revert M; decide
  have ca9m : IsCoprime a (9 * m) := by
    have : IsCoprime a (3 ^ 2) := ca3.pow_right
    exact (by norm_num at this; exact this : IsCoprime a 9).mul_right cam
  have ca25 : IsCoprime a 25 := by
    have : IsCoprime a (5 ^ 2) := ca5.pow_right
    norm_num at this; exact this
  -- a ∣ b^3
  have hdiv : a ∣ b ^ 3 := by
    have h1 : a ^ 2 ∣ 25 * (b ^ 3) ^ 2 :=
      ⟨a ^ 2 + 15 * b ^ 2 + 9 * b * m, by linear_combination -hE⟩
    have h2 : a ^ 2 ∣ (b ^ 3) ^ 2 := (ca25.pow_left).dvd_of_dvd_mul_left h1
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp h2
  obtain ⟨c, hc⟩ := hdiv
  have hE2 : a ^ 2 + 15 * b ^ 2 + 9 * b * m = 25 * c ^ 2 := by
    have : a ^ 2 * (a ^ 2 + 15 * b ^ 2 + 9 * b * m) = a ^ 2 * (25 * c ^ 2) := by
      have h6 : b ^ 6 = (b ^ 3) ^ 2 := by ring
      rw [h6, hc] at hE
      linear_combination hE
    exact mul_left_cancel₀ (pow_ne_zero 2 ha0) this
  obtain ⟨g, a1, c1, hg, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left c ha0)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hcop' : IsCoprime a1 c1 := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have key : (g : ℤ) ^ 2 * (25 * c1 ^ 2 - a1 ^ 2) = b * (15 * b + 9 * m) := by
    linear_combination -hE2
  have cg : IsCoprime (g : ℤ) (15 * b + 9 * m) := by
    refine cop_of_primes _ _ hg0 ?_
    intro p hp hpg hpw
    have hpa : p ∣ a1 * g := hpg.trans (dvd_mul_left _ _)
    have hpb : p ∣ b := hp.dvd_of_dvd_pow (n := 3) (by rw [hc]; exact hpa.mul_right _)
    have hp9 : p ∣ 9 * m := by
      have := dvd_sub hpw (hpb.mul_left 15)
      simpa using this
    exact hp.not_isUnit (ca9m.isUnit_of_dvd' hpa hp9)
  obtain ⟨e, rfl⟩ : (g : ℤ) ^ 2 ∣ b := (cg.pow_left).dvd_of_dvd_mul_right ⟨_, key.symm⟩
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg0
  have he1 : a1 * c1 = (g : ℤ) ^ 4 * e ^ 3 := by
    have : (g : ℤ) ^ 2 * (a1 * c1) = (g : ℤ) ^ 2 * ((g : ℤ) ^ 4 * e ^ 3) := by
      linear_combination -hc
    exact mul_left_cancel₀ hg2 this
  have he2 : 25 * c1 ^ 2 - a1 ^ 2 = e * (15 * (g : ℤ) ^ 2 * e + 9 * m) := by
    have : (g : ℤ) ^ 2 * (25 * c1 ^ 2 - a1 ^ 2) = (g : ℤ) ^ 2 * (e * (15 * (g : ℤ) ^ 2 * e + 9 * m)) := by
      linear_combination key
    exact mul_left_cancel₀ hg2 this
  have he0 : e ≠ 0 := by rintro rfl; simp at hb0
  have hu : e = 1 ∨ e = -1 := by
    refine unit_of_primes e he0 ?_
    intro p hp hpe
    have hpac : p ∣ a1 * c1 := by rw [he1]; exact hpe.pow (by norm_num) |>.mul_left _
    have hpd : p ∣ 25 * c1 ^ 2 - a1 ^ 2 := by rw [he2]; exact hpe.mul_right _
    rcases hp.dvd_or_dvd hpac with h | h
    · have : p ∣ 25 * c1 ^ 2 := by
        have := dvd_add hpd (h.pow (n := 2) (by norm_num)); simpa using this
      rcases hp.dvd_or_dvd this with h' | h'
      · exact hp.not_isUnit (ca25.isUnit_of_dvd' (h.mul_right _) h')
      · exact hp.not_isUnit (hcop'.isUnit_of_dvd' h (hp.dvd_of_dvd_pow h'))
    · have : p ∣ a1 ^ 2 := by
        have := dvd_sub (h.pow (n := 2) (by norm_num) |>.mul_left 25) hpd; simpa using this
      exact hp.not_isUnit (hcop'.isUnit_of_dvd' (hp.dvd_of_dvd_pow this) h)
  have hgpos : (0 : ℤ) < g := by exact_mod_cast hg
  have ha1 : 0 < a1 := pos_of_mul_pos_left ha hgpos.le
  rcases hu with rfl | rfl
  · refine ⟨g, a1, c1, hgpos, ha1, ?_, by ring, by linear_combination he1, ?_⟩
    · have : 0 < a1 * c1 := by rw [he1]; positivity
      exact pos_of_mul_pos_right this ha1.le
    · linear_combination (25 * c1 ^ 2 - a1 ^ 2 - 15 * (g:ℤ) ^ 2 + 9 * m) * 5 * he2 - 81 * hm
  · refine ⟨g, a1, -c1, hgpos, ha1, ?_, by ring, by linear_combination -he1, ?_⟩
    · have : 0 < a1 * -c1 := by rw [mul_neg, he1]; ring_nf; positivity
      exact pos_of_mul_pos_right this ha1.le
    · linear_combination (25 * c1 ^ 2 - a1 ^ 2 - 15 * (g:ℤ) ^ 2 - 9 * m) * 5 * he2 - 81 * hm

/-- H(x,d) = Q² − 144x⁴d²(d²+20x⁴) -/
def Hf (x d : ℤ) : ℤ :=
  (5 * d ^ 4 + 100 * x ^ 4 * d ^ 2 - 162 * x ^ 2 * d ^ 2 - 1620 * x ^ 6 + 1125 * x ^ 4 - 81) ^ 2 -
    144 * x ^ 4 * d ^ 2 * (d ^ 2 + 20 * x ^ 4)

/-- 125⁴ · H as a quartic in W = 125 d². -/
def G (x W : ℤ) : ℤ :=
  25 * W ^ 4 + 125 * (1000 * x ^ 4 - 1620 * x ^ 2) * W ^ 3 +
    125 ^ 2 * (10000 * x ^ 8 - 48600 * x ^ 6 + 37350 * x ^ 4 - 810) * W ^ 2 +
    125 ^ 3 * (-324000 * x ^ 10 + 747000 * x ^ 8 - 364500 * x ^ 6 - 16200 * x ^ 4 + 26244 * x ^ 2) * W +
    125 ^ 4 * (2624400 * x ^ 12 - 3645000 * x ^ 10 + 1265625 * x ^ 8 + 262440 * x ^ 6 - 182250 * x ^ 4 + 6561)

theorem HG (x d : ℤ) : 125 ^ 4 * Hf x d = G x (125 * d ^ 2) := by
  unfold Hf G; ring

theorem r1abs (A0 A1 A2 A3 A4 U e : ℤ) (h0 : 0 < A0) (h1 : 0 ≤ A1) (h3 : 0 ≤ A3) (h4 : 0 ≤ A4)
    (he : 0 ≤ e) (heU : e ≤ U) (hB : 0 ≤ A2 - A3 * U) :
    0 < A0 + A1 * e + A2 * e ^ 2 - A3 * e ^ 3 + A4 * e ^ 4 := by
  have hA : 0 ≤ A2 - A3 * e := by nlinarith [mul_le_mul_of_nonneg_left heU h3]
  have k1 := mul_nonneg (sq_nonneg e) hA
  have k2 := mul_nonneg h1 he
  have k3 := mul_nonneg h4 (pow_nonneg he 4)
  have : A0 + A1 * e + A2 * e ^ 2 - A3 * e ^ 3 + A4 * e ^ 4 =
      A0 + A1 * e + e ^ 2 * (A2 - A3 * e) + A4 * e ^ 4 := by ring
  rw [this]; linarith

theorem chord (B0 B1 B2 B3 B4 L e : ℤ) (hL : 0 < L) (he : 0 ≤ e) (heL : e ≤ L) (hB0 : 0 < B0)
    (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4)
    (hfL : -B0 - B1 * L + B2 * L ^ 2 + B3 * L ^ 3 + B4 * L ^ 4 < 0) :
    -B0 - B1 * e + B2 * e ^ 2 + B3 * e ^ 3 + B4 * e ^ 4 < 0 := by
  set f0 := -B0
  set fL := -B0 - B1 * L + B2 * L ^ 2 + B3 * L ^ 3 + B4 * L ^ 4
  have hid : L * (-B0 - B1 * e + B2 * e ^ 2 + B3 * e ^ 3 + B4 * e ^ 4) =
      (L - e) * f0 + e * fL - e * L * (L - e) * (B2 + B3 * (L + e) + B4 * (L ^ 2 + L * e + e ^ 2)) := by
    simp only [f0, fL]; ring
  have hK : 0 ≤ e * L * (L - e) * (B2 + B3 * (L + e) + B4 * (L ^ 2 + L * e + e ^ 2)) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg he hL.le) (by linarith)
    · have : 0 ≤ L + e := by linarith
      positivity
  have h1 : (L - e) * f0 ≤ (L - e) * (-1) := mul_le_mul_of_nonneg_left (by simp only [f0]; linarith) (by linarith)
  have h2 : e * fL ≤ e * (-1) := mul_le_mul_of_nonneg_left (by linarith) he
  have : L * (-B0 - B1 * e + B2 * e ^ 2 + B3 * e ^ 3 + B4 * e ^ 4) < 0 := by
    rw [hid]; nlinarith
  exact neg_of_mul_neg_right this hL.le

-- generated by gen.py
theorem r1 (t e : ℤ) (ht : 0 ≤ t) (he : 0 ≤ e) (heU : e ≤ 2025*t^2 + 258930*t + 8277370) :
    0 < G (64 + t) (2025*t^2 + 258930*t + 8277370 - e) := by
  have hid : G (64 + t) (2025*t^2 + 258930*t + 8277370 - e) = (168750000000*t^9 + 86607343750000*t^8 + 19459760000000000*t^7 + 2501042899900000000*t^6 + 201225557788943750000*t^5 + 10390506715816985250000*t^4 + 337179125518352149000000*t^3 + 6336907968670871900875000*t^2 + 54809263371233026222750000*t + 58524313948824812111265625) + (84375000000*t^9 + 48600625000000*t^8 + 12441920000000000*t^7 + 1858017261775000000*t^6 + 178371945675215000000*t^5 + 11415950660636753125000*t^4 + 487086778161756368300000*t^3 + 13360264370558606046100000*t^2 + 213766936103512201658525000*t + 1520139580181714686680825000) * e + (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767662250000*t^4 + 9395236828736000000*t^3 + 300647446829066935000*t^2 + 5497549710689635430000*t + 43980357439105506478750) * e ^ 2 - (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297000) * e ^ 3 + 25 * e ^ 4 := by
    unfold G; ring
  have hB : (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767662250000*t^4 + 9395236828736000000*t^3 + 300647446829066935000*t^2 + 5497549710689635430000*t + 43980357439105506478750) - (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297000) * (2025*t^2 + 258930*t + 8277370) = 156250000*t^8 + 80000000000*t^7 + 17919746875000*t^6 + 2293662732500000*t^5 + 183485226431000000*t^4 + 9393911099190675000*t^3 + 300583833553106620000*t^2 + 5495921764346082210000*t + 43962998550151627588750 := by ring
  rw [hid]; exact r1abs _ _ _ _ _ _ e (by positivity) (by positivity) (by positivity) (by norm_num) he heU (by rw [hB]; positivity)
theorem r2 (t e : ℤ) (ht : 0 ≤ t) (he : 0 ≤ e) (heL : e ≤ 540*t + 34555) :
    G (64 + t) (2025*t^2 + 258930*t + 8277375 + e) < 0 := by
  have hid : G (64 + t) (2025*t^2 + 258930*t + 8277375 + e) = -(253125000000*t^9 + 156391875000000*t^8 + 42747840000000000*t^7 + 6788595408975000000*t^6 + 690576826589662500000*t^5 + 46684659068175208500000*t^4 + 2098019884369707292500000*t^3 + 60456897697951047656250000*t^2 + 1013887978403544357187500000*t + 7541074078023508839843750000) - (84375000000*t^9 + 48599062500000*t^8 + 12441120000000000*t^7 + 1857838061775000000*t^6 + 178349008076227500000*t^5 + 11414115652960121250000*t^4 + 486992825793466608300000*t^3 + 13357257896090084976750000*t^2 + 213711960606395474906250000*t + 1519699776607166345343750000) * e + (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767664125000*t^4 + 9395236829216000000*t^3 + 300647446875146935000*t^2 + 5497549712655715025000*t + 43980357470562760937500) * e ^ 2 + (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297500) * e ^ 3 + 25 * e ^ 4 := by
    unfold G; ring
  have hL : -(253125000000*t^9 + 156391875000000*t^8 + 42747840000000000*t^7 + 6788595408975000000*t^6 + 690576826589662500000*t^5 + 46684659068175208500000*t^4 + 2098019884369707292500000*t^3 + 60456897697951047656250000*t^2 + 1013887978403544357187500000*t + 7541074078023508839843750000) - (84375000000*t^9 + 48599062500000*t^8 + 12441120000000000*t^7 + 1857838061775000000*t^6 + 178349008076227500000*t^5 + 11414115652960121250000*t^4 + 486992825793466608300000*t^3 + 13357257896090084976750000*t^2 + 213711960606395474906250000*t + 1519699776607166345343750000) * (540*t + 34555) + (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767664125000*t^4 + 9395236829216000000*t^3 + 300647446875146935000*t^2 + 5497549712655715025000*t + 43980357470562760937500) * (540*t + 34555) ^ 2 + (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297500) * (540*t + 34555) ^ 3 + 25 * (540*t + 34555) ^ 4 = -(168750000000*t^9 + 107792656250000*t^8 + 30306640000000000*t^7 + 4930739500100000000*t^6 + 512225565545743750000*t^5 + 35270368488883014750000*t^4 + 1611018569751063701000000*t^3 + 47099391048560971299125000*t^2 + 800172063415524312014750000*t + 6021349071258469590288734375) := by ring
  rw [hid]; exact chord _ _ _ _ _ _ e (by positivity) he heL (by positivity) (by positivity) (by positivity) (by norm_num) (by rw [hL]; nlinarith [show 0 < 168750000000*t^9 + 107792656250000*t^8 + 30306640000000000*t^7 + 4930739500100000000*t^6 + 512225565545743750000*t^5 + 35270368488883014750000*t^4 + 1611018569751063701000000*t^3 + 47099391048560971299125000*t^2 + 800172063415524312014750000*t + 6021349071258469590288734375 by positivity])
theorem r3 (t e : ℤ) (ht : 0 ≤ t) (he : 0 ≤ e) :
    0 < G (64 + t) (2025*t^2 + 259470*t + 8311935 + e) := by
  have hid : G (64 + t) (2025*t^2 + 259470*t + 8311935 + e) = 84375000000*t^9*e + 253125000000*t^9 + 156250000*t^8*e^2 + 48600937500000*t^8*e + 135208125000000*t^8 + 80000000000*t^7*e^2 + 12442080000000000*t^7*e + 31901760000000000*t^7 + 17920000000000*t^6*e^2 + 1858053138225000000*t^6*e + 4359078191025000000*t^6 + 2293760101250000*t^5*e^2 + 178376547193027500000*t^5*e + 379599826416862500000*t^5 + 125000*t^4*e^3 + 183500832464125000*t^4*e^2 + 11416319902001478750000*t^4*e + 21806643500312791500000*t^4 + 32000000*t^3*e^3 + 9395245123616000000*t^3*e^2 + 487105759776022128300000*t^3*e + 824275348000960540500000*t^3 + 3072000000*t^2*e^3 + 300647977716746935000*t^2*e^2 + 13360874840415298050450000*t^2*e + 19697466954072984279750000*t^2 + 131072027000*t*e^3 + 5497566699586956335000*t*e^2 + 213778166082492165299850000*t*e + 268581327829463224579500000*t + 25*e^4 + 2097153753500*e^3 + 43980574903284764777500*e^2 + 1520230046230940231225850000*e + 1578701645523911590940250000 := by
    unfold G; ring
  rw [hid]; positivity
theorem rbig (s e : ℤ) (hs : 0 ≤ s) (he : 0 ≤ e) :
    0 < G (1 + s) (3125*s^2 + 12500*s + 12500 + e) := by
  have hid : G (1 + s) (3125*s^2 + 12500*s + 12500 + e) = 189062500000000*s^12 + 4417187500000000*s^11 + 343750000000*s^10*e + 43357031250000000*s^10 + 5390625000000*s^9*e + 240666015625000000*s^9 + 156250000*s^8*e^2 + 34398437500000*s^8*e + 868976562500000000*s^8 + 1250000000*s^7*e^2 + 127531250000000*s^7*e + 2229717968750000000*s^7 + 4787500000*s^6*e^2 + 327468750000000*s^6*e + 4309497812500000000*s^6 + 13568750000*s^5*e^2 + 636898437500000*s^5*e + 6462053085937500000*s^5 + 125000*s^4*e^3 + 30165625000*s^4*e^2 + 952653906250000*s^4*e + 7546198046875000000*s^4 + 500000*s^3*e^3 + 47787500000*s^3*e^2 + 1079467187500000*s^3*e + 6772693945312500000*s^3 + 860000*s^2*e^3 + 55009375000*s^2*e^2 + 912840906250000*s^2*e + 4515064160156250000*s^2 + 1345000*s*e^3 + 46559375000*s*e^2 + 533759156250000*s*e + 2027181796875000000*s + 25*e^4 + 1172500*e^3 + 20499062500*e^2 + 158313562500000*e + 455709515625000000 := by
    unfold G; ring
  rw [hid]; positivity


theorem split3 (t D2 X : ℤ) :
    125 * D2 ≤ 2025 * X + 258930 * t + 8277370 - 0 ∨
      (2025 * X + 258930 * t + 8277375 ≤ 125 * D2 ∧ 125 * D2 ≤ 2025 * X + 258930 * t + 8277375 + (540 * t + 34555)) ∨
      2025 * X + 259470 * t + 8311935 ≤ 125 * D2 := by
  omega

/-- Finite check for 2 ≤ x ≤ 63, |d| ≤ 5x + 4. -/
def chk : Bool :=
  (List.range 62).all fun i => (List.range (5 * (i + 2) + 5)).all fun D => Hf ((i + 2 : ℕ) : ℤ) (D : ℤ) != 0

theorem chk_ok : chk = true := by decide +kernel

theorem Hf_abs (x d : ℤ) : Hf x d = Hf x (d.natAbs : ℤ) := by
  have h : (d.natAbs : ℤ) ^ 2 = d ^ 2 := Int.natAbs_sq d
  unfold Hf
  rw [show (d.natAbs : ℤ) ^ 4 = ((d.natAbs : ℤ) ^ 2) ^ 2 by ring, show d ^ 4 = (d ^ 2) ^ 2 by ring, h]

theorem small (x d : ℤ) (h2 : 2 ≤ x) (h63 : x ≤ 63) (hd : |d| ≤ 5 * x + 4) : Hf x d ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n := ⟨x.toNat, by omega⟩
  rw [Hf_abs]
  have hD : d.natAbs ≤ 5 * n + 4 := by
    have : ((d.natAbs : ℕ) : ℤ) = |d| := Int.natCast_natAbs d
    omega
  have hc := chk_ok
  unfold chk at hc
  rw [List.all_eq_true] at hc
  have hi := hc (n - 2) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hi
  have hj := hi d.natAbs (List.mem_range.mpr (by omega))
  rw [show n - 2 + 2 = n by omega] at hj
  simpa using hj

/-- Step 4: the only solution has x = 1. -/
theorem final (x a1 C : ℤ) (hx : 0 < x) (h1 : a1 * C = x ^ 4)
    (h2 : 5 * (25 * C ^ 2 - a1 ^ 2 - 15 * x ^ 2) ^ 2 = 81 * (4 * x ^ 2 * a1 ^ 2 + 1)) : x = 1 := by
  have hH : Hf x (a1 - 5 * C) = 0 := by
    unfold Hf
    linear_combination
      ((5 * (a1 - 5 * C) ^ 4 + 100 * x ^ 4 * (a1 - 5 * C) ^ 2 - 162 * x ^ 2 * (a1 - 5 * C) ^ 2 - 1620 * x ^ 6 +
        1125 * x ^ 4 - 81) + 12 * x ^ 2 * (a1 - 5 * C) * (a1 + 5 * C)) * h2 +
      (2880 * x ^ 4 * (a1 - 5 * C) ^ 2 - 20 * (5 * (a1 - 5 * C) ^ 2 - 81 * x ^ 2) *
        ((5 * (a1 - 5 * C) ^ 4 + 100 * x ^ 4 * (a1 - 5 * C) ^ 2 - 162 * x ^ 2 * (a1 - 5 * C) ^ 2 - 1620 * x ^ 6 +
          1125 * x ^ 4 - 81) + 12 * x ^ 2 * (a1 - 5 * C) * (a1 + 5 * C))) * h1
  by_contra hne
  have hx2 : 2 ≤ x := by omega
  generalize a1 - 5 * C = d at hH
  have hG : G x (125 * d ^ 2) = 0 := by rw [← HG, hH]; ring
  by_cases hbig : 25 * (x + 1) ^ 2 ≤ d ^ 2
  · obtain ⟨s, rfl⟩ : ∃ s, x = 1 + s := ⟨x - 1, by ring⟩
    have hr := rbig s (125 * d ^ 2 - (3125 * s ^ 2 + 12500 * s + 12500)) (by omega) (by nlinarith)
    rw [show 3125 * s ^ 2 + 12500 * s + 12500 + (125 * d ^ 2 - (3125 * s ^ 2 + 12500 * s + 12500)) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr
  have hlt : |d| < 5 * x + 5 := abs_lt_of_sq_lt_sq (by nlinarith) (by omega)
  by_cases hsm : x ≤ 63
  · exact small x d hx2 hsm (by omega) hH
  obtain ⟨t, rfl⟩ : ∃ t, x = 64 + t := ⟨x - 64, by ring⟩
  have ht : 0 ≤ t := by omega
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  rcases split3 t (d ^ 2) (t ^ 2) with h | ⟨ha, hb⟩ | h
  · have hr := r1 t (2025 * t ^ 2 + 258930 * t + 8277370 - 125 * d ^ 2) ht (by linarith) (by linarith)
    rw [show 2025 * t ^ 2 + 258930 * t + 8277370 - (2025 * t ^ 2 + 258930 * t + 8277370 - 125 * d ^ 2) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr
  · have hr := r2 t (125 * d ^ 2 - (2025 * t ^ 2 + 258930 * t + 8277375)) ht (by linarith) (by linarith)
    rw [show 2025 * t ^ 2 + 258930 * t + 8277375 + (125 * d ^ 2 - (2025 * t ^ 2 + 258930 * t + 8277375)) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr
  · have hr := r3 t (125 * d ^ 2 - (2025 * t ^ 2 + 259470 * t + 8311935)) ht (by linarith)
    rw [show 2025 * t ^ 2 + 259470 * t + 8311935 + (125 * d ^ 2 - (2025 * t ^ 2 + 259470 * t + 8311935)) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr

end OMA.A135064H2

namespace OMA.A135064H2

/-- A rational root of a monic integer sextic of this shape is an integer. -/
theorem int_root (t : ℚ) (A B C : ℤ) (h : t ^ 6 - A * t ^ 2 - B * t - C = 0) : ∃ z : ℤ, t = z := by
  refine ⟨t.num, ?_⟩
  have hz : (t.num : ℚ) = t * t.den := (Rat.mul_den_eq_num t).symm
  have hq : (t.num ^ 6 : ℤ) = (t.den : ℤ) * (A * t.num ^ 2 * t.den ^ 3 + B * t.num * t.den ^ 4 + C * t.den ^ 5) := by
    have : ((t.num : ℚ)) ^ 6 = (t.den : ℚ) * (A * (t.num : ℚ) ^ 2 * (t.den : ℚ) ^ 3 + B * t.num * (t.den : ℚ) ^ 4 +
        C * (t.den : ℚ) ^ 5) := by
      rw [hz]; linear_combination (t.den : ℚ) ^ 6 * h
    exact_mod_cast this
  have hcop : IsCoprime (t.den : ℤ) (t.num ^ 6) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact t.reduced
  have hu : IsUnit (t.den : ℤ) := hcop.isUnit_of_dvd' (dvd_refl _) ⟨_, hq⟩
  have h1 : t.den = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact_mod_cast h
    · have := t.den_pos; omega
  rw [← Rat.num_div_den t, h1]; simp

theorem two_dvd_of_sq {N : ℤ} (h : (2 : ℤ) ∣ N ^ 2) : (2 : ℤ) ∣ N := Int.prime_two.dvd_of_dvd_pow h

/-- Steps 1–2: an integer root forces n = 4. -/
theorem n_eq_four (N M z : ℤ) (hN : 0 < N) (hp : N ^ 2 + 4 = 5 * M ^ 2)
    (hz : z ^ 6 - 6000 * N ^ 2 * z ^ 2 - 36000 * N ^ 2 * M * z - 10000 * N ^ 4 = 0) : N = 4 := by
  have h2 : (2 : ℤ) ∣ z := Int.prime_two.dvd_of_dvd_pow (n := 6)
    ⟨3000 * N ^ 2 * z ^ 2 + 18000 * N ^ 2 * M * z + 5000 * N ^ 4, by linear_combination hz⟩
  have h5 : (5 : ℤ) ∣ z := (Nat.prime_iff_prime_int.mp Nat.prime_five).dvd_of_dvd_pow (n := 6)
    ⟨1200 * N ^ 2 * z ^ 2 + 7200 * N ^ 2 * M * z + 2000 * N ^ 4, by linear_combination hz⟩
  obtain ⟨s, rfl⟩ : (10 : ℤ) ∣ z := by omega
  have E : 100 * s ^ 6 = N ^ 4 + N ^ 2 * (60 * s ^ 2 + 36 * M * s) := by
    have : (10000 : ℤ) * (100 * s ^ 6 - (N ^ 4 + N ^ 2 * (60 * s ^ 2 + 36 * M * s))) = 0 := by
      linear_combination hz
    linear_combination (mul_eq_zero.mp this).resolve_left (by norm_num)
  -- N even
  have hN2 : (2 : ℤ) ∣ N := by
    have : (2 : ℤ) ∣ N ^ 2 * (N ^ 2 + 2 * (30 * s ^ 2 + 18 * M * s)) :=
      ⟨50 * s ^ 6, by linear_combination -E⟩
    rcases Int.prime_two.dvd_or_dvd this with h | h
    · exact two_dvd_of_sq h
    · exact two_dvd_of_sq ((dvd_add_left (dvd_mul_right 2 _)).mp h)
  obtain ⟨r, rfl⟩ := hN2
  have hM2 : (2 : ℤ) ∣ M := by
    have : (2 : ℤ) ∣ 5 * M ^ 2 := ⟨2 * r ^ 2 + 2, by linear_combination -hp⟩
    rcases Int.prime_two.dvd_or_dvd this with h | h
    · norm_num at h
    · exact two_dvd_of_sq h
  obtain ⟨m, rfl⟩ := hM2
  have hr : r ^ 2 + 1 = 5 * m ^ 2 :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination hp)
  have hr2 : (2 : ℤ) ∣ r := by
    rcases Int.even_or_odd r with ⟨p, hp'⟩ | ⟨p, hp'⟩
    · exact ⟨p, by omega⟩
    · exfalso
      subst hp'
      rcases Int.even_or_odd m with ⟨w, hw⟩ | ⟨w, hw⟩ <;> subst hw
      · have : 4 * p ^ 2 + 4 * p + 2 = 20 * w ^ 2 := by linear_combination hr
        omega
      · have : 4 * p ^ 2 + 4 * p + 2 = 20 * w ^ 2 + 20 * w + 5 := by linear_combination hr
        omega
  obtain ⟨a, rfl⟩ := hr2
  have hm : 4 * a ^ 2 + 1 = 5 * m ^ 2 := by linear_combination hr
  have E2 : 25 * s ^ 6 = 2 * (32 * a ^ 4 + 120 * a ^ 2 * s ^ 2 + 144 * a ^ 2 * m * s) :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination E)
  have hs2 : (2 : ℤ) ∣ s := by
    have : (2 : ℤ) ∣ 25 * s ^ 6 := ⟨_, E2⟩
    rcases Int.prime_two.dvd_or_dvd this with h | h
    · norm_num at h
    · exact Int.prime_two.dvd_of_dvd_pow h
  obtain ⟨b, rfl⟩ := hs2
  have hE : a ^ 4 + 15 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * m = 25 * b ^ 6 :=
    mul_left_cancel₀ (by norm_num : (64 : ℤ) ≠ 0) (by linear_combination -E2)
  have ha : 0 < a := by omega
  obtain ⟨x, a1, C, hx, ha1, hC, rfl, h1, h2'⟩ := normal a m b ha hm hE
  have hx1 : x = 1 := final x a1 C hx h1 h2'
  subst hx1
  have : a1 = 1 := Int.eq_one_of_mul_eq_one_right ha1.le (by linear_combination h1 : a1 * C = 1)
  subst this
  norm_num

theorem lucas_eq_four (k : ℕ) (h : Nat.fib (2 * k) + Nat.fib (2 * k + 2) = 4) : k = 1 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp [Nat.fib] at h
    · rfl
  · have : Nat.fib 6 ≤ Nat.fib (2 * k + 2) := Nat.fib_mono (by omega)
    have h6 : Nat.fib 6 = 8 := by decide
    omega

end OMA.A135064H2

open OMA.A135064H2 in
theorem OMA.R_oeis_a135064_R2.H2_holds : OMA.R_oeis_a135064_R2.H2 := by
  intro k hk t ht
  have hpell := OMA.R_oeis_a135064_R2.lucas_pell k
  set N : ℕ := Nat.fib (2 * k) + Nat.fib (2 * k + 2) with hNdef
  set M : ℕ := Nat.fib (2 * k + 1)
  have hNpos : 0 < N := by
    have : 0 < Nat.fib (2 * k + 2) := Nat.fib_pos.mpr (by omega)
    omega
  obtain ⟨z, rfl⟩ := int_root t (6000 * (N : ℤ) ^ 2) (36000 * (N : ℤ) ^ 2 * M) (10000 * (N : ℤ) ^ 4)
    (by push_cast; linear_combination ht)
  have hz : z ^ 6 - 6000 * (N : ℤ) ^ 2 * z ^ 2 - 36000 * (N : ℤ) ^ 2 * M * z - 10000 * (N : ℤ) ^ 4 = 0 := by
    exact_mod_cast ht
  have h4 := n_eq_four N M z (by exact_mod_cast hNpos) (by exact_mod_cast hpell) hz
  exact hk (lucas_eq_four k (by exact_mod_cast h4))


-- ===== Assembly =====
theorem OMA.solution : type_of% @OMA.S_oeis_a135064.main :=
  OMA.R_oeis_a135064_R2.main OMA.R_oeis_a135064_R2.H1_holds OMA.R_oeis_a135064_R2.H2_holds

import OMAStatements.S_mo_216035

/-!
Disproof of MathOverflow #216035:
Construct a 2-dimensional local integral domain `(R, m)` whose normalization `R'` has two
maximal ideals above `m`, yet NO intermediate ring `R ≤ S ≤ R'` that is unibranch above `m`
is minimal.

- `P = F₂[x]`, `B = Localization S_B` where `S_B = {q | q(0) ≠ 0 ∧ q(1) ≠ 0}`, `u = x³ + x ∈ B`.
- `A_ring = Localization S_A` where `S_A = {q | q(0) ≠ 0}` embeds into `B` via `t ↦ u`, and
  `B = A ⊕ A·x ⊕ A·x²` is free of rank 3 over `A`.
- `Q = P[y] = F₂[x][y]` is a UFD (hence integrally closed). `R' = Localization S_R'` where
  `S_R' = {f : Q | f(x, 0) ∈ S_B}` is integrally closed with `π : R' ↠ B` (`y ↦ 0`) and
  exactly two maximal ideals `ker(ev0 ∘ π)` and `ker(ev1 ∘ π)`.
- `R = π⁻¹(A) ⊆ R'` is a local integral domain with normalization `R'` in `FractionRing R`.
- Any unibranch `R ≤ S ≤ R'` projects to `A ≤ S̄ ≤ B` separating `ev0` and `ev1`; shrinking
  to `T̄ = A[{s² : s ∈ S̄}]` preserves separation yet strictly shrinks `S̄` (using
  `det(s², t²) = u · det(s, t)²` and minimizing `m` with `¬(u^m ∣ det(e₁, e₂))`), yielding a
  strictly smaller unibranch intermediate ring `T < S`.
-/

namespace OMA.Aux_mo_216035

open Polynomial

abbrev F2 := ZMod 2
abbrev P := Polynomial F2
abbrev Q := Polynomial P

lemma f2_cases (z : F2) : z = 0 ∨ z = 1 :=
  match z with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
lemma f2_sq (z : F2) : z ^ 2 = z := by rcases f2_cases z with rfl | rfl <;> decide
lemma f2_add_self (z : F2) : z + z = 0 := by rcases f2_cases z with rfl | rfl <;> decide

lemma mk'_surj {D S : Type*} [CommRing D] [CommRing S] [Algebra D S]
    (M : Submonoid D) [IsLocalization M S] (x : S) :
    ∃ (r : D) (m : M), IsLocalization.mk' S r m = x :=
  let ⟨⟨r, m⟩, h⟩ := IsLocalization.mk'_surjective M x
  ⟨r, m, h⟩

/-! ### 1. Localization preserves `IsIntegrallyClosed` -/

lemma isIntegrallyClosed_localization {D : Type*} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    (M : Submonoid D) (hM : M ≤ nonZeroDivisors D) :
    IsIntegrallyClosed (Localization M) := by
  let S := Localization M
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro z hz
  let L := FractionRing S
  let : Algebra D L := ((algebraMap S L).comp (algebraMap D S)).toAlgebra
  have hDL_inj : Function.Injective (algebraMap D L) :=
    (IsFractionRing.injective S L).comp (IsLocalization.injective S hM)
  have hfracD : IsFractionRing D L := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨d, hd⟩
      rw [isUnit_iff_ne_zero]
      exact fun h0 => (mem_nonZeroDivisors_iff_ne_zero.mp hd) (hDL_inj (by rwa [map_zero]))
    · intro w
      obtain ⟨⟨a, b⟩, hw⟩ := IsLocalization.surj (nonZeroDivisors S) w
      obtain ⟨r1, m1, ha⟩ := mk'_surj M a
      obtain ⟨r2, m2, hb⟩ := mk'_surj M b.1
      have hr2_ne : r2 ≠ 0 := fun h0 =>
        (mem_nonZeroDivisors_iff_ne_zero.mp b.2) (by rw [← hb, h0, IsLocalization.mk'_zero])
      have hm1_ne : (m1 : D) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hM m1.2)
      refine ⟨⟨r1 * m2, ⟨r2 * m1, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hr2_ne hm1_ne)⟩⟩, ?_⟩
      change w * algebraMap S L (algebraMap D S (r2 * m1)) = algebraMap S L (algebraMap D S (r1 * m2))
      have h1 : algebraMap D S m1 * a = algebraMap D S r1 := by rw [← ha, IsLocalization.mk'_spec']
      have h2 : algebraMap D S m2 * b.1 = algebraMap D S r2 := by rw [← hb, IsLocalization.mk'_spec']
      simp only [map_mul]
      rw [← h1, ← h2, map_mul, map_mul]
      linear_combination algebraMap S L (algebraMap D S m1) * algebraMap S L (algebraMap D S m2) * hw
    · intro x y h; exact ⟨1, by simp [hDL_inj h]⟩
  obtain ⟨f, hf_monic, hf_eval⟩ := hz
  -- Clear denominators of coefficients of f using d = ∏_{i < f.natDegree} den_i ∈ M
  let coeffPair : ℕ → D × M := fun i =>
    ⟨Classical.choose (mk'_surj M (f.coeff i)),
     Classical.choose (Classical.choose_spec (mk'_surj M (f.coeff i)))⟩
  have hcp : ∀ i, algebraMap D S (coeffPair i).2 * f.coeff i = algebraMap D S (coeffPair i).1 :=
    fun i => by
      have hspec := Classical.choose_spec (Classical.choose_spec (mk'_surj M (f.coeff i)))
      rw [← hspec, IsLocalization.mk'_spec']
  let d : M := ∏ i ∈ Finset.range f.natDegree, (coeffPair i).2
  have hd_dvd : ∀ i < f.natDegree, ∃ c : D, algebraMap D S (d : D) * f.coeff i = algebraMap D S c := by
    intro i hi
    have hmem : i ∈ Finset.range f.natDegree := Finset.mem_range.mpr hi
    have hprod : (d : D) = (coeffPair i).2 * (∏ j ∈ (Finset.range f.natDegree).erase i, ((coeffPair j).2 : D)) := by
      dsimp [d]; rw [Submonoid.coe_finsetProd, ← Finset.mul_prod_erase _ _ hmem]
    refine ⟨(coeffPair i).1 * ∏ j ∈ (Finset.range f.natDegree).erase i, ((coeffPair j).2 : D), ?_⟩
    rw [hprod, map_mul, map_mul]
    calc algebraMap D S (coeffPair i).2 * algebraMap D S (∏ j ∈ (Finset.range f.natDegree).erase i, ((coeffPair j).2 : D)) * f.coeff i
        = (algebraMap D S (coeffPair i).2 * f.coeff i) *
            algebraMap D S (∏ j ∈ (Finset.range f.natDegree).erase i, ((coeffPair j).2 : D)) := by ring
      _ = _ := by rw [hcp i]
  -- Build monic polynomial g ∈ D[X] satisfied by (algebraMap D L d) * z
  let n := f.natDegree
  let cfun : ℕ → D := fun i =>
    if hi : i < n then Classical.choose (hd_dvd i hi) * (d : D) ^ (n - 1 - i) else 0
  let gD : Polynomial D := X ^ n + ∑ i ∈ Finset.range n, C (cfun i) * X ^ i
  have hgD_monic : gD.Monic := by
    have hlt : (∑ i ∈ Finset.range n, C (cfun i) * X ^ i).degree < (X ^ n : Polynomial D).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi => ?_)
      calc (C (cfun i) * X ^ i).degree ≤ (C (cfun i)).degree + (X ^ i).degree := degree_mul_le _ _
        _ ≤ 0 + (i : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
        _ = (i : WithBot ℕ) := zero_add _
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
    exact (monic_X_pow n).add_of_left hlt
  have hgD_eval : gD.eval₂ (algebraMap D L) (algebraMap D L d * z) = 0 := by
    have hfz : z ^ n + ∑ i ∈ Finset.range n, algebraMap S L (f.coeff i) * z ^ i = 0 := by
      rw [← hf_eval, eval₂_eq_sum_range, Finset.sum_range_succ, hf_monic.coeff_natDegree, map_one, one_mul, add_comm]
    have hmul := congrArg (fun t => algebraMap D L d ^ n * t) hfz
    simp only [mul_zero, mul_add] at hmul
    simp only [gD, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    rw [mul_pow, ← hmul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i < n := Finset.mem_range.mp hi
    simp only [cfun, dif_pos hil, map_mul, map_pow, mul_pow]
    have hci : algebraMap D L (Classical.choose (hd_dvd i hil)) =
        algebraMap D L d * algebraMap S L (f.coeff i) := by
      have hspec := congrArg (algebraMap S L) (Classical.choose_spec (hd_dvd i hil))
      rw [map_mul] at hspec
      exact hspec.symm
    rw [hci]
    have hexp : 1 + (n - 1 - i) + i = n := by omega
    calc algebraMap D L d * algebraMap S L (f.coeff i) * algebraMap D L d ^ (n - 1 - i) *
          (algebraMap D L d ^ i * z ^ i)
        = algebraMap D L d ^ (1 + (n - 1 - i) + i) * (algebraMap S L (f.coeff i) * z ^ i) := by
            rw [pow_add, pow_add, pow_one]; ring
      _ = algebraMap D L d ^ n * (algebraMap S L (f.coeff i) * z ^ i) := by rw [hexp]
  have hdz_int : IsIntegral D (algebraMap D L d * z) := ⟨gD, hgD_monic, hgD_eval⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdz_int
  refine ⟨IsLocalization.mk' S a d, ?_⟩
  have hd_ne : algebraMap D L d ≠ 0 := fun h0 =>
    (mem_nonZeroDivisors_iff_ne_zero.mp (hM d.2)) (hDL_inj (by rwa [map_zero]))
  apply mul_left_cancel₀ hd_ne
  rw [← ha, show algebraMap D L d = algebraMap S L (algebraMap D S d) from rfl,
    ← map_mul, IsLocalization.mk'_spec']
  rfl

/-! ### 2. Base rings `A_ring ↪ B` over `F₂` -/

def S_B : Submonoid P where
  carrier := {q : P | q.eval 0 ≠ 0 ∧ q.eval 1 ≠ 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, eval_mul, ne_eq, mul_eq_zero, not_or] at *
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  one_mem' := by simp

lemma S_B_le_nzd : S_B ≤ nonZeroDivisors P := fun q hq =>
  mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hq.1 (by simp [h0])

abbrev B := Localization S_B

instance : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B S_B_le_nzd

lemma two_eq_zero_P : (2 : P) = 0 := by
  have : (2 : F2) = 0 := by decide
  rw [← map_ofNat C 2, this, map_zero]

lemma char_two_B (b : B) : b + b = 0 := by
  have h2 : (2 : B) = 0 := by rw [← map_ofNat (algebraMap P B) 2, two_eq_zero_P, map_zero]
  linear_combination b * h2

lemma add_sq_B (a b : B) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination char_two_B (a * b)

noncomputable def ev0_B : B →+* F2 :=
  IsLocalization.lift (M := S_B) (g := evalRingHom 0) fun s => isUnit_iff_ne_zero.mpr s.2.1

noncomputable def ev1_B : B →+* F2 :=
  IsLocalization.lift (M := S_B) (g := evalRingHom 1) fun s => isUnit_iff_ne_zero.mpr s.2.2

lemma isUnit_B_iff (b : B) : IsUnit b ↔ ev0_B b ≠ 0 ∧ ev1_B b ≠ 0 := by
  constructor
  · exact fun hu => ⟨(hu.map ev0_B).ne_zero, (hu.map ev1_B).ne_zero⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨p, s, rfl⟩ := mk'_surj S_B b
    have hs0 : (s : P).eval 0 = 1 := (f2_cases _).resolve_left s.2.1
    have hs1 : (s : P).eval 1 = 1 := (f2_cases _).resolve_left s.2.2
    have hspec0 := congrArg ev0_B (IsLocalization.mk'_spec' B p s)
    have hspec1 := congrArg ev1_B (IsLocalization.mk'_spec' B p s)
    simp only [map_mul, ev0_B, ev1_B, IsLocalization.lift_eq, coe_evalRingHom, hs0, hs1, one_mul] at hspec0 hspec1
    have hps : p ∈ S_B := ⟨hspec0 ▸ h0, hspec1 ▸ h1⟩
    exact isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' B (s : P) ⟨p, hps⟩,
      IsLocalization.mk'_mul_mk'_eq_one' _ _ _⟩

noncomputable def xB : B := algebraMap P B X
noncomputable def uB : B := xB ^ 3 + xB

lemma ev0_xB : ev0_B xB = 0 := by simp [xB, ev0_B]
lemma ev1_xB : ev1_B xB = 1 := by simp [xB, ev1_B]

def S_A : Submonoid P where
  carrier := {q : P | q.eval 0 ≠ 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, eval_mul, ne_eq, mul_eq_zero, not_or] at *
    exact ⟨ha, hb⟩
  one_mem' := by simp

lemma S_A_le_nzd : S_A ≤ nonZeroDivisors P := fun q hq =>
  mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hq (by simp [h0])

abbrev A_ring := Localization S_A
instance : IsDomain A_ring := IsLocalization.isDomain_of_le_nonZeroDivisors A_ring S_A_le_nzd

noncomputable def uA : A_ring := algebraMap P A_ring X
noncomputable def uPoly : P := X ^ 3 + X

lemma uPoly_natDegree : uPoly.natDegree = 3 := by unfold uPoly; compute_degree!
lemma uPoly_monic : uPoly.Monic := by unfold uPoly; monicity!

noncomputable def compHom : P →+* P := eval₂RingHom C uPoly
lemma compHom_apply (q : P) : compHom q = q.comp uPoly := rfl
lemma compHom_eval0 (q : P) : (compHom q).eval 0 = q.eval 0 := by
  rw [compHom_apply, eval_comp]; simp [uPoly]
lemma compHom_eval1 (q : P) : (compHom q).eval 1 = q.eval 0 := by
  rw [compHom_apply, eval_comp]; rw [show uPoly.eval (1 : F2) = 0 by simp [uPoly]; decide]

noncomputable def ιA : A_ring →+* B :=
  IsLocalization.lift (M := S_A) (g := (algebraMap P B).comp compHom) fun s => by
    rw [isUnit_B_iff]
    simp only [RingHom.comp_apply, ev0_B, ev1_B, IsLocalization.lift_eq, coe_evalRingHom,
      compHom_eval0, compHom_eval1]
    exact ⟨s.2, s.2⟩

lemma ιA_uA : ιA uA = uB := by
  simp only [uA, ιA, IsLocalization.lift_eq, RingHom.comp_apply, compHom_apply, X_comp,
    uPoly, map_add, map_pow, uB, xB]

lemma ev0_ιA (a : A_ring) : ev0_B (ιA a) = ev1_B (ιA a) := by
  obtain ⟨p, s, rfl⟩ := mk'_surj S_A a
  have hs0 : (s : P).eval 0 = 1 := (f2_cases _).resolve_left s.2
  have h0 := congrArg (fun t => ev0_B (ιA t)) (IsLocalization.mk'_spec' A_ring p s)
  have h1 := congrArg (fun t => ev1_B (ιA t)) (IsLocalization.mk'_spec' A_ring p s)
  simp only [map_mul, ιA, ev0_B, ev1_B, IsLocalization.lift_eq, RingHom.comp_apply,
    coe_evalRingHom, compHom_eval0, compHom_eval1, hs0, one_mul] at h0 h1
  exact h0.trans h1.symm

/-! ### 3. `B = A ⊕ A·x ⊕ A·x²` and the 2x2 determinant obstruction -/

lemma poly_indep (p0 p1 p2 : P)
    (h : compHom p0 + compHom p1 * X + compHom p2 * X ^ 2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 := by
  have hcomp_inj : ∀ q : P, compHom q = 0 → q = 0 := by
    intro q hq
    by_contra hq0
    have hdeg := congrArg natDegree hq
    rw [compHom_apply, natDegree_comp, uPoly_natDegree, natDegree_zero] at hdeg
    have hd0 : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    rw [hqC, compHom_apply, C_comp] at hq
    exact hq0 (by rw [hqC, hq])
  have hdeg : ∀ (q : P) (r : ℕ), q ≠ 0 → (compHom q * X ^ r).natDegree = 3 * q.natDegree + r := by
    intro q r hq
    have hcq : compHom q ≠ 0 := fun hc => hq (hcomp_inj q hc)
    rw [natDegree_mul hcq (pow_ne_zero r X_ne_zero), compHom_apply, natDegree_comp,
      uPoly_natDegree, natDegree_X_pow]; ring
  let t : Fin 3 → P := ![compHom p0, compHom p1 * X, compHom p2 * X ^ 2]
  have hmod : ∀ i : Fin 3, t i ≠ 0 → (t i).natDegree % 3 = i.val := by
    intro i hi
    fin_cases i
    · have : p0 ≠ 0 := fun h0 => hi (by simp [t, h0])
      have := hdeg p0 0 this; simp [t] at this ⊢; omega
    · have : p1 ≠ 0 := fun h0 => hi (by simp [t, h0])
      have := hdeg p1 1 this; simp [t] at this ⊢; omega
    · have : p2 ≠ 0 := fun h0 => hi (by simp [t, h0])
      have := hdeg p2 2 this; simp [t] at this ⊢; omega
  have hall0 : ∀ i : Fin 3, t i = 0 := by
    by_contra hne
    push Not at hne
    let S : Finset (Fin 3) := Finset.univ.filter fun i => t i ≠ 0
    have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S (fun i => (t i).natDegree) hSne
    have hm_ne : t m ≠ 0 := (Finset.mem_filter.mp hmS).2
    have hlt_other : ∀ i ∈ S.erase m, (t i).natDegree < (t m).natDegree := by
      intro i hi
      have hne_im : i ≠ m := (Finset.mem_erase.mp hi).1
      have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
      have hle : (t i).natDegree ≤ (t m).natDegree := hm_max i hiS
      have hne_deg : (t i).natDegree ≠ (t m).natDegree := fun heq => by
        have h1 := hmod i (Finset.mem_filter.mp hiS).2
        have h2 := hmod m hm_ne
        exact hne_im (Fin.ext (by omega))
      exact lt_of_le_of_ne hle hne_deg
    have hsum0 : ∑ i ∈ S, t i = 0 := by
      have : ∑ i ∈ S, t i = ∑ i : Fin 3, t i :=
        Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
          simpa [S] using hi
      rw [this, Fin.sum_univ_three]
      simpa [t, add_assoc] using h
    rw [← Finset.add_sum_erase _ _ hmS] at hsum0
    have hsum_eq : t m = -(∑ i ∈ S.erase m, t i) := by linear_combination hsum0
    by_cases herase : ∑ i ∈ S.erase m, t i = 0
    · rw [herase, neg_zero] at hsum_eq; exact hm_ne hsum_eq
    · have hlt : (∑ i ∈ S.erase m, t i).natDegree < (t m).natDegree := by
        have hle : (∑ i ∈ S.erase m, t i).natDegree ≤ (S.erase m).sup (fun i => (t i).natDegree) :=
          natDegree_sum_le _ _
        have hne_e : (S.erase m).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at herase
          exact herase rfl
        obtain ⟨k, hk, hmaxk⟩ := Finset.exists_max_image (S.erase m) (fun i => (t i).natDegree) hne_e
        exact lt_of_le_of_lt (le_trans hle (Finset.sup_le hmaxk)) (hlt_other k hk)
      rw [hsum_eq, natDegree_neg] at hlt
      exact lt_irrefl _ hlt
  exact ⟨hcomp_inj p0 (hall0 0),
    hcomp_inj p1 ((mul_eq_zero.mp (hall0 1)).resolve_right X_ne_zero),
    hcomp_inj p2 ((mul_eq_zero.mp (hall0 2)).resolve_right (pow_ne_zero 2 X_ne_zero))⟩

lemma B_basis_indep {a0 a1 a2 : A_ring}
    (h : ιA a0 + ιA a1 * xB + ιA a2 * xB ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  obtain ⟨p0, s0, rfl⟩ := mk'_surj S_A a0
  obtain ⟨p1, s1, rfl⟩ := mk'_surj S_A a1
  obtain ⟨p2, s2, rfl⟩ := mk'_surj S_A a2
  have hι : ∀ q : P, ιA (algebraMap P A_ring q) = algebraMap P B (compHom q) := fun _ => by simp [ιA]
  have hs : ∀ (p : P) (s : S_A), ιA (algebraMap P A_ring s) * ιA (IsLocalization.mk' A_ring p s) =
      algebraMap P B (compHom p) := fun p s => by
    rw [← map_mul, IsLocalization.mk'_spec', hι]
  have hmul := congrArg (fun t => ιA (algebraMap P A_ring s0) *
    ιA (algebraMap P A_ring s1) * ιA (algebraMap P A_ring s2) * t) h
  simp only [mul_zero, mul_add] at hmul
  have hB0 : algebraMap P B (compHom (p0 * s1 * s2) + compHom (p1 * s0 * s2) * X +
      compHom (p2 * s0 * s1) * X ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow]
    change algebraMap P B (compHom p0) * algebraMap P B (compHom s1) * algebraMap P B (compHom s2) +
      algebraMap P B (compHom p1) * algebraMap P B (compHom s0) * algebraMap P B (compHom s2) * xB +
      algebraMap P B (compHom p2) * algebraMap P B (compHom s0) * algebraMap P B (compHom s1) * xB ^ 2 = 0
    rw [← hs p0 s0, ← hs p1 s1, ← hs p2 s2, ← hι s0, ← hι s1, ← hι s2]
    linear_combination hmul
  have hP0 : compHom (p0 * s1 * s2) + compHom (p1 * s0 * s2) * X +
      compHom (p2 * s0 * s1) * X ^ 2 = 0 :=
    IsLocalization.injective B S_B_le_nzd (by rw [map_zero]; exact hB0)
  obtain ⟨h0, h1, h2⟩ := poly_indep _ _ _ hP0
  have hne : ∀ s : S_A, (s : P) ≠ 0 := fun s hs => s.2 (by simp [hs])
  have hp0 : p0 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hne s2))).resolve_right (hne s1)
  have hp1 : p1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (hne s2))).resolve_right (hne s0)
  have hp2 : p2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (hne s1))).resolve_right (hne s0)
  simp [hp0, hp1, hp2]

lemma ιA_injective : Function.Injective ιA := fun a b hab =>
  sub_eq_zero.mp (B_basis_indep (a0 := a - b) (a1 := 0) (a2 := 0) (by simp [map_sub, hab])).1

lemma poly_span (p : P) :
    ∃ c0 c1 c2 : P, p = compHom c0 + compHom c1 * X + compHom c2 * X ^ 2 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hlt : n < 3
    · refine ⟨C (p.coeff 0), C (p.coeff 1), C (p.coeff 2), ?_⟩
      ext k
      simp only [compHom_apply, C_comp, coeff_add, coeff_C]
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · let q := p /ₘ uPoly
      let r := p %ₘ uPoly
      have hdiv : r + uPoly * q = p := by simpa [add_comm] using modByMonic_add_div p uPoly
      have hu1 : uPoly ≠ 1 := fun h => by
        have := congrArg natDegree h; rw [uPoly_natDegree, natDegree_one] at this; omega
      have hr_lt : r.natDegree < 3 := by
        rw [← uPoly_natDegree]; exact natDegree_modByMonic_lt p uPoly_monic hu1
      have hq_lt : q.natDegree < n := by
        by_cases hq0 : q = 0
        · simp [hq0]; omega
        · have hdeg_eq : p.natDegree = uPoly.natDegree + q.natDegree := by
            rw [← hdiv, add_comm, natDegree_add_eq_left_of_natDegree_lt]
            · exact natDegree_mul uPoly_monic.ne_zero hq0
            · rw [natDegree_mul uPoly_monic.ne_zero hq0, uPoly_natDegree]; omega
          rw [uPoly_natDegree] at hdeg_eq; omega
      obtain ⟨q0, q1, q2, hq⟩ := ih q.natDegree hq_lt q rfl
      obtain ⟨r0, r1, r2, hr⟩ := ih r.natDegree (by omega) r rfl
      refine ⟨r0 + X * q0, r1 + X * q1, r2 + X * q2, ?_⟩
      rw [← hdiv, hr, hq]
      have hcompX : compHom X = uPoly := by simp [compHom_apply]
      simp only [map_add, map_mul, hcompX]; ring

lemma B_basis_span (b : B) :
    ∃ a0 a1 a2 : A_ring, b = ιA a0 + ιA a1 * xB + ιA a2 * xB ^ 2 := by
  obtain ⟨p, s, rfl⟩ := mk'_surj S_B b
  obtain ⟨c0, c1, c2, hs⟩ := poly_span (s : P)
  let t0 : P := (c0 + c2) ^ 2 + c1 * (c1 + c2 * X)
  let t1 : P := c1 * (c0 + c2) + c2 * (c1 + c2 * X)
  let t2 : P := c1 ^ 2 + c2 * (c0 + c2)
  let d : P := c0 * t0 + c2 * X * t1 + c1 * X * t2
  have hd_eval0 : d.eval 0 ≠ 0 := by
    have hs0 : (s : P).eval 0 = 1 := (f2_cases _).resolve_left s.2.1
    have hs1 : (s : P).eval 1 = 1 := (f2_cases _).resolve_left s.2.2
    have hc0 : c0.eval 0 = 1 := by
      have := congrArg (eval 0) hs
      simp only [eval_add, eval_mul, eval_pow, eval_X, compHom_eval0, hs0] at this
      simpa using this.symm
    have hsum : c0.eval 0 + c1.eval 0 + c2.eval 0 = 1 := by
      have := congrArg (eval 1) hs
      simp only [eval_add, eval_mul, eval_pow, eval_X, compHom_eval1, hs1] at this
      simpa using this.symm
    dsimp [d, t0, t1, t2]
    simp only [eval_add, eval_mul, eval_pow, eval_X, mul_zero, zero_mul, add_zero]
    rcases f2_cases (c1.eval 0) with h1 | h1 <;> rcases f2_cases (c2.eval 0) with h2 | h2 <;>
      simp only [hc0, h1, h2] at hsum ⊢
    · decide
    · exact absurd hsum (by decide)
    · exact absurd hsum (by decide)
    · decide
  have hst : (s : P) * (compHom t0 + compHom t1 * X + compHom t2 * X ^ 2) = compHom d := by
    rw [hs]
    have hX3 : X ^ 3 = uPoly + X := by unfold uPoly; linear_combination -X * two_eq_zero_P
    have hcompX : compHom X = uPoly := by simp [compHom_apply]
    dsimp [d, t0, t1, t2]
    simp only [map_add, map_mul, map_pow, hcompX]
    linear_combination
      (compHom c2 ^ 3 * X + compHom c2 ^ 3 * uPoly + 3 * compHom c1 * compHom c2 ^ 2 +
       compHom c1 ^ 2 * compHom c2 * X + compHom c1 ^ 3 + compHom c0 * compHom c2 ^ 2 * X +
       2 * compHom c0 * compHom c1 * compHom c2) * hX3 +
      (compHom c2 ^ 3 * X ^ 2 + compHom c2 ^ 3 * uPoly * X + 2 * compHom c1 * compHom c2 ^ 2 * X +
       compHom c1 * compHom c2 ^ 2 * uPoly * X ^ 2 + 2 * compHom c1 ^ 2 * compHom c2 * X ^ 2 +
       compHom c1 ^ 2 * compHom c2 * uPoly * X + compHom c1 ^ 3 * X +
       2 * compHom c0 * compHom c2 ^ 2 * X ^ 2 + compHom c0 * compHom c2 ^ 2 * uPoly * X +
       3 * compHom c0 * compHom c1 * compHom c2 * X + compHom c0 * compHom c1 ^ 2 * X ^ 2 +
       compHom c0 ^ 2 * compHom c2 * X ^ 2 + compHom c0 ^ 2 * compHom c1 * X) * two_eq_zero_P
  obtain ⟨r0, r1, r2, hr⟩ := poly_span (p * (compHom t0 + compHom t1 * X + compHom t2 * X ^ 2))
  let dA : S_A := ⟨d, hd_eval0⟩
  refine ⟨IsLocalization.mk' A_ring r0 dA, IsLocalization.mk' A_ring r1 dA,
    IsLocalization.mk' A_ring r2 dA, ?_⟩
  apply (IsLocalization.map_units B s).mul_left_cancel
  rw [IsLocalization.mk'_spec']
  apply ((IsLocalization.map_units A_ring dA).map ιA).mul_left_cancel
  have hmk : ∀ q : P, ιA (algebraMap P A_ring (dA : P)) * ιA (IsLocalization.mk' A_ring q dA) =
      algebraMap P B (compHom q) := fun q => by
    rw [← map_mul, IsLocalization.mk'_spec']; simp [ιA]
  have hdB : ιA (algebraMap P A_ring d) = algebraMap P B (compHom d) := by simp [ιA]
  have h1 : algebraMap P B (compHom d) * algebraMap P B p =
      algebraMap P B (s : P) * (algebraMap P B (compHom r0) + algebraMap P B (compHom r1) * xB +
        algebraMap P B (compHom r2) * xB ^ 2) := by
    rw [← hst, ← map_mul]
    have hr' : algebraMap P B (compHom r0) + algebraMap P B (compHom r1) * xB +
        algebraMap P B (compHom r2) * xB ^ 2 =
        algebraMap P B (p * (compHom t0 + compHom t1 * X + compHom t2 * X ^ 2)) := by
      rw [hr]; simp [xB]
    rw [hr', ← map_mul]; congr 1; ring
  rw [hdB, h1, ← hdB]
  calc algebraMap P B (s : P) * (algebraMap P B (compHom r0) + algebraMap P B (compHom r1) * xB +
        algebraMap P B (compHom r2) * xB ^ 2)
      = algebraMap P B (s : P) * (ιA (algebraMap P A_ring d) * ιA (IsLocalization.mk' A_ring r0 dA) +
        ιA (algebraMap P A_ring d) * ιA (IsLocalization.mk' A_ring r1 dA) * xB +
        ιA (algebraMap P A_ring d) * ιA (IsLocalization.mk' A_ring r2 dA) * xB ^ 2) := by
          rw [hmk r0, hmk r1, hmk r2]
    _ = _ := by ring

noncomputable def coords (b : B) : A_ring × A_ring × A_ring :=
  ⟨Classical.choose (B_basis_span b),
   Classical.choose (Classical.choose_spec (B_basis_span b)),
   Classical.choose (Classical.choose_spec (Classical.choose_spec (B_basis_span b)))⟩

lemma coords_spec (b : B) :
    b = ιA (coords b).1 + ιA (coords b).2.1 * xB + ιA (coords b).2.2 * xB ^ 2 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (B_basis_span b)))

lemma coords_unique {b : B} {a0 a1 a2 : A_ring}
    (h : b = ιA a0 + ιA a1 * xB + ιA a2 * xB ^ 2) :
    (coords b).1 = a0 ∧ (coords b).2.1 = a1 ∧ (coords b).2.2 = a2 := by
  have hdiff : ιA ((coords b).1 - a0) + ιA ((coords b).2.1 - a1) * xB +
      ιA ((coords b).2.2 - a2) * xB ^ 2 = 0 := by
    simp only [map_sub]; linear_combination h - coords_spec b
  obtain ⟨h0, h1, h2⟩ := B_basis_indep hdiff
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

lemma coords_add (b1 b2 : B) :
    (coords (b1 + b2)).2.1 = (coords b1).2.1 + (coords b2).2.1 ∧
    (coords (b1 + b2)).2.2 = (coords b1).2.2 + (coords b2).2.2 :=
  let hu := coords_unique (b := b1 + b2) (a0 := (coords b1).1 + (coords b2).1)
    (a1 := (coords b1).2.1 + (coords b2).2.1) (a2 := (coords b1).2.2 + (coords b2).2.2)
    (by simp only [map_add]; linear_combination coords_spec b1 + coords_spec b2)
  ⟨hu.2.1, hu.2.2⟩

lemma coords_mul_ιA (a : A_ring) (b : B) :
    (coords (ιA a * b)).2.1 = a * (coords b).2.1 ∧
    (coords (ιA a * b)).2.2 = a * (coords b).2.2 :=
  let hu := coords_unique (b := ιA a * b) (a0 := a * (coords b).1)
    (a1 := a * (coords b).2.1) (a2 := a * (coords b).2.2)
    (by simp only [map_mul]; linear_combination ιA a * coords_spec b)
  ⟨hu.2.1, hu.2.2⟩

lemma coords_ιA (a : A_ring) : (coords (ιA a)).2.1 = 0 ∧ (coords (ιA a)).2.2 = 0 :=
  let hu := coords_unique (b := ιA a) (a0 := a) (a1 := 0) (a2 := 0) (by simp)
  ⟨hu.2.1, hu.2.2⟩

lemma coords_sq (b : B) :
    (coords (b ^ 2)).2.1 = uA * (coords b).2.2 ^ 2 ∧
    (coords (b ^ 2)).2.2 = (coords b).2.1 ^ 2 + (coords b).2.2 ^ 2 := by
  have hx4 : xB ^ 4 = ιA uA * xB + xB ^ 2 := by
    rw [ιA_uA]; unfold uB; linear_combination -char_two_B (xB ^ 2)
  have hsq : b ^ 2 = ιA ((coords b).1 ^ 2) +
      ιA (uA * (coords b).2.2 ^ 2) * xB +
      ιA ((coords b).2.1 ^ 2 + (coords b).2.2 ^ 2) * xB ^ 2 := by
    calc b ^ 2 = (ιA (coords b).1 + ιA (coords b).2.1 * xB + ιA (coords b).2.2 * xB ^ 2) ^ 2 := by
          rw [← coords_spec b]
      _ = ιA (coords b).1 ^ 2 + (ιA (coords b).2.1 * xB) ^ 2 + (ιA (coords b).2.2 * xB ^ 2) ^ 2 := by
          rw [add_sq_B, add_sq_B]
      _ = _ := by
          simp only [mul_pow, map_add, map_mul, map_pow, ← pow_mul]
          linear_combination ιA (coords b).2.2 ^ 2 * hx4
  have hu := coords_unique hsq
  exact ⟨hu.2.1, hu.2.2⟩

noncomputable def det2 (b1 b2 : B) : A_ring :=
  (coords b1).2.1 * (coords b2).2.2 - (coords b1).2.2 * (coords b2).2.1

lemma char_two_A (a : A_ring) : a + a = 0 :=
  ιA_injective (by rw [map_add, map_zero]; exact char_two_B (ιA a))

lemma det2_sq (b1 b2 : B) : det2 (b1 ^ 2) (b2 ^ 2) = uA * (det2 b1 b2) ^ 2 := by
  unfold det2
  rw [(coords_sq b1).1, (coords_sq b1).2, (coords_sq b2).1, (coords_sq b2).2]
  have h2A : (2 : A_ring) = 0 := by
    have := char_two_A 1; linear_combination this
  linear_combination
    (uA * (coords b1).2.1 * (coords b1).2.2 * (coords b2).2.1 * (coords b2).2.2 -
     uA * (coords b1).2.1 ^ 2 * (coords b2).2.2 ^ 2) * h2A

lemma det2_self_sq_ne_zero {b : B} (hsep : ev0_B b ≠ ev1_B b) : det2 b (b ^ 2) ≠ 0 := by
  intro hzero
  have hne : (coords b).2.1 ≠ 0 ∨ (coords b).2.2 ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hb : b = ιA (coords b).1 := by
      have := coords_spec b; rw [hboth.1, hboth.2] at this; simpa using this
    exact hsep (hb ▸ ev0_ιA (coords b).1)
  unfold det2 at hzero
  rw [(coords_sq b).1, (coords_sq b).2] at hzero
  obtain ⟨p, sp, hp⟩ := mk'_surj S_A (coords b).2.1
  obtain ⟨q, sq, hq⟩ := mk'_surj S_A (coords b).2.2
  rw [← hp, ← hq] at hzero hne
  let P1 : P := p * sq
  let Q1 : P := q * sp
  have hP1Q1 : P1 ≠ 0 ∨ Q1 ≠ 0 := by
    rcases hne with h1 | h2
    · left; intro h0
      exact h1 (by simp [(mul_eq_zero.mp h0).resolve_right (fun hs => sq.2 (by simp [hs]))])
    · right; intro h0
      exact h2 (by simp [(mul_eq_zero.mp h0).resolve_right (fun hs => sp.2 (by simp [hs]))])
  have hA_eq : algebraMap P A_ring (P1 ^ 3 + P1 * Q1 ^ 2 + X * Q1 ^ 3) = 0 := by
    have hmul := congrArg (fun t => (algebraMap P A_ring sp * algebraMap P A_ring sq) ^ 3 * t) hzero
    simp only [mul_zero] at hmul
    have hm1 : algebraMap P A_ring sp * IsLocalization.mk' A_ring p sp = algebraMap P A_ring p :=
      IsLocalization.mk'_spec' A_ring p sp
    have hm2 : algebraMap P A_ring sq * IsLocalization.mk' A_ring q sq = algebraMap P A_ring q :=
      IsLocalization.mk'_spec' A_ring q sq
    have h2A : (2 : A_ring) = 0 := by have := char_two_A 1; linear_combination this
    dsimp [P1, Q1]
    simp only [map_add, map_mul, map_pow]
    change (algebraMap P A_ring p * algebraMap P A_ring sq) ^ 3 +
      (algebraMap P A_ring p * algebraMap P A_ring sq) * (algebraMap P A_ring q * algebraMap P A_ring sp) ^ 2 +
      uA * (algebraMap P A_ring q * algebraMap P A_ring sp) ^ 3 = 0
    rw [← hm1, ← hm2]
    linear_combination hmul + (algebraMap P A_ring sp ^ 3 * algebraMap P A_ring sq ^ 3 *
      uA * IsLocalization.mk' A_ring q sq ^ 3) * h2A
  have hP_eq : P1 ^ 3 + P1 * Q1 ^ 2 + X * Q1 ^ 3 = 0 :=
    IsLocalization.injective A_ring S_A_le_nzd (by rwa [map_zero])
  by_cases hQ0 : Q1 = 0
  · rw [hQ0] at hP_eq hP1Q1; simp at hP_eq; exact hP1Q1.resolve_right (by simp) hP_eq
  · by_cases hP0 : P1 = 0
    · rw [hP0] at hP_eq
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_add] at hP_eq
      exact hQ0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hP_eq).resolve_left X_ne_zero))
    · have hd1 : (P1 ^ 3).natDegree = 3 * P1.natDegree := natDegree_pow P1 3
      have hd2 : (P1 * Q1 ^ 2).natDegree = P1.natDegree + 2 * Q1.natDegree := by
        rw [natDegree_mul hP0 (pow_ne_zero 2 hQ0), natDegree_pow]
      have hd3 : (X * Q1 ^ 3).natDegree = 1 + 3 * Q1.natDegree := by
        rw [natDegree_mul X_ne_zero (pow_ne_zero 3 hQ0), natDegree_X, natDegree_pow]
      by_cases hgt : Q1.natDegree < P1.natDegree
      · have hlt : (P1 * Q1 ^ 2 + X * Q1 ^ 3).natDegree < (P1 ^ 3).natDegree :=
          lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) (by omega))
        have heq : P1 ^ 3 = -(P1 * Q1 ^ 2 + X * Q1 ^ 3) := by linear_combination hP_eq
        rw [heq, natDegree_neg] at hlt; exact lt_irrefl _ hlt
      · have hlt : (P1 ^ 3 + P1 * Q1 ^ 2).natDegree < (X * Q1 ^ 3).natDegree :=
          lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) (by omega))
        have heq : X * Q1 ^ 3 = -(P1 ^ 3 + P1 * Q1 ^ 2) := by linear_combination hP_eq
        rw [heq, natDegree_neg] at hlt; exact lt_irrefl _ hlt

lemma exists_not_uA_pow_dvd {a : A_ring} (ha : a ≠ 0) : ∃ n : ℕ, ¬ (uA ^ n ∣ a) := by
  obtain ⟨p, s, rfl⟩ := mk'_surj S_A a
  have hp0 : p ≠ 0 := fun h0 => ha (by simp [h0])
  refine ⟨p.natDegree + 1, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨p', s', rfl⟩ := mk'_surj S_A b
  have hmul : algebraMap P A_ring (p * (s' : P)) =
      algebraMap P A_ring (X ^ (p.natDegree + 1) * p' * (s : P)) := by
    have h := congrArg (fun t => algebraMap P A_ring (s : P) * algebraMap P A_ring (s' : P) * t) hb
    have hm1 := IsLocalization.mk'_spec' A_ring p s
    have hm2 := IsLocalization.mk'_spec' A_ring p' s'
    simp only [map_mul, map_pow]
    rw [show algebraMap P A_ring X = uA from rfl, ← hm1, ← hm2]
    linear_combination h
  have hP := IsLocalization.injective A_ring S_A_le_nzd hmul
  have hdvd : X ^ (p.natDegree + 1) ∣ p * (s' : P) := ⟨p' * (s : P), by rw [hP]; ring⟩
  have hcop : IsCoprime (X ^ (p.natDegree + 1)) (s' : P) := by
    apply IsCoprime.pow_left
    have hev : (s' : P).eval 0 = 1 := (f2_cases _).resolve_left s'.2
    obtain ⟨q, hq⟩ : X ∣ (s' : P) - 1 := by
      rw [show (X : P) = X - C 0 by simp, dvd_iff_isRoot, IsRoot, eval_sub, eval_one, hev, sub_self]
    exact ⟨-q, 1, by linear_combination hq⟩
  have hle := natDegree_le_of_dvd (hcop.dvd_of_dvd_mul_right hdvd) hp0
  rw [natDegree_X_pow] at hle; omega

lemma exists_strict_subring_B {Sbar : Subring B} (hA : ιA.range ≤ Sbar)
    (hsep : ∃ b ∈ Sbar, ev0_B b ≠ ev1_B b) :
    ∃ Tbar : Subring B, ιA.range ≤ Tbar ∧ Tbar < Sbar ∧ ∃ b ∈ Tbar, ev0_B b ≠ ev1_B b := by
  let Tbar : Subring B :=
    { carrier := {x : B | ∃ (n : ℕ) (a : Fin n → A_ring) (s : Fin n → B),
          (∀ i, s i ∈ Sbar) ∧ x = ∑ i, ιA (a i) * (s i) ^ 2}
      mul_mem' := by
        rintro x y ⟨nx, ax, sx, hsx, rfl⟩ ⟨ny, ay, sy, hsy, rfl⟩
        let e := finProdFinEquiv (m := nx) (n := ny)
        refine ⟨nx * ny, fun k => ax (e.symm k).1 * ay (e.symm k).2,
          fun k => sx (e.symm k).1 * sy (e.symm k).2, fun k => Sbar.mul_mem (hsx _) (hsy _), ?_⟩
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun k _ => by simp only [map_mul, mul_pow]; ring
      one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun _ => Sbar.one_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨nx, ax, sx, hsx, rfl⟩ ⟨ny, ay, sy, hsy, rfl⟩
        refine ⟨nx + ny, Fin.append ax ay, Fin.append sx sy, ?_, ?_⟩
        · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa [Fin.append_left] using hsx j
          · simpa [Fin.append_right] using hsy j
        · rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
      neg_mem' := by
        rintro x ⟨nx, ax, sx, hsx, rfl⟩
        refine ⟨nx, fun i => -ax i, sx, hsx, ?_⟩
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [map_neg]; ring }
  have hAT : ιA.range ≤ Tbar := by
    rintro _ ⟨a, rfl⟩; exact ⟨1, fun _ => a, fun _ => 1, fun _ => Sbar.one_mem, by simp⟩
  have hTS : Tbar ≤ Sbar := by
    rintro _ ⟨n, a, s, hs, rfl⟩
    exact Sbar.sum_mem fun i _ => Sbar.mul_mem (hA ⟨a i, rfl⟩) (Sbar.pow_mem (hs i) 2)
  have hTsep : ∃ b ∈ Tbar, ev0_B b ≠ ev1_B b := by
    obtain ⟨b, hb, hne⟩ := hsep
    refine ⟨b ^ 2, ⟨1, fun _ => 1, fun _ => b, fun _ => hb, by simp⟩, ?_⟩
    simp only [map_pow, f2_sq]; exact hne
  have hTne : Tbar ≠ Sbar := by
    intro heq
    have hP_ex : ∃ n : ℕ, ∃ e1 ∈ Sbar, ∃ e2 ∈ Sbar, ¬ (uA ^ n ∣ det2 e1 e2) := by
      obtain ⟨b, hb, hne⟩ := hsep
      obtain ⟨n, hn⟩ := exists_not_uA_pow_dvd (det2_self_sq_ne_zero hne)
      exact ⟨n, b, hb, b ^ 2, Sbar.pow_mem hb 2, hn⟩
    classical
    let m : ℕ := Nat.find hP_ex
    obtain ⟨e1, he1, e2, he2, hndvd⟩ := Nat.find_spec hP_ex
    change ¬ (uA ^ m ∣ det2 e1 e2) at hndvd
    have hm1 : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hndvd; exact hndvd (one_dvd _)
    have hmin : ∀ s1 ∈ Sbar, ∀ s2 ∈ Sbar, uA ^ (m - 1) ∣ det2 s1 s2 := fun s1 hs1 s2 hs2 => by
      by_contra hnot; exact Nat.find_min hP_ex (by omega : m - 1 < m) ⟨s1, hs1, s2, hs2, hnot⟩
    have hdet_sq_div : ∀ s1 ∈ Sbar, ∀ s2 ∈ Sbar, uA ^ m ∣ det2 (s1 ^ 2) (s2 ^ 2) := by
      intro s1 hs1 s2 hs2
      rw [det2_sq]
      obtain ⟨k, hk⟩ := hmin s1 hs1 s2 hs2
      rw [hk, mul_pow, ← pow_mul]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ 1 + (m - 1) * 2)
      refine ⟨uA ^ d * k ^ 2, ?_⟩
      calc uA * (uA ^ ((m - 1) * 2) * k ^ 2) = uA ^ (1 + (m - 1) * 2) * k ^ 2 := by
            rw [pow_add, pow_one]; ring
        _ = uA ^ m * (uA ^ d * k ^ 2) := by rw [hd, pow_add]; ring
    obtain ⟨n1, a1, s1, hs1, rfl⟩ : e1 ∈ Tbar := heq.symm ▸ he1
    obtain ⟨n2, a2, s2, hs2, rfl⟩ : e2 ∈ Tbar := heq.symm ▸ he2
    have hdet_add_l : ∀ x y z, det2 (x + y) z = det2 x z + det2 y z := fun x y z => by
      unfold det2; rw [(coords_add x y).1, (coords_add x y).2]; ring
    have hdet_add_r : ∀ x y z, det2 x (y + z) = det2 x y + det2 x z := fun x y z => by
      unfold det2; rw [(coords_add y z).1, (coords_add y z).2]; ring
    have hdet_0l : ∀ y, det2 0 y = 0 := fun y => by
      have := coords_ιA 0; rw [map_zero] at this; unfold det2; rw [this.1, this.2]; ring
    have hdet_0r : ∀ x, det2 x 0 = 0 := fun x => by
      have := coords_ιA 0; rw [map_zero] at this; unfold det2; rw [this.1, this.2]; ring
    have hdet_sum : ∀ (k : ℕ) (f : Fin k → B) (y : B), det2 (∑ i, f i) y = ∑ i, det2 (f i) y := by
      intro k f y; induction k with
      | zero => simp [hdet_0l]
      | succ k ih => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hdet_add_l, ih]
    have hdet_sum_r : ∀ (k : ℕ) (x : B) (f : Fin k → B), det2 x (∑ i, f i) = ∑ i, det2 x (f i) := by
      intro k x f; induction k with
      | zero => simp [hdet_0r]
      | succ k ih => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hdet_add_r, ih]
    have hdvd : uA ^ m ∣ det2 (∑ i, ιA (a1 i) * s1 i ^ 2) (∑ j, ιA (a2 j) * s2 j ^ 2) := by
      rw [hdet_sum]; refine Finset.dvd_sum fun i _ => ?_
      rw [hdet_sum_r]; refine Finset.dvd_sum fun j _ => ?_
      have hml : det2 (ιA (a1 i) * s1 i ^ 2) (ιA (a2 j) * s2 j ^ 2) =
          a1 i * (a2 j * det2 (s1 i ^ 2) (s2 j ^ 2)) := by
        unfold det2
        rw [(coords_mul_ιA _ _).1, (coords_mul_ιA _ _).2, (coords_mul_ιA _ _).1, (coords_mul_ιA _ _).2]
        ring
      rw [hml]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hdet_sq_div _ (hs1 i) _ (hs2 j)) _) _
    exact hndvd hdvd
  exact ⟨Tbar, hAT, lt_of_le_of_ne hTS hTne, hTsep⟩

/-! ### 4. The 2D local integral domain `R ⊆ R'` (localization of `Q = F₂[x][y]`) -/

def S_R' : Submonoid Q where
  carrier := {f : Q | f.coeff 0 ∈ S_B}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, mul_coeff_zero] at *
    exact S_B.mul_mem ha hb
  one_mem' := by simp [S_B]

lemma S_R'_le_nzd : S_R' ≤ nonZeroDivisors Q := fun f hf =>
  mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => by
    have : (0 : P) ∈ S_B := by simpa [S_R', h0] using hf
    exact this.1 (by simp)

def R' : Type := Localization S_R'

noncomputable instance : CommRing R' := OreLocalization.instCommRing
noncomputable instance : Algebra Q R' := OreLocalization.instAlgebra
instance : IsLocalization S_R' R' := Localization.isLocalization
instance : IsDomain R' := IsLocalization.isDomain_of_le_nonZeroDivisors R' S_R'_le_nzd
instance : IsIntegrallyClosed R' := isIntegrallyClosed_localization S_R' S_R'_le_nzd

noncomputable def π : R' →+* B :=
  IsLocalization.lift (M := S_R') (g := (algebraMap P B).comp (evalRingHom (0 : P))) fun s => by
    rw [RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero]
    exact IsLocalization.map_units B (⟨s.1.coeff 0, s.2⟩ : S_B)

noncomputable def ιB : B →+* R' :=
  IsLocalization.lift (M := S_B) (g := (algebraMap Q R').comp C) fun s =>
    IsLocalization.map_units R' (⟨C s.1, by simp [S_R', s.2]⟩ : S_R')

lemma π_comp_ιB (b : B) : π (ιB b) = b := by
  obtain ⟨p, s, rfl⟩ := mk'_surj S_B b
  apply (IsLocalization.map_units B s).mul_left_cancel
  rw [IsLocalization.mk'_spec']
  have h := congrArg (fun t => π (ιB t)) (IsLocalization.mk'_spec' B p s)
  simp only [map_mul, ιB, π, IsLocalization.lift_eq, RingHom.comp_apply, coe_evalRingHom,
    eval_C] at h
  exact h

lemma isUnit_R'_iff (r : R') : IsUnit r ↔ IsUnit (π r) := by
  constructor
  · exact fun hu => hu.map π
  · intro hu
    obtain ⟨f, s, rfl⟩ := mk'_surj S_R' r
    have hspec := congrArg π (IsLocalization.mk'_spec' R' f s)
    simp only [map_mul, π, IsLocalization.lift_eq, RingHom.comp_apply, coe_evalRingHom,
      ← coeff_zero_eq_eval_zero] at hspec
    have hs_u : IsUnit (algebraMap P B (s.1.coeff 0)) := IsLocalization.map_units B (⟨s.1.coeff 0, s.2⟩ : S_B)
    have hf_u : IsUnit (algebraMap P B (f.coeff 0)) := hspec ▸ hs_u.mul hu
    rw [isUnit_B_iff] at hf_u
    have hfS : f ∈ S_R' := by
      simp only [ev0_B, ev1_B, IsLocalization.lift_eq, coe_evalRingHom] at hf_u
      exact hf_u
    exact isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' R' s.1 ⟨f, hfS⟩,
      IsLocalization.mk'_mul_mk'_eq_one' _ _ _⟩

noncomputable def yR' : R' := algebraMap Q R' X
lemma π_yR' : π yR' = 0 := by simp [yR', π]
lemma yR'_ne_zero : yR' ≠ 0 := fun h =>
  X_ne_zero (IsLocalization.injective R' S_R'_le_nzd (by simpa [yR'] using h))

noncomputable def R_sub : Subring R' := ιA.range.comap π
abbrev R := ↥R_sub

lemma isUnit_R_iff (r : R) : IsUnit r ↔ ev0_B (π r.1) ≠ 0 := by
  constructor
  · rintro ⟨v, hv⟩
    refine (isUnit_iff_exists_inv.mpr ⟨ev0_B (π (v⁻¹ : Rˣ).1.1), ?_⟩).ne_zero
    rw [← map_mul, ← map_mul]
    have hmul : r.1 * (v⁻¹ : Rˣ).1.1 = 1 := by
      have h1 : (v : R) * (v⁻¹ : Rˣ) = 1 := Units.mul_inv v
      rw [hv] at h1; exact congrArg Subtype.val h1
    rw [hmul, map_one, map_one]
  · intro h0
    obtain ⟨a, ha⟩ := r.2
    have h1 : ev1_B (π r.1) ≠ 0 := by rw [show π r.1 = ιA a from ha.symm, ← ev0_ιA, ha]; exact h0
    have hB : IsUnit (π r.1) := (isUnit_B_iff _).mpr ⟨h0, h1⟩
    obtain ⟨u, hu⟩ := (isUnit_R'_iff _).mpr hB
    have hu_inv : (u⁻¹ : R'ˣ).1 ∈ R_sub := by
      show π (u⁻¹ : R'ˣ).1 ∈ ιA.range
      obtain ⟨p, s, rfl⟩ := mk'_surj S_A a
      have hs0 : (s : P).eval 0 = 1 := (f2_cases _).resolve_left s.2
      have hspec : ev0_B (ιA (IsLocalization.mk' A_ring p s)) = p.eval 0 := by
        have h1 := congrArg (fun t => ev0_B (ιA t)) (IsLocalization.mk'_spec' A_ring p s)
        rw [map_mul, map_mul] at h1
        have h2 : ∀ q : P, ev0_B (ιA (algebraMap P A_ring q)) = q.eval 0 := fun q => by
          simp [ιA, ev0_B, compHom_eval0]
        rw [h2 s.1, hs0, one_mul, h2 p] at h1
        exact h1
      have hpS : p ∈ S_A := show p.eval 0 ≠ 0 from hspec ▸ (ha.symm ▸ h0)
      refine ⟨IsLocalization.mk' A_ring s.1 ⟨p, hpS⟩, ?_⟩
      apply hB.mul_left_cancel
      exact (calc π r.1 * π (u⁻¹ : R'ˣ).1 = π (u * (u⁻¹ : R'ˣ)) := by rw [← map_mul, hu]
        _ = 1 := by rw [Units.mul_inv, map_one]
        _ = ιA (IsLocalization.mk' A_ring p s * IsLocalization.mk' A_ring s.1 ⟨p, hpS⟩) := by
              rw [IsLocalization.mk'_mul_mk'_eq_one', map_one]
        _ = π r.1 * ιA (IsLocalization.mk' A_ring s.1 ⟨p, hpS⟩) := by rw [map_mul, ha]; rfl).symm
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : R'ˣ).1, hu_inv⟩, ?_⟩
    ext; change r.1 * (u⁻¹ : R'ˣ).1 = 1; rw [← hu]; simp

instance : IsLocalRing R := IsLocalRing.of_nonunits_add fun a b ha hb hsum => by
  rw [mem_nonunits_iff, isUnit_R_iff] at ha hb
  rw [isUnit_R_iff] at hsum; push Not at ha hb
  exact hsum (by simp [map_add, ha, hb])

lemma mem_maxIdeal_R_iff (r : R) : r ∈ IsLocalRing.maximalIdeal R ↔ ev0_B (π r.1) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_R_iff, not_not]

lemma yR'_mem_R : yR' ∈ R_sub := by show π yR' ∈ ιA.range; rw [π_yR']; exact ιA.range.zero_mem
lemma yR'_mul_mem_R (r : R') : yR' * r ∈ R_sub := by
  show π (yR' * r) ∈ ιA.range; rw [map_mul, π_yR', zero_mul]; exact ιA.range.zero_mem

lemma hyR'_frac_ne : algebraMap R (FractionRing R) ⟨yR', yR'_mem_R⟩ ≠ 0 := fun h =>
  yR'_ne_zero (congrArg Subtype.val
    (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm)))

/-! ### 5. Identification of `R'` with `integralClosure R (FractionRing R)` -/

noncomputable def embedR' : R' →+* FractionRing R :=
  { toFun := fun r => algebraMap R (FractionRing R) ⟨yR' * r, yR'_mul_mem_R r⟩ /
        algebraMap R (FractionRing R) ⟨yR', yR'_mem_R⟩
    map_one' := by
      rw [show (⟨yR' * 1, yR'_mul_mem_R 1⟩ : R) = ⟨yR', yR'_mem_R⟩ from Subtype.ext (mul_one yR')]
      exact div_self hyR'_frac_ne
    map_mul' := fun r1 r2 => by
      rw [div_mul_div_comm, div_eq_div_iff hyR'_frac_ne (mul_ne_zero hyR'_frac_ne hyR'_frac_ne)]
      simp only [← map_mul]
      exact congrArg (algebraMap R (FractionRing R))
        (Subtype.ext (by change (yR' * (r1 * r2)) * (yR' * yR') = (yR' * r1) * (yR' * r2) * yR'; ring))
    map_zero' := by simp
    map_add' := fun r1 r2 => by
      rw [← add_div, ← map_add]
      exact congrArg (· / _) (congrArg (algebraMap R (FractionRing R))
        (Subtype.ext (by change yR' * (r1 + r2) = yR' * r1 + yR' * r2; ring))) }

lemma embedR'_comp_subtype (r : R) : embedR' r.1 = algebraMap R (FractionRing R) r := by
  change algebraMap R (FractionRing R) ⟨yR' * r.1, _⟩ /
      algebraMap R (FractionRing R) ⟨yR', _⟩ = algebraMap R (FractionRing R) r
  rw [div_eq_iff hyR'_frac_ne, ← map_mul]
  exact congrArg (algebraMap R (FractionRing R)) (Subtype.ext (by change yR' * r.1 = r.1 * yR'; ring))

lemma embedR'_injective : Function.Injective embedR' := fun r1 r2 h =>
  mul_left_cancel₀ yR'_ne_zero (congrArg Subtype.val
    (IsFractionRing.injective R (FractionRing R) ((div_left_inj' hyR'_frac_ne).mp h)))

lemma isIntegral_embedR' (r : R') : IsIntegral R (embedR' r) := by
  have huR : ιB uB ∈ R_sub := by
    show π (ιB uB) ∈ ιA.range; rw [π_comp_ιB, ← ιA_uA]; exact ⟨uA, rfl⟩
  have hx_int : IsIntegral R (embedR' (ιB xB)) := by
    refine ⟨X ^ 3 + X - C ⟨ιB uB, huR⟩, ?_, ?_⟩
    · refine ((by monicity! : (X ^ 3 + X : Polynomial R).Monic)).sub_of_left ?_
      rw [(by compute_degree! : (X ^ 3 + X : Polynomial R).degree = 3)]
      exact lt_of_le_of_lt degree_C_le (by decide)
    · simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
      rw [← embedR'_comp_subtype, ← map_pow, ← map_add, ← map_sub]
      change embedR' (ιB xB ^ 3 + ιB xB - ιB uB) = 0
      rw [← map_pow ιB, ← map_add ιB, ← map_sub ιB]; unfold uB; simp
  have hB_int : ∀ b : B, IsIntegral R (embedR' (ιB b)) := fun b => by
    have hA_int : ∀ a : A_ring, IsIntegral R (embedR' (ιB (ιA a))) := fun a => by
      have hm : ιB (ιA a) ∈ R_sub := by show π (ιB (ιA a)) ∈ ιA.range; rw [π_comp_ιB]; exact ⟨a, rfl⟩
      rw [embedR'_comp_subtype ⟨ιB (ιA a), hm⟩]
      exact isIntegral_algebraMap
    rw [coords_spec b, map_add, map_add, map_mul, map_mul, map_pow,
      map_add, map_add, map_mul, map_mul, map_pow]
    exact ((hA_int _).add ((hA_int _).mul hx_int)).add ((hA_int _).mul (hx_int.pow 2))
  have hdiff_mem : r - ιB (π r) ∈ R_sub := by
    show π (r - ιB (π r)) ∈ ιA.range; rw [map_sub, π_comp_ιB, sub_self]; exact ιA.range.zero_mem
  have hdiff_int : IsIntegral R (embedR' (r - ιB (π r))) := by
    rw [embedR'_comp_subtype ⟨r - ιB (π r), hdiff_mem⟩]
    exact isIntegral_algebraMap
  rw [show embedR' r = embedR' (r - ιB (π r)) + embedR' (ιB (π r)) by rw [← map_add, sub_add_cancel]]
  exact hdiff_int.add (hB_int (π r))

lemma integralClosure_eq_range_embedR' :
    (integralClosure R (FractionRing R) : Set (FractionRing R)) = Set.range embedR' := by
  ext z; constructor
  · intro hz
    let : Algebra R' (FractionRing R) := embedR'.toAlgebra
    have hfrac : IsFractionRing R' (FractionRing R) := by
      refine ⟨fun s => isUnit_iff_ne_zero.mpr (fun h0 => by
        change embedR' s.1 = 0 at h0
        exact (mem_nonZeroDivisors_iff_ne_zero.mp s.2) (embedR'_injective (by rw [h0, map_zero]))),
        fun w => ?_, fun {x y} h => ⟨1, by simp [embedR'_injective h]⟩⟩
      obtain ⟨⟨a, b⟩, hw⟩ := IsLocalization.surj (nonZeroDivisors R) w
      refine ⟨⟨a.1, ⟨b.1, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
        (mem_nonZeroDivisors_iff_ne_zero.mp b.2) (Subtype.ext h0)⟩⟩, ?_⟩
      change w * embedR' b.1 = embedR' a.1
      rw [embedR'_comp_subtype, embedR'_comp_subtype]; exact hw
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    let iRR' : R →+* R' := R_sub.subtype
    have hz' : IsIntegral R' z := ⟨p.map iRR', hp_monic.map iRR', by
      rw [eval₂_map]
      have hc : (algebraMap R' (FractionRing R)).comp iRR' = algebraMap R (FractionRing R) := by
        ext r; exact embedR'_comp_subtype r
      rwa [hc]⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp hz'
  · rintro ⟨r, rfl⟩; exact isIntegral_embedR' r

/-! ### 6. Maximal ideals of `R'` and localized normalization -/

noncomputable def Q0 : Ideal R' := RingHom.ker (ev0_B.comp π)
noncomputable def Q1 : Ideal R' := RingHom.ker (ev1_B.comp π)

lemma Q0_isMaximal : Q0.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (ev0_B.comp π) fun z => by
    rcases f2_cases z with rfl | rfl; exact ⟨0, map_zero _⟩; exact ⟨1, map_one _⟩

lemma Q1_isMaximal : Q1.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (ev1_B.comp π) fun z => by
    rcases f2_cases z with rfl | rfl; exact ⟨0, map_zero _⟩; exact ⟨1, map_one _⟩

lemma Q0_ne_Q1 : Q0 ≠ Q1 := fun h => by
  have h0 : ιB xB ∈ Q0 := by simp [Q0, π_comp_ιB, ev0_xB]
  have h1 : ιB xB ∉ Q1 := by simp [Q1, π_comp_ιB, ev1_xB]
  exact h1 (h ▸ h0)

lemma maximal_ideal_R'_eq (Q : Ideal R') [hQ : Q.IsMaximal] : Q = Q0 ∨ Q = Q1 := by
  have hsub : Q ≤ Q0 ∨ Q ≤ Q1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨r0, hr0Q, hr0Q0⟩ := SetLike.not_le_iff_exists.mp hnot.1
    obtain ⟨r1, hr1Q, hr1Q1⟩ := SetLike.not_le_iff_exists.mp hnot.2
    have h0 : ev0_B (π r0) = 1 := (f2_cases _).resolve_left hr0Q0
    have h1 : ev1_B (π r1) = 1 := (f2_cases _).resolve_left hr1Q1
    by_cases hr01 : ev1_B (π r0) ≠ 0
    · exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hr0Q
        ((isUnit_R'_iff r0).mpr ((isUnit_B_iff _).mpr ⟨hr0Q0, hr01⟩)))
    · by_cases hr10 : ev0_B (π r1) ≠ 0
      · exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hr1Q
          ((isUnit_R'_iff r1).mpr ((isUnit_B_iff _).mpr ⟨hr10, hr1Q1⟩)))
      · push Not at hr01 hr10
        have hu : IsUnit (r0 + r1) := (isUnit_R'_iff _).mpr ((isUnit_B_iff _).mpr
          ⟨by simp [map_add, h0, hr10], by simp [map_add, hr01, h1]⟩)
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q (Q.add_mem hr0Q hr1Q) hu)
  rcases hsub with h | h
  · exact Or.inl (hQ.eq_of_le Q0_isMaximal.ne_top h)
  · exact Or.inr (hQ.eq_of_le Q1_isMaximal.ne_top h)

lemma integralClosure_eq_range_of_ic {A L B : Type*} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    (f : A →+* B) (g : B →+* L) (hf : Function.Injective f) (hg : Function.Injective g)
    (hcomp : g.comp f = algebraMap A L) (hint : ∀ b : B, IsIntegral A (g b)) :
    (integralClosure A L : Set L) = Set.range g := by
  ext z; constructor
  · intro hz
    let : Algebra B L := g.toAlgebra
    have : IsFractionRing B L := by
      refine ⟨fun m => isUnit_iff_ne_zero.mpr (fun h0 => by
        change g m.1 = 0 at h0
        exact (mem_nonZeroDivisors_iff_ne_zero.mp m.2) (hg (h0.trans (map_zero g).symm))),
        fun w => ?_, fun {x y} h => ⟨1, by simp [hg h]⟩⟩
      obtain ⟨⟨a, b⟩, hw⟩ := IsLocalization.surj (nonZeroDivisors A) w
      refine ⟨⟨f a, ⟨f b, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
        (mem_nonZeroDivisors_iff_ne_zero.mp b.2) (hf (h0.trans (map_zero f).symm))⟩⟩, ?_⟩
      change w * g (f b) = g (f a)
      have hc : ∀ x, g (f x) = algebraMap A L x := fun x => congrArg (fun φ : A →+* L => φ x) hcomp
      rw [hc, hc]; exact hw
    obtain ⟨q, hq_monic, hq_eval⟩ := hz
    have hz' : IsIntegral B z := ⟨q.map f, hq_monic.map f, by
      rw [eval₂_map]; change q.eval₂ (g.comp f) z = 0; rw [hcomp]; exact hq_eval⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp hz'
  · rintro ⟨b, rfl⟩; exact hint b

lemma integralClosure_atPrime_equiv_core (S : Subalgebra R (FractionRing R))
    (P : Ideal S) [hP : P.IsMaximal]
    (fSR' : S →+* R') (hf_spec : ∀ s : S, embedR' (fSR' s) = s.1)
    (hM_nzd : P.primeCompl.map fSR' ≤ nonZeroDivisors R')
    (A : Type) [CommRing A] [IsDomain A] [Algebra S A] [IsLocalization P.primeCompl A]
    (R'M : Type) [CommRing R'M] [IsDomain R'M] [IsIntegrallyClosed R'M]
    [Algebra R' R'M] [IsLocalization (P.primeCompl.map fSR') R'M] :
    Nonempty (↥(integralClosure A (FractionRing A)) ≃+* R'M) := by
  let L := FractionRing A
  let M : Submonoid R' := P.primeCompl.map fSR'
  have hf_inj : Function.Injective fSR' := fun s1 s2 h =>
    Subtype.ext (by rw [← hf_spec s1, ← hf_spec s2, h])
  let fAR'M : A →+* R'M :=
    IsLocalization.lift (M := P.primeCompl) (g := (algebraMap R' R'M).comp fSR') fun s =>
      IsLocalization.map_units R'M (⟨fSR' s.1, ⟨s.1, s.2, rfl⟩⟩ : M)
  have hfAR'M_inj : Function.Injective fAR'M := fun a1 a2 h => by
    obtain ⟨s1, t1, rfl⟩ := mk'_surj P.primeCompl a1
    obtain ⟨s2, t2, rfl⟩ := mk'_surj P.primeCompl a2
    have hm1 : fAR'M (algebraMap S A t1) * fAR'M (IsLocalization.mk' A s1 t1) = algebraMap R' R'M (fSR' s1) := by
      rw [← map_mul, IsLocalization.mk'_spec']; simp [fAR'M]
    have hm2 : fAR'M (algebraMap S A t2) * fAR'M (IsLocalization.mk' A s2 t2) = algebraMap R' R'M (fSR' s2) := by
      rw [← map_mul, IsLocalization.mk'_spec']; simp [fAR'M]
    have heq : algebraMap R' R'M (fSR' (s1 * t2)) = algebraMap R' R'M (fSR' (s2 * t1)) := by
      simp only [map_mul]
      have hf1 : fAR'M (algebraMap S A t1) = algebraMap R' R'M (fSR' t1) := by simp [fAR'M]
      have hf2 : fAR'M (algebraMap S A t2) = algebraMap R' R'M (fSR' t2) := by simp [fAR'M]
      rw [← hf1, ← hf2, ← hm1, ← hm2]
      linear_combination fAR'M (algebraMap S A t1) * fAR'M (algebraMap S A t2) * h
    exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap S A)
      (by rw [mul_comm (t2 : S), mul_comm (t1 : S)]; exact hf_inj (IsLocalization.injective R'M hM_nzd heq)))
  let yS : S := algebraMap R S ⟨yR', yR'_mem_R⟩
  have hyS_f : fSR' yS = yR' := embedR'_injective (by
    rw [hf_spec]; exact (embedR'_comp_subtype ⟨yR', yR'_mem_R⟩).symm)
  have hyA_ne : algebraMap A L (algebraMap S A yS) ≠ 0 := fun h0 => by
    have h1 : algebraMap S A yS = 0 := IsFractionRing.injective A L (h0.trans (map_zero _).symm)
    have h2 : yS = 0 := IsLocalization.injective A P.primeCompl_le_nonZeroDivisors (h1.trans (map_zero _).symm)
    exact yR'_ne_zero (by rw [← hyS_f, h2, map_zero])
  let gR'L : R' →+* L :=
    { toFun := fun r => algebraMap A L (algebraMap S A (algebraMap R S ⟨yR' * r, yR'_mul_mem_R r⟩)) /
          algebraMap A L (algebraMap S A yS)
      map_one' := by
        rw [show (⟨yR' * 1, yR'_mul_mem_R 1⟩ : R) = ⟨yR', yR'_mem_R⟩ from Subtype.ext (mul_one yR')]
        exact div_self hyA_ne
      map_mul' := fun r1 r2 => by
        dsimp only [yS]
        rw [div_mul_div_comm, div_eq_div_iff hyA_ne (mul_ne_zero hyA_ne hyA_ne)]
        have hR : (⟨yR' * (r1 * r2), yR'_mul_mem_R (r1 * r2)⟩ : R) * (⟨yR', yR'_mem_R⟩ * ⟨yR', yR'_mem_R⟩) =
            (⟨yR' * r1, yR'_mul_mem_R r1⟩ * ⟨yR' * r2, yR'_mul_mem_R r2⟩) * ⟨yR', yR'_mem_R⟩ :=
          Subtype.ext (by change (yR' * (r1 * r2)) * (yR' * yR') = (yR' * r1) * (yR' * r2) * yR'; ring)
        simpa only [Function.comp_apply, map_mul] using
          congrArg (algebraMap A L ∘ algebraMap S A ∘ algebraMap R S) hR
      map_zero' := by
        rw [show (⟨yR' * 0, yR'_mul_mem_R 0⟩ : R) = 0 from Subtype.ext (mul_zero yR'),
          map_zero, map_zero, map_zero, zero_div]
      map_add' := fun r1 r2 => by
        rw [← add_div, ← map_add, ← map_add, ← map_add]
        exact congrArg (· / _) (congrArg (algebraMap A L) (congrArg (algebraMap S A) (congrArg (algebraMap R S)
          (Subtype.ext (by change yR' * (r1 + r2) = yR' * r1 + yR' * r2; ring))))) }
  have hg_comp_f : ∀ s : S, gR'L (fSR' s) = algebraMap A L (algebraMap S A s) := fun s => by
    change algebraMap A L (algebraMap S A (algebraMap R S ⟨yR' * fSR' s, _⟩)) /
        algebraMap A L (algebraMap S A yS) = _
    rw [div_eq_iff hyA_ne, ← map_mul, ← map_mul]
    congr 2; apply hf_inj; rw [map_mul, hyS_f]
    apply embedR'_injective; rw [hf_spec, map_mul, hf_spec]
    have h1 := embedR'_comp_subtype ⟨yR' * fSR' s, yR'_mul_mem_R (fSR' s)⟩
    change algebraMap R (FractionRing R) ⟨yR' * fSR' s, _⟩ = s.1 * embedR' yR'
    rw [← h1, map_mul, hf_spec, mul_comm]
  let gR'ML : R'M →+* L :=
    IsLocalization.lift (M := M) (g := gR'L) fun m => by
      rcases m with ⟨r, s, hs, rfl⟩
      show IsUnit (gR'L (fSR' s))
      rw [hg_comp_f s]; exact (IsLocalization.map_units A ⟨s, hs⟩).map (algebraMap A L)
  have hg_comp_A : gR'ML.comp fAR'M = algebraMap A L := by
    apply IsLocalization.ringHom_ext P.primeCompl; ext s
    simp only [RingHom.comp_apply, fAR'M, IsLocalization.lift_eq, gR'ML]; exact hg_comp_f s
  have hg_inj : Function.Injective gR'ML := fun z1 z2 hz => by
    obtain ⟨r1, m1, rfl⟩ := mk'_surj M z1
    obtain ⟨r2, m2, rfl⟩ := mk'_surj M z2
    have hm1 : gR'ML (algebraMap R' R'M m1) * gR'ML (IsLocalization.mk' R'M r1 m1) = gR'L r1 := by
      rw [← map_mul, IsLocalization.mk'_spec']; simp [gR'ML]
    have hm2 : gR'ML (algebraMap R' R'M m2) * gR'ML (IsLocalization.mk' R'M r2 m2) = gR'L r2 := by
      rw [← map_mul, IsLocalization.mk'_spec']; simp [gR'ML]
    have hg_eq : gR'L (r1 * m2) = gR'L (r2 * m1) := by
      simp only [map_mul]
      have h1 : gR'ML (algebraMap R' R'M m1) = gR'L m1 := by simp [gR'ML]
      have h2 : gR'ML (algebraMap R' R'M m2) = gR'L m2 := by simp [gR'ML]
      rw [← h1, ← h2, ← hm1, ← hm2]
      linear_combination gR'ML (algebraMap R' R'M m1) * gR'ML (algebraMap R' R'M m2) * hz
    have hg_inj0 : Function.Injective gR'L := fun u1 u2 hu => by
      have hS_eq := IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
        (IsFractionRing.injective A L ((div_left_inj' hyA_ne).mp hu))
      exact mul_left_cancel₀ yR'_ne_zero (congrArg Subtype.val
        (IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val hS_eq)))
    exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap R' R'M)
      (by rw [mul_comm (m2 : R'), mul_comm (m1 : R')]; exact hg_inj0 hg_eq))
  have hrange : (integralClosure A L : Set L) = Set.range gR'ML := by
    refine integralClosure_eq_range_of_ic fAR'M gR'ML hfAR'M_inj hg_inj hg_comp_A fun w => ?_
    obtain ⟨r, ⟨m, s, hs, rfl⟩, rfl⟩ := mk'_surj M w
    have hmr : gR'ML (IsLocalization.mk' R'M r (⟨fSR' s, ⟨s, hs, rfl⟩⟩ : M)) =
        gR'L r * algebraMap A L (IsLocalization.mk' A 1 ⟨s, hs⟩) := by
      have hs_unit : IsUnit (gR'L (fSR' s)) := by
        rw [hg_comp_f s]; exact (IsLocalization.map_units A ⟨s, hs⟩).map (algebraMap A L)
      apply hs_unit.mul_left_cancel
      have hspec := congrArg gR'ML (IsLocalization.mk'_spec' R'M r (⟨fSR' s, ⟨s, hs, rfl⟩⟩ : M))
      simp only [map_mul, gR'ML, IsLocalization.lift_eq] at hspec
      rw [hspec]
      have h1 : gR'L (fSR' s) * algebraMap A L (IsLocalization.mk' A 1 (⟨s, hs⟩ : P.primeCompl)) = 1 := by
        rw [hg_comp_f s, ← map_mul, IsLocalization.mk'_spec' A (1 : S) (⟨s, hs⟩ : P.primeCompl),
          map_one, map_one]
      linear_combination -gR'L r * h1
    rw [hmr]
    have hr_int : IsIntegral A (gR'L r) := by
      obtain ⟨q, hq_monic, hq_eval⟩ := isIntegral_embedR' r
      refine ⟨q.map ((algebraMap S A).comp (algebraMap R S)), hq_monic.map _, ?_⟩
      rw [eval₂_map]
      let iRR' : R →+* R' := R_sub.subtype
      have hq_r : q.eval₂ iRR' r = 0 := by
        apply embedR'_injective; rw [map_zero, Polynomial.hom_eval₂]
        have hc : embedR'.comp iRR' = algebraMap R (FractionRing R) := by
          ext u; exact embedR'_comp_subtype u
        rwa [hc]
      have hq_L := congrArg gR'L hq_r
      rw [map_zero, Polynomial.hom_eval₂] at hq_L
      have hc2 : gR'L.comp iRR' = (algebraMap A L).comp ((algebraMap S A).comp (algebraMap R S)) := by
        ext u; simp only [RingHom.comp_apply]
        have hu : iRR' u = fSR' (algebraMap R S u) :=
          embedR'_injective (by rw [hf_spec]; exact embedR'_comp_subtype u)
        rw [hu, hg_comp_f]
      rwa [hc2] at hq_L
    exact hr_int.mul isIntegral_algebraMap
  let φ : R'M →+* ↥(integralClosure A L) :=
    { toFun := fun w => ⟨gR'ML w, show gR'ML w ∈ (integralClosure A L : Set L) from hrange.symm ▸ ⟨w, rfl⟩⟩
      map_one' := Subtype.ext (map_one gR'ML)
      map_mul' := fun x y => Subtype.ext (map_mul gR'ML x y)
      map_zero' := Subtype.ext (map_zero gR'ML)
      map_add' := fun x y => Subtype.ext (map_add gR'ML x y) }
  exact ⟨(RingEquiv.ofBijective φ
    ⟨fun x y h => hg_inj (congrArg Subtype.val h),
     fun ⟨z, hz⟩ => let ⟨w, hw⟩ := Set.mem_range.mp (hrange ▸ (hz : z ∈ (integralClosure A L : Set L))); ⟨w, Subtype.ext hw⟩⟩).symm⟩

noncomputable def integralClosure_ringEquiv_of_algebraMap_eq {A L : Type*} [CommRing A] [CommRing L]
    (i1 i2 : Algebra A L)
    (h : ∀ a : A, @algebraMap A L _ _ i1 a = @algebraMap A L _ _ i2 a) :
    ↥(@integralClosure A L _ _ i1) ≃+* ↥(@integralClosure A L _ _ i2) := by
  have heq : ∀ x : L, @IsIntegral A L _ _ i1 x ↔ @IsIntegral A L _ _ i2 x := fun x => by
    have hmap : @algebraMap A L _ _ i1 = @algebraMap A L _ _ i2 := RingHom.ext h
    constructor <;> rintro ⟨p, hm, he⟩ <;> refine ⟨p, hm, ?_⟩
    · rwa [← hmap]
    · rwa [hmap]
  exact
    { toFun := fun x => ⟨x.1, (heq x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (heq x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

lemma algebraMap_atPrime_fractionRing_eq {T : Type*} [CommRing T] [IsDomain T]
    (P : Ideal T) [P.IsPrime] (a : Localization.AtPrime P) :
    @algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)) _ _
      (instAlgebraAtPrimeFractionRing (Localization.AtPrime P)) a =
    @algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)) _ _
      OreLocalization.instAlgebra a := by
  have h : @algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)) _ _
      (instAlgebraAtPrimeFractionRing (Localization.AtPrime P)) =
    @algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)) _ _
      OreLocalization.instAlgebra := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    simp only [RingHom.comp_apply]
    change (IsLocalization.lift (M := P.primeCompl)
        (g := algebraMap T (FractionRing (Localization.AtPrime P))) _)
        (algebraMap T (Localization.AtPrime P) x) =
      @algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P)) _ _
        OreLocalization.instAlgebra (algebraMap T (Localization.AtPrime P) x)
    rw [IsLocalization.lift_eq]
    rfl
  exact congrArg (fun f => f a) h

set_option synthInstance.maxHeartbeats 100000 in
lemma integralClosure_atPrime_equiv (S : Subalgebra R (FractionRing R))
    (hS : S ≤ integralClosure R (FractionRing R)) (P : Ideal S) [hP : P.IsMaximal] :
    ∃ (M : Submonoid R') (_ : M ≤ nonZeroDivisors R'),
      (∀ r : R', r ∈ M ↔ ∃ s : S, s ∈ P.primeCompl ∧ embedR' r = s.1) ∧
      Nonempty (↥(integralClosure (Localization.AtPrime P) (FractionRing (Localization.AtPrime P))) ≃+*
        Localization M) := by
  have hS_in : ∀ s : S, ∃ r : R', embedR' r = s.1 := fun s =>
    Set.mem_range.mp (integralClosure_eq_range_embedR' ▸ (hS s.2 : s.1 ∈ (integralClosure R (FractionRing R) : Set (FractionRing R))))
  let fSR' : S →+* R' :=
    { toFun := fun s => Classical.choose (hS_in s)
      map_one' := embedR'_injective (by rw [Classical.choose_spec (hS_in 1), map_one]; rfl)
      map_mul' := fun s1 s2 => embedR'_injective (by
        rw [map_mul, Classical.choose_spec (hS_in _), Classical.choose_spec (hS_in _),
          Classical.choose_spec (hS_in _)]; rfl)
      map_zero' := embedR'_injective (by rw [Classical.choose_spec (hS_in 0), map_zero]; rfl)
      map_add' := fun s1 s2 => embedR'_injective (by
        rw [map_add, Classical.choose_spec (hS_in _), Classical.choose_spec (hS_in _),
          Classical.choose_spec (hS_in _)]; rfl) }
  have hf_spec : ∀ s : S, embedR' (fSR' s) = s.1 := fun s => Classical.choose_spec (hS_in s)
  have hf_inj : Function.Injective fSR' := fun s1 s2 h =>
    Subtype.ext (by rw [← hf_spec s1, ← hf_spec s2, h])
  let M : Submonoid R' := P.primeCompl.map fSR'
  have hM_nzd : M ≤ nonZeroDivisors R' := by
    rintro r ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
      hs (hf_inj (h0.trans (map_zero fSR').symm) ▸ P.zero_mem)
  have hM_iff : ∀ r : R', r ∈ M ↔ ∃ s : S, s ∈ P.primeCompl ∧ embedR' r = s.1 := fun r =>
    ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h ▸ hf_spec s⟩,
     fun ⟨s, hs, h⟩ => ⟨s, hs, embedR'_injective (by rw [hf_spec, h])⟩⟩
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
  have : IsDomain (Localization M) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM_nzd
  have : IsIntegrallyClosed (Localization M) := isIntegrallyClosed_localization M hM_nzd
  obtain ⟨e⟩ := integralClosure_atPrime_equiv_core S P fSR' hf_spec hM_nzd
    (Localization.AtPrime P) (Localization M)
  refine ⟨M, hM_nzd, hM_iff,
    ⟨(integralClosure_ringEquiv_of_algebraMap_eq _ OreLocalization.instAlgebra
      (algebraMap_atPrime_fractionRing_eq P)).trans e⟩⟩

/-! ### 7. Final disproof -/

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_216035.main) := by
  intro hmain
  obtain ⟨S, ⟨hS_le, hS_uni⟩, hS_min⟩ := hmain R
  let S' : Subring R' := S.toSubring.comap embedR'
  have hRS' : R_sub ≤ S' := fun r hr => by
    show embedR' r ∈ S; rw [embedR'_comp_subtype ⟨r, hr⟩]; exact S.algebraMap_mem _
  let Sbar : Subring B := S'.map π
  have hASbar : ιA.range ≤ Sbar := by
    rintro _ ⟨a, rfl⟩
    exact ⟨ιB (ιA a), hRS' (by show π (ιB (ιA a)) ∈ ιA.range; rw [π_comp_ιB]; exact ⟨a, rfl⟩),
      π_comp_ιB _⟩
  -- Step A: Sbar must separate ev0_B and ev1_B
  have hSbar_sep : ∃ b ∈ Sbar, ev0_B b ≠ ev1_B b := by
    by_contra hnosep; push Not at hnosep
    have hS_in : ∀ s : S, ∃ r : R', embedR' r = s.1 := fun s =>
      Set.mem_range.mp (integralClosure_eq_range_embedR' ▸ (hS_le s.2 : s.1 ∈ (integralClosure R (FractionRing R) : Set (FractionRing R))))
    let fSR' : S →+* R' :=
      { toFun := fun s => Classical.choose (hS_in s)
        map_one' := embedR'_injective (by rw [Classical.choose_spec (hS_in 1), map_one]; rfl)
        map_mul' := fun s1 s2 => embedR'_injective (by
          rw [map_mul, Classical.choose_spec (hS_in _), Classical.choose_spec (hS_in _),
            Classical.choose_spec (hS_in _)]; rfl)
        map_zero' := embedR'_injective (by rw [Classical.choose_spec (hS_in 0), map_zero]; rfl)
        map_add' := fun s1 s2 => embedR'_injective (by
          rw [map_add, Classical.choose_spec (hS_in _), Classical.choose_spec (hS_in _),
            Classical.choose_spec (hS_in _)]; rfl) }
    have hf_spec : ∀ s : S, embedR' (fSR' s) = s.1 := fun s => Classical.choose_spec (hS_in s)
    let evS : S →+* F2 := (ev0_B.comp π).comp fSR'
    let P : Ideal S := RingHom.ker evS
    haveI hP_max : P.IsMaximal := RingHom.ker_isMaximal_of_surjective evS fun z => by
      rcases f2_cases z with rfl | rfl; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩
    have hP_over : P.comap (algebraMap R S) = IsLocalRing.maximalIdeal R := by
      ext r; rw [Ideal.mem_comap, mem_maxIdeal_R_iff]
      have hfr : fSR' (algebraMap R S r) = r.1 := embedR'_injective (by
        rw [hf_spec]; exact (embedR'_comp_subtype r).symm)
      simp [P, evS, hfr]
    haveI hloc := hS_uni P hP_over
    obtain ⟨M, hM_nzd, hM_iff, ⟨hequiv⟩⟩ := integralClosure_atPrime_equiv S hS_le P
    have hM_units : ∀ m ∈ M, IsUnit m := fun m hm => by
      obtain ⟨s, hs, hms⟩ := (hM_iff m).mp hm
      have h0 : ev0_B (π m) ≠ 0 := fun h0 => hs (by
        change ev0_B (π (fSR' s)) = 0
        have hf : fSR' s = m := embedR'_injective (by rw [hf_spec, hms])
        rwa [hf])
      have h1 : ev1_B (π m) ≠ 0 := by
        rw [← hnosep (π m) ⟨m, show embedR' m ∈ S by rw [hms]; exact s.2, rfl⟩]; exact h0
      exact (isUnit_R'_iff m).mpr ((isUnit_B_iff _).mpr ⟨h0, h1⟩)
    let eR' : R' ≃+* Localization M := RingEquiv.ofBijective (algebraMap R' (Localization M))
      ⟨IsLocalization.injective (Localization M) hM_nzd, fun w => by
        obtain ⟨r, m, rfl⟩ := mk'_surj M w
        obtain ⟨u, hu⟩ := hM_units m.1 m.2
        refine ⟨r * (u⁻¹ : R'ˣ).1, ?_⟩
        rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]; congr 1
        rw [mul_assoc, ← hu]; simp⟩
    haveI : IsLocalRing R' := (hequiv.trans eR'.symm).isLocalRing
    exact Q0_ne_Q1 ((IsLocalRing.eq_maximalIdeal Q0_isMaximal).trans
      (IsLocalRing.eq_maximalIdeal Q1_isMaximal).symm)
  -- Step B: Strictly shrink Sbar to Tbar while preserving separation
  obtain ⟨Tbar, hATbar, hTlt, b0, hb0T, hb0_sep⟩ := exists_strict_subring_B hASbar hSbar_sep
  let T' : Subring R' := Tbar.comap π
  have hT'S' : T' ≤ S' := fun r hr => by
    obtain ⟨r0, hr0S', hr0_eq⟩ := hTlt.le hr
    have hdiff : r - r0 ∈ R_sub := by
      show π (r - r0) ∈ ιA.range
      have h0 : π (r - r0) = 0 :=
        add_right_cancel (by rw [← map_add, sub_add_cancel, zero_add]; exact hr0_eq.symm)
      rw [h0]
      exact ιA.range.zero_mem
    rw [show r = (r - r0) + r0 by ring]
    exact S'.add_mem (hRS' hdiff) hr0S'
  let T : Subalgebra R (FractionRing R) :=
    { T'.map embedR' with
      algebraMap_mem' := fun r => ⟨r.1, hATbar r.2, embedR'_comp_subtype r⟩ }
  have hTS : T ≤ S := by rintro _ ⟨r, hrT', rfl⟩; exact hT'S' hrT'
  have hT_le_ic : T ≤ integralClosure R (FractionRing R) := le_trans hTS hS_le
  -- Step C: Show T is unibranch above m
  have hT_uni : OMA.S_mo_216035.IsUnibranchAbove R T := by
    refine ⟨hT_le_ic, fun P hP_max _ => ?_⟩
    obtain ⟨M, hM_nzd, hM_iff, ⟨hequiv⟩⟩ := integralClosure_atPrime_equiv T hT_le_ic P
    have hT_spec : ∀ t : T, embedR' (Classical.choose t.2) = t.1 := fun t => (Classical.choose_spec t.2).2
    let jTR' : T →+* R' :=
      { toFun := fun t => Classical.choose t.2
        map_one' := embedR'_injective ((hT_spec 1).trans (map_one embedR').symm)
        map_mul' := fun t1 t2 => embedR'_injective ((hT_spec (t1 * t2)).trans
          ((congrArg₂ (· * ·) (hT_spec t1).symm (hT_spec t2).symm).trans (map_mul embedR' _ _).symm))
        map_zero' := embedR'_injective ((hT_spec 0).trans (map_zero embedR').symm)
        map_add' := fun t1 t2 => embedR'_injective ((hT_spec (t1 + t2)).trans
          ((congrArg₂ (· + ·) (hT_spec t1).symm (hT_spec t2).symm).trans (map_add embedR' _ _).symm)) }
    have hj_spec : ∀ t : T, embedR' (jTR' t) = t.1 := hT_spec
    let : Algebra T R' := jTR'.toAlgebra
    have : Algebra.IsIntegral T R' := ⟨fun r => by
      obtain ⟨q, hq_monic, hq_eval⟩ := isIntegral_embedR' r
      refine ⟨q.map (algebraMap R T), hq_monic.map _, ?_⟩
      rw [eval₂_map]; apply embedR'_injective; rw [map_zero, Polynomial.hom_eval₂]
      have hc : embedR'.comp ((algebraMap T R').comp (algebraMap R T)) = algebraMap R (FractionRing R) := by
        ext u; change embedR' (jTR' (algebraMap R T u)) = _; rw [hj_spec]; rfl
      rwa [hc]⟩
    have hP0_ne_P1 : Q0.comap jTR' ≠ Q1.comap jTR' := fun heq => by
      let t0 : T := ⟨embedR' (ιB b0), ⟨ιB b0, by show π (ιB b0) ∈ Tbar; rwa [π_comp_ιB], rfl⟩⟩
      have hjt0 : jTR' t0 = ιB b0 := embedR'_injective (hj_spec t0)
      have hiff : t0 ∈ Q0.comap jTR' ↔ t0 ∈ Q1.comap jTR' := by rw [heq]
      simp only [Ideal.mem_comap, hjt0, Q0, Q1, RingHom.mem_ker, RingHom.comp_apply, π_comp_ιB] at hiff
      rcases f2_cases (ev0_B b0) with h0 | h0 <;> rcases f2_cases (ev1_B b0) with h1 | h1
      · exact hb0_sep (h0.trans h1.symm)
      · exact one_ne_zero (h1.symm.trans (hiff.mp h0))
      · exact one_ne_zero (h0.symm.trans (hiff.mpr h1))
      · exact hb0_sep (h0.trans h1.symm)
    have : IsLocalRing (Localization M) := by
      refine IsLocalRing.of_unique_max_ideal ?_
      have : IsDomain (Localization M) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM_nzd
      obtain ⟨N0, hN0⟩ := Ideal.exists_maximal (Localization M)
      refine ⟨N0, hN0, fun N hN => ?_⟩
      have h_over : ∀ (K : Ideal (Localization M)) [K.IsMaximal],
          ∃ Q' : Ideal R', Q'.IsMaximal ∧ K.comap (algebraMap R' (Localization M)) ≤ Q' ∧
            Q'.comap jTR' = P := fun K hK => by
        let Q := K.comap (algebraMap R' (Localization M))
        have : Q.IsPrime := Ideal.comap_isPrime _ _
        have hQP : Q.comap jTR' ≤ P := fun t ht => by
          by_contra htP
          have hu := IsLocalization.map_units (Localization M) (⟨jTR' t, (hM_iff _).mpr ⟨t, htP, hj_spec t⟩⟩ : M)
          exact hK.ne_top (Ideal.eq_top_of_isUnit_mem K ht hu)
        obtain ⟨Q', hQQ', hQ'prime, hQ'over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P Q hQP
        exact ⟨Q', Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q'
          (by rw [hQ'over]; exact hP_max),
          hQQ', hQ'over⟩
      obtain ⟨Q0', hQ0'm, hN0Q0', hQ0'P⟩ := h_over N0
      obtain ⟨Q1', hQ1'm, hNQ1', hQ1'P⟩ := h_over N
      have hQ'eq : Q0' = Q1' := by
        have := hQ0'm; have := hQ1'm
        rcases maximal_ideal_R'_eq Q0' with rfl | rfl <;>
          rcases maximal_ideal_R'_eq Q1' with rfl | rfl
        · rfl
        · exact absurd (hQ0'P.trans hQ1'P.symm) hP0_ne_P1
        · exact absurd (hQ1'P.trans hQ0'P.symm) hP0_ne_P1
        · rfl
      have hdisj : Disjoint (M : Set R') (Q0' : Set R') := by
        rw [Set.disjoint_left]; intro r hrM hrQ'
        obtain ⟨t, htP, hrt⟩ := (hM_iff r).mp hrM
        have hjt : jTR' t = r := embedR'_injective (by rw [hj_spec, hrt])
        have : t ∈ Q0'.comap jTR' := by rwa [Ideal.mem_comap, hjt]
        rw [hQ0'P] at this; exact htP this
      have hmap_ne_top : Ideal.map (algebraMap R' (Localization M)) Q0' ≠ ⊤ := by
        have := hQ0'm
        have hker : ∃ ψ : R' →+* F2, Q0' = RingHom.ker ψ := by
          rcases maximal_ideal_R'_eq Q0' with rfl | rfl
          · exact ⟨ev0_B.comp π, rfl⟩
          · exact ⟨ev1_B.comp π, rfl⟩
        obtain ⟨ψ, hψ⟩ := hker
        let ψ' : Localization M →+* F2 :=
          IsLocalization.lift (M := M) (g := ψ) fun m =>
            isUnit_iff_ne_zero.mpr fun h0 => Set.disjoint_left.mp hdisj m.2
              (hψ.symm ▸ RingHom.mem_ker.mpr h0)
        intro htop
        have hle : Ideal.map (algebraMap R' (Localization M)) Q0' ≤ RingHom.ker ψ' := by
          rw [Ideal.map_le_iff_le_comap]
          intro r hr; rw [Ideal.mem_comap, RingHom.mem_ker]
          change ψ' (algebraMap R' (Localization M) r) = 0
          rw [IsLocalization.lift_eq]; exact RingHom.mem_ker.mp (hψ ▸ hr)
        have h1 : (1 : Localization M) ∈ RingHom.ker ψ' := hle (htop ▸ Submodule.mem_top)
        rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
      have hN0_le : N0 ≤ Ideal.map (algebraMap R' (Localization M)) Q0' := by
        rw [← IsLocalization.map_under M (Localization M) N0]; exact Ideal.map_mono hN0Q0'
      have hN_le : N ≤ Ideal.map (algebraMap R' (Localization M)) Q0' := by
        rw [← IsLocalization.map_under M (Localization M) N, hQ'eq]; exact Ideal.map_mono hNQ1'
      rw [hN0.eq_of_le hmap_ne_top hN0_le, hN.eq_of_le hmap_ne_top hN_le]
    exact hequiv.symm.isLocalRing
  -- Step D: Minimality of S gives T = S, contradicting Tbar < Sbar
  have hTeqS : T = S := hS_min T hT_uni hTS
  obtain ⟨b, hbS, hbT⟩ := SetLike.not_le_iff_exists.mp hTlt.not_ge
  obtain ⟨r, hrS', rfl⟩ := hbS
  obtain ⟨r0, hr0T', hr0eq⟩ := (hTeqS.symm ▸ hrS' : embedR' r ∈ T)
  exact hbT ((embedR'_injective hr0eq.symm) ▸ hr0T')

end OMA.Aux_mo_216035

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216035.main) :=
  OMA.Aux_mo_216035.disproof_aux

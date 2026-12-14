import OMAStatements.S_mo_167671
import Mathlib

namespace OMA.W232
open OMA.S_mo_167671

def T (c : ℝ) : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ q.2 ≤ c * q.1 ∧ -(c * q.1) ≤ q.2}

lemma two_pts {p u q q' : ℝ × ℝ} {s : ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = s ^ 2)
    (hq : q ∈ RotSquare p u) (hq' : q' ∈ RotSquare p u) :
    (q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2 ≤ 2 * s ^ 2 := by
  obtain ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩ := hq
  obtain ⟨a', b', ha0', ha1', hb0', hb1', rfl⟩ := hq'
  dsimp only
  have e : (p.1 + a * u.1 - b * u.2 - (p.1 + a' * u.1 - b' * u.2)) ^ 2 +
      (p.2 + a * u.2 + b * u.1 - (p.2 + a' * u.2 + b' * u.1)) ^ 2 =
      ((a - a') ^ 2 + (b - b') ^ 2) * s ^ 2 := by rw [← hu]; ring
  have h1 : (a - a') ^ 2 ≤ 1 := by nlinarith
  have h2 : (b - b') ^ 2 ≤ 1 := by nlinarith
  rw [e]
  nlinarith [sq_nonneg s]

lemma dist_le {p u q q' : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s) (hu : u.1 ^ 2 + u.2 ^ 2 = s ^ 2)
    (hq : q ∈ RotSquare p u) (hq' : q' ∈ RotSquare p u) : q.1 - q'.1 ≤ 2 * s := by
  have := two_pts hu hq hq'
  by_contra h
  have h := not_le.mp h
  nlinarith [sq_nonneg (q.2 - q'.2)]

lemma corner {c : ℝ} (_hc : 0 < c) {F : Set (ℝ × ℝ)} (hF : F ⊆ T c) {p u : ℝ × ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hu : u.1 ^ 2 + u.2 ^ 2 = s ^ 2) (hsq : RotSquare p u ⊆ F) :
    ∃ q ∈ F, s ≤ 4 * c * q.1 := by
  have c0 : (p.1 + 0 * u.1 - 0 * u.2, p.2 + 0 * u.2 + 0 * u.1) ∈ F :=
    hsq ⟨0, 0, le_refl _, zero_le_one, le_refl _, zero_le_one, rfl⟩
  have c1 : (p.1 + 1 * u.1 - 0 * u.2, p.2 + 1 * u.2 + 0 * u.1) ∈ F :=
    hsq ⟨1, 0, zero_le_one, le_refl _, le_refl _, zero_le_one, rfl⟩
  have c2 : (p.1 + 0 * u.1 - 1 * u.2, p.2 + 0 * u.2 + 1 * u.1) ∈ F :=
    hsq ⟨0, 1, le_refl _, zero_le_one, zero_le_one, le_refl _, rfl⟩
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have l0 := hcon _ c0
  have l1 := hcon _ c1
  have l2 := hcon _ c2
  have t0 := hF c0
  have t1 := hF c1
  have t2 := hF c2
  simp only [T, Set.mem_ofPred_eq, zero_mul, one_mul, add_zero, sub_zero] at l0 l1 l2 t0 t1 t2
  obtain ⟨-, -, t0a, t0b⟩ := t0
  obtain ⟨-, -, t1a, t1b⟩ := t1
  obtain ⟨-, -, t2a, t2b⟩ := t2
  have hu1 : |u.1| ≤ c * p.1 + c * (p.1 - u.2) := abs_le.2 ⟨by linarith, by linarith⟩
  have hu2 : |u.2| ≤ c * p.1 + c * (p.1 + u.1) := abs_le.2 ⟨by linarith, by linarith⟩
  have hsum : |u.1| + |u.2| < s := by nlinarith
  have h3 : s ^ 2 ≤ (|u.1| + |u.2|) ^ 2 := by
    rw [← hu, add_sq, sq_abs, sq_abs]
    nlinarith [abs_nonneg u.1, abs_nonneg u.2]
  nlinarith [abs_nonneg u.1, abs_nonneg u.2]

lemma fat_small {R : ℝ} (hR : 1 ≤ R) {F : Set (ℝ × ℝ)} (hF : F ⊆ T (1 / (16 * R)))
    (hfat : IsRFat R F) {t t' : ℝ} (ht : (t, 0) ∈ F) (ht' : (t', 0) ∈ F) : t ≤ 2 * t' := by
  obtain ⟨⟨p0, u0, hb⟩, hle⟩ := hfat
  have hc : (0:ℝ) < 1 / (16 * R) := by positivity
  set c : ℝ := 1 / (16 * R) with hcdef
  have hcR : 16 * R * c = 1 := by rw [hcdef]; field_simp
  have hne : {s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ F ⊆ RotSquare p u}.Nonempty :=
    ⟨Real.sqrt (u0.1 ^ 2 + u0.2 ^ 2), Real.sqrt_nonneg _, p0, u0, (Real.sq_sqrt (by positivity)).symm, hb⟩
  have ht0 : 0 ≤ t' := (hF ht').1
  have hmu0 : 0 ≤ minOutSide F := Real.sInf_nonneg (fun x hx => hx.1)
  have h1 : (t - t') / 2 ≤ minOutSide F := by
    apply le_csInf hne
    rintro σ ⟨hσ, p, u, hu, hsub⟩
    have := dist_le hσ hu (hsub ht) (hsub ht')
    dsimp only at this
    linarith
  have h2 : maxInSide F ≤ 4 * c * (t' + 2 * minOutSide F) := by
    apply Real.sSup_le
    · rintro s ⟨hs, p, u, hu, hsub⟩
      obtain ⟨q, hq, hsq⟩ := corner hc hF hs hu hsub
      have h3 : (q.1 - t') / 2 ≤ minOutSide F := by
        apply le_csInf hne
        rintro σ ⟨hσ, p', u', hu', hsub'⟩
        have := dist_le hσ hu' (hsub' hq) (hsub' ht')
        dsimp only at this
        linarith
      have : 4 * c * q.1 ≤ 4 * c * (t' + 2 * minOutSide F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · positivity
  have h4 : R * maxInSide F ≤ R * (4 * c * (t' + 2 * minOutSide F)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : R * (4 * c * (t' + 2 * minOutSide F)) = (t' + 2 * minOutSide F) / 4 := by
    linear_combination ((t' + 2 * minOutSide F) / 4) * hcR
  linarith

lemma main_aux : ¬ (∃ R : ℝ, 1 ≤ R ∧
      ∀ k : ℝ, 1 ≤ k →
        ∀ C : Set (ℝ × ℝ),
          Convex ℝ C → IsSquareBounded C → 0 < maxInSide C →
          minOutSide C / maxInSide C = k * R →
          ∃ F : Fin (Nat.ceil k) → Set (ℝ × ℝ),
            (∀ i, Convex ℝ (F i) ∧ IsRFat R (F i)) ∧
            (⋃ i, F i) = C) := by
  rintro ⟨R, hR, H⟩
  have hc : (0:ℝ) < 1 / (16 * R) := by positivity
  set c : ℝ := 1 / (16 * R) with hcdef
  have hcR : 16 * R * c = 1 := by rw [hcdef]; field_simp
  have hc1 : c ≤ 1 / 16 := by
    rw [hcdef]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have hconv : Convex ℝ (T c) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x1, x2, x3, x4⟩ := hx
    obtain ⟨y1, y2, y3, y4⟩ := hy
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [T, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hbd : T c ⊆ RotSquare (0, -1) (2, 0) := by
    rintro q ⟨q1, q2, q3, q4⟩
    refine ⟨q.1 / 2, (q.2 + 1) / 2, by linarith, by linarith, by nlinarith, by nlinarith, ?_⟩
    ext <;> simp
  have hsqb : IsSquareBounded (T c) := ⟨_, _, hbd⟩
  have hup : ∀ s ∈ {s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ RotSquare p u ⊆ T c}, s ≤ 4 * c := by
    rintro s ⟨hs, p, u, hu, hsub⟩
    obtain ⟨q, hq, hsq⟩ := corner hc (le_refl _) hs hu hsub
    have : q.1 ≤ 1 := hq.2.1
    nlinarith
  have hin : c / 2 ∈ {s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ RotSquare p u ⊆ T c} := by
    refine ⟨by positivity, (1 / 2, -(c / 4)), (c / 2, 0), by norm_num, ?_⟩
    rintro q ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩
    simp only [T, Set.mem_ofPred_eq, mul_zero, sub_zero, add_zero]
    have e1 := mul_nonneg ha0 (mul_nonneg hc.le hc.le)
    have e2 := mul_nonneg hb0 hc.le
    have e3 := mul_nonneg (sub_nonneg.2 hb1) hc.le
    have e4 := mul_nonneg ha0 hc.le
    have e5 := mul_nonneg (sub_nonneg.2 ha1) hc.le
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hmaxpos : 0 < maxInSide (T c) :=
    lt_of_lt_of_le (by positivity) (le_csSup ⟨4 * c, hup⟩ hin)
  have hmaxle : maxInSide (T c) ≤ 4 * c := csSup_le ⟨_, hin⟩ hup
  have hP : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t, 0) ∈ T c := by
    intro t h0 h1
    refine ⟨h0, h1, by dsimp only; positivity, by dsimp only; nlinarith⟩
  have hminge : 1 / 2 ≤ minOutSide (T c) := by
    apply le_csInf
    · exact ⟨2, by norm_num, (0, -1), (2, 0), by norm_num, hbd⟩
    rintro σ ⟨hσ, p, u, hu, hsub⟩
    have := dist_le hσ hu (hsub (hP 1 (by norm_num) (by norm_num))) (hsub (hP 0 (by norm_num) (by norm_num)))
    dsimp only at this
    linarith
  have hRm : R * maxInSide (T c) ≤ minOutSide (T c) := by
    have : R * maxInSide (T c) ≤ R * (4 * c) := mul_le_mul_of_nonneg_left hmaxle (by linarith)
    nlinarith
  have hRpos : 0 < R := by linarith
  obtain ⟨F, hF, hU⟩ := H (minOutSide (T c) / maxInSide (T c) / R)
    (by rw [le_div_iff₀ hRpos, le_div_iff₀ hmaxpos]; linarith) (T c) hconv hsqb hmaxpos
    (by field_simp)
  have hsubF : ∀ i, F i ⊆ T c := fun i => by rw [← hU]; exact Set.subset_iUnion F i
  have hex : ∀ j : ℕ, ∃ i, (((1:ℝ) / 4) ^ j, (0:ℝ)) ∈ F i := by
    intro j
    have : (((1:ℝ) / 4) ^ j, (0:ℝ)) ∈ ⋃ i, F i := by
      rw [hU]; exact hP _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    exact Set.mem_iUnion.1 this
  choose f hf using hex
  obtain ⟨x, y, hxy, hfxy⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ x y : ℕ, x < y → f x = f y → False := by
    intro x y hlt he
    have h1 := hf x
    have h2 := hf y
    rw [he] at h1
    have h3 := fat_small hR (hsubF _) (hF (f y)).2 h1 h2
    have h4 : ((1:ℝ) / 4) ^ y ≤ ((1:ℝ) / 4) ^ (x + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    have h5 : (0:ℝ) < (1 / 4) ^ x := by positivity
    rw [pow_succ] at h4
    linarith
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hfxy
  · exact key y x h hfxy.symm

end OMA.W232

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167671.main) := OMA.W232.main_aux

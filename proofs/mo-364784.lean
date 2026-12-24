import OMAStatements.S_mo_364784
import Mathlib

namespace OMA_H_S

open Polynomial

lemma s5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma irr (p q : ℚ) (h : (p:ℝ) + q * √5 = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · simp_all
  · exact absurd h ((((by norm_num : Irrational √5).ratCast_mul hq).ratCast_add p).ne_zero)

lemma conj (p q : ℚ) (P : ℤ[X]) : ∃ A B : ℚ, ∀ s : ℝ, s ^ 2 = 5 →
    aeval (p + q * s) P = A + B * s := by
  refine P.induction_on (fun a => ⟨a, 0, by simp⟩) ?_ ?_
  · rintro f g ⟨A, B, h⟩ ⟨C, D, h'⟩
    exact ⟨A + C, B + D, fun s hs => by rw [map_add, h s hs, h' s hs]; push_cast; ring⟩
  · rintro n a ⟨A, B, h⟩
    exact ⟨A * p + 5 * B * q, A * q + B * p, fun s hs => by
      rw [pow_succ, ← mul_assoc, map_mul, h s hs, aeval_X]; push_cast
      linear_combination (B * q : ℝ) * hs⟩

lemma ratint (x : ℚ) (y : ℝ) (h : IsIntegral ℤ y) (e : (x:ℝ) = y) : ∃ n : ℤ, x = n := by
  subst e
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algebraMap_iff (x := x) (algebraMap ℚ ℝ).injective).1 h)
  exact ⟨n, by simpa using hn.symm⟩

lemma sq5 (r : ℚ) (k : ℤ) (h : 5 * r ^ 2 = k) : ∃ n : ℤ, r = n := by
  have : (5:ℤ) * r.num ^ 2 = k * r.den ^ 2 := by
    have : (5:ℚ) * r.num ^ 2 = k * r.den ^ 2 := by rw [← h, ← Rat.mul_den_eq_num r]; ring
    exact_mod_cast this
  have : r.den ^ 2 ∣ 5 := by
    exact_mod_cast (Rat.isCoprime_num_den r).symm.pow.dvd_of_dvd_mul_right
      (Dvd.intro_left _ this.symm)
  exact ⟨r.num, (Rat.coe_int_num_of_den_eq_one
    (Nat.isUnit_iff.1 (Nat.prime_five.prime.squarefree _ (by rwa [← sq])))).symm⟩

lemma cl (x : ℝ) (c d : ℤ) (h : x ^ 2 = c * x + d) (y : ℝ) :
    y ∈ Subring.closure {x} ↔ ∃ a b : ℤ, y = a + b * x :=
  ⟨fun hy => by
    refine Subring.closure_induction (fun _ hz => ⟨0, 1, by simp_all⟩) ⟨0, 0, by simp⟩
      ⟨1, 0, by simp⟩ ?_ ?_ ?_ hy
    · rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨e, f, rfl⟩
      exact ⟨a + e, b + f, by push_cast; ring⟩
    · rintro _ _ ⟨a, b, rfl⟩
      exact ⟨-a, -b, by push_cast; ring⟩
    · rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨e, f, rfl⟩
      exact ⟨a * e + b * f * d, a * f + b * e + b * f * c, by
        push_cast; linear_combination (b * f : ℝ) * h⟩,
  by
    rintro ⟨a, b, rfl⟩
    exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) (Subring.subset_closure rfl))⟩

lemma intphi : IsIntegral ℤ ((1 + √5) / 2) := ⟨X ^ 2 - X - 1, by monicity!, by simp⟩

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_364784.main := by
  intro φ α R S K
  dsimp only [φ, α]
  have hR := cl (√5) 0 5 (by simp)
  have hS := cl ((1 + √5) / 2) 1 1 (by push_cast; linear_combination (1 / 4 : ℝ) * s5)
  have hK : ∀ x : ℝ, x ∈ K ↔ ∃ p q : ℚ, x = p + q * √5 := fun x => ⟨fun hx => by
    obtain ⟨_, hy, _, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
    obtain ⟨a, b, rfl⟩ := (hR _).1 hy
    obtain ⟨c, d, rfl⟩ := (hR _).1 hz
    refine ⟨(a * c - 5 * b * d) / (c ^ 2 - 5 * d ^ 2), (b * c - a * d) / (c ^ 2 - 5 * d ^ 2), ?_⟩
    obtain h | h := eq_or_ne ((c:ℝ) - d * √5) 0
    · obtain ⟨h1, h2⟩ := irr c (-d) (by push_cast; linarith)
      simp_all
    · rw [← mul_div_mul_right _ _ h, show ((c:ℝ) + d * √5) * (c - d * √5) = ((c ^ 2 - 5 * d ^ 2 : ℤ) : ℝ) by
        push_cast; linear_combination -(d:ℝ) ^ 2 * s5]
      push_cast
      linear_combination (-(b * d : ℝ) / (c ^ 2 - 5 * d ^ 2)) * s5,
    by
      rintro ⟨p, q, rfl⟩
      exact add_mem (SubfieldClass.ratCast_mem _ _)
        (mul_mem (SubfieldClass.ratCast_mem _ _) (Subfield.subset_closure rfl))⟩
  have hαR : α ∉ R := fun h => by
    obtain ⟨a, b, h⟩ := (hR ((3 + √5) / 2)).1 h
    exact absurd (irr (2 * a - 3) (2 * b - 1) (by push_cast; linear_combination -2 * h)).1
      (by norm_cast; omega)
  have hαS := (hS ((3 + √5) / 2)).2 ⟨1, 1, by push_cast; ring⟩
  have hSint : ∀ z ∈ S, IsIntegral ℤ z := fun z hz => by
    obtain ⟨a, b, rfl⟩ := (hS z).1 hz
    exact (isIntegral_algebraMap (x := a)).add ((isIntegral_algebraMap (x := b)).mul intphi)
  have hRS : R ≤ S :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 ((hS (√5)).2 ⟨-1, 2, by push_cast; ring⟩))
  have hmain : ∀ z ∈ K, IsIntegral ℤ z ↔ z ∈ S := fun z hz => by
    refine ⟨fun hi => ?_, hSint z⟩
    obtain ⟨p, q, rfl⟩ := (hK z).1 hz
    have hc : IsIntegral ℤ ((p:ℝ) + q * -√5) := by
      obtain ⟨P, hm, hP⟩ := hi
      obtain ⟨A, B, h⟩ := conj p q P
      refine ⟨P, hm, ?_⟩
      rw [← Polynomial.aeval_def] at hP ⊢
      rw [h _ s5] at hP
      obtain ⟨rfl, rfl⟩ := irr _ _ hP
      rw [h (-√5) (by rw [neg_sq, s5])]
      simp
    obtain ⟨j, hj⟩ := ratint (5 * (2 * q) ^ 2) _ ((hi.sub hc).pow 2)
      (by push_cast; linear_combination (-4 * q ^ 2 : ℝ) * s5)
    obtain ⟨r, hr⟩ := sq5 _ _ hj
    obtain rfl : q = r / 2 := by linarith
    obtain ⟨k, hk⟩ := ratint (p - r / 2) _ (hi.sub (hSint _ ((hS _).2 ⟨0, r, rfl⟩)))
      (by push_cast; ring)
    obtain rfl : p = k + r / 2 := by linarith
    exact (hS _).2 ⟨k, r, by push_cast; ring⟩
  refine ⟨hR, hS, hK, lt_of_le_of_ne hRS fun h => hαR (h ▸ hαS), fun x hx => ?_,
    ⟨(hR _).2 ⟨3, 1, by simp⟩, (hR _).2 ⟨2, 0, by simp⟩, hαS, hαR, by ring,
      by linear_combination (-1 / 4 : ℝ) * s5, by ring, by linear_combination -s5,
      by norm_num [Real.cos_pi_div_four, div_pow],
      by rw [Real.cos_pi_div_five]; linear_combination (1 / 4 : ℝ) * s5⟩,
    ⟨(hK _).2 ⟨3 / 2, 1 / 2, by push_cast; ring⟩, hSint _ hαS, hαR⟩, hmain, fun z => ?_⟩
  · obtain ⟨a, b, rfl⟩ := (hS x).1 hx
    exact (hK _).2 ⟨a + b / 2, b / 2, by push_cast; ring⟩
  · have : Algebra.IsIntegral ℤ R := ⟨fun x =>
      (isIntegral_algebraMap_iff (B := ℝ) Subtype.val_injective).1 (hSint _ (hRS x.2))⟩
    rw [← hmain _ z.2]
    exact ⟨isIntegral_trans _, IsIntegral.tower_top⟩

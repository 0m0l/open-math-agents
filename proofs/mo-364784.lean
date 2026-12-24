import OMAStatements.S_mo_364784
import Mathlib

namespace OMA_H_S

lemma s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma irr (p q : ℚ) (h : (p:ℝ) + q * Real.sqrt 5 = 0) : p = 0 ∧ q = 0 := by
  have hi : Irrational (Real.sqrt 5) := by
    have : Nat.Prime 5 := by norm_num
    simpa using this.irrational_sqrt
  by_cases hq : q = 0
  · subst hq
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    apply hi
    refine ⟨-p/q, ?_⟩
    have : (q:ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
    linarith

lemma conj (p q : ℚ) (P : Polynomial ℤ) : ∃ A B : ℚ,
    Polynomial.aeval ((p:ℝ) + q * Real.sqrt 5) P = A + B * Real.sqrt 5 ∧
    Polynomial.aeval ((p:ℝ) - q * Real.sqrt 5) P = A - B * Real.sqrt 5 := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨a, 0, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨A, B, h1, h2⟩ := hf
    obtain ⟨C, D, h3, h4⟩ := hg
    refine ⟨A+C, B+D, ?_, ?_⟩
    · rw [map_add, h1, h3]; push_cast; ring
    · rw [map_add, h2, h4]; push_cast; ring
  | monomial n a ih =>
    obtain ⟨A, B, h1, h2⟩ := ih
    refine ⟨A*p + 5*B*q, A*q + B*p, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, map_mul, h1, Polynomial.aeval_X]; push_cast
      linear_combination ((B:ℝ)*q) * s5
    · rw [pow_succ, ← mul_assoc, map_mul, h2, Polynomial.aeval_X]; push_cast
      linear_combination ((B:ℝ)*q) * s5

lemma ratint (x : ℚ) (h : IsIntegral ℤ (x:ℝ)) : ∃ n : ℤ, x = n := by
  have h' : IsIntegral ℤ x := by
    have : IsIntegral ℤ (algebraMap ℚ ℝ x) := by simpa using h
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).1 this
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact ⟨n, by simpa using hn.symm⟩

lemma sq5 (r : ℚ) (k : ℤ) (h : 5 * r^2 = k) : ∃ n : ℤ, r = n := by
  have h1 : (5:ℤ) * r.num^2 = k * (r.den:ℤ)^2 := by
    have : (5:ℚ) * (r.num:ℚ)^2 = k * (r.den:ℚ)^2 := by
      rw [← h, ← Rat.mul_den_eq_num r]; ring
    exact_mod_cast this
  have h2 : (r.den:ℤ)^2 ∣ 5 * r.num^2 := ⟨k, by rw [h1]; ring⟩
  have h3 : IsCoprime ((r.den:ℤ)^2) (r.num^2) :=
    (Rat.isCoprime_num_den r).symm.pow
  have h4 : (r.den:ℤ)^2 ∣ 5 := h3.dvd_of_dvd_mul_right h2
  have h5 : r.den^2 ∣ 5 := by exact_mod_cast h4
  have h6 : r.den = 1 := by
    have hle := Nat.le_of_dvd (by norm_num) h5
    have : r.den ≤ 2 := by nlinarith
    have := r.den_pos
    interval_cases hd : r.den
    · rfl
    · omega
  exact ⟨r.num, (Rat.coe_int_num_of_den_eq_one h6).symm⟩

lemma int5 : IsIntegral ℤ (Real.sqrt 5) := by
  refine ⟨Polynomial.X^2 - Polynomial.C 5, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
  simp [s5]

lemma intphi : IsIntegral ℤ ((1 + Real.sqrt 5)/2) := by
  refine ⟨Polynomial.X^2 - Polynomial.X - 1, by monicity!, ?_⟩
  simp
  try linear_combination (1/4 : ℝ) * s5

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_364784.main := by
  intro φ α R S K
  have h5 := s5
  have hR : ∀ x : ℝ, x ∈ R ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
    intro x
    constructor
    · intro hx
      induction hx using Subring.closure_induction with
      | mem y hy => exact ⟨0, 1, by simp_all⟩
      | zero => exact ⟨0, 0, by simp⟩
      | one => exact ⟨1, 0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, b, rfl⟩ := hy
        obtain ⟨c, d, rfl⟩ := hz
        exact ⟨a+c, b+d, by push_cast; ring⟩
      | neg y _ hy =>
        obtain ⟨a, b, rfl⟩ := hy
        exact ⟨-a, -b, by push_cast; ring⟩
      | mul y z _ _ hy hz =>
        obtain ⟨a, b, rfl⟩ := hy
        obtain ⟨c, d, rfl⟩ := hz
        refine ⟨a*c + 5*b*d, a*d + b*c, ?_⟩
        push_cast; linear_combination ((b:ℝ)*d) * h5
    · rintro ⟨a, b, rfl⟩
      exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) (Subring.subset_closure rfl))
  have hφ2 : φ^2 = φ + 1 := by
    show ((1 + Real.sqrt 5)/2)^2 = (1 + Real.sqrt 5)/2 + 1
    linear_combination (1/4 : ℝ) * h5
  have hS : ∀ x : ℝ, x ∈ S ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * φ := by
    intro x
    constructor
    · intro hx
      induction hx using Subring.closure_induction with
      | mem y hy => exact ⟨0, 1, by simp_all⟩
      | zero => exact ⟨0, 0, by simp⟩
      | one => exact ⟨1, 0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, b, rfl⟩ := hy
        obtain ⟨c, d, rfl⟩ := hz
        exact ⟨a+c, b+d, by push_cast; ring⟩
      | neg y _ hy =>
        obtain ⟨a, b, rfl⟩ := hy
        exact ⟨-a, -b, by push_cast; ring⟩
      | mul y z _ _ hy hz =>
        obtain ⟨a, b, rfl⟩ := hy
        obtain ⟨c, d, rfl⟩ := hz
        refine ⟨a*c + b*d, a*d + b*c + b*d, ?_⟩
        push_cast; linear_combination ((b:ℝ)*d) * hφ2
    · rintro ⟨a, b, rfl⟩
      exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) (Subring.subset_closure rfl))
  have hs5K : Real.sqrt 5 ∈ K := Subfield.subset_closure rfl
  have hQK : ∀ p q : ℚ, (p:ℝ) + q * Real.sqrt 5 ∈ K := fun p q =>
    add_mem (SubfieldClass.ratCast_mem _ _) (mul_mem (SubfieldClass.ratCast_mem _ _) hs5K)
  have hK : ∀ x : ℝ, x ∈ K ↔ ∃ p q : ℚ, x = (p : ℝ) + (q : ℝ) * Real.sqrt 5 := by
    intro x
    constructor
    · intro hx
      induction hx using Subfield.closure_induction with
      | mem y hy => exact ⟨0, 1, by simp_all⟩
      | one => exact ⟨1, 0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, b, rfl⟩ := hy
        obtain ⟨c, d, rfl⟩ := hz
        exact ⟨a+c, b+d, by push_cast; ring⟩
      | neg y _ hy =>
        obtain ⟨a, b, rfl⟩ := hy
        exact ⟨-a, -b, by push_cast; ring⟩
      | inv y _ hy =>
        obtain ⟨a, b, rfl⟩ := hy
        by_cases h0 : (a:ℝ) + b * Real.sqrt 5 = 0
        · exact ⟨0, 0, by simp [h0]⟩
        have hn : a^2 - 5*b^2 ≠ 0 := by
          intro hc
          have hc' : (a:ℝ)^2 - 5*(b:ℝ)^2 = 0 := by exact_mod_cast hc
          have : ((a:ℝ) + b * Real.sqrt 5) * ((a:ℝ) + (-b : ℚ) * Real.sqrt 5) = 0 := by
            push_cast; linear_combination hc' - (b:ℝ)^2 * h5
          rcases mul_eq_zero.1 this with h | h
          · exact h0 h
          · obtain ⟨ha, hb⟩ := irr _ _ h
            apply h0
            have : b = 0 := by linarith
            simp [ha, this]
        refine ⟨a/(a^2-5*b^2), -b/(a^2-5*b^2), ?_⟩
        have hn' : (a:ℝ)^2 - 5*(b:ℝ)^2 ≠ 0 := by exact_mod_cast hn
        apply inv_eq_of_mul_eq_one_right
        have e : ((a:ℝ) + b * Real.sqrt 5) * (((a/(a^2-5*b^2) : ℚ) : ℝ) + ((-b/(a^2-5*b^2) : ℚ) : ℝ) * Real.sqrt 5) = ((a:ℝ)^2 - 5*(b:ℝ)^2) / ((a:ℝ)^2 - 5*(b:ℝ)^2) := by
          push_cast
          linear_combination (-((b:ℝ)*b) / ((a:ℝ)^2 - 5*(b:ℝ)^2)) * h5
        rw [e, div_self hn']
      | mul y z _ _ hy hz =>
        obtain ⟨a, b, rfl⟩ := hy
        obtain ⟨c, d, rfl⟩ := hz
        refine ⟨a*c + 5*b*d, a*d + b*c, ?_⟩
        push_cast; linear_combination ((b:ℝ)*d) * h5
    · rintro ⟨p, q, rfl⟩
      exact hQK p q
  have hαR : α ∉ R := by
    intro h
    obtain ⟨a, b, h⟩ := (hR _).1 h
    have : ((a - 3/2 : ℚ) : ℝ) + ((b - 1/2 : ℚ):ℝ) * Real.sqrt 5 = 0 := by
      change (3 + Real.sqrt 5)/2 = _ at h
      push_cast; linear_combination -h
    obtain ⟨h1, _⟩ := irr _ _ this
    have : (2*a : ℚ) = 3 := by linarith
    have : 2*a = 3 := by exact_mod_cast this
    omega
  have hα1 : α = 1 + φ := by
    show (3 + Real.sqrt 5)/2 = 1 + (1 + Real.sqrt 5)/2
    ring
  have hφS : φ ∈ S := Subring.subset_closure rfl
  have hαS : α ∈ S := hα1 ▸ add_mem (one_mem _) hφS
  have hαK : α ∈ K := by
    have : α = ((3/2 : ℚ):ℝ) + ((1/2 : ℚ):ℝ) * Real.sqrt 5 := by
      show (3 + Real.sqrt 5)/2 = _
      push_cast; ring
    rw [this]; exact hQK _ _
  have hSint : ∀ z ∈ S, IsIntegral ℤ z := by
    intro z hz
    obtain ⟨a, b, rfl⟩ := (hS z).1 hz
    exact (isIntegral_algebraMap (x := a)).add ((isIntegral_algebraMap (x := b)).mul intphi)
  have hmain : ∀ z : ℝ, z ∈ K → (IsIntegral ℤ z ↔ z ∈ S) := by
    intro z hz
    refine ⟨fun hi => ?_, hSint z⟩
    obtain ⟨p, q, rfl⟩ := (hK z).1 hz
    have hc : IsIntegral ℤ ((p:ℝ) - q * Real.sqrt 5) := by
      obtain ⟨P, hm, hP⟩ := hi
      refine ⟨P, hm, ?_⟩
      obtain ⟨A, B, h1, h2⟩ := conj p q P
      rw [← Polynomial.aeval_def] at hP ⊢
      rw [h1] at hP
      obtain ⟨hA, hB⟩ := irr _ _ hP
      rw [h2, hA, hB]; simp
    have t1 : IsIntegral ℤ (((2*p : ℚ)) : ℝ) := by
      have e : (((2*p : ℚ)) : ℝ) = ((p:ℝ) + q * Real.sqrt 5) + ((p:ℝ) - q * Real.sqrt 5) := by
        push_cast; ring
      rw [e]; exact hi.add hc
    have t2 : IsIntegral ℤ (((p^2 - 5*q^2 : ℚ)) : ℝ) := by
      have e : (((p^2 - 5*q^2 : ℚ)) : ℝ) = ((p:ℝ) + q * Real.sqrt 5) * ((p:ℝ) - q * Real.sqrt 5) := by
        push_cast; linear_combination ((q:ℝ)*q) * h5
      rw [e]; exact hi.mul hc
    obtain ⟨m, hm⟩ := ratint _ t1
    obtain ⟨n, hn⟩ := ratint _ t2
    obtain ⟨r, hr⟩ := sq5 (2*q) (m^2 - 4*n) (by
      push_cast; rw [← hm, ← hn]; ring)
    have he : m^2 - 5*r^2 = 4*n := by
      have : (m:ℚ)^2 - 5*(r:ℚ)^2 = 4*n := by rw [← hm, ← hr, ← hn]; ring
      exact_mod_cast this
    have hev : Even (m - r) := by
      have : Even (m^2 - 5*r^2) := ⟨2*n, by rw [he]; ring⟩
      simp [Int.even_sub, Int.even_mul, Int.even_pow, show ¬ Even (5:ℤ) by decide] at this ⊢
      exact this
    obtain ⟨k, hk⟩ := hev
    refine (hS _).2 ⟨k, r, ?_⟩
    have hp : p = (m:ℚ)/2 := by linarith
    have hq : q = (r:ℚ)/2 := by linarith
    have hm' : m = k + k + r := by omega
    subst hp hq hm'
    show _ = (k:ℝ) + r * ((1 + Real.sqrt 5)/2)
    push_cast; ring
  refine ⟨hR, hS, hK, ?_, ?_, ⟨?_, ?_, hαS, hαR, hα1, ?_, ?_, ?_, ?_, ?_⟩, ⟨hαK, hSint _ hαS, hαR⟩, hmain, ?_⟩
  · refine lt_of_le_of_ne ?_ (fun h => hαR (h ▸ hαS))
    refine Subring.closure_le.2 ?_
    rintro x rfl
    refine (hS _).2 ⟨-1, 2, ?_⟩
    show _ = ((-1 : ℤ):ℝ) + ((2:ℤ):ℝ) * ((1 + Real.sqrt 5)/2)
    push_cast; ring
  · intro x hx
    obtain ⟨a, b, rfl⟩ := (hS x).1 hx
    show _ ∈ K
    refine add_mem (intCast_mem K _) (mul_mem (intCast_mem K _) ?_)
    exact div_mem (add_mem (one_mem K) hs5K) (by exact_mod_cast natCast_mem K 2)
  · exact (hR _).2 ⟨3, 1, by simp⟩
  · exact_mod_cast natCast_mem R 2
  · show (3 + Real.sqrt 5)/2 = ((1 + Real.sqrt 5)/2)^2
    linear_combination (-1/4 : ℝ) * h5
  · show _ = 2 * ((3 + Real.sqrt 5)/2)
    ring
  · show 2 * ((3 + Real.sqrt 5)/2) * (3 - Real.sqrt 5) = 4
    linear_combination -h5
  · rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  · rw [Real.cos_pi_div_five]
    show _ = (3 + Real.sqrt 5)/2
    linear_combination (1/4 : ℝ) * h5
  · intro z
    have : Algebra.IsIntegral ℤ R := ⟨fun x => by
      apply (isIntegral_algebraMap_iff (B := ℝ) Subtype.val_injective).1
      obtain ⟨a, b, h⟩ := (hR _).1 x.2
      show IsIntegral ℤ (x:ℝ)
      rw [h]
      exact (isIntegral_algebraMap (x := a)).add ((isIntegral_algebraMap (x := b)).mul int5)⟩
    rw [← hmain _ z.2]
    exact ⟨fun h => isIntegral_trans (A := R) _ h, fun h => h.tower_top⟩

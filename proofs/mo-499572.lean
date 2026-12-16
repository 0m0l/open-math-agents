import OMAStatements.S_mo_499572
import Mathlib

namespace OMA.P_mo_499572
open OMA.S_mo_499572

lemma eqm (a b c d p q r s : ℤ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) = !![p, q; r, s] ↔ a = p ∧ b = q ∧ c = r ∧ d = s := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrFun (congrFun h 0) 0
    · simpa using congrFun (congrFun h 0) 1
    · simpa using congrFun (congrFun h 1) 0
    · simpa using congrFun (congrFun h 1) 1
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma negm (p q r s : ℤ) :
    -(!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℤ) = !![-p, -q; -r, -s] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma form (A : Matrix (Fin 2) (Fin 2) ℤ) : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
  ⟨_, _, _, _, Matrix.eta_fin_two A⟩

lemma rot4_eq : rot4 = !![0, -1; 1, 0] := rfl
lemma rot3_eq : rot3 = !![0, -1; 1, -1] := rfl
lemma rot6_eq : rot6 = !![1, -1; 1, 0] := rfl
lemma rr_eq : reflRect = !![1, 0; 0, -1] := rfl
lemma rh_eq : reflRhomb = !![0, 1; 1, 0] := rfl
lemma rot2_eq : rot2 = !![-1, 0; 0, -1] := by
  rw [rot2, Matrix.one_fin_two, negm, eqm]; norm_num

lemma gl_iff (a b c d : ℤ) :
    IsGL2Z !![a, b; c, d] ↔ (a * d - b * c = 1 ∨ a * d - b * c = -1) := by
  constructor
  · rintro ⟨B, h1, _⟩
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two_of] at this
    exact Int.eq_one_or_neg_one_of_mul_eq_one this
  · intro h
    rcases h with h | h
    · refine ⟨!![d, -b; -c, a], ?_, ?_⟩ <;>
        simp only [Matrix.mul_fin_two, Matrix.one_fin_two, eqm] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨!![-d, b; c, -a], ?_, ?_⟩ <;>
        simp only [Matrix.mul_fin_two, Matrix.one_fin_two, eqm] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma Q1 (a c : ℤ) (h : a * a + c * c = 1 ∨ a * a + c * c = -1) :
    (a = 1 ∧ c = 0) ∨ (a = -1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) ∨ (a = 0 ∧ c = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> rcases h with h | h <;> nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> rcases h with h | h <;> nlinarith [sq_nonneg a, sq_nonneg c]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases a <;> interval_cases c <;> omega

lemma Q2 (a c : ℤ) (h : a * a - a * c + c * c = 1 ∨ a * a - a * c + c * c = -1) :
    (a = 1 ∧ c = 0) ∨ (a = -1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) ∨ (a = 0 ∧ c = -1) ∨
      (a = 1 ∧ c = 1) ∨ (a = -1 ∧ c = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> rcases h with h | h <;>
      nlinarith [sq_nonneg (a - 2 * c), sq_nonneg (2 * a - c), sq_nonneg a, sq_nonneg c]
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> rcases h with h | h <;>
      nlinarith [sq_nonneg (a - 2 * c), sq_nonneg (2 * a - c), sq_nonneg a, sq_nonneg c]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases a <;> interval_cases c <;> omega

lemma Q3 (a d : ℤ) (h : a * d = 1 ∨ a * d = -1) : (a = 1 ∨ a = -1) ∧ (d = 1 ∨ d = -1) := by
  rcases h with h | h
  · exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one h,
      Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h)⟩
  · have h' : a * (-d) = 1 := by linarith
    have h2 : (-d) * a = 1 := by linarith
    refine ⟨Int.eq_one_or_neg_one_of_mul_eq_one h', ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h3 | h3
    · right; linarith
    · left; linarith

lemma Q4 (a b : ℤ) (h : a * a - b * b = 1 ∨ a * a - b * b = -1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have := Q3 (a - b) (a + b) (by
    rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith))
  omega

lemma Q5 (a : ℤ) (h : a * a = 1 ∨ a * a = -1) : a = 1 ∨ a = -1 := (Q3 a a h).1

lemma zb (x : ℚ) (z lo hi : ℤ) (h : x = z) (h1 : (lo : ℚ) < x) (h2 : x < (hi : ℚ)) :
    lo < z ∧ z < hi := by
  subst h
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma part1 :
    (rot2 * rot2 = 1 ∧
      rot4 * rot4 = rot2 ∧ rot4 ^ 4 = 1 ∧
      rot3 ^ 3 = 1 ∧ rot6 ^ 6 = 1 ∧ rot6 * rot6 = rot3 ∧
      reflRect * reflRect = 1 ∧ reflRhomb * reflRhomb = 1 ∧
      reflRect * rot4 * reflRect = -rot4 ∧
      reflRhomb * rot3 * reflRhomb = rot3 * rot3 ∧
      reflRhomb * rot6 * reflRhomb = -rot3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rot2_eq, rot3_eq, rot4_eq, rot6_eq, rr_eq, rh_eq, pow_succ, pow_zero, one_mul,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm] <;> norm_num

lemma c_rot4 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot4 = rot4 * A) ↔ A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 := by
  obtain ⟨a, b, c, d, rfl⟩ := form A
  simp only [rot4_eq, gl_iff,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm]
  constructor
  · rintro ⟨hdet, h1, h2, h3, h4⟩
    have hb : b = -c := by linarith
    have hd : d = a := by linarith
    rw [hb, hd] at hdet
    have q := Q1 a c (by
      rcases hdet with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hb hd <;> norm_num
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

lemma c_rot3 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot3 = rot3 * A) ↔
      A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) := by
  obtain ⟨a, b, c, d, rfl⟩ := form A
  simp only [rot3_eq, gl_iff,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm]
  constructor
  · rintro ⟨hdet, h1, h2, h3, h4⟩
    have hb : b = -c := by linarith
    have hd : d = a - c := by linarith
    rw [hb, hd] at hdet
    have q := Q2 a c (by
      rcases hdet with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      subst hb hd <;> norm_num
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

lemma c_rot6 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot6 = rot6 * A) ↔
      A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) := by
  obtain ⟨a, b, c, d, rfl⟩ := form A
  simp only [rot3_eq, rot6_eq, gl_iff,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm]
  constructor
  · rintro ⟨hdet, h1, h2, h3, h4⟩
    have hb : b = -c := by linarith
    have hd : d = a - c := by linarith
    rw [hb, hd] at hdet
    have q := Q2 a c (by
      rcases hdet with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      subst hb hd <;> norm_num
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

lemma c_rr (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * reflRect = reflRect * A) ↔
      A = 1 ∨ A = -1 ∨ A = reflRect ∨ A = -reflRect := by
  obtain ⟨a, b, c, d, rfl⟩ := form A
  simp only [rr_eq, gl_iff,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm]
  constructor
  · rintro ⟨hdet, h1, h2, h3, h4⟩
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    rw [hb, hc] at hdet
    have q := Q3 a d (by
      rcases hdet with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
    rcases q with ⟨rfl | rfl, rfl | rfl⟩ <;> subst hb hc <;> norm_num
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

lemma c_rh (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * reflRhomb = reflRhomb * A) ↔
      A = 1 ∨ A = -1 ∨ A = reflRhomb ∨ A = -reflRhomb := by
  obtain ⟨a, b, c, d, rfl⟩ := form A
  simp only [rh_eq, gl_iff,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm]
  constructor
  · rintro ⟨hdet, h1, h2, h3, h4⟩
    have hc : c = b := by linarith
    have hd : d = a := by linarith
    rw [hc, hd] at hdet
    have q := Q4 a b (by
      rcases hdet with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hc hd <;> norm_num
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

lemma c_two (A M N : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : (IsGL2Z A ∧ A * M = M * A) → A = 1 ∨ A = -1 ∨ A * N ≠ N * A) :
    (IsGL2Z A ∧ A * M = M * A ∧ A * N = N * A) ↔ A = 1 ∨ A = -1 := by
  constructor
  · rintro ⟨hg, hm, hn⟩
    rcases hM ⟨hg, hm⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hn h
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by simp, by simp⟩, by simp, by simp⟩
    · exact ⟨⟨-1, by simp, by simp⟩, by simp, by simp⟩

lemma c_4r (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot4 = rot4 * A ∧ A * reflRect = reflRect * A) ↔ A = 1 ∨ A = -1 := by
  apply c_two
  intro h
  rcases (c_rot4 A).mp h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right; subst h
    simp only [rot4_eq, rr_eq, Matrix.mul_fin_two, ne_eq, eqm]; norm_num
  · right; right; subst h
    simp only [rot4_eq, rr_eq, negm, Matrix.mul_fin_two, ne_eq, eqm]; norm_num

lemma c_3h (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot3 = rot3 * A ∧ A * reflRhomb = reflRhomb * A) ↔ A = 1 ∨ A = -1 := by
  apply c_two
  intro h
  rcases (c_rot3 A).mp h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  all_goals
    right; right; subst h
    simp only [rot3_eq, rh_eq, negm, Matrix.mul_fin_two, ne_eq, eqm]; norm_num

lemma c_6h (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot6 = rot6 * A ∧ A * reflRhomb = reflRhomb * A) ↔ A = 1 ∨ A = -1 := by
  apply c_two
  intro h
  rcases (c_rot6 A).mp h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  all_goals
    right; right; subst h
    simp only [rot3_eq, rh_eq, negm, Matrix.mul_fin_two, ne_eq, eqm]; norm_num

lemma p3a (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ (A * rot4 = rot4 * A ∨ A * rot4 = (-rot4) * A)) ↔
      A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 ∨
      A = reflRect ∨ A = -reflRect ∨ A = reflRhomb ∨ A = -reflRhomb := by
  obtain ⟨a, b, c, d, rfl⟩ := form A
  simp only [rot4_eq, rr_eq, rh_eq, gl_iff,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm]
  constructor
  · rintro ⟨hdet, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · have hb : b = -c := by linarith
      have hd : d = a := by linarith
      rw [hb, hd] at hdet
      have q := Q1 a c (by
        rcases hdet with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
      rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hb hd <;> norm_num
    · have hc : c = b := by linarith
      have hd : d = -a := by linarith
      rw [hc, hd] at hdet
      have q := Q1 a b (by
        rcases hdet with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
      rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hc hd <;> norm_num
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

lemma p3b (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ (A * rot3 = rot3 * A ∨ A * rot3 = (rot3 * rot3) * A)) ↔
      A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) ∨
      A = reflRhomb ∨ A = -reflRhomb ∨ A = rot3 * reflRhomb ∨ A = -(rot3 * reflRhomb) ∨
      A = rot3 * rot3 * reflRhomb ∨ A = -(rot3 * rot3 * reflRhomb) := by
  obtain ⟨a, b, c, d, rfl⟩ := form A
  simp only [rot3_eq, rh_eq, gl_iff,
      Matrix.one_fin_two, negm, Matrix.mul_fin_two, eqm]
  constructor
  · rintro ⟨hdet, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · have hb : b = -c := by linarith
      have hd : d = a - c := by linarith
      rw [hb, hd] at hdet
      have q := Q2 a c (by
        rcases hdet with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
      rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        subst hb hd <;> norm_num
    · have hb : b = c - a := by linarith
      have hd : d = -a := by linarith
      rw [hb, hd] at hdet
      have q := Q2 a c (by
        rcases hdet with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
      rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        subst hb hd <;> norm_num
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

lemma part4 (t1 t2 : ℚ) (h10 : 0 ≤ t1) (h11 : t1 < 1) (h20 : 0 ≤ t2) (h21 : t2 < 1) :
      ((∃ z1 z2 : ℤ, -2 * t1 = z1 ∧ -2 * t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 0) ∨
        (t1 = 0 ∧ t2 = 1 / 2) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - 2 * t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 3 ∧ t2 = 2 / 3) ∨ (t1 = 2 / 3 ∧ t2 = 1 / 3)) ∧
      ((∃ z1 z2 : ℤ, -t2 = z1 ∧ t1 - t2 = z2) ↔ (t1 = 0 ∧ t2 = 0)) ∧
      ((∃ z2 : ℤ, -2 * t2 = z2) ↔ (t2 = 0 ∨ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, t2 - t1 = z1 ∧ t1 - t2 = z2) ↔ t1 = t2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨z1, z2, e1, e2⟩
    obtain ⟨a1, a2⟩ := zb _ z1 (-2) 1 e1 (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨b1, b2⟩ := zb _ z2 (-2) 1 e2 (by push_cast; linarith) (by push_cast; linarith)
    have c1 : z1 = -1 ∨ z1 = 0 := by omega
    have c2 : z2 = -1 ∨ z2 = 0 := by omega
    rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> push_cast at e1 e2 <;>
      first
        | (left; constructor <;> linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; left; constructor <;> linarith)
        | (right; right; right; constructor <;> linarith)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by norm_num, by norm_num⟩
    · exact ⟨-1, 0, by norm_num, by norm_num⟩
    · exact ⟨0, -1, by norm_num, by norm_num⟩
    · exact ⟨-1, -1, by norm_num, by norm_num⟩
  · rintro ⟨z1, z2, e1, e2⟩
    obtain ⟨a1, a2⟩ := zb _ z1 (-2) 1 e1 (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨b1, b2⟩ := zb _ z2 (-1) 1 e2 (by push_cast; linarith) (by push_cast; linarith)
    have c1 : z1 = -1 ∨ z1 = 0 := by omega
    obtain rfl : z2 = 0 := by omega
    rcases c1 with rfl | rfl <;> push_cast at e1 e2 <;>
      first
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by norm_num, by norm_num⟩
    · exact ⟨-1, 0, by norm_num, by norm_num⟩
  · rintro ⟨z1, z2, e1, e2⟩
    obtain ⟨a1, a2⟩ := zb _ z1 (-2) 1 e1 (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨b1, b2⟩ := zb _ z2 (-2) 1 e2 (by push_cast; linarith) (by push_cast; linarith)
    have c1 : z1 = -1 ∨ z1 = 0 := by omega
    have c2 : z2 = -1 ∨ z2 = 0 := by omega
    rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> push_cast at e1 e2 <;>
      first
        | (exfalso; linarith)
        | (left; constructor <;> linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; constructor <;> linarith)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by norm_num, by norm_num⟩
    · exact ⟨-1, -1, by norm_num, by norm_num⟩
    · exact ⟨-1, 0, by norm_num, by norm_num⟩
  · rintro ⟨z1, z2, e1, e2⟩
    obtain ⟨a1, a2⟩ := zb _ z1 (-1) 1 e1 (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨b1, b2⟩ := zb _ z2 (-1) 1 e2 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl : z1 = 0 := by omega
    obtain rfl : z2 = 0 := by omega
    push_cast at e1 e2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, 0, by norm_num, by norm_num⟩
  · rintro ⟨z2, e2⟩
    obtain ⟨b1, b2⟩ := zb _ z2 (-2) 1 e2 (by push_cast; linarith) (by push_cast; linarith)
    have c2 : z2 = -1 ∨ z2 = 0 := by omega
    rcases c2 with rfl | rfl <;> push_cast at e2
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  · rintro ⟨z1, z2, e1, e2⟩
    obtain ⟨b1, b2⟩ := zb _ z2 (-1) 1 e2 (by push_cast; linarith) (by push_cast; linarith)
    obtain rfl : z2 = 0 := by omega
    push_cast at e2
    linarith
  · rintro rfl
    exact ⟨0, 0, by norm_num, by norm_num⟩

end OMA.P_mo_499572

open OMA.S_mo_499572 OMA.P_mo_499572 in
/-- Write each integer 2x2 matrix in entries; commutation gives linear relations and det = ±1 a small quadratic Diophantine equation solved by bounding; the torus fixed-point parts are integer range checks. -/
theorem OMA.solution : type_of% @OMA.S_mo_499572.main := by
  refine ⟨part1, ⟨?_, c_rot4, c_rot3, c_rot6, c_rr, c_rh, c_4r, c_3h, c_6h⟩, ⟨p3a, p3b⟩, part4⟩
  intro A _
  simp [rot2]

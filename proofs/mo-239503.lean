-- Credit: @zhibuzhibu
import OMAStatements.S_mo_239503

namespace OMA.Work

open Finset OMA.S_mo_239503

def lower (n : ℕ) : Fin 4 → ℕ := ![n - 1, 1, n - 1, 1]

def upper (n : ℕ) : Fin 4 → ℕ := fun _ => n

lemma endpoints (n : ℕ) (hn : 2 ≤ n) :
    ∀ i, 1 ≤ lower n i ∧ lower n i < upper n i ∧ upper n i ≤ n := by
  intro i
  fin_cases i <;> simp [lower, upper] <;> omega

lemma box_card (n : ℕ) (hn : 2 ≤ n) :
    (box (lower n) (upper n)).card = 4 * n ^ 2 := by
  have hs : n + 1 - (n - 1) = 2 := by omega
  simp [OMA.S_mo_239503.box, lower, upper, Nat.card_Icc, hs]
  <;> ring

lemma sol_card_lower (n : ℕ) (hn : 2 ≤ n) :
    n ^ 2 ≤ (sol n (lower n) (upper n)).card := by
  let s : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ({n} ×ˢ Icc 1 n) ×ˢ ({n} ×ˢ Icc 1 n)
  have hsub : s ⊆ sol n (lower n) (upper n) := by
    rintro ⟨⟨x, u⟩, ⟨y, v⟩⟩ h
    simp only [s, mem_product, mem_singleton, mem_Icc] at h
    rcases h with ⟨⟨hx, hu⟩, hy, hv⟩
    subst x
    subst y
    apply mem_filter.mpr
    constructor
    · simp [OMA.S_mo_239503.box, lower, upper, hu, hv]
    · change n * u % n = n * v % n
      simp
  have hc : s.card = n ^ 2 := by
    simp [s, Nat.card_Icc, pow_two]
  rw [← hc]
  exact card_le_card hsub

lemma composite (t : ℕ) (ht : 3 ≤ t) : ¬ (t ^ 4).Prime := by
  intro hp
  have ht2 : 1 < t ^ 2 := by nlinarith
  have hlt : t ^ 2 < t ^ 4 := by
    calc
      t ^ 2 = t ^ 2 * 1 := by omega
      _ < t ^ 2 * t ^ 2 := mul_lt_mul_of_pos_left ht2 (by positivity)
      _ = t ^ 4 := by ring
  have hd : t ^ 2 ∣ t ^ 4 := ⟨t ^ 2, by ring⟩
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

lemma consequence (C : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (h : |((sol n (lower n) (upper n)).card : ℝ) -
        ((box (lower n) (upper n)).card : ℝ) / n| ≤
      C * Real.sqrt ((box (lower n) (upper n)).card : ℝ) * (Real.log n) ^ 2) :
    (n : ℝ) - 4 ≤ 2 * C * (Real.log n) ^ 2 := by
  have hb : ((box (lower n) (upper n)).card : ℝ) = 4 * (n : ℝ) ^ 2 := by
    exact_mod_cast box_card n hn
  have hs : (n : ℝ) ^ 2 ≤ ((sol n (lower n) (upper n)).card : ℝ) := by
    exact_mod_cast sol_card_lower n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt : Real.sqrt (4 * (n : ℝ) ^ 2) = 2 * (n : ℝ) := by
    rw [show 4 * (n : ℝ) ^ 2 = (2 * (n : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hb, hsqrt] at h
  have hdiv : 4 * (n : ℝ) ^ 2 / n = 4 * (n : ℝ) := by
    field_simp
    <;> ring
  rw [hdiv] at h
  have hdiff : (n : ℝ) ^ 2 - 4 * (n : ℝ) ≤
      C * (2 * (n : ℝ)) * (Real.log n) ^ 2 := by
    have habs := le_abs_self
      (((sol n (lower n) (upper n)).card : ℝ) - 4 * (n : ℝ))
    linarith
  nlinarith only [hdiff, hnpos]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239503.main) := by
  intro h
  rcases h with ⟨C, n₀, hC⟩
  let D : ℝ := max C 0
  have hD : 0 ≤ D := le_max_right C 0
  have hCD : C ≤ D := le_max_left C 0
  obtain ⟨t, ht⟩ := exists_nat_gt (max (32 * D + 3) (n₀ : ℝ))
  have htbig : 32 * D + 3 < (t : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) ht
  have hn₀t : n₀ ≤ t := by
    have hh : (n₀ : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) ht
    exact_mod_cast le_of_lt hh
  have ht3 : 3 ≤ t := by
    have hh : (3 : ℝ) < t := by linarith
    exact_mod_cast le_of_lt hh
  let n : ℕ := t ^ 4
  have htn : t ≤ n := Nat.le_self_pow (by decide) t
  have hn2 : 2 ≤ n := le_trans (by omega : 2 ≤ t) htn
  have hh := hC n (le_trans hn₀t htn) hn2 (OMA.Work.composite t ht3)
    (OMA.Work.lower n) (OMA.Work.upper n) (OMA.Work.endpoints n hn2)
  have hineq := OMA.Work.consequence C n hn2 hh
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlogt0 : 0 ≤ Real.log (t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hlogt : Real.log (t : ℝ) ≤ t := by
    have hh := Real.log_le_sub_one_of_pos htpos
    linarith
  have hlogn : Real.log (n : ℝ) = 4 * Real.log (t : ℝ) := by
    simp [n, Real.log_pow]
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := by rw [hlogn]; positivity
  have hlognle : Real.log (n : ℝ) ≤ 4 * (t : ℝ) := by rw [hlogn]; linarith
  have hlogsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (t : ℝ) ^ 2 := by nlinarith
  have hbound : 2 * C * (Real.log (n : ℝ)) ^ 2 ≤ 32 * D * (t : ℝ) ^ 2 := by
    calc
      _ ≤ 2 * D * (Real.log (n : ℝ)) ^ 2 := by gcongr
      _ ≤ 2 * D * (16 * (t : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have ht3r : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have htsq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((t : ℝ) - 1)]
  have hcoef : 32 * D + 3 < (t : ℝ) ^ 2 := lt_of_lt_of_le htbig htsq
  have hmul : (32 * D + 3) * (t : ℝ) ^ 2 < (t : ℝ) ^ 2 * (t : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos htpos)
  have hncast : (n : ℝ) = (t : ℝ) ^ 4 := by simp [n]
  have hexpr : 32 * D * (t : ℝ) ^ 2 < (n : ℝ) - 4 := by
    rw [hncast]
    nlinarith
  linarith

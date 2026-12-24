import OMAStatements.S_mo_503622
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_503622 Filter

def Approx (f : ℤ → ℤ) (a : ℝ) : Prop := ∃ C : ℝ, ∀ n : ℤ, |(f n : ℝ) - a * n| ≤ C

lemma nonpos_of_bdd {a C : ℝ} (h : ∀ n : ℕ, a * n ≤ C) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  obtain ⟨n, hn⟩ := exists_nat_gt (C / a)
  rw [div_lt_iff₀ ha] at hn
  nlinarith [h n]

lemma slope_of_approx {f : ℤ → ℤ} {a : ℝ} (h : Approx f a) : IsSlope f := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * C)
  refine ⟨N, fun m n => ?_⟩
  have h1 := abs_le.1 (hC (m + n))
  have h2 := abs_le.1 (hC m)
  have h3 := abs_le.1 (hC n)
  have : |((f (m + n) - f m - f n : ℤ) : ℝ)| ≤ N := by
    push_cast at *
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact_mod_cast this

lemma tendsto_of_approx {f : ℤ → ℤ} {a : ℝ} (h : Approx f a) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds a) := by
  obtain ⟨C, hC⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hC n
  push_cast at h1
  have : (f n : ℝ) / n - a = (f n - a * n) / n := by field_simp
  rw [this, Real.norm_eq_abs, abs_div, abs_of_pos hn']
  gcongr

lemma growth {f : ℤ → ℤ} {C : ℕ} (hC : ∀ m n : ℤ, |f (m + n) - f m - f n| ≤ C) (n : ℕ) :
    |f n| ≤ n * (|f 1| + C) + C := by
  induction n with
  | zero =>
    have := hC 0 0
    simp only [add_zero, sub_self, zero_sub, abs_neg] at this
    simpa using this
  | succ k ih =>
    have h1 := abs_le.1 (hC k 1)
    have h2 := abs_le.1 ih
    have h3 := abs_le.1 (le_refl |f 1|)
    push_cast
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma upper {f : ℤ → ℤ} {C : ℕ} (hC : ∀ m n : ℤ, |f (m + n) - f m - f n| ≤ C) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds a) ∧
      ∀ n : ℕ, a * n ≤ f n + C := by
  have hs : Subadditive (fun n : ℕ => (f n : ℝ) + C) := by
    intro m n
    have h1 := (abs_le.1 (hC m n)).2
    have h2 : ((f (m + n) - f m - f n : ℤ) : ℝ) ≤ C := by exact_mod_cast h1
    push_cast at *
    linarith
  have hb : BddBelow (Set.range fun n : ℕ => ((f n : ℝ) + C) / n) := by
    refine ⟨-(|(f 1 : ℝ)| + C), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (0 : ℝ) ≤ |(f 1 : ℝ)| := abs_nonneg _
      have h2 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
      simp only [Nat.cast_zero, div_zero]
      linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := (abs_le.1 (growth hC n)).1
    have h2 : ((-(n * (|f 1| + C) + C) : ℤ) : ℝ) ≤ f n := by exact_mod_cast h1
    push_cast at h2
    show _ ≤ ((f n : ℝ) + C) / n
    rw [le_div_iff₀ hn']
    linarith
  refine ⟨hs.lim, ?_, fun n => ?_⟩
  · have h1 := (hs.tendsto_lim hb).sub (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ))
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    ring
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := (abs_le.1 (growth hC 0)).1
      have h2 : ((-((0:ℕ) * (|f 1| + C) + C) : ℤ) : ℝ) ≤ f (0:ℕ) := by exact_mod_cast this
      push_cast at *
      linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := hs.lim_le_div hb hn.ne'
    rwa [le_div_iff₀ hn'] at this

lemma upper_neg {f : ℤ → ℤ} {C : ℕ} (hC : ∀ m n : ℤ, |f (m + n) - f m - f n| ≤ C) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => -((f n : ℝ) / (n : ℝ))) atTop (nhds b) ∧
      ∀ n : ℕ, b * n ≤ -f n + C := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℤ, ∀ n, g n = -f n := ⟨_, fun _ => rfl⟩
  have hC2 : ∀ m n : ℤ, |g (m + n) - g m - g n| ≤ C := by
    intro m n
    have h := abs_le.1 (hC m n)
    rw [hg, hg, hg, abs_le]
    constructor <;> linarith [h.1, h.2]
  obtain ⟨b, hb, hb'⟩ := upper hC2
  refine ⟨b, hb.congr fun n => ?_, fun n => ?_⟩
  · rw [hg, Int.cast_neg, neg_div]
  · have := hb' n
    rwa [hg, Int.cast_neg] at this

lemma approx_of_slope {f : ℤ → ℤ} (h : IsSlope f) : ∃ a, Approx f a := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨a, ha, ha'⟩ := upper hC
  obtain ⟨b, hb, hb'⟩ := upper_neg hC
  have hab : b = -a := tendsto_nhds_unique hb ha.neg
  subst hab
  refine ⟨a, 3 * C, fun n => ?_⟩
  have h0 := hC 0 0
  simp only [add_zero, sub_self, zero_sub, abs_neg] at h0
  have h0' : |(f 0 : ℝ)| ≤ C := by exact_mod_cast h0
  have h0'' := abs_le.1 h0'
  have hCn : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  obtain ⟨k, hk⟩ := n.eq_nat_or_neg
  have h1 := ha' k
  have h2 := hb' k
  rcases hk with rfl | rfl
  · rw [Int.cast_natCast, abs_le]
    constructor <;> linarith
  · have h3 := hC k (-k)
    rw [add_neg_cancel] at h3
    have h4 : |((f 0 - f k - f (-k) : ℤ) : ℝ)| ≤ C := by exact_mod_cast h3
    rw [Int.cast_sub, Int.cast_sub] at h4
    have h5 := abs_le.1 h4
    rw [Int.cast_neg, Int.cast_natCast, abs_le]
    constructor <;> linarith [h0''.1, h0''.2, h5.1, h5.2]

lemma approx_add {f g : ℤ → ℤ} {a b : ℝ} (hf : Approx f a) (hg : Approx g b) :
    Approx (fun n => f n + g n) (a + b) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun n => ?_⟩
  have h1 := abs_le.1 (hC n)
  have h2 := abs_le.1 (hD n)
  push_cast
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma approx_neg {f : ℤ → ℤ} {a : ℝ} (hf : Approx f a) : Approx (fun n => -f n) (-a) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun n => ?_⟩
  have h1 := abs_le.1 (hC n)
  push_cast
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

lemma approx_comp {f g : ℤ → ℤ} {a b : ℝ} (hf : Approx f a) (hg : Approx g b) :
    Approx (fun n => f (g n)) (a * b) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + |a| * D, fun n => ?_⟩
  have h : (f (g n) : ℝ) - a * b * n = (f (g n) - a * g n) + a * (g n - b * n) := by ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add (hC _) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hD n) (abs_nonneg a)

lemma approx_floor (a : ℝ) : Approx (fun n => ⌊a * n⌋) a := by
  refine ⟨1, fun n => ?_⟩
  have h1 := Int.floor_le (a * n)
  have h2 := Int.lt_floor_add_one (a * n)
  rw [abs_le]
  constructor <;> linarith

lemma approx_unique {f : ℤ → ℤ} {a b : ℝ} (h : Approx f a) (h' : Approx f b) : a = b :=
  tendsto_nhds_unique (tendsto_of_approx h) (tendsto_of_approx h')

lemma le_iff {f g : ℤ → ℤ} {a b : ℝ} (hf : Approx f a) (hg : Approx g b) :
    a ≤ b ↔ ∃ C : ℕ, ∀ n : ℕ, f n - g n ≤ C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  constructor
  · intro hab
    obtain ⟨N, hN⟩ := exists_nat_ge (C + D)
    refine ⟨N, fun n => ?_⟩
    have h1 := (abs_le.1 (hC n)).2
    have h2 := (abs_le.1 (hD n)).1
    have h3 : a * (n : ℝ) ≤ b * n := by gcongr
    have : ((f n - g n : ℤ) : ℝ) ≤ N := by
      push_cast at *
      linarith
    exact_mod_cast this
  · rintro ⟨N, hN⟩
    refine sub_nonpos.1 (nonpos_of_bdd (C := N + C + D) fun n => ?_)
    have h1 := (abs_le.1 (hC n)).1
    have h2 := (abs_le.1 (hD n)).2
    have h3 : ((f n - g n : ℤ) : ℝ) ≤ N := by exact_mod_cast hN n
    push_cast at *
    linarith

lemma eq_iff {f g : ℤ → ℤ} {a b : ℝ} (hf : Approx f a) (hg : Approx g b) :
    a = b ↔ SlopeEq f g := by
  constructor
  · rintro rfl
    obtain ⟨C, hC⟩ := hf
    obtain ⟨D, hD⟩ := hg
    obtain ⟨N, hN⟩ := exists_nat_ge (C + D)
    refine ⟨N, fun n => ?_⟩
    have h1 := abs_le.1 (hC n)
    have h2 := abs_le.1 (hD n)
    have : |((f n - g n : ℤ) : ℝ)| ≤ N := by
      push_cast
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact_mod_cast this
  · rintro ⟨N, hN⟩
    refine le_antisymm ((le_iff hf hg).2 ⟨N, fun n => (abs_le.1 (hN n)).2⟩)
      ((le_iff hg hf).2 ⟨N, fun n => ?_⟩)
    linarith [(abs_le.1 (hN n)).1]

lemma approx_zero : Approx (fun _ => 0) 0 := ⟨0, fun n => by simp⟩

lemma approx_id : Approx (fun n => n) 1 := ⟨0, fun n => by simp⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_503622.main := by
  refine ⟨slope_of_approx approx_zero, slope_of_approx approx_id, fun f g hf hg => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := approx_of_slope hf
    obtain ⟨b, hb⟩ := approx_of_slope hg
    exact ⟨slope_of_approx (approx_add ha hb), slope_of_approx (approx_neg ha),
      slope_of_approx (approx_comp ha hb)⟩
  · choose φ hφ using fun f : {f : ℤ → ℤ // OMA.S_mo_503622.IsSlope f} => approx_of_slope f.2
    refine ⟨φ, fun f => tendsto_of_approx (hφ f), fun a => ?_, fun f g => eq_iff (hφ f) (hφ g),
      fun f g h H => ?_, fun f g h H => ?_, fun f H => ?_, fun f H => ?_,
      fun f g => le_iff (hφ f) (hφ g)⟩
    · exact ⟨⟨_, slope_of_approx (approx_floor a)⟩, approx_unique (hφ _) (approx_floor a)⟩
    · have := hφ h
      rw [funext H] at this
      exact approx_unique this (approx_add (hφ f) (hφ g))
    · have := hφ h
      rw [funext H] at this
      exact approx_unique this (approx_comp (hφ f) (hφ g))
    · have := hφ f
      rw [funext H] at this
      exact approx_unique this approx_zero
    · have := hφ f
      rw [funext H] at this
      exact approx_unique this approx_id

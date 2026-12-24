import OMAStatements.S_mo_147366
import Mathlib

namespace OMA_H_S
open OMA.S_mo_147366
variable {K : Type} [Field K]

noncomputable def sm (c : K) (j : ℤ) : K →ₗ[K] (ℤ →₀ K) :=
  LinearMap.toSpanSingleton K (ℤ →₀ K) (Finsupp.single j c)

noncomputable def W : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) :=
  Finsupp.lsum K fun m => LinearMap.toSpanSingleton K _
    (Finsupp.lsum K fun n => sm ((m : K) - (n : K)) (m+n))

noncomputable def Z : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] K :=
  Finsupp.lsum K fun m => LinearMap.toSpanSingleton K _
    (Finsupp.lsum K fun n => LinearMap.toSpanSingleton K K (virCocycle m n))

lemma W_eq (a b : ℤ →₀ K) : wittBracket a b = W a b := by
  simp only [wittBracket, W, Finsupp.lsum_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [sm, LinearMap.toSpanSingleton_apply, Finsupp.smul_single, smul_eq_mul]
  congr 1; ring

lemma Z_eq (a b : ℤ →₀ K) : virCentral a b = Z a b := by
  simp only [virCentral, Z, Finsupp.lsum_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [smul_eq_mul]; ring

lemma W_s (m n : ℤ) (x y : K) :
    W (Finsupp.single m x) (Finsupp.single n y) = Finsupp.single (m+n) (((m:K)-n)*x*y) := by
  simp only [W, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, sm, Finsupp.smul_single, smul_eq_mul]
  congr 1; ring

lemma Z_s (m n : ℤ) (x y : K) :
    Z (Finsupp.single m x) (Finsupp.single n y) = virCocycle m n * x * y := by
  simp [Z]; ring

lemma coc_skew (m n : ℤ) : virCocycle (K := K) m n = - virCocycle n m := by
  unfold virCocycle
  by_cases h : m + n = 0
  · have h' : n + m = 0 := by omega
    have : n = -m := by omega
    subst this
    simp [h']
    ring
  · have h' : ¬ n + m = 0 := by omega
    simp [h, h']

lemma coc_cyc [CharZero K] (m n k : ℤ) :
    ((n : K) - k) * virCocycle m (n+k) + ((k:K) - m) * virCocycle n (k+m)
      + ((m:K) - n) * virCocycle k (m+n) = 0 := by
  unfold virCocycle
  by_cases h : m + n + k = 0
  · have h1 : m + (n+k) = 0 := by omega
    have h2 : n + (k+m) = 0 := by omega
    have h3 : k + (m+n) = 0 := by omega
    have : k = -m-n := by omega
    subst this
    rw [if_pos h1, if_pos h2, if_pos h3]; push_cast; ring
  · have h1 : ¬ m + (n+k) = 0 := by omega
    have h2 : ¬ n + (k+m) = 0 := by omega
    have h3 : ¬ k + (m+n) = 0 := by omega
    simp [h1, h2, h3]

lemma W_skew (a b : ℤ →₀ K) : W a b = - W b a := by
  have : (W : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) + (W : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)).flip = 0 := by
    refine Finsupp.lhom_ext fun m x => Finsupp.lhom_ext fun n y => ?_
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply, W_s]
    rw [add_comm n m, ← Finsupp.single_add]
    rw [Finsupp.single_eq_zero]
    ring
  have := LinearMap.congr_fun (LinearMap.congr_fun this a) b
  exact eq_neg_of_add_eq_zero_left (by simpa using this)

lemma W_self (a : ℤ →₀ K) [CharZero K] : W a a = 0 ∧ True := by
  refine ⟨?_, trivial⟩
  have h2 : (2:K) • W a a = 0 := by
    rw [two_smul]; nth_rewrite 1 [W_skew a a]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma Z_skew (a b : ℤ →₀ K) : Z a b = - Z b a := by
  have : (Z : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] K) + (Z : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] K).flip = 0 := by
    refine Finsupp.lhom_ext fun m x => Finsupp.lhom_ext fun n y => ?_
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply, Z_s]
    rw [coc_skew m n]; ring
  have := LinearMap.congr_fun (LinearMap.congr_fun this a) b
  exact eq_neg_of_add_eq_zero_left (by simpa using this)

lemma jac (a b c : ℤ →₀ K) [CharZero K] :
    W a (W b c) + W b (W c a) + W c (W a b) = 0 ∧
    Z a (W b c) + Z b (W c a) + Z c (W a b) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    constructor
    · have := congrArg₂ (· + ·) hf.1 hg.1
      simp only [add_zero] at this
      rw [← this]; simp only [map_add, LinearMap.add_apply]; abel
    · have := congrArg₂ (· + ·) hf.2 hg.2
      simp only [add_zero] at this
      rw [← this]; simp only [map_add, LinearMap.add_apply]; abel
  | single m x =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      constructor
      · have := congrArg₂ (· + ·) hf.1 hg.1
        simp only [add_zero] at this
        rw [← this]; simp only [map_add, LinearMap.add_apply]; abel
      · have := congrArg₂ (· + ·) hf.2 hg.2
        simp only [add_zero] at this
        rw [← this]; simp only [map_add, LinearMap.add_apply]; abel
    | single n y =>
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        constructor
        · have := congrArg₂ (· + ·) hf.1 hg.1
          simp only [add_zero] at this
          rw [← this]; simp only [map_add, LinearMap.add_apply]; abel
        · have := congrArg₂ (· + ·) hf.2 hg.2
          simp only [add_zero] at this
          rw [← this]; simp only [map_add, LinearMap.add_apply]; abel
      | single k z =>
        simp only [W_s, Z_s]
        constructor
        · have e1 : n + (k + m) = m + (n+k) := by ring
          have e2 : k + (m + n) = m + (n+k) := by ring
          rw [e1, e2, ← Finsupp.single_add, ← Finsupp.single_add]
          rw [Finsupp.single_eq_zero]
          push_cast; ring
        · linear_combination (x*y*z) * coc_cyc (K := K) m n k

end OMA_H_S

open OMA.S_mo_147366 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_147366.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      refine Prod.ext ?_ ?_
      · simp only [virBracket, W_eq]; exact (W_self u.1).1
      · simp only [virBracket, Z_eq]
        have h := Z_skew u.1 u.1
        have h2 : (2:K) * Z u.1 u.1 = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · intro u v
      refine Prod.ext ?_ ?_
      · simp only [virBracket, W_eq, Prod.fst_neg]; exact W_skew _ _
      · simp only [virBracket, Z_eq, Prod.snd_neg]; exact Z_skew _ _
    · intro u v w
      refine Prod.ext ?_ ?_
      · simp only [virBracket, W_eq, Prod.fst_add, Prod.fst_zero]; exact (jac _ _ _).1
      · simp only [virBracket, W_eq, Z_eq, Prod.snd_add, Prod.snd_zero]; exact (jac _ _ _).2
    · intro u v w
      refine Prod.ext ?_ ?_ <;> simp [virBracket, W_eq, Z_eq]
    · intro c u v
      refine Prod.ext ?_ ?_ <;> simp [virBracket, W_eq, Z_eq]
    · intro m n
      refine Prod.ext ?_ ?_
      · simp [virBracket, W_eq, genL, genC, W_s]
      · simp [virBracket, Z_eq, genL, genC, Z_s]
    · intro u
      refine Prod.ext ?_ ?_ <;> simp [virBracket, W_eq, Z_eq, genC]
    · intro u v; rfl
  · intro K _ _
    refine ⟨⟨?_, coc_skew, coc_cyc⟩, ?_, ?_⟩
    · intro m n h; simp [virCocycle, h]
    · rintro ⟨f, hf⟩
      have h1 := hf 1 (-1)
      have h2 := hf 2 (-2)
      norm_num [virCocycle] at h1 h2
      rw [h1] at h2
      norm_num at h2
    · intro ψ ⟨hs, hk, hc⟩
      obtain ⟨g, hg⟩ : ∃ g : ℤ → K, g = fun m => ψ m (-m) := ⟨_, rfl⟩
      obtain ⟨lam, hlam⟩ : ∃ l : K, l = 2 * g 2 - 4 * g 1 := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : K, b = g 1 / 2 := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : ℤ → K, d = fun m : ℤ => g m - lam * (((m:K)^3 - m)/12) - (2*(m:K)) * b := ⟨_, rfl⟩
      have godd : ∀ m, g (-m) = - g m := by
        intro m; simp only [hg, neg_neg]; rw [hk]
      have dodd : ∀ m, d (-m) = - d m := by
        intro m; simp only [hd, godd]; push_cast; ring
      have d0 : d 0 = 0 := by
        have h := dodd 0
        rw [neg_zero] at h
        have : (2:K) * d 0 = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      have d1 : d 1 = 0 := by
        simp only [hd, hb]; push_cast; ring
      have d2 : d 2 = 0 := by
        simp only [hd, hb, hlam]; push_cast; ring
      have hrec : ∀ n : ℤ, ((n:K) - 1) * d (n+1) = ((n:K)+2) * d n := by
        intro n
        have h := hc 1 n (-n-1)
        have e1 : n + (-n-1) = -1 := by ring
        have e2 : -n-1 + 1 = -n := by ring
        have e3 : (1:ℤ) + n = -(-n-1) := by ring
        have e4 : -n-1 = -(n+1) := by ring
        rw [e1, e2, e3, e4, neg_neg] at h
        have a1 : ψ 1 (-1) = g 1 := by simp [hg]
        have a2 : ψ n (-n) = g n := by simp [hg]
        have a3 : ψ (-(n+1)) (n+1) = - g (n+1) := by
          rw [hk]; simp [hg]
        rw [a1, a2, a3] at h
        simp only [hd, hb]
        push_cast at h ⊢
        linear_combination h
      have dn : ∀ n : ℕ, d n = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          match n, ih with
          | 0, _ => simpa using d0
          | 1, _ => simpa using d1
          | 2, _ => simpa using d2
          | (j+3), ih =>
            have h := hrec ((j+2 : ℕ) : ℤ)
            rw [ih (j+2) (by omega), mul_zero] at h
            have hne : ((((j+2 : ℕ) : ℤ)) : K) - 1 ≠ 0 := by
              have : ((((j+2 : ℕ) : ℤ)) : K) - 1 = ((j+1 : ℕ) : K) := by push_cast; ring
              rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
            have := (mul_eq_zero.mp h).resolve_left hne
            have e : ((j+3 : ℕ) : ℤ) = ((j+2 : ℕ) : ℤ) + 1 := by push_cast; ring
            rw [e]; exact this
      have dz : ∀ m : ℤ, d m = 0 := by
        intro m
        obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
        · exact dn n
        · rw [dodd, dn, neg_zero]
      refine ⟨lam, fun s => if s = 0 then b else 0, fun m n => ?_⟩
      by_cases h : m + n = 0
      · have : n = -m := by omega
        subst this
        have h1 := dz m
        simp only [hd] at h1
        have a : ψ m (-m) = g m := by simp [hg]
        simp only [virCocycle, add_neg_cancel, if_true, a]
        push_cast
        linear_combination h1
      · simp [hs m n h, virCocycle, h]
  · intro K V _ _ _ _ L C hL hC v c h hv h0 n
    have h1 : C (L n v) = c • L n v := by
      have := LinearMap.congr_fun (hC n) v
      simp only [Module.End.mul_apply] at this
      rw [this, hv, map_smul]
    refine ⟨h1, ?_⟩
    have h2 := LinearMap.congr_fun (hL 0 n) v
    have e : virCocycle (K := K) 0 n = 0 := by
      unfold virCocycle
      split <;> simp
    simp only [LinearMap.sub_apply, Module.End.mul_apply, e, zero_smul, add_zero, zero_add,
      LinearMap.smul_apply, h0, map_smul, Int.cast_zero, zero_sub] at h2
    rw [sub_eq_iff_eq_add] at h2
    rw [h2, sub_smul, neg_smul]; abel
  · intro K _ _
    have q : ∀ m : ℕ, 2 ≤ m → (2:ℚ) ≤ m := fun m hm => by exact_mod_cast hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x c hx hx1
      have hp : x * (x+1) ≠ 0 := mul_ne_zero hx hx1
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hp]
      constructor <;> intro h <;> linear_combination h
    · intro c; ring
    · intro c
      have : (c - 1) ^ 2 - 4 * (c - 1) * 6 = (c - 1) * (c - 25) := by ring
      rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · intro m hm
      have := q m hm
      have hp : (0:ℚ) < (m:ℚ) * (m+1) := by positivity
      constructor
      · rw [sub_nonneg, div_le_one hp]; nlinarith
      · have : (0:ℚ) < 6 / ((m:ℚ) * (m+1)) := by positivity
        linarith
    · intro x c hx hx2
      have hp : x * (x+2) ≠ 0 := mul_ne_zero hx hx2
      have e : (3/2 : K) * (1 - 8 / (x * (x + 2))) = (3 * (x*(x+2)) - 24) / (2 * (x*(x+2))) := by
        field_simp
        ring
      rw [e, eq_div_iff (mul_ne_zero two_ne_zero hp)]
      constructor <;> intro h <;> linear_combination h
    · intro c; ring
    · intro c
      have : (2 * (2 * c - 3)) ^ 2 - 4 * (2 * c - 3) * 24 = 16 * ((c - 3 / 2) * (c - 27 / 2)) := by ring
      have h16 : (16:K) ≠ 0 := by norm_num
      rw [this, mul_eq_zero, or_iff_right h16, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · intro m hm
      have := q m hm
      have hp : (0:ℚ) < (m:ℚ) * (m+2) := by positivity
      have h1 : 8 / ((m:ℚ) * (m+2)) ≤ 1 := by rw [div_le_one hp]; nlinarith
      have h2 : (0:ℚ) < 8 / ((m:ℚ) * (m+2)) := by positivity
      constructor <;> linarith

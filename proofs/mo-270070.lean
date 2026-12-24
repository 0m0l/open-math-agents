import OMAStatements.S_mo_270070
import Mathlib
-- ID: mo-270070
-- UTC: 2026-12-23T22:06:50Z
-- SHA: 02a9e44a55618b1b920953541c0b09f00936e23f
-- Local statement commit: e85de4b515c9243056f186943f70f69136cf217d
-- Model: GPT-6

open PowerSeries OMA.S_mo_270070.SectionsMO

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_270070.main := by
  classical
  intro N
  have hc (P : Graph N → Prop) : cut P = flags P := by
    ext x
    constructor
    · rintro ⟨⟨a,b,c,_⟩,s⟩
      refine ⟨a,b,c,?_⟩
      intro R h
      by_contra hn
      exact h ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => a i)).mp s R
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    · rintro ⟨a,b,c,d⟩
      refine ⟨⟨a,b,c,fun _ _ => trivial⟩, Finset.sum_eq_zero ?_⟩
      intro R h
      by_contra hn
      exact (Finset.mem_filter.mp h).2 (d R hn)
  have monoB (i j : ℕ) (h : i ≤ j) : block N i ⊆ block N j := by
    rintro ⟨a,b⟩
    simp only [block, Set.mem_ofPred_eq]
    omega
  have hb (k n : ℕ) (hk : 0 < k) (_ : k ≤ N) (_ : 0 < n) (hn : n ≤ N) :
      block N k ⊂ block N n ↔ k < n := by
    constructor
    · intro h
      exact lt_of_not_ge (fun e => h.2 (monoB n k e))
    · intro h
      refine ⟨monoB k n h.le, ?_⟩
      intro e
      have hh := @e (⟨0, by omega⟩, ⟨k, by omega⟩) (Or.inr ⟨by exact hk.trans h, h⟩)
      simp [block, Fin.ext_iff] at hh
      omega
  refine ⟨hc _, hc _, hc _, hc _, ?_, hb, ?_⟩
  · rw [hc, hc]
    rintro x ⟨a,b,c,d⟩
    refine ⟨a,b,c,?_⟩
    intro R hr
    obtain ⟨k,_,_,rfl⟩ := d R hr
    unfold nc
    simp only [block, Set.mem_ofPred_eq]
    refine ⟨⟨fun i => Or.inl rfl, ?_, ?_⟩, ?_⟩
    · grind
    · grind
    · intro i j l m hij hjl hlm
      have := (hij.trans hjl).ne
      have := (hjl.trans hlm).ne
      grind
  intro f hf ha
  let inst : Invertible (coeff 1 f) := invertibleOfNonzero ha
  refine ⟨f.substInv, constantCoeff_substInv f, subst_substInv_left f hf,
    subst_substInv_right f hf, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hs := coeff_subst' (HasSubst.of_constantCoeff_zero hf) f.substInv n
    rw [subst_substInv_left f hf, coeff_X, finsum_eq_sum_of_support_subset _
      (s := Finset.range (n+1))] at hs
    · rw [Finset.sum_range_succ] at hs
      simp only [smul_eq_mul] at hs
      have diag : coeff n (f ^ n) = (coeff 1 f) ^ n := by
        obtain ⟨q,hq⟩ := X_dvd_iff.mpr hf
        rw [hq, mul_pow, show coeff n (X ^ n * q ^ n) = constantCoeff (q ^ n) by
          simpa using coeff_X_pow_mul (q ^ n) n 0, map_pow]
        simp
      rw [diag] at hs
      rw [paths, eq_div_iff (pow_ne_zero n ha)]
      have ht : (if n = 1 then (1:ℚ) else 0) =
          (if n = 1 then (1:ℚ) else 0) * n.factorial := by
        split <;> simp_all only [Nat.factorial_one, Nat.cast_one, mul_one, zero_mul]
      conv_rhs => lhs; rw [ht, hs]
      rw [add_mul, Finset.sum_mul]
      rw [eq_sub_iff_add_eq, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have h := Finset.mem_range.mp hk
        rw [dif_pos h]
        by_cases hp : 0 < k
        · rw [if_pos ⟨hp, (hb k n hp (by omega) (by omega) hn).mpr h⟩,
            ← ih k h (by omega), mul_div_cancel_left₀ _ (by positivity)]
        · have : k = 0 := by omega
          subst k
          simp
      · ring
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra! h
      apply hk
      have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k) n (by omega)
      simp [hz]

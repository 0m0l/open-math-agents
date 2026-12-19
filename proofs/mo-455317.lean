import OMAStatements.S_mo_455317
import Mathlib.Tactic

open OMA.S_mo_455317

theorem W18N_inv {K : Type} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (c x y : K) (hc : c = 1 ∨ c = ω ∨ c = ω ^ 2) (h1 : c * x = y) (h2 : c * y = x) : x = y := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hne : (3 : K) ≠ 0 := by norm_num
  rcases hc with hc | hc | hc <;> rw [hc] at h1 h2
  · rw [one_mul] at h1; exact h1
  · have hω2 : ω ^ 2 - 1 ≠ 0 := by
      intro h
      apply hne
      have : ω = -2 := by linear_combination hω - h
      rw [this] at h; linear_combination h
    have hx : (ω ^ 2 - 1) * x = 0 := by rw [← h1] at h2; linear_combination h2
    have hx0 := (mul_eq_zero.mp hx).resolve_left hω2
    rw [← h1, hx0, mul_zero]
  · have hω1 : ω - 1 ≠ 0 := by
      intro h
      apply hne
      have : ω = 1 := by linear_combination h
      rw [this] at hω; linear_combination hω
    have hx : (ω - 1) * x = 0 := by
      rw [← h1] at h2; linear_combination h2 - x * ω * h3
    have hx0 := (mul_eq_zero.mp hx).resolve_left hω1
    rw [← h1, hx0, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_455317.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ I ω hI hω
    have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
    have h2I : (2 : K) * I ≠ 0 := mul_ne_zero two_ne_zero hI0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [FermatCurve, DiagConic, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨by linear_combination hp, by linear_combination hp + (ω ^ 3 + 1) * p.1 ^ 6 * h3,
        by linear_combination hp + (ω ^ 3 + 1) * p.2 ^ 6 * h3, ?_, ?_⟩
      · rw [mul_pow, h3, one_mul]
      · rw [mul_pow, h3, one_mul]
    · intro p hp
      simp only [FermatCurve, DiagConic, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨by linear_combination hp, by linear_combination hp, by linear_combination hp, ?_, ?_⟩
      · rw [neg_sq]
      · rw [neg_sq]
    · intro t ht
      refine ⟨?_, ?_, ?_⟩
      · simp only [DiagConic, conicParam, Set.mem_ofPred_eq]
        field_simp
        linear_combination ((t ^ 2 - 1) ^ 2 + 4 * t ^ 2) * hI
      · intro h
        have h1 := congrArg Prod.fst h
        simp only [conicParam] at h1
        field_simp at h1
        apply h2I
        linear_combination (-I) * h1
      · simp only [conicParam]
        have hden : I - I * (t ^ 2 - 1) / (t ^ 2 + 1) = 2 * I / (t ^ 2 + 1) := by
          field_simp; ring
        rw [hden]
        field_simp
    · intro p hp hne
      simp only [DiagConic, Set.mem_ofPred_eq] at hp
      have hp1 : I - p.1 ≠ 0 := by
        intro h
        apply hne
        have e1 : p.1 = I := by linear_combination -h
        have e2 : p.2 ^ 2 = 0 := by rw [e1] at hp; linear_combination hp - hI
        exact Prod.ext e1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e2)
      have hq : 1 + I * p.1 ≠ 0 := by
        intro h
        apply hp1
        linear_combination I * h - p.1 * hI
      have hs : (p.2 / (I - p.1)) ^ 2 + 1 = -2 * (1 + I * p.1) / (I - p.1) ^ 2 := by
        field_simp
        linear_combination hp + hI
      refine ⟨?_, ?_⟩
      · rw [hs]
        exact div_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero 2 hp1)
      · simp only [conicParam]
        rw [hs]
        refine Prod.ext ?_ ?_
        · simp only
          field_simp
          linear_combination (-I) * hp + (I - 2 * p.1) * hI
        · simp only
          field_simp
          linear_combination (-p.2) * hI
  · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
    · intro K _ _ ω hω a b p q
      dsimp only
      intro h1 h2
      have hc : ∀ a : ZMod 3, ω ^ a.val = 1 ∨ ω ^ a.val = ω ∨ ω ^ a.val = ω ^ 2 := by
        intro a
        fin_cases a
        · left; show ω ^ 0 = 1; exact pow_zero ω
        · right; left; show ω ^ 1 = ω; exact pow_one ω
        · right; right; rfl
      have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.snd h1
      have e3 := congrArg Prod.fst h2
      have e4 := congrArg Prod.snd h2
      simp only at e1 e2 e3 e4
      exact Prod.ext (W18N_inv ω hω _ _ _ (hc a) e1 e3) (W18N_inv ω hω _ _ _ (hc b) e2 e4)
    · intro K _ ω h3 i j hij
      rw [ZMod.natCast_eq_zero_iff] at hij
      obtain ⟨k, hk⟩ := hij
      refine ⟨by omega, ⟨k - 1, by omega⟩, fun x1 x2 => ?_⟩
      calc (ω * x1) ^ i * (ω * x2) ^ j * (ω * ω) = ω ^ (i + j + 2) * (x1 ^ i * x2 ^ j) := by ring
        _ = x1 ^ i * x2 ^ j := by rw [hk, pow_mul, h3, one_pow, one_mul]
    · intro K _ ω h3 i j hij s1 s2
      rw [ZMod.natCast_eq_zero_iff] at hij
      obtain ⟨k, hk⟩ := hij
      calc (ω * s1) ^ i * (ω ^ 2 * s2) ^ j * (ω * ω ^ 2)
          = ω ^ (i + 2 * j + 3) * (s1 ^ i * s2 ^ j) := by ring
        _ = s1 ^ i * s2 ^ j := by
          rw [show i + 2 * j + 3 = 3 * (k + 1) by omega, pow_mul, h3, one_pow, one_mul]
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro K _ _ s0 s1 s2 h0 h1 h2
      have h0' : (s2 - s0) ^ 2 + s1 ^ 2 = 0 := h0
      have h1' : (s2 + s0) ^ 2 - s1 ^ 2 = 0 := h1
      have h2' : s2 * s0 = 0 := h2
      have hA2 : 2 * (s2 + s0) ^ 2 = 0 := by linear_combination h0' + h1' + 4 * h2'
      have hsum : s2 + s0 = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hA2).resolve_left two_ne_zero)
      have hs0 : s0 ^ 2 = 0 := by linear_combination -h2' + s0 * hsum
      have hs0' : s0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs0
      have hs2 : s2 = 0 := by linear_combination hsum - hs0'
      have hs1 : s1 ^ 2 = 0 := by linear_combination -h1' + (s2 + s0) * hsum
      exact ⟨hs0', pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs1, hs2⟩
    · intro K _ _ I hI p1 p2 hp1 hp2
      simp only [FermatCurve, Set.mem_ofPred_eq] at hp1 hp2
      simp only [enriquesFactor]
      refine ⟨by ring, by ring, by ring, by linear_combination hp1 + hp2, by linear_combination hp1,
        by linear_combination hp1, by linear_combination hp1, by linear_combination hp1, ?_⟩
      intro t1 t2 ht1 ht2 e1 e2
      simp only [conicParam, Prod.mk.injEq] at e1 e2
      obtain ⟨ex1, ey1⟩ := e1
      obtain ⟨ex2, ey2⟩ := e2
      have hB : (t1 * t2 - 1) ^ 2 + (t1 + t2) ^ 2 = (t1 ^ 2 + 1) * (t2 ^ 2 + 1) := by ring
      refine ⟨?_, ?_, ?_⟩
      · show (p1.1 * p2.1) ^ 2 * ((t1 * t2 - 1) ^ 2 + (t1 + t2) ^ 2) =
          -((t1 * t2 + 1) ^ 2 - (t1 + t2) ^ 2)
        rw [mul_pow, ex1, ex2, hB]
        field_simp
        linear_combination ((t1 ^ 2 - 1) * (t2 ^ 2 - 1)) * hI
      · show (p1.2 * p2.2) ^ 2 * ((t1 * t2 - 1) ^ 2 + (t1 + t2) ^ 2) = -4 * (t1 * t2 * 1)
        rw [mul_pow, ey1, ey2, hB]
        field_simp
        linear_combination (4 * t1 * t2) * hI
      · show (p1.1 ^ 2 * p2.1 ^ 2 + p1.2 ^ 2 * p2.2 ^ 2 + 1) *
          ((t1 * t2 - 1) ^ 2 + (t1 + t2) ^ 2) = 2 * (t1 - t2) ^ 2
        rw [ex1, ex2, ey1, ey2, hB]
        field_simp
        linear_combination ((t1 ^ 2 - 1) * (t2 ^ 2 - 1) + 4 * t1 * t2) * hI

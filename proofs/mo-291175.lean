import OMAStatements.S_mo_291175
import Mathlib

open OMA.S_mo_291175

namespace OMA.P_mo_291175

lemma natChoose_eq : ∀ n k : Nat, natChoose n k = Nat.choose n k
  | _, 0 => by simp [natChoose]
  | 0, _ + 1 => by simp [natChoose]
  | n + 1, k + 1 => by
    simp only [natChoose, Nat.choose_succ_succ]
    rw [natChoose_eq n k, natChoose_eq n (k + 1)]

lemma toPrime {p : Nat} (h : IsPrimeNat p) : Nat.Prime p := Nat.prime_def.mpr h

lemma toPrimeInt {p : Nat} (h : IsPrimeNat p) : Prime (p : Int) :=
  Nat.prime_iff_prime_int.mp (toPrime h)

lemma neg_one_ne {m : Int} (hm : 3 ≤ m) : (-1 : Int) % m ≠ 1 % m := by
  intro h
  have h2 : m ∣ 1 - (-1) := Int.ModEq.dvd h
  have : m ≤ 2 := Int.le_of_dvd (by norm_num) (by simpa using h2)
  omega

lemma mtrans {n a b c : Int} (h : a ≡ b [ZMOD n]) (e : b = c) : a % n = c % n := e ▸ h

end OMA.P_mo_291175

open OMA.P_mo_291175 in
theorem OMA.solution : type_of% @OMA.S_mo_291175.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have pp := toPrime hp
    have h2 := pp.two_le
    simp only [cyclotomicShiftCoeff, natChoose_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.sub_add_cancel (by omega), Nat.choose_self]
    · intro j hj
      exact pp.dvd_choose_self (by omega) hj
    · simp
    · simp only [zero_add, Nat.choose_one_right]
      intro h
      have := Nat.le_of_dvd (by omega) h
      have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  · intro p l hp hl hpl
    have pp := toPrime hp
    have pl := toPrime hl
    have hcop : Nat.Coprime p l := (Nat.coprime_primes pp pl).mpr hpl
    refine ⟨?_, ?_⟩
    · intro h
      rcases hl.2 p h with h1 | h1
      · have := pp.two_le; omega
      · exact hpl h1
    · have hg : Int.gcd (l : Int) (p : Int) = 1 := by
        rw [Int.gcd_natCast_natCast]; exact hcop.symm
      have he := Int.gcd_eq_gcd_ab (l : Int) (p : Int)
      rw [hg] at he
      refine ⟨Int.gcdA (l : Int) (p : Int), ?_⟩
      apply Int.ModEq.symm
      apply (Int.modEq_iff_dvd).mpr
      exact ⟨-(Int.gcdB (l : Int) (p : Int)), by push_cast at he; linarith⟩
  · intro p n hp hn h3
    have hm : (3 : Int) ≤ ((p ^ n : Nat) : Int) := by exact_mod_cast h3
    refine ⟨by norm_num, neg_one_ne hm, ?_⟩
    intro M hdet hM
    obtain ⟨a, b, c, d⟩ := M
    simp only [mat2Mod, mat2Id, Prod.mk.injEq] at hM
    obtain ⟨ha, hb, hc, hd⟩ := hM
    simp only [mat2Det] at hdet
    have e1 : (a * d - b * c) ≡ 1 * 1 - 0 * 0 [ZMOD ((p ^ n : Nat) : Int)] :=
      Int.ModEq.sub (Int.ModEq.mul ha hd) (Int.ModEq.mul hb hc)
    apply neg_one_ne hm
    rw [← hdet]
    exact mtrans e1 (by ring)
  · intro p hp h3 u hu
    have pi := toPrimeInt hp
    have hpos : (0 : Int) < p := by exact_mod_cast (by omega : 0 < p)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mat2Det, ordInertiaMat, mat2Mod]
      have : (u % (p:Int) * (1 % (p:Int)) - 0 % (p:Int) * (0 % (p:Int))) ≡ u * 1 - 0 * 0 [ZMOD p] :=
        Int.ModEq.sub (Int.ModEq.mul (Int.mod_modEq _ _) (Int.mod_modEq _ _))
          (Int.ModEq.mul (Int.mod_modEq _ _) (Int.mod_modEq _ _))
      exact mtrans this (by ring)
    · intro x y
      simp only [mat2Act, ordInertiaMat, mat2Mod, Prod.mk.injEq]
      have e2 : (0 % (p:Int) * x + 1 % (p:Int) * y) % p = y % p := by
        have : (0 % (p:Int) * x + 1 % (p:Int) * y) ≡ 0 * x + 1 * y [ZMOD p] :=
          Int.ModEq.add (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
            (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
        exact mtrans this (by ring)
      have e1 : (u % (p:Int) * x + 0 % (p:Int) * y) % p = (u * x) % p := by
        have : (u % (p:Int) * x + 0 % (p:Int) * y) ≡ u * x + 0 * y [ZMOD p] :=
          Int.ModEq.add (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
            (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
        exact mtrans this (by ring)
      rw [e1, e2]
      have hu' : ¬ (p : Int) ∣ (u - 1) := by
        intro h
        exact hu (Int.ModEq.symm ((Int.modEq_iff_dvd).mpr (by simpa using h)))
      constructor
      · rintro ⟨h, -⟩
        have : (p:Int) ∣ x - u * x := (Int.modEq_iff_dvd).mp h
        have : (p:Int) ∣ (u - 1) * x := by
          have e : (u - 1) * x = -(x - u * x) := by ring
          rw [e]; exact dvd_neg.mpr this
        rcases pi.dvd_or_dvd this with h' | h'
        · exact absurd h' hu'
        · exact h'
      · intro h
        refine ⟨?_, rfl⟩
        apply (Int.modEq_iff_dvd).mpr
        have : x - u * x = (1 - u) * x := by ring
        rw [this]
        exact Dvd.dvd.mul_left h _
    · simp [mat2Act, ordInertiaMat, mat2Mod]
    · simp only [mat2Act, ordInertiaMat, mat2Mod, Prod.mk.injEq, not_and]
      intro h
      apply hu
      simpa using h
  · intro p hp a b hirr
    have pi := toPrimeInt hp
    refine ⟨?_, ?_⟩
    · simp only [mat2Det, ssInertiaMat, mat2Mod]
      have : (0 % (p:Int) * (a % (p:Int)) - (-b) % (p:Int) * (1 % (p:Int))) ≡ 0 * a - (-b) * 1 [ZMOD p] :=
        Int.ModEq.sub (Int.ModEq.mul (Int.mod_modEq _ _) (Int.mod_modEq _ _))
          (Int.ModEq.mul (Int.mod_modEq _ _) (Int.mod_modEq _ _))
      exact mtrans this (by ring)
    · intro x y
      simp only [mat2Act, ssInertiaMat, mat2Mod, Prod.mk.injEq]
      have e1 : (0 % (p:Int) * x + (-b) % (p:Int) * y) % p = (-b * y) % p := by
        have : (0 % (p:Int) * x + (-b) % (p:Int) * y) ≡ 0 * x + (-b) * y [ZMOD p] :=
          Int.ModEq.add (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
            (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
        exact mtrans this (by ring)
      have e2 : (1 % (p:Int) * x + a % (p:Int) * y) % p = (x + a * y) % p := by
        have : (1 % (p:Int) * x + a % (p:Int) * y) ≡ 1 * x + a * y [ZMOD p] :=
          Int.ModEq.add (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
            (Int.ModEq.mul_right _ (Int.mod_modEq _ _))
        exact mtrans this (by ring)
      rw [e1, e2]
      constructor
      · rintro ⟨h1, h2⟩
        have d1 : (p:Int) ∣ x - (-b * y) := (Int.modEq_iff_dvd).mp h1
        have d2 : (p:Int) ∣ y - (x + a * y) := (Int.modEq_iff_dvd).mp h2
        have d3 : (p:Int) ∣ y * (1 * 1 - a * 1 + b) := by
          have e : y * (1 * 1 - a * 1 + b) = (x - (-b * y)) + (y - (x + a * y)) := by ring
          rw [e]; exact dvd_add d1 d2
        rcases pi.dvd_or_dvd d3 with hy | hy
        · refine ⟨?_, hy⟩
          have : x = (x - (-b * y)) + (-b) * y := by ring
          rw [this]
          exact dvd_add d1 (Dvd.dvd.mul_left hy _)
        · exact absurd hy (hirr 1)
      · rintro ⟨hx, hy⟩
        constructor
        · apply (Int.modEq_iff_dvd).mpr
          exact dvd_sub hx (Dvd.dvd.mul_left hy _)
        · apply (Int.modEq_iff_dvd).mpr
          exact dvd_sub hy (dvd_add hx (Dvd.dvd.mul_left hy _))
  · refine ⟨?_, ?_, ?_⟩
    · intro t h
      have h' := Int.emod_emod_of_dvd t (dvd_refl (3:Int))
      have : (t * t - 0 * t + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd h
      have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hr with hr | hr | hr <;>
        simp [Int.add_emod, Int.sub_emod, Int.mul_emod, hr] at this
    · intro t h
      have : (t * t - 0 * t + 2) % 5 = 0 := Int.emod_eq_zero_of_dvd h
      have hr : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
      rcases hr with hr | hr | hr | hr | hr <;>
        simp [Int.add_emod, Int.sub_emod, Int.mul_emod, hr] at this
    · intro t h
      have : (t * t - 0 * t + 1) % 7 = 0 := Int.emod_eq_zero_of_dvd h
      have hr : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨ t % 7 = 5 ∨
          t % 7 = 6 := by omega
      rcases hr with hr | hr | hr | hr | hr | hr | hr <;>
        simp [Int.add_emod, Int.sub_emod, Int.mul_emod, hr] at this
  · intro p hp a
    have pi := toPrimeInt hp
    have key : ∀ x : Int, frobPoly p a x = x * (x - a) + p := by
      intro x; simp only [frobPoly]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [key]
      simp
    · intro ha
      refine ⟨by rw [key]; simp, by rw [key]; simp, ?_, ?_⟩
      · intro h
        apply ha
        exact Int.dvd_of_emod_eq_zero (by simpa using h)
      · intro x hx
        rw [key] at hx
        have : (p:Int) ∣ x * (x - a) := (dvd_add_left (dvd_refl _)).mp hx
        exact pi.dvd_or_dvd this
    · intro ha x
      rw [key]
      constructor
      · intro hx
        have : (p:Int) ∣ x * (x - a) := (dvd_add_left (dvd_refl _)).mp hx
        rcases pi.dvd_or_dvd this with h | h
        · exact h
        · have : x = (x - a) + a := by ring
          rw [this]; exact dvd_add h ha
      · intro hx
        exact dvd_add (Dvd.dvd.mul_right hx _) (dvd_refl _)
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      first
      | decide
      | (simp only [weierstrassD]; norm_num)

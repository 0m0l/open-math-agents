import OMAReductions.R_oeis_a059044_R1
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.PrimeCounting

open scoped Nat BigOperators

theorem OMA.solution : OMA.R_oeis_a059044_R1.H2 := by
  classical
  intro L hL
  let F := L.factorial
  let B := (L - 1) * F
  have hF : 0 < F := Nat.factorial_pos _
  let p (j : ℕ) := Nat.nth Nat.Prime (B + L + j)
  have hp (j : ℕ) : (p j).Prime := Nat.prime_nth_prime _
  have hpB (j : ℕ) : B < p j := by
    have h := Nat.add_two_le_nth_prime (B + L + j)
    dsimp [p]
    omega
  have hpL (j : ℕ) : L < p j := by
    have h := Nat.add_two_le_nth_prime (B + L + j)
    dsimp [p]
    omega
  have pinj : Function.Injective p := by
    intro j k eq
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq
    omega
  let T := (Finset.range (B + 1)).filter (fun j => ¬ F ∣ j)
  let S := insert 0 T
  let m (j : ℕ) := if j = 0 then F else p j
  let r (j : ℕ) := if j = 0 then 1 else p j - j
  have mpos (j : ℕ) : 0 < m j := by
    by_cases hj : j = 0
    · simpa [m, hj] using hF
    · simpa [m, hj] using (hp j).pos
  have cop : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime m) := by
    intro j _ k _ hjk
    change (m j).Coprime (m k)
    by_cases hj : j = 0
    · have hk : k ≠ 0 := by omega
      simpa [m, hj, hk] using ((hp k).coprime_factorial_of_lt (hpL k)).symm
    · by_cases hk : k = 0
      · simpa [m, hj, hk] using (hp j).coprime_factorial_of_lt (hpL j)
      · simpa [m, hj, hk] using
          (hp j).coprime_iff_not_dvd.mpr (fun h =>
            hjk (pinj ((Nat.prime_dvd_prime_iff_eq (hp j) (hp k)).mp h)))
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset r m S (fun j _ => (mpos j).ne') cop
  have ha0 : a ≡ 1 [MOD F] := by
    simpa [m, r] using ha 0 (Finset.mem_insert_self _ _)
  let M := ∏ j ∈ S, m j
  have dvdM {j : ℕ} (hj : j ∈ S) : m j ∣ M := Finset.dvd_prod_of_mem m hj
  have dm0 : F ∣ M := by
    simpa [m] using dvdM (Finset.mem_insert_self 0 T)
  refine ⟨a, M, Finset.prod_pos (fun j _ => mpos j), ?_, ?_, ?_⟩
  · intro q hq hqL
    exact (hq.dvd_factorial.mpr hqL).trans dm0
  · intro q hq hqM i hi hbad
    obtain ⟨j, hj, hd⟩ := (hq.prime.dvd_finsetProd_iff m).mp hqM
    by_cases hj0 : j = 0
    · have hdF : q ∣ F := by simpa [m, hj0] using hd
      have he := (ha0.of_dvd hdF).add (hdF.trans (dvd_mul_left F i)).modEq_zero_nat
      have he' : a + i * F ≡ 1 [MOD q] := by simpa using he
      have hq1 : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp (he'.symm.trans hbad.modEq_zero_nat)
      exact hq.not_dvd_one hq1
    · have hjT : j ∈ T := (Finset.mem_insert.mp hj).resolve_left hj0
      have hji := Finset.mem_filter.mp hjT
      have hjB : j ≤ B := by have := Finset.mem_range.mp hji.1; omega
      have hqj : q = p j := (Nat.prime_dvd_prime_iff_eq hq (hp j)).mp (by simpa [m, hj0] using hd)
      subst q
      have hsum : a + j ≡ 0 [MOD p j] := by
        have hs : a ≡ p j - j [MOD p j] := by simpa [m, r, hj0] using ha j hj
        have e : p j - j + j = p j := Nat.sub_add_cancel (by have := hpB j; omega)
        exact (e ▸ hs.add_right j).trans Nat.modulus_modEq_zero
      have hiB : i * F ≤ B := Nat.mul_le_mul_right _ (by omega)
      have hn : i * F ≡ j [MOD p j] :=
        Nat.ModEq.add_left_cancel' a ((hbad.modEq_zero_nat).trans hsum.symm)
      have he : i * F = j := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (hiB.trans_lt (hpB j)),
          Nat.mod_eq_of_lt (hjB.trans_lt (hpB j))] using hn
      exact hji.2 (he ▸ dvd_mul_left F i)
  · intro j hjB hjF
    change j ≤ B at hjB
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hjF (dvd_zero _)
    have hj : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjF⟩)
    have hs : a ≡ p j - j [MOD p j] := by simpa [m, r, hj0] using ha j hj
    have e : p j - j + j = p j := Nat.sub_add_cancel (by have := hpB j; omega)
    have hsum := hs.add_right j
    rw [e] at hsum
    exact ⟨p j, hp j, by simpa [m, hj0] using dvdM hj,
      Nat.modEq_zero_iff_dvd.mp (hsum.trans Nat.modulus_modEq_zero)⟩

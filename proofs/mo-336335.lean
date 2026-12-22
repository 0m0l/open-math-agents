import OMAStatements.S_mo_336335
import Mathlib

open Matrix OMA.S_mo_336335

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := by
  classical
  intro H
  obtain ⟨C,P,hC,h⟩ := H 2
  obtain ⟨k : ℕ,hk⟩ := exists_nat_gt C
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (P+k+1)
  obtain ⟨q,hq,hqq⟩ := Nat.exists_infinite_primes (p+1)
  have hpq : p ≠ q := by omega
  have cop := (Nat.coprime_primes hpp hqq).2 hpq
  have bez := Nat.gcd_eq_gcd_ab p q
  rw [cop.gcd_eq_one] at bez
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![(p:ℤ), -Nat.gcdB p q; (q:ℤ), Nat.gcdA p q]
  have hd : A.det = 1 := by
    simp [A, Matrix.det_fin_two]
    push_cast at bez
    linarith only [bez]
  let r : Fin 2 → ℕ := ![p,q]
  let N : Fin 2 → ℕ := ![p*p,0]
  have hr : ∀ i, (r i).Prime ∧ P ≤ r i := by
    intro i
    fin_cases i <;> simp [r,hpp,hqq] <;> omega
  have hi : Function.Injective r := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [r]
  obtain ⟨s,hs⟩ := h A r N (by omega) hr hi
  let f (t : Fin (p*p+1)) : Points A r N := ⟨Fin.cons t (fun _ => 0), by
    intro i
    fin_cases i <;> simp [A,r,Fin.sum_univ_two,Fin.cons] <;> change _ ∣ _ * (0:ℤ) <;> simp⟩
  have hf : Function.Injective f := by
    intro a b e
    exact congrArg (fun x : Points A r N => x.val 0) e
  haveI : Finite (Points A r N) := by unfold Points; infer_instance
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at hb
  have hb' : (p:ℝ)*p+1 ≤ (Nat.card (Points A r N):ℝ) := by exact_mod_cast hb
  simp [hd,Fin.prod_univ_two,N] at hs
  have hl : p ≤ r (s 0) := by
    generalize s 0 = i
    fin_cases i <;> simp [r] <;> omega
  have pp : (0:ℝ) < p := by exact_mod_cast hpp.pos
  have hl' : (p:ℝ) ≤ r (s 0) := by exact_mod_cast hl
  have divle : (p:ℝ)*p / r (s 0) ≤ p := by
    apply (div_le_iff₀ (lt_of_lt_of_le pp hl')).2
    gcongr
  have hkp : k+1 ≤ p := by omega
  have hkp' : (k:ℝ)+1 ≤ p := by exact_mod_cast hkp
  nlinarith [mul_nonneg hC (sub_nonneg.mpr divle), mul_nonneg (sub_nonneg.mpr (le_of_lt hk)) pp.le, mul_nonneg (sub_nonneg.mpr hkp') pp.le]

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1
import Mathlib

-- Uses the balance and collision lemmas from the ancestor reductions.
-- The finite closure argument extends smooth_2_31 to cofactors below 2100.
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1 (collision2)

namespace Supplier

def options : List ℕ :=
  [1,2,4,8,16,32,64,128,256,512,1024,2048,31,62,124,248,496,992,1984,961,1922,1783]

lemma smooth (t : ℕ) (pos : 0 < t) (lt : t < 2100)
    (fac : ∀ q : ℕ, q.Prime → q ∣ t → q ∈ ([2,31,1783] : List ℕ)) :
    t ∈ options := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 1
    · subst t; decide
    have pr := Nat.minFac_prime h
    obtain ⟨b,hb⟩ := Nat.minFac_dvd t
    have bp : 0 < b := by by_contra! z; rw [show b = 0 by omega, mul_zero] at hb; omega
    have bl : b < t := by nlinarith [pr.two_le]
    have bd : b ∣ t := ⟨t.minFac, by rw [mul_comm]; exact hb⟩
    have mb := ih b bl bp (by omega) (fun q hp hd => fac q hp (hd.trans bd))
    have step : ∀ p ∈ ([2,31,1783] : List ℕ), ∀ b ∈ options,
        p*b < 2100 → p*b ∈ options := by decide +kernel
    have := step t.minFac (fac _ pr (Nat.minFac_dvd t)) b mb (hb ▸ lt)
    exact hb.symm ▸ this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check : ∀ d ∈ ([38,1178] : List ℕ), ∀ t ∈ options,
    let x := d*t-1
    24737 ≤ x → x % 3 = 1 → ¬ 31^2 ∣ x+1 → ¬ 7 ∣ x → ¬ 11 ∣ x → ¬ 167 ∣ x →
      x = 75391 ∨ (79799 ≤ x ∧ (31 ∣ x+1 → 2100373 ≤ x)) := by
  decide +kernel

end Supplier

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1.H1 := by
  intro n S hn hS ha hb h5 h19 h223 h1783 low x xm xl odd mod3 d19
  have nz := hn.2.ne'
  have big := adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1, ha z hz⟩) hb
  have simple {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) (lt : p < 2100) : ¬ p^2 ∣ n :=
    fun d => lt.not_ge (big p ((hS p).mpr ⟨hp,ne,d⟩))
  have suc : x+1 ∣ x^n.factorization x+1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  have component : x+1 ∣ 2*n := by
    apply suc.trans
    rw [← prod_eq_two_mul hn, Nat.add_comm (x^n.factorization x) 1]
    exact Finset.dvd_prod_of_mem _ xm
  have exclude {p w : ℕ} (hp : p.Prime) (ne : p ≠ 2) (lt : p < 2100)
      (hw : w.Prime) (hw2 : w ≠ 2) (wl : w < 2100) (wd : w ∣ n) (pw : p ∣ w+1) :
      ¬ p ∣ x+1 := by
    have one : n.factorization w = 1 := by
      have ns := simple hw hw2 wl
      rw [hw.pow_dvd_iff_le_factorization nz] at ns
      have := hw.factorization_pos_of_dvd nz wd
      omega
    intro d
    exact collision2 hn xm (Nat.mem_primeFactors.mpr ⟨hw,wd,nz⟩) (by omega)
      hp ne (simple hp ne lt) (d.trans suc) (by rwa [one, pow_one])
  have no3 : ¬ 3 ∣ x+1 := exclude (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) h5 (by decide)
  have no5 : ¬ 5 ∣ x+1 := exclude (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) h19 (by decide)
  have no7 : ¬ 7 ∣ x+1 := exclude (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) h223 (by decide)
  have no223 : ¬ 223 ∣ x+1 := exclude (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) h1783 (by decide)
  have ns19 : ¬ 19^2 ∣ x+1 := fun h => simple (by norm_num) (by decide) (by decide)
    ((show (19^2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  have ns31 : ¬ 31^2 ∣ x+1 := fun h => simple (by norm_num) (by decide) (by decide)
    ((show (31^2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  have xp := Nat.prime_of_mem_primeFactors xm
  have xo := Nat.odd_iff.mp (xp.odd_of_ne_two (by omega))
  by_cases done : 79799 ≤ x ∧ (31 ∣ x+1 → 2100373 ≤ x)
  · exact Or.inr done
  obtain ⟨d,mem,t,eq,tl⟩ : ∃ d ∈ ([38,1178] : List ℕ), ∃ t : ℕ, x+1 = d*t ∧ t < 2100 := by
    clear * - xo d19 done
    by_cases h : x < 79799
    · obtain ⟨t,ht⟩ : 38 ∣ x+1 := by omega
      exact ⟨38,by decide,t,ht,by clear * - ht h; omega⟩
    · have h31 : 31 ∣ x+1 := by by_contra e; exact done ⟨by omega, fun a => (e a).elim⟩
      have l : x < 2100373 := by by_contra! e; exact done ⟨by omega, fun _ => e⟩
      obtain ⟨t,ht⟩ : 1178 ∣ x+1 :=
        (by decide : Nat.Coprime 38 31).mul_dvd_of_dvd_of_dvd (by omega) h31
      exact ⟨1178,by decide,t,ht,by clear * - ht l; omega⟩
  have tp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at eq
    omega
  have mt : t ∈ Supplier.options := by
    apply Supplier.smooth t tp tl
    intro q pr qt
    have dx : q ∣ x+1 := eq.symm ▸ dvd_mul_of_dvd_right qt d
    have lt := lt_of_le_of_lt (Nat.le_of_dvd tp qt) tl
    by_cases two : q = 2
    · simp [two]
    have qn := (Nat.coprime_primes pr Nat.prime_two |>.mpr two).dvd_of_dvd_mul_left
      (dx.trans component)
    have h := low q pr qn lt
    have nd : q ≠ 19 := by
      intro e
      apply ns19
      rw [eq, pow_two]
      exact Nat.mul_dvd_mul (by simp at mem; omega) (e ▸ qt)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    clear * - h nd no3 no5 no7 no223 dx
    rcases h with h | h | h | h | h | h | h | h <;> subst q <;> first | contradiction | simp
  have := Supplier.check d mem t mt
  dsimp only at this
  rw [show d*t-1 = x by omega] at this
  have avoid {q : ℕ} (a : 1 < q) (b : q < 24737) : ¬ q ∣ x := by
    intro h
    rcases (Nat.dvd_prime xp).mp h with e|e <;> omega
  exact this xl mod3 ns31 (avoid (by decide) (by decide)) (avoid (by decide) (by decide))
    (avoid (by decide) (by decide))

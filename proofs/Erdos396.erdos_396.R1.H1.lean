import OMAReductions.R_Erdos396_erdos_396_R1

open Nat in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1.H1 :=
  fun k h => ⟨45153, (Dvd.intro_left _ (descFactorial_mul_descFactorial (m:=5) (by omega))).trans (by rw [centralBinom_eq_two_mul_choose, choose_eq_factorial_div_factorial, factorial_eq_factorialBinarySplitting] <;> decide+kernel)⟩

-- retrigger check post-merge

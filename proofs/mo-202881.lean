import OMAStatements.S_mo_202881

/-!
Source: https://mathoverflow.net/questions/202881
Credit: @Kay0k1

Classification of the invertible twist defect sector for the split two-idempotent algebra over a field: every algebra automorphism is identity or exchange. This treats algebra automorphisms, not all defects or full TQFTs.
-/

open OMA.S_mo_202881

theorem OMA.solution : type_of% @OMA.S_mo_202881.main := by
  intro K _ e
  let p : K × K := (1,0)
  have hp : e p * e p = e p := by rw [← map_mul]; simp [p]
  have idem (x : K) (h : x*x = x) : x = 0 ∨ x = 1 := by
    have hh : x*(x-1) = 0 := by rw [mul_sub,h,mul_one,sub_self]
    exact (mul_eq_zero.mp hh).imp_right sub_eq_zero.mp
  have a : (e p).1 = 0 ∨ (e p).1 = 1 := by
    apply idem
    exact congrArg Prod.fst hp
  have b : (e p).2 = 0 ∨ (e p).2 = 1 := by
    apply idem
    exact congrArg Prod.snd hp
  have form (x : K × K) : e x = (x.1 - x.2) • e p + algebraMap K (K × K) x.2 := by
    rw [← map_smul, ← e.commutes, ← map_add]
    congr 1
    ext <;> simp [p, Algebra.smul_def]
  rcases a with a|a <;> rcases b with b|b
  · have z : e p = e 0 := by rw [map_zero]; exact Prod.ext a b
    simpa [p] using e.injective z
  · right; intro x; rw [form]; ext <;> simp [a,b, Algebra.smul_def]
  · left; intro x; rw [form]; ext <;> simp [a,b, Algebra.smul_def]
  · have z : e p = e 1 := by rw [map_one]; exact Prod.ext a b
    simpa [p] using e.injective z

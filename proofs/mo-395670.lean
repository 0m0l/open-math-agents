import OMAStatements.S_mo_395670
import Mathlib
open Polynomial IntermediateField
private abbrev F := ℚ_[3]
private abbrev L := AlgebraicClosure F
private lemma deg {n : ℕ} {c : F} {x : L} (hn : 2 ≤ n) (hm : n ≤ 3) (h : x^n = algebraMap F L c) (nr : ∀ y : F, y^n ≠ c) : Module.finrank F F⟮x⟯ = n := by
  let p : F[X] := X^n - C c
  have d : p.natDegree = n := by simpa [p] using (natDegree_X_pow_sub_C (R:=F) (n:=n) (r:=c))
  have mo : p.Monic := by simpa [p] using (monic_X_pow_sub_C c (by omega))
  have ir : Irreducible p := by
    apply (irreducible_iff_roots_eq_zero_of_degree_le_three (d ▸ hn) (d ▸ hm)).2
    apply Multiset.eq_zero_of_forall_notMem
    intro y hy
    have hy' := (mem_roots mo.ne_zero).1 hy
    exact nr y (by simpa [p, IsRoot, sub_eq_zero] using hy')
  have e := minpoly.eq_of_irreducible_of_monic ir (x := x) (by simp [p,h]) mo
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral x), ← e,d]
private lemma meet (A B : IntermediateField F L) (a : Module.finrank F A = 3) (b : Module.finrank F B = 2) : A ⊓ B = ⊥ := by
  have u := IntermediateField.finrank_dvd_of_le_right (show A ⊓ B ≤ A from inf_le_left)
  have v := IntermediateField.finrank_dvd_of_le_right (show A ⊓ B ≤ B from inf_le_right)
  rw [a] at u
  rw [b] at v
  have w := Nat.dvd_gcd u v
  have z : Module.finrank F ↥(A ⊓ B) = 1 := Nat.eq_one_of_dvd_one w
  exact IntermediateField.finrank_eq_one_iff.mp z
theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  classical
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (3:L) (n:=3) (by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (-3:L) (n:=2) (by decide)
  let z := x*(y-1)/2
  have hz : z^3 = 3 := by
    dsimp [z]
    rw [div_pow,mul_pow,hx]
    linear_combination (3*y/8-9/8)*hy
  have vp : (3:F).valuation = 1 := Padic.valuation_p (p:=3)
  have nr : ∀ t : F, t^3 ≠ 3 := by
    intro t h
    have e := congrArg Padic.valuation h
    rw [Padic.valuation_pow,vp] at e
    omega
  have nr' : ∀ t : F, t^2 ≠ -3 := by
    intro t h
    have hh : t^4 = (3:F)^2 := by linear_combination (t^2-3)*h
    have e := congrArg Padic.valuation hh
    rw [Padic.valuation_pow,Padic.valuation_pow,vp] at e
    omega
  have dx := deg (x:=x) (by decide) (by decide) (by norm_num; exact hx) nr
  have dy := deg (x:=y) (by decide) (by decide) (by norm_num; exact hy) nr'
  have dz := deg (x:=z) (by decide) (by decide) (by norm_num; exact hz) nr
  letI : FiniteDimensional F F⟮x⟯ := FiniteDimensional.of_finrank_eq_succ (by simpa using dx)
  letI : FiniteDimensional F F⟮z⟯ := FiniteDimensional.of_finrank_eq_succ (by simpa using dz)
  refine ⟨F⟮y⟯, F⟮x⟯, F⟮z⟯, dy, inferInstance, inferInstance, meet _ _ dx dy, meet _ _ dz dy, adjoin_simple_le_iff.mpr ?_, by rw [dx]; norm_num, by rw [dz]; norm_num⟩
  let K := F⟮x⟯ ⊔ F⟮z⟯
  have ax : x ∈ K := (show F⟮x⟯ ≤ K from le_sup_left) (mem_adjoin_simple_self F x)
  have az : z ∈ K := (show F⟮z⟯ ≤ K from le_sup_right) (mem_adjoin_simple_self F z)
  have xn : x ≠ 0 := by intro q; simp [q] at hx
  have eq : y = 2*z/x+1 := by dsimp [z]; field_simp; ring
  rw [eq]
  exact K.add_mem (K.div_mem (K.mul_mem (K.algebraMap_mem 2) az) ax) K.one_mem

import OMAReductions.R_mo_487417_R1

-- Credit: @vavo
open OMA.S_mo_487417 OMA.R_mo_487417.R1

theorem OMA.solution : OMA.R_mo_487417_R1.H4 := by
  classical
  intro A _ ha n l d e moments
  let _ : NoZeroDivisors A := ⟨fun h => ha.1 _ _ h⟩
  have one : (1 : A) ≠ 0 := by simpa using ha.2 1 one_ne_zero
  let _ : Nontrivial A := ⟨1,0,one⟩
  have weighted (s : Finset A) (m : ℕ) :
      (∑ i, d i ^ m * ∏ y ∈ s, (d i - y)) =
      ∑ i, e i ^ m * ∏ y ∈ s, (e i - y) := by
    induction s using Finset.induction_on generalizing m with
    | empty => simpa [sumR_eq] using moments m
    | @insert a s h ih =>
      have step (x : A) : x ^ m * ∏ y ∈ insert a s, (x - y) =
          x ^ (m+1) * (∏ y ∈ s, (x - y)) - a * (x ^ m * ∏ y ∈ s, (x - y)) := by
        rw [Finset.prod_insert h,pow_succ]
        ring
      simp only [step,Finset.sum_sub_distrib,← Finset.mul_sum,ih]
  rw [List.perm_iff_count]
  intro a
  -- Ignore all values except a, including when a itself is zero.
  let s := ((List.ofFn d).toFinset ∪ (List.ofFn e).toFinset).erase a
  let f (x : A) := ∏ y ∈ s, (x - y)
  have nz : f a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr (Finset.mem_erase.mp h).1.symm
  have eq : ((List.ofFn d).map f).sum = ((List.ofFn e).map f).sum := by
    rw [List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn]
    simpa [f,Function.comp_def] using weighted s 0
  have kill (x : A) (ne : x ≠ a) (hx : x ∈ List.ofFn d ∨ x ∈ List.ofFn e) : f x = 0 :=
    Finset.prod_eq_zero (show x ∈ s by simpa only [s,Finset.mem_erase,Finset.mem_union,List.mem_toFinset] using And.intro ne hx) (sub_self x)
  rw [List.sum_map_eq_nsmul_single a f (fun x h hx => kill x h (.inl hx)),
      List.sum_map_eq_nsmul_single a f (fun x h hx => kill x h (.inr hx)),
      nsmul_eq_mul,nsmul_eq_mul] at eq
  have inj (p q : ℕ) (he : (p : A) = q) : p ≤ q := by
    by_contra! lt
    apply ha.2 (p-q) (by omega)
    rw [Nat.cast_sub lt.le,he,sub_self]
  have h := mul_right_cancel₀ nz eq
  exact Nat.le_antisymm (inj _ _ h) (inj _ _ h.symm)

import OMAReductions.R_oeis_a370740_R1

namespace GreedyPrimorial
open OMA.S_oeis_a370740

private noncomputable def missing (L : List ℕ) := sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}
private def admissible (L : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∉ L ∧ rad (x * L.getLastD 1) = missing L

private theorem missing_spec (L : List ℕ) : IsPrimorial (missing L) ∧ missing L ∉ L := by
  apply Nat.sInf_mem (s := {q : ℕ | IsPrimorial q ∧ q ∉ L})
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (L.sum+1)
  refine ⟨primorial p, ⟨p,rfl⟩, ?_⟩
  intro mem
  have large : p ≤ primorial p := Nat.le_of_dvd (primorial_pos _) <|
    (Nat.mem_primeFactors.mp (primeFactors_primorial p ▸
      (Nat.mem_primesLE.mpr ⟨le_rfl,pr⟩ : p ∈ Nat.primesLE p))).2.1
  have small := List.le_sum_of_mem mem
  omega

private theorem rad_prim {P : ℕ} (h : IsPrimorial P) : rad P = P := by
  obtain ⟨m,rfl⟩ := h
  rw [rad,primeFactors_primorial,primorial_eq_prod_primesLE]

private theorem prim_dvd {P Q : ℕ} (hp : IsPrimorial P) (hq : IsPrimorial Q) (h : P ≤ Q) : P ∣ Q := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  rcases le_total i j with le | le
  · exact primorial_dvd_primorial le
  · rw [le_antisymm h (primorial_mono le)]

private theorem step_spec (L : List ℕ) (last : 0 < L.getLastD 1)
    (support : (L.getLastD 1).primeFactors ⊆ (missing L).primeFactors) :
    admissible L (next L) := by
  obtain ⟨hP,fresh⟩ := missing_spec L
  have pos : 0 < missing L := by obtain ⟨m,hm⟩ := hP; rw [hm]; exact primorial_pos _
  apply Nat.sInf_mem (s := {x : ℕ | admissible L x})
  refine ⟨missing L,pos,fresh,?_⟩
  simpa only [rad, Nat.primeFactors_mul pos.ne' last.ne', Finset.union_eq_left.mpr support]
    using rad_prim hP

private theorem state (n : ℕ) : 0 < (terms n).getLastD 1 ∧
    ((terms n).getLastD 1).primeFactors ⊆ (missing (terms n)).primeFactors := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    let L := terms n
    have st := step_spec L ih.1 ih.2
    have inc : missing L ≤ missing (L ++ [next L]) := by
      obtain ⟨hp,hf⟩ := missing_spec (L ++ [next L])
      exact Nat.sInf_le ⟨hp,fun h => hf (List.mem_append_left _ h)⟩
    have dv := prim_dvd (missing_spec L).1 (missing_spec (L ++ [next L])).1 inc
    obtain ⟨m,hm⟩ := (missing_spec (L ++ [next L])).1
    have nz : missing (L ++ [next L]) ≠ 0 := hm ▸ primorial_ne_zero _
    have sup : (next L).primeFactors ⊆ (missing L).primeFactors := by
      rw [← st.2.2,rad,Nat.primeFactors_prod_primeFactors,Nat.primeFactors_mul st.1.ne' ih.1.ne']
      exact Finset.subset_union_left
    simpa only [terms,List.getLastD_concat,L] using And.intro st.1 (sup.trans (Nat.primeFactors_mono dv nz))

private theorem next_spec (n : ℕ) : admissible (terms n) (next (terms n)) :=
  step_spec _ (state n).1 (state n).2

private theorem length_terms (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

private theorem first : a 1 = 1 := rfl

private theorem atNext (n : ℕ) : a (n+2) = next (terms n) := by
  unfold a
  simp only [terms]
  rw [List.getD_append _ _ _ _ (by simp [length_terms])]
  rw [List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

private theorem prefixMem {n m : ℕ} (hle : n ≤ m) : ∀ x ∈ terms n, x ∈ terms m := by
  induction m, hle using Nat.le_induction with
  | base => simp
  | succ m h ih => intro x hx; exact List.mem_append_left _ (ih x hx)

private theorem occurrence (n : ℕ) : a (n+1) ∈ terms n := by
  cases n with
  | zero => decide
  | succ k =>
    rw [atNext]
    simp [terms]

private theorem laterFresh {j t : ℕ} (h : t+1 < j) : a j ∉ terms t := by
  obtain ⟨r, rfl⟩ : ∃ r, j=r+2 := ⟨j-2,by omega⟩
  rw [atNext]
  exact fun hm => (next_spec r).2.1 (prefixMem (by omega : t ≤ r) _ hm)

private theorem distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨t,rfl⟩ : ∃ t,i=t+1 := ⟨i-1,by omega⟩
  exact fun h => laterFresh hij (h ▸ occurrence t)

private theorem positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  rcases eq_or_lt_of_le hi with rfl | gt
  · rw [first]; decide
  · obtain ⟨t,rfl⟩ : ∃ t,i=t+2 := ⟨i-2,by omega⟩
    exact atNext t ▸ (next_spec t).1

private theorem cap (n : ℕ) : next (terms n) ≤ missing (terms n) := by
  apply Nat.sInf_le (s := {x | admissible (terms n) x})
  have hP := (missing_spec (terms n)).1
  have pos : 0 < missing (terms n) := by
    obtain ⟨m,hm⟩ := hP; rw [hm]; exact primorial_pos _
  refine ⟨pos,(missing_spec _).2,?_⟩
  simpa only [rad,Nat.primeFactors_mul pos.ne' (state n).1.ne',
    Finset.union_eq_left.mpr (state n).2] using rad_prim hP

private theorem historyCap (n : ℕ) : ∀ x ∈ terms n, x ≤ missing (terms n) := by
  induction n with
  | zero =>
    intro x hx
    have hx' : x=1 := by simpa [terms] using hx
    obtain ⟨m,hm⟩ := (missing_spec (terms 0)).1
    rw [hx',hm]; exact primorial_pos _
  | succ n ih =>
    have mono : missing (terms n) ≤ missing (terms (n+1)) :=
      Nat.sInf_le ⟨(missing_spec _).1, fun hx => (missing_spec _).2 (List.mem_append_left _ hx)⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (ih _ h).trans mono
    · have eq : x = next (terms n) := by simpa using h
      exact eq ▸ (cap n).trans mono

private theorem primeStep {q : ℕ} (pr : q.Prime) :
    primorial q = q * primorial (q-1) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+1 := ⟨q-1,by have := pr.pos; omega⟩
  rw [Nat.add_sub_cancel,primorial,Finset.range_add_one,Finset.filter_insert,if_pos pr,Finset.prod_insert]
  · rfl
  · simp

private theorem nextPrimeStage {q : ℕ} (pr : q.Prime) (n : ℕ) (fresh : q ∉ terms n) :
    missing (terms n) ≤ primorial (q-1) ∨
    (missing (terms n) = primorial q ∧ (terms n).getLastD 1 = primorial (q-1)) := by
  induction n with
  | zero =>
    by_cases le : missing (terms 0) ≤ primorial (q-1)
    · exact Or.inl le
    right
    have pos := primorial_pos (q-1)
    have prev : primorial (q-1) ∈ terms 0 := by
      by_contra no
      exact le (Nat.sInf_le ⟨⟨q-1,rfl⟩,no⟩)
    have eq : primorial (q-1)=1 := by simpa [terms] using prev
    have q2 : 2 ≤ q := pr.two_le
    have pm : 1 < primorial q := by rw [primeStep pr,eq,mul_one]; omega
    have nz : primorial q ∉ terms 0 := by simp [terms]; omega
    have ub : missing (terms 0) ≤ primorial q := Nat.sInf_le ⟨⟨q,rfl⟩,nz⟩
    obtain ⟨m,hm⟩ := (missing_spec (terms 0)).1
    have qm : q ≤ m := by
      by_contra! h
      exact le (hm ▸ primorial_mono (by omega))
    exact ⟨le_antisymm ub (hm ▸ primorial_mono qm), by simp [terms,eq]⟩
  | succ n ih =>
    let L := terms n
    let P := missing L
    let x := next L
    have oldFresh : q ∉ L := fun h => fresh (List.mem_append_left _ h)
    rcases ih oldFresh with old | ⟨hP,hLast⟩
    · by_cases le : missing (terms (n+1)) ≤ primorial (q-1)
      · exact Or.inl le
      right
      have prev : primorial (q-1) ∈ terms (n+1) := by
        by_contra no
        exact le (Nat.sInf_le ⟨⟨q-1,rfl⟩,no⟩)
      have last : x = primorial (q-1) := by
        rcases List.mem_append.mp prev with was | newmem
        · have eq := le_antisymm old (historyCap n _ was)
          exact False.elim ((missing_spec _).2 (eq.symm ▸ was))
        · simpa [x,L] using (List.mem_singleton.mp newmem).symm
      have strict : primorial (q-1) < primorial q := by
        rw [primeStep pr]
        have := primorial_pos (q-1)
        nlinarith [pr.two_le]
      have future : primorial q ∉ terms (n+1) := by
        intro h
        rcases List.mem_append.mp h with hx | hx
        · have := (historyCap n _ hx).trans old; omega
        · have eq := List.mem_singleton.mp hx
          change primorial q = x at eq
          omega
      have ub : missing (terms (n+1)) ≤ primorial q := Nat.sInf_le ⟨⟨q,rfl⟩,future⟩
      obtain ⟨m,hm⟩ := (missing_spec (terms (n+1))).1
      have qm : q ≤ m := by
        by_contra! h
        exact le (hm ▸ primorial_mono (by omega))
      exact ⟨le_antisymm ub (hm ▸ primorial_mono qm), by simpa only [terms,List.getLastD_concat] using last⟩
    · have choice : admissible L q := by
        refine ⟨pr.pos,oldFresh,?_⟩
        change rad (q*(terms n).getLastD 1) = missing (terms n)
        rw [hLast,hP,← primeStep pr]
        exact rad_prim ⟨q,rfl⟩
      have upper : x ≤ q := Nat.sInf_le (s := {z | admissible L z}) choice
      have has : q ∈ P.primeFactors := by
        change q ∈ (missing (terms n)).primeFactors
        rw [hP,primeFactors_primorial]
        exact Nat.mem_primesLE.mpr ⟨le_rfl,pr⟩
      have notLast : q ∉ ((terms n).getLastD 1).primeFactors := by
        rw [hLast,primeFactors_primorial]
        simp only [Nat.mem_primesLE]
        have := pr.pos
        omega
      change q ∈ (missing (terms n)).primeFactors at has
      rw [← (next_spec n).2.2,rad,Nat.primeFactors_prod_primeFactors,
        Nat.primeFactors_mul (next_spec n).1.ne' (state n).1.ne'] at has
      have dv := Nat.dvd_of_mem_primeFactors ((Finset.mem_union.mp has).resolve_right notLast)
      have eq : x=q := le_antisymm upper (Nat.le_of_dvd (next_spec n).1 dv)
      exact False.elim (fresh (by simp only [terms,List.mem_append,List.mem_singleton]; exact Or.inr eq.symm))

theorem primeOrder : OMA.R_oeis_a370740_R1.H3 := by
  intro i j hi hij pi pj
  apply lt_of_not_ge
  intro rev
  have ne := distinct hi hij
  have lt : a j < a i := by omega
  by_cases firstIndex : i=1
  · rw [firstIndex,first] at pi; exact Nat.not_prime_one pi
  obtain ⟨t,rfl⟩ : ∃ t,i=t+2 := ⟨i-2,by omega⟩
  have fresh := laterFresh (by omega : t+1 < j)
  have bound : missing (terms t) ≤ primorial (a j) := by
    rcases nextPrimeStage pj t fresh with h | ⟨h,_⟩
    · exact h.trans (primorial_mono (Nat.sub_le _ _))
    · exact h.le
  obtain ⟨m,hm⟩ := (missing_spec (terms t)).1
  have dv := prim_dvd (missing_spec (terms t)).1 ⟨a j,rfl⟩ bound
  have subset := Nat.primeFactors_mono dv (primorial_ne_zero (a j))
  have newPrime : a (t+2) ∈ (missing (terms t)).primeFactors := by
    rw [← (next_spec t).2.2,rad,Nat.primeFactors_prod_primeFactors,
      Nat.primeFactors_mul (next_spec t).1.ne' (state t).1.ne']
    apply Finset.mem_union_left
    rw [← atNext]
    exact Nat.mem_primeFactors.mpr ⟨pi,dvd_rfl,pi.ne_zero⟩
  have belongs := subset newPrime
  rw [primeFactors_primorial] at belongs
  exact (not_le_of_gt lt) (Nat.mem_primesLE.mp belongs).1

end GreedyPrimorial
theorem OMA.solution : OMA.R_oeis_a370740_R1.H3 := GreedyPrimorial.primeOrder

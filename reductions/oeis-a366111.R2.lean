import OMAStatements.S_oeis_a366111

-- Reduction oeis-a366111.R2 of A366111: a(1) = 1; a(2) = 2; for n > 2, a(n) is the smallest positive number that has not yet appeared such that |a(n) - a(n-1)| is a divis
-- Credit: @treybeathard-jpg
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a366111_R2

open OMA.S_oeis_a366111

/-!
For x ≥ 2 its largest neighbor is x(x+1). Conversely x is the least
neighbor of x(x+1), so the first visit to x(x+1) forces x if still unused.
This controls both possible failure modes of the walk.
-/

/-- Local extension only for a descent from x(x+1) straight to x. -/
def H1 : Prop := ∀ n x : ℕ, 2 ≤ x → (terms n).headD 0 = x*(x+1) →
    OMA.S_oeis_a366111.next (terms n) = x →
    0 < OMA.S_oeis_a366111.next (terms (n+1))

/-- Eventual coverage only along the pronics whose lower factor is divisible by six. -/
def H2 : Prop := ∃ C : ℕ, ∀ x : ℕ, C ≤ x → 6 ∣ x → ∃ n, x*(x+1) ∈ terms n

lemma up {x : ℕ} (hx : 2 ≤ x) :
    1 < ((x*(x+1) : ℕ) - (x : ℤ)).natAbs ∧
    ((x*(x+1) : ℕ) - (x : ℤ)).natAbs ∣ x*(x+1)*x := by
  have e : ((x*(x+1) : ℕ) - (x : ℤ)).natAbs = x*x := by
    rw [show ((x*(x+1) : ℕ) - (x : ℤ)) = ((x*x : ℕ) : ℤ) by push_cast; ring]
    exact Int.natAbs_natCast _
  rw [e]
  exact ⟨by nlinarith, ⟨x+1, by ring⟩⟩

lemma forced (l : List ℕ) (x : ℕ) (hx : 2 ≤ x) (he : l.headD 0 = x*(x+1))
    (hf : x ∉ l) : OMA.S_oeis_a366111.next l = x := by
  let S := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < ((k : ℤ) - (l.headD 0 : ℤ)).natAbs ∧
    ((k : ℤ) - (l.headD 0 : ℤ)).natAbs ∣ k * l.headD 0}
  have hxS : x ∈ S := by
    refine ⟨by omega, hf, ?_⟩
    rw [he, ← Int.natAbs_neg, neg_sub, mul_comm x (x*(x+1))]
    exact up hx
  change sInf S = x
  refine le_antisymm (Nat.sInf_le hxS) ?_
  generalize hz : sInf S = z
  have h := Nat.sInf_mem (show S.Nonempty from ⟨_,hxS⟩)
  rw [hz] at h
  obtain ⟨hp,_,_,hd⟩ := h
  rw [he] at hd
  by_contra! hlt
  let y := x*(x+1)
  have hy : z < y := by dsimp [y]; nlinarith
  have habs : ((z : ℤ) - (y : ℤ)).natAbs = y-z := by omega
  change ((z : ℤ) - (y : ℤ)).natAbs ∣ z*y at hd
  rw [habs] at hd
  have hd' : y-z ∣ z*z := by
    have hv := Nat.dvd_sub hd (dvd_mul_left (y-z) z)
    rw [Nat.mul_sub, Nat.sub_sub_self (Nat.mul_le_mul_left z hy.le)] at hv
    exact hv
  have hb := Nat.le_of_dvd (by positivity : 0 < z*z) hd'
  have : y ≤ z*z+z := by omega
  dsimp [y] at this
  nlinarith

lemma seen {x : ℕ} (hx : 2 ≤ x) (n : ℕ) (hm : x*(x+1) ∈ terms n)
    (hn : x ∉ terms n) : (terms n).headD 0 = x*(x+1) := by
  induction n with
  | zero =>
    have h : 2 < x*(x+1) := by nlinarith
    simp [terms] at hm
    omega
  | succ n ih =>
    rw [terms, List.mem_cons] at hm
    rw [terms, List.mem_cons, not_or] at hn
    rcases hm with h|h
    · rw [terms, List.headD_cons, h]
    · exact (hn.1 (forced _ x hx (ih h hn.2) hn.2).symm).elim

lemma valid (h : H1) (n : ℕ) :
    2 ≤ (terms n).headD 0 ∧ 0 < OMA.S_oeis_a366111.next (terms n) ∧
    OMA.S_oeis_a366111.next (terms n) ∉ terms n := by
  have hone (k : ℕ) : 1 ∈ terms k := by
    induction k with
    | zero => simp [terms]
    | succ k ih => rw [terms]; exact List.mem_cons_of_mem _ ih
  suffices hstep : ∀ k, 2 ≤ (terms k).headD 0 →
      ((terms k).headD 0 * ((terms k).headD 0+1) ∈ terms k →
        0 < OMA.S_oeis_a366111.next (terms k)) →
      0 < OMA.S_oeis_a366111.next (terms k) ∧ OMA.S_oeis_a366111.next (terms k) ∉ terms k by
    induction n with
    | zero =>
      refine ⟨by decide, hstep 0 (by decide) ?_⟩
      simp [terms]
    | succ k ih =>
      let x := OMA.S_oeis_a366111.next (terms k)
      have he : (terms (k+1)).headD 0 = x := by rw [terms, List.headD_cons]
      have hx : 2 ≤ x := by
        have hp : 0 < x := ih.2.1
        have hn : x ≠ 1 := fun e => ih.2.2 (show x ∈ terms k by rw [e]; exact hone k)
        omega
      have hb := he.symm ▸ hx
      refine ⟨hb, hstep (k+1) hb ?_⟩
      rw [he, terms, List.mem_cons]
      rintro (eq|mem)
      · change x*(x+1) = x at eq
        nlinarith
      · exact h k x hx (seen hx k mem ih.2.2) rfl
  intro k hx hpos
  let x := (terms k).headD 0
  let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 1 < ((m : ℤ) - (x : ℤ)).natAbs ∧
    ((m : ℤ) - (x : ℤ)).natAbs ∣ m*x}
  have hn : S.Nonempty := by
    by_cases hh : x*(x+1) ∈ terms k
    · have hp : 0 < sInf S := hpos hh
      by_contra hnone
      rw [Set.not_nonempty_iff_eq_empty.mp hnone, Nat.sInf_empty] at hp
      omega
    · exact ⟨x*(x+1), by change 2 ≤ x at hx; positivity, hh, up hx⟩
  exact ⟨(Nat.sInf_mem hn).1,(Nat.sInf_mem hn).2.1⟩

lemma descend (x : ℕ) (hx : 2 ≤ x)
    (hm : ∃ n, x*(x+1) ∈ terms n) : ∃ n, x ∈ terms n := by
  obtain ⟨n, hn⟩ := hm
  by_cases h : x ∈ terms n
  · exact ⟨n,h⟩
  refine ⟨n+1,?_⟩
  rw [terms, forced _ x hx (seen hx n hn h) h]
  exact List.mem_cons_self

lemma cover (h : H2) (x : ℕ) (hx : 2 ≤ x) : ∃ n, x ∈ terms n := by
  obtain ⟨C,hC⟩ := h
  have hh (j y : ℕ) (hy : 2 ≤ y) (hd : 6 ∣ y) (hb : C ≤ y+j) :
      ∃ n, y ∈ terms n := by
    induction j generalizing y with
    | zero => exact descend y hy (hC y hb hd)
    | succ j ih =>
      exact descend y hy (ih (y*(y+1)) (by nlinarith) (dvd_mul_of_dvd_left hd _) (by nlinarith))
  let y := x*(x+1)
  have hy : 2 ≤ y := by dsimp [y]; nlinarith
  have hd : 6 ∣ y*(y+1) := by
    have e : x % 6 < 6 := Nat.mod_lt _ (by decide)
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod : y % 6 = (x%6 * ((x%6 + 1%6)%6))%6 := by
      unfold y
      rw [Nat.mul_mod, Nat.add_mod x]
    rw [Nat.mul_mod, Nat.add_mod y, hmod]
    interval_cases r : x % 6 <;> norm_num
  exact descend x hx (descend y hy (hh C _ (by nlinarith) hd (by omega)))

lemma len (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

lemma at_index (n i : ℕ) (hi : 1 ≤ i) (hb : i ≤ n+2) :
    a i = (terms n).reverse.getD (i-1) 0 := by
  have hp (k : ℕ) (hk : i ≤ k+2) :
      (terms (k+1)).reverse.getD (i-1) 0 = (terms k).reverse.getD (i-1) 0 := by
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse,len]; omega)]
  have he (k : ℕ) (hk : i ≤ k+2) (r : ℕ) (hr : k ≤ r) :
      (terms r).reverse.getD (i-1) 0 = (terms k).reverse.getD (i-1) 0 := by
    induction r,hr using Nat.le_induction with
    | base => rfl
    | succ r h ih => exact (hp r (by omega)).trans ih
  rw [a, if_neg (by omega)]
  rcases le_total i n with h|h
  · exact (he i (by omega) n h).symm
  · exact he n hb i h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366111.main := by
  intro h h'
  have good (n : ℕ) : (terms n).Nodup ∧ ∀ x ∈ terms n, 0 < x := by
    induction n with
    | zero => simp [terms]
    | succ n ih =>
      rw [terms, List.nodup_cons, List.forall_mem_cons]
      exact ⟨⟨(valid h n).2.2, ih.1⟩, (valid h n).2.1, ih.2⟩
  have he (n i : ℕ) (hi : 1 ≤ i) (hb : i ≤ n+2) :
      a i = (terms n).reverse[i-1]'(by rw [List.length_reverse,len]; omega) := by
    rw [at_index n i hi hb, List.getD_eq_getElem _ _ (by rw [List.length_reverse,len]; omega)]
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun x hx => ?_⟩
  · change 1 ≤ i at hi
    rw [he i i hi (by omega)]
    exact (good i).2 _ (List.mem_reverse.mp (List.getElem_mem _))
  · change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [he (i+j) i hi (by omega), he (i+j) j hj (by omega)] at hij
    have := (List.nodup_reverse.mpr (good (i+j)).1).getElem_inj_iff.mp hij
    omega
  · change 1 ≤ x at hx
    have hmem : ∃ n, x ∈ terms n := by
      by_cases heq : x = 1
      · exact ⟨0,by simp [terms,heq]⟩
      exact cover h' x (by omega)
    obtain ⟨n,hn⟩ := hmem
    obtain ⟨i,hi,hix⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hn)
    rw [List.length_reverse,len] at hi
    refine ⟨i+1,Nat.succ_pos _,?_⟩
    rw [he n (i+1) (by omega) (by omega)]
    exact hix

end OMA.R_oeis_a366111_R2

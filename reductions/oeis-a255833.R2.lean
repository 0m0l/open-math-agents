import OMAStatements.S_oeis_a255833

/-!
A255833, inverse of Franklin T. Adams-Watters's A166133.
Statement by Sudharsan Rajendiran. Based on the divisor closure and residue
argument of @JJYYY-JJY (#1613772), the factor-count observation of
@wzwzwz9394 (#2403652), and the finite witness argument in the merged
oeis-a256557.R1, adapted here to newest-first lists and positive divisors.

We give a polynomial forcing threshold instead of passing through a large
power of two. Split the prime factors of a visited x by divisibility into m.
The factors not dividing m are units modulo m. The other factors are
simultaneously units modulo every m*j+1. In two further steps, a quartic
number of factors thus suffices to force m, even on the raw recurrence.
H1 concerns ordinary list products only. H2 asks for arbitrarily long
positive prefixes containing terms with arbitrarily many prime factors.
-/

namespace OMA.R_oeis_a255833_R2

open OMA.S_oeis_a255833

/-- Prefix products in one residue class yield many distinct divisors. -/
def H1 : Prop := ∀ (m : ℕ) (L : List ℕ), 0 < m →
  (∀ p ∈ L, 2 ≤ p ∧ p.Coprime m) → m*(m+4) ≤ L.length →
  ∃ w : Fin (m+2) → ℕ, Function.Injective w ∧
    ∀ i, 3 ≤ w i ∧ w i ∣ L.prod ∧ w i ≡ 1 [MOD m]

/-- Unbounded factor counts before any stall. -/
def H2 : Prop := ∀ B : ℕ, ∃ k ≥ B, 0 ∉ terms k ∧
  ∃ x ∈ terms k, B ≤ x.primeFactorsList.length

theorem mono {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

theorem here (k : ℕ) : ((terms k).headD 0) ∈ terms k := by
  cases k <;> exact List.mem_cons_self ..

theorem choose_spec {k : ℕ} (nz : ((terms (k+1)).headD 0) ≠ 0) :
    0 < ((terms (k+1)).headD 0) ∧ ((terms (k+1)).headD 0) ∉ terms k ∧ ((terms (k+1)).headD 0) ∣ ((terms k).headD 0) ^ 2 - 1 := by
  let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ∣ ((terms k).headD 0) ^ 2 - 1}
  have eq : ((terms (k+1)).headD 0) = sInf S := rfl
  rw [eq] at nz ⊢
  apply Nat.sInf_mem (s := S)
  by_contra hn
  simp [Set.not_nonempty_iff_eq_empty.mp hn] at nz

theorem unique {i j : ℕ} (nz : ((terms i).headD 0) ≠ 0) (e : ((terms i).headD 0) = ((terms j).headD 0)) : i = j := by
  have neq : ∀ a b, a < b → ((terms b).headD 0) ≠ 0 → ((terms a).headD 0) ≠ ((terms b).headD 0) := by
    rintro a (_|b) lt hn eq
    · omega
    exact (choose_spec hn).2.1 (eq ▸ mono (by omega : a ≤ b) (here a))
  rcases lt_trichotomy i j with h|h|h
  · exact (neq i j h (e ▸ nz) e).elim
  · exact h
  · exact (neq j i h nz e.symm).elim

theorem cases_mem {k x : ℕ} (hx : x ∈ terms k) :
    x = 1 ∨ x = 2 ∨ ∃ j ≤ k, ((terms j).headD 0) = x := by
  induction k with
  | zero =>
    simp [terms] at hx
    rcases hx with rfl|rfl|rfl
    · exact Or.inr (Or.inr ⟨0, le_rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  | succ k ih =>
    rcases List.mem_cons.mp hx with e|old
    · exact Or.inr (Or.inr ⟨_, le_rfl, e.symm⟩)
    rcases ih old with h|h|⟨j,hj,e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j,by omega,e⟩)

theorem closed {k x d : ℕ} (pos : 0 < x) (hx : x ∈ terms k) (hd : d ∣ x) :
    d ∈ terms k := by
  induction k with
  | zero =>
    simp [terms] at hx ⊢
    rcases hx with rfl|rfl|rfl <;>
      (have hb := Nat.le_of_dvd (by decide) hd; interval_cases d <;> norm_num at *)
  | succ k ih =>
    rw [show terms (k+1) = ((terms (k+1)).headD 0) :: terms k from rfl] at hx ⊢
    rcases List.mem_cons.mp hx with rfl|old
    · by_cases old : d ∈ terms k
      · exact List.mem_cons_of_mem _ old
      have le : ((terms (k+1)).headD 0) ≤ d := Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
          m ∣ ((terms k).headD 0) ^ 2 - 1}) ⟨Nat.pos_of_dvd_of_pos hd pos,old,hd.trans (choose_spec pos.ne').2.2⟩
      exact List.mem_cons.mpr (.inl (le_antisymm (Nat.le_of_dvd pos hd) le))
    exact List.mem_cons_of_mem _ (ih old)

theorem force {m k : ℕ} (hm : 0 < m) (w : Fin (m+2) → ℕ) (inj : Function.Injective w)
    (all : ∀ i, 3 ≤ w i ∧ w i ∈ terms k ∧ w i ≡ 1 [MOD m]) :
    m ∈ terms (k+1) := by
  by_contra miss
  have occ (i) : ∃ j ≤ k, ((terms j).headD 0) = w i := by
    rcases cases_mem (all i).2.1 with h|h|h
    · have := (all i).1; omega
    · have := (all i).1; omega
    exact h
  choose j hj eq using occ
  have small (i) : 0 < ((terms (j i+1)).headD 0) ∧ ((terms (j i+1)).headD 0) ≤ m := by
    let S := {n : ℕ | 0 < n ∧ n ∉ terms (j i) ∧ n ∣ ((terms (j i)).headD 0)^2-1}
    have h : m ∈ S := by
      refine ⟨hm,fun h => miss (mono ((hj i).trans (Nat.le_succ k)) h),?_⟩
      rw [eq]
      have := (all i).1
      apply (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ w i ^ 2)).mp
      simpa only [one_pow] using (all i).2.2.symm.pow 2
    exact ⟨(Nat.sInf_mem (Set.nonempty_of_mem h)).1, Nat.sInf_le h⟩
  let f (i) : Fin (m+1) := ⟨((terms (j i+1)).headD 0),Nat.lt_succ_of_le (small i).2⟩
  have hf : Function.Injective f := by
    intro a b e
    have same := unique (small a).1.ne' (show ((terms (j a+1)).headD 0) = ((terms (j b+1)).headD 0) from congrArg Fin.val e)
    apply inj
    rw [← eq, ← eq, Nat.succ.inj same]
  have := Fintype.card_le_of_injective f hf
  simp at this

theorem polynomial_force (h1 : H1) {m k x : ℕ} (hm : 0 < m) (hx : 0 < x)
    (mem : x ∈ terms k) (big : (m*(m+4)+(m*(m+3)+1)*(m*(m+3)+1+4)) ≤ x.primeFactorsList.length) :
    m ∈ terms (k+2) := by
  have useList (q : ℕ) (L : List ℕ) (hq : 0 < q) (hd : L.Sublist x.primeFactorsList)
      (all : ∀ p ∈ L, 2 ≤ p ∧ p.Coprime q) (size : q*(q+4) ≤ L.length) :
      q ∈ terms (k+1) := by
    obtain ⟨w,inj,hw⟩ := h1 q L hq all size
    apply force hq w inj
    intro i
    have dvd := hd.prod_dvd_prod
    rw [Nat.prod_primeFactorsList hx.ne'] at dvd
    exact ⟨(hw i).1,closed hx mem ((hw i).2.1.trans dvd),(hw i).2.2⟩
  let L := x.primeFactorsList.filter fun p => decide (¬p ∣ m)
  let D := x.primeFactorsList.filter fun p => decide (p ∣ m)
  have part (l : List ℕ) : (l.filter fun p => decide (¬p ∣ m)).length +
      (l.filter fun p => decide (p ∣ m)).length = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [decide_not] at ih; by_cases h : a ∣ m <;> simp [h] <;> omega
  by_cases large : m*(m+4) ≤ L.length
  · apply mono (Nat.le_succ (k+1))
    refine useList m L hm List.filter_sublist ?_ large
    intro p hp
    simp only [L,List.mem_filter,decide_eq_true_eq] at hp
    have pr := Nat.prime_of_mem_primeFactorsList hp.1
    exact ⟨pr.two_le,pr.coprime_iff_not_dvd.mpr hp.2⟩
  let T := m*(m+3)+1
  have enough : T*(T+4) ≤ D.length := by
    have eq : L.length + D.length = x.primeFactorsList.length := part _
    change m*(m+4)+T*(T+4) ≤ _ at big
    omega
  let w (i : Fin (m+2)) := m*(i.val+2)+1
  apply force hm w
  · intro a b e
    have := Nat.eq_of_mul_eq_mul_left hm (Nat.succ.inj e)
    omega
  intro i
  have lo : 3 ≤ w i := by unfold w; nlinarith
  have hi : w i ≤ T := Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) _
  refine ⟨lo,useList (w i) D (by omega) List.filter_sublist ?_
    ((Nat.mul_le_mul hi (Nat.add_le_add_right hi 4)).trans enough),?_⟩
  · intro p hp
    simp only [D,List.mem_filter,decide_eq_true_eq] at hp
    refine ⟨(Nat.prime_of_mem_primeFactorsList hp.1).two_le, Nat.Coprime.of_dvd_left hp.2 ?_⟩
    exact (Nat.coprime_mul_left_add_right m 1 (i.val+2)).mpr (by simp)
  · simp [Nat.ModEq,w,Nat.add_mod]

theorem len (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms,List.length_cons,ih]

theorem at_last (k : ℕ) : A166133 (k+3) = ((terms k).headD 0) := by
  change (terms (k+2)).reverse.getD (k+2) 0 = _
  rw [terms,terms,List.reverse_cons,List.reverse_cons,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [len]),List.getElem?_append_left (by simp [len])]
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms,List.reverse_cons,List.getElem?_append_right (by simp [len])]
    simp [len]

theorem occurs {k x : ℕ} (mem : x ∈ terms k) : ∃ n, 1 ≤ n ∧ A166133 n = x := by
  rcases cases_mem mem with rfl|rfl|⟨j,_,e⟩
  · exact ⟨1,le_rfl,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨j+3,by omega,(at_last j).trans e⟩

theorem in_terms {i k : ℕ} (hi : 1 ≤ i) (le : i ≤ k+3) : A166133 i ∈ terms k := by
  match i with
  | 0 => omega
  | 1 => exact mono (Nat.zero_le k) (show 1 ∈ terms 0 by simp [terms])
  | 2 => exact mono (Nat.zero_le k) (show 2 ∈ terms 0 by simp [terms])
  | j+3 => rw [at_last]; exact mono (by omega) (here j)

theorem necessary (h : type_of% @OMA.S_oeis_a255833.main) : H2 := by
  intro B
  obtain ⟨n,hn,e⟩ := h.2.2 (show 2^B ∈ {m : ℕ | 1 ≤ m} from Nat.one_le_pow _ _ (by decide))
  change 1 ≤ n at hn
  refine ⟨max B n,le_max_left ..,?_,2^B,e ▸ in_terms hn (by omega : n ≤ max B n+3),?_⟩
  · intro mem
    obtain ⟨i,hi,eq⟩ := occurs mem
    have pos : 1 ≤ A166133 i := h.1 hi
    omega
  · simp [Nat.prime_two.primeFactorsList_pow]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255833.main := by
  intro h1 h2
  have pos (i : ℕ) (hi : 1 ≤ i) : 1 ≤ A166133 i := by
    obtain ⟨k,hk,nz,_⟩ := h2 i
    exact Nat.pos_of_ne_zero fun eq => nz (eq ▸ in_terms hi (by omega : i ≤ k+3))
  have distinct (i j : ℕ) (hi : 1 ≤ i) (lt : i < j) : A166133 i ≠ A166133 j := by
    by_cases small : j ≤ 3
    · interval_cases j <;> interval_cases i <;> exact of_decide_eq_true rfl
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ j)
    have nz := pos (u+4) (by omega)
    rw [at_last (u+1)] at nz ⊢
    intro e
    exact (choose_spec (by omega : ((terms (u+1)).headD 0) ≠ 0)).2.1 (e ▸ in_terms hi (by omega : i ≤ u+3))
  refine ⟨fun i hi => pos i hi,?_,?_⟩
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun gt => distinct j i hj gt eq.symm)
      (le_of_not_gt fun gt => distinct i j hi gt eq)
  · intro m hm
    obtain ⟨k,_,nz,x,mem,big⟩ := h2 ((m*(m+4)+(m*(m+3)+1)*(m*(m+3)+1+4)))
    have hx : 0 < x := Nat.pos_of_ne_zero fun e => nz (e ▸ mem)
    exact occurs (polynomial_force h1 hm hx mem big)

end OMA.R_oeis_a255833_R2

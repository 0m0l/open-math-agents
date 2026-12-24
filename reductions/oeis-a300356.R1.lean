import OMAStatements.S_oeis_a300356

/-!
The converse of the proposed singleton restriction follows from H1 alone.
In particular, 79 and 316 must be checked separately. For even m the
scaling injection at 4m is surjective by twice applying parity mod 8.
The isolated odd exceptions already have two representations after scaling.
H2 asks only for two representations outside the list at indices prime
to 4 or twice an odd number.

Scaling argument also recorded by @vavo in desk note #1953271.
Parity and cardinality proofs adapted from our A300139 and A300362.
-/
namespace OMA.R_oeis_a300356_R1
open OMA.S_oeis_a300356

def H1 : Prop :=
  (∀ n ∈ ([2,4,5,6,10,13,14,22,25,29,30,38,46,59,61,79,91,95,101,103,211,247,316] : List ℕ),
      a n = 1) ∧
  (∀ m ∈ ({5,13,25,29,59,61,91,95,101,103,211,247} : Finset ℕ), 1 < a (4*m))

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ 4 ∣ n →
    n ∉ ([2,5,6,10,13,14,22,25,29,30,38,46,59,61,79,91,95,101,103,211,247] : List ℕ) →
    1 < a n

theorem finite_reps (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨x,y,z,w⟩ h
  have he : x^2 + y^2 + z^2 + w^2 = n^2 := h.1
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma residues (x : ℕ) :
    (x % 2 = 0 ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  have h : x^2 % 8 = (x%8)^2 % 8 := Nat.pow_mod x 2 8
  have b := Nat.mod_lt x (by decide : 0 < 8)
  generalize he : x % 8 = a at h b
  interval_cases a <;> norm_num at h <;> omega

private lemma halve {x y z w n : ℕ} (h : x^2+y^2+z^2+w^2 = 4*n)
    (e : n%2 = 0 ∨ x%2 = 0) :
    ∃ a b c d : ℕ, x=2*a ∧ y=2*b ∧ z=2*c ∧ w=2*d ∧ a^2+b^2+c^2+d^2=n := by
  have par : x%2=0 ∧ y%2=0 ∧ z%2=0 ∧ w%2=0 := by
    have := residues x
    have := residues y
    have := residues z
    have := residues w
    omega
  refine ⟨x/2,y/2,z/2,w/2, by omega,by omega,by omega,by omega,?_⟩
  have eq (a : ℕ) (ha : a%2=0) : a^2 = 4*(a/2)^2 := by
    calc
      _ = (2*(a/2))^2 := congrArg (· ^ 2) (by omega)
      _ = _ := by ring
  rw [eq x par.1,eq y par.2.1,eq z par.2.2.1,eq w par.2.2.2] at h
  omega


theorem scale {n x y z w : ℕ} (h : P n x y z w) :
    P (4*n) (4*x) (4*y) (4*z) (4*w) := by
  obtain ⟨eq,hx,hz,k,hk⟩ := h
  refine ⟨by linear_combination 16*eq,Nat.mul_le_mul_left _ hx,
    Nat.mul_le_mul_left _ hz,k+1,?_⟩
  rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add,← hk]
  ring

theorem mono4 (n : ℕ) : a n ≤ a (4*n) := by
  unfold a
  refine Set.ncard_le_ncard_of_injOn
    (fun t => (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2))
    (fun _ ht => scale ht) ?_ (finite_reps _)
  rintro ⟨x,y,z,w⟩ _ ⟨u,v,b,c⟩ _ he
  simp only [Prod.mk.injEq] at he ⊢
  omega

theorem exact4 (n : ℕ) (hn : Even n) : a (4*n) = a n := by
  let reps := fun m => {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}
  let f := fun t : ℕ × ℕ × ℕ × ℕ => (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)
  have im : f '' reps n = reps (4*n) := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ ht => scale ht)) ?_
    rintro ⟨x,y,z,w⟩ ⟨eq,hx,hz,k,hk⟩
    change x^2+y^2+z^2+w^2=(4*n)^2 at eq
    change y ≤ x at hx
    change z ≤ w at hz
    change x+63*y=2^(2*k+1) at hk
    rw [show (4*n)^2 = 4*(4*n^2) by ring] at eq
    obtain ⟨i,j,l,m,rfl,rfl,rfl,rfl,hi⟩ := halve eq (Or.inl (by omega))
    have ev := Nat.even_iff.mp (hn.pow_of_ne_zero (by decide : 2 ≠ 0))
    obtain ⟨b,c,d,e,rfl,rfl,rfl,rfl,hb⟩ := halve hi (Or.inl ev)
    cases k with
    | zero => norm_num at hk; omega
    | succ k =>
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add] at hk
      refine ⟨(b,c,d,e),?_,?_⟩
      · change P n b c d e
        exact ⟨hb,by omega,by omega,k,by omega⟩
      · simp only [f,Prod.mk.injEq]; omega
  change (reps (4*n)).ncard = (reps n).ncard
  rw [← im]
  apply Set.ncard_image_of_injective
  rintro ⟨b,c,d,e⟩ ⟨i,j,k,l⟩ h
  simp only [f,Prod.mk.injEq] at *
  omega

theorem propagate (m : ℕ) (hm : Even m) (k : ℕ) : a (4^k*m) = a m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,exact4 _ (hm.mul_left _),ih]

theorem converse (h : H1) (n : ℕ)
    (hn : n ∈ ({5,13,25,29,59,61,91,95,101,103,211,247} : Finset ℕ) ∨
      (∃ k : ℕ, 0 < k ∧ n = 2 ^ k) ∨ (∃ k : ℕ, n = 4 ^ k * 79) ∨
      (∃ k m : ℕ, m ∈ ({3,5,7,11,15,19,23} : Finset ℕ) ∧ n = 2 ^ (2*k+1) * m)) :
    a n = 1 := by
  rcases hn with hn|⟨k,hk,rfl⟩|⟨k,rfl⟩|⟨k,m,hm,rfl⟩
  · exact h.1 _ (by simp at hn ⊢; tauto)
  · induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => omega
      | 1 => exact h.1 2 (by decide)
      | 2 => exact h.1 4 (by decide)
      | k+3 =>
        rw [show 2^(k+3) = 4*2^(k+1) by ring,exact4]
        · exact ih _ (by omega) (by omega)
        · rw [pow_succ']; exact even_two.mul_right _
  · cases k with
    | zero => exact h.1 79 (by decide)
    | succ k =>
      rw [pow_succ,mul_assoc,show 4*79 = (316:ℕ) by decide,propagate 316 (by decide)]
      exact h.1 _ (by decide)
  · rw [pow_succ,pow_mul,show (2:ℕ)^2 = 4 by decide,mul_assoc,propagate (2*m) (even_two.mul_right _)]
    apply h.1
    simp at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300356.main := by
  intro h rest n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases div : 4 ∣ n
    · obtain ⟨m,rfl⟩ := div
      by_cases one : m = 1
      · subst m
        exact ⟨by change 0 < a 4; rw [h.1 4 (by decide)]; decide,fun _ => Or.inr (Or.inl ⟨2,by decide,rfl⟩)⟩
      obtain ⟨pos,cls⟩ := ih m (by omega) (by omega)
      have le := mono4 m
      refine ⟨by omega,fun eq => ?_⟩
      rcases cls (by omega) with ht|⟨k,hk,rfl⟩|⟨k,rfl⟩|⟨k,t,ht,rfl⟩
      · have := h.2 m ht; omega
      · exact Or.inr (Or.inl ⟨k+2,by omega,by ring⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨k+1,by ring⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨k+1,t,ht,by ring⟩))
    by_cases mem : n ∈ ([2,5,6,10,13,14,22,25,29,30,38,46,59,61,79,91,95,101,103,211,247] : List ℕ)
    · have eq := h.1 n (by simp at mem ⊢; tauto)
      refine ⟨by omega,fun _ => ?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first
        | exact Or.inl (by decide)
        | exact Or.inr (Or.inl ⟨1,by decide,rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨0,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨0,3,by decide,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨0,5,by decide,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨0,7,by decide,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨0,11,by decide,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨0,15,by decide,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨0,19,by decide,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨0,23,by decide,rfl⟩))
    have := rest n hn div mem
    exact ⟨by omega,by intro; omega⟩

end OMA.R_oeis_a300356_R1

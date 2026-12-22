import OMAStatements.S_oeis_a380739
-- oeis-a380739: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-! # Greedy matching for a symmetric relation on the natural numbers

If each row takes its least eligible unused column and the eligibility
matrix is symmetric, the resulting assignment is an involution.
-/

namespace G

theorem involution (f : ℕ → ℕ) (r : ℕ → ℕ → Prop)
    (symm : ∀ {i j}, r i j → r j i) (rel : ∀ i, r i (f i))
    (inj : Function.Injective f)
    (least : ∀ i j, r i j → (∀ k < i, f k ≠ j) → f i ≤ j) :
    Function.Involutive f := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases lt_trichotomy (f i) i with h | h | h
  · exact inj (ih _ h)
  · rw [h, h]
  have := least (f i) i (symm (rel i)) fun k hk e => by
    rcases lt_trichotomy k i with h' | rfl | h'
    · have := ih k h'
      rw [e] at this
      omega
    · omega
    · have := least i k (e ▸ symm (rel k)) fun k' hk' e' => by
        have := ih k' hk'
        rw [e'] at this
        omega
      omega
  rcases this.lt_or_eq with h' | h'
  · exact inj (inj (ih _ h'))
  · exact h'

end G

/-! # Binary weights and the greedy sequence of Sycamore

The sequence definitions follow Sudharsan Rajendiran’s LeftToSolve #58006.
-/

namespace B

export OMA.S_oeis_a380739 (wt next terms a)

abbrev PowTwo (n : ℕ) := ∃ k : ℕ, n=2^k

theorem wt_double (n : ℕ) : wt (2*n)=wt n := by
  rcases eq_or_ne n 0 with rfl|hn
  · rfl
  · simp [wt,Nat.digits_base_mul (b:=2) (by decide) (Nat.pos_of_ne_zero hn)]

theorem wt_odd (n : ℕ) : wt (2*n+1)=wt n+1 := by
  unfold wt
  rw [add_comm (2*n) 1,Nat.digits_add 2 (by decide)]
  all_goals simp <;> omega

theorem wt_shift (t n : ℕ) : wt (2^t*n)=wt n := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',mul_assoc,wt_double,ih]

theorem wt_pos {n : ℕ} (hn : 0 < n) : 0 < wt n :=
  (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn.ne')).trans_le (List.le_sum_of_mem (List.getLast_mem _))

theorem power_iff (n : ℕ) : PowTwo n ↔ wt n=1 := by
  constructor
  · rintro ⟨k,rfl⟩
    simpa only [mul_one,show wt 1=1 by decide] using wt_shift k 1
  · induction n using Nat.binaryRec' with
    | zero => intro h; contradiction
    | bit b k hn ih =>
      cases b
      · change wt (2*k)=1 → _
        rw [wt_double]
        rintro hk
        obtain ⟨t,e⟩:=ih hk
        exact ⟨t+1,by change 2*k=_;rw [e,pow_succ']⟩
      · change wt (2*k+1)=1 → _
        rw [wt_odd]
        intro h
        have eq : k=0 := by
          by_contra ne
          have := wt_pos (Nat.pos_of_ne_zero ne)
          omega
        exact ⟨0,by subst k;rfl⟩

theorem a_succ (k : ℕ) : a (k+1)=next (k+1) (terms k) := rfl

theorem mem_terms {k v : ℕ} : v∈terms k ↔ ∃ i, 0 < i ∧ i ≤ k ∧ a i=v := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms,List.mem_cons,← a_succ,ih]
    constructor
    · rintro (e|⟨i,hi,hle,e⟩)
      exacts [⟨k+1,by omega,le_rfl,e.symm⟩, ⟨i,hi,by omega,e⟩]
    · rintro ⟨i,hi,h,e⟩
      rcases h.lt_or_eq with lt|rfl
      exacts [Or.inr ⟨i,hi,by omega,e⟩, Or.inl e.symm]

theorem specs {k : ℕ} (hp : ¬ PowTwo (k+1)) :
    a (k+1) ∉ terms k ∧ a (k+1) ≠ k+1 ∧ wt (a (k+1)) = wt (k+1) ∧ 1 < Nat.gcd (k+1) (a (k+1)) := by
  rw [a_succ, next, if_neg hp]
  have : (terms k).sum+k+2 < 2^((terms k).sum+k+2)*(k+1) := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  exact Nat.sInf_mem (s := {v | v ∉ terms k ∧ v ≠ k+1 ∧ wt v = wt (k+1) ∧ 1 < Nat.gcd (k+1) v})
    ⟨2^((terms k).sum+k+2)*(k+1), fun h => by have := List.le_sum_of_mem h; omega, by omega, wt_shift _ _, by rw [Nat.gcd_eq_left ⟨_, Nat.mul_comm _ _⟩]; rcases k with _|k; exacts [(hp ⟨0, rfl⟩).elim, by omega]⟩

theorem fixed_power {k : ℕ} (h : PowTwo (k+1)) : a (k+1)=k+1 := by
  rw [a_succ,next,if_pos h]


theorem weight_eq (i : ℕ) : wt (a i)=wt i := by
  cases i with
  | zero => rfl
  | succ k =>
    by_cases hp : PowTwo (k+1)
    · rw [fixed_power hp]
    · exact (specs hp).2.2.1

theorem positive {i : ℕ} (h : 0 < i) : 0 < a i :=
  Nat.pos_of_ne_zero fun e => by have := wt_pos h; rw [← weight_eq, e] at this; simp [wt] at this

theorem ordinary_fresh {i j : ℕ} (h : i < j) : a i≠a j := by
  cases j with
  | zero => omega
  | succ j =>
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · exact (positive j.succ_pos).ne
    · by_cases hp : PowTwo (j+1)
      · intro eq
        have val : a i=j+1 := eq.trans (fixed_power hp)
        have pi : PowTwo i := (power_iff i).mpr (by rw [← weight_eq i,val];exact (power_iff _).mp hp)
        cases i with
        | zero => omega
        | succ i => rw [fixed_power pi] at val;omega
      · intro eq
        apply (specs hp).1
        exact mem_terms.mpr ⟨i,hi,by omega,eq⟩

theorem injective : Function.Injective a := fun i j e => by
  rcases lt_trichotomy i j with h|h|h
  exacts [(ordinary_fresh h e).elim, h, (ordinary_fresh h e.symm).elim]

def eligible (i j : ℕ) : Prop :=
  (i=j ∧ (i=0 ∨ PowTwo i)) ∨
  (0 < i ∧ 0 < j ∧ i≠j ∧ wt i=wt j ∧ 1 < Nat.gcd i j)

theorem rel_symm {i j : ℕ} : eligible i j → eligible j i := by
  rintro (⟨rfl,h⟩|⟨hi,hj,hn,hw,hg⟩)
  · exact Or.inl ⟨rfl,h⟩
  · exact Or.inr ⟨hj,hi,hn.symm,hw.symm,Nat.gcd_comm i j ▸ hg⟩

theorem rel_actual (i : ℕ) : eligible i (a i) := by
  cases i with
  | zero => exact Or.inl ⟨rfl,Or.inl rfl⟩
  | succ i =>
    by_cases hp : PowTwo (i+1)
    · exact Or.inl ⟨(fixed_power hp).symm,Or.inr hp⟩
    · have h:=specs hp
      exact Or.inr ⟨by omega,positive (by omega),h.2.1.symm,h.2.2.1.symm,h.2.2.2⟩

theorem greedy_le (i j : ℕ) (rel : eligible i j) (avail : ∀ k < i,a k≠j) : a i ≤ j := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    by_cases hp : PowTwo (i+1)
    · rw [fixed_power hp]
      rcases rel with ⟨e,_⟩|⟨_,_,_,hw,_⟩
      · omega
      · have pj:=(power_iff j).mpr (hw ▸ (power_iff _).mp hp)
        by_contra! lt
        cases j with
        | zero => omega
        | succ j => exact avail _ lt (fixed_power pj)
    · rcases rel with ⟨_,hz|h⟩|⟨_,_,hne,hw,hg⟩
      · omega
      · contradiction
      · have fresh : j∉terms i := by
          intro mem
          obtain ⟨k,_,hle,e⟩:=mem_terms.mp mem
          exact avail k (by omega) e
        rw [a_succ,next,if_neg hp]
        exact Nat.sInf_le ⟨fresh,hne.symm,hw.symm,hg⟩

theorem involutive : Function.Involutive a :=
  G.involution a eligible rel_symm rel_actual injective greedy_le

theorem bijective : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  ⟨fun _ h => positive h,injective.injOn,fun j hj => ⟨a j,positive hj,involutive j⟩⟩

end B


theorem OMA.solution : type_of% @OMA.S_oeis_a380739.main := B.bijective

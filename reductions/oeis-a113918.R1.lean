import OMAStatements.S_oeis_a113918

/-! Forced interior zeros in the iterated squaring orbit. -/

namespace OMA.ZeroSplitRuns

/-- A nonzero single-digit residue modulo b² forces an interior separator
once the integer has at least three digits. -/
theorem interior_zero {b x a : ℕ} (hb : 1 < b) (_ha : 0 < a) (hab : a < b)
    (large : b^2 ≤ x) (rem : x % b^2 = a) :
    ∃ tail : List ℕ, tail ≠ [] ∧ b.digits x = a :: 0 :: tail := by
  have pos : 0 < x := lt_of_lt_of_le (by positivity) large
  have high : 0 < x / b := Nat.div_pos (by nlinarith [Nat.one_le_pow 2 b (by omega)]) (by omega)
  have low : x % b = a := by
    calc
      _ = (x % (b*b)) % b := (Nat.mod_mul_right_mod ..).symm
      _ = a := by rw [← sq, rem, Nat.mod_eq_of_lt hab]
  have mid : x / b % b = 0 := by
    rw [← Nat.mod_mul_right_div_self, ← sq, rem, Nat.div_eq_of_lt hab]
  refine ⟨b.digits (x/b/b), ?_, ?_⟩
  · have q : 0 < x/b/b := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_pos (by simpa [sq] using large) (by positivity)
    exact Nat.digits_ne_nil_iff_ne_zero.mpr q.ne'
  · rw [Nat.digits_eq_cons_digits_div hb pos.ne', Nat.digits_eq_cons_digits_div hb high.ne',
      low, mid]

/-- A first-order binomial expansion with arbitrary natural modulus. -/
private theorem linear_binomial (b n : ℕ) :
    (1+b)^n ≡ 1+n*b [MOD b^2] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pow_succ (1+b) n]
    apply (ih.mul_right (1+b)).trans
    rw [show (1+n*b)*(1+b) = (1+(n+1)*b) + n*b^2 by ring]
    simp [Nat.ModEq]

/-- Every odd Mersenne radix has an odd exponent giving residue one modulo its square. -/
theorem mersenne_period (m : ℕ) (hm : 3 ≤ m) (odd : Odd m) :
    let b := 2^m-1
    ∃ L : ℕ, 1 < L ∧ Odd L ∧ 2^L ≡ 1 [MOD b^2] := by
  let b := 2^m-1
  have powLarge : 8 ≤ 2^m := le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hm)
  have key : 2^m = 1+b := by dsimp [b]; omega
  have bo : Odd b := by
    have e : Even (2^m : ℕ) := (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
    exact Nat.odd_iff.mpr (by rw [Nat.even_iff] at e; dsimp [b]; omega)
  refine ⟨m*b, by dsimp [b]; nlinarith, odd.mul bo, ?_⟩
  change 2^(m*b) ≡ 1 [MOD b^2]
  rw [pow_mul 2 m b, key]
  apply (linear_binomial b b).trans
  simp [Nat.ModEq,sq]

/-- If the multiplier has odd period modulo b², its iterated squares return
arbitrarily late to the original single-digit residue. -/
theorem recurring_squares {b a L : ℕ} (hb : 1 < b) (ha : 1 < a) (hab : a < b)
    (hL : 1 < L) (ho : Odd L) (period : a^L ≡ 1 [MOD b^2]) (T : ℕ) :
    ∃ t ≥ T, ∃ tail : List ℕ, tail ≠ [] ∧ b.digits (a^(2^t)) = a :: 0 :: tail := by
  have cop : Nat.Coprime 2 L := Nat.coprime_two_left.mpr ho
  have et := Nat.ModEq.pow_totient cop
  let t := L.totient * (T+b^2)
  have ph : 0 < L.totient := Nat.totient_pos.mpr (by omega)
  have ht : T ≤ t := by dsimp [t]; nlinarith
  have lt : b^2 ≤ t := by dsimp [t]; nlinarith
  have exponent : 2^t ≡ 1 [MOD L] := by simpa [t,pow_mul] using et.pow (T+b^2)
  obtain ⟨c,hc⟩ : L ∣ 2^t - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow t 2 (by decide))).mp exponent.symm
  have ee : 2^t = L*c+1 := by have := Nat.one_le_pow t 2 (by decide); omega
  have eqn : a^(2^t) ≡ a [MOD b^2] := by
    rw [ee, pow_succ a (L*c),pow_mul a L c]
    simpa using (period.pow c).mul_right a
  have big : b^2 ≤ a^(2^t) := by
    exact lt.trans ((Nat.le_of_lt (Nat.lt_two_pow_self (n := t))).trans (Nat.le_of_lt (Nat.lt_pow_self ha)))
  obtain ⟨l,hl,eqDigits⟩ := interior_zero hb (by omega) hab big
    (Eq.trans eqn (Nat.mod_eq_of_lt (by nlinarith : a < b^2)))
  exact ⟨t,ht,l,hl,eqDigits⟩

/-- Every radix 2^m−1 with odd m ≥ 3 has arbitrarily late iterates of 2
whose least significant digit is 2, followed by 0 and at least one more digit. -/
theorem mersenne_splits (m T : ℕ) (hm : 3 ≤ m) (ho : Odd m) :
    ∃ t ≥ T, ∃ tail : List ℕ, tail ≠ [] ∧
      (2^m-1).digits (2^(2^t)) = 2 :: 0 :: tail := by
  obtain ⟨L,hL,odd,period⟩ := mersenne_period m hm ho
  have large : 8 ≤ 2^m := le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hm)
  exact recurring_squares (by omega) (by decide) (by omega) hL odd period T

end OMA.ZeroSplitRuns

namespace OMA.R_oeis_a113918_R1

open OMA.S_oeis_a113918

private theorem reach_chain {b x : ℕ} :
    x ∈ Reach b ↔ Relation.ReflTransGen (isChunk b) 2 x := by
  constructor
  · rintro ⟨l,c,first,last⟩
    have ne : l ≠ [] := by rintro rfl; simp at first
    rw [List.head?_eq_some_head ne,Option.some_inj] at first
    rw [List.getLast?_eq_some_getLast ne,Option.some_inj] at last
    simpa only [first,last] using List.relationReflTransGen_of_exists_isChain l c ne
  · intro h
    obtain ⟨l,ne,c,first,last⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
    exact ⟨l,c,by rw [List.head?_eq_some_head ne,first],
      by rw [List.getLast?_eq_some_getLast ne,last]⟩

private theorem whole_square {b x y : ℕ} (edge : isChunk b x y)
    (whole : 0 ∉ b.digits (x^2)) : y = x^2 := by
  obtain ⟨l,pre,post,digits,_,_,val,left,right⟩ := edge
  have pn : pre = [] := by
    by_contra ne
    have member := List.getLast_mem (l := pre) ne
    rw [left ne] at member
    exact whole (by simp [digits,member])
  have qn : post = [] := by
    by_contra ne
    have member := List.head_mem (l := post) ne
    rw [right ne] at member
    exact whole (by simp [digits,member])
  simpa [← val, ← (show b.digits (x^2) = l by simpa [pn,qn] using digits)] using
    Nat.ofDigits_digits b (x^2)

/-- Only seeds whose single-digit residue lacks an odd period still need
a separator in some pure squaring iterate. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ s ∈ Reach b, 2 ≤ s →
    ¬ (s < b ∧ ∃ L : ℕ, 1 < L ∧ Odd L ∧ s^L ≡ 1 [MOD b^2]) →
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s^(2^n))

/-- Bound the sizes of new seeds produced specifically by squares that contain a zero. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ B : ℕ, ∀ x ∈ Reach b, 0 ∈ b.digits (x^2) →
    ∀ y : ℕ, isChunk b x y → y ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113918.main := by
  classical
  intro residual reset b hb
  obtain ⟨B,bounded⟩ := reset b hb
  let S := {s : ℕ | s ∈ Reach b ∧ s ≤ max 2 B}
  let Run (s : ℕ) := {y : ℕ | ∃ t : ℕ, y = s^(2^t) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ t → 0 ∉ b.digits (s^(2^j))}
  have reps {y : ℕ} (hy : Relation.ReflTransGen (isChunk b) 2 y) :
      ∃ s ∈ S, y ∈ Run s := by
    induction hy with
    | refl =>
      exact ⟨2, ⟨reach_chain.mpr .refl,le_max_left ..⟩, 0, by simp, by omega⟩
    | @tail x y prior edge ih =>
      by_cases hz : 0 ∈ b.digits (x^2)
      · refine ⟨y, ⟨reach_chain.mpr (prior.tail edge),
          (bounded x (reach_chain.mpr prior) hz y edge).trans (le_max_right ..)⟩, 0, by simp, by omega⟩
      · obtain ⟨s,hs,t,heq,hclean⟩ := ih
        have exponent : (s^(2^t))^2 = s^(2^(t+1)) := by rw [← pow_mul, pow_succ 2 t]
        have ey := whole_square edge hz
        refine ⟨s,hs,t+1,by rw [ey,heq,exponent],?_⟩
        intro j hj hjt
        rcases (show j ≤ t ∨ j = t+1 by omega) with old | rfl
        · exact hclean _ hj old
        · simpa only [heq,exponent] using hz
  have fs : S.Finite := (Set.finite_Iic (max 2 B)).subset fun _ h => h.2
  have fr (s : ℕ) (hs : s ∈ S) : (Run s).Finite := by
    by_cases small : s < 2
    · refine (Set.finite_Iic 1).subset ?_
      rintro y ⟨t,rfl,_⟩
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp [Set.mem_Iic]
    have stop : ∃ j : ℕ, 1 ≤ j ∧ 0 ∈ b.digits (s^(2^j)) := by
      by_cases good : s < b ∧ ∃ L : ℕ, 1 < L ∧ Odd L ∧ s^L ≡ 1 [MOD b^2]
      · obtain ⟨hsb,L,hL,odd,period⟩ := good
        obtain ⟨t,ht,tail,_,hit⟩ := OMA.ZeroSplitRuns.recurring_squares
          (by omega) (by omega) hsb hL odd period 1
        exact ⟨t,ht,by simp [hit]⟩
      · exact residual b hb s hs.1 (by omega) good
    obtain ⟨j,hj,hit⟩ := stop
    apply ((Set.finite_Iio j).image (fun t : ℕ => s^(2^t))).subset
    rintro y ⟨t,rfl,sofar⟩
    exact ⟨t,lt_of_not_ge (fun h => sofar j hj h hit),rfl⟩
  apply (fs.biUnion fr).subset
  intro y hy
  obtain ⟨s,hs,hsy⟩ := reps (reach_chain.mp hy)
  exact Set.mem_iUnion₂.mpr ⟨s,hs,hsy⟩

/-- Both residual statements are also necessary. In particular, the
unrestricted sizes of squares without separators do not enter the reset bound. -/
theorem finiteness_iff : (∀ b : ℕ, 2 ≤ b → (Reach b).Finite) ↔ H1 ∧ H2 := by
  constructor
  · intro finite
    constructor
    · intro b hb s hs hs2 _
      by_contra! noZero
      have reachable (t : ℕ) : s^(2^t) ∈ Reach b := by
        induction t with
        | zero => simpa using hs
        | succ t ih =>
          let x := s^(2^t)
          have e : x^2 = s^(2^(t+1)) := by dsimp [x]; rw [← pow_mul,pow_succ 2 t]
          have nz : x^2 ≠ 0 := by dsimp [x]; positivity
          have no : 0 ∉ b.digits (x^2) := e ▸ noZero (t+1) (by omega)
          have edge : isChunk b x (x^2) := by
            refine ⟨b.digits (x^2), [], [], by simp, Nat.digits_ne_nil_iff_ne_zero.mpr nz,
              no, Nat.ofDigits_digits _ _, by simp, by simp⟩
          simpa only [← e] using reach_chain.mpr ((reach_chain.mp ih).tail edge)
      obtain ⟨M,bound⟩ := (finite b hb).bddAbove
      have upper := bound (reachable M)
      have lower : M < s^(2^M) := (Nat.lt_two_pow_self (n := M)).trans (Nat.lt_pow_self hs2)
      exact (not_lt_of_ge upper) lower
    · intro b hb
      obtain ⟨M,bound⟩ := (finite b hb).bddAbove
      exact ⟨M,fun _ hx _ _ edge => bound (reach_chain.mpr ((reach_chain.mp hx).tail edge))⟩
  · rintro ⟨h₁,h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a113918_R1

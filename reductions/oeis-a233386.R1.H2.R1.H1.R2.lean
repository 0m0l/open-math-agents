import OMAReductions.R_oeis_a233386_R1_H2_R1

-- Credit: 李金城 (@LJC0529), AI-assisted with Codex (GPT-6).
-- Sun's totient-product conjecture, OEIS A233386.
-- This proof uses the merged lemmas of @i-qedaudit and the earlier split
-- by @perturbedmuffin. Related pending work by @sunidhiashtekar in
-- #222720 and #222784 uses four-part switches with binary fillers.
-- Here one part encodes an octal digit, and a three-part switch suffices.
-- For k ≥ 160 we cover 3*k through 2^(3*(k-3*log₂(k)-9)), inclusive.

namespace OMA.R_oeis_a233386_R1_H2_R1_H1_R2

open OMA.R_oeis_a233386_R1_H2_R1

lemma eightScale (l : List ℕ) :
    ∃ z : ℕ, ((l.map (fun x => 8*x)).map Nat.totient).prod =
      (l.map Nat.totient).prod * 2^z := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨u, hu⟩ := phi_scale_ratio a
    have he : (8*a).totient = a.totient * 2^u * 2^2 := by
      rw [show 8*a = a*2^(2+1) by ring, phi_scaled_power, hu]
    refine ⟨u+2+z, ?_⟩
    simp only [List.map_cons, List.prod_cons, hz, he, pow_add]
    ring

-- Representatives for 0 and 7 are 8 and 15. All eight totients are powers of two.
lemma octDigit (n : ℕ) :
    ∃ r u : ℕ, 1 ≤ r ∧ r ≤ 15 ∧ r % 8 = n % 8 ∧ r.totient = 2^u := by
  have h : ∀ i : Fin 8, ∃ r : Fin 16, ∃ u : Fin 4,
      1 ≤ r.val ∧ r.val % 8 = i.val ∧ r.val.totient = 2^u.val := by decide
  obtain ⟨r,u,hr,he,hp⟩ := h ⟨n%8, by omega⟩
  exact ⟨r.val, u.val, hr, by omega, he, hp⟩

lemma bigOct (s : ℕ) (hs : 6 ≤ s) : 8*s+15 ≤ 2^(s+1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ 2 (s+1)]; omega

lemma octParts (s n : ℕ) (hs : 6 ≤ s) (lo : s ≤ n) (hi : n < 2^(3*(s-4))) :
    ∃ l : List ℕ, l.length = s ∧ l.sum = n ∧ (∀ v ∈ l, 0 < v) ∧
      ∃ z : ℕ, (l.map Nat.totient).prod = 2^z := by
  induction s, hs using Nat.le_induction generalizing n with
  | base =>
    obtain ⟨l,hl,hn,h⟩ := binary_parts 6 n lo hi
    exact ⟨l,hl,hn,totient_of_binary h⟩
  | succ s hs ih =>
    by_cases small : n < 2^(s+1)
    · obtain ⟨l,hl,hn,h⟩ := binary_parts (s+1) n lo small
      exact ⟨l,hl,hn,totient_of_binary h⟩
    obtain ⟨r,u,hr,h15,he,hp⟩ := octDigit n
    have := bigOct s hs
    rw [show 3*(s+1-4) = 3*(s-4)+3 by omega, pow_add, show 2^3 = 8 by decide] at hi
    obtain ⟨l,hl,hn,hpos,z,hz⟩ := ih ((n-r)/8) (by omega) (by omega)
    obtain ⟨w,hw⟩ := eightScale l
    refine ⟨r :: l.map (fun x => 8*x), by simp [hl], ?_, ?_, u+(z+w), ?_⟩
    · rw [List.sum_cons, scaled_sum, hn]; omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · omega
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact Nat.mul_pos (by decide) (hpos _ ha)
    · rw [List.map_cons, List.prod_cons, hp, hw, hz, pow_add 2 u, pow_add 2 z]

-- The entries below are exponents e encoding parts 2^(e+1).
-- The triples (w+1,0,0) and (w,w,1) cost the same and differ by w in exponent sum.
lemma extendBank {t A B L : ℕ}
    (bank : ∀ j : ℕ, j ≤ L → ∃ l : List ℕ, l.length = t ∧
      (l.map (fun e => 2^(e+1))).sum = A ∧ l.sum = B+j ∧ 0 ∈ l ∧ 1 ∈ l)
    (w : ℕ) (hw : w ≤ L+1) :
    ∀ j : ℕ, j ≤ L+w → ∃ l : List ℕ, l.length = t+3 ∧
      (l.map (fun e => 2^(e+1))).sum = A+(2^(w+2)+4) ∧
      l.sum = B+(w+1)+j ∧ 0 ∈ l ∧ 1 ∈ l := by
  intro j hj
  by_cases h : j ≤ L
  · obtain ⟨l,hl,ha,hb,h0,h1⟩ := bank j h
    refine ⟨(w+1)::0::0::l, by simp [hl], ?_, ?_, by simp, by simp [h1]⟩
    · simp only [List.map_cons, List.sum_cons, ha]
      ring
    · simp only [List.sum_cons, hb]; omega
  · obtain ⟨l,hl,ha,hb,h0,h1⟩ := bank (j-w) (by omega)
    refine ⟨w::w::1::l, by simp [hl], ?_, ?_, by simp [h0], by simp⟩
    · simp only [List.map_cons, List.sum_cons, ha]
      rw [pow_succ 2 (w+1)]
      ring
    · simp only [List.sum_cons, hb]; omega

lemma bitBank (b cap : ℕ) (hcap : 2^b ≤ 2*cap) :
    ∃ A B : ℕ, A ≤ 6+b*(2^(cap+2)+4) ∧
      ∀ j : ℕ, j ≤ 2^b-1 → ∃ l : List ℕ, l.length = 2+3*b ∧
        (l.map (fun e => 2^(e+1))).sum = A ∧ l.sum = B+j ∧ 0 ∈ l ∧ 1 ∈ l := by
  induction b with
  | zero =>
    refine ⟨6,1,by simp,?_⟩
    intro j hj
    have : j = 0 := by simpa using hj
    subst j
    exact ⟨[0,1],by decide⟩
  | succ b ih =>
    rw [pow_succ] at hcap
    have hp := Nat.two_pow_pos b
    obtain ⟨A,B,hA,h⟩ := ih (by omega)
    have hle : 2^(2^b+2) ≤ 2^(cap+2) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨A+(2^(2^b+2)+4),B+(2^b+1),?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [show 2+3*(b+1) = 2+3*b+3 by omega,
          show 2^(b+1)-1 = 2^b-1+2^b by rw [pow_succ]; omega]
      exact extendBank h (2^b) (by omega)

-- Fill the unused slots in base eight, then choose the control exponent
-- modulo k. Two reserved entries ensure distinct parts.
lemma combine {k n t A B : ℕ} (slots : t+6 ≤ k) (low : A+k ≤ n)
    (high : n ≤ 2^(3*(k-t-4))) (paid : 0 < A)
    (bank : ∀ j : ℕ, j < k → ∃ l : List ℕ, l.length = t ∧
      (l.map (fun e => 2^(e+1))).sum = A ∧ l.sum = B+j ∧ 0 ∈ l ∧ 1 ∈ l) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ u : ℕ, ∏ i, (x i).totient = u^k := by
  obtain ⟨f,hf,hs,fp,z,hz⟩ := octParts (k-t) (n-A) (by omega) (by omega) (by omega)
  obtain ⟨j,u,hj,he⟩ := balanced_exponent (B+z) k (by omega)
  obtain ⟨l,hl,ha,hb,h0,h1⟩ := bank j hj
  let base := l.map (fun e => 2^(e+1)) ++ f
  have blen : base.length=k := by simp [base,hl,hf]; omega
  have bsum : base.sum=n := by simp [base,ha,hs]; omega
  have htwo : 2 ∈ base := List.mem_append_left _ (List.mem_map.mpr ⟨0,h0,rfl⟩)
  have hfour : 4 ∈ base := List.mem_append_left _ (List.mem_map.mpr ⟨1,h1,rfl⟩)
  apply index_parts (t := 2^u) base blen bsum _ htwo hfour (by decide)
  · have prod : ((l.map (fun e => 2^(e+1))).map Nat.totient).prod = 2^l.sum := by
      simpa only [List.map_map, Function.comp_def, one_mul, mul_one,
        show Nat.totient 2 = 1 by decide, one_pow] using scaled_block_product 1 l
    unfold base
    rw [List.map_append, List.prod_append, prod, hb, hz, ← pow_add, ← pow_mul,
      show B+j+z = u*k by rw [Nat.mul_comm u k]; omega]
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      positivity
    · exact fp _ h

-- For the lower interval we combine the existing 40-entry construction
-- with octal parts. This pays for the larger switches used above it.
lemma middleRange (k n : ℕ) (hk : 160 ≤ k) (lo : 100*k < n)
    (hi : n ≤ 2^(k/2+k/10+4)) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ u : ℕ, ∏ i, (x i).totient = u^k := by
  let b := (k+67)/69
  have hb : 0 < b := by dsimp [b]; omega
  have hslot : 40*b+6 ≤ k := by dsimp [b]; omega
  have hpow : k/2+k/10+4 ≤ 3*(k-40*b-4) := by
    dsimp [b]
    by_cases h : k < 209
    · have : (k+67)/69 ≤ 3 := by omega
      omega
    · omega
  apply combine (A:=354*b) (B:=13*b) hslot (by dsimp [b]; omega)
    (hi.trans (Nat.pow_le_pow_right (by decide) hpow)) (by omega)
  intro j hj
  obtain ⟨l,hl,ha,hz,hm⟩ := blocks b j (by dsimp [b]; omega)
  exact ⟨l,hl,ha,hz,hm hb⟩

lemma expTen (a : ℕ) (ha : 16 ≤ a) : 10*a+10 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

lemma bankCost (k : ℕ) (hk : 160 ≤ k) :
    6+(Nat.log 2 k+1)*(2^(k/2+2)+4)+k ≤ 2^(k/2+k/10+4) := by
  have hh := expTen (k/10) (by omega)
  have hlog : Nat.log 2 k < k/10 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hp : 4 ≤ 2^(k/2+2) :=
    (show 2^2 ≤ 2^(k/2+2) from Nat.pow_le_pow_right (by decide) (by omega))
  have hmul := Nat.mul_le_mul (show Nat.log 2 k+1 ≤ 2^(k/10) by omega)
    (show 2^(k/2+2)+4 ≤ 2^(k/2+2)*2 by omega)
  have hb := Nat.mul_le_mul_left (2^(k/10)) hp
  rw [show k/2+k/10+4 = k/10+(k/2+2)+2 by omega,
    pow_add 2 (k/10+(k/2+2)) 2, pow_add 2 (k/10) (k/2+2)]
  rw [← Nat.mul_assoc] at hmul
  omega

lemma logBudget (k : ℕ) (hk : 160 ≤ k) : Nat.log 2 k < k/16 := by
  have bound : ∀ a : ℕ, 10 ≤ a → 16*a+16 ≤ 2^a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ]; omega
  have := bound (k/16) (by omega)
  exact Nat.log_lt_of_lt_pow (by omega) (by omega)

/-- For all k ≥ 160 the conjecture holds on an interval of exponential
growth with base eight, up to a polynomial loss. -/
theorem octalRange (k n : ℕ) (hk : 160 ≤ k) (lo : 3*k ≤ n)
    (hi : n ≤ 2^(3*(k-3*Nat.log 2 k-9))) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ u : ℕ, ∏ i, (x i).totient = u^k := by
  by_cases short : n ≤ 100*k
  · exact linear_range k n (by omega) lo short
  by_cases mid : n ≤ 2^(k/2+k/10+4)
  · exact middleRange k n hk (by omega) mid
  let b := Nat.log 2 k
  have hb : b < k/16 := logBudget k hk
  have hl : 2^b ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hu : k < 2^b*2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  -- Since 2^b is even, all b initial widths are at most floor(k/2).
  have hbpos : 0 < b := by
    by_contra! h
    rw [show b=0 by omega] at hu
    norm_num at hu
    omega
  have hcap : 2^b ≤ 2*(k/2) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
    rw [ha,pow_succ] at hl ⊢
    omega
  obtain ⟨A,B,hA,h⟩ := bitBank b (k/2) hcap
  let w := k-2^b
  have hw : w ≤ k/2 := by dsimp [w]; omega
  have he := extendBank h w (by dsimp [w]; omega)
  have hc := bankCost k hk
  change 6+(b+1)*(2^(k/2+2)+4)+k ≤ _ at hc
  rw [Nat.succ_mul] at hc
  have hm : 2^(w+2) ≤ 2^(k/2+2) := Nat.pow_le_pow_right (by decide) (by omega)
  apply combine (t:=2+3*b+3) (A:=A+(2^(w+2)+4)) (B:=B+(w+1))
    (by omega) (by omega) _ (by positivity)
  · intro j hj
    exact he j (by dsimp [w]; omega)
  · rwa [show k-(2+3*b+3)-4 = k-3*Nat.log 2 k-9 by dsimp [b]; omega]

/-- In particular all n between 3k and 4^k are covered. -/
theorem fourRange (k n : ℕ) (hk : 160 ≤ k) (lo : 3*k ≤ n) (hi : n ≤ 4^k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ u : ℕ, ∏ i, (x i).totient = u^k := by
  have := logBudget k hk
  rw [show 4 = 2^2 by decide, ← pow_mul] at hi
  exact octalRange k n hk lo (hi.trans (Nat.pow_le_pow_right (by decide) (by omega)))

-- Keep the two disjoint cofactor ranges as separate residual problems.
def H1 : Prop :=
  ∀ k p m : ℕ, 3 ≤ k → p.Prime → 0 < m → m+1 < p+k →
    m ≤ k → 100*k < p*m →
    (700 ≤ k → ∀ q : ℕ, q ∣ p*m → 6*k < q → 2^(k/3) < q) →
    (160 ≤ k → 2^(3*(k-3*Nat.log 2 k-9)) < p*m) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p*m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

def H2 : Prop :=
  ∀ k p m : ℕ, 3 ≤ k → p.Prime → 0 < m → m+1 < p+k →
    2*k ≤ m → m < 3*k → 100*k < p*m →
    (700 ≤ k → ∀ q : ℕ, q ∣ p*m → 6*k < q → 2^(k/3) < q) →
    (160 ≤ k → 2^(3*(k-3*Nat.log 2 k-9)) < p*m) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p*m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

theorem main : H1 → H2 → OMA.R_oeis_a233386_R1_H2_R1.H1 := by
  intro small large k p m hk hp hm gap split high excl
  by_cases h : 160 ≤ k ∧ p*m ≤ 2^(3*(k-3*Nat.log 2 k-9))
  · exact octalRange k (p*m) h.1 (by omega) h.2
  have tail : 160 ≤ k → 2^(3*(k-3*Nat.log 2 k-9)) < p*m := by omega
  rcases split with hs | ⟨hl,hu⟩
  · exact small k p m hk hp hm gap hs high excl tail
  · exact large k p m hk hp hm gap hl hu high excl tail

end OMA.R_oeis_a233386_R1_H2_R1_H1_R2

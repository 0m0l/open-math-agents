import OMAStatements.S_oeis_a077594

/-!
# A077594. Inverting palindrome visits in reverse-and-add

Source: https://oeis.org/A077594, Conjecture 2.
Credit: @Cameron-Lyons using Codex.

I restart at the SECOND palindromic visit. The bound from there is
eleven, including the restart. This gives an equivalent problem on a
smaller set of words. The four bounds below remain open.

The first three cases are tests on the digits alone. They describe
exactly the words that can follow a palindrome in one or two steps.
H1 is digitwise halving. For H2 take an odd palindrome W and ask if
W = 11D without carries. Subtract the previously recovered digit from
each new digit of W, starting and ending with zero. For H3 determine
binary carries by a recurrence using the residues modulo four.

Theorem two_step_iff proves the two inverse tests, including both
constructions. Moreover, for any palindrome beginning in 1, the
carry-free factorization is necessary and sufficient to have ANY
palindromic past, however distant (leading_one_iff). The key step is
carry_symmetry, where a discrepancy on a raw sum of 9 forces another
discrepancy one position closer to the end. H4 thus has first digit
at least 2. For odd words in H4, decimal length is constant over the
last two steps of a shortest history.

See LeftToSolve notes #2967238, #2967239, #2967254, #2967466 and
#2967467. The single-step dichotomy uses the argument in #2434841
by @brennanmceachran. The sharp example comes from the orbit in OEIS
A077594 and A090075.
-/

namespace OMA.R_oeis_a077594_R1
open OMA.S_oeis_a077594

lemma digit_at (l : List ℕ) (h : ∀ a ∈ l, a < 10) (i : ℕ) :
    l.getD i 0 = Nat.ofDigits 10 l / 10^i % 10 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide) l h]
  have bound : ∀ a ∈ l.drop i, a < 10 := fun a ha => h a (List.mem_of_mem_drop ha)
  have aux : l.getD i 0 = (l.drop i).getD 0 0 := by
    simp [List.getD_eq_getElem?_getD]
  rw [aux]
  cases he : l.drop i with
  | nil => simp
  | cons d t =>
    rw [he] at bound
    have := bound d (by simp)
    simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt this]

lemma digit_nat (x i : ℕ) : (Nat.digits 10 x).getD i 0 = x / 10^i % 10 := by
  rw [digit_at _ (fun _ h => Nat.digits_lt_base (by decide) h),Nat.ofDigits_digits]

lemma digit_lt (x i : ℕ) : (Nat.digits 10 x).getD i 0 < 10 := by
  rw [digit_nat]
  exact Nat.mod_lt _ (by decide)

lemma rev_at {l : List ℕ} {i j : ℕ} (h : i+j+1=l.length) :
    l.reverse.getD i 0 = l.getD j 0 := by
  have hi : i < l.reverse.length := by rw [List.length_reverse];omega
  have hj : j < l.length := by omega
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  simp only [Option.getD_some,List.getElem_reverse]
  congr 1
  omega

lemma mirror {x i j : ℕ} (hp : isPalBase10 x) (h : i+j+1=(Nat.digits 10 x).length) :
    (Nat.digits 10 x).getD i 0 = (Nat.digits 10 x).getD j 0 := by
  have hh := rev_at h
  unfold isPalBase10 at hp
  rwa [hp] at hh

lemma top_pos (x n : ℕ) (h : (Nat.digits 10 x).length=n+1) :
    0 < (Nat.digits 10 x).getD n 0 := by
  rw [digit_nat]
  have hlo := (Nat.lt_digits_length_iff (by decide : 1<10) x).mp (show n < _ by omega)
  have hhi := (Nat.digits_length_le_iff (by decide : 1<10) x).mp h.le
  have ha := (Nat.le_div_iff_mul_le (by positivity : 0 < 10^n)).mpr
    (by simpa using hlo : 1*10^n ≤ x)
  have hb : x / 10^n < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rwa [pow_succ'] at hhi
  rw [Nat.mod_eq_of_lt hb]
  exact ha

lemma sum_quot (a b p : ℕ) (hp : 0 < p) :
    (a+b)/p = a/p + b/p + (a%p+b%p)/p := by
  nth_rw 1 [← Nat.mod_add_div a p,← Nat.mod_add_div b p]
  rw [show a%p + p*(a/p) + (b%p + p*(b/p)) =
      a%p + b%p + p*(a/p + b/p) by ring,Nat.add_mul_div_left _ _ hp,add_comm]

lemma quotient_step (a i : ℕ) :
    a / 10^i = a / 10^i % 10 + 10*(a/10^(i+1)) := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

lemma column_trace {x : ℕ} (hx : 0 < x) :
    let n := (Nat.digits 10 x).length
    let w := Nat.digits 10 (revAdd10 x)
    0 < n ∧ (w.length=n ∨ w.length=n+1) ∧
    ∃ s c : ℕ → ℕ, 0 < s 0 ∧ c 0=0 ∧ (∀ i, c i ≤ 1) ∧
      c n=w.length-n ∧ w.getD n 0=c n ∧
      (∀ i j, i+j+1=n →
        s i=(Nat.digits 10 x).getD i 0 + (Nat.digits 10 x).getD j 0) ∧
      (∀ i j, i+j+1=n → s i = s j) ∧
      ∀ i, s i+c i=w.getD i 0 + 10*c (i+1) := by
  let n := (Nat.digits 10 x).length
  let w := Nat.digits 10 (revAdd10 x)
  let r := Nat.ofDigits 10 (Nat.digits 10 x).reverse
  let s := fun i => x/10^i%10 + r/10^i%10
  let c := fun i => (x%10^i + r%10^i)/10^i
  have hn : 0<n := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')
  have ha : x<10^n := Nat.lt_base_pow_length_digits (by decide)
  have hb : r<10^n := by
    have := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (l := (Nat.digits 10 x).reverse)
      (fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h))
    rwa [List.length_reverse] at this
  have he : revAdd10 x = x+r := rfl
  have hw : w.length=n ∨ w.length=n+1 := by
    have hl : n ≤ w.length := Nat.le_length_digits_le 10 x _ (by rw [he];omega)
    have hu : w.length ≤ n+1 := by
      apply (Nat.digits_length_le_iff (by decide) _).mpr
      rw [he,pow_succ]
      omega
    omega
  have hc : ∀ i, c i ≤ 1 := by
    intro i
    have hpow : 0 < 10^i := by positivity
    have h1 := Nat.mod_lt x hpow
    have h2 := Nat.mod_lt r hpow
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpow).mpr (by omega))
  have hxq : (x+r)/10^n = c n := by
    rw [sum_quot x r _ (by positivity),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]
    simp [c]
  have hwc : w.getD n 0=c n := by
    unfold w
    rw [digit_nat,he,hxq,Nat.mod_eq_of_lt (by have := hc n;omega)]
  have hcn : c n=w.length-n := by
    rcases hw with h|h
    · have h' : w.getD n 0=0 := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show w.length≤n by omega)]
      omega
    · have hp := top_pos (revAdd10 x) n h
      change 0 < w.getD n 0 at hp
      have := hc n
      omega
  have hs : ∀ i j, i+j+1=n →
      s i=(Nat.digits 10 x).getD i 0 + (Nat.digits 10 x).getD j 0 := by
    intro i j hij
    have hr := digit_at (Nat.digits 10 x).reverse
      (fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)) i
    rw [rev_at (j := j) hij] at hr
    rw [digit_nat x i,hr]
  refine ⟨hn,hw,s,c,?_,by simp [c,Nat.mod_one],hc,hcn,hwc,hs,?_,?_⟩
  · have h := top_pos x (n-1) (by change n=n-1+1;omega)
    rw [hs 0 (n-1) (by omega)]
    omega
  · intro i j hij
    rw [hs i j hij,hs j i (by omega),add_comm]
  · intro i
    rw [digit_nat,he]
    have hi : (x+r)/10^i=x/10^i+r/10^i+c i := sum_quot _ _ _ (by positivity)
    have hj : (x+r)/10^(i+1)=x/10^(i+1)+r/10^(i+1)+c (i+1) := sum_quot _ _ _ (by positivity)
    have hu := quotient_step x i
    have hv := quotient_step r i
    have ht := quotient_step (x+r) i
    unfold s
    omega

lemma noCarry {n : ℕ} (s c w : ℕ → ℕ)
    (hzero : c 0=0) (hend : c n=0)
    (hs : ∀ i j, i+j+1=n → s i=s j)
    (hc : ∀ i, c i ≤ 1)
    (hw : ∀ i j, i+j+1=n → w i=w j)
    (h : ∀ i, s i+c i=w i+10*c (i+1)) :
    ∀ i, i<n → s i=w i := by
  have hs' : ∀ i j, i+j+1=n → c i=c j ∧ c (i+1)=c (j+1) := by
    intro i j hijn
    have := hs i j hijn
    have := hw i j hijn
    have := hc i
    have := hc j
    have := h i
    have := h j
    omega
  have all : ∀ i, i≤n → c i=0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      cases i with
      | zero => exact hzero
      | succ i =>
        have a := (hs' i (n-(i+1)) (by omega)).2
        cases i with
        | zero =>
          rw [show n-(0+1)+1=n by omega] at a
          exact a.trans hend
        | succ i =>
          have b := (hs' i (n-(i+1+1)+1) (by omega)).1
          have f := ih i (by omega) (by omega)
          omega
  intro i hi
  have := h i
  have := all i (by omega)
  have := all (i+1) hi
  omega

lemma overflow {n : ℕ} (s c w : ℕ → ℕ)
    (hn : 0<n) (hzero : c 0=0) (hend : c n=1) (htop : w n=1)
    (hs : ∀ i j, i+j+1=n → s i=s j)
    (hc : ∀ i, c i ≤ 1)
    (hb : ∀ i, w i<10)
    (hw : ∀ i j, i+j=n → w i=w j)
    (h : ∀ i, s i+c i=w i+10*c (i+1)) :
    ∀ i, i<n → s i=11*c (i+1) := by
  intro i
  induction i with
  | zero =>
    intro _
    have := hw 0 n (by omega)
    have := hs 0 (n-1) (by omega)
    have := h 0
    have ht := h (n-1)
    rw [show n-1+1=n by omega] at ht
    have := hc (n-1)
    have := hc (0+1)
    omega
  | succ i ih =>
    intro hi
    have a := ih (by omega)
    have b := hs i (n-(i+1)) (by omega)
    have d := hw (i+1) (n-(i+1)) (by omega)
    have f := h (n-(i+1))
    have g := h (i+1)
    have := hc (i+1)
    have := hc (n-(i+1))
    have := hb (n-(i+1))
    have eq : c (n-(i+1)+1) = c (i+1) := by
      have := hc (n-(i+1)+1)
      omega
    have eq' : s (i+1)=10*c (i+1+1)+c (n-(i+1)) := by omega
    have u := hs (i+1) (n-(i+2)) (by omega)
    have v := h (n-(i+2))
    rw [show n-(i+2)+1=n-(i+1) by omega] at v
    have := hc (n-(i+2))
    have := hb (n-(i+2))
    have := hc (i+1+1)
    by_cases hk : c (i+1+1)=0 <;> omega

lemma step_cases {x : ℕ} (hx : 0 < x) (hp : isPalBase10 (revAdd10 x)) :
    let n := (Nat.digits 10 x).length
    let W := Nat.digits 10 (revAdd10 x)
    (W.length=n ∧ ∀ i j, i+j+1=n →
      (Nat.digits 10 x).getD i 0 + (Nat.digits 10 x).getD j 0 = W.getD i 0) ∨
    (W.length=n+1 ∧ W.getD 0 0=1 ∧ ∃ d : ℕ → ℕ, d 0=0 ∧ d W.length=0 ∧
      ∀ i, i<W.length → W.getD i 0 = d i + d (i+1)) := by
  let n := (Nat.digits 10 x).length
  let W := Nat.digits 10 (revAdd10 x)
  let w := fun i => W.getD i 0
  obtain ⟨hn,hw,s,c,_,hz,hc,hen,ht,hd,hs,h⟩ := column_trace hx
  change c n=W.length-n at hen
  change w n=c n at ht
  change ∀ i, s i+c i=w i+10*c (i+1) at h
  rcases hw with he|he
  · change W.length=n at he
    left
    have H := noCarry (n := n) s c w hz (by omega) hs hc
      (fun i j ij => mirror hp (ij.trans he.symm)) h
    refine ⟨he,?_⟩
    intro i j hij
    rw [← hd i j hij]
    exact H i (by omega)
  · change W.length=n+1 at he
    right
    have hh : w n=1 := by omega
    have wpal : ∀ i j, i+j=n → w i=w j :=
      fun i j ij => mirror hp (by change i+j+1=W.length;omega)
    have B := overflow (n := n) s c w hn hz (by omega) hh hs hc
      (digit_lt _) wpal h
    let d := fun i => if i≤n then c i else 0
    refine ⟨he,(wpal 0 n (by omega)).trans hh,d,?_,?_,?_⟩
    · simp [d,hz]
    · change d W.length=0
      simp [d,he]
    · intro i hi
      change i < W.length at hi
      change w i=d i+d (i+1)
      by_cases hm : i<n
      · have := B i hm
        have := h i
        simp only [d, if_pos hm.le, if_pos (show i+1≤n from hm)]
        omega
      · have : i=n := by omega
        subst i
        simp [d,ht]

lemma add_pos {x : ℕ} (hx : 0<x) : 0 < revAdd10 x := by
  unfold revAdd10
  omega

lemma pal_double {x : ℕ} (hx : isPalBase10 x) :
    revAdd10 x = x+x := by
  unfold revAdd10
  unfold isPalBase10 at hx
  rw [hx,Nat.ofDigits_digits]

lemma pal_step_even {x : ℕ} (hx : 0 < x) (hp : isPalBase10 x)
    (hw : isPalBase10 (revAdd10 x)) :
    ∀ i, i < (Nat.digits 10 (revAdd10 x)).length →
      Even ((Nat.digits 10 (revAdd10 x)).getD i 0) := by
  rcases step_cases hx hw with ⟨he,h⟩|⟨_,hw,_⟩
  · intro i hi
    let j := (Nat.digits 10 x).length-(i+1)
    have hji : i+j+1=(Nat.digits 10 x).length := by unfold j;omega
    exact ⟨_,(h i j hji).symm.trans (congrArg ((Nat.digits 10 x).getD i 0 + ·)
      (mirror hp hji).symm)⟩
  · rw [digit_nat,pal_double hp] at hw
    simp only [pow_zero,Nat.div_one] at hw
    omega

lemma carry_symmetry {n : ℕ} (s c x : ℕ → ℕ)
    (htop : x n=1) (hc : ∀ i, c i≤1) (hx : ∀ i, x i<10)
    (hs : ∀ i j, i+j+1=n → s i=s j)
    (h : ∀ i, s i+c i=x i+10*c (i+1))
    (hpair : ∀ i j, i+j=n → x i+x j<10) :
    ∀ i j, i+j+1=n → c (i+1)=c (j+1) := by
  have le : ∀ i j, i+j+1=n → c (i+1) ≥ c (j+1) := by
    intro i
    induction i with
    | zero =>
      intro j hij
      have := hs 0 j hij
      have := h 0
      have := h j
      have := hpair 0 (j+1) (by omega)
      have := h (j+1)
      have := hc j
      have := hx 0
      have := hc (j+1)
      have := hc (0+1)
      have := hc 0
      have hm : x (j+1)=1 := by rwa [show j+1=n by omega]
      omega
    | succ i ih =>
      intro j hij
      have := hs (i+1) j hij
      have := h (i+1)
      have := h j
      have hp := hpair (i+1) (j+1) (by omega)
      have hj := h (j+1)
      have := hc j
      have := hx (i+1)
      have := hc (j+1)
      have := hc (i+1)
      have := hc (i+1+1)
      have hg := ih (j+1) (by omega)
      omega
  intro i j hij
  exact Nat.le_antisymm (le j i (by omega)) (le i j hij)

lemma growth_factor {n : ℕ} (s c x : ℕ → ℕ)
    (hz : c 0=0) (ht : x n=c n) (hen : c n=1) (hc : ∀ i, c i≤1)
    (hx : ∀ i, x i<10) (hs : ∀ i j, i+j+1=n → s i=s j)
    (h : ∀ i, s i+c i=x i+10*c (i+1))
    (hpair : ∀ i j, i+j=n → x i+x j<10) :
    ∃ d : ℕ → ℕ, d 0=0 ∧ d (n+1)=0 ∧
      ∀ i j, i+j=n → x i+x j=d i+d (i+1) := by
  have sym := carry_symmetry s c x (ht.trans hen) hc hx hs h hpair
  let d := fun i => if 0 < i ∧ i ≤ n then s (i-1)-9*c i else 0
  have dsym : ∀ i j, i+j=n → d (j+1)=d i := by
    intro i j hij
    cases i with
    | zero =>
      have : j=n := by omega
      simp [this,d]
    | succ i =>
      have he : i+j+1=n := by omega
      simp [d,show j+1≤n by omega,show i+1≤n by omega,hs i j he,sym i j he]
  have he : ∀ i j, i+j=n → x i+c j=d (i+1)+c i := by
    intro i j hij
    by_cases hi : i<n
    · have hh := h i
      have := hc i
      have hcj : c (i+1)=c j := by
        have := sym i (j-1) (by omega)
        rwa [show j-1+1=j by omega] at this
      simp [d,show i+1≤n from hi]
      by_cases z : c (i+1)=0 <;> omega
    · have hi' : i=n := by omega
      have hj : j=0 := by omega
      simp [hi',hj,d,hz,ht]
  refine ⟨d,by simp [d],by simp [d],?_⟩
  intro i j hij
  have := he i j hij
  have := he j i (by omega)
  have := dsym i j hij
  omega

lemma stable_or_factor {y : ℕ} (hy : 0<y)
    (hp : isPalBase10 (revAdd10 (revAdd10 y))) :
    let W := Nat.digits 10 (revAdd10 (revAdd10 y))
    (∃ d : ℕ → ℕ, d 0=0 ∧ d W.length=0 ∧
      ∀ i, i<W.length → W.getD i 0=d i+d (i+1)) ∨
    (2 ≤ revAdd10 (revAdd10 y)%10 ∧
      (Nat.digits 10 y).length=(Nat.digits 10 (revAdd10 y)).length ∧
      (Nat.digits 10 (revAdd10 y)).length=W.length) := by
  let n := (Nat.digits 10 y).length
  let X := Nat.digits 10 (revAdd10 y)
  let W := Nat.digits 10 (revAdd10 (revAdd10 y))
  let x := fun i => X.getD i 0
  have hx : ∀ i, x i<10 := digit_lt _
  have hw : ∀ i, W.getD i 0<10 := digit_lt _
  have h0 : W.getD 0 0=revAdd10 (revAdd10 y)%10 := by
    unfold W
    rw [digit_nat,pow_zero,Nat.div_one]
  rcases step_cases (add_pos hy) hp with ⟨he,hpair⟩|⟨_,_,hh⟩
  · change W.length=X.length at he
    change ∀ i j, i+j+1=X.length → x i+x j=W.getD i 0 at hpair
    obtain ⟨hn,hlen,s,c,hs0,hz,hc,hcend,ht,_,hs,h⟩ := column_trace hy
    change 0<n at hn
    change X.length=n ∨ X.length=n+1 at hlen
    change c n=X.length-n at hcend
    change x n=c n at ht
    change ∀ i, s i+c i=x i+10*c (i+1) at h
    rcases hlen with hlen|hlen
    · have hcn : c n=0 := by omega
      have hm := hpair 0 (n-1) (by omega)
      have hA := h 0
      have hB := h (n-1)
      rw [show n-1+1=n by omega] at hB
      have := hs 0 (n-1) (by change 0+(n-1)+1=n;omega)
      have := hx (n-1)
      have := hx 0
      have := hc (0+1)
      exact Or.inr ⟨by omega,hlen.symm,he.symm⟩
    · have ha : ∀ i j, i+j=n → x i+x j<10 := by
        intro i j ij
        rw [hpair i j (by omega)]
        exact hw _
      obtain ⟨d,hd,hdn,hpair'⟩ := growth_factor (n:=n) s c x hz ht (by omega) hc hx hs h ha
      refine Or.inl ⟨d,hd,?_,?_⟩
      · change d W.length=0
        rwa [he,hlen]
      · intro i hi
        change i<W.length at hi
        change W.getD i 0=_
        rw [← hpair i (n-i) (by omega)]
        exact hpair' i (n-i) (by omega)
  · exact Or.inl hh

/-- A palindrome ending in 1 that has two predecessors is a carry-free
multiple of eleven. The quotient digits are indexed starting at one. -/
lemma two_steps {y : ℕ} (hy : 0<y)
    (hp : isPalBase10 (revAdd10 (revAdd10 y)))
    (hone : revAdd10 (revAdd10 y)%10=1) :
    let W := Nat.digits 10 (revAdd10 (revAdd10 y))
    ∃ d : ℕ → ℕ, d 0=0 ∧ d W.length=0 ∧
      ∀ i, i<W.length → W.getD i 0=d i+d (i+1) := by
  rcases stable_or_factor hy hp with h|h
  · exact h
  · omega

lemma pal_history {p t : ℕ} (hp : 0<p) (hp' : isPalBase10 p)
    (ht : 0<t) (hw : isPalBase10 (revAdd10^[t] p))
    (hone : (revAdd10^[t] p)%10=1) :
    let W := Nat.digits 10 (revAdd10^[t] p)
    ∃ d : ℕ → ℕ, d 0=0 ∧ d W.length=0 ∧
      ∀ i, i<W.length → W.getD i 0=d i+d (i+1) := by
  have good : ∀ u, 0 < revAdd10^[u] p := by
    intro u
    induction u with
    | zero => exact hp
    | succ u ih => rw [Function.iterate_succ_apply']; exact add_pos ih
  match t with
  | 0 => omega
  | 1 =>
      change revAdd10 p%10=1 at hone
      rw [pal_double hp'] at hone
      omega
  | t+2 =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hw hone ⊢
      exact two_steps (good t) hw hone

lemma at_get {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0=l[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,Option.getD_some]

lemma digits_ext {l r : List ℕ} (hlen : l.length=r.length)
    (h : ∀ i, i<l.length → l.getD i 0=r.getD i 0) : l=r := by
  apply List.ext_getElem hlen
  intro i hi hj
  rw [← at_get hi, ← at_get hj]
  exact h i hi

lemma make_pal {n : ℕ} (p : ℕ → ℕ) (hn : 0<n) (hp : 0<p 0)
    (hb : ∀ i, i<n → p i<10) (hs : ∀ i j, i+j+1=n → p i=p j) :
    ∃ u : ℕ, 0<u ∧ isPalBase10 u ∧ (Nat.digits 10 u).length=n ∧
      ∀ i, i<n → (Nat.digits 10 u).getD i 0=p i := by
  let l := (List.range n).map p
  have hl : l.length=n := by simp [l]
  have hm : ∀ i, i<n → l.getD i 0=p i := by
    intro i hi
    rw [at_get (show i < l.length by omega)]
    simp [l]
  have hv : Nat.digits 10 (Nat.ofDigits 10 l) = l := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
      rw [← at_get hi,hm i (by omega)]
      exact hb i (by omega)
    · intro hne
      rw [List.getLast_eq_getElem,← at_get,hm (l.length-1) (by omega),
        hs (l.length-1) 0 (by omega)]
      exact hp.ne'
  refine ⟨Nat.ofDigits 10 l,?_,?_,by rwa [hv],by rwa [hv]⟩
  · by_contra! h
    rw [show Nat.ofDigits 10 l=0 by omega,Nat.digits_zero] at hv
    rw [← hv,List.length_nil] at hl
    omega
  · unfold isPalBase10
    rw [hv]
    apply digits_ext (by simp)
    intro i hi
    rw [List.length_reverse] at hi
    let j := n-1-i
    have hij : i+j+1=n := by unfold j;omega
    rw [rev_at (j:=j) (by omega),hm j (by omega),hm i (by omega),hs i j hij]

lemma build_step {u w : ℕ} (he : (Nat.digits 10 u).length=(Nat.digits 10 w).length)
    (h : ∀ i j, i+j+1=(Nat.digits 10 u).length →
      (Nat.digits 10 u).getD i 0+(Nat.digits 10 u).getD j 0=(Nat.digits 10 w).getD i 0) :
    revAdd10 u=w := by
  let l := Nat.digits 10 u
  have hz : l.zipWith (· + ·) l.reverse=Nat.digits 10 w := by
    refine List.ext_getElem ?_ ?_
    · simp [he,l]
    · intro i hi hj
      have h1 : i<l.length := by simpa using hi
      have h2 : i<l.reverse.length := by simpa
      let j := l.length-1-i
      have heq : i+j+1=l.length := by unfold j;omega
      rw [List.getElem_zipWith,← at_get h1,← at_get h2,← at_get hj,rev_at heq]
      exact h i j heq
  have hv : Nat.ofDigits 10 l=u := Nat.ofDigits_digits 10 u
  change u+Nat.ofDigits 10 l.reverse=w
  exact (congrArg (· + Nat.ofDigits 10 l.reverse) hv.symm).trans
    ((Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq
      (l1:=l) (l2:=l.reverse) (by simp)).trans
      ((congrArg (Nat.ofDigits 10) hz).trans (Nat.ofDigits_digits 10 w)))

lemma half_pal {w : ℕ} (hw : 0<w) (hp : isPalBase10 w)
    (he : ∀ i, i<(Nat.digits 10 w).length → Even ((Nat.digits 10 w).getD i 0)) :
    ∃ v : ℕ, 0<v ∧ isPalBase10 v ∧ revAdd10 v=w := by
  let n := (Nat.digits 10 w).length
  let f := fun i => (Nat.digits 10 w).getD i 0
  have hn : 0<n := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hw.ne')
  have ha : 0<f 0 := by
    unfold f
    rw [mirror hp (j:=n-1) (by change 0+(n-1)+1=n;omega)]
    exact top_pos w (n-1) (by change n=n-1+1;omega)
  have hs : ∀ i j, i+j+1=n → f i=f j := fun _ _ hij => mirror hp hij
  have hh : ∀ i, i<n → f i/2 + f i/2=f i := by
    intro i hi
    obtain ⟨k,hk⟩ := he i hi
    change f i=k+k at hk
    omega
  have ht : 0<f 0/2 := by have := hh 0 hn;omega
  obtain ⟨v,hv,hvp,hlen,hd⟩ := make_pal (fun i => f i/2) hn ht
    (fun i _ => by have hu : f i<10 := digit_lt _ _;omega)
    (fun i j hij => by rw [hs i j hij])
  refine ⟨v,hv,hvp,build_step hlen ?_⟩
  intro i j hij
  rw [hlen] at hij
  rw [hd i (by omega),hd j (by omega),← hs i j hij]
  exact hh i (by omega)

lemma factor_symmetric {n : ℕ} (d : ℕ → ℕ)
    (hz : d 0=0) (he : d (n+1)=0)
    (hs : ∀ i j, i+j=n → d i+d (i+1)=d j+d (j+1)) :
    ∀ i j, i+j=n+1 → d i=d j := by
  intro i
  induction i with
  | zero =>
    intro j hj
    rw [hz,show j=n+1 by omega,he]
  | succ i ih =>
    intro j hj
    have := ih (j+1) (by omega)
    have := hs i j (by omega)
    omega

/-- On a quotient digit b use (b+9·(b mod 2))/2. Its double has the
prescribed outgoing carry regardless of the previous one. -/
lemma doubled_digit (b u v w : ℕ) (hb : b<10) (hu : u≤1) (hw : w<10)
    (h : (b+9*(b%2))/2 + (b+9*(b%2))/2 + u=w+10*v) :
    v=b%2 ∧ w+v=b+u := by
  omega

lemma first_column {n : ℕ} (d : ℕ → ℕ) (hn : 0<n)
    (h1 : d 1%2=1) (hz : d 0=0) (he : d (n+1)=0)
    (hb : ∀ i, i<n → d (i+1)<10)
    (hs : ∀ i j, i+j=n+1 → d i=d j) :
    ∃ v : ℕ, 0<v ∧ isPalBase10 v ∧
      (Nat.digits 10 (revAdd10 v)).length=n+1 ∧
      ∀ i j, i+j=n →
        (Nat.digits 10 (revAdd10 v)).getD i 0 +
        (Nat.digits 10 (revAdd10 v)).getD j 0 = d i+d (i+1) := by
  let p := fun i => (d (i+1)+9*(d (i+1)%2))/2
  have hp : 0<p 0 := by unfold p;rw [show 0+1=1 by rfl,h1];omega
  have hpb : ∀ i, i<n → p i<10 := by
    intro i hi
    have := hb i hi
    unfold p
    omega
  have hps : ∀ i j, i+j+1=n → p i=p j := by
    intro i j hij
    unfold p
    rw [hs (i+1) (j+1) (by omega)]
  obtain ⟨v,hv,hvp,hvlen,hvd⟩ := make_pal p hn hp hpb hps
  let x := fun i => (Nat.digits 10 (revAdd10 v)).getD i 0
  obtain ⟨_,hL,s,c,_,h0,hc,hen,ht,ha,_,h⟩ := column_trace hv
  rw [hvlen] at hL hen ht ha
  have hh : ∀ i, i<n → c (i+1)=d (i+1)%2 ∧ x i+c (i+1)=d (i+1)+c i := by
    intro i hi
    have hcol := h i
    have hij : i+(n-1-i)+1=n := by omega
    rw [ha i (n-1-i) hij,hvd i hi,hvd (n-1-i) (by omega),← hps _ _ hij] at hcol
    exact doubled_digit _ _ _ _ (hb i hi) (hc _) (digit_lt _ _) hcol
  have eq : ∀ i, i≤n → c i=d i%2 := by
    intro i hi
    cases i with
    | zero => simp [hz,h0]
    | succ i => exact (hh i hi).1
  have hend : c n=1 := by rw [eq n le_rfl,hs n 1 rfl,h1]
  have hlen : (Nat.digits 10 (revAdd10 v)).length=n+1 := by omega
  have hrep : ∀ i, i≤n → x i+d (i+1)%2=d (i+1)+d i%2 := by
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · unfold x
      rw [ht,he,eq _ le_rfl]
      simp
    · have hcol := (hh i hi).2
      rwa [eq (i+1) hi,eq i hi.le] at hcol
  refine ⟨v,hv,hvp,hlen,?_⟩
  intro i j hij
  change x i+x j=_
  have hi := hrep i (by omega)
  have hj := hrep j (by omega)
  rw [hs (j+1) i (by omega),hs j (i+1) (by omega)] at hj
  omega

lemma construct_ancestor {w : ℕ} (hw : 0<w) (hp : isPalBase10 w)
    (hone : w%10%2=1)
    (h : ∃ d : ℕ → ℕ, d 0=0 ∧ d (Nat.digits 10 w).length=0 ∧
      ∀ i, i<(Nat.digits 10 w).length →
        (Nat.digits 10 w).getD i 0=d i+d (i+1)) :
    ∃ p : ℕ, 0<p ∧ isPalBase10 p ∧ revAdd10 (revAdd10 p)=w := by
  obtain ⟨d,hz,he,hd⟩ := h
  let n := (Nat.digits 10 w).length-1
  have hl : (Nat.digits 10 w).length=n+1 := by
    have : 0<(Nat.digits 10 w).length :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hw.ne')
    unfold n
    omega
  rw [hl] at he hd
  have h1 : d 1%2=1 := by
    have := hd 0 (by omega)
    rw [digit_nat,pow_zero,Nat.div_one,hz,zero_add] at this
    rwa [← this]
  have hn : 0<n := by
    by_contra! hn
    rw [show n=0 by omega] at he
    rw [he] at h1
    omega
  have hb : ∀ i, i<n → d (i+1)<10 := by
    intro i hi
    have := hd i (by omega)
    have := digit_lt w i
    omega
  have hs : ∀ i j, i+j=n+1 → d i=d j := by
    apply factor_symmetric d hz he
    intro i j hij
    rw [← hd i (by omega),← hd j (by omega)]
    exact mirror hp (by omega)
  obtain ⟨p,hp0,hpp,hlen,hbond⟩ := first_column d hn h1 hz he hb hs
  refine ⟨p,hp0,hpp,build_step (hlen.trans hl.symm) ?_⟩
  intro i j hij
  rw [hbond i j (by omega),hd i (by omega)]

theorem leading_one_iff {w : ℕ} (hw : 0<w) (hp : isPalBase10 w)
    (hone : w%10=1) :
    (∃ p t : ℕ, 0<p ∧ isPalBase10 p ∧ 0<t ∧ revAdd10^[t] p=w) ↔
    (∃ d : ℕ → ℕ, d 0=0 ∧ d (Nat.digits 10 w).length=0 ∧
      ∀ i, i<(Nat.digits 10 w).length →
        (Nat.digits 10 w).getD i 0=d i+d (i+1)) := by
  constructor
  · rintro ⟨p,t,hp0,hpp,ht,rfl⟩
    exact pal_history hp0 hpp ht hp hone
  · intro h
    obtain ⟨p,hp0,hpp,he⟩ := construct_ancestor hw hp (by rw [hone]) h
    exact ⟨p,2,hp0,hpp,by decide,he⟩

lemma carry_word {p : ℕ} (hp : 0 < p) (hh : isPalBase10 p) :
    let n := (Nat.digits 10 p).length
    let X := Nat.digits 10 (revAdd10 p)
    let a := fun i => (Nat.digits 10 p).getD i 0
    0<n ∧ 0<a 0 ∧ (X.length=n ∨ X.length=n+1) ∧
    ∃ c : ℕ → ℕ, c 0=0 ∧ c n=X.length-n ∧ c (n+1)=0 ∧
      (∀ i, c i≤1) ∧ X.getD n 0=c n ∧
      (∀ i j, i+j=n+1 → c i=c j) ∧
      ∀ i, i<n → c (i+1)=a i/5 ∧ X.getD i 0=2*(a i%5)+c i := by
  let n := (Nat.digits 10 p).length
  let a := fun i => (Nat.digits 10 p).getD i 0
  let x := fun i => (Nat.digits 10 (revAdd10 p)).getD i 0
  obtain ⟨hn,hL,s,g,_,hz,hg,hend,ht,hraw,_,h⟩ := column_trace hp
  change 0<n at hn
  let c := fun i => if i≤n then g i else 0
  have hs : ∀ i j, i+j+1=n → a i=a j := fun i j hij => mirror hh hij
  have hc : ∀ i, i<n → c (i+1)=a i/5 ∧ x i=2*(a i%5)+c i := by
    intro i hi
    have eq := h i
    have hij : i+(n-1-i)+1=n := by omega
    rw [hraw i (n-1-i) hij,← mirror hh hij] at eq
    change a i+a i+g i=x i+10*g (i+1) at eq
    have := hg i
    have : x i<10 := digit_lt _ _
    simp only [c,if_pos (show i+1≤n from hi),if_pos hi.le]
    omega
  have sym : ∀ i j, i+j=n+1 → c i=c j := by
    intro i j hij
    cases i with
    | zero =>
      rw [show j=n+1 by omega]
      simp [c,hz]
    | succ i =>
      cases j with
      | zero =>
        rw [show i=n by omega]
        simp [c,hz]
      | succ j =>
        rw [(hc i (by omega)).1,(hc j (by omega)).1,hs i j (by omega)]
  have ha : 0<a 0 := by
    rw [hs 0 (n-1) (by omega)]
    exact top_pos p (n-1) (by change n=n-1+1;omega)
  have cn : c n=g n := if_pos le_rfl
  refine ⟨hn,ha,hL,c,by simp [c,hz],cn.trans hend,?_,?_,ht.trans cn.symm,sym,hc⟩
  · change c (n+1)=0
    simp [c]
  · intro i
    unfold c
    split
    · exact hg i
    · omega

lemma two_pal_no_growth {p : ℕ} (hp : 0<p) (hh : isPalBase10 p)
    (hw : isPalBase10 (revAdd10 (revAdd10 p))) :
    let X := Nat.digits 10 (revAdd10 p)
    let W := Nat.digits 10 (revAdd10 (revAdd10 p))
    W.length=X.length ∧ ∀ i j, i+j+1=X.length →
      X.getD i 0+X.getD j 0=W.getD i 0 := by
  rcases step_cases (add_pos hp) hw with H|⟨he,_,_⟩
  · exact H
  let n := (Nat.digits 10 p).length
  let X := Nat.digits 10 (revAdd10 p)
  let a := fun i => (Nat.digits 10 p).getD i 0
  obtain ⟨hn,_,hl,c,hz,hcn,_,hc,hx,_,hd⟩ := carry_word hp hh
  change 0<n at hn
  change X.length=n ∨ X.length=n+1 at hl
  obtain ⟨_,_,s,g,_,hg0,hg,hend,ht,ha,hs,h⟩ := column_trace (add_pos hp)
  let w := fun i => (Nat.digits 10 (revAdd10 (revAdd10 p))).getD i 0
  have gx : g X.length=1 := by rw [he] at hend;exact hend.trans (by omega)
  have hgrow := overflow (n:=X.length) s g w (by omega) hg0 gx (ht.trans gx)
    hs hg (digit_lt _) (fun i j h' => mirror hw (by rw [he,h'])) h
  have h0 := hgrow 0 (by omega)
  have : g (0+1)=1 := by
    have := ha 0 (X.length-1) (by change 0+(X.length-1)+1=X.length;omega)
    have := top_pos (revAdd10 p) (X.length-1)
      (by change X.length=X.length-1+1;omega)
    have := hg (0+1)
    omega
  rw [this] at h0
  have hfirst := (hd 0 hn).2
  change X.getD 0 0=2*(a 0%5)+c 0 at hfirst
  exfalso
  rcases hl with hl|hl
  · rw [ha 0 (n-1) (by change 0+(n-1)+1=X.length;omega)] at h0
    have hu := (hd (n-1) (by change n-1<n;omega)).2
    dsimp only at hu
    rw [← mirror hh (i:=0) (j:=n-1) (by change 0+(n-1)+1=n;omega)] at hu
    change X.getD (n-1) 0=2*(a 0%5)+c (n-1) at hu
    change X.getD 0 0+X.getD (n-1) 0=11*1 at h0
    have := hc (n-1)
    omega
  · rw [ha 0 n (by change 0+n+1=X.length;omega)] at h0
    change X.getD 0 0+X.getD n 0=11*1 at h0
    change X.getD n 0=c n at hx
    have := hc n
    omega

lemma ancestors_two {p : ℕ} (hp : 0<p) (hh : isPalBase10 p)
    (hw : isPalBase10 (revAdd10 (revAdd10 p))) :
    let w := revAdd10 (revAdd10 p)
    let W := Nat.digits 10 w
    let L := W.length
    (w%10%2=1 ∧ ∃ d : ℕ → ℕ, d 0=0 ∧ d L=0 ∧
      ∀ i, i<L → W.getD i 0=d i+d (i+1)) ∨
    (4≤w%10 ∧ ∃ c : ℕ → ℕ, c 0=0 ∧ c 1=0 ∧ c L=0 ∧ c (L+1)=0 ∧
      (∀ i, c i≤1) ∧ ∀ i, i<L → W.getD i 0 % 4 = c i+c (i+2)) := by
  let n := (Nat.digits 10 p).length
  let X := Nat.digits 10 (revAdd10 p)
  let W := Nat.digits 10 (revAdd10 (revAdd10 p))
  let a := fun i => (Nat.digits 10 p).getD i 0
  let x := fun i => X.getD i 0
  let f := fun i => W.getD i 0
  have hu : f 0=revAdd10 (revAdd10 p)%10 := by
    unfold f W
    rw [digit_nat,pow_zero,Nat.div_one]
  obtain ⟨hwL,hwP⟩ := two_pal_no_growth hp hh hw
  change W.length=X.length at hwL
  change ∀ i j, i+j+1=X.length → x i+x j=f i at hwP
  obtain ⟨hn,ha,hl,c,hz,hcn,hend,hc,hx,hcs,hd⟩ := carry_word hp hh
  change 0<n at hn
  change 0<a 0 at ha
  change X.length=n ∨ X.length=n+1 at hl
  change c n=X.length-n at hcn
  change c (n+1)=0 at hend
  change x n=c n at hx
  change ∀ i j, i+j=n+1 → c i=c j at hcs
  change ∀ i, i<n → c (i+1)=a i/5 ∧ x i=2*(a i%5)+c i at hd
  rcases hl with hl|hl
  · right
    have cn : c n=0 := by omega
    have co : c 1=0 := (hcs 1 n (by omega)).trans cn
    have rep : ∀ i, i<n → f i=4*(a i%5)+c i+c (i+2) := by
      intro i hi
      let j := n-1-i
      have hij : i+j+1=n := by unfold j;omega
      have haij : a i=a j := mirror hh hij
      rw [← hwP i j (hij.trans hl.symm),(hd i hi).2,(hd j (by omega)).2,
        ← haij,hcs j (i+2) (by omega)]
      omega
    refine ⟨?_,c,hz,co,?_,?_,hc,?_⟩
    · have h0 := (hd 0 hn).1
      have := rep 0 hn
      change c 1=a 0/5 at h0
      omega
    · change c W.length=0
      rwa [hwL,hl]
    · change c (W.length+1)=0
      rwa [hwL,hl]
    · intro i hi
      change i<W.length at hi
      change f i%4=_
      rw [rep i (by omega)]
      have := hc i
      have := hc (i+2)
      omega
  · left
    constructor
    · have := hwP 0 n (by omega)
      have := (hd 0 hn).2
      omega
    · obtain ⟨_,_,s,g,_,hg0,hg,hge,hgt,_,hs,h⟩ := column_trace hp
      change g n=X.length-n at hge
      have hpair : ∀ i j, i+j=n → x i+x j<10 := by
        intro i j hij
        rw [hwP i j (by omega)]
        exact digit_lt _ _
      obtain ⟨d,hd0,hde,hdp⟩ := growth_factor (n:=n) s g x hg0 hgt
        (by omega) hg (digit_lt _) hs h hpair
      refine ⟨d,hd0,?_,?_⟩
      · change d W.length=0
        rwa [hwL,hl]
      · intro i hi
        change i<W.length at hi
        change f i=_
        rw [← hwP i (n-i) (by omega)]
        exact hdp i _ (by omega)

lemma bit_symmetric {n : ℕ} (c : ℕ → ℕ)
    (hz : c 0=0) (ho : c 1=0) (hn : c n=0) (he : c (n+1)=0)
    (hs : ∀ i j, i+j+1=n → c i+c (i+2)=c j+c (j+2)) :
    ∀ i j, i+j=n+1 → c i=c j := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hij
    match i with
    | 0 => rw [show j=n+1 by omega,hz,he]
    | 1 => rw [show j=n by omega,ho,hn]
    | i+2 =>
      have := ih i (by omega) (j+2) (by omega)
      have := hs i j (by omega)
      omega

lemma fixed_ancestor {w : ℕ} (hw : 0<w) (hp : isPalBase10 w)
    (h4 : 4≤w%10)
    (h : let W := Nat.digits 10 w
         let L := W.length
         ∃ c : ℕ → ℕ, c 0=0 ∧ c 1=0 ∧ c L=0 ∧ c (L+1)=0 ∧
            (∀ i, c i≤1) ∧ ∀ i, i<L → W.getD i 0 % 4 = c i+c (i+2)) :
    ∃ p : ℕ, 0<p ∧ isPalBase10 p ∧ revAdd10 (revAdd10 p)=w := by
  let n := (Nat.digits 10 w).length
  let f := fun i => (Nat.digits 10 w).getD i 0
  have hn : 0<n := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hw.ne')
  obtain ⟨c,hz,ho,hcn,hce,hc,he⟩ := h
  change ∀ i, i<n → f i%4=c i+c (i+2) at he
  have sh : ∀ i j, i+j+1=n → f i=f j := fun _ _ hij => mirror hp hij
  have sc : ∀ i j, i+j=n+1 → c i=c j := by
    apply bit_symmetric c hz ho hcn hce
    intro i j hij
    rw [← he i (by omega),← he j (by omega),sh i j hij]
  let a := fun i => f i/4+5*c (i+1)
  have ha : 0<a 0 := by
    unfold a f
    rw [digit_nat,pow_zero,Nat.div_one]
    omega
  have hb : ∀ i, i<n → a i<10 := by
    intro i _
    have : f i<10 := digit_lt _ _
    have := hc (i+1)
    unfold a
    omega
  have hs : ∀ i j, i+j+1=n → a i=a j := by
    intro i j hij
    unfold a
    rw [sh i j hij,sc (i+1) (j+1) (by omega)]
  obtain ⟨p,hp0,hpp,plen,pdig⟩ := make_pal a hn ha hb hs
  let X := Nat.digits 10 (revAdd10 p)
  let x := fun i => X.getD i 0
  obtain ⟨_,_,hlen,g,hg,hgn,_,_,_,_,hd⟩ := carry_word hp0 hpp
  rw [plen] at hlen hgn hd
  change X.length=n ∨ X.length=n+1 at hlen
  change g n=X.length-n at hgn
  have hg' : ∀ i, i≤n → g i=c i := by
    intro i hi
    cases i with
    | zero => rw [hg,hz]
    | succ i =>
      have h' := (hd i hi).1
      dsimp only at h'
      rw [pdig _ hi] at h'
      unfold a at h'
      have : f i<10 := digit_lt _ _
      omega
  have xl : X.length=n := by
    change c n=0 at hcn
    have := hg' n le_rfl
    omega
  have hx : ∀ i, i<n → x i=2*(f i/4)+c i := by
    intro i hi
    have h' := (hd i hi).2
    dsimp only at h'
    rw [pdig _ hi,hg' i hi.le] at h'
    change x i=2*(a i%5)+c i at h'
    unfold a at h'
    have : f i<10 := digit_lt _ _
    omega
  refine ⟨p,hp0,hpp,build_step xl ?_⟩
  intro i j hij
  change i+j+1=X.length at hij
  change x i+x j=f i
  rw [hx i (by omega),hx j (by omega),← sh i j (by omega),sc j (i+2) (by omega)]
  have := he i (by omega)
  omega

theorem two_step_iff {w : ℕ} (hw : 0<w) (hp : isPalBase10 w) :
    let W := Nat.digits 10 w
    let L := W.length
    (∃ p : ℕ, 0<p ∧ isPalBase10 p ∧ revAdd10 (revAdd10 p)=w) ↔
    (w%10%2=1 ∧ ∃ d : ℕ → ℕ, d 0=0 ∧ d L=0 ∧
      ∀ i, i<L → W.getD i 0=d i+d (i+1)) ∨
    (4≤w%10 ∧ ∃ c : ℕ → ℕ, c 0=0 ∧ c 1=0 ∧ c L=0 ∧ c (L+1)=0 ∧
      (∀ i, c i≤1) ∧ ∀ i, i<L → W.getD i 0 % 4 = c i+c (i+2)) := by
  constructor
  · rintro ⟨p,hp0,hpp,rfl⟩
    exact ancestors_two hp0 hpp hp
  · rintro (⟨ho,h⟩|⟨hf,h⟩)
    · exact construct_ancestor hw hp ho h
    · exact fixed_ancestor hw hp hf h

/- Numerical check of the sharp eleven-visit suffix in the 10001 orbit.
Indices are relative to the second palindrome, 20002. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma sharp_suffix :
    ∃ S : Finset ℕ, S.card=11 ∧ ∀ i ∈ S, isPalBase10 (revAdd10^[i] 20002) := by
  let L : List ℕ := [0,1,2,4,7,8,9,10,14,16,51]
  have h : ∀ i ∈ L, (Nat.digits 10 (revAdd10^[i] 20002)).reverse =
      Nat.digits 10 (revAdd10^[i] 20002) := by
    unfold L
    decide +kernel
  refine ⟨L.toFinset,by unfold L;decide,?_⟩
  intro i hi
  exact h i (List.mem_toFinset.mp hi)

/-- Restart immediately after a palindromic doubling. -/
def H1 : Prop :=
  ∀ w : ℕ, 0<w → isPalBase10 w →
    (∀ i, i<(Nat.digits 10 w).length → Even ((Nat.digits 10 w).getD i 0)) →
    ∀ S : Finset ℕ, (∀ i ∈ S, isPalBase10 (revAdd10^[i] w)) → S.card ≤ 11

/-- An odd palindrome with a carry-free factor of eleven. -/
def H2 : Prop :=
  ∀ w : ℕ, 0<w → isPalBase10 w → w%10%2=1 →
    (∃ d : ℕ → ℕ, d 0=0 ∧ d (Nat.digits 10 w).length=0 ∧
      ∀ i, i<(Nat.digits 10 w).length → (Nat.digits 10 w).getD i 0=d i+d (i+1)) →
    ∀ S : Finset ℕ, (∀ i ∈ S, isPalBase10 (revAdd10^[i] w)) → S.card ≤ 11

/-- The constant-width two-step recurrence, excluding overlap. -/
def H3 : Prop :=
  ∀ w : ℕ, 0<w → isPalBase10 w →
    (¬ ∀ i, i<(Nat.digits 10 w).length → Even ((Nat.digits 10 w).getD i 0)) →
    (¬ (w%10%2=1 ∧ ∃ d : ℕ → ℕ, d 0=0 ∧ d (Nat.digits 10 w).length=0 ∧
      ∀ i, i<(Nat.digits 10 w).length → (Nat.digits 10 w).getD i 0=d i+d (i+1))) →
    4≤w%10 →
    (∃ c : ℕ → ℕ, c 0=0 ∧ c 1=0 ∧ c (Nat.digits 10 w).length=0 ∧
      c ((Nat.digits 10 w).length+1)=0 ∧ (∀ i, c i≤1) ∧
      ∀ i, i<(Nat.digits 10 w).length → (Nat.digits 10 w).getD i 0%4=c i+c (i+2)) →
    ∀ S : Finset ℕ, (∀ i ∈ S, isPalBase10 (revAdd10^[i] w)) → S.card ≤ 11

/-- The shortest palindromic history takes at least three steps.
If w is odd its last two steps preserve the decimal length. -/
def H4 : Prop :=
  ∀ w p t : ℕ, 0<w → isPalBase10 w → 2≤w%10 →
    0<p → isPalBase10 p → 3≤t → revAdd10^[t] p=w →
    (∀ q u : ℕ, 0<q → isPalBase10 q → 0<u → revAdd10^[u] q=w → t≤u) →
    (w%10%2=1 →
      (Nat.digits 10 (revAdd10^[t-2] p)).length=(Nat.digits 10 w).length ∧
      (Nat.digits 10 (revAdd10^[t-1] p)).length=(Nat.digits 10 w).length) →
    ∀ S : Finset ℕ, (∀ i ∈ S, isPalBase10 (revAdd10^[i] w)) → S.card ≤ 11

lemma seq_pos {p : ℕ} (hp : 0<p) (u : ℕ) : 0<revAdd10^[u] p := by
  induction u with
  | zero => exact hp
  | succ u ih => rw [Function.iterate_succ_apply'];exact add_pos ih

lemma restart (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    {w : ℕ} (hw : 0<w) (hp : isPalBase10 w)
    (hh : ∃ p t : ℕ, 0<p ∧ isPalBase10 p ∧ 0<t ∧ revAdd10^[t] p=w) :
    ∀ S : Finset ℕ, (∀ i ∈ S, isPalBase10 (revAdd10^[i] w)) → S.card ≤ 11 := by
  classical
  by_cases he : ∀ i, i<(Nat.digits 10 w).length → Even ((Nat.digits 10 w).getD i 0)
  · exact h₁ w hw hp he
  by_cases ha : w%10%2=1 ∧ ∃ d : ℕ → ℕ, d 0=0 ∧ d (Nat.digits 10 w).length=0 ∧
      ∀ i, i<(Nat.digits 10 w).length → (Nat.digits 10 w).getD i 0=d i+d (i+1)
  · exact h₂ w hw hp ha.1 ha.2
  by_cases hb : ∃ p : ℕ, 0<p ∧ isPalBase10 p ∧ revAdd10 (revAdd10 p)=w
  · rcases (two_step_iff hw hp).mp hb with a|⟨h4,c⟩
    · exact False.elim (ha a)
    · exact h₃ w hw hp he ha h4 c
  have hu : 2≤w%10 := by
    have hn : 0<(Nat.digits 10 w).length :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hw.ne')
    have hw0 : 0<(Nat.digits 10 w).getD 0 0 := by
      rw [mirror hp (j:=(Nat.digits 10 w).length-1) (by omega)]
      exact top_pos _ _ (by omega)
    rw [digit_nat,pow_zero,Nat.div_one] at hw0
    by_contra! hn'
    have hone : w%10=1 := by omega
    exact ha ⟨by rw [hone],(leading_one_iff hw hp hone).mp hh⟩
  have hs : ∃ t, ∃ p : ℕ, 0<p ∧ isPalBase10 p ∧ 0<t ∧ revAdd10^[t] p=w := by
    obtain ⟨p,t,h⟩ := hh
    exact ⟨t,p,h⟩
  let t := Nat.find hs
  obtain ⟨p,hp0,hpp,ht,hto⟩ := Nat.find_spec hs
  change 0<t at ht
  change revAdd10^[t] p=w at hto
  have ht3 : 3≤t := by
    by_contra! hl
    rcases (show t=1 ∨ t=2 by omega) with h|h
    · rw [h] at hto
      change revAdd10 p=w at hto
      apply he
      rw [← hto] at hp ⊢
      exact pal_step_even hp0 hpp hp
    · rw [h] at hto
      exact hb ⟨p,hp0,hpp,hto⟩
  apply h₄ w p t hw hp hu hp0 hpp ht3 hto
  · intro q u hq hqp hu heq
    exact Nat.find_min' hs ⟨q,hq,hqp,hu,heq⟩
  · intro odd
    let y := revAdd10^[t-2] p
    have last : revAdd10 (revAdd10 y)=w := by
      unfold y
      rw [← Function.iterate_succ_apply' revAdd10,← Function.iterate_succ_apply' revAdd10,
        show (t-2).succ.succ=t by omega,hto]
    have almost : revAdd10^[t-1] p=revAdd10 y := by
      unfold y
      rw [← Function.iterate_succ_apply' revAdd10,show (t-2).succ=t-1 by omega]
    have wh : isPalBase10 (revAdd10 (revAdd10 y)) := last.symm ▸ hp
    rcases stable_or_factor (seq_pos hp0 (t-2)) wh with hf|⟨_,hA,hB⟩
    · apply False.elim
      apply ha
      refine ⟨odd,?_⟩
      rw [← last]
      exact hf
    · change (Nat.digits 10 (revAdd10 y)).length =
        (Nat.digits 10 (revAdd10 (revAdd10 y))).length at hB
      rw [last] at hB
      rw [almost]
      exact ⟨hA.trans hB,hB⟩

lemma to_suffix
    (H : ∀ k : ℕ, 0<k → ∀ S : Finset ℕ,
      (∀ i ∈ S, isPalBase10 (revAdd10^[i] k)) → S.card≤12)
    {w p t : ℕ} (hp : 0<p) (hpp : isPalBase10 p)
    (ht : 0<t) (hto : revAdd10^[t] p=w) :
    ∀ S : Finset ℕ, (∀ i ∈ S, isPalBase10 (revAdd10^[i] w)) → S.card≤11 := by
  intro S hs
  let T := S.image (fun i => i+t)
  have he : 0 ∉ T := by simp [T,ht.ne']
  have hn : T.card=S.card := Finset.card_image_of_injOn
    (fun a _ b _ h => Nat.add_right_cancel h)
  have h := H p hp (insert 0 T) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hpp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [Function.iterate_add_apply,hto]
    exact hs j hj)
  rw [Finset.card_insert_of_notMem he,hn] at h
  omega

/-- Each restricted bound is necessary as well. -/
theorem reverse_implication
    (H : ∀ k : ℕ, 0<k → ∀ S : Finset ℕ,
      (∀ i ∈ S, isPalBase10 (revAdd10^[i] k)) → S.card≤12) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw hp he
    obtain ⟨p,hp0,hpp,hh⟩ := half_pal hw hp he
    exact to_suffix H hp0 hpp (t:=1) (by decide) hh
  · intro w hw hp ho hd
    obtain ⟨p,hp0,hpp,hh⟩ := construct_ancestor hw hp ho hd
    exact to_suffix H hp0 hpp (t:=2) (by decide) hh
  · intro w hw hp _ _ h4 hc
    obtain ⟨p,hp0,hpp,hh⟩ := fixed_ancestor hw hp h4 hc
    exact to_suffix H hp0 hpp (t:=2) (by decide) hh
  · intro w p t _ _ _ hp hpp ht he _ _
    exact to_suffix H hp hpp (t:=t) (by omega) he

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a077594.main := by
  intro h₁ h₂ h₃ h₄ k hk S hs
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := S.min'_mem _
    have hcard := Finset.card_erase_add_one ha
    let T := S.erase a
    by_cases hT : T.Nonempty
    · let b := T.min' hT
      have hb : b ∈ T := T.min'_mem _
      have hc : b ∈ S := (Finset.mem_erase.mp hb).2
      have hab : a < b := lt_of_le_of_ne (S.min'_le _ hc) (Finset.mem_erase.mp hb).1.symm
      have lo : ∀ i ∈ T, b ≤ i := fun i hi => T.min'_le i hi
      have ht : (T.image (fun i => i-b)).card=T.card := by
        apply Finset.card_image_of_injOn
        intro i hi j hj he
        change i-b=j-b at he
        have := lo i hi
        have := lo j hj
        omega
      have prior : revAdd10^[b-a] (revAdd10^[a] k) = revAdd10^[b] k := by
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel hab.le]
      have hbound := restart h₁ h₂ h₃ h₄ (seq_pos hk b) (hs _ hc)
        ⟨_,b-a,seq_pos hk a,hs _ ha,by omega,prior⟩ (T.image (fun i => i-b)) (by
          intro i hi
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
          rw [← Function.iterate_add_apply,Nat.sub_add_cancel (lo _ hj)]
          exact hs j (Finset.mem_erase.mp hj).2)
      rw [ht] at hbound
      change T.card+1=S.card at hcard
      omega
    · have hem : T=∅ := Classical.byContradiction fun h => hT (Finset.nonempty_iff_ne_empty.mpr h)
      change T.card+1=S.card at hcard
      rw [hem,Finset.card_empty] at hcard
      omega
  · have h : S=∅ := Classical.byContradiction fun h => hS (Finset.nonempty_iff_ne_empty.mpr h)
    simp [h]

end OMA.R_oeis_a077594_R1

import OMAReductions.R_oeis_a037065_R1
import Mathlib

/-! A prime with exactly n sixes and at most n+2 digits lies in one of two
explicit arrays. Leading zeroes in the padded word account for shorter
candidates. The upper array has eight digit pairs per position, and the lower
array has sixteen. The remaining implication uses only ordinary integers,
bounded prime factors, and digit positions.

No fixed finite set of primes can supply a divisor for every word in either
array at every sufficiently large length. For each modulus M coprime to ten, a pair of actual lower and upper
words occurs at arbitrarily large common lengths in residues one and minus
one modulo M. For each row with digit change from six to five, a modulus can
hit only one class of positions modulo the order of ten. -/

namespace OMA.R_oeis_a037065_R1_H2_R1
open OMA.R_oeis_a037065_R1

private lemma constantWord (L : List ℕ) (hc : L.count 6 = L.length) :
    L = List.replicate L.length 6 := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    have hle := List.count_le_length (a := 6) (l := L)
    rw [count_cons_six, List.length_cons] at hc
    split at hc
    · rename_i hd
      simp only [List.length_cons, List.replicate_succ]
      rw [hd, ← ih (by omega)]
    · omega

private lemma oneException (L : List ℕ) (hc : L.count 6 + 1 = L.length) :
    ∃ i j d : ℕ, d ≠ 6 ∧ L = List.replicate i 6 ++ d :: List.replicate j 6 := by
  induction L with
  | nil => simp at hc
  | cons d L ih =>
    rw [count_cons_six, List.length_cons] at hc
    by_cases hd : d = 6
    · rw [if_pos hd] at hc
      obtain ⟨i, j, c, hne, he⟩ := ih (by omega)
      exact ⟨i + 1, j, c, hne, by simp [hd, List.replicate_succ, ← he]⟩
    · rw [if_neg hd] at hc
      exact ⟨0, L.length, d, hd, by simpa using congrArg (List.cons d) (constantWord L (by omega))⟩

private lemma wordSpec (i j b c : ℕ) (hb : b < 10) (hb6 : b ≠ 6) (hc : c < 10) (hc6 : c ≠ 6) :
    let q := Nat.ofDigits 10 (b :: (List.replicate i 6 ++ c :: List.replicate j 6))
    (Nat.digits 10 q).count 6 = i + j ∧ q < 10 ^ (i+j+2) ∧
      q + 6 * 10 ^ (i+1) = (10 ^ (i+j+1) / 9) * 60 + b + c * 10 ^ (i+1) := by
  let L := b :: (List.replicate i 6 ++ c :: List.replicate j 6)
  have hl : L.length = i+j+2 := by simp [L]; omega
  have digitsLt : ∀ x ∈ L, x < 10 := by
    intro x hx
    simp only [L, List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> omega
  have inv := (Nat.setInvOn_digitsAppend_ofDigits (b := 10) (by decide) L.length).1
    (x := L) ⟨rfl, digitsLt⟩
  have ct := congrArg (fun w : List ℕ => w.count 6) inv
  have zct : (Nat.digits 10 (Nat.ofDigits 10 L)).count 6 = i+j := by
    simpa [Nat.digitsAppend, L, List.count_append, List.count_replicate, List.count_cons, hb6, hc6,
      Ne.symm hb6, Ne.symm hc6] using ct
  refine ⟨zct, hl ▸ Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) digitsLt, ?_⟩
  have whole : List.replicate i 6 ++ (6 : ℕ) :: List.replicate j 6 =
      List.replicate (i+j+1) 6 := by
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1
  have all := allsix (List.replicate (i+j+1) 6) (by simp)
  have hu := rep (i+j+1)
  have val : Nat.ofDigits (10 : ℕ) (List.replicate (i+j+1) 6) = (10 ^ (i+j+1) / 9)*6 := by
    simp only [List.length_replicate] at all
    omega
  rw [← whole, Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_cons] at val
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_cons, pow_succ (10 : ℕ) i]
  linear_combination 10 * val

private lemma inventory (n q : ℕ) (hp : q.Prime) (hc : (Nat.digits 10 q).count 6 = n)
    (hlt : q < 10^(n+2)) :
    ∃ i j b c : ℕ, n = i+j ∧ b < 10 ∧ b ≠ 6 ∧ c < 10 ∧ c ≠ 6 ∧
      q = Nat.ofDigits 10 (b :: (List.replicate i 6 ++ c :: List.replicate j 6)) := by
  have hu := Nat.div_add_mod q 10
  have hb : q % 10 < 10 := Nat.mod_lt _ (by decide)
  have hb6 : q % 10 ≠ 6 := by
    intro he
    have d : 2 ∣ q := ⟨5 * (q / 10) + 3, by omega⟩
    rcases (Nat.dvd_prime hp).mp d with h | h <;> omega
  rw [Nat.digits_def' (b := 10) (by decide) hp.pos, count_cons_six, if_neg hb6, add_zero] at hc
  have hq : q / 10 < 10 ^ (n+1) := by rw [pow_succ 10 (n+1)] at hlt; omega
  let L := Nat.digitsAppend 10 (n+1) (q / 10)
  have hl : L.length = n+1 := Nat.length_digitsAppend (by decide) _ hq
  have hcount : L.count 6 = n := by simpa [L, Nat.digitsAppend, List.count_append, List.count_replicate] using hc
  obtain ⟨i,j,c,hc6,he⟩ := oneException L (by omega)
  have hlen := congrArg List.length he
  simp only [hl, List.length_append, List.length_cons, List.length_replicate] at hlen
  have hc10 : c < 10 := Nat.lt_of_mem_digitsAppend (by decide : 1 < 10) (n+1) c (by change c ∈ L; rw [he]; simp)
  have hva : Nat.ofDigits 10 L = q/10 := by simp [L, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  refine ⟨i,j,q%10,c,by omega,hb,hb6,hc10,hc6,?_⟩
  rw [← he, Nat.ofDigits_cons, hva]
  omega

private lemma unitDigit (q : ℕ) (hp : q.Prime) (h : 5 < q) :
    q%10 = 1 ∨ q%10 = 3 ∨ q%10 = 7 ∨ q%10 = 9 := by
  have hu := Nat.div_add_mod q 10
  have hb : q%10 < 10 := Nat.mod_lt _ (by decide)
  have h2 : ¬ 2 ∣ q := fun d => by rcases (Nat.dvd_prime hp).mp d with h | h <;> omega
  have h5 : ¬ 5 ∣ q := fun d => by rcases (Nat.dvd_prime hp).mp d with h | h <;> omega
  omega

private lemma eligibleResidue (n q b c k : ℕ) (hp : q.Prime) (h : 5 < q)
    (he : q+6*10^k = (10^(n+1)/9)*60 + b + c*10^k) : (b+c)%3 ≠ 0 := by
  have power : 10^k ≡ 1 [MOD 3] := by simpa using (show 10 ≡ 1 [MOD 3] by decide).pow k
  have base : (10^(n+1)/9)*60 ≡ 0 [MOD 3] :=
    (dvd_mul_of_dvd_right (by decide : 3 ∣ 60) _).modEq_zero_nat
  have z : 6*10^k ≡ 0 [MOD 3] := (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _).modEq_zero_nat
  have left : q+6*10^k ≡ q [MOD 3] := by simpa using z.add_left q
  have right : (10^(n+1)/9)*60 + b + c*10^k ≡ b+c [MOD 3] := by
    simpa using (base.add_right b).add (power.mul_left c)
  have qr : q ≡ b+c [MOD 3] := left.symm.trans (he ▸ right)
  intro hc
  have d : 3 ∣ q := Nat.modEq_zero_iff_dvd.mp (qr.trans (by exact hc))
  rcases (Nat.dvd_prime hp).mp d with h | h <;> omega

private lemma gtFive (q n : ℕ) (hn : 0 < n) (hq : (Nat.digits 10 q).count 6 = n) : 5 < q := by
  by_contra! h
  interval_cases q <;> have hc : n = 0 := hq.symm.trans (by decide) <;> omega

private lemma decodeUpper (n q : ℕ) (hn : 0 < n) (hp : q.Prime)
    (hc : (Nat.digits 10 q).count 6 = n) (hlt : q < 10^(n+2))
    (hhigh : (10^(n+1)/9)*60+10 ≤ q) :
    ∃ b c k : ℕ, (b=1 ∨ b=3 ∨ b=7 ∨ b=9) ∧ 7 ≤ c ∧ c < 10 ∧ (b+c)%3 ≠ 0 ∧
      1 ≤ k ∧ k ≤ n+1 ∧ q = (10^(n+1)/9)*60 + b + (c-6)*10^k := by
  have hq5 := gtFive q n hn hc
  obtain ⟨i,j,b,c,rfl,hb,hb6,hc10,hc6,hw⟩ := inventory n q hp hc hlt
  have he := (wordSpec i j b c hb hb6 hc10 hc6).2.2
  rw [← hw] at he
  have hbq : b = q%10 := by rw [hw, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hres := eligibleResidue (i+j) q b c (i+1) hp hq5 he
  have hc7 : 7 ≤ c := by
    by_contra! hlow
    have hbound : c*10^(i+1) ≤ 6 * 10^(i+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨b,c,i+1,hbq ▸ unitDigit q hp hq5,hc7,hc10,hres,by omega,by omega,?_⟩
  have hterm := Nat.sub_mul c 6 (10^(i+1))
  have hle := Nat.mul_le_mul_right (10^(i+1)) (show 6 ≤ c by omega)
  omega

private lemma constructLower (n b c k : ℕ) (hb : b=1 ∨ b=3 ∨ b=7 ∨ b=9) (hc : c < 6)
    (hk : 1 ≤ k) (hn : k ≤ n+1) :
    let q := (10^(n+1)/9)*60 + b - (6-c)*10^k
    (Nat.digits 10 q).count 6 = n ∧ q < (10^(n+1)/9)*60+10 := by
  let i := k-1
  let j := n-i
  have hip : i+1 = k := by dsimp [i]; omega
  have hij : i+j = n := by dsimp [j,i]; omega
  let w := Nat.ofDigits 10 (b :: (List.replicate i 6 ++ c :: List.replicate j 6))
  obtain ⟨hw,_,he⟩ := wordSpec i j b c (by omega) (by omega) (by omega) (by omega)
  rw [hij] at hw he
  rw [hip] at he
  change w + _ = _ at he
  have coeff := Nat.sub_mul 6 c (10^k)
  have lecoeff := Nat.mul_le_mul_right (10^k) (show c ≤ 6 by omega)
  have eqv : (10^(n+1)/9)*60 + b - (6-c)*10^k = w := by omega
  dsimp only
  rw [eqv]
  exact ⟨hw,by omega⟩

/-- Every prime above the desired bound with exactly n positive-count sixes
comes from one of eight upper digit pairs at each of the n+1 positions. -/
def H1 : Prop :=
  ∀ n q : ℕ, 0 < n → q.Prime → (Nat.digits 10 q).count 6 = n → q < 10^(n+2) →
    (10^(n+1)/9)*60+10 ≤ q →
    ∃ b c k : ℕ, (b=1 ∨ b=3 ∨ b=7 ∨ b=9) ∧ 7 ≤ c ∧ c < 10 ∧ (b+c)%3 ≠ 0 ∧
      1 ≤ k ∧ k ≤ n+1 ∧ q = (10^(n+1)/9)*60 + b + (c-6)*10^k

/-- An upper prime precludes a complete prime-factor covering of the sixteen
lower digit pairs at each position. The factor cutoff is the square root
of the individual lower candidate. -/
def H2 : Prop :=
  ∀ n b c k : ℕ, 0 < n → (b=1 ∨ b=3 ∨ b=7 ∨ b=9) → 7 ≤ c → c < 10 →
    (b+c)%3 ≠ 0 → 1 ≤ k → k ≤ n+1 → ((10^(n+1)/9)*60 + b + (c-6)*10^k).Prime →
    ∃ d e j : ℕ, (d=1 ∨ d=3 ∨ d=7 ∨ d=9) ∧ e < 6 ∧ (d+e)%3 ≠ 0 ∧
      1 ≤ j ∧ j ≤ n+1 ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ (10^(n+1)/9)*60 + d - (6-e)*10^j →
        ¬ p ∣ (10^(n+1)/9)*60 + d - (6-e)*10^j

theorem upper_inventory : H1 := decodeUpper

theorem main : H1 → H2 → OMA.R_oeis_a037065_R1.H2 := by
  intro inventoryH sieve n witness
  by_cases hn : n = 0
  · subst n
    exact ⟨2,by decide,by decide,by decide⟩
  obtain ⟨q,hq,hcnt,hlen⟩ := witness
  by_cases low : q < (10^(n+1)/9)*60+10
  · exact ⟨q,hq,hcnt,low⟩
  obtain ⟨b,c,k,hb,hcl,hcu,hr,hkl,hku,he⟩ := inventoryH n q
    (by omega) hq hcnt hlen (by omega)
  obtain ⟨d,e,j,hd,he6,_,hjl,hju,clean⟩ := sieve n b c k (by omega) hb hcl hcu hr hkl hku (he ▸ hq)
  let l := (10^(n+1)/9)*60+d-(6-e)*10^j
  obtain ⟨hcount,hbound⟩ := constructLower n d e j hd he6 hjl hju
  have hlarge : 5 < l := gtFive l n (by omega) hcount
  refine ⟨l,?_,hcount,hbound⟩
  by_contra h
  exact clean l.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_sq_le_self (by omega) h) (Nat.minFac_dvd l)

private lemma constructUpper (n b c k : ℕ) (hb : b=1 ∨ b=3 ∨ b=7 ∨ b=9)
    (hcl : 7 ≤ c) (hcu : c < 10) (hkl : 1 ≤ k) (hku : k ≤ n+1) :
    let u := (10^(n+1)/9)*60+b+(c-6)*10^k
    (Nat.digits 10 u).count 6 = n ∧ u < 10^(n+2) := by
  let i := k-1
  let j := n-i
  have hip : i+1 = k := by dsimp [i]; omega
  have hij : i+j = n := by dsimp [i,j]; omega
  let w := Nat.ofDigits 10 (b :: (List.replicate i 6 ++ c :: List.replicate j 6))
  obtain ⟨hw,hbound,he⟩ := wordSpec i j b c (by omega) (by omega) hcu (by omega)
  rw [hij] at hw hbound he
  rw [hip] at he
  change w + _ = _ at he
  have mul := Nat.sub_mul c 6 (10^k)
  have lecoeff := Nat.mul_le_mul_right (10^k) (show 6 ≤ c by omega)
  have eqv : (10^(n+1)/9)*60+b+(c-6)*10^k = w := by omega
  dsimp only
  rw [eqv]
  exact ⟨hw,hbound⟩

/-- The remaining arithmetic problem is necessary as well as sufficient. -/
theorem arithmetic_iff_parent : H2 ↔ OMA.R_oeis_a037065_R1.H2 := by
  refine ⟨main upper_inventory,?_⟩
  intro parent n b c k hn hb hcl hcu _ hkl hku hprime
  obtain ⟨hu,huBound⟩ := constructUpper n b c k hb hcl hcu hkl hku
  obtain ⟨q,hq,hcnt,hbound⟩ := parent n ⟨_,hprime,hu,huBound⟩
  obtain ⟨d,j,e,_,hd9,hjl,hju,he6,he⟩ := form n q hq hcnt hbound
  have hq5 := gtFive q n hn hcnt
  have hj10 : 10 ∣ (6-e)*10^j :=
    dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega : j ≠ 0)) _
  have base10 : 10 ∣ (10^(n+1)/9)*60 := dvd_mul_of_dvd_right (by decide : 10 ∣ 60) _
  have lhs : q+(6-e)*10^j ≡ q [MOD 10] := by simpa using hj10.modEq_zero_nat.add_left q
  have rhs : (10^(n+1)/9)*60+d ≡ d [MOD 10] := by simpa using base10.modEq_zero_nat.add_right d
  have hmod : q%10 = d%10 := lhs.symm.trans (he ▸ rhs)
  rw [Nat.mod_eq_of_lt (by omega : d < 10)] at hmod
  have hmul := Nat.sub_mul 6 e (10^j)
  have hle := Nat.mul_le_mul_right (10^j) (show e ≤ 6 by omega)
  have res := eligibleResidue n q d e j hq hq5 (by omega)
  refine ⟨d,e,j,hmod ▸ unitDigit q hq hq5,he6,res,hjl,hju,?_⟩
  rw [show (10^(n+1)/9)*60+d-(6-e)*10^j = q by omega]
  intro p hp hsq hdvd
  rcases (Nat.dvd_prime hq).mp hdvd with heq | heq
  · have := hp.two_le; omega
  · subst p
    nlinarith

/-- The digit sum eliminates a third of the pairs in both ranges. -/
theorem pair_counts :
    ((({1,3,7,9} : Finset ℕ).product (Finset.range 6)).filter
      (fun t => (t.1+t.2)%3 ≠ 0)).card = 16 ∧
    ((({1,3,7,9} : Finset ℕ).product (Finset.Ico 7 10)).filter
      (fun t => (t.1+t.2)%3 ≠ 0)).card = 8 := by decide

/-- The two lower rows obtained by changing six to five and ending in three
or nine require distinct prime factors at the same position, all at least seven. -/
theorem lower_pair_coprime (R k x y : ℕ) (hx : x+10^(k+1) = R*60+3)
    (hy : y+10^(k+1) = R*60+9) : x.Coprime y ∧ x.Coprime 30 ∧ y.Coprime 30 := by
  have power : 10^(k+1) ≡ 10 [MOD 30] := by
    clear hx hy
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ 10 (k+1)]
      exact (ih.mul_right 10).trans (by decide)
  change 10^(k+1)%30 = 10%30 at power
  have xm : x ≡ 23 [MOD 30] := by change x%30 = 23%30; omega
  have ym : y ≡ 29 [MOD 30] := by change y%30 = 29%30; omega
  have cx : x.Coprime 30 := xm.gcd_eq.trans (by decide)
  have cy : y.Coprime 30 := ym.gcd_eq.trans (by decide)
  refine ⟨?_,cx,cy⟩
  rw [show y = x+6 by omega, Nat.coprime_self_add_right]
  exact cx.coprime_dvd_right (by decide : 6 ∣ 30)

/-- A fixed modulus coprime to ten cannot sieve out either side at all large lengths.
The two witnesses occur at the same position and length. -/
theorem finite_sieve_obstruction (M N : ℕ) (hm : 0 < M) (hcop : Nat.Coprime 10 M) :
    ∃ n l u : ℕ, N ≤ n ∧ (Nat.digits 10 l).count 6 = n ∧ (Nat.digits 10 u).count 6 = n ∧
      l < (10^(n+1)/9)*60+10 ∧ (10^(n+1)/9)*60+10 ≤ u ∧ u < 10^(n+2) ∧
      l ≡ 1 [MOD M] ∧ u+1 ≡ 0 [MOD M] := by
  let P := Nat.totient (3*M)
  have hP : 0 < P := Nat.totient_pos.mpr (by positivity)
  let n := P * (N+3) - 2
  have hm1 : N+3 ≤ P * (N+3) := Nat.le_mul_of_pos_left _ hP
  have hm2 : P*3 ≤ P*(N+3) := Nat.mul_le_mul_left _ (by omega)
  have he : n+2 = P*(N+3) := by dsimp [n]; omega
  let i := P-1
  let j := n-i
  have hij : i+j = n := by dsimp [i,j]; omega
  have hip : i+1 = P := by dsimp [i]; omega
  have euler : 10 ^ P ≡ 1 [MOD 3*M] :=
    Nat.ModEq.pow_totient (Nat.coprime_mul_iff_right.mpr ⟨by decide, hcop⟩)
  have exp : 10^(n+2) ≡ 1 [MOD 3*M] := by
    rw [he, pow_mul]
    simpa using euler.pow (N+3)
  let B := (10^(n+1)/9)*60
  have repval : 3*(B+6)+2 = 2*10^(n+2) := by
    have h := rep (n+1)
    dsimp [B]
    rw [pow_succ 10 (n+1)]
    omega
  have repmod : 3*(B+6)+2 ≡ 3*0+2 [MOD 3*M] := by
    rw [repval]
    simpa using exp.mul_left 2
  have bz : B+6 ≡ 0 [MOD M] :=
    Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_right_cancel' 2 repmod)
  have period : 10^(i+1) ≡ 1 [MOD M] := hip ▸ euler.of_mul_left 3
  let l := Nat.ofDigits 10 (9 :: (List.replicate i 6 ++ 4 :: List.replicate j 6))
  let u := Nat.ofDigits 10 (3 :: (List.replicate i 6 ++ 8 :: List.replicate j 6))
  obtain ⟨hlc,_,hle⟩ := wordSpec i j 9 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨huc,hub,hue⟩ := wordSpec i j 3 8 (by decide) (by decide) (by decide) (by decide)
  rw [hij] at hlc huc hub hle hue
  change l + _ = B + _ + _ at hle
  change u + _ = B + _ + _ at hue
  have pow10 : 10 ≤ 10^(i+1) := by
    rw [pow_succ]
    have h : 0 < (10 : ℕ)^i := by positivity
    omega
  have ll : l + 2*10^(i+1) = B+9 := by omega
  have uu : u+1+2 = (B+6)+2*10^(i+1) := by omega
  refine ⟨n,l,u,by omega,hlc,huc,?_,?_,hub,?_,?_⟩
  · change l < B+10; omega
  · change B+10 ≤ u; omega
  · apply (period.mul_left 2).add_right_cancel
    rw [ll, show B+9 = (B+6)+3 by omega]
    simpa using bz.add_right 3
  · apply Nat.ModEq.add_right_cancel' 2
    rw [uu]
    simpa using bz.add (period.mul_left 2)

/-- In a row with the replaced six changed to five and the units digit fixed,
one prime (or any modulus coprime to ten) hits a single class of positions. -/
theorem order_class (p B b i j x y : ℕ) (hcop : Nat.Coprime 10 p)
    (hx : x + 10^i = B+b) (hy : y + 10^j = B+b) (hpx : p ∣ x) (hpy : p ∣ y) :
    i ≡ j [MOD orderOf (ZMod.unitOfCoprime 10 hcop)] := by
  have hs : x+10^i ≡ y+10^j [MOD p] := (hx.trans hy.symm) ▸ Nat.ModEq.rfl
  have hh : 10^i ≡ 10^j [MOD p] :=
    (hpx.modEq_zero_nat.trans hpy.zero_modEq_nat).add_left_cancel hs
  apply pow_eq_pow_iff_modEq.mp
  apply Units.ext
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh

private lemma countHits (n A p : ℕ) (hc : Nat.Coprime 10 p) :
    ((Finset.range (n+1)).filter (fun i => A ≡ 10^(i+1) [MOD p])).card ≤
      n / orderOf (ZMod.unitOfCoprime 10 hc) + 1 := by
  let t := orderOf (ZMod.unitOfCoprime 10 hc)
  let s := (Finset.range (n+1)).filter (fun i => A ≡ 10^(i+1) [MOD p])
  change s.card ≤ n / t + 1
  rw [← Finset.card_range (n / t + 1)]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i / t)
  · intro i hi
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro i hi j hj heq
    have hpw := (Finset.mem_filter.mp (show i ∈ s from hi)).2.symm.trans
      (Finset.mem_filter.mp (show j ∈ s from hj)).2
    have he : i+1 ≡ j+1 [MOD t] := by
      apply pow_eq_pow_iff_modEq.mp
      apply Units.ext
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpw
    have hr : i%t = j%t := Nat.ModEq.add_right_cancel' 1 he
    change i/t = j/t at heq
    have a := Nat.mod_add_div i t
    have b := Nat.mod_add_div j t
    rw [hr, heq] at a
    omega

/-- A covering of one row of positions must meet this order-dependent cost bound.
Here the tested number at position i+1 is A minus ten to that power. -/
theorem covering_cost (n A : ℕ) (S : Finset ℕ) (hc : ∀ p ∈ S, Nat.Coprime 10 p)
    (cover : ∀ i ≤ n, ∃ p ∈ S, A ≡ 10^(i+1) [MOD p]) :
    n+1 ≤ ∑ p ∈ S.attach, (n / orderOf (ZMod.unitOfCoprime 10 (hc p.val p.property)) + 1) := by
  let hits (p : {x // x ∈ S}) := (Finset.range (n+1)).filter (fun i => A ≡ 10^(i+1) [MOD p.val])
  have sub : Finset.range (n+1) ⊆ S.attach.biUnion hits := by
    intro i hi
    obtain ⟨p,hp,hm⟩ := cover i (by have := Finset.mem_range.mp hi; omega)
    exact Finset.mem_biUnion.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,Finset.mem_filter.mpr ⟨hi,hm⟩⟩
  calc
    n+1 = (Finset.range (n+1)).card := (Finset.card_range _).symm
    _ ≤ (S.attach.biUnion hits).card := Finset.card_le_card sub
    _ ≤ ∑ p ∈ S.attach, (hits p).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun p _ => countHits n A p.val (hc p.val p.property))
end OMA.R_oeis_a037065_R1_H2_R1

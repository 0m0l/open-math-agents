import OMAStatements.S_oeis_a241927

/-!
Fermi-Dirac Goldbach, after Vladimir Shevelev, OEIS A241927.
QYshen-0521 with Codex. We prove the classical binary Goldbach
conclusion up to 8000000, by a segmented bitset sieve and convolution
in the kernel. The computation only needs soundness of the prime masks.
With the small cases discharged, the three remaining disjoint tails
are individually necessary and jointly sufficient. See also mod120
and valuation3 for sharper constraints in two subfamilies.
-/
namespace FDTable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem certify :
  let marks : ℕ → ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1)
      (fun l v d => v d ||| (v d <<< (2^l*d)))
  let width (d : ℕ) : ℕ :=
    if d < 4 then 19 else
    if d < 8 then 18 else
    if d < 16 then 17 else
    if d < 32 then 16 else
    if d < 64 then 15 else
    if d < 128 then 14 else
    if d < 256 then 13 else
    if d < 512 then 12 else
    if d < 1024 then 11 else
    if d < 2048 then 10 else
    9

  let first (z d : ℕ) :=
    if z=0 then 2*d else (d-1) - (z-1)%d

  let strike (z d : ℕ) : ℕ :=
    if d^2 < z+1004096 ∧ (d ≤ 101 ∨ d.gcd (Nat.factorial 101) = 1) then
      marks (width d) d <<< first z d
    else 0

  let composite (z : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ → ℕ) (strike z)
      (fun r v i => v i ||| v (i+2^r))

  let primes (z r : ℕ) :=
    let bad := (if z=0 then 3 else 0) ||| composite z r 2
    (2^1004096-1) ^^^ (bad % 2^1004096)

  let sums (p v : ℕ) : ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ) 0 (fun i w => w ||| (if p.testBit i then v <<< i else 0))

  let odds := marks 19 2 <<< 1
  let start (b : ℕ) := if b=0 then 4 else 4096
  let tableVal (b : ℕ) :=
    let z := 1000000*b
    ((2^(start b)-1) ||| odds ||| sums (primes 0 7) (primes z 12) 2048) % 2^1004096

  ∀ b : ℕ, tableVal b = 2^1004096-1 → b < 16 →
    ∀ i : ℕ, i%2=0 → (if b=0 then 4 else 4096) ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*b+i = p+q := by
  intro marks width first strike composite primes sums odds start tableVal
  have marks_next (l d : ℕ) : marks (l+1) d = marks l d ||| (marks l d <<< (2^l*d)) := rfl
  have composite_next (z r i : ℕ) :
      composite z (r+1) i = composite z r i ||| composite z r (i+2^r) := rfl
  have sums_next (p v m : ℕ) :
      sums p v (m+1) = sums p v m ||| (if p.testBit m then v <<< m else 0) := rfl

  have marked (l d j : ℕ) (hj : j < 2^l) : (marks l d).testBit (j*d) := by
    induction l generalizing j with
    | zero =>
      have : j=0 := by omega
      subst j
      simp [marks]
    | succ l ih =>
      simp only [marks_next,Nat.testBit_or,Bool.or_eq_true]
      by_cases h : j < 2^l
      · exact Or.inl (ih j h)
      right
      rw [pow_succ] at hj
      have aa := ih (j-2^l) (by omega)
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Nat.mul_le_mul_right d (by omega),by simpa only [Nat.sub_mul] using aa⟩

  have multiples (l d j : ℕ) (h : (marks l d).testBit j) : d ∣ j := by
    induction l generalizing j with
    | zero =>
      change (2^0 : ℕ).testBit j = true at h
      rw [Nat.testBit_two_pow] at h
      simp at h
      subst j
      exact dvd_zero _
    | succ l ih =>
      rw [marks_next,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih j h
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have t := Nat.dvd_add (ih _ h.2) (dvd_mul_left d (2^l))
      rwa [Nat.sub_add_cancel h.1] at t

  have hits (z r i d n : ℕ) (lo : i ≤ d) (hi : d < i+2^r)
      (hit : (strike z d).testBit n) : (composite z r i).testBit n := by
    induction r generalizing i with
    | zero =>
      have : d=i := by omega
      subst d
      exact hit
    | succ r ih =>
      rw [composite_next,Nat.testBit_or,Bool.or_eq_true,pow_succ] at *
      by_cases h : d < i+2^r
      · exact Or.inl (ih i lo h)
      · exact Or.inr (ih (i+2^r) (by omega) (by omega))

  have size (d : ℕ) (lo : 2 ≤ d) : 1004096 ≤ 2^(width d)*d := by
    unfold width
    split_ifs <;> norm_num <;> omega

  have residue (z d n : ℕ) (hd : 2 ≤ d) (dvd : d ∣ z+n) (hh : d < z+n) :
      ∃ j, n = first z d + j*d := by
    obtain ⟨k,hk⟩ := dvd
    by_cases e : z=0
    · subst z
      have h : 2 ≤ k := by
        by_contra! a
        have f := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
        omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨j,?_⟩
      simp only [first,if_true]
      rw [mul_add,mul_comm d 2,mul_comm d j] at hk
      omega
    have h : (z-1)/d+1 ≤ k := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
        (show z-1 < k*d by rw [mul_comm k,← hk];omega)
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨j,?_⟩
    unfold first
    rw [if_neg e]
    rw [mul_add,mul_add,mul_one,mul_comm d j] at hk
    have t := Nat.mod_add_div (z-1) d
    have u := Nat.mod_lt (z-1) (by omega : 0<d)
    omega


  have coprime_fact {d m : ℕ} (hp : d.Prime) (hm : m < d) :
      d.gcd m.factorial = 1 := by
    apply hp.coprime_iff_not_dvd.mpr
    induction m with
    | zero => simpa using hp.ne_one
    | succ m ih =>
      rw [Nat.factorial_succ]
      intro hd
      rcases hp.dvd_mul.mp hd with hd|hd
      · have := Nat.le_of_dvd (by omega) hd
        omega
      · exact ih (by omega) hd

  have survives (z r i : ℕ) (hi : i < 1004096)
      (hz : z=0 ∨ 2 ≤ z) (range' : z+i < (2^r+2)^2)
      (ok : (primes z r).testBit i) : (z+i).Prime := by
    have no : ¬ ((if z=0 then 3 else 0) ||| composite z r 2).testBit i := by
      intro h
      unfold primes at ok
      dsimp only at ok
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow] at ok
      simp [hi,h] at ok
    rw [Nat.testBit_or,Bool.or_eq_true,not_or] at no
    have hl : 2 ≤ z+i := by
      rcases hz with h|h
      · rw [if_pos h] at no
        by_contra! hu
        have t : i=0 ∨ i=1 := by omega
        rcases t with rfl|rfl <;> exact no.1 (by decide)
      · omega
    by_contra hn
    let d := (z+i).minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hd := hp.two_le
    have sq : d^2 ≤ z+i := Nat.minFac_sq_le_self (by omega) hn
    have hd' : d < 2+2^r := by
      generalize 2^r=t at range' ⊢
      nlinarith only [sq,range']
    have sm : d < z+i := by nlinarith only [hd,sq]
    obtain ⟨j,hj⟩ := residue z d i hd (Nat.minFac_dvd _) sm
    have fj : j < 2^(width d) := by
      by_contra! hh
      have a := (size d hd).trans (Nat.mul_le_mul_right d hh)
      omega
    have pass : d^2 < z+1004096 ∧ (d ≤ 101 ∨ d.gcd (Nat.factorial 101) = 1) := by
      refine ⟨by omega,?_⟩
      by_cases h : d ≤ 101
      · exact .inl h
      · exact .inr (coprime_fact hp (by omega))
    apply no.2
    apply hits z r 2 d i hd hd'
    unfold strike
    rw [if_pos pass, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega,by rw [show i - first z d = j*d by omega];exact marked _ _ _ fj⟩

  have sum_decode (p v m i : ℕ) (h : (sums p v m).testBit i) :
      ∃ j k, j < m ∧ p.testBit j ∧ v.testBit k ∧ j+k=i := by
    induction m with
    | zero => simp [sums] at h
    | succ m ih =>
      rw [sums_next,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨j,k,a,b,c,d⟩ := ih h
        exact ⟨j,k,by omega,b,c,d⟩
      by_cases hp : p.testBit m = true
      · simp only [if_pos hp,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        exact ⟨m,i-m,by omega,hp,h.2,by omega⟩
      · simp [hp] at h

  have recover (b i : ℕ) (ev : i%2=0) (lo : start b ≤ i)
      (hi : i < 1004096) (hb : b < 16) (h : tableVal b = 2^1004096-1) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*b+i = p+q := by
    have odd' : odds.testBit i = false := by
      by_contra! h
      have h' : odds.testBit i = true := by simpa using h
      simp only [odds,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h'
      have two := multiples 19 2 (i-1) h'.2
      omega
    have hh := congrArg (fun k : ℕ => k.testBit i) h
    have hs : (sums (primes 0 7) (primes (1000000*b) 12) 2048).testBit i := by
      simpa [tableVal,Nat.testBit_or,Nat.testBit_mod_two_pow,odd',hi,show ¬ i < start b by omega] using hh
    obtain ⟨j,k,hj,hp,hq,he⟩ := sum_decode (primes 0 7) (primes (1000000*b) 12) 2048 i hs
    have h1 := survives 0 7 j (by omega) (.inl rfl) (by omega) hp
    have h2 := survives (1000000*b) 12 k (by omega) (by omega) (by omega) hq
    exact ⟨j,1000000*b+k,by simpa using h1,h2,by omega⟩

  intro b h hb i ev lo hi
  exact recover b i ev lo hi hb h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok0 : ∀ i : ℕ, i%2=0 → 4 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*0+i = p+q :=
  certify 0 (by decide +kernel) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok1 : ∀ i : ℕ, i%2=0 → 4096 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*1+i = p+q :=
  certify 1 (by decide +kernel) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok2 : ∀ i : ℕ, i%2=0 → 4096 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*2+i = p+q :=
  certify 2 (by decide +kernel) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok3 : ∀ i : ℕ, i%2=0 → 4096 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*3+i = p+q :=
  certify 3 (by decide +kernel) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok4 : ∀ i : ℕ, i%2=0 → 4096 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*4+i = p+q :=
  certify 4 (by decide +kernel) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok5 : ∀ i : ℕ, i%2=0 → 4096 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*5+i = p+q :=
  certify 5 (by decide +kernel) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok6 : ∀ i : ℕ, i%2=0 → 4096 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*6+i = p+q :=
  certify 6 (by decide +kernel) (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem ok7 : ∀ i : ℕ, i%2=0 → 4096 ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*7+i = p+q :=
  certify 7 (by decide +kernel) (by decide)

set_option maxHeartbeats 4000000 in
theorem pages (b : ℕ) (h : b < 8) :
    ∀ i : ℕ, i%2=0 → (if b=0 then 4 else 4096) ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*b+i = p+q := by
  interval_cases b
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7

theorem through (n : ℕ)
    (he : Even n) (lo : 4 ≤ n) (hi : n ≤ 8000000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q := by
  obtain ⟨m,hm⟩ := he
  let b := (n-4096)/1000000
  let i := n-1000000*b
  have hb : b < 8 := by dsimp [b];omega
  have eq : n=1000000*b+i := by dsimp [i,b];omega
  have lower : (if b=0 then 4 else 4096) ≤ i := by
    split <;> dsimp [i,b] at * <;> omega
  have top : i < 1004096 := by dsimp [i,b];omega
  rw [eq]
  exact pages b hb i (by omega) lower top

end FDTable

namespace FDResidues
open OMA.S_oeis_a241927


theorem mod120 (n : ℕ) (hn : n % 120 = 16) :
    (∃ a b : ℕ, OMA.S_oeis_a241927.IsFermiDiracPrime a ∧
      OMA.S_oeis_a241927.IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨ (n-9).Prime := by
  have n8 : n % 8 = 0 := by omega
  have n3 : n % 3 = 1 := by omega
  have n5 : n % 5 = 1 := by omega
  have sq8 (x : ℕ) :
      (x^2 % 8 = 0 ∧ 2 ∣ x) ∨ (x^2 % 8 = 4 ∧ 2 ∣ x) ∨ x^2 % 8 = 1 := by
    rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases z : x%8 <;> norm_num <;> omega
  have sq3 (x : ℕ) : (x^2 % 3 = 0 ∧ 3 ∣ x) ∨ x^2 % 3 = 1 := by
    rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases z : x%3 <;> norm_num <;> omega
  have five (k : ℕ) : (3:ℕ)^(2^(k+2)) % 5 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+2 = (k+2)+1 by omega, pow_succ 2 (k+2),
        pow_mul,Nat.pow_mod,ih] <;> decide
  have mixed (p q k : ℕ) (hp : p.Prime) (hq : q.Prime)
      (E : n = p^(2^(k+1))+q) : (n-9).Prime := by
    let x := p^(2^k)
    have e : n = x^2+q := by simpa only [x,pow_succ 2 k,pow_mul] using E
    have A := sq8 x
    rcases sq3 x with h|h
    · have d := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^(2^k) from h.2)
      have eq := ((Nat.dvd_prime hp).mp d).resolve_left (by decide)
      rw [← eq] at E
      cases k with
      | zero =>
        norm_num at E
        rwa [show n-9 = q by omega]
      | succ k =>
        change n = 3^(2^(k+2))+q at E
        have remn := five k
        have dq : 5 ∣ q := by omega
        have := ((Nat.dvd_prime hq).mp dq).resolve_left (by decide)
        omega
    · have dq : 3 ∣ q := by omega
      have := ((Nat.dvd_prime hq).mp dq).resolve_left (by decide)
      omega
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,H⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact Or.inl ⟨p,q,hp,hq,by simpa using H⟩
      | succ j => exact Or.inr (mixed q p j hq hp (by simpa [Nat.add_comm] using H))
    | succ i =>
      cases j with
      | zero => exact Or.inr (mixed p q i hp hq (by simpa using H))
      | succ j =>
        let x := p^(2^i)
        let y := q^(2^j)
        have E : n = x^2+y^2 := by
          simpa only [x,y,pow_succ 2 i,pow_succ 2 j,pow_mul] using H
        have A := sq8 x
        have B := sq8 y
        have dx : 2 ∣ x := by omega
        have dy : 2 ∣ y := by omega
        have no3 (r k : ℕ) (hr : r.Prime) (d : 2 ∣ r^(2^k)) :
            ¬ 3 ∣ r^(2^k) := by
          intro t
          have eq := ((Nat.dvd_prime hr).mp
            (Nat.prime_two.dvd_of_dvd_pow d)).resolve_left (by decide)
          have eq' := ((Nat.dvd_prime hr).mp
            (Nat.prime_three.dvd_of_dvd_pow t)).resolve_left (by decide)
          omega
        have nx : ¬ 3 ∣ x := no3 p i hp dx
        have ny : ¬ 3 ∣ y := no3 q j hq dy
        have C := sq3 x
        have D := sq3 y
        omega
  · rintro (⟨p,q,hp,hq,E⟩|hp)
    · exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,E⟩
    · exact ⟨9,n-9,⟨3,1,Nat.prime_three,by decide⟩,
        ⟨n-9,0,hp,by simp⟩,by omega⟩


private theorem sqmod199 (x : ℕ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [Nat.pow_mod x]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases z : x%8 <;> decide

private theorem higher199 (n p q k j : ℕ) (hn : n%24 = 16)
    (hp : p.Prime) (hq : q.Prime)
    (E : n = p^(2^(k+1)) + q^(2^j)) :
    p = 3 ∧ j = 0 := by
  let x := p^(2^k)
  have S : n = x^2 + q^(2^j) := by
    simpa only [x,pow_succ 2 k,pow_mul] using E
  have A := sqmod199 x
  have P : p = 3 := by
    by_contra h
    have nd : ¬ 3 ∣ x := by
      intro d
      have e := ((Nat.dvd_prime hp).mp
        (Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^(2^k) from d))).resolve_left
          (by decide)
      omega
    have r : x^2 % 3 = 1 := by
      rw [Nat.pow_mod x]
      have z : x%3 = 1 ∨ x%3 = 2 := by omega
      rcases z with z|z <;> rw [z] <;> decide
    have dq : 3 ∣ q^(2^j) := by omega
    have eq := ((Nat.dvd_prime hq).mp
      (Nat.prime_three.dvd_of_dvd_pow dq)).resolve_left (by decide)
    subst q
    cases j with
    | zero => simp only [pow_zero,pow_one] at S; omega
    | succ j =>
      rw [pow_succ 2 j,pow_mul] at S
      have odd : (3:ℕ)^(2^j) % 2 = 1 := by
        rw [Nat.pow_mod 3]; simp
      have b : ((3:ℕ)^(2^j))^2 % 8 = 1 := by
        rw [Nat.pow_mod ((3:ℕ)^(2^j))]
        have z : 3^(2^j)%8 = 1 ∨ 3^(2^j)%8 = 3 ∨
            3^(2^j)%8 = 5 ∨ 3^(2^j)%8 = 7 := by omega
        rcases z with z|z|z|z <;> rw [z] <;> decide
      omega
  refine ⟨P,?_⟩
  have odd : x%2 = 1 := by
    dsimp [x]; rw [P,Nat.pow_mod 3]; simp
  have one : x^2%8 = 1 := by
    rw [Nat.pow_mod x]
    have z : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases z with z|z|z|z <;> rw [z] <;> decide
  cases j with
  | zero => rfl
  | succ j =>
    rw [pow_succ 2 j,pow_mul] at S
    have := sqmod199 (q^(2^j))
    omega

open OMA.S_oeis_a241927 in
theorem mod24 (n : ℕ) (hn : n%24 = 16) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨
    ∃ k q : ℕ, q.Prime ∧ n = 3^(2^(k+1))+q := by
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,E⟩
    cases i with
    | succ k =>
      obtain ⟨rfl,rfl⟩ := higher199 n p q k j hn hp hq E
      exact Or.inr ⟨k,q,hq,by simpa using E⟩
    | zero =>
      cases j with
      | zero => exact Or.inl ⟨p,q,hp,hq,by simpa using E⟩
      | succ k =>
        have H := E.trans (Nat.add_comm _ _)
        obtain ⟨rfl,_⟩ := higher199 n q p k 0 hn hq hp H
        exact Or.inr ⟨k,p,hp,by simpa using H⟩
  · rintro (⟨p,q,hp,hq,E⟩|⟨k,q,hq,E⟩)
    · exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,E⟩
    · exact ⟨_,q,⟨3,k+1,Nat.prime_three,rfl⟩,⟨q,0,hq,by simp⟩,E⟩


private theorem residues204 (x : ℕ) :
    (x^2 % 4 = 0 ∨ x^2 % 4 = 1) ∧
    (x^2 % 3 = 0 ∨ x^2 % 3 = 1) := by
  constructor
  · rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases r : x%4 <;> decide
  · rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases r : x%3 <;> decide

open OMA.S_oeis_a241927 in


open OMA.S_oeis_a241927

theorem multiple3 (n : ℕ) (hn : 3 ∣ n) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p b : ℕ, p.Prime ∧ p%3 = 2 ∧ IsFermiDiracPrime b ∧ n = p+b) ∨
    (∃ i j : ℕ, n = 3^(2^i) + 3^(2^j)) := by
  have prime_of_two (a : ℕ) (D : IsFermiDiracPrime a) (r : a%3 = 2) :
      a.Prime := by
    obtain ⟨p,k,hp,H⟩ := D
    cases k with
    | zero =>
      simpa only [H,pow_zero,pow_one] using hp
    | succ k =>
      rw [pow_succ 2 k,pow_mul] at H
      have := (residues204 (p^(2^k))).2
      omega
  have tower (a : ℕ) (D : IsFermiDiracPrime a) (r : 3 ∣ a) :
      ∃ k : ℕ, a = 3^(2^k) := by
    obtain ⟨p,k,hp,H⟩ := D
    rw [H] at r
    have e := ((Nat.dvd_prime hp).mp
      (Nat.prime_three.dvd_of_dvd_pow r)).resolve_left (by decide)
    exact ⟨k,by simpa only [e] using H⟩
  constructor
  · rintro ⟨a,b,A,B,E⟩
    by_cases ha : a%3 = 2
    · exact Or.inl ⟨a,b,prime_of_two a A ha,ha,B,E⟩
    by_cases hb : b%3 = 2
    · exact Or.inl ⟨b,a,prime_of_two b B hb,hb,A,E.trans (Nat.add_comm ..)⟩
    obtain ⟨i,I⟩ := tower a A (by omega)
    obtain ⟨j,J⟩ := tower b B (by omega)
    exact Or.inr ⟨i,j,by simpa only [I,J] using E⟩
  · rintro (⟨p,b,P,_,B,E⟩ | ⟨i,j,E⟩)
    · exact ⟨p,b,⟨p,0,P,by simp⟩,B,E⟩
    · exact ⟨_,_,⟨3,i,Nat.prime_three,rfl⟩,⟨3,j,Nat.prime_three,rfl⟩,E⟩


open OMA.S_oeis_a241927

private theorem strip235 (v e u w : ℕ) (hu : ¬ 3 ∣ u)
    (H : 3^v*u = 3^e*w) : e ≤ v := by
  by_contra! lt
  obtain ⟨d, D⟩ := Nat.exists_eq_add_of_le (show v+1 ≤ e by omega)
  have E : 3^v*u = 3^v*(3*(3^d*w)) := by
    calc
      _ = 3^e*w := H
      _ = _ := by rw [D,pow_add,pow_succ]; ring
  exact hu ⟨_,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^v) E⟩

private theorem min235 (v u e f : ℕ) (hu : ¬ 3 ∣ u) (ef : e ≤ f)
    (H : 3^v*u = 3^e+3^f) : v = e := by
  obtain ⟨d,D⟩ := Nat.exists_eq_add_of_le ef
  let w := 1+(3:ℕ)^d
  have E : 3^v*u = 3^e*w := by
    rw [H,D,pow_add]
    dsimp [w]
    ring
  have hw : ¬ 3 ∣ w := by
    cases d with
    | zero => decide
    | succ d =>
      change ¬ 3 ∣ 1+3^(d+1)
      rw [pow_succ]
      omega
  exact Nat.le_antisymm (strip235 e v w u hw E.symm) (strip235 v e u w hu E)

theorem valuation3 (v u : ℕ) (hv : 0 < v) (hu : ¬ 3 ∣ u)
    (nonTower : ∀ i : ℕ, v ≠ 2^i) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ 3^v*u = a+b) ↔
    ∃ p b : ℕ, p.Prime ∧ p%3 = 2 ∧ IsFermiDiracPrime b ∧ 3^v*u = p+b := by
  have dv : 3 ∣ 3^v*u :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : v ≠ 0)) _
  rw [multiple3 _ dv]
  constructor
  · rintro (good | ⟨i,j,H⟩)
    · exact good
    · rcases le_total (2^i : ℕ) (2^j) with h|h
      · exact (nonTower i (min235 _ _ _ _ hu h H)).elim
      · exact (nonTower j (min235 _ _ _ _ hu h (H.trans (Nat.add_comm ..)))).elim
  · exact Or.inl

end FDResidues

namespace OMA.R_oeis_a241927_R1

open OMA.S_oeis_a241927

-- Outside the explicit sums involving a power of three, this entire
-- progression requires the classical two-prime representation.
def H1 : Prop := ∀ n : ℕ, 8000000 < n → n%24 = 16 →
    (∀ k q : ℕ, q.Prime → n ≠ 3^(2^(k+1))+q) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q

-- Multiples of three need an ordinary prime in one fixed residue class,
-- except for the explicitly representable sums of two powers of three.
def H2 : Prop := ∀ n : ℕ, 8000000 < n → Even n → 3 ∣ n →
    (∀ i j : ℕ, n ≠ 3^(2^i)+3^(2^j)) →
    ∃ p b : ℕ, p.Prime ∧ p%3 = 2 ∧ IsFermiDiracPrime b ∧ n = p+b

-- For the remaining integers, omit the sums of two FD squares.
def H3 : Prop := ∀ n : ℕ, 8000000 < n → Even n → ¬ 3 ∣ n → n%24 ≠ 16 →
    (∀ a b : ℕ, IsFermiDiracPrime a → IsFermiDiracPrime b → n ≠ a^2+b^2) →
    ∃ p b : ℕ, p.Prime ∧ IsFermiDiracPrime b ∧ n = p+b

theorem of_prime {p : ℕ} (h : p.Prime) : IsFermiDiracPrime p :=
  ⟨p,0,h,by simp⟩

theorem squared {p : ℕ} (h : IsFermiDiracPrime p) : IsFermiDiracPrime (p^2) := by
  obtain ⟨q,i,hq,rfl⟩ := h
  exact ⟨q,i+1,hq,by rw [pow_succ 2 i, pow_mul]⟩

theorem prime_or_square {p : ℕ} (h : IsFermiDiracPrime p) :
    p.Prime ∨ ∃ a : ℕ, IsFermiDiracPrime a ∧ p = a^2 := by
  obtain ⟨q,i,hq,rfl⟩ := h
  cases i with
  | zero => exact Or.inl (by simpa using hq)
  | succ i => exact Or.inr ⟨q^(2^i),⟨q,i,hq,rfl⟩,by rw [pow_succ 2 i,pow_mul]⟩

theorem necessary (sol : type_of% @OMA.S_oeis_a241927.main) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro n large hr exc
    have ev : Even n := ⟨n/2,by omega⟩
    rcases (FDResidues.mod24 n hr).mp (sol n ev (by omega)) with h | ⟨k,q,hq,e⟩
    · exact h
    · exact (exc k q hq e).elim
  · intro n large ev hd exc
    rcases (FDResidues.multiple3 n hd).mp (sol n ev (by omega)) with h | ⟨i,j,e⟩
    · exact h
    · exact (exc i j e).elim
  · intro n large ev _ _ exc
    obtain ⟨a,b,ha,hb,eq⟩ := sol n ev (by omega)
    rcases prime_or_square ha with h|⟨i,hi,ei⟩
    · exact ⟨a,b,h,hb,eq⟩
    rcases prime_or_square hb with h|⟨j,hj,ej⟩
    · exact ⟨b,a,h,ha,eq.trans (Nat.add_comm _ _)⟩
    · exact (exc i j hi hj (by rw [eq,ei,ej])).elim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a241927.main := by
  intro h1 h2 h3 n ev lo
  by_cases small : n ≤ 8000000
  · obtain ⟨p,q,hp,hq,e⟩ := FDTable.through n ev lo small
    exact ⟨p,q,of_prime hp,of_prime hq,e⟩
  have large : 8000000 < n := by omega
  by_cases hr : n%24 = 16
  · apply (FDResidues.mod24 n hr).mpr
    by_cases h : ∃ k q : ℕ, q.Prime ∧ n = 3^(2^(k+1))+q
    · exact .inr h
    · exact .inl (h1 n large hr (fun k q hp e => h ⟨k,q,hp,e⟩))
  by_cases hd : 3 ∣ n
  · apply (FDResidues.multiple3 n hd).mpr
    by_cases h : ∃ i j : ℕ, n = 3^(2^i)+3^(2^j)
    · exact .inr h
    · exact .inl (h2 n large ev hd (fun i j e => h ⟨i,j,e⟩))
  by_cases h : ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a^2+b^2
  · obtain ⟨a,b,ha,hb,e⟩ := h
    exact ⟨a^2,b^2,squared ha,squared hb,e⟩
  obtain ⟨p,b,hp,hb,e⟩ := h3 n large ev hd hr (fun a b ha hb e => h ⟨a,b,ha,hb,e⟩)
  exact ⟨p,b,of_prime hp,hb,e⟩

end OMA.R_oeis_a241927_R1

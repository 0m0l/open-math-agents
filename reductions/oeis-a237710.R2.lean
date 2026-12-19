import OMAStatements.S_oeis_a237710

/-!
For an odd prime witness at an even input, the next offset is even and has
the same prime count, except that the first two counts are both squares.
The even and odd inputs therefore share their odd witnesses.

At the next even input a witness can disappear only at offset 3 or at the
prime immediately after a square index. It suffices to cover the sums at
these two kinds of endpoints. In both cases an opening prime gap may
include the endpoint itself.
Credit: @sknowledge1
-/

namespace OMA.R_oeis_a237710_R2

/-- Cover the end of the isolated offset 1 when the twin and swapped prime
witnesses are both unavailable. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ¬(p+2).Prime →
    ¬IsSquare p.primeCounting →
    ∃ r j : ℕ, r.Prime ∧ 2 < r ∧ 2 ≤ j ∧
      r + Nat.nth Nat.Prime (j^2-1) ≤ p+3 ∧ p+3 < r + Nat.nth Nat.Prime (j^2)

/-- Cover an exit from a positive square-index prime gap. Only sums not
already covered by offset 1, the first exit case, or interchanging the
two prime summands have to be tested. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k →
    let b := Nat.nth Nat.Prime (k^2)
    ¬(p+b-1).Prime → ¬(p+b-3).Prime → ¬IsSquare p.primeCounting →
    ∃ r j : ℕ, r.Prime ∧ 2 < r ∧ 2 ≤ j ∧
      r + Nat.nth Nat.Prime (j^2-1) ≤ p+b ∧ p+b < r + Nat.nth Nat.Prime (j^2)

private theorem count_step (d : ℕ) :
    (d+1).primeCounting = d.primeCounting + if (d+1).Prime then 1 else 0 :=
  Nat.count_succ _ _

private theorem three_count : (3:ℕ).primeCounting = 2 := by decide
private theorem square_one : IsSquare (1:ℕ).primeCounting := by decide
private theorem square_two : IsSquare (2:ℕ).primeCounting := by decide

private theorem odd_step {d : ℕ} (hd : d%2=1) :
    IsSquare (d+1).primeCounting ↔ IsSquare d.primeCounting := by
  by_cases e : d=1
  · subst d; exact iff_of_true square_two square_one
  have nn : ¬(d+1).Prime := by
    intro hp
    rcases hp.eq_two_or_odd with h|h <;> omega
  simp [count_step d,nn]

/-- For every odd prime, exactly the same witness works at the two inputs. -/
theorem paired_witness {n p : ℕ} (hn : n%2=0) (hp : p.Prime) (h2 : 2 < p) :
    (p < n ∧ IsSquare (n-p).primeCounting) ↔
      (p < n+1 ∧ IsSquare (n+1-p).primeCounting) := by
  have oddp := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases lt : p<n
  · have eq : n+1-p = (n-p)+1 := by omega
    simp [lt,show p<n+1 by omega,eq,odd_step (show (n-p)%2=1 by omega)]
  · have : ¬p<n+1 := by omega
    simp [lt,this]

private theorem odd_witness_of_even {n : ℕ} (hn : n%2=0) (hbig : 2<n)
    (h : ∃ p : ℕ, p.Prime ∧ p<n ∧ IsSquare (n-p).primeCounting) : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < n ∧ IsSquare (Nat.primeCounting (n-p))) := by
  obtain ⟨p,pp,lt,sq⟩ := h
  by_cases e : p=2
  · subst p
    have eq : n-2=(n-3)+1 := by omega
    refine ⟨3,by decide,by decide,by omega,(odd_step (by omega : (n-3)%2=1)).mp ?_⟩
    rwa [← eq]
  exact ⟨p,pp,by have := pp.two_le; omega,lt,sq⟩

private theorem at_one {n : ℕ} (hn : 4 ≤ n) (hp : (n-1).Prime) : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < n ∧ IsSquare (Nat.primeCounting (n-p))) :=
  ⟨n-1,hp,by omega,by omega,by rw [show n-(n-1)=1 by omega]; exact square_one⟩

private theorem gap_iff {z j : ℕ} (hj : 1 ≤ j) :
    z.primeCounting = j^2 ↔
      Nat.nth Nat.Prime (j^2-1) ≤ z ∧ z < Nat.nth Nat.Prime (j^2) := by
  have l := Nat.lt_nth_iff_count_lt (p:=Nat.Prime) Nat.infinite_setOfPred_prime
    (a:=j^2-1) (b:=z+1)
  have u := Nat.count_le_iff_le_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime
    (a:=z+1) (b:=j^2)
  change j^2-1 < z.primeCounting ↔ _ at l
  change z.primeCounting ≤ j^2 ↔ _ at u
  have pos : 0 < j^2 := by positivity
  omega

private theorem use_gap {n : ℕ}
    (h : ∃ r j : ℕ, r.Prime ∧ 2<r ∧ 2≤j ∧
      r+Nat.nth Nat.Prime (j^2-1) ≤ n ∧ n < r+Nat.nth Nat.Prime (j^2)) :
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < n ∧ IsSquare (Nat.primeCounting (n-p))) := by
  obtain ⟨r,j,hr,h2,hj,lo,hi⟩ := h
  have pos := (Nat.prime_nth_prime (j^2-1)).pos
  have eq := (gap_iff (z:=n-r) (j:=j) (by omega)).mpr ⟨by omega,by omega⟩
  exact ⟨r,hr,h2,by omega,j,by simpa [pow_two] using eq⟩

private theorem gap_of_root {n : ℕ} (hn : n%2=0) (hb : 2<n) (h1 : ¬(n-1).Prime)
    (h : ∃ p : ℕ, p.Prime ∧ p<n ∧ IsSquare (n-p).primeCounting) :
    ∃ r j : ℕ, r.Prime ∧ 2<r ∧ 2≤j ∧
      r+Nat.nth Nat.Prime (j^2-1) ≤ n ∧ n < r+Nat.nth Nat.Prime (j^2) := by
  obtain ⟨r,pr,h2,lt,j,hj⟩ := odd_witness_of_even hn hb h
  have oddr := pr.eq_two_or_odd.resolve_left (by omega)
  have ne : n-r ≠ 1 := by intro e; exact h1 ((show n-1=r by omega) ▸ pr)
  have big := Nat.monotone_primeCounting (show 3≤n-r by omega)
  rw [three_count] at big
  have j2 : 2 ≤ j := by by_contra! hh; interval_cases j <;> simp_all
  obtain ⟨lo,hi⟩ := (gap_iff (z:=n-r) (by omega : 1≤j)).mp (by simpa [pow_two] using hj)
  exact ⟨r,j,pr,h2,j2,by omega,by omega⟩

private theorem first_exit (h : H1) {p : ℕ} (hp : p.Prime) (h2 : 2<p) :
    (∃ r : ℕ, r.Prime ∧ 2 < r ∧ r < p+3 ∧ IsSquare (Nat.primeCounting (p+3-r))) := by
  by_cases twin : (p+2).Prime
  · apply at_one (by omega); simpa using twin
  by_cases sq : IsSquare p.primeCounting
  · exact ⟨3,by decide,by decide,by omega,by simpa using sq⟩
  exact use_gap (h p hp h2 twin sq)

private theorem next_even (h1 : H1) (h2 : H2) {n : ℕ} (hn : n%2=0)
    (h : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < n ∧ IsSquare (Nat.primeCounting (n-p)))) : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < (n+2) ∧ IsSquare (Nat.primeCounting ((n+2)-p))) := by
  obtain ⟨p,pp,p2,lt,j,sq⟩ := h
  let d := n-p
  have oddp := pp.eq_two_or_odd.resolve_left (by omega)
  have od : d%2=1 := by dsimp [d]; omega
  have eq : n=p+d := by dsimp [d]; omega
  have sq' : d.primeCounting = j^2 := by simpa [d,pow_two] using sq
  by_cases one : d=1
  · simpa [eq,one,Nat.add_assoc] using first_exit h1 pp p2
  have big := Nat.monotone_primeCounting (show 3≤d by omega)
  rw [three_count,sq'] at big
  have j2 : 2≤j := by by_contra! hh; interval_cases j <;> simp_all
  have flat : ¬(d+1).Prime := by intro pr; rcases pr.eq_two_or_odd with h|h <;> omega
  have pre : (d+1).primeCounting=j^2 := by simp [count_step d,flat,sq']
  by_cases bp : (d+2).Prime
  · have idx := Nat.nth_count bp
    change Nat.nth Nat.Prime (d+1).primeCounting = d+2 at idx
    rw [pre] at idx
    have hb : 2 < d+2 := by omega
    by_cases start : (n+2-1).Prime
    · exact at_one (by omega) start
    by_cases other : (n+2-3).Prime
    · have f := first_exit h1 other (by by_contra! hh; have := other.two_le; omega)
      simpa only [show n+2-3+3=n+2 by omega] using f
    by_cases swap : IsSquare p.primeCounting
    · exact ⟨d+2,bp,hb,by omega,by simpa [show n+2-(d+2)=p by omega] using swap⟩
    have R := h2 p j pp p2 j2
    dsimp only at R
    rw [idx,show p+(d+2)=n+2 by omega] at R
    exact use_gap (R start other swap)
  · refine ⟨p,pp,p2,by omega,j,?_⟩
    change (n+2-p).primeCounting = j*j
    rw [show n+2-p=(d+1)+1 by omega,count_step,if_neg bp,pre,pow_two,add_zero]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237710.main := by
  intro h1 h2
  have ev (k : ℕ) : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < (2*k+4) ∧ IsSquare (Nat.primeCounting ((2*k+4)-p))) := by
    induction k with
    | zero => exact at_one (by decide) (by decide)
    | succ k ih => exact next_even h1 h2 (by omega) ih
  intro n hn
  by_cases three : n=3
  · subst n; exact ⟨2,by decide,by decide,square_one⟩
  let k := (n-4)/2
  obtain ⟨p,pr,hp,lt,sq⟩ := ev k
  by_cases he : n=2*k+4
  · exact he ▸ ⟨p,pr,lt,sq⟩
  have oddn : n=2*k+4+1 := by dsimp [k] at *; omega
  obtain ⟨lt',sq'⟩ := (paired_witness (by omega : (2*k+4)%2=0) pr hp).mp ⟨lt,sq⟩
  exact oddn ▸ ⟨p,pr,lt',sq'⟩

/-- Each endpoint condition also follows from the original conjecture. -/
theorem necessary (h : type_of% @OMA.S_oeis_a237710.main) : H1 ∧ H2 := by
  constructor
  · intro p pp p2 twin _
    have oddp := pp.eq_two_or_odd.resolve_left (by omega)
    exact gap_of_root (by omega) (by omega) (by simpa using twin) (h (p+3) (by omega))
  · intro p k pp p2 hk
    dsimp only
    intro hp _ _
    have oddp := pp.eq_two_or_odd.resolve_left (by omega)
    have qb := Nat.prime_nth_prime (k^2)
    have size := Nat.add_two_le_nth_prime (k^2)
    have kk : 0 < k^2 := by positivity
    have oddq := qb.eq_two_or_odd.resolve_left (by omega)
    exact gap_of_root (by omega) (by omega) hp (h _ (by omega))

end OMA.R_oeis_a237710_R2

import OMAReductions.R_oeis_a121069_R1
import Mathlib

-- Reduction oeis-a121069.R1.H1.R1 of step oeis-a121069.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a121069_R1_H1_R1

open OMA.S_oeis_a121069 Finset

/-- A sharp lower bound for the total length of a multiset of positive
even integers when each value occurs at most m times. -/
theorem capacity {α : Type*} (A : Finset α) (g : α → ℕ) {m : ℕ} (hm : 0 < m)
    (pos : ∀ i ∈ A, 0 < g i) (even : ∀ i ∈ A, 2 ∣ g i)
    (cap : ∀ d, (A.filter fun i => g i = d).card ≤ m) :
    A.card^2 + m*A.card ≤ m * ∑ i ∈ A, g i := by
  classical
  have count (L : ℕ) : (A.filter fun i => g i ≤ 2*L).card ≤ L*m := by
    have sub : (A.filter fun i => g i ≤ 2*L) ⊆
        (range L).biUnion fun d => A.filter fun i => g i = 2*(d+1) := by
      intro i hi
      obtain ⟨hi,hg⟩ := mem_filter.mp hi
      obtain ⟨d,hd⟩ := even i hi
      have := pos i hi
      exact mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hi,by omega⟩⟩
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    simpa using sum_le_sum (s:=range L) (fun d _ => cap (2*(d+1)))
  have deficit (L : ℕ) : (∑ i ∈ A, (2*(L+1)-g i)) ≤ L*(L+1)*m := by
    induction L with
    | zero =>
      have van : ∀ i ∈ A, 2*(0+1)-g i = 0 := by
        intro i hi
        have := pos i hi
        have := even i hi
        omega
      rw [sum_eq_zero van]
      omega
    | succ L ih =>
      have step (i) (hi : i ∈ A) :
          2*(L+1+1)-g i = (2*(L+1)-g i) + 2*(if g i ≤ 2*(L+1) then 1 else 0) := by
        have := even i hi
        split <;> omega
      rw [sum_congr rfl step,sum_add_distrib,← mul_sum,← card_filter]
      nlinarith only [ih,count (L+1)]
  let L := A.card/m
  have lo : L*m ≤ A.card := Nat.div_mul_le_self _ _
  have hi : A.card ≤ (L+1)*m := by
    have := Nat.mod_lt A.card hm
    have q := Nat.mod_add_div A.card m
    rw [add_mul,one_mul,mul_comm L m]
    unfold L
    omega
  have pay := sum_le_sum (s:=A) fun i _ =>
    (show 2*(L+1) ≤ g i + (2*(L+1)-g i) by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at pay
  have paid := pay.trans (Nat.add_le_add_left (deficit L) _)
  have r := Nat.mul_le_mul_left m paid
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le lo
  rw [hb] at hi r ⊢
  nlinarith only [r,Nat.mul_le_mul_left b hi]

theorem quadratic {m n k S D : ℕ} (hm : 0 < m) (hk : 0 < k)
    (bound : n^2+m*n ≤ m*S) :
    4*(n+k*m)^2*(D+k*(k-1)) ≤
      (S+m*D+(2*k-1)*(n+k*m))^2 := by
  let N := n+k*m
  let G := D+k*(k-1)
  let H := S+m*D+(2*k-1)*N
  have b : N^2 + m^2*G ≤ m*H := by
    unfold G H N
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1+j-1=j by omega,show 2*(1+j)-1=1+2*j by omega]
    nlinarith only [bound]
  change 4*N^2*G ≤ H^2
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < m^2)
  have am (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
    rcases le_total x y with h|h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
  nlinarith only [Nat.pow_le_pow_left b 2,am (N^2) (m^2*G)]

/-- Bound the combined sizes of any k tied modes. -/
theorem tied {α : Type*} (A : Finset α) (g : α → ℕ) {m : ℕ} (hm : 0 < m)
    (pos : ∀ i ∈ A, 0 < g i) (even : ∀ i ∈ A, 2 ∣ g i)
    (cap : ∀ d, (A.filter fun i => g i = d).card ≤ m)
    (T : Finset ℕ) (ne : T.Nonempty)
    (attain : ∀ d ∈ T, (A.filter fun i => g i = d).card = m) :
    4*A.card^2*((∑ d ∈ T,d)+T.card*(T.card-1)) ≤
      ((∑ i ∈ A,g i)+(2*T.card-1)*A.card)^2 := by
  let J := A.filter fun i => g i ∈ T
  let B := A.filter fun i => g i ∉ T
  have mp : ∀ i ∈ J, g i ∈ T := fun i hi => (mem_filter.mp hi).2
  have fib (d) (hd : d ∈ T) : (J.filter fun i => g i = d).card = m := by
    rw [← attain d hd]
    congr 1
    ext i
    simp only [J,mem_filter]
    grind
  have cnt : J.card = T.card*m := by
    have e := sum_fiberwise_of_maps_to mp (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rw [← e,sum_congr rfl fib,sum_const,smul_eq_mul]
  have mass : (∑ i ∈ J, g i) = m * ∑ d ∈ T, d := by
    rw [← sum_fiberwise_of_maps_to mp g,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ J.filter (fun i => g i = d), g i = d),
      sum_const,smul_eq_mul,fib d hd]
  have c : A.card = B.card + T.card*m := by
    rw [← cnt,add_comm]
    exact (card_filter_add_card_filter_not (s:=A) fun i => g i ∈ T).symm
  have s : (∑ i ∈ A, g i) = (∑ i ∈ B, g i) + m * ∑ d ∈ T, d := by
    rw [← mass,add_comm]
    exact (sum_filter_add_sum_filter_not A (fun i => g i ∈ T) g).symm
  have sub : B ⊆ A := filter_subset _ _
  have small := capacity B g hm (fun i hi => pos i (sub hi)) (fun i hi => even i (sub hi))
    (fun d => (card_le_card (filter_subset_filter _ sub)).trans (cap d))
  rw [c,s]
  exact quadratic hm (card_pos.mpr ne) small

/-- Count gaps after the exceptional gap 1, using the index just after 2. -/
theorem tally (n d : ℕ) :
    gapCount (Nat.nth Nat.Prime (n+1)) d =
      ((range n).filter fun i => Nat.nth Nat.Prime (i+2)-Nat.nth Nat.Prime (i+1)=d).card
      + if 1=d then 1 else 0 := by
  let P := Nat.nth Nat.Prime
  have inc : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hsize : n+1+2 ≤ P (n+1) := Nat.add_two_le_nth_prime _
  have fe : ((range (P (n+1))).filter fun i => P (i+1) ≤ P (n+1) ∧ P (i+1)-P i = d) =
      ((range (n+1)).filter fun i => P (i+1)-P i=d) := by
    ext i
    simp only [mem_filter,mem_range,inc.le_iff_le]
    omega
  unfold gapCount
  change ((range (P (n+1))).filter fun i => P (i+1) ≤ P (n+1) ∧ P (i+1)-P i = d).card = _
  rw [fe,card_filter,sum_range_succ',card_filter]
  simp only [P,Nat.zero_add,Nat.nth_prime_one_eq_three,Nat.nth_prime_zero_eq_two]

theorem gaps_even (i : ℕ) : 0 < Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1) ∧
    2 ∣ Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1) := by
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (i+1))
  have a := (Nat.prime_nth_prime (i+1)).eq_two_or_odd
  have b := (Nat.prime_nth_prime (i+2)).eq_two_or_odd
  have := Nat.add_two_le_nth_prime (i+1)
  change Nat.nth Nat.Prime (i+1) < Nat.nth Nat.Prime (i+2) at inc
  omega

theorem total (n : ℕ) :
    (∑ i ∈ range n, (Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1))) =
      Nat.nth Nat.Prime (n+1)-3 := by
  have mono : Monotone (fun i : ℕ => Nat.nth Nat.Prime (i+1)) :=
    fun _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  simpa only [Nat.zero_add,Nat.nth_prime_one_eq_three] using sum_range_tsub mono n

/-- An unconditional simultaneous bound at every prime cutoff.
Here n counts the gaps between odd primes. -/
theorem joint (n : ℕ) (T : Finset ℕ) (ne : T.Nonempty)
    (wins : ∀ d ∈ T, 1 < d ∧ IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d) :
    4*n^2*((∑ d ∈ T,d)+T.card*(T.card-1)) ≤
      (Nat.nth Nat.Prime (n+1)-3+(2*T.card-1)*n)^2 := by
  let x := Nat.nth Nat.Prime (n+1)
  let g (i : ℕ) := Nat.nth Nat.Prime (i+2)-Nat.nth Nat.Prime (i+1)
  obtain ⟨d,hd⟩ := ne
  obtain ⟨_,pos,cap⟩ := wins d hd
  have ub (b) : ((range n).filter fun i => g i=b).card ≤ gapCount x d := by
    have := cap b
    rw [tally n b] at this
    exact (Nat.le_add_right _ _).trans this
  have eq (b) (hb : b ∈ T) : ((range n).filter fun i => g i=b).card = gapCount x d := by
    obtain ⟨hi,_,win⟩ := wins b hb
    have ge := win d
    rw [tally n b,if_neg (by omega : ¬1=b),add_zero] at ge
    exact le_antisymm (ub b) ge
  have h := tied (range n) g pos (fun i _ => (gaps_even i).1) (fun i _ => (gaps_even i).2)
    ub T ⟨d,hd⟩ eq
  unfold g at h
  rwa [card_range,total] at h

theorem single (n d : ℕ) (hd : 1 < d) (win : IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d) :
    4*n^2*d ≤ (Nat.nth Nat.Prime (n+1)-3+n)^2 := by
  simpa using joint n {d} (by simp) (by simpa using And.intro hd win)

theorem advance (n d : ℕ) :
    gapCount (Nat.nth Nat.Prime (n+2)) d =
      gapCount (Nat.nth Nat.Prime (n+1)) d +
        if Nat.nth Nat.Prime (n+2)-Nat.nth Nat.Prime (n+1) = d then 1 else 0 := by
  rw [tally (n+1),tally n,card_filter,card_filter,sum_range_succ]
  omega

theorem factor_test {d : ℕ} (even : 2 ∣ d) (sq : Squarefree d)
    (full : ∀ p q : ℕ, p.Prime → q.Prime → p < q → q ∣ d → p ∣ d) :
    ∃ r : ℕ, r.Prime ∧ d = primorial r := by
  have hn : d.primeFactors.Nonempty :=
    ⟨2,Nat.mem_primeFactors.mpr ⟨by decide,even,sq.ne_zero⟩⟩
  let r := d.primeFactors.max' hn
  obtain ⟨hr,hrd,hz⟩ := Nat.mem_primeFactors.mp (max'_mem d.primeFactors hn)
  have f : d.primeFactors = r.primesLE := by
    ext p
    rw [Nat.mem_primesLE]
    constructor
    · exact fun hp => ⟨le_max' _ _ hp,(Nat.mem_primeFactors.mp hp).1⟩
    · rintro ⟨le,prime⟩
      refine Nat.mem_primeFactors.mpr ⟨prime,?_,hz⟩
      rcases le.eq_or_lt with h|h
      · exact h.symm ▸ hrd
      · exact full p r prime hr h hrd
  exact ⟨r,hr,by rw [primorial_eq_prod_primesLE,← f,Nat.prod_primeFactors_of_squarefree sq]⟩

theorem gap_le {x d : ℕ} (h : 0 < gapCount x d) : d ≤ x := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  obtain ⟨_,u,v⟩ := mem_filter.mp hi
  omega

theorem frequent {n e : ℕ} (he : 2 ≤ gapCount (Nat.nth Nat.Prime (n+1)) e) :
    1 < e ∧ 2 ∣ e := by
  rw [tally] at he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 <
    ((range n).filter fun i => Nat.nth Nat.Prime (i+2)-Nat.nth Nat.Prime (i+1)=e).card by
      split at he <;> omega)
  have := (mem_filter.mp hi).2
  obtain ⟨a,b⟩ := gaps_even i
  omega

theorem twos (n : ℕ) (hn : 2 ≤ n) : 2 ≤ gapCount (Nat.nth Nat.Prime (n+1)) 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [advance 1,advance 0,tally 0]
    norm_num [Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven]
  | succ n _ ih =>
    rw [advance n]
    omega

/-- A new large champion must draw level with a previous champion
on the very last gap, which is itself the new champion. -/
theorem first_tie (n d : ℕ) (hd : 8 ≤ d)
    (win : IsJumpingChampion (Nat.nth Nat.Prime (n+2)) d)
    (new : ¬ IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d) :
    Nat.nth Nat.Prime (n+2)-Nat.nth Nat.Prime (n+1) = d ∧
    2 ≤ gapCount (Nat.nth Nat.Prime (n+2)) d ∧
    ∃ e : ℕ, e ≠ d ∧ IsJumpingChampion (Nat.nth Nat.Prime (n+1)) e ∧
      gapCount (Nat.nth Nat.Prime (n+2)) e = gapCount (Nat.nth Nat.Prime (n+2)) d := by
  have hn : 2 ≤ n+1 := by
    have := gap_le win.1
    by_contra! h
    rw [show n=0 by omega,Nat.zero_add,Nat.nth_prime_two_eq_five] at this
    omega
  have m := (twos (n+1) hn).trans (win.2 2)
  change 2 ≤ gapCount (Nat.nth Nat.Prime (n+2)) d at m
  have a := advance n d
  have pd : 0 < gapCount (Nat.nth Nat.Prime (n+1)) d := by split at a <;> omega
  obtain ⟨e,he⟩ : ∃ e, gapCount (Nat.nth Nat.Prime (n+1)) d <
      gapCount (Nat.nth Nat.Prime (n+1)) e := by
    by_contra! h
    exact new ⟨pd,h⟩
  have b := advance n e
  have c := win.2 e
  have last : Nat.nth Nat.Prime (n+2)-Nat.nth Nat.Prime (n+1) = d := by
    by_contra h
    rw [if_neg h] at a
    omega
  have ne : e ≠ d := by rintro rfl; omega
  rw [if_pos last] at a
  refine ⟨last,m,e,ne,⟨by omega,?_⟩,by omega⟩
  intro i
  have := advance n i
  have := win.2 i
  omega

theorem legal {e : ℕ} (he : 1 < e) (even : 2 ∣ e)
    (large : 8 ≤ e → ∃ p : ℕ, p.Prime ∧ e = primorial p) :
    e = 4 ∨ ∃ p : ℕ, p.Prime ∧ e = primorial p := by
  by_cases h : 8 ≤ e
  · exact Or.inr (large h)
  rcases (show e = 2 ∨ e = 4 ∨ e = 6 by omega) with rfl|rfl|rfl
  · exact Or.inr ⟨2,by decide,by decide⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨3,by decide,by decide⟩

theorem pair_bound (n d e : ℕ) (hd : 1 < d) (he : 1 < e) (ne : e ≠ d)
    (win : IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d)
    (eq : gapCount (Nat.nth Nat.Prime (n+1)) e = gapCount (Nat.nth Nat.Prime (n+1)) d) :
    4*n^2*(d+e+2) ≤ (Nat.nth Nat.Prime (n+1)-3+3*n)^2 := by
  have we : IsJumpingChampion (Nat.nth Nat.Prime (n+1)) e :=
    ⟨eq.symm ▸ win.1,fun i => (win.2 i).trans_eq eq.symm⟩
  have j := joint n {d,e} (by simp) (by simp [hd,he,win,we])
  simpa only [sum_pair ne.symm,card_pair ne.symm] using j

/-- In fact the two comparisons are necessary. If the original exclusion
holds, maximize over the finite set of possible gaps to find a legal winner. -/
theorem ahead (answer : OMA.R_oeis_a121069_R1.H1) (n d : ℕ) (hd : 8 ≤ d)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ d = primorial p)
    (m : 2 ≤ gapCount (Nat.nth Nat.Prime (n+1)) d) :
    ∃ b : ℕ, (b = 4 ∨ ∃ p : ℕ, p.Prime ∧ b = primorial p) ∧
      gapCount (Nat.nth Nat.Prime (n+1)) d < gapCount (Nat.nth Nat.Prime (n+1)) b := by
  let x := Nat.nth Nat.Prime (n+1)
  have pd : 0 < gapCount x d := lt_of_lt_of_le (by decide : 0 < 2) m
  obtain ⟨b,_,hb⟩ := exists_max_image (range (x+1)) (gapCount x) (by simp)
  have cap (i : ℕ) : gapCount x i ≤ gapCount x b := by
    by_cases h : 0 < gapCount x i
    · exact hb i (mem_range.mpr (Nat.lt_succ_of_le (gap_le h)))
    · omega
  have mb := m.trans (cap d)
  obtain ⟨hi,even⟩ := frequent mb
  have ok := legal hi even fun h => answer x b (Nat.prime_nth_prime _) h even
    ⟨pd.trans_le (cap d),cap⟩
  refine ⟨b,ok,?_⟩
  by_contra! h
  exact bad (answer x d (Nat.prime_nth_prime _) hd (frequent m).2
    ⟨pd,fun i => (cap i).trans h⟩)

/-- At a tie with a gap divisible by a prime square,
some 4 or primorial must already be strictly ahead. -/
def H1 : Prop := ∀ n : ℕ,
  let x := Nat.nth Nat.Prime (n+2)
  let d := x - Nat.nth Nat.Prime (n+1)
  8 ≤ d → ¬ Squarefree d →
  4*(n+1)^2*d ≤ (x-3+(n+1))^2 →
  ∀ e : ℕ, (e = 4 ∨ ∃ p : ℕ, p.Prime ∧ e = primorial p) → e ≠ d →
  2 ≤ gapCount x d → gapCount x e = gapCount x d →
  4*(n+1)^2*(d+e+2) ≤ (x-3+3*(n+1))^2 →
  ∃ b : ℕ, (b = 4 ∨ ∃ p : ℕ, p.Prime ∧ b = primorial p) ∧ gapCount x d < gapCount x b

/-- At a tie with a squarefree gap missing a smaller prime factor,
some 4 or primorial must already be strictly ahead. -/
def H2 : Prop := ∀ n : ℕ,
  let x := Nat.nth Nat.Prime (n+2)
  let d := x - Nat.nth Nat.Prime (n+1)
  8 ≤ d → Squarefree d → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ∣ d ∧ ¬ p ∣ d) →
  4*(n+1)^2*d ≤ (x-3+(n+1))^2 →
  ∀ e : ℕ, (e = 4 ∨ ∃ p : ℕ, p.Prime ∧ e = primorial p) → e ≠ d →
  2 ≤ gapCount x d → gapCount x e = gapCount x d →
  4*(n+1)^2*(d+e+2) ≤ (x-3+3*(n+1))^2 →
  ∃ b : ℕ, (b = 4 ∨ ∃ p : ℕ, p.Prime ∧ b = primorial p) ∧ gapCount x d < gapCount x b

theorem necessary (answer : OMA.R_oeis_a121069_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n x d hd ns _ _ _ _ m _ _
    apply ahead answer (n+1) d hd _ m
    rintro ⟨p,_,h⟩
    exact ns (h.symm ▸ squarefree_primorial p)
  · intro n x d hd _ hole _ _ _ _ m _ _
    apply ahead answer (n+1) d hd _ m
    obtain ⟨p,q,hp,hq,lt,dvd,miss⟩ := hole
    rintro ⟨r,_,h⟩
    rw [h] at dvd miss
    exact miss (hp.dvd_primorial_iff.mpr (lt.le.trans (hq.dvd_primorial_iff.mp dvd)))

theorem main : H1 → H2 → OMA.R_oeis_a121069_R1.H1 := by
  intro nonsquarefree missing
  have step (n d : ℕ) (hd : 8 ≤ d) (even : 2 ∣ d)
      (win : IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d) :
      ∃ p : ℕ, p.Prime ∧ d = primorial p := by
    induction n generalizing d with
    | zero =>
      have := gap_le win.1
      rw [Nat.zero_add,Nat.nth_prime_one_eq_three] at this
      omega
    | succ n ih =>
      by_cases prev : IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d
      · exact ih d hd even prev
      obtain ⟨last,m,e,ne,prevE,eq⟩ := first_tie n d hd win prev
      have me := m.trans_eq eq.symm
      obtain ⟨he,evenE⟩ := frequent (n:=n+1) me
      have ok := legal he evenE (fun h => ih e h evenE prevE)
      have hd' : 1 < d := by omega
      have a := single (n+1) d hd' win
      have c := pair_bound (n+1) d e hd' he ne win eq
      have one := nonsquarefree n
      have two := missing n
      dsimp only at one two
      rw [last] at one two
      by_cases sq : Squarefree d
      · apply factor_test even sq
        intro p q hp hq lt dvd
        by_contra miss
        obtain ⟨b,_,h⟩ := two hd sq ⟨p,q,hp,hq,lt,dvd,miss⟩ a e ok ne m eq c
        exact (win.2 b).not_gt h
      · obtain ⟨b,_,h⟩ := one hd sq a e ok ne m eq c
        exact False.elim ((win.2 b).not_gt h)
  intro x d hx hd even win
  have e := Nat.nth_count hx
  cases h : Nat.count Nat.Prime x with
  | zero =>
    rw [h,Nat.nth_prime_zero_eq_two] at e
    have := gap_le win.1
    omega
  | succ n =>
    rw [h] at e
    exact step n d hd even (e.symm ▸ win)

end OMA.R_oeis_a121069_R1_H1_R1

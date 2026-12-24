import OMAReductions.R_oeis_a356431_R1

-- Reduction oeis-a356431.R1.H2.R1 of step oeis-a356431.R1.H2
-- Credit: @Cameron-Lyons

namespace OMA.R_oeis_a356431_R1_H2_R1

open OMA.S_oeis_a356431

/-!
# Fixed points via the shape of exceptional large outputs
Write M for the prefix maximum. The conditions below separate a finite check,
two estimates for M and a condition on terms coprime to 6. All four are
independent statements about the original sequence. The proof uses earlier
greedy choices, including two further choices in the last exceptional cases.
The proposed estimates have been tested numerically. See the discussion on
the problem page for asymptotic arguments, which do not supply these cutoffs.
-/

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 1000000 → a n ≠ n

/-- Index in terms of the high water mark M. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    (∀ j ≤ n, 710 * a j ≤ 1000 * n) ∧ (∃ j ≤ n, 1000 * n ≤ 719 * a j)

/-- Multiples of 2 or 3 stay close to the maximum through the next term. -/
def H3 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → j ≤ i+1 → 400000 ≤ a j →
    ¬ (a i).Coprime 6 → 999 * a j ≤ 1000 * a i

/-- Above 0.665 M, a term coprime to 6 shares a large prime with its
predecessor. Removing it from the predecessor leaves a 2,3-smooth number. -/
def H4 : Prop :=
  ∀ i : ℕ, 2 ≤ i → 400000 ≤ a (i+1) → (a (i+1)).Coprime 6 →
    (∀ j ≤ i+1, 665 * a j ≤ 1000 * a (i+1)) →
    ∃ p u v : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ a (i+1) ∧ a (i+1) < p^2 ∧
      a i < p^2 ∧ a i = 2^u * 3^v * p

/- Source: https://github.com/lefttosolve2/open-math-agents/blob/619e85fe96eeed4bdee5c1412403236e8469e82c/proofs/oeis-a356431.R1.H1.lean
Sequence basics adapted from @vidvudsc, GreedyDivisors.lookup, mem,
step, above, inj, common and least in proofs/oeis-a356431.R1.H1.lean.
Here the lemmas use the original one-based indexing throughout. -/

theorem at_head (i : ℕ) : a (i+2) = (terms i).headD 0 := by
  have len : ∀ k, (terms k).length = k+2 := by
    intro k
    induction k <;> simp_all [terms]
  rw [a, if_neg (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by rw [len]; omega), len]
  rw [show i+2+2-1-(i+2-1)=2 by omega]
  cases i <;> simp [terms]

theorem next_value (i : ℕ) : a (i+3) = OMA.S_oeis_a356431.next (terms i) := by
  rw [show i+3=i+1+2 by omega,at_head,terms]
  rfl

theorem at_one : a 1 = 1 := by simp [a, terms]
theorem at_two : a 2 = 2 := by simpa [terms] using at_head 0

theorem in_prefix (i x : ℕ) : x ∈ terms i ↔ ∃ j, 1 ≤ j ∧ j ≤ i+2 ∧ a j = x := by
  induction i with
  | zero =>
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨2,by decide,le_rfl,at_two⟩
      · exact ⟨1,le_rfl,by decide,at_one⟩
    · rintro ⟨j,h1,hj,rfl⟩
      interval_cases j <;> simp [at_one,at_two]
  | succ i ih =>
    rw [terms,List.mem_cons,ih,← next_value]
    constructor
    · rintro (rfl|⟨j,h1,hj,rfl⟩)
      · exact ⟨i+3,by omega,by omega,rfl⟩
      · exact ⟨j,h1,by omega,rfl⟩
    · rintro ⟨j,h1,hj,rfl⟩
      by_cases hh : j=i+3
      · exact Or.inl (by rw [hh])
      · exact Or.inr ⟨j,h1,by omega,rfl⟩

theorem shared {p x y : ℕ} (hp : 1 < p) (hx : 0 < x) (u : p ∣ x) (v : p ∣ y) :
    1 < x.gcd y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd u v))

theorem step_ok (i : ℕ) (hi : 1 < a (i+2)) :
    0 < a (i+3) ∧ a (i+3) ∉ terms i ∧
    1 < (a (i+3)).gcd (a (i+2)) ∧ 1 < (a (i+3)).gcd (a (i+2)).divisors.card := by
  let y := (terms i).headD 0
  let d := y.divisors.card
  rw [at_head] at hi
  have hy : 1 < y := hi
  have hd : 1 < d := by
    apply Finset.one_lt_card.mpr
    exact ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
      y,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,by omega⟩
  let x := ((terms i).sum+1)*(y*d)
  have h : (terms i).sum < x :=
    Nat.le_mul_of_pos_right _ (by positivity : 0 < y*d)
  have hx : 0 < x := by omega
  rw [next_value,at_head]
  unfold OMA.S_oeis_a356431.next
  apply Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ t ∉ terms i ∧ 1 < t.gcd y ∧ 1 < t.gcd d})
  exact ⟨x,hx,fun he => (not_le.mpr h) (List.le_sum_of_mem he),
    shared hy hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_refl _),
    shared hd hx (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_refl _)⟩

theorem greater (i : ℕ) : 1 < a (i+2) := by
  induction i with
  | zero => rw [show 0+2=2 by decide, at_two];decide
  | succ i ih =>
    obtain ⟨h,h',_⟩ := step_ok i ih
    have ne : a (i+3) ≠ 1 := fun e => h' ((in_prefix _ _).mpr ⟨1,le_rfl,by omega,at_one.trans e.symm⟩)
    change 1 < a (i+3)
    omega

theorem earlier_ne {j k : ℕ} (hj : 1 ≤ j) (hk : j < k) : a j ≠ a k := by
  by_cases h : k=2
  · have : j=1 := by omega
    rw [this,h,at_one,at_two]
    decide
  obtain ⟨i,rfl⟩ : ∃ i, k=i+3 := ⟨k-3,by omega⟩
  intro he
  exact (step_ok i (greater i)).2.1 ((in_prefix _ _).mpr ⟨j,hj,by omega,he⟩)

theorem must_occur {i x : ℕ} (hi : 2 ≤ i) (hx : 2 < x) (hs : x < a (i+1))
    (h1 : 1 < x.gcd (a i)) (h2 : 1 < x.gcd (a i).divisors.card) :
    ∃ j, 2 ≤ j ∧ j < i ∧ a (j+1) = x := by
  obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
  have mem : x ∈ terms k := by
    by_contra hn
    apply (not_le.mpr hs)
    rw [show k+2+1=k+3 by omega,next_value]
    rw [at_head] at h1 h2
    exact Nat.sInf_le (s := {t : ℕ | 0<t ∧ t ∉ terms k ∧ 1<t.gcd ((terms k).headD 0) ∧
      1<t.gcd ((terms k).headD 0).divisors.card}) ⟨by omega,hn,h1,h2⟩
  obtain ⟨j,hp,hj,he⟩ := (in_prefix _ _).mp mem
  have h3 : 3 ≤ j := by
    by_contra! h
    interval_cases j <;> simp [at_one,at_two] at he <;> omega
  exact ⟨j-1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩

theorem at_prime_power {r : ℕ} (hr : r.Prime) (u : ℕ) :
    (r^u).divisors.card = u+1 := by
  rw [Nat.divisors_prime_pow hr,Finset.card_map,Finset.card_range]

theorem count_for_shape {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (u v : ℕ) :
    (2^u*3^v*p).divisors.card = (u+1)*(v+1)*2 := by
  have h₂ : Nat.Coprime 2 p := Nat.coprime_primes Nat.prime_two hp |>.mpr (by omega)
  have h₃ : Nat.Coprime 3 p := Nat.coprime_primes Nat.prime_three hp |>.mpr (by omega)
  have ha : Nat.Coprime (2^u) (3^v) :=
    ((show Nat.Coprime 2 3 by decide).pow_left u).pow_right v
  have hb : Nat.Coprime (2^u*3^v) p := (h₂.pow_left u).mul_left (h₃.pow_left v)
  have he := at_prime_power hp 1
  rw [pow_one] at he
  rw [hb.card_divisors_mul,ha.card_divisors_mul,he,at_prime_power Nat.prime_two,
    at_prime_power Nat.prime_three]

theorem prime_ge {q z : ℕ} (hq : q.Prime) (hz : Nat.Coprime z 6) (hd : q ∣ z) : 5 ≤ q := by
  have hh := Nat.Coprime.coprime_dvd_left hd hz
  by_contra! h
  have h2 := hq.two_le
  interval_cases q <;> revert hh <;> decide

theorem small_product {u v p : ℕ} (h : 2^u*3^v*p < p^2) :
    u+v+1 < p := by
  have hl : u+v+1 ≤ 2^(u+v) := by
    suffices ∀ k : ℕ, k+1 ≤ 2^k from this _
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hs : 2^(u+v) ≤ 2^u*3^v := by
    rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  rw [sq] at h
  exact lt_of_le_of_lt (hl.trans hs) (Nat.lt_of_mul_lt_mul_right h)

theorem not_thin {u v p q : ℕ} (hq : 5 ≤ q) (hd : q ∣ (u+1)*(v+1)) :
    ¬ Nat.Coprime (2^u*3^v*p) 6 := by
  intro h
  have h2 := Nat.Coprime.coprime_dvd_left
    (show 2^u ∣ 2^u*3^v*p from dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h
  have h3 := Nat.Coprime.coprime_dvd_left
    (show 3^v ∣ 2^u*3^v*p from dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h
  cases u with
  | succ u =>
    rw [pow_succ] at h2
    have hh := Nat.Coprime.coprime_dvd_left (dvd_mul_left 2 (2^u)) h2
    revert hh;decide
  | zero =>
    cases v with
    | succ v =>
      rw [pow_succ] at h3
      have hh := Nat.Coprime.coprime_dvd_left (dvd_mul_left 3 (3^v)) h3
      revert hh;decide
    | zero =>
      have hh := Nat.le_of_dvd (by decide : 0 < (0+1)*(0+1)) hd
      omega

/-- Recover the second prime in a high transition, directly from the rule. -/
theorem shaped (H : H4) {i : ℕ} (hi : 2 ≤ i)
    (hlarge : 400000 ≤ a (i+1)) (hthin : (a (i+1)).Coprime 6)
    (hfront : ∀ j ≤ i+1, 665*a j ≤ 1000*a (i+1)) :
    ∃ p u v q c : ℕ, p.Prime ∧ 5 ≤ p ∧ a (i+1) < p^2 ∧
      a i = 2^u*3^v*p ∧ a (i+1) = c*p ∧ q.Prime ∧ 5 ≤ q ∧
      q ∣ (u+1)*(v+1) ∧ q ∣ c := by
  obtain ⟨p,u,v,hp,hp5,hdiv,hout,hin,hsh⟩ := H i hi hlarge hthin hfront
  obtain ⟨c, hc⟩ := hdiv
  rw [Nat.mul_comm] at hc
  have hg : 1 < (a (i+1)).gcd (a i).divisors.card := by
    obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
    exact (step_ok k (greater k)).2.2.2
  obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  obtain ⟨hd1,hd2⟩ := Nat.dvd_gcd_iff.mp hqg
  have hq5 := prime_ge hq hthin hd1
  rw [hsh,count_for_shape hp hp5] at hd2
  have hf := hq.dvd_mul.mp hd2
  have hd := hf.resolve_right (fun f => by have := Nat.le_of_dvd (by decide : 0 < 2) f; omega)
  rw [hsh] at hin
  have ht := small_product hin
  have hlt : q < p := by
    rcases hq.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (Nat.succ_pos u) h; omega
    · have := Nat.le_of_dvd (Nat.succ_pos v) h; omega
  rw [hc] at hd1
  exact ⟨p,u,v,q,c,hp,hp5,hout,hsh,hc,hq,hq5,hd,
    (hq.dvd_mul.mp hd1).resolve_right (fun f => by
      rcases hp.eq_one_or_self_of_dvd _ f with e|e <;> omega)⟩

theorem close_to_front (H : H3) {i : ℕ} (hi : 1 ≤ i) (hh : ¬ (a i).Coprime 6)
    (hy : 400000 ≤ a (i+1)) (j : ℕ) (hj : j ≤ i+1) :
    999*a j ≤ 1000*a i := by
  by_cases h : 400000 ≤ a j
  · exact H i j hi hj h hh
  have := H i (i+1) hi le_rfl hy hh
  omega

/-- A cheaper admissible multiple of the same prime has its own earlier
transition. The large prime is unique, and we recover an earlier coefficient
w, in a much shorter interval, with a shared prime in the divisor count. -/
theorem back (bulk : H3) (shape : H4) {i p m c q t : ℕ}
    (hi : 2 ≤ i) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : c < p) (hh : a i = m*p) (hy : a (i+1) = c*p)
    (hb : ¬ (a i).Coprime 6) (hsize : 700000 ≤ m*p)
    (hq : 1 < q) (hd : q ∣ (a i).divisors.card)
    (ht : 666*m < 1000*t) (hlt : t < c) (hdv : q ∣ t) (hcop : t.Coprime 6) :
    ∃ j w : ℕ, 2 ≤ j ∧ j < i ∧ a (j+1) = t*p ∧ a j = w*p ∧ w ≠ m ∧
      999*t ≤ 1000*w ∧ 999*w ≤ 1000*m ∧
      ∃ x z : ℕ, w = 2^x*3^z ∧ 1 < t.gcd ((x+1)*(z+1)) := by
  have hl : 666*(m*p) < 1000*(t*p) := by
    simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right ht hp.pos
  have hactive : 400000 ≤ t*p := by omega
  have htp : 2 < t*p := by omega
  have hv : 1 < (t*p).gcd (a i) := by
    rw [hh]
    exact shared hp.one_lt (by omega) (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hw : 1 < (t*p).gcd (a i).divisors.card :=
    shared hq (by omega) (dvd_mul_of_dvd_left hdv _) hd
  have present : t*p < a (i+1) := by rw [hy];exact Nat.mul_lt_mul_of_pos_right hlt hp.pos
  obtain ⟨j,hj,hji,hout⟩ := must_occur hi htp present hv hw
  have near (k : ℕ) (hk : k ≤ i+1) : 999*a k ≤ 1000*(m*p) := by
    by_cases hm : 400000 ≤ a k
    · rw [← hh]
      exact bulk i k (by omega) hk hm hb
    omega
  have tall : ∀ k ≤ j+1, 665*a k ≤ 1000*a (j+1) := by
    intro k hk
    have := near k (by omega)
    rw [hout]
    omega
  have cp : p.Coprime 6 := by
    have hp2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    have hp3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
    exact hp2.mul_right hp3
  obtain ⟨l,x,z,r,v,hlp,_,hy2,hin,hvc,hr,hr5,hrs,hrv⟩ :=
    shaped shape hj (by rwa [hout]) (by rw [hout];exact hcop.mul_left cp) tall
  have heq : l=p := by
    have hld : l ∣ t*p := by rw [← hout,hvc];exact dvd_mul_left _ _
    rcases hlp.dvd_mul.mp hld with h|h
    · have hlt' : l ≤ t := Nat.le_of_dvd (by omega) h
      have hn : l^2 ≤ t*p := by rw [sq];exact Nat.mul_le_mul hlt' (by omega)
      omega
    · exact (hp.eq_one_or_self_of_dvd _ h).resolve_left hlp.ne_one
  subst l
  have htv : t=v := Nat.eq_of_mul_eq_mul_right hp.pos (hout.symm.trans hvc)
  subst v
  let w := 2^x*3^z
  have close : 999*a j ≤ 1000*(m*p) := near j (by omega)
  have lower := bulk j (j+1) (by omega) le_rfl (by omega)
    (by rw [hin]; exact not_thin hr5 hrs)
  rw [hout,hin] at lower
  rw [hin] at close
  refine ⟨j,w,hj,hji,hout,hin,?_,?_,?_,x,z,rfl,?_⟩
  · intro h
    apply earlier_ne (by omega : 1 ≤ j) hji
    exact (show a j=w*p from hin).trans (by rw [h,hh])
  · apply Nat.le_of_mul_le_mul_right _ hp.pos
    simpa only [w,mul_assoc] using lower
  · apply Nat.le_of_mul_le_mul_right _ hp.pos
    simpa only [w,mul_assoc] using close
  · have hv0 : 0 < t := by
      by_contra! hz
      have : t=0 := by omega
      simp [this] at htp
    exact shared hr.one_lt hv0 hrv hrs

private theorem thin_sequence (l : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, l < f i ∧ f i ≤ l+3*i+4 ∧ (f i).Coprime 6 := by
  let f : ℕ → ℕ := fun i =>
    6*(l/6+i/2) +
      if l%6=0 then (if i%2=0 then 1 else 5)
      else if l%6=5 then (if i%2=0 then 7 else 11)
      else (if i%2=0 then 5 else 7)
  refine ⟨f, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro i
    dsimp only [f]
    split_ifs <;> omega
  intro i
  have hb : l < f i ∧ f i ≤ l+3*i+4 ∧ ((f i)%6=1 ∨ (f i)%6=5) := by
    dsimp only [f]
    split_ifs <;> omega
  refine ⟨hb.1, hb.2.1, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  rcases hb.2.2 with h | h <;> rw [h] <;> decide

private theorem sparse_card {a e m : ℕ} (hm : m = 2^a*3^e)
    (T : Finset ℕ) (ht : ∀ w ∈ T, 665*m < 1000*w ∧ 999*w ≤ 1000*m ∧ ∃ i k : ℕ, w = 2^i*3^k) :
    T.card ≤ a+e+1 := by
  classical
  have repr : ∀ w ∈ T, ∃ k i : ℕ, w = 2^i*3^k := by
    intro w hw
    obtain ⟨i,k,h⟩ := (ht w hw).2.2
    exact ⟨k,i,h⟩
  choose! k i hi using repr
  have maps : Set.MapsTo k (T : Set ℕ) (↑(Finset.range (a+e+1))) := by
    intro w hw
    apply Finset.mem_range.mpr
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    calc
      3^(k w) ≤ 2^(i w)*3^(k w) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = w := (hi w hw).symm
      _ < 3^(a+e+1) := by
        have hm3 : m ≤ 3^(a+e) := by rw [hm, pow_add];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        rw [pow_succ]
        have hpos : 0 < 3^(a+e) := by positivity
        have := (ht w hw).2.1
        omega
  have order (w z : ℕ) (hw : w ∈ T) (hz : z ∈ T) (h : k w = k z) : i z ≤ i w := by
    by_contra! hf
    have h2 : 2*w ≤ z := by
      rw [hi w hw, hi z hz, h, ← mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hf)
    have h₁ := (ht w hw).1
    have h₂ := (ht z hz).2.1
    omega
  have hinj : Set.InjOn k (T : Set ℕ) := by
    intro w hw z hz h
    rw [hi w hw,hi z hz,h,le_antisymm (order z w hz hw h.symm) (order w z hw hz h)]
  simpa using Finset.card_le_card_of_injOn k maps hinj

/-- No injection of all demanded earlier multipliers into the available
2,3-smooth interval is possible in the indicated window. -/
theorem width_bound {a e m q c : ℕ} (hm : m = 2^a*3^e)
    (hq : q.Prime) (hc : q ∣ c)
    (ht : Nat.Coprime c 6) (hl : 710*m ≤ 1000*c)
    (F : ℕ → ℕ)
    (hinj : Set.InjOn F {t : ℕ | 666*m < 1000*t ∧ t < c ∧ q ∣ t ∧ t.Coprime 6})
    (hF : Set.MapsTo F {t : ℕ | 666*m < 1000*t ∧ t < c ∧ q ∣ t ∧ t.Coprime 6}
      {w : ℕ | 665*m < 1000*w ∧ 999*w ≤ 1000*m ∧ ∃ i k : ℕ, w = 2^i*3^k}) :
    m ≤ 23*q*(3*(a+e+1)+4) := by
  classical
  have hqp := hq.pos
  by_contra! big
  · let l := 666*m/(1000*q)
    obtain ⟨f,hmono,hf⟩ := thin_sequence l
    let J := (Finset.range (a+e+1+1)).image fun i => q*f i
    have hcard : J.card = a+e+1+1 := by
      have inj : Function.Injective (fun i => q*f i) := by
        intro i j h
        exact hmono.injective (Nat.eq_of_mul_eq_mul_left hq.pos h)
      simp [J, Finset.card_image_of_injective _ inj]
    have H : (J : Set ℕ) ⊆ {t : ℕ | 666*m < 1000*t ∧ t < c ∧ q ∣ t ∧ t.Coprime 6} := by
      intro t h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      have his : i ≤ a+e+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      obtain ⟨h1,h2,h3⟩ := hf i
      refine ⟨?_, ?_, dvd_mul_right _ _, (Nat.Coprime.coprime_dvd_left hc ht).mul_left h3⟩
      · have ha := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 1000*q)).mp h1
        simpa only [mul_assoc, mul_comm, mul_left_comm] using ha
      · have ha : 1000*(q*f i) ≤ 666*m+1000*(q*(3*(a+e+1)+4)) := by
          calc
            _ = 1000*q*f i := by ring
            _ ≤ 1000*q*(l+(3*(a+e+1)+4)) := Nat.mul_le_mul_left _ (by omega)
            _ = l*(1000*q)+1000*(q*(3*(a+e+1)+4)) := by ring
            _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
        rw [mul_assoc 23] at big
        omega
    have bound := sparse_card hm (J.image F) (by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      exact hF (H ht))
    rw [Finset.card_image_iff.mpr (hinj.mono H), hcard] at bound
    omega

/-- Distinct demanded outputs have distinct immediate predecessors. -/
theorem from_priority (bulk : H3) (shape : H4) {i p m c q u v : ℕ}
    (hi : 2 ≤ i) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : c < p) (hh : a i = m*p) (hy : a (i+1) = c*p)
    (hb : ¬ (a i).Coprime 6) (hsize : 700000 ≤ m*p)
    (hq : q.Prime) (hd : q ∣ (a i).divisors.card)
    (hm : m = 2^u*3^v) (hdc : q ∣ c) (htc : c.Coprime 6) (hl : 710*m ≤ 1000*c) :
    m ≤ 23*q*(3*(u+v+1)+4) := by
  classical
  let D : Set ℕ := {t : ℕ | 666*m < 1000*t ∧ t<c ∧ q ∣ t ∧ t.Coprime 6}
  have hall : ∀ t ∈ D, ∃ j w : ℕ, 2 ≤ j ∧ a (j+1)=t*p ∧ a j=w*p ∧
      665*m < 1000*w ∧ 999*w ≤ 1000*m ∧ ∃ x z : ℕ, w=2^x*3^z := by
    intro t ht
    obtain ⟨h1,h2,h3,h4⟩ := ht
    obtain ⟨j,w,hj,_,hout,hin,_,hlo,hhi,x,z,eq,_⟩ :=
      back bulk shape hi hp hp5 hc hh hy hb hsize hq.one_lt hd h1 h2 h3 h4
    exact ⟨j,w,hj,hout,hin,by omega,hhi,x,z,eq⟩
  choose! J F hF using hall
  apply width_bound hm hq hdc htc hl F
  · intro t ht s hs eq
    obtain ⟨hj,hout,hin,_⟩ := hF t ht
    obtain ⟨hk,hout',hin',_⟩ := hF s hs
    have haj : a (J t)=a (J s) := by rw [hin,hin',eq]
    have js : J t = J s := by
      rcases lt_trichotomy (J t) (J s) with h|h|h
      · exact False.elim (earlier_ne (by omega) h haj)
      · exact h
      · exact False.elim (earlier_ne (by omega) h haj.symm)
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [← hout,← hout',js]
  · exact fun t ht => (hF t ht).2.2.2

/- The trial pairs (m,t) are simply witnesses. The kernel checks both
coverage of the possible ranges and the resulting restrictions on w. -/
set_option maxHeartbeats 3000000 in
private theorem small_check :
    (List.range 15).all (fun a => (List.range 15).all fun e =>
      [5,7,11,13].all fun q : ℕ =>
        let m := 2^a * 3^e
        if a+e<15 ∧ m ≤ 23*q*(3*(a+e+1)+4) ∧ (q ∣ a+1 ∨ q ∣ e+1) then
          let l := (710*m+999)/1000
          (List.range' l (720*m/1000+1-l)).all fun c =>
            if q ∣ c ∧ Nat.Coprime c 6 then
              ([(432,335),(512,355),(576,385),(1024,715),(1296,865),(1296,905),(1458,973),
        (1536,1075),(2592,1835),(2592,1855),(2916,2051),(3072,2167),(3888,2755),
        (3888,2785),(5184,3661),(5184,3689),(5184,3703),(9216,6523),(9216,6589),
        (12288,8671),(12288,8749),(12288,8801)] : List (ℕ × ℕ)).any fun b =>
                decide (m=b.1 ∧ 666*m < 1000*b.2 ∧ b.2<c ∧ q ∣ b.2 ∧ Nat.Coprime b.2 6)
            else true
        else true) = true := by
  decide +kernel

private theorem large_gap (s : ℕ) (hs : 15 ≤ s) :
    23*(s+1)*(3*(s+1)+4) < 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; nlinarith

theorem get_trial {a e m q c : ℕ} (hm : m = 2^a*3^e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ (a+1)*(e+1)) (hc : q ∣ c)
    (ht : Nat.Coprime c 6) (hl : 710*m ≤ 1000*c) (hu : 1000*c ≤ 720*m)
    (bound : m ≤ 23*q*(3*(a+e+1)+4)) :
    ∃ t : ℕ, 666*m < 1000*t ∧ t<c ∧ q ∣ t ∧ t.Coprime 6 ∧
      (m,t) ∈ ([(432,335),(512,355),(576,385),(1024,715),(1296,865),(1296,905),(1458,973),
        (1536,1075),(2592,1835),(2592,1855),(2916,2051),(3072,2167),(3888,2755),
        (3888,2785),(5184,3661),(5184,3689),(5184,3703),(9216,6523),(9216,6589),
        (12288,8671),(12288,8749),(12288,8801)] : List (ℕ × ℕ)) := by
  have hd' := hq.dvd_mul.mp hd
  have hmax : q ≤ a+e+1 := by
    rcases hd' with h | h
    · have := Nat.le_of_dvd (Nat.succ_pos a) h
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos e) h
      omega
  have small : a+e < 15 := by
    by_contra! large
    apply (not_lt_of_ge bound)
    calc
      _ ≤ 23*(a+e+1)*(3*(a+e+1)+4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax)
      _ < 2^(a+e) := large_gap _ large
      _ ≤ m := by rw [hm,pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) e)
  have qlist : q ∈ [5,7,11,13] := by
    have hq15 : q ≤ 15 := by omega
    interval_cases q <;> first | decide | exact False.elim (by revert hq; decide)
  subst m
  have ha := List.all_eq_true.mp small_check a (List.mem_range.mpr (by omega))
  have he := List.all_eq_true.mp ha e (List.mem_range.mpr (by omega))
  have chk := List.all_eq_true.mp he q qlist
  dsimp only at chk
  rw [if_pos ⟨small,bound,hd'⟩] at chk
  have hh := List.all_eq_true.mp chk c (List.mem_range'.mpr (by
    refine ⟨c - ((710*(2^a*3^e)+999)/1000), ?_, ?_⟩ <;> omega))
  rw [if_pos ⟨hc,ht⟩] at hh
  obtain ⟨⟨v,t⟩,mem,hb⟩ := List.any_eq_true.mp hh
  obtain ⟨eq,h1,h2,h3,h4⟩ := of_decide_eq_true hb
  change 2^a*3^e=v at eq
  subst v
  exact ⟨t,h1,h2,h3,h4,mem⟩

set_option maxHeartbeats 3000000 in
private theorem trial_check :
    ([(432,335),(512,355),(576,385),(1024,715),(1296,865),(1296,905),(1458,973),
        (1536,1075),(2592,1835),(2592,1855),(2916,2051),(3072,2167),(3888,2755),
        (3888,2785),(5184,3661),(5184,3689),(5184,3703),(9216,6523),(9216,6589),
        (12288,8671),(12288,8749),(12288,8801)] : List (ℕ × ℕ)).all (fun b =>
      let m := b.1
      let t := b.2
      decide (m ≤ 12288) && ((List.range 15).all (fun i => (List.range 10).all fun k =>
        let w := 2^i*3^k
        decide (w ≠ m → 999*t ≤ 1000*w → 999*w ≤ 1000*m →
          1 < t.gcd ((i+1)*(k+1)) →
          (w=432 ∧ (t=355 ∨ t=385)) ∨ (w=512 ∧ t=385) ∨ (w=1296 ∧ t=1075))))) = true := by
  decide +kernel

theorem trial_cases {m t w : ℕ}
    (h : (m,t) ∈ ([(432,335),(512,355),(576,385),(1024,715),(1296,865),(1296,905),(1458,973),
        (1536,1075),(2592,1835),(2592,1855),(2916,2051),(3072,2167),(3888,2755),
        (3888,2785),(5184,3661),(5184,3689),(5184,3703),(9216,6523),(9216,6589),
        (12288,8671),(12288,8749),(12288,8801)] : List (ℕ × ℕ)))
    (hne : w ≠ m) (hl : 999*t ≤ 1000*w) (hu : 999*w ≤ 1000*m)
    (hw : ∃ x z : ℕ, w = 2^x*3^z ∧ 1 < t.gcd ((x+1)*(z+1))) :
    (w=432 ∧ (t=355 ∨ t=385)) ∨ (w=512 ∧ t=385) ∨ (w=1296 ∧ t=1075) := by
  obtain ⟨i,k,rfl,hg⟩ := hw
  have check := List.all_eq_true.mp trial_check (m,t) h
  dsimp only at check
  rw [Bool.and_eq_true] at check
  obtain ⟨cap,ch⟩ := check
  have hm : m ≤ 12288 := of_decide_eq_true cap
  have hi : i<15 := by
    by_contra! hh
    have hh2 : 32768 ≤ 2^i*3^k := calc
      32768 = 2^15 := by decide
      _ ≤ 2^i := Nat.pow_le_pow_right (by decide) hh
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hk : k<10 := by
    by_contra! hh
    have hh2 : 59049 ≤ 2^i*3^k := calc
      59049 = 3^10 := by decide
      _ ≤ 3^k := Nat.pow_le_pow_right (by decide) hh
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have h1 := List.all_eq_true.mp ch i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  exact of_decide_eq_true h2 hne hl hu hg

/- In the exceptional rows an earlier demand forces a further one. -/
private theorem exclude432 (bulk : H3) (shape : H4) {i p c : ℕ}
    (hi : 2 ≤ i) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : c < p) (hh : a i = 432*p) (hy : a (i+1) = c*p)
    (hsize : 700000 ≤ 432*p) (hlt : 335 < c) : False := by
  have hd : 5 ∣ (a i).divisors.card := by
    rw [hh,show 432=2^4*3^3 by decide,count_for_shape hp hp5]
    decide
  have hb : ¬ (a i).Coprime 6 := by
    rw [hh,show 432=2^4*3^3 by decide]
    exact not_thin (q:=5) (by decide) (by decide)
  obtain ⟨j,w,hj,_,hout,hin,hne,hl,hu,hw⟩ :=
    back bulk shape hi hp hp5 hc hh hy hb hsize (by decide : 1<5) hd
      (by decide : 666*432 < 1000*335) hlt (by decide) (by decide)
  have cases' := trial_cases (by decide) hne hl hu hw
  omega

private theorem exclude1296 (bulk : H3) (shape : H4) {i p c : ℕ}
    (hi : 2 ≤ i) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : c < p) (hh : a i = 1296*p) (hy : a (i+1) = c*p)
    (hsize : 700000 ≤ 1296*p) (hlt : 865 < c) : False := by
  have hd : 5 ∣ (a i).divisors.card := by
    rw [hh,show 1296=2^4*3^4 by decide,count_for_shape hp hp5]
    decide
  have hb : ¬ (a i).Coprime 6 := by
    rw [hh,show 1296=2^4*3^4 by decide]
    exact not_thin (q:=5) (by decide) (by decide)
  obtain ⟨j,w,hj,_,hout,hin,hne,hl,hu,hw⟩ :=
    back bulk shape hi hp hp5 hc hh hy hb hsize (by decide : 1<5) hd
      (by decide : 666*1296 < 1000*865) hlt (by decide) (by decide)
  have cases' := trial_cases (by decide) hne hl hu hw
  omega

private theorem exclude512 (bulk : H3) (shape : H4) {i p c : ℕ}
    (hi : 2 ≤ i) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : c < p) (hh : a i = 512*p) (hy : a (i+1) = c*p)
    (hsize : 900000 ≤ 512*p) (hlt : 355 < c) : False := by
  have hd : 5 ∣ (a i).divisors.card := by
    rw [hh,show 512=2^9*3^0 by decide,count_for_shape hp hp5]
    decide
  have hb : ¬ (a i).Coprime 6 := by
    rw [hh,show 512=2^9*3^0 by decide]
    exact not_thin (q:=5) (by decide) (by decide)
  obtain ⟨j,w,hj,_,hout,hin,hne,hl,hu,hw⟩ :=
    back bulk shape hi hp hp5 hc hh hy hb (by omega) (by decide : 1<5) hd
      (by decide : 666*512 < 1000*355) hlt (by decide) (by decide)
  have cases' := trial_cases (by decide) hne hl hu hw
  have he : w = 432 := by omega
  subst w
  exact exclude432 bulk shape hj hp hp5 (by omega) hin hout (by omega) (by decide)

theorem no_trial (bulk : H3) (shape : H4) {i p m c q t : ℕ}
    (hi : 2 ≤ i) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : c < p) (hh : a i = m*p) (hy : a (i+1) = c*p)
    (hb : ¬ (a i).Coprime 6) (hsize : 1360000 ≤ m*p)
    (hq : 1 < q) (hd : q ∣ (a i).divisors.card)
    (ht : 666*m < 1000*t) (hlt : t < c) (hdv : q ∣ t) (hcop : t.Coprime 6)
    (hmem : (m,t) ∈ ([(432,335),(512,355),(576,385),(1024,715),(1296,865),(1296,905),(1458,973),
        (1536,1075),(2592,1835),(2592,1855),(2916,2051),(3072,2167),(3888,2755),
        (3888,2785),(5184,3661),(5184,3689),(5184,3703),(9216,6523),(9216,6589),
        (12288,8671),(12288,8749),(12288,8801)] : List (ℕ × ℕ))) : False := by
  obtain ⟨j,w,hj,_,hout,hin,hne,hl,hu,hw⟩ :=
    back bulk shape hi hp hp5 hc hh hy hb (by omega) hq hd ht hlt hdv hcop
  have hmin : 900000 ≤ w*p := by
    have h1 : 666*(m*p) < 1000*(t*p) := by
      simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right ht hp.pos
    have h2 : 999*(t*p) ≤ 1000*(w*p) := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right p hl
    omega
  rcases trial_cases hmem hne hl hu hw with ⟨rfl,h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exclude432 bulk shape hj hp hp5 (by omega) hin hout (by omega) (by omega)
  · exact exclude512 bulk shape hj hp hp5 (by omega) hin hout hmin (by decide)
  · exact exclude1296 bulk shape hj hp hp5 (by omega) hin hout (by omega) (by decide)

theorem after_cutoff (growth : H2) (bulk : H3) (shape : H4)
    {n : ℕ} (hn : 1000000 < n) (fixed : a n = n) : False := by
  obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
  have hi : 2 ≤ i := by omega
  obtain ⟨low,j,hj,upper⟩ := growth (i+1) hn
  have tall : 400000 ≤ a j := by omega
  have thin : (a (i+1)).Coprime 6 := by
    by_contra h
    have := bulk (i+1) j (by omega) (by omega) tall h
    omega
  have front : ∀ k ≤ i+1, 665*a k ≤ 1000*a (i+1) := by
    intro k hk
    have := low k hk
    omega
  obtain ⟨p,u,v,q,c,hp,hp5,hy2,hh,hy,hq,hq5,hd,hdc⟩ :=
    shaped shape hi (by omega) thin front
  let m := 2^u*3^v
  change a i=m*p at hh
  have hcp : c < p := by
    rw [hy,sq] at hy2
    exact Nat.lt_of_mul_lt_mul_right hy2
  have htc : c.Coprime 6 :=
    Nat.Coprime.coprime_dvd_left (by rw [hy];exact dvd_mul_right _ _) thin
  have hb : ¬ (a i).Coprime 6 := by rw [hh]; exact not_thin hq5 hd
  have close := bulk i j (by omega) hj tall hb
  have hsize : 1360000 ≤ m*p := by omega
  have hl : 710*m ≤ 1000*c := by
    have h := low i (by omega)
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [mul_assoc 710 m p,mul_assoc 1000 c p]
    omega
  have hu : 1000*c ≤ 720*m := by
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [mul_assoc 1000 c p,mul_assoc 720 m p]
    omega
  have hd' : q ∣ (a i).divisors.card := by
    rw [hh,show m=2^u*3^v from rfl,count_for_shape hp hp5]
    exact dvd_mul_of_dvd_left hd _
  have bound := from_priority bulk shape hi hp hp5 hcp hh hy hb (by omega) hq hd'
    (show m=2^u*3^v from rfl) hdc htc hl
  obtain ⟨t,ht,hlt,hdv,hcop,hmem⟩ := get_trial (show m=2^u*3^v from rfl)
    hq hq5 hd hdc htc hl hu bound
  exact no_trial bulk shape hi hp hp5 hcp hh hy hb hsize hq.one_lt hd' ht hlt hdv hcop hmem

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a356431_R1.H2 := by
  intro finite growth bulk shape
  unfold OMA.R_oeis_a356431_R1.H2
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn,ha⟩
    by_cases small : n ≤ 2
    · omega
    by_cases test : n ≤ 1000000
    · exact False.elim (finite n (by omega) test ha)
    exact False.elim (after_cutoff growth bulk shape (by omega) ha)
  · rintro (rfl | rfl)
    · exact ⟨le_rfl,at_one⟩
    · exact ⟨by decide,at_two⟩

end OMA.R_oeis_a356431_R1_H2_R1

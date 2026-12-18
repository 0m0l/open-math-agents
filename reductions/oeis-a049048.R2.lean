import OMAStatements.S_oeis_a049048

-- Credit: @i-qedaudit
/-!
# Wilson reflection and common divisors of factorials minus one

Reflect each prime table across its midpoint. A composite collision exists
exactly when a reflected prime pair has a nontrivial common factor after
dividing its first factorial difference and its intervening product difference
by the prime. The finite certificate excludes every least prime through 1021.
For fixed positive gaps the number of pairs has a polynomial root bound.
For two successive gaps of length at least three, a nonzero integer resultant
is divisible by every modulus supporting the triple. This also gives a uniform
bound of two hits per fixed-width interval for sufficiently large composite moduli.
Six explicit integer identities give the uniform bound of two hits in nine
consecutive indices starting at 2 or later, for every composite modulus.

Source: https://oeis.org/A049048.
The pending reduction by @YizhiJiao (PR 170952) splits square and semiprime
moduli and certifies least primes through 251.
-/
namespace OMA.R_oeis_a049048_R2
open Polynomial

/-- Wilson reflection on every prime table. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ i : ℕ, i < p →
    (i.factorial : ZMod p)*((p-1-i).factorial : ZMod p)=(-1)^(i+1)

/-- A primitive gcd condition on the positions found from a single half-table. -/
def H2 : Prop := ∀ p i j : ℕ, p.Prime → 1021 < p → 2 ≤ i → i < j → j < p →
    let label (n : ℕ) : Prop := (((min n (p-1-n)).factorial:ℕ):ZMod p) =
      (if n ≤ p-1-n then 1 else (-1)^(p-1-n+1))
    label i → label j →
      ((i.factorial-1)/p).Coprime (((i+1).ascFactorial (j-i)-1)/p)

theorem hit_cast {c n : ℕ} (hc : 1 < c) :
    n.factorial%c=1 ↔ (n.factorial : ZMod c)=1 := by
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc,Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff n.factorial 1 c).symm

theorem hit_below {p c n : ℕ} (hp : p.Prime) (d : p ∣ c) (hc : 1 < c)
    (h : n.factorial%c=1) : n < p := by
  by_contra! le
  have md : n.factorial ≡ 1 [MOD p] := Nat.ModEq.of_dvd d
    (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hc] using h)
  have div := Nat.dvd_factorial hp.pos le
  exact hp.not_dvd_one ((md.dvd_iff (dvd_refl p)).mp div)

theorem transfer {p c n : ℕ} (hp : p.Prime) (d : p ∣ c) (hc : 1 < c)
    (h : n.factorial%c=1) : n.factorial%p=1 := by
  have md : n.factorial ≡ 1 [MOD p] := Nat.ModEq.of_dvd d
    (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hc] using h)
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using md

/-- Wilson's theorem reflects factorial residues across the midpoint. -/
theorem reflection {p i : ℕ} (hp : p.Prime) (hi : i < p) :
    (i.factorial : ZMod p)*((p-1-i).factorial : ZMod p)=(-1)^(i+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction i with
  | zero => simp [ZMod.wilsons_lemma]
  | succ i ih =>
    have smaller : i < p := by omega
    have prev := ih smaller
    have pred : p-1-i=(p-1-(i+1))+1 := by omega
    have sum := congrArg (fun x : ℕ => (x : ZMod p)) (show (p-1-i)+(i+1)=p by omega)
    push_cast only [Nat.cast_add] at sum
    have nsum : (((p-1-i:ℕ):ZMod p)) = -((i+1:ℕ):ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      simpa using sum
    have fac : (((p-1-i).factorial:ℕ):ZMod p) =
        -((i+1:ℕ):ZMod p)*((p-1-(i+1)).factorial : ZMod p) := by
      conv_lhs => rw [pred,Nat.factorial_succ,Nat.cast_mul,← pred,nsum]
    rw [fac] at prev
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    linear_combination -prev

/-- Labels from the lower half of a single prime modulus determine all
its factorial hits. The label of an upper-half index may be minus one. -/
theorem half_test {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (ref : ∀ i : ℕ, i < p → (i.factorial : ZMod p)*((p-1-i).factorial : ZMod p)=(-1)^(i+1)) :
    n.factorial%p=1 ↔
      (((min n (p-1-n)).factorial : ℕ) : ZMod p) =
        (if n ≤ p-1-n then 1 else (-1)^(p-1-n+1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [hit_cast hp.one_lt]
  by_cases low : n ≤ p-1-n
  · simp only [min_eq_left low,if_pos low]
  · simp only [min_eq_right (by omega : p-1-n ≤ n),if_neg low]
    let i := p-1-n
    have hi : i < p := by dsimp [i]; omega
    have eq := ref i hi
    rw [show p-1-i=n by dsimp [i]; omega] at eq
    constructor
    · intro h
      simpa [h,i] using eq
    · intro h
      change (i.factorial:ZMod p)=(-1)^(i+1) at h
      rw [h] at eq
      exact (mul_left_cancel₀ (pow_ne_zero (i+1) (by norm_num : (-1:ZMod p)≠0))) (by simpa using eq)

/-- In the modular scan, the residue and the recorded indices are exact at every step. -/
theorem recorded_indices (p n : ℕ) :
    let hitsTo (p n : ℕ) : ℕ × List ℕ :=
      Nat.rec (1%p,[]) (fun i s =>
        let k := i+1
        let r := (s.1*k)%p
        (r, if 2 ≤ k ∧ r=1 then k::s.2 else s.2)) n
    (hitsTo p n).1=n.factorial%p ∧
        ∀ j, j ∈ (hitsTo p n).2 ↔ 2 ≤ j ∧ j ≤ n ∧ j.factorial%p=1 := by
  let hitsTo (p n : ℕ) : ℕ × List ℕ :=
    Nat.rec (1%p,[]) (fun i s =>
      let k := i+1
      let r := (s.1*k)%p
      (r, if 2 ≤ k ∧ r=1 then k::s.2 else s.2)) n
  change (hitsTo p n).1=n.factorial%p ∧
    ∀ j, j ∈ (hitsTo p n).2 ↔ 2 ≤ j ∧ j ≤ n ∧ j.factorial%p=1
  induction n with
  | zero => simp [hitsTo]; omega
  | succ n ih =>
    have next : ((hitsTo p n).1*(n+1))%p=(n+1).factorial%p := by
      rw [ih.1,Nat.mod_mul_mod,Nat.factorial_succ,Nat.mul_comm]
    change ((hitsTo p n).1*(n+1))%p=_ ∧ _
    refine ⟨next,?_⟩
    intro j
    change j ∈ (if 2 ≤ n+1 ∧ ((hitsTo p n).1*(n+1))%p=1 then (n+1)::(hitsTo p n).2 else (hitsTo p n).2) ↔ _
    rw [next]
    split
    · rename_i h
      rw [List.mem_cons,ih.2]
      constructor
      · rintro (rfl|t)
        · exact ⟨h.1,le_rfl,h.2⟩
        · exact ⟨t.1,by omega,t.2.2⟩
      · intro t
        by_cases e : j=n+1
        · exact Or.inl e
        · exact Or.inr ⟨t.1,by omega,t.2.2⟩
    · rename_i h
      rw [ih.2]
      constructor
      · rintro ⟨lo,up,val⟩
        exact ⟨lo,by omega,val⟩
      · rintro ⟨lo,up,val⟩
        have ne : j≠n+1 := by rintro rfl; exact h ⟨lo,val⟩
        exact ⟨lo,by omega,val⟩

/- Each row checks 32 moduli with a running factorial residue. Only pairs of
hits require exact factorials for their gcd. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem consecutive_rows :
    let hitsTo (p n : ℕ) : ℕ × List ℕ :=
      Nat.rec (1%p,[]) (fun i s =>
        let k := i+1
        let r := (s.1*k)%p
        (r, if 2 ≤ k ∧ r=1 then k::s.2 else s.2)) n
    let hits (p : ℕ) := (hitsTo p (p-1)).2
    let checked (p : ℕ) : Bool :=
      if p.Prime then
        let h := hits p
        h.all fun i => h.all fun j => decide (i < j → Nat.gcd (i.factorial-1) (j.factorial-1) = p)
      else true
    ∀ u v : Fin 32, checked (u.val*32+v.val)=true := by
  dsimp only
  intro u
  fin_cases u <;> decide +kernel

theorem pair_gcd {p i j : ℕ} (hp : p.Prime) (small : p ≤ 1021)
    (hi : 2 ≤ i) (lt : i < j) (jp : j < p) (a : i.factorial%p=1) (b : j.factorial%p=1) :
    Nat.gcd (i.factorial-1) (j.factorial-1) = p := by
  let hitsTo (p n : ℕ) : ℕ × List ℕ :=
    Nat.rec (1%p,[]) (fun i s =>
      let k := i+1
      let r := (s.1*k)%p
      (r, if 2 ≤ k ∧ r=1 then k::s.2 else s.2)) n
  let hits (p : ℕ) := (hitsTo p (p-1)).2
  let checked (p : ℕ) : Bool :=
    if p.Prime then
      let h := hits p
      h.all fun i => h.all fun j => decide (i < j → Nat.gcd (i.factorial-1) (j.factorial-1) = p)
    else true
  have certified : ∀ u v : Fin 32, checked (u.val*32+v.val)=true := consecutive_rows
  have h := certified ⟨p/32,by omega⟩ ⟨p%32,by omega⟩
  change checked (p/32*32+p%32)=true at h
  rw [show p/32*32+p%32=p by omega] at h
  simp only [checked,if_pos hp,List.all_eq_true] at h
  have mi : i ∈ hits p := (recorded_indices p (p-1)).2 i |>.mpr ⟨hi,by omega,a⟩
  have mj : j ∈ hits p := (recorded_indices p (p-1)).2 j |>.mpr ⟨by omega,by omega,b⟩
  exact of_decide_eq_true (h i mi j mj) lt

theorem reflection_step : H1 := fun _ hp _ hi => reflection hp hi

theorem residue_div {m x : ℕ} (hm : 1 < m) (hx : 0 < x) :
    x%m=1 ↔ m ∣ x-1 := by
  have h := Nat.modEq_iff_dvd' (n:=m) (a:=1) (b:=x) hx
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hm,eq_comm (a:=1)] using h

theorem interval_div {c i j : ℕ} (hc : 1 < c) (ij : i < j) (hi : i.factorial%c=1)
    (hj : j.factorial%c=1) : c ∣ (i+1).ascFactorial (j-i)-1 := by
  have eq := congrArg (fun x : ℕ => (x:ZMod c)) (Nat.factorial_mul_ascFactorial i (j-i))
  rw [Nat.add_sub_of_le ij.le,Nat.cast_mul,(hit_cast hc).mp hi,(hit_cast hc).mp hj,one_mul] at eq
  apply (residue_div hc (Nat.ascFactorial_pos _ _)).mp
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc,Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff _ 1 c).mp (by simpa only [Nat.cast_one] using eq)

/-- A composite modulus with least prime factor at most 1021 is completely settled. -/
theorem small_factor {c i j p : ℕ} (hp : p.Prime) (small : p ≤ 1021) (pc : p ∣ c)
    (ltc : p < c) (hc : 1 < c) (hi : 2 ≤ i) (ij : i < j) (a : i.factorial%c=1)
    (b : j.factorial%c=1) : False := by
  have eq := pair_gcd hp small hi ij (hit_below hp pc hc b)
    (transfer hp pc hc a) (transfer hp pc hc b)
  have d := Nat.dvd_gcd ((residue_div hc (Nat.factorial_pos _)).mp a)
    ((residue_div hc (Nat.factorial_pos _)).mp b)
  rw [eq] at d
  exact (Nat.not_le_of_gt ltc) (Nat.le_of_dvd hp.pos d)

theorem ordered {c i j : ℕ} (refl : H1) (primitive : H2) (hc : 1 < c) (comp : ¬ c.Prime)
    (hi : 2 ≤ i) (ij : i < j) (a : i.factorial%c=1) (b : j.factorial%c=1) : False := by
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pc : p ∣ c := Nat.minFac_dvd _
  have lt : p < c := (Nat.not_prime_iff_minFac_lt (by omega)).mp comp
  by_cases small : p ≤ 1021
  · exact small_factor hp small pc lt hc hi ij a b
  have jb := hit_below hp pc hc b
  have ha := (half_test hp (by omega : i < p) (refl p hp)).mp (transfer hp pc hc a)
  have hb := (half_test hp jb (refl p hp)).mp (transfer hp pc hc b)
  have cop := primitive p i j hp (by omega) hi ij jb ha hb
  have da := (residue_div hc (Nat.factorial_pos _)).mp a
  have db := interval_div hc ij a b
  let k := c/p
  have split : p*k=c := Nat.mul_div_cancel' pc
  have d1 := (Nat.dvd_div_iff_mul_dvd (pc.trans da)).mpr (show p*k ∣ i.factorial-1 by rwa [split])
  have d2 := (Nat.dvd_div_iff_mul_dvd (pc.trans db)).mpr
    (show p*k ∣ (i+1).ascFactorial (j-i)-1 by rwa [split])
  have dk := Nat.dvd_gcd d1 d2
  rw [cop.gcd_eq_one,Nat.dvd_one] at dk
  rw [dk,mul_one] at split
  omega

/-- Conversely, any nonprimitive pair produces a composite counterexample. -/
theorem primitive_of_uniqueness (unique : type_of% @OMA.S_oeis_a049048.main) : H2 := by
  intro p i j hp _ hi ij jp label ai aj
  have a := (half_test hp (by omega : i < p) (reflection_step p hp)).mpr ai
  have b := (half_test hp jp (reflection_step p hp)).mpr aj
  have fdiv := (residue_div hp.one_lt (Nat.factorial_pos i)).mp a
  have bdiv := interval_div hp.one_lt ij a b
  let F := (i.factorial-1)/p
  let B := ((i+1).ascFactorial (j-i)-1)/p
  change F.Coprime B
  by_contra bad
  change F.gcd B ≠ 1 at bad
  let q := (F.gcd B).minFac
  have qp : q.Prime := Nat.minFac_prime bad
  have qd : q ∣ F.gcd B := Nat.minFac_dvd _
  have qF := qd.trans (Nat.gcd_dvd_left _ _)
  have qB := qd.trans (Nat.gcd_dvd_right _ _)
  let c := p*q
  have hc : 1 < c := by dsimp [c]; nlinarith [hp.two_le,qp.two_le]
  have comp : ¬c.Prime := Nat.not_prime_mul hp.ne_one qp.ne_one
  have cF : c ∣ i.factorial-1 := (Nat.dvd_div_iff_mul_dvd fdiv).mp qF
  have cB : c ∣ (i+1).ascFactorial (j-i)-1 := (Nat.dvd_div_iff_mul_dvd bdiv).mp qB
  have ci := (residue_div hc (Nat.factorial_pos i)).mpr cF
  have cb := (residue_div hc (Nat.ascFactorial_pos _ _)).mpr cB
  have mi : i.factorial ≡ 1 [MOD c] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc] using ci
  have mb : (i+1).ascFactorial (j-i) ≡ 1 [MOD c] := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc] using cb
  have mj := mi.mul mb
  rw [Nat.factorial_mul_ascFactorial,Nat.add_sub_of_le ij.le,one_mul] at mj
  have cj : j.factorial%c=1 := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc] using mj
  exact ij.ne (unique c hc comp i j hi (by omega) ci cj)

theorem gap_minimum {i j c : ℕ} (hc : 1 < c) (composite : ¬c.Prime)
    (hi : 2 ≤ i) (ij : i < j) (a : i.factorial%c=1) (b : j.factorial%c=1) : i+3 ≤ j := by
  have jp := hit_below (Nat.minFac_prime (by omega : c≠1)) (Nat.minFac_dvd c) hc b
  have square := Nat.minFac_sq_le_self (by omega : 0 < c) composite
  have bound : j*j < c := (Nat.mul_self_lt_mul_self jp).trans_le (by simpa [pow_two] using square)
  have D := interval_div hc ij a b
  by_contra! short
  obtain one|two : j=i+1 ∨ j=i+2 := by omega
  · subst j
    simp [Nat.ascFactorial_succ] at D
    have le := Nat.le_of_dvd (by omega : 0 < i) D
    nlinarith
  · subst j
    have d' : c ∣ (i+2)*(i+1)-1 := by simpa [Nat.ascFactorial_succ,Nat.add_assoc] using D
    have mult : 1 < (i+2)*(i+1) := by nlinarith
    have le := Nat.le_of_dvd (by omega : 0 < (i+2)*(i+1)-1) d'
    have upper : (i+2)*(i+1)-1 ≤ (i+2)*(i+2) :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
    omega

/- Quantitative restrictions on the set of indices satisfying the factorial congruence. -/
set_option maxHeartbeats 5000000 in
theorem factorial_geometry :
    (∀ p c d : ℕ, p.Prime → p ∣ c → 1 < c → 0 < d →
      ((Finset.range p).filter fun i => i.factorial%c=1 ∧ (i+d).factorial%c=1).card ≤ d) ∧
    (∀ c N D : ℕ, 1 < c →
      (D+1)*((Finset.range N).filter fun i => i.factorial%c=1).card ≤
        N+D+(D+1)*(∑ r ∈ Finset.range D, (r+1))) ∧
    (∀ c t : ℕ, 1 < c → 0 < t →
      ((Finset.range (t^3)).filter fun i => i.factorial%c=1).card ≤ 2*t^2) ∧
    (∀ d e : ℕ, 3 ≤ d → 3 ≤ e →
      let P (a l : ℕ) : Polynomial ℤ :=
        (∏ t ∈ Finset.range l, (X + C ((a+t+1:ℕ):ℤ)))-1
      let r := Polynomial.resultant (P 0 d) (P d e) d e
      r≠0 ∧ ∀ c i : ℕ, 1 < c → i.factorial%c=1 → (i+d).factorial%c=1 →
        (i+d+e).factorial%c=1 → (c:ℤ) ∣ r) ∧
    (∀ H : ℕ, ∃ M : ℕ, ∀ c i j k : ℕ, M < c → 1 < c → ¬c.Prime →
      2 ≤ i → i < j → j < k → k ≤ i+H → i.factorial%c=1 → j.factorial%c=1 → k.factorial%c=1 → False) ∧
    (∀ c i d e : ℕ, 1 < c → 3 ≤ d → 3 ≤ e → d+e ≤ 8 → i.factorial%c=1 →
      (i+d).factorial%c=1 → (i+d+e).factorial%c=1 →
      c ∣ 1041 ∨ c ∣ 1259641 ∨ c ∣ 730273 ∨ c ∣ 32752 ∨ c ∣ 15968593 ∨ c ∣ 172145119) := by
  classical

  /- Moving factorial products, minus the desired value one. -/
  let block (R : Type) [CommRing R] (a d : ℕ) : Polynomial R :=
    (∏ t ∈ Finset.range d, (X + C ((a+t+1 : ℕ) : R))) - 1

  have degree_block (R : Type) [CommRing R] [Nontrivial R] (a d : ℕ) (hd : 0 < d) :
      (block R a d).natDegree=d := by
    have deg : (∏ t ∈ Finset.range d, (X+C ((a+t+1 : ℕ) : R))).natDegree=d := by
      rw [Polynomial.natDegree_prod_of_monic]
      · simp only [Polynomial.natDegree_X_add_C]
        simp
      · exact fun _ _ => Polynomial.monic_X_add_C _
    unfold block
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,deg]
    rw [Polynomial.natDegree_one,deg]
    exact hd

  have eval_block {R : Type} [CommRing R] (a d i : ℕ) :
      (block R a d).eval (i : R) = (((i+a+1).ascFactorial d : ℕ) : R)-1 := by
    simp only [block,Polynomial.eval_sub,Polynomial.eval_prod,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    push_cast
    ring

  have map_block {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a d : ℕ) :
      (block R a d).map f=block S a d := by
    unfold block
    rw [Polynomial.map_sub,Polynomial.map_one]
    congr 1
    change (Polynomial.mapRingHom f) (∏ t ∈ Finset.range d, (X+C ((a+t+1:ℕ):R))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro t _
    change (X+C ((a+t+1:ℕ):R)).map f = _
    rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_natCast]

  have hit_interval {c a d i : ℕ} (hc : 1 < c)
      (h1 : (i+a).factorial%c=1) (h2 : (i+a+d).factorial%c=1) :
      (block (ZMod c) a d).eval (i:ZMod c)=0 := by
    rw [eval_block,sub_eq_zero]
    have eq := congrArg (fun x : ℕ => (x : ZMod c)) (Nat.factorial_mul_ascFactorial (i+a) d)
    push_cast only [Nat.cast_mul] at eq
    rw [(hit_cast hc).mp h1,(hit_cast hc).mp h2,one_mul] at eq
    exact eq

  /- At most d starting positions modulo p can support a pair of factorial
  hits with a prescribed positive gap d. -/
  have gap_count {p c d : ℕ} (hp : p.Prime) (pc : p ∣ c) (hc : 1 < c) (hd : 0 < d) :
      ((Finset.range p).filter fun i => i.factorial%c=1 ∧ (i+d).factorial%c=1).card ≤ d := by
    classical
    let _ : Fact p.Prime := ⟨hp⟩
    let S := (Finset.range p).filter fun i => i.factorial%c=1 ∧ (i+d).factorial%c=1
    let P := block (ZMod p) 0 d
    have deg : P.natDegree=d := degree_block _ _ _ hd
    have ne : P≠0 := fun zero => by rw [zero,Polynomial.natDegree_zero] at deg; omega
    let f (i : ℕ) := (i : ZMod p)
    have inj : Set.InjOn f (S : Set ℕ) := by
      intro i hi j hj eq
      have ei := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have ej := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact ((ZMod.natCast_eq_natCast_iff i j p).mp eq).eq_of_lt_of_lt ei ej
    have subset : S.image f ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l,r⟩ := (Finset.mem_filter.mp hi).2
      apply Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr ?_)
      exact hit_interval (a:=0) hp.one_lt (by simpa using transfer hp pc hc l)
        (by simpa using transfer hp pc hc r)
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card subset
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = d := deg

  /- Uniform bound for the number of hits before N, valid for every modulus.
  A short forward gap of length d occurs at most d times. The remaining
  starting points support pairwise disjoint translates of {0,...,D}. -/
  have interval_count (c N D : ℕ) (hc : 1 < c) :
      (D+1)*((Finset.range N).filter (fun i => i.factorial%c=1)).card ≤
        N+D+(D+1)*(∑ r ∈ Finset.range D, (r+1)) := by
    classical
    let p := c.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have pc : p∣c := Nat.minFac_dvd _
    let S := (Finset.range N).filter (fun i => i.factorial%c=1)
    let pairs (r : ℕ) := S.filter fun i => i+(r+1)∈S
    let short := (Finset.range D).biUnion pairs
    let long := S \ short
    have sub : short ⊆ S := by
      intro i hi
      obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hr).1
    have count_short : short.card ≤ ∑ r ∈ Finset.range D, (r+1) := by
      apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro r _
      apply (Finset.card_le_card (t := (Finset.range p).filter fun i =>
        i.factorial%c=1 ∧ (i+(r+1)).factorial%c=1) ?_).trans (gap_count hp pc hc (Nat.succ_pos r))
      intro i hi
      obtain ⟨inS,next⟩ := Finset.mem_filter.mp hi
      have a := (Finset.mem_filter.mp inS).2
      have b := (Finset.mem_filter.mp next).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hit_below hp pc hc a),a,b⟩
    have separated {i j : ℕ} (il : i ∈ long) (js : j ∈ S) (lt : i < j) : D < j-i := by
      by_contra! close
      apply (Finset.mem_sdiff.mp il).2
      apply Finset.mem_biUnion.mpr
      refine ⟨j-i-1,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp il).1,?_⟩⟩
      simpa only [show i+(j-i-1+1)=j by omega] using js
    let T := long ×ˢ (Finset.range (D+1))
    let f (a : ℕ × ℕ) := a.1+a.2
    have maps : Set.MapsTo f (T : Set (ℕ × ℕ)) (Finset.range (N+D) : Set ℕ) := by
      intro a hm
      obtain ⟨hi,hr⟩ := Finset.mem_product.mp hm
      have ib := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      have rb := Finset.mem_range.mp hr
      apply Finset.mem_range.mpr
      dsimp [f]; omega
    have inj : Set.InjOn f (T : Set (ℕ × ℕ)) := by
      rintro ⟨i,r⟩ ha ⟨j,s⟩ hb eq
      obtain ⟨il,hr⟩ := Finset.mem_product.mp ha
      obtain ⟨jl,hs⟩ := Finset.mem_product.mp hb
      have ir := Finset.mem_range.mp hr
      have js := Finset.mem_range.mp hs
      change i+r=j+s at eq
      have same : i=j := by
        rcases lt_trichotomy i j with h | h | h
        · have gap := separated il (Finset.mem_sdiff.mp jl).1 h
          omega
        · exact h
        · have gap := separated jl (Finset.mem_sdiff.mp il).1 h
          omega
      exact Prod.ext same (by omega)
    have count_long : (D+1)*long.card ≤ N+D := by
      simpa [T,Nat.mul_comm] using Finset.card_le_card_of_injOn f maps inj
    have combine := Finset.card_sdiff_add_card_eq_card sub
    change long.card+short.card=S.card at combine
    change (D+1)*S.card ≤ _
    rw [← combine,Nat.mul_add]
    exact Nat.add_le_add count_long (Nat.mul_le_mul_left _ count_short)

  /- At most 2 t² of the first t³ indices can have the prescribed factorial
  congruence, independently of the modulus. -/
  have cube_count (c t : ℕ) (hc : 1 < c) (ht : 0 < t) :
      ((Finset.range (t^3)).filter fun i => i.factorial%c=1).card ≤ 2*t^2 := by
    have h := interval_count c (t^3) t hc
    have sum_bound : (∑ r ∈ Finset.range t, (r+1)) ≤ t*t := by
      calc
        _ ≤ ∑ _r ∈ Finset.range t, t := Finset.sum_le_sum (fun r hr => Finset.mem_range.mp hr)
        _ = _ := by simp
    have simple := h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (t+1) sum_bound) _)
    apply Nat.le_of_mul_le_mul_left (show (t+1)*_ ≤ (t+1)*(2*t^2) from ?_) (by omega)
    nlinarith [Nat.le_mul_self t]

  have half_product {d : ℕ} (hd : 3 ≤ d) :
      1 < ∏ t ∈ Finset.range d, ((t:ℝ)+1/2) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    induction k with
    | zero => norm_num [Finset.prod_range_succ]
    | succ k ih =>
      rw [show 3+(k+1)=3+k+1 by omega, Finset.prod_range_succ]
      have le : 1 ≤ ((3+k:ℕ):ℝ)+1/2 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
      specialize ih (by omega)
      exact ih.trans_le (le_mul_of_one_le_right (le_of_lt (lt_trans zero_lt_one ih)) le)

  have separated {d e : ℕ} (hd : 3 ≤ d) (he : 3 ≤ e) (z : ℂ) :
      (block ℂ 0 d).eval z ≠ 0 ∨ (block ℂ d e).eval z ≠ 0 := by
    have norm_one_of_root (a l : ℕ) (h : (block ℂ a l).eval z=0) :
        (∏ t ∈ Finset.range l, ‖z+((a+t+1:ℕ):ℂ)‖)=1 := by
      simp only [block,Polynomial.eval_sub,Polynomial.eval_prod,Polynomial.eval_add,
        Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,sub_eq_zero] at h
      simpa only [norm_prod,norm_one] using congrArg norm h
    by_cases left : z.re ≤ -(d:ℝ)-1/2
    · left
      intro h
      have comp : (∏ t ∈ Finset.range d, (((d-1-t:ℕ):ℝ)+1/2)) ≤
          ∏ t ∈ Finset.range d, ‖z+((0+t+1:ℕ):ℂ)‖ := by
        apply Finset.prod_le_prod (by intros; positivity)
        intro t ht
        have ht' := Finset.mem_range.mp ht
        have castdiff : ((d-1-t:ℕ):ℝ)=(d:ℝ)-1-t := by
          rw [Nat.cast_sub (by omega : t ≤ d-1),Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
        have hnorm := Complex.abs_re_le_norm (z+((0+t+1:ℕ):ℂ))
        rw [Complex.add_re, Complex.natCast_re] at hnorm
        push_cast at hnorm
        rw [castdiff]
        exact (by linarith : (d:ℝ)-1-t+1/2 ≤ -(z.re+(0+(t:ℝ)+1))).trans
          ((neg_le_abs _).trans (by simpa using hnorm))
      rw [Finset.prod_range_reflect (fun t => (t:ℝ)+1/2) d,norm_one_of_root _ _ h] at comp
      exact (not_lt_of_ge comp) (half_product hd)
    · right
      intro h
      have comp : (∏ t ∈ Finset.range e, ((t:ℝ)+1/2)) ≤
          ∏ t ∈ Finset.range e, ‖z+((d+t+1:ℕ):ℂ)‖ := by
        apply Finset.prod_le_prod (by intros; positivity)
        intro t _
        have hnorm := Complex.abs_re_le_norm (z+((d+t+1:ℕ):ℂ))
        rw [Complex.add_re, Complex.natCast_re] at hnorm
        push_cast at hnorm
        push_cast
        exact (by linarith : (t:ℝ)+1/2 ≤ z.re+((d:ℝ)+t+1)).trans ((le_abs_self _).trans hnorm)
      rw [norm_one_of_root _ _ h] at comp
      exact (not_lt_of_ge comp) (half_product he)

  /- Fixing both gaps leaves only finitely many possible moduli for a triple. -/
  have triple_obstruction {d e : ℕ} (hd : 3 ≤ d) (he : 3 ≤ e) :
      let r := Polynomial.resultant (block ℤ 0 d) (block ℤ d e) d e
      r≠0 ∧ ∀ c i : ℕ, 1 < c → i.factorial%c=1 → (i+d).factorial%c=1 →
        (i+d+e).factorial%c=1 → (c:ℤ) ∣ r := by
    dsimp only
    have dp : 0 < d := by omega
    have ep : 0 < e := by omega
    constructor
    · have cop : IsCoprime (block ℂ 0 d) (block ℂ d e) := by
        apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
        intro z
        simpa only [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id] using separated hd he z
      have nz := Polynomial.resultant_ne_zero _ _ cop
      rw [degree_block _ _ _ dp, degree_block _ _ _ ep] at nz
      have eq := Polynomial.resultant_map_map (block ℤ 0 d) (block ℤ d e) d e (Int.castRingHom ℂ)
      rw [map_block,map_block] at eq
      intro zero
      exact nz (by simpa [zero] using eq)
    · intro c i hc h0 h1 h2
      let _ : Fact (1 < c) := ⟨hc⟩
      obtain ⟨A,B,_,_,eq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
        (block (ZMod c) 0 d) (block (ZMod c) d e) (degree_block _ _ _ dp).le
        (degree_block _ _ _ ep).le (Or.inl dp.ne')
      have eq' := congrArg (fun P : Polynomial (ZMod c) => P.eval (i:ZMod c)) eq
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at eq'
      have r1 := hit_interval (i:=i) (a:=0) (d:=d) hc (by simpa using h0) (by simpa using h1)
      have r2 := hit_interval (i:=i) (a:=d) (d:=e) hc h1 h2
      rw [r1,r2,zero_mul,zero_mul,add_zero] at eq'
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have cm := Polynomial.resultant_map_map (block ℤ 0 d) (block ℤ d e) d e (Int.castRingHom (ZMod c))
      rw [map_block,map_block] at cm
      exact cm.symm.trans eq'.symm

  /- Every fixed-length interval contains at most two hits for all sufficiently
  large composite moduli, with a threshold independent of the starting index. -/
  have eventual_two (H : ℕ) : ∃ M : ℕ, ∀ c i j k : ℕ, M < c → 1 < c → ¬c.Prime →
      2 ≤ i → i < j → j < k → k ≤ i+H → i.factorial%c=1 → j.factorial%c=1 → k.factorial%c=1 → False := by
    classical
    let F (u : ℕ × ℕ) := (Polynomial.resultant (block ℤ 0 u.1) (block ℤ u.1 u.2) u.1 u.2).natAbs
    let S := Finset.range (H+1) ×ˢ Finset.range (H+1)
    refine ⟨S.sup F,?_⟩
    intro c i j k lc hc comp hi ij jk close a b v
    let d := j-i
    let e := k-j
    have jd : i+d=j := by dsimp [d]; omega
    have ke : i+d+e=k := by dsimp [d,e]; omega
    have d3 : 3 ≤ d := by have := gap_minimum hc comp hi ij a b; dsimp [d]; omega
    have e3 : 3 ≤ e := by have := gap_minimum hc comp (by omega) jk b v; dsimp [e]; omega
    obtain ⟨nonzero,D⟩ := triple_obstruction d3 e3
    have dvd := D c i hc a (jd ▸ b) (ke ▸ v)
    have dvd' : c ∣ F (d,e) := by simpa [F] using Int.natAbs_dvd_natAbs.mpr dvd
    have pos : 0 < F (d,e) := Int.natAbs_pos.mpr nonzero
    have mem : (d,e) ∈ S := by
      simp only [S,Finset.mem_product,Finset.mem_range]
      dsimp [d,e]
      omega
    exact (not_le_of_gt lc) ((Nat.le_of_dvd pos dvd').trans (Finset.le_sup (f:=F) mem))

  have eight_divisors {c i d e : ℕ} (hc : 1 < c) (hd : 3 ≤ d) (he : 3 ≤ e) (width : d+e ≤ 8)
      (h0 : i.factorial%c=1) (h1 : (i+d).factorial%c=1) (h2 : (i+d+e).factorial%c=1) :
      c ∣ 1041 ∨ c ∣ 1259641 ∨ c ∣ 730273 ∨ c ∣ 32752 ∨ c ∣ 15968593 ∨ c ∣ 172145119 := by
    let x : ZMod c := i
    have root (a l : ℕ) (u : (i+a).factorial%c=1) (v : (i+a+l).factorial%c=1) :
        (∏ t ∈ Finset.range l, (x+((a+t+1:ℕ):ZMod c)))-1=0 := by
      simpa only [block,Polynomial.eval_sub,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,
        Polynomial.eval_C,Polynomial.eval_one,x] using hit_interval hc u v
    have A := root 0 d (by simpa using h0) (by simpa using h1)
    have B := root d e h1 h2
    have B33 (hd : d=3) (he : e=3) : c ∣ 1041 := by
      subst d e
      norm_num [Finset.prod_range_succ] at A B
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination ((-1672)+(-561)*x+(-48)*x^2) * A + ((79)+(129)*x+(48)*x^2) * B
    have B34 (hd : d=3) (he : e=4) : c ∣ 1259641 := by
      subst d e
      norm_num [Finset.prod_range_succ] at A B
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination ((-3425241)+(-1622162)*x+(-258727)*x^2+(-13801)*x^3) * A + ((21914)+(37911)*x+(13801)*x^2) * B
    have B43 (hd : d=4) (he : e=3) : c ∣ 730273 := by
      subst d e
      norm_num [Finset.prod_range_succ] at A B
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination ((696998)+(204459)*x+(15145)*x^2) * A + ((-73209)+(-151766)*x+(-83299)*x^2+(-15145)*x^3) * B
    have B44 (hd : d=4) (he : e=4) : c ∣ 32752 := by
      subst d e
      norm_num [Finset.prod_range_succ] at A B
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination ((55225)+(23093)*x+(3225)*x^2+(150)*x^3) * A + ((-737)+(-1493)*x+(-825)*x^2+(-150)*x^3) * B
    have B35 (hd : d=3) (he : e=5) : c ∣ 15968593 := by
      subst d e
      norm_num [Finset.prod_range_succ] at A B
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination ((-71873637)+(-42587460)*x+(-9528846)*x^2+(-948869)*x^3+(-35372)*x^4) * A + ((55862)+(99941)*x+(35372)*x^2) * B
    have B53 (hd : d=5) (he : e=3) : c ∣ 172145119 := by
      subst d e
      norm_num [Finset.prod_range_succ] at A B
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination ((-41910859)+(-10757797)*x+(-695164)*x^2) * A + ((15401604)+(31388415)*x+(22549737)*x^2+(6586813)*x^3+(695164)*x^4) * B
    have cases : (d=3 ∧ e=3) ∨ (d=3 ∧ e=4) ∨ (d=4 ∧ e=3) ∨ (d=4 ∧ e=4) ∨
        (d=3 ∧ e=5) ∨ (d=5 ∧ e=3) := by omega
    rcases cases with h|h|h|h|h|h
    · exact Or.inl (B33 h.1 h.2)
    · exact Or.inr (Or.inl (B34 h.1 h.2))
    · exact Or.inr (Or.inr (Or.inl (B43 h.1 h.2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (B44 h.1 h.2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (B35 h.1 h.2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (B53 h.1 h.2)))))

  exact ⟨fun _ _ _ hp pc hc hd => gap_count hp pc hc hd, interval_count, cube_count,
    fun _ _ hd he => triple_obstruction hd he, eventual_two, fun _ _ _ _ hc hd he hw => eight_divisors hc hd he hw⟩

/- No nine consecutive indices from 2 onward can contain three factorials
congruent to one modulo a composite number. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 14000 in
theorem at_most_two_in_nine {c i j k : ℕ} (hc : 1 < c) (comp : ¬c.Prime)
    (hi : 2 ≤ i) (ij : i < j) (jk : j < k) (width : k ≤ i+8)
    (a : i.factorial%c=1) (b : j.factorial%c=1) (v : k.factorial%c=1) : False := by
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pc : p ∣ c := Nat.minFac_dvd _
  have lt : p < c := (Nat.not_prime_iff_minFac_lt (by omega)).mp comp
  by_cases small : p ≤ 1021
  · exact small_factor hp small pc lt hc hi ij a b
  have d3 := gap_minimum hc comp hi ij a b
  have e3 := gap_minimum hc comp (by omega) jk b v
  have jd : i+(j-i)=j := by omega
  have ke : i+(j-i)+(k-j)=k := by omega
  have divs := (factorial_geometry.2.2.2.2.2 c i (j-i) (k-j)) hc (by omega) (by omega) (by omega) a
    (by simpa only [jd] using b) (by simpa only [ke] using v)
  have sub : c ≤ 172145119 := by
    rcases divs with h|h|h|h|h|h <;> have hh := Nat.le_of_dvd (by decide) h <;> omega
  have square : p*p ≤ c := by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) comp
  have limit : p < 13122 := by
    by_contra! big
    have low := Nat.mul_self_le_mul_self big
    omega
  have single (q : ℕ) (hq : q.Prime) : p ∣ q ↔ p=q := Nat.dvd_prime_two_le hq hp.two_le
  have which : p=2707 ∨ p=3299 := by
    rcases divs with h|h|h|h|h|h
    · have h' := pc.trans h
      rw [show 1041=3*347 by decide] at h'
      simp only [hp.dvd_mul,single 3 (by norm_num),single 347 (by norm_num)] at h'
      omega
    · have h' := pc.trans h
      rw [show 1259641=23*54767 by decide] at h'
      simp only [hp.dvd_mul,single 23 (by norm_num),single 54767 (by norm_num)] at h'
      omega
    · have h' := pc.trans h
      rw [show 730273=23*31751 by decide] at h'
      simp only [hp.dvd_mul,single 23 (by norm_num),single 31751 (by norm_num)] at h'
      omega
    · have h' := pc.trans h
      rw [show 32752=2*2*2*2*23*89 by decide] at h'
      simp only [hp.dvd_mul,single 2 (by norm_num),single 23 (by norm_num),single 89 (by norm_num)] at h'
      omega
    · have h' := pc.trans h
      rw [show 15968593=17*347*2707 by decide] at h'
      simp only [hp.dvd_mul,single 17 (by norm_num),single 347 (by norm_num),single 2707 (by norm_num)] at h'
      omega
    · have h' := pc.trans h
      rw [show 172145119=3299*52181 by decide] at h'
      simp only [hp.dvd_mul,single 3299 (by norm_num),single 52181 (by norm_num)] at h'
      omega
  let hitsTo (p n : ℕ) : ℕ × List ℕ :=
    Nat.rec (1%p,[]) (fun i s =>
      let k := i+1
      let r := (s.1*k)%p
      (r, if 2 ≤ k ∧ r=1 then k::s.2 else s.2)) n
  let hits (p : ℕ) := (hitsTo p (p-1)).2
  have lists : hits 2707=[2705,2286,1353] ∧ hits 3299=[3297,1649] := by
    decide +kernel
  have jb := hit_below hp pc hc b
  have ia : i ∈ hits p := (recorded_indices p (p-1)).2 i |>.mpr
    ⟨hi,by omega,transfer hp pc hc a⟩
  have ja : j ∈ hits p := (recorded_indices p (p-1)).2 j |>.mpr
    ⟨by omega,by omega,transfer hp pc hc b⟩
  rcases which with h|h
  · rw [h,lists.1] at ia ja
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ia ja
    omega
  · rw [h,lists.2] at ia ja
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ia ja
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a049048.main := by
  intro refl primitive c hc comp i j hi hj a b
  by_contra ne
  obtain ij|ji := lt_or_gt_of_ne ne
  · exact ordered refl primitive hc comp hi ij a b
  · exact ordered refl primitive hc comp hj ji b a

end OMA.R_oeis_a049048_R2

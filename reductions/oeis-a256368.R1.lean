import OMAStatements.S_oeis_a256368

/-!
# First appearances of shared prime factors in the Yellowstone permutation

For Yellowstone, each new term must have a common prime factor with the term
two places back, and be coprime to the immediately preceding term. The OEIS
conjecture says the least prime factors of the distance-two gcds contain
every prime and first introduce them in increasing order.

Every prime occurs arbitrarily late in the gcd sequence, in pairs two
indices apart. Any occurrence of a pure prime power yields a pair of such
witnesses. For p>3 the first gcd appearance is exactly two OEIS positions
before the prime p itself occurs in Yellowstone. In particular the remaining
gcd ordering conjecture is equivalent to ordering the prime terms themselves.

Write F for the first zero-based index of any multiple of p, and T for the
index of p itself. First multiples have strictly increasing indices with p,
and T is at least F+2 for p>3. Write the first multiple as p*r. If the
prime is delayed beyond F+2, that later position instead contains a number
smaller than p divisible by two distinct primes r and l, where l divides
the term immediately BEFORE the first multiple of p. In particular whenever
r times the least prime factor of the preceding term is at least p, the
prime occurs exactly two steps after its first multiple. The only remaining
cases involve consecutive primes whose first-opportunity windows overlap;
the reduction separates prompt and delayed arrival of the larger prime.

The file formally proves the Yellowstone permutation theorem on the registered
sequence using the argument of Applegate, Havermann, Selcoe, Shevelev, Sloane
and Zumkeller, Journal of Integer Sequences 18 (2015), Article 15.6.7,
https://cs.uwaterloo.ca/journals/JIS/VOL18/Sloane/sloane9.html. The dynamic
prime-birth argument also adapts our earlier A256224 R2 (credit to
@perturbedmuffin for the related variant's list-invariant approach).
OEIS: https://oeis.org/A256368. Registered statement by @max-otc.
-/

namespace YellowstoneFactors
open OMA.S_oeis_a256368

private noncomputable def v : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => OMA.S_oeis_a256368.next (yList k)

private def rule (x y m : ℕ) : Prop := 1 < Nat.gcd x m ∧ y.Coprime m
private def unused (n m : ℕ) : Prop := ∀ i<n, v i≠m

theorem history (k : ℕ) : yList k=(List.range (k+3)).map v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [yList,show (k+1)+3=(k+3)+1 by omega,List.range_succ,List.map_append,←ih]
    rfl

theorem shape (k : ℕ) : ∃ l, yList k=l++[v (k+1),v (k+2)] := by
  induction k with
  | zero => exact ⟨[1],rfl⟩
  | succ k ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l++[v (k+1)],by
      change yList k ++ [v (k+3)]=(l++[v (k+1)])++[v (k+2),v (k+3)]
      rw [hl]; simp⟩

theorem earlier (k m : ℕ) : m∉yList k ↔ unused (k+3) m := by
  simp [history,unused]

theorem original (i : ℕ) : Y (i+1)=v i := by
  unfold Y
  rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
  simp

private theorem candidate_form (k m : ℕ) :
    (0 < m ∧ m∉yList k ∧ Nat.gcd ((yList k).getLastD 0) m=1 ∧
      1<Nat.gcd ((yList k).dropLast.getLastD 0) m) ↔
      0 < m ∧ unused (k+3) m ∧ rule (v (k+1)) (v (k+2)) m := by
  rw [earlier]
  obtain ⟨l,hl⟩ := shape k
  rw [hl]
  have e : l++[v (k+1),v (k+2)]=(l++[v (k+1)])++[v (k+2)] := by simp
  rw [e]
  simp [rule,Nat.Coprime,and_comm]

theorem greedy_with_input (k : ℕ) (hx : 1 < v (k+1)) (xy : (v (k+1)).Coprime (v (k+2))) :
    (0 < v (k+3) ∧ unused (k+3) (v (k+3)) ∧ rule (v (k+1)) (v (k+2)) (v (k+3))) ∧
    ∀ m, 0 < m → unused (k+3) m → rule (v (k+1)) (v (k+2)) m → v (k+3) ≤ m := by
  let S := {m : ℕ | 0 < m ∧ m∉yList k ∧ Nat.gcd ((yList k).getLastD 0) m=1 ∧
      1<Nat.gcd ((yList k).dropLast.getLastD 0) m}
  let E := (yList k).sum+1
  let x := v (k+1)
  have xp : 0<x := by dsimp [x]; omega
  have big : E<x^E := Nat.lt_pow_self hx
  have nn : x^E∉yList k := by
    intro mem; have bound := List.le_sum_of_mem mem; have Eeq : E=(yList k).sum+1 := rfl; omega
  have dx : x ∣ x^E := dvd_pow_self _ (by dsimp [E]; omega)
  have ex : S.Nonempty := ⟨x^E,(candidate_form k _).2
    ⟨pow_pos xp _,(earlier k _).1 nn,by change 1<Nat.gcd x (x^E); rwa [Nat.gcd_eq_left dx],xy.symm.pow_right _⟩⟩
  have val : v (k+3)=sInf S := rfl
  exact ⟨val ▸ (candidate_form k _).1 (Nat.sInf_mem ex),
    fun m pos un r => val ▸ Nat.sInf_le ((candidate_form k m).2 ⟨pos,un,r⟩)⟩

theorem invariant (k : ℕ) : 1<v (k+1) ∧ 1<v (k+2) ∧ (v (k+1)).Coprime (v (k+2)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨pos,un,rule⟩ := (greedy_with_input k ih.1 ih.2.2).1
    have ne := un 0 (by omega)
    change 1≠v (k+3) at ne
    exact ⟨ih.2.1,show 1 < v (k+3) by omega,rule.2⟩

theorem greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
    ∀ m,rule (v (k+1)) (v (k+2)) m → unused (k+3) m → 0 < m → v (k+3) ≤ m := by
  have h := greedy_with_input k (invariant k).1 (invariant k).2.2
  exact ⟨⟨h.1.2.2,h.1.2.1⟩,fun m r u pos => h.2 m pos u r⟩

theorem positive (i : ℕ) : 0<v i := by cases i with
  | zero => decide
  | succ i => exact Nat.zero_lt_of_lt (invariant i).1

theorem adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by cases i with
  | zero => decide
  | succ i => exact (invariant i).2.2

theorem v_inj : Function.Injective v := by
  have diff {i j : ℕ} (lt : i<j) : v i≠v j := by
    rcases j with _|j; · omega
    rcases j with _|j; · interval_cases i; decide
    rcases j with _|j; · interval_cases i <;> decide
    exact (greedy j).1.2 i lt
  intro i j h
  rcases lt_trichotomy i j with x|x|x
  · exact (diff x h).elim
  · exact x
  · exact (diff x h.symm).elim

theorem large (B : ℕ) : ∃ K, ∀ n ≥ K, B < v n :=
  Filter.eventually_atTop.1 (v_inj.nat_tendsto_atTop.eventually_gt_atTop B)

end YellowstoneFactors

namespace YellowstoneFactors
open OMA.S_oeis_a256368

theorem multiple_rule {r x y z : ℕ} (hr : r.Prime) (hd : r ∣ x)
    (xy : x.Coprime y) (_zx : z.Coprime x) (zy : z.Coprime y) : rule x y (z*r) := by
  refine ⟨?_,zy.symm.mul_right ((xy.coprime_dvd_left hd).symm)⟩
  rw [Nat.gcd_comm,Nat.gcd_mul_of_coprime_of_dvd _zx hd]
  exact hr.one_lt

theorem common (k : ℕ) : ∃ r : ℕ,r.Prime ∧ r ∣ v (k+1) ∧ r ∣ v (k+3) :=
  Nat.Prime.not_coprime_iff_dvd.mp (Nat.ne_of_gt (greedy k).1.1.1)

theorem large_prime_divisor (B : ℕ) : ∃ p ≥ B,p.Prime ∧ ∃ i,p ∣ v i := by
  by_contra! h
  obtain ⟨q,hq,primeq⟩:=Nat.exists_infinite_primes B
  have never (i) := h q hq primeq i
  obtain ⟨k,hk⟩:=large (q*q)
  obtain ⟨r,hr,rx,rz⟩:=common k
  have lt : r<q := by by_contra! hn; exact h r (by omega) hr _ rx
  have elig:=multiple_rule hr rx (adjacent (k+1)) (primeq.coprime_iff_not_dvd.mpr (never _))
    (primeq.coprime_iff_not_dvd.mpr (never _))
  have b:=(greedy k).2 _ elig (fun i _ eq => never i (eq ▸ dvd_mul_right q r)) (Nat.mul_pos primeq.pos hr.pos)
  have b' := Nat.mul_le_mul_left q lt.le
  have z:=hk (k+3) (by omega)
  omega

theorem first_birth {q k : ℕ} (hq : q.Prime) (first : ∀ i < k+3,¬q ∣ v i) (born : q ∣ v (k+3)) :
    ∃ r,r.Prime ∧ r ∣ v (k+1) ∧ v (k+3)=q*r := by
  obtain ⟨r,hr,rx,rz⟩:=common k
  have qx := first (k+1) (by omega)
  have qy := first (k+2) (by omega)
  have b := (greedy k).2 _ (multiple_rule hr rx (adjacent (k+1))
    (hq.coprime_iff_not_dvd.mpr qx) (hq.coprime_iff_not_dvd.mpr qy))
    (fun i hi eq => first i hi (eq ▸ dvd_mul_right q r)) (Nat.mul_pos hq.pos hr.pos)
  have co : q.Coprime r := hq.coprime_iff_not_dvd.mpr (fun d => qx (d.trans rx))
  exact ⟨r,hr,rx,le_antisymm b (Nat.le_of_dvd (positive (k+3)) (co.mul_dvd_of_dvd_of_dvd born rz))⟩

theorem recurs {p : ℕ} (hp : p.Prime) (u : ℕ) : ∃ n ≥ u,p ∣ v n := by
  classical
  by_contra! late
  let M:=(Finset.range (u+3)).sup v
  let d:=p^(M+1)
  have big : M<d := by dsimp [d];exact Nat.lt_trans (by omega : M<M+1) (Nat.lt_pow_self hp.one_lt)
  have pd : p ∣ d := dvd_pow_self _ (by omega : M+1≠0)
  obtain ⟨q,hq,primeq,hit⟩:=large_prime_divisor (d+1)
  let j:=Nat.find hit
  have hj : q ∣ v j:=Nat.find_spec hit
  have earlierq : ∀ i < j,¬q ∣ v i:=fun i hi => Nat.find_min hit hi
  have range : u+3 ≤ j := by
    by_contra! lo
    have b : v j ≤ M := Finset.le_sup (Finset.mem_range.mpr lo)
    have c:=Nat.le_of_dvd (positive j) hj
    omega
  obtain ⟨k,hk⟩ : ∃ k,j=k+3 := ⟨j-3,by omega⟩
  rw [hk] at hj earlierq range
  obtain ⟨r,hr,rx,eq⟩:=first_birth primeq earlierq hj
  have dc (i : ℕ) (hi : u ≤ i) : d.Coprime (v i) := (hp.coprime_iff_not_dvd.mpr (late i hi)).pow_left _
  have elig:=multiple_rule hr rx (adjacent (k+1)) (dc _ (by omega)) (dc _ (by omega))
  have un : unused (k+3) (d*r) := by
    intro i _ e
    by_cases lo : i<u
    · have b : v i ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
      have c:=Nat.le_mul_of_pos_right d hr.pos
      omega
    · exact late i (by omega) (e ▸ pd.trans (dvd_mul_right d r))
  have bound := (greedy k).2 _ elig un (Nat.mul_pos (pow_pos hp.pos _) hr.pos)
  rw [eq] at bound
  have c:=Nat.le_of_mul_le_mul_right bound hr.pos
  omega

theorem prime_power_hit {p : ℕ} (hp : p.Prime) (e : ℕ) : ∃ n,v n=p^e := by
  by_cases e0 : e=0
  · exact ⟨0,by simp [e0,v]⟩
  by_contra! missing
  obtain ⟨K,hK⟩:=large (p^e)
  obtain ⟨i,hi,hpdiv⟩:=recurs hp (K+1)
  obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
  have xy:=adjacent (k+1)
  have py := xy.coprime_dvd_left hpdiv
  have dd := Nat.dvd_gcd hpdiv (dvd_pow_self p e0)
  have nz : Nat.gcd (v (k+1)) (p^e) ≠ 1 := fun h => hp.not_dvd_one (h ▸ dd)
  have pp : 1 < Nat.gcd (v (k+1)) (p^e) := Nat.lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (positive _)) dd)
  have b:=(greedy k).2 (p^e) ⟨pp,py.symm.pow_right e⟩ (fun i _ => missing i) (pow_pos hp.pos e)
  exact (hK (k+3) (by omega)).not_ge b

theorem pure_late (p : ℕ) (hp : p.Prime) (K : ℕ) : ∃ n ≥ K,∃ e>0,v n=p^e := by
  let M:=(Finset.range K).sup v
  obtain ⟨i,hi⟩:=prime_power_hit hp (M+1)
  refine ⟨i,?_,M+1,by omega,hi⟩
  by_contra! lo
  have b : v i ≤ M:=Finset.le_sup (Finset.mem_range.mpr lo)
  have g:=Nat.lt_pow_self (n:=M+1) hp.one_lt
  omega


/-- The last step of Applegate et al.'s Yellowstone permutation theorem. -/
theorem all_hit {m : ℕ} (mp : 0 < m) : ∃ i, v i=m := by
  by_cases one : m=1
  · exact ⟨0,one.symm⟩
  by_contra! skip
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨K,largeK⟩ := large m
  obtain ⟨i,hi,di⟩ := recurs hp (K+1)
  have base : ¬ (v i).Coprime m := Nat.not_coprime_of_dvd_of_dvd hp.one_lt di div
  have persist (j : ℕ) (hj : i≤j) : ¬ (v j).Coprime m := by
    induction j,hj using Nat.le_induction with
    | base => exact base
    | succ j h ij =>
      intro nextCop
      obtain ⟨k,rfl⟩ : ∃ k,j=k+1 := ⟨j-1,by omega⟩
      have neq : Nat.gcd (v (k+1)) m≠1 := ij
      have pos : 0 < Nat.gcd (v (k+1)) m := Nat.gcd_pos_of_pos_right _ mp
      have small := (greedy k).2 m ⟨by omega,nextCop⟩ (fun j _ => skip j) mp
      exact (largeK (k+3) (by omega)).not_ge small
  let B := (Finset.range (i+1)).sup v
  obtain ⟨q,bq,hq⟩ := Nat.exists_infinite_primes (B+m+2)
  obtain ⟨j,eq⟩ := prime_power_hit hq 1
  rw [pow_one] at eq
  have late : i≤j := by
    by_contra! smaller
    have bound : v j ≤ B := Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega
  have bad := persist j late
  rw [eq] at bad
  exact bad (hq.coprime_iff_not_dvd.mpr (fun d => (by omega : ¬ q ≤ m) (Nat.le_of_dvd mp d)))

end YellowstoneFactors

namespace YellowstoneFactors
open OMA.S_oeis_a256368

private noncomputable def D (k : ℕ) := (Nat.gcd (v (k+1)) (v (k+3))).minFac

theorem indexed (k : ℕ) : c (k+2)=D k := by
  unfold c D
  rw [show k+2=(k+1)+1 by omega,original,show k+1+1+2=(k+3)+1 by omega,original]

theorem D_spec (k : ℕ) : (D k).Prime ∧ D k ∣ v (k+1) ∧ D k ∣ v (k+3) := by
  have d := Nat.minFac_dvd (Nat.gcd (v (k+1)) (v (k+3)))
  exact ⟨Nat.minFac_prime (greedy k).1.1.1.ne',d.trans (Nat.gcd_dvd_left _ _),d.trans (Nat.gcd_dvd_right _ _)⟩

theorem on_powers {k p e : ℕ} (hp : p.Prime)
    (h : v (k+1)=p^e ∨ v (k+3)=p^e) : D k=p := by
  obtain ⟨prime,l,r⟩ := D_spec k
  have d : D k∣p^e := h.elim (fun h => h ▸ l) (fun h => h ▸ r)
  exact (Nat.prime_dvd_prime_iff_eq prime hp).mp (prime.dvd_of_dvd_pow d)

theorem paired_recurrence (p : ℕ) (hp : p.Prime) (K : ℕ) :
    ∃ n ≥ K, 2 ≤ n ∧ c n=p ∧ c (n+2)=p := by
  obtain ⟨i,hi,e,_,pow⟩ := pure_late p hp (K+3)
  obtain ⟨k,rfl⟩ : ∃ k,i=k+3 := ⟨i-3,by omega⟩
  refine ⟨k+2,by omega,by omega,?_,?_⟩
  · rw [indexed]; exact on_powers hp (Or.inr pow)
  · rw [indexed]; exact on_powers hp (Or.inl pow)

private noncomputable def T (p : ℕ) (hp : p.Prime) := Nat.find (all_hit hp.pos)
theorem birth_exists {p : ℕ} (hp : p.Prime) : ∃ i, p ∣ v i := (recurs hp 0).imp (fun _ h => h.2)
private noncomputable def F (p : ℕ) (hp : p.Prime) := Nat.find (birth_exists hp)

theorem at_T {p : ℕ} (hp : p.Prime) : v (T p hp)=p := Nat.find_spec (all_hit hp.pos)
theorem at_F {p : ℕ} (hp : p.Prime) : p ∣ v (F p hp) := Nat.find_spec (birth_exists hp)
theorem before_F {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < F p hp) : ¬p ∣ v i := Nat.find_min (birth_exists hp) hi

theorem initial_time {p : ℕ} (hp : p.Prime) (high : 3 < p) : 3 ≤ F p hp := by
  by_contra! small
  have Fd := at_F hp
  have cases' : F p hp=0 ∨ F p hp=1 ∨ F p hp=2 := by omega
  rcases cases' with e|e|e <;> rw [e] at Fd <;> have b := Nat.le_of_dvd (positive _) Fd <;>
    change p ≤ _ at b <;> simp [v] at b <;> omega

theorem ordered_birth {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (high : 3 < q) (lt : p < q) :
    F p hp < F q hq := by
  by_contra! rev
  have big := initial_time hq high
  obtain ⟨k,hk⟩ : ∃ k,F q hq=k+3 := ⟨F q hq-3,by omega⟩
  have first (i : ℕ) (h : i < k+3) : ¬ q ∣ v i := before_F hq (by omega)
  have never (i : ℕ) (h : i < k+3) : ¬ p ∣ v i := before_F hp (by omega)
  obtain ⟨r,hr,rx,e⟩ := first_birth hq first (hk ▸ at_F hq)
  have elig := multiple_rule hr rx (adjacent (k+1)) (hp.coprime_iff_not_dvd.mpr (never _ (by omega)))
    (hp.coprime_iff_not_dvd.mpr (never _ (by omega)))
  have le := (greedy k).2 _ elig (fun i hi eq => never i hi (eq ▸ dvd_mul_right p r)) (Nat.mul_pos hp.pos hr.pos)
  rw [e] at le
  exact lt.not_ge (Nat.le_of_mul_le_mul_right le hr.pos)

theorem prime_seen {k p : ℕ} (hp : p.Prime) (div : p ∣ v (k+1)) (also : p ∣ v (k+3)) :
    T p hp ≤ k+3 := by
  by_contra! late
  have cop := ((adjacent (k+1)).coprime_dvd_left div).symm
  have eligible : rule (v (k+1)) (v (k+2)) p :=
    ⟨by rw [Nat.gcd_eq_right div];exact hp.one_lt,cop⟩
  have le := (greedy k).2 _ eligible (fun i hi eq => (by omega : ¬ T p hp ≤ i) (Nat.find_min' _ eq)) hp.pos
  exact (by omega : ¬ T p hp ≤ k+3) (Nat.find_min' _ (le_antisymm le (Nat.le_of_dvd (positive _) also)))

theorem time_gap {p : ℕ} (hp : p.Prime) (high : 3 < p) : F p hp+2 ≤ T p hp := by
  have e := at_T hp
  have first := at_F hp
  have lo := initial_time hp high
  have fp : F p hp ≤ T p hp := Nat.find_min' (birth_exists hp) (show p ∣ v (T p hp) by rw [e])
  obtain ⟨k,eq⟩ : ∃ k,T p hp=k+3 := ⟨T p hp-3,by omega⟩
  rw [eq] at e
  have d := D_spec k
  have same := on_powers (e:=1) hp (Or.inr (by simpa using e))
  have div : p ∣ v (k+1) := same ▸ d.2.1
  have Fbound : F p hp ≤ k+1 := Nat.find_min' _ div
  omega

theorem first_gcd {p : ℕ} (hp : p.Prime) (high : 3 < p) :
    c (T p hp-1)=p ∧ ∀ n, 2≤n → c n=p → T p hp-1 ≤ n := by
  have gap := time_gap hp high
  have pos := initial_time hp high
  obtain ⟨k,eq⟩ : ∃ k,T p hp=k+3 := ⟨T p hp-3,by omega⟩
  constructor
  · rw [show T p hp-1=k+2 by omega,indexed]
    exact on_powers (e:=1) hp (Or.inr (by simpa [←eq] using (at_T hp)))
  · intro n nt val
    obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
    rw [indexed] at val
    have d := D_spec j
    have seen := prime_seen hp (val ▸ d.2.1) (val ▸ d.2.2)
    omega

end YellowstoneFactors

namespace YellowstoneFactors
open OMA.S_oeis_a256368

/-- A delayed first opportunity forces a smaller, previously blocked semiprime divisor. -/
theorem delayed_birth {p : ℕ} (hp : p.Prime) (high : 3 < p)
    (delay : F p hp+2 < T p hp) :
    ∃ k r l : ℕ, F p hp=k+3 ∧ r.Prime ∧ l.Prime ∧ r≠l ∧
      v (k+3)=p*r ∧ r ∣ v (k+1) ∧ l ∣ v (k+2) ∧
      r*l ∣ v (k+5) ∧ v (k+5) < p := by
  have lo := initial_time hp high
  obtain ⟨k,eq⟩ : ∃ k,F p hp=k+3 := ⟨F p hp-3,by omega⟩
  have first (i : ℕ) (h : i<k+3) : ¬p ∣ v i := before_F hp (by omega)
  obtain ⟨r,hr,rx,born⟩ := first_birth hp first (eq ▸ at_F hp)
  have divp : p ∣ v (k+3) := eq ▸ at_F hp
  have co := ((adjacent (k+3)).coprime_dvd_left divp).symm
  have admiss : rule (v (k+3)) (v (k+4)) p := ⟨by rw [Nat.gcd_eq_right divp];exact hp.one_lt,co⟩
  have unusedP (i : ℕ) (hi : i<k+5) (h : v i=p) : False := by
    have early : T p hp ≤ i := Nat.find_min' (all_hit hp.pos) h
    omega
  have bound := (greedy (k+2)).2 p admiss unusedP hp.pos
  change v (k+5) ≤ p at bound
  have small : v (k+5) < p := by
    apply lt_of_le_of_ne bound
    intro h; have early : T p hp ≤ k+5 := Nat.find_min' (all_hit hp.pos) h
    omega
  obtain ⟨q,hq,qu,qv⟩ := common (k+2)
  change q ∣ v (k+3) at qu
  change q ∣ v (k+5) at qv
  rw [born] at qu
  have neq : q≠p := by
    intro e; have := Nat.le_of_dvd (positive _) qv; omega
  have rq : q=r := (Nat.prime_dvd_prime_iff_eq hq hr).mp
    ((hq.dvd_mul.mp qu).resolve_left (fun d => neq ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)))
  subst q
  have blocked : ¬(v (k+2)).Coprime (v (k+5)) := by
    intro cop
    have gd := Nat.dvd_gcd rx qv
    have share := lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (positive _)) gd)
    have lower := (greedy k).2 _ ⟨share,cop⟩ (fun i hi e => (by omega : i≠k+5) (v_inj e)) (positive _)
    rw [born] at lower
    have := Nat.le_mul_of_pos_right p hr.pos
    omega
  obtain ⟨l,hl,ly,lu⟩ := Nat.Prime.not_coprime_iff_dvd.mp blocked
  have neq : r≠l := by
    intro e; exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt rx (e ▸ ly)) (adjacent (k+1))
  have cop := (Nat.coprime_primes hr hl).2 neq
  exact ⟨k,r,l,eq,hr,hl,neq,born,rx,ly,cop.mul_dvd_of_dvd_of_dvd qv lu,small⟩

theorem immediate_criterion {p : ℕ} (hp : p.Prime) (high : 3 < p)
    (threshold : p ≤ (v (F p hp)/p) * (v (F p hp-1)).minFac) :
    T p hp=F p hp+2 := by
  have gap := time_gap hp high
  by_contra! diff
  obtain ⟨k,r,l,idx,hr,hl,_,born,_,ly,prodD,small⟩ :=
    delayed_birth hp high (by omega)
  rw [idx,born,Nat.mul_div_cancel_left _ hp.pos,show k+3-1=k+2 by omega] at threshold
  have le := Nat.minFac_le_of_dvd hl.two_le ly
  have val := Nat.le_of_dvd (positive _) prodD
  have mult := Nat.mul_le_mul_left r le
  omega

end YellowstoneFactors

namespace YellowstoneFactors
open OMA.S_oeis_a256368

theorem first_two : c 2=2 ∧ c 3=3 := by
  constructor
  · exact (indexed 0).trans (on_powers (k:=0) (e:=1) Nat.prime_two (Or.inl (by decide)))
  · exact (indexed 1).trans (on_powers (k:=1) (e:=1) Nat.prime_three (Or.inl (by decide)))

theorem t_two : T 2 Nat.prime_two=1 := v_inj (at_T Nat.prime_two)
theorem t_three : T 3 Nat.prime_three=2 := v_inj (at_T Nat.prime_three)

private def Neighbors (p q : ℕ) : Prop := p<q ∧ ∀ r, r.Prime → p<r → r<q → False

theorem ordered_of_neighbors
    (adj : ∀ p q (hp : p.Prime) (hq : q.Prime), Neighbors p q → T p hp < T q hq) :
    ∀ p q (hp : p.Prime) (hq : q.Prime), p<q → T p hp < T q hq := by
  intro p q
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    intro hp hq lt
    let B := (Finset.range q).filter Nat.Prime
    have mem : p∈B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,hp⟩
    let r := B.max' ⟨p,mem⟩
    have pair := Finset.mem_filter.mp (Finset.max'_mem B ⟨p,mem⟩)
    have rlt : r < q := Finset.mem_range.mp pair.1
    have rp : r.Prime := pair.2
    have above : p ≤ r := Finset.le_max' B p mem
    have next' : Neighbors r q := by
      refine ⟨rlt,fun s hs l u => ?_⟩
      have inside : s ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u,hs⟩
      exact l.not_ge (Finset.le_max' B s inside)
    have e := adj r q rp hq next'
    rcases lt_or_eq_of_le above with h|h
    · exact (ih r rlt p hp rp h).trans e
    · have eq : T p hp=T r rp := by apply v_inj; rw [at_T hp,at_T rp,h]
      exact eq.trans_lt e

theorem catalog_of_order
    (order : ∀ p q (hp : p.Prime) (hq : q.Prime), p<q → T p hp < T q hq) :
    type_of% @OMA.S_oeis_a256368.main := by
  constructor
  · intro p hp
    obtain ⟨n,_,hn,e,_⟩ := paired_recurrence p hp 0
    exact ⟨n,hn,e⟩
  · intro p q n hp hq lt index eq
    have hp2 := hp.two_le
    by_cases small : q≤3
    · have eqQ : q=3 := by omega
      have eqP : p=2 := by omega
      have low : 2<n := by
        by_contra! h
        have n2 : n=2 := by omega
        rw [n2,first_two.1] at eq; omega
      exact ⟨2,by omega,low,first_two.1.trans eqP.symm⟩
    have qhi : 3 < q := by omega
    have qf := first_gcd hq qhi
    have qmin := qf.2 n index eq
    have bound := time_gap hq qhi
    have q3 := initial_time hq qhi
    by_cases smallP : p≤3
    · rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
      · exact ⟨2,by omega,by omega,first_two.1⟩
      · exact ⟨3,by omega,by omega,first_two.2⟩
    have p3 : 3 < p := by omega
    have pm := first_gcd hp p3
    have pg := time_gap hp p3
    have pi := initial_time hp p3
    have ord := order p q hp hq lt
    exact ⟨T p hp-1,by omega,by omega,pm.1⟩

theorem order_of_catalog (claim : type_of% @OMA.S_oeis_a256368.main)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : 3 < p) (lt : p<q) : T p hp < T q hq := by
  have q3 : 3 < q := by omega
  have qt := first_gcd hq q3
  have l := initial_time hq q3
  have l' := time_gap hq q3
  obtain ⟨m,m2,below,hit⟩ := claim.2 p q (T q hq-1) hp hq lt (by omega) qt.1
  have low := (first_gcd hp p3).2 m m2 hit
  omega

end YellowstoneFactors

namespace OMA.R_oeis_a256368_R1
open YellowstoneFactors OMA.S_oeis_a256368

/-- The first new prime arrives promptly after its first multiple; the previous prime is delayed. -/
def H1 : Prop := ∀ p q (hp : p.Prime) (hq : q.Prime), 3 < p → Neighbors p q →
    (v (F p hp)/p)*(v (F p hp-1)).minFac < p →
    F p hp+2 < T p hp → F q hq+2 ≤ T p hp → T q hq=F q hq+2 →
    T p hp < T q hq

/-- The only other crossing window is when both successive primes are delayed. -/
def H2 : Prop := ∀ p q (hp : p.Prime) (hq : q.Prime), 3 < p → Neighbors p q →
    (v (F p hp)/p)*(v (F p hp-1)).minFac < p →
    F p hp+2 < T p hp → F q hq+2 ≤ T p hp → F q hq+2 < T q hq →
    T p hp < T q hq

theorem necessary (h : type_of% @OMA.S_oeis_a256368.main) : H1 ∧ H2 := by
  constructor <;> intro p q hp hq hi pair _ _ _ _ <;> exact order_of_catalog h hp hq hi pair.1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256368.main := by
  intro one both
  apply catalog_of_order
  apply ordered_of_neighbors
  intro p q hp hq pair
  have pq := pair.1
  have p2 := hp.two_le
  by_cases qsmall : q≤3
  · have ep : p=2 := by omega
    have eq : q=3 := by omega
    subst p; subst q
    rw [t_two,t_three]; decide
  have qbig : 3 < q := by omega
  have qb := initial_time hq qbig
  have qg := time_gap hq qbig
  by_cases psmall : p≤3
  · rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · rw [t_two]; omega
    · rw [t_three]; omega
  have pbig : 3 < p := by omega
  have pg := time_gap hp pbig
  have birth := ordered_birth hp hq qbig pq
  by_cases early : T p hp < F q hq+2
  · omega
  have late : F p hp+2 < T p hp := by omega
  have small : (v (F p hp)/p)*(v (F p hp-1)).minFac < p := by
    by_contra! h
    have eq := immediate_criterion hp pbig h
    omega
  rcases lt_or_eq_of_le qg with l|l
  · exact both p q hp hq pbig pair small late (by omega) l
  · exact one p q hp hq pbig pair small late (by omega) l.symm

end OMA.R_oeis_a256368_R1

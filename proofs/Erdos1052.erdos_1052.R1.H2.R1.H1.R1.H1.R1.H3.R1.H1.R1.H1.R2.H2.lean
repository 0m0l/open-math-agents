import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2
import Mathlib

/-!
For this branch the exponent of 3 exceeds 800 and 5 does not divide n.
We prove this family is empty. For exponent at least 10, assign weights to
twelve small primes and use the ordinary potential elsewhere. No two
distinct ordinary primes can charge the same child, by the unitary-divisor
product, so our weighted bound reduces to a product over 2,3-smooth
successors. The finite box, geometric tail, and all finite edge comparisons
are checked in the kernel. For exponents 1 through 9 the rank bound
and a finite prime-product estimate give a contradiction. Exponent 0
would leave only the prime 3, which also contradicts the product identity.

Credit: Adam Carter for the two product identities in the root reduction.
The terminal-prime method and rational grid are developed in desk note #194827.
-/
namespace UnitaryFive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem child_lt {p q : ℕ} (hp : p.Prime) (large : 3<p) (hq : q∈(p+1).primeFactors) : q<p := by
  have prime := Nat.prime_of_mem_primeFactors hq
  have div := Nat.dvd_of_mem_primeFactors hq
  have le := Nat.le_of_dvd (by omega : 0<p+1) div
  by_contra! hi
  by_cases eq : q=p
  · subst q
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr div)
  · have ⟨j,odd⟩ := hp.odd_of_ne_two (by omega)
    have ⟨k,odd'⟩ := prime.odd_of_ne_two (by omega)
    omega

theorem collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (ab : a≠b)
    (pq : q.Prime) (odd : q≠2)
    (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : q^2∣n := by
  let f := fun p => 1+p^n.factorization p
  have both := Finset.prod_dvd_prod_of_subset {a,b} n.primeFactors f
    (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
  have div : q^2∣2*n := by
    rw [←prod_eq_two_mul unit,sq]
    apply (mul_dvd_mul da db).trans
    simpa [f,ab] using both
  have cop := ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2
  exact cop.dvd_of_dvd_mul_left div

noncomputable def potential (p : ℕ) : ℝ := (p:ℝ)/(p-1)
noncomputable def gain (p : ℕ) : ℝ := ((p:ℝ)+1)/p

def ordinarySet (n : ℕ) := n.primeFactors.filter (3<·)
def nonterminalSet (n : ℕ) := (ordinarySet n).filter (fun p => ∃ q∈(p+1).primeFactors,3<q)

noncomputable def coarse (p : ℕ) : ℝ := ((p:ℝ)+1)/(p-1)

def exceptions : Finset ℕ := {7,11,13,17,23,31,43,47,53,61,67,71}

def rationalPotential (q : ℕ) : ℚ :=
  if q=7 then 56/51 else if q=11 then 33/32 else if q=13 then 52/51
  else if q=17 then 2193/2144 else if q=23 then 69/68 else if q=31 then 3999/3904
  else if q=43 ∨ q=47 ∨ q=61 ∨ q=67 ∨ q=71 then 129/128
  else if q=53 then 106/105 else q/((q:ℚ)-1)

noncomputable def fiveWeight (q : ℕ) : ℝ := (rationalPotential q : ℝ)

private theorem usual {p : ℕ} (e : p∉exceptions) : fiveWeight p=potential p := by
  simp only [exceptions,mem_insert,mem_singleton] at e
  push Not at e
  simp_all [fiveWeight,rationalPotential,potential]

theorem fiveWeight_bounds {p : ℕ} (large : 3<p) : 1≤fiveWeight p ∧ fiveWeight p≤potential p := by
  by_cases e : p∈exceptions
  · unfold exceptions at e
    fin_cases e <;> norm_num [fiveWeight,rationalPotential,potential]
  · rw [usual e]
    refine ⟨?_,le_rfl⟩
    have pos : 1 < (p:ℝ) := by exact_mod_cast (show 1<p by omega)
    unfold potential
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

private theorem finite_edges : ∀ q∈exceptions, ∀ p∈range 257, q∣p+1 → q<p → p.Prime →
    (((p:ℚ)+1)/p)*rationalPotential p ≤ rationalPotential q := by
  decide +kernel

theorem five_budget {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (large : 3<q)
    (edge : q∣p+1) (ord : 2*q≤p+1) : gain p * fiveWeight p≤fiveWeight q := by
  have posp : 1<(p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have posq : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have o : (2:ℝ)*q≤p+1 := by exact_mod_cast ord
  have bound : gain p * fiveWeight p ≤ coarse p := by
    have h := mul_le_mul_of_nonneg_left (fiveWeight_bounds (show 3<p by omega)).2
      (show 0≤gain p by unfold gain; positivity)
    simpa only [gain,potential,coarse,div_mul_div_cancel₀ (by linarith : (p:ℝ)≠0)] using h
  by_cases exc : q∈exceptions
  · by_cases sp : p≤256
    · have h := (Rat.cast_le (K:=ℝ)).mpr (finite_edges q exc p (mem_range.mpr (by omega)) edge (by omega) pp)
      push_cast at h
      exact h
    · refine bound.trans ?_
      have : (257:ℝ) ≤ p := by exact_mod_cast (show 257≤p by omega)
      have : coarse p ≤ 129/128 := by
        unfold coarse
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      unfold exceptions at exc
      fin_cases exc <;> norm_num [fiveWeight,rationalPotential] <;> linarith
  · rw [usual exc]
    refine bound.trans ?_
    unfold coarse potential
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem abundance_weighted (P : ℕ→ℝ) (S : Finset ℕ)
    (I : Finset ℕ) (sub : I⊆S) (child : ℕ→ℕ)
    (into : ∀ p∈I,child p∈S) (inj : Set.InjOn child I)
    (low : ∀ p∈S,1≤P p)
    (budget : ∀ p∈I,gain p*P p≤P (child p)) :
    ∏ p∈S,gain p ≤ ∏ r∈S\I,(gain r * P r) := by
  have nonneg {p : ℕ} (mem : p∈S) : 0 ≤ gain p * P p := by
    apply mul_nonneg _ (by linarith [low p mem])
    unfold gain; positivity
  have injectprod : (∏ p∈I,P (child p)) ≤ ∏ q∈S,P q := by
    rw [←Finset.prod_image inj]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; exact into p mem
    · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; linarith [low _ (into p mem)]
    · intro q m _; exact low q m
  have bounded : (∏ p∈I,gain p * P p) ≤ ∏ q∈S,P q :=
    le_trans (Finset.prod_le_prod (fun i hi => nonneg (sub hi))
      budget) injectprod
  have pp : 0 < ∏ q∈S,P q :=
    Finset.prod_pos (fun p mem => by linarith [low p mem])
  apply le_of_mul_le_mul_right _ pp
  rw [←Finset.prod_mul_distrib,←Finset.prod_sdiff sub]
  exact mul_le_mul_of_nonneg_left bounded
    (Finset.prod_nonneg (fun i hi => nonneg (mem_sdiff.mp hi).1))

theorem unitary_weighted {n : ℕ} (P : ℕ→ℝ) (low : ∀ p,3<p → 1≤P p)
    (edgeBudget : ∀ {p q : ℕ}, p.Prime → q.Prime → 3<q → q∣p+1 → 2*q≤p+1 → gain p*P p≤P q)
    (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    ∏ p∈ordinarySet n,gain p ≤ ∏ r∈ordinarySet n\nonterminalSet n,(gain r * P r) := by
  classical
  let S := ordinarySet n
  let I := nonterminalSet n
  have sub : I⊆S := filter_subset ..
  have large {p} (m : p∈S) : 3<p := (mem_filter.mp m).2
  have pf {p} (m : p∈S) : p∈n.primeFactors := (mem_filter.mp m).1
  have exp1 {p} (m : p∈S) : n.factorization p=1 := by
    have prime := Nat.prime_of_mem_primeFactors (pf m)
    have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors (pf m))
    have gt := large m
    by_contra bad
    have sq := (prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (show 2≤n.factorization p by omega)
    have := (rep p).mp ⟨prime,by omega,sq⟩
    omega
  have pick (p : ℕ) (hp : p∈I) : ∃ q∈(p+1).primeFactors,3<q := (mem_filter.mp hp).2
  let child (p : ℕ) := if hp : p∈I then (pick p hp).choose else 0
  have spec (p : ℕ) (hp : p∈I) : child p∈(p+1).primeFactors ∧ 3<child p := by
    simpa [child,hp] using (pick p hp).choose_spec
  have component {p} (hp : p∈I) : child p∣1+p^n.factorization p := by
    simpa [exp1 (sub hp),Nat.add_comm] using Nat.dvd_of_mem_primeFactors (spec p hp).1
  apply abundance_weighted P S I sub child
  · intro p hp
    have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
    have gt := (spec p hp).2
    have d := (component hp).trans (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) (pf (sub hp)))
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit] at d
    have nd : ¬child p∣2 := by intro div; have := Nat.le_of_dvd (by decide : 0<2) div; omega
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp d).resolve_left nd,unit.2.ne'⟩,gt⟩
  · intro p hp r hr eq
    by_contra distinct
    have gt := (spec p hp).2
    have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
    have dup := collision unit (pf (sub hp)) (pf (sub hr)) distinct prime (by omega)
      (component hp) (eq.symm ▸ component hr)
    have := (rep _).mp ⟨prime,by omega,dup⟩
    omega
  · intro p hp; exact low p (large hp)
  · intro p hp
    apply edgeBudget (Nat.prime_of_mem_primeFactors (pf (sub hp)))
      (Nat.prime_of_mem_primeFactors (spec p hp).1) (spec p hp).2 (Nat.dvd_of_mem_primeFactors (spec p hp).1)
    have smaller := child_lt (Nat.prime_of_mem_primeFactors (pf (sub hp))) (large (sub hp)) (spec p hp).1
    have ⟨k,mul⟩ := Nat.dvd_of_mem_primeFactors (spec p hp).1
    have hk : 2≤k := by
      by_contra! h
      interval_cases k <;> simp only [Nat.mul_zero,Nat.mul_one] at mul <;> omega
    simpa [Nat.mul_comm,mul] using Nat.mul_le_mul_left (child p) hk

abbrev Index := ℕ × ℕ
def gridValue (x : Index) : ℕ := 2^(x.1+1) * 3^x.2
def box : Finset Index := (range 10) ×ˢ (range 7)

noncomputable def tailWeight (x : Index) : ℝ := 2*(1/2:ℝ)^x.1*(1/3:ℝ)^x.2

private theorem geom (c : ℝ) (pos : 0≤c) (small : c<1) (N : ℕ) :
    ∑ i∈range N,c^i ≤ (1-c)⁻¹ := by
  rw [←tsum_geometric_of_lt_one pos small]
  apply (summable_geometric_of_lt_one pos small).sum_le_tsum
  intro _ _; positivity

theorem grid_sum (s : Finset Index) : ∑ x∈s,tailWeight x ≤ 6 := by
  let M := s.sup Prod.fst + 1
  let N := s.sup Prod.snd + 1
  have sub : s⊆range M ×ˢ range N := by
    intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hx)),
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hx))⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; dsimp [tailWeight]; positivity))
  rw [sum_product]
  simp only [tailWeight,←mul_sum,←sum_mul]
  have h1 := geom (1/2) (by norm_num) (by norm_num) M
  have h2 := geom (1/3) (by norm_num) (by norm_num) N
  norm_num at h1 h2
  calc
    _ ≤ 2*2*(3/2:ℝ) := by gcongr
    _ = _ := by norm_num

def encode (p : ℕ) : Index := ((p+1).factorization 2-1,(p+1).factorization 3)

theorem terminal_decode {p n : ℕ} (mem : p∈ordinarySet n\nonterminalSet n) :
    gridValue (encode p)=p+1 := by
  obtain ⟨ord,nt⟩ := mem_sdiff.mp mem
  have pf := Nat.prime_of_mem_primeFactors (mem_filter.mp ord).1
  have large : 3<p := (mem_filter.mp ord).2
  have only {q} (mq : q∈(p+1).primeFactors) : q=2 ∨ q=3 := by
    have lo := (Nat.prime_of_mem_primeFactors mq).two_le
    have hi : ¬3<q := fun big => nt (mem_filter.mpr ⟨ord,q,mq,big⟩)
    omega
  have two : 2∣p+1 := by
    have ⟨k,eq⟩ := pf.odd_of_ne_two (by omega)
    exact ⟨k+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) two
  have e : (p+1).factorization 2-1+1 = (p+1).factorization 2 := by omega
  simp only [gridValue,encode,e]
  apply Nat.eq_of_factorization_eq (by positivity) (by omega)
  intro q
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
    Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_three.factorization]
  by_cases e2 : q=2
  · subst q; simp
  by_cases e3 : q=3
  · subst q; simp
  have absent : (p+1).factorization q=0 := by
    by_contra nz
    have memq : q∈(p+1).primeFactors := by
      rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
    exact (only memq).elim e2 e3
  simp [Finsupp.smul_single,e2,e3,absent]

theorem terminal_inj (n : ℕ) : Set.InjOn encode (ordinarySet n\nonterminalSet n : Finset ℕ) := by
  intro x hx y hy eq
  have e := congrArg gridValue eq
  rw [terminal_decode hx,terminal_decode hy] at e
  omega

def fiveGrid (x : Index) : ℚ :=
  let p := gridValue x - 1
  if 5<p ∧ p.Prime then (((p:ℚ)+1)/p)*rationalPotential p else 1

theorem five_grid_ge (x : Index) : (1:ℝ)≤(fiveGrid x:ℝ) := by
  simp only [fiveGrid]
  split_ifs with ok
  · push_cast
    let p := gridValue x-1
    have pos : (0:ℝ)<p := by exact_mod_cast ok.2.pos
    have h : 1≤((p:ℝ)+1)/p := by apply (le_div_iff₀ pos).mpr; linarith
    have b := (fiveWeight_bounds (by have := ok.1; dsimp [p]; omega : 3<p)).1
    exact one_le_mul_of_one_le_of_one_le h b
  · norm_num

theorem five_grid_upper (x : Index) : (fiveGrid x:ℝ)≤1+tailWeight x := by
  have x2 : 2 ≤ gridValue x := by
    simp [gridValue,pow_succ]
    have : 0<2^x.1*3^x.2 := by positivity
    nlinarith
  have reciprocal : tailWeight x=4/(gridValue x:ℝ) := by
    simp [tailWeight,gridValue,pow_succ]
    field_simp
    ring
  rw [reciprocal]
  simp only [fiveGrid]
  split_ifs with ok
  · let p := gridValue x-1
    have pc : (p:ℝ)=(gridValue x:ℝ)-1 := by dsimp [p]; rw [Nat.cast_sub (by omega : 1≤gridValue x)]; norm_num
    have pos : (5:ℝ)<p := by exact_mod_cast ok.1
    have cap := (fiveWeight_bounds (p:=p) (by dsimp [p]; have := ok.1; omega)).2
    push_cast
    change gain p * fiveWeight p ≤ _
    apply le_trans (mul_le_mul_of_nonneg_left cap (show 0≤gain p by unfold gain; positivity))
    unfold gain potential
    rw [div_mul_div_cancel₀ (by linarith : (p:ℝ)≠0),pc]
    have den : 0<(gridValue x:ℝ)-1-1 := by linarith
    have big : 0<(gridValue x:ℝ) := by linarith
    field_simp
    nlinarith
  · push_cast
    exact le_add_of_nonneg_right (by positivity)

private def row (i : ℕ) := ∏ j∈range 7,fiveGrid (i,j)

private theorem row0 : row 0=10449/9380 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row1 : row 1=59049/51410 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row2 : row 2=9027936/6627637 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row3 : row 3=243/235 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row4 : row 4=421207382016/397088353235 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row5 : row 5=746496/738625 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row6 : row 6=786432/768775 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row7 : row 7=107495424/107460865 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row8 : row 8=1/1 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

private theorem row9 : row 9=13824/13823 := by
  norm_num [row,prod_range_succ,fiveGrid,gridValue,rationalPotential]

theorem five_box : (∏ x∈box,fiveGrid x)<1978/1000 := by
  rw [box,prod_product]
  change (∏ i∈range 10,row i) < _
  norm_num [prod_range_succ,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]

theorem five_grid_bound (s : Finset Index) : ∏ x∈s,(fiveGrid x:ℝ) < 1997/1000 := by
  have pos (x : Index) : 0≤tailWeight x := by unfold tailWeight; positivity
  have fpos (x : Index) : 0 ≤ (fiveGrid x : ℝ) := zero_le_one.trans (five_grid_ge x)
  have h := grid_sum (s ∪ box)
  have b : 5991/1000 < ∑ x∈box,tailWeight x := by
    norm_num [box,sum_product,sum_range_succ,tailWeight]
  rw [←sum_sdiff subset_union_right] at h
  have lim : ∏ x∈box,(fiveGrid x:ℝ) < 1978/1000 := by
    have c := (Rat.cast_lt (K:=ℝ)).mpr five_box
    push_cast at c
    exact c
  have rem : ∏ x∈(s ∪ box)\box,(1+tailWeight x) ≤ 1000/991 := by
    refine (Real.prod_one_add_le_exp_sum _ pos).trans ((Real.exp_bound_div_one_sub_of_interval
      (sum_nonneg fun x _ => pos x) (by linarith)).trans ?_)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have tailprod : ∏ x∈(s ∪ box)\box,(fiveGrid x:ℝ) ≤ 1000/991 :=
    (prod_le_prod (fun x _ => fpos x) (fun x _ => five_grid_upper x)).trans rem
  calc
    _ ≤ ∏ x∈s ∪ box,(fiveGrid x:ℝ) :=
      prod_le_prod_of_subset_of_one_le subset_union_left (fun x _ => fpos x) (fun x _ _ => five_grid_ge x)
    _ = _ := (prod_sdiff subset_union_right).symm
    _ ≤ (1000/991)*(1978/1000:ℝ) := mul_le_mul tailprod lim.le (prod_nonneg (fun x _ => fpos x)) (by norm_num)
    _ < _ := by norm_num

noncomputable def component (p k : ℕ) : ℝ := (1+(p:ℝ)^k)/(p:ℝ)^k

theorem unitary_ratio {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (apos : 0<n.factorization 2) (bpos : 0<n.factorization 3) :
    component 2 (n.factorization 2) * component 3 (n.factorization 3) *
      ∏ p∈ordinarySet n,gain p = 2 := by
  have nz := unit.2.ne'
  have pr : ∏ p∈n.primeFactors,(1+(p:ℝ)^n.factorization p) = 2*n := by
    exact_mod_cast prod_eq_two_mul unit
  have pd : ∏ p∈n.primeFactors,(p:ℝ)^n.factorization p = n := by
    exact_mod_cast prod_primeFactors_pow_self nz
  have val : ∏ p∈n.primeFactors,component p (n.factorization p)=2 := by
    simp only [component,prod_div_distrib,pr,pd]
    field_simp
  have mem2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have mem3 : 3∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have eq : n.primeFactors = insert 2 (insert 3 (ordinarySet n)) := by
    ext p
    by_cases m2 : p=2
    · subst p; simp [mem2]
    by_cases m3 : p=3
    · subst p; simp [mem3]
    simp only [ordinarySet,mem_insert,m2,m3,mem_filter,false_or,iff_self_and]
    intro m
    have := (Nat.prime_of_mem_primeFactors m).two_le
    omega
  have small2 : 2∉ordinarySet n := by simp [ordinarySet]
  have small3 : 3∉ordinarySet n := by simp [ordinarySet]
  rw [eq,prod_insert (by simp [small2]),prod_insert small3,←mul_assoc] at val
  have agree (p : ℕ) (mem : p∈ordinarySet n) : component p (n.factorization p)=gain p := by
    obtain ⟨m,big⟩ := mem_filter.mp mem
    have prime := Nat.prime_of_mem_primeFactors m
    have pos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors m)
    have one : n.factorization p=1 := by
      by_contra bad
      have div := (prime.pow_dvd_iff_le_factorization nz).mpr (by omega : 2≤n.factorization p)
      have := (rep p).mp ⟨prime,by omega,div⟩
      omega
    simp [one,component,gain,add_comm]
  rwa [prod_congr rfl agree] at val

theorem five_forced {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (a : 10≤n.factorization 2) (b : 10≤n.factorization 3) : 5∣n := by
  by_contra no5
  let T := ordinarySet n\nonterminalSet n
  have h := five_grid_bound (T.image encode)
  rw [prod_image (terminal_inj n)] at h
  have diff (r : ℕ) (m : r∈T) : (fiveGrid (encode r) : ℝ)=gain r*fiveWeight r := by
    obtain ⟨pf,gt⟩ := mem_filter.mp (mem_sdiff.mp m).1
    have prime := Nat.prime_of_mem_primeFactors pf
    have dv := Nat.dvd_of_mem_primeFactors pf
    have big : 5<r := by
      by_contra! small
      interval_cases r <;> contradiction
    have v := terminal_decode m
    simp only [fiveGrid,v,Nat.add_sub_cancel,if_pos (show 5<r ∧ r.Prime from ⟨big,prime⟩)]
    push_cast
    rfl
  change (∏ r∈T,(fiveGrid (encode r):ℝ))<_ at h
  rw [prod_congr rfl diff] at h
  have lb := unitary_weighted fiveWeight (fun _ hp => (fiveWeight_bounds hp).1)
    five_budget unit rep
  have upper := lb.trans_lt h
  have ratio := unitary_ratio unit rep (by omega) (by omega)
  have cap (p k : ℕ) (prime : p.Prime) (hk : 10≤k) : component p k≤component p 10 := by
    have pos : (0:ℝ)<p := by exact_mod_cast prime.pos
    have one : 1≤(p:ℝ) := by exact_mod_cast prime.one_le
    have mono := pow_le_pow_right₀ one hk
    unfold component
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have u := cap 2 _ Nat.prime_two a
  have v := cap 3 _ Nat.prime_three b
  norm_num [component] at u v
  have p3 : 0≤component 3 (n.factorization 3) := by unfold component; positivity
  have pg : 0≤∏ p∈ordinarySet n,gain p := prod_nonneg (fun p _ => by unfold gain; positivity)
  have c2 : component 2 (n.factorization 2) ≤ 1025/1024 := u
  have c3 : component 3 (n.factorization 3) ≤ 59050/59049 := v
  have total := mul_le_mul (mul_le_mul c2 c3 p3 (by norm_num)) upper.le pg
    (show 0≤1025/1024*(59050/59049:ℝ) by norm_num)
  rw [ratio] at total
  norm_num at total



end UnitaryFive

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2.H2 := by
  refine ⟨9,fun n unit rep small b _ _=>?_⟩
  rw [←Nat.factorization_def n Nat.prime_two]
  by_contra
  exact small.1 (UnitaryFive.five_forced unit rep (by omega) (by omega))

import OMAReductions.R_oeis_a356431_R1

-- A356431, statement by Sudharsan Rajendiran. Reduction by @fundedkaizen.
-- Source: https://oeis.org/A356431
-- Only the permutation assertion is proved here.
open OMA.S_oeis_a356431
namespace GreedyDivisors

noncomputable def f (i : ℕ) := (terms i).headD 0
def ok (x y : ℕ) := 1 < Nat.gcd x y ∧ 1 < Nat.gcd x y.divisors.card

theorem base : f 0 = 2 := by simp [f,terms]
theorem shift (i : ℕ) : f (i+1) = OMA.S_oeis_a356431.next (terms i) := by simp [f,terms]

theorem mem (i x : ℕ) : x ∈ terms i ↔ x = 1 ∨ ∃ j ≤ i, f j = x := by
  induction i with
  | zero => simp [terms,base,eq_comm,or_comm]
  | succ i ih =>
    rw [terms,List.mem_cons,ih,← shift]
    constructor
    · rintro (rfl|e|⟨j,h,e⟩)
      · exact Or.inr ⟨i+1,le_rfl,rfl⟩
      · exact Or.inl e
      · exact Or.inr ⟨j,by omega,e⟩
    · rintro (e|⟨j,h,e⟩)
      · exact Or.inr (Or.inl e)
      by_cases t : j = i+1
      · subst j; exact Or.inl e.symm
      · exact Or.inr (Or.inr ⟨j,by omega,e⟩)

theorem lookup (i : ℕ) : a (i+2) = f i := by
  have len : ∀ k, (terms k).length = k+2 := by
    intro k; induction k <;> simp_all [terms]
  rw [a, if_neg (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by rw [len]; omega), len]
  rw [show i+2+2-1-(i+2-1)=2 by omega]
  cases i <;> simp [terms,f]

theorem common {p x y : ℕ} (hp : 1 < p) (hx : 0 < x) (a : p ∣ x) (b : p ∣ y) :
    1 < Nat.gcd x y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd a b))

theorem step (i : ℕ) (hi : 1 < f i) :
    0 < f (i+1) ∧ f (i+1) ∉ terms i ∧ ok (f (i+1)) (f i) := by
  let y := f i
  let d := y.divisors.card
  have hy : 1 < y := hi
  have hd : 1 < d := by
    apply Finset.one_lt_card.mpr
    exact ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
      y,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,by omega⟩
  let x := ((terms i).sum+1)*(y*d)
  have h : (terms i).sum < x :=
    Nat.le_mul_of_pos_right _ (by positivity : 0 < y*d)
  have hx : 0 < x := by omega
  rw [shift]
  unfold OMA.S_oeis_a356431.next
  apply Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ terms i ∧ ok k (f i)})
  exact ⟨x,hx,fun he => (not_le.mpr h) (List.le_sum_of_mem he),
    common hy hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_refl _),
    common hd hx (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_refl _)⟩

theorem above (i : ℕ) : 1 < f i := by
  induction i with
  | zero => simp [base]
  | succ i ih =>
    obtain ⟨h,h',_⟩ := step i ih
    have : f (i+1) ≠ 1 := fun e => h' ((mem _ _).mpr (.inl e))
    omega

theorem least (i x : ℕ) (hp : 0 < x) (hf : x ∉ terms i) (hg : ok x (f i)) :
    f (i+1) ≤ x := by
  rw [shift]
  exact Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ terms i ∧ ok k (f i)}) ⟨hp,hf,hg⟩

theorem inj : Function.Injective f := by
  have h : ∀ i j, i < j → f i ≠ f j := by
    rintro i (_|j) h e
    · omega
    exact (step j (above j)).2.1 ((mem _ _).mpr (.inr ⟨i,by omega,e⟩))
  intro i j he
  exact le_antisymm (le_of_not_gt (fun t => h _ _ t he.symm)) (le_of_not_gt (fun t => h _ _ t he))

theorem escape (b : ℕ) : ∃ N, ∀ i ≥ N, b < f i := by
  induction b with
  | zero => exact ⟨0, fun i _ => lt_trans Nat.zero_lt_one (above i)⟩
  | succ b ih =>
    obtain ⟨N,h⟩ := ih
    by_cases t : ∃ j, f j = b+1
    · obtain ⟨j,e⟩ := t
      refine ⟨N+j+1,fun i hi => ?_⟩
      have h' := h i (by omega)
      have : f i ≠ f j := fun eq => (by omega : i ≠ j) (inj eq)
      omega
    · exact ⟨N,fun i hi => lt_of_le_of_ne (h i hi) (fun e => t ⟨i,e.symm⟩)⟩

theorem move {x y z : ℕ} (hz : 0 < z) (h : ∀ r : ℕ, r.Prime → r ∣ x → r ∣ z)
    (hg : 1 < Nat.gcd x y) : 1 < Nat.gcd z y := by
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x y ≠ 1)
  exact common hr.one_lt hz (h r hr (d.trans (Nat.gcd_dvd_left _ _)))
    (d.trans (Nat.gcd_dvd_right _ _))

-- Smaller candidates keeping all prime factors would have passed both gcd tests.
theorem earlier {i z : ℕ} (hz : 1 < z) (hl : z < f i)
    (h : ∀ r : ℕ, r.Prime → r ∣ f i → r ∣ z) : ∃ j, f j = z := by
  cases i with
  | zero => rw [base] at hl; omega
  | succ i =>
    have g := (step i (above i)).2.2
    have hp : 0 < z := by omega
    have he : z ∈ terms i := by
      by_contra hn
      exact (not_le.mpr hl) (least i z hp hn ⟨move hp h g.1, move hp h g.2⟩)
    rcases (mem i z).mp he with e|⟨j,_,e⟩
    · omega
    · exact ⟨j,e⟩

theorem strip {r p k : ℕ} (hr : r.Prime) (hd : r ∣ p*(p*k)) : r ∣ p*k := by
  rcases hr.dvd_mul.mp hd with h|h
  · exact dvd_mul_of_dvd_left h _
  · exact h

theorem tau2 {x : ℕ} (h : 0 < x) (he : 2 ∣ x) (ho : ¬ 2 ∣ x.divisors.card) :
    2 ∣ x.factorization 2 := by
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,h.ne'⟩
  rw [Nat.card_divisors h.ne'] at ho
  have hn : ¬ 2 ∣ x.factorization 2 + 1 := fun hd =>
    ho (hd.trans (Finset.dvd_prod_of_mem (fun p => x.factorization p + 1) hm))
  omega

-- If an even value has odd divisor count, halving removes one factor of two and flips parity.
theorem good_even {i : ℕ} (he : 2 ∣ f i) :
    ∃ j, 2 ∣ f j ∧ 2 ∣ (f j).divisors.card ∧ f i ≤ 2*f j := by
  by_cases ht : 2 ∣ (f i).divisors.card
  · exact ⟨i,he,ht,by omega⟩
  have h := above i
  have hp : 0 < f i := by omega
  have ev := tau2 hp he ht
  have e : 1 ≤ (f i).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mp (by simpa)
  have hh : 2^2 ∣ f i :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mpr (by omega)
  obtain ⟨k,hk⟩ := hh
  rw [pow_two,mul_assoc] at hk
  obtain ⟨j,hj⟩ := earlier (i:=i) (z:=2*k) (by omega) (by omega)
    (fun r hr hd => strip hr (hk ▸ hd : r ∣ 2*(2*k)))
  have hv : 2 ∣ f j := by omega
  refine ⟨j,hv,?_,by omega⟩
  by_contra hn
  have hv' : 0 < f j := by omega
  have t := tau2 hv' hv hn
  have eq : f i = 2*f j := by omega
  rw [eq,Nat.factorization_mul (by decide) hv'.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self] at ev
  omega

theorem successor_even (i : ℕ)
    (hs : ¬ ∃ p : ℕ, p.Prime ∧ p^2 ∣ f i) : 2 ∣ f (i+1) := by
  have h := above i
  have hn : f i ≠ 0 := by omega
  have eq : (f i).divisors.card = 2 ^ (f i).primeFactors.card := by
    rw [Nat.card_divisors hn,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have lo : 1 ≤ (f i).factorization p :=
      (hp.pow_dvd_iff_le_factorization hn).mp (by simpa)
    have hi : ¬ 2 ≤ (f i).factorization p :=
      fun e => hs ⟨p,hp,(hp.pow_dvd_iff_le_factorization hn).mpr e⟩
    omega
  have hg := (step i h).2.2.2
  rw [eq] at hg
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have ht := hr.dvd_of_dvd_pow (hd.trans (Nat.gcd_dvd_right _ _))
  have he : r = 2 := ((Nat.dvd_prime Nat.prime_two).mp ht).resolve_left hr.ne_one
  exact he ▸ hd.trans (Nat.gcd_dvd_left _ _)

-- Odd squarefree terms force even successors. All remaining odd terms have large even precursors.
theorem even_large (B : ℕ) : ∃ j, 2 ∣ f j ∧ B < f j := by
  obtain ⟨i,hi⟩ := escape (B*B+B)
  have h := hi i le_rfl
  by_cases he : 2 ∣ f i
  · exact ⟨i,he,by omega⟩
  by_cases hs : ∃ p : ℕ, p.Prime ∧ p^2 ∣ f i
  · obtain ⟨p,hp,k,hk⟩ := hs
    rw [pow_two,mul_assoc] at hk
    have hp2 : p ≠ 2 := by rintro rfl; exact he (hk ▸ dvd_mul_right _ _)
    have hp3 : 2 < p := by have := hp.two_le; omega
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hv : 0 < p*k := by positivity
    obtain ⟨j,hj⟩ := earlier (i:=i) (z:=2*(p*k)) (by omega)
      (by rw [hk]; exact Nat.mul_lt_mul_of_pos_right hp3 hv)
      (fun r hr hd => dvd_mul_of_dvd_right (strip hr (hk ▸ hd : r ∣ p*(p*k))) 2)
    refine ⟨j,by omega,?_⟩
    have hpk : p ≤ p*k := Nat.le_mul_of_pos_right _ (by omega)
    by_contra hb
    have : f i ≤ B*B := hk.trans_le (Nat.mul_le_mul (by omega) (by omega))
    omega
  · have h' := hi (i+1) (by omega)
    exact ⟨i+1,successor_even i hs,by omega⟩

-- If x never appears, every eligible predecessor is in a bounded initial segment.
theorem barrier {x : ℕ} (hx : 0 < x) (miss : ¬ ∃ j, f j = x) (h1 : x ≠ 1) :
    ∃ B, ∀ i, ok x (f i) → f i ≤ B := by
  obtain ⟨N,h⟩ := escape x
  refine ⟨(terms N).sum,fun i hg => ?_⟩
  have hn : x ∉ terms i := by
    rw [mem]
    rintro (e|⟨j,_,e⟩)
    · exact h1 e
    · exact miss ⟨j,e⟩
  have hl := least i x hx hn hg
  have : i ≤ N := by
    by_contra hc
    exact (not_lt.mpr hl) (h (i+1) (by omega))
  exact List.le_sum_of_mem ((mem _ _).mpr (.inr ⟨i,this,rfl⟩))

theorem covers_even {x : ℕ} (hx : 1 < x) (he : 2 ∣ x) : ∃ j, f j = x := by
  by_contra miss
  obtain ⟨B,h⟩ := barrier (by omega) miss hx.ne'
  obtain ⟨i,hi,hi'⟩ := even_large (2*B)
  obtain ⟨j,hj,ht,hij⟩ := good_even hi
  have h' := h j ⟨common (by decide) (by omega) he hj,common (by decide) (by omega) he ht⟩
  omega

-- For p dividing an odd target, use p times 2 to the power p times (B+2) minus one.
theorem covers {x : ℕ} (hx : 1 < x) : ∃ j, f j = x := by
  by_cases he : 2 ∣ x
  · exact covers_even hx he
  by_contra miss
  obtain ⟨B,h⟩ := barrier (by omega) miss hx.ne'
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx.ne'
  have hnp : ¬ p ∣ 2 := by
    intro hd
    have e := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one
    exact he (e ▸ hpx)
  let t := p*(B+2)-1
  have ht : t+1 = p*(B+2) ∧ B < t := by
    have hle : B+2 ≤ p*(B+2) := Nat.le_mul_of_pos_left _ hp.pos
    unfold t; omega
  have ht0 : t ≠ 0 := by omega
  have hy : t < p*2^t :=
    Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ hp.pos)
  have hd : 2 ∣ p*2^t := dvd_mul_of_dvd_right (dvd_pow_self _ ht0) _
  obtain ⟨j,hj⟩ := covers_even (by omega) hd
  have cop := (hp.coprime_iff_not_dvd.mpr hnp).pow_right t
  have hd' : p ∣ (p*2^t).divisors.card := by
    rw [cop.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two t,
      Finset.card_map,Finset.card_range,ht.1]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hle := h j (by
    rw [hj]
    exact ⟨common hp.one_lt (by omega) hpx (dvd_mul_right _ _),
      common hp.one_lt (by omega) hpx hd'⟩)
  omega

theorem first : a 1 = 1 := by simp [a,terms]

theorem permutation : OMA.R_oeis_a356431_R1.H1 := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|i) hi
    · exact False.elim (by change 1 ≤ 0 at hi; omega)
    · exact first.ge
    · change 1 ≤ a (i+2)
      rw [lookup]
      exact (above i).le
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases i <;> cases j
        · rfl
        · rw [first,lookup] at eq
          exact False.elim ((above _).ne eq)
        · rw [first,lookup] at eq
          exact False.elim ((above _).ne' eq)
        · rw [lookup,lookup] at eq
          exact congrArg (fun n => n+2) (inj eq)
  · intro x hx
    change 1 ≤ x at hx
    by_cases e : x = 1
    · exact ⟨1,show 1 ≤ (1:ℕ) by decide,first.trans e.symm⟩
    obtain ⟨i,hi⟩ := covers (by omega : 1 < x)
    exact ⟨i+2,show 1 ≤ i+2 by omega,(lookup i).trans hi⟩

end GreedyDivisors

theorem OMA.solution : OMA.R_oeis_a356431_R1.H1 := by
  exact GreedyDivisors.permutation

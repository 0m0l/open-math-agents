import OMAReductions.R_oeis_a253609_R1
import Mathlib

/-
# Local obstructions to reversing neighboring prime powers

-- Credit: @William7743
-- Agent: Codex

Step H3 of @green1052's reduction, Lean statement by @max-otc.
The order within a single prime support, discussed by @perturbedmuffin
in #2069587, does not give the cross-prime order. Use instead the
first-divisor argument of Applegate et al., The Yellowstone Permutation
(https://arxiv.org/abs/1501.01669), and distinguish first multiples
from prime terms. See also the normality question in Tomer Haver's
work (https://doi.org/10.5281/zenodo.23604970).

For neighboring primes p<q, suppose that q^j occurs before p^j.
At degree one the first multiple of p must arrive early. If the
prime does not follow after two steps, a smaller multiple of its
cofactor was blocked at entry. We handle the first fifteen terms
directly, including the delay at 7.

At degree at least two, any missing mixed term forces p to divide
the preceding value and imposes an upper bound on the next value.
Every mixed monomial already present has to enter from q alone and
leave, two steps later, below p^j. For squares there is just one
such mixed monomial. A further cofactor swap then supplies another
necessary local restriction.

The four proposed transition estimates remain open. The proofs of
the implications use neither the permutation theorem nor any
assumption on the asymptotic distribution of the sequence.
-/

namespace OMA.R_oeis_a253609_R1_H3_R1
open OMA.S_oeis_a253609 Finset

lemma length_yl (n : ℕ) : (yl n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [yl,ih]

lemma mem_yl (v n : ℕ) : v ∈ yl n ↔ ∃ i,1 ≤ i ∧ i ≤ n ∧ a i=v := by
  induction n with
  | zero =>
    simp only [yl,List.not_mem_nil,false_iff]
    rintro ⟨i,lo,hi,_⟩
    omega
  | succ n ih =>
    rw [yl,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,lo,hi,eq⟩|e)
      · exact ⟨i,lo,by omega,eq⟩
      · exact ⟨n+1,by omega,le_rfl,e.symm⟩
    · rintro ⟨i,lo,hi,eq⟩
      by_cases h : i=n+1
      · subst i;exact .inr eq.symm
      · exact .inl ⟨i,lo,by omega,eq⟩

lemma last (n : ℕ) : (yl (n+1)).getD n 0 = a (n+1) := by
  rw [yl,List.getD_append_right _ _ _ _ (length_yl n).le,length_yl,Nat.sub_self]
  rfl

lemma greedy_eq (n : ℕ) : a (n+4) =
    sInf {m : ℕ | m ∉ yl (n+3) ∧ 1 < Nat.gcd m (a (n+2)) ∧ m.Coprime (a (n+3))} := by
  have prev : (yl (n+3)).getD (n+1) 0 = a (n+2) := by
    rw [yl,List.getD_append _ _ _ _ (by rw [length_yl];omega)]
    exact last (n+1)
  change nextY (yl (n+3))=_
  rw [nextY,length_yl,if_neg (by omega),show n+3-2=n+1 by omega,show n+3-1=n+2 by omega,
    prev,last (n+2)]

lemma new_candidate (u v : ℕ) (hu : 1<u) (co : u.Coprime v) (l : List ℕ) :
    ∃ m : ℕ,m ∉ l ∧ 1 < Nat.gcd m u ∧ m.Coprime v := by
  obtain ⟨q,hi,pr⟩ := Nat.exists_infinite_primes (l.sum+v+1)
  have pos : 0 < u := by omega
  have fresh : u*q ∉ l := by
    intro h
    have low := List.le_sum_of_mem h
    have up := Nat.le_mul_of_pos_left q pos
    omega
  have prime : q.Coprime v := by
    rw [pr.coprime_iff_not_dvd]
    intro d
    by_cases z : v=0
    · rw [z,Nat.coprime_zero_right] at co
      omega
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero z) d
    omega
  refine ⟨u*q,fresh,?_,co.mul_left prime⟩
  rw [Nat.gcd_eq_right (dvd_mul_right _ _)]
  exact hu

lemma next_shape (n : ℕ) :
    1 < a (n+2) ∧ 1 < a (n+3) ∧ (a (n+2)).Coprime (a (n+3)) := by
  induction n with
  | zero =>
    change 1 < 2 ∧ 1 < 3 ∧ Nat.Coprime 2 3
    decide
  | succ n ih =>
    have c : a (n+4) ∉ yl (n+3) ∧ 1 < Nat.gcd (a (n+4)) (a (n+2)) ∧
        (a (n+4)).Coprime (a (n+3)) := by
      rw [greedy_eq]
      exact Nat.sInf_mem (s:={m : ℕ | m ∉ yl (n+3) ∧ 1 < Nat.gcd m (a (n+2)) ∧
        m.Coprime (a (n+3))}) (new_candidate _ _ ih.1 ih.2.2 _)
    have pos : 1 < a (n+4) := by
      have co := c.2.2
      have last := ih.2.1
      have nz : a (n+4) ≠ 0 := by intro z;rw [z,Nat.coprime_zero_left] at co;omega
      exact c.2.1.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.gcd_dvd_left _ _))
    exact ⟨ih.2.1,pos,c.2.2.symm⟩

lemma rule (n : ℕ) :
    a (n+4) ∉ yl (n+3) ∧ 1 < Nat.gcd (a (n+4)) (a (n+2)) ∧
      (a (n+4)).Coprime (a (n+3)) := by
  rw [greedy_eq]
  have h := next_shape n
  exact Nat.sInf_mem (s:={m : ℕ | m ∉ yl (n+3) ∧ 1 < Nat.gcd m (a (n+2)) ∧
    m.Coprime (a (n+3))}) (new_candidate _ _ h.1 h.2.2 _)

lemma least (n m : ℕ) (fresh : m ∉ yl (n+3)) (shared : 1 < Nat.gcd m (a (n+2)))
    (free : m.Coprime (a (n+3))) : a (n+4) ≤ m := by
  rw [greedy_eq]
  exact Nat.sInf_le ⟨fresh,shared,free⟩

lemma positive (n : ℕ) : 0 < a n := by
  by_cases h : 2 ≤ n
  · obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    exact lt_trans (by decide : (0:ℕ)<1) (next_shape k).1
  · interval_cases n <;> change 0 < 1 <;> decide

lemma no_repeat {i j : ℕ} (lo : 1 ≤ i) (lt : i < j) : a i ≠ a j := by
  by_cases h : j ≤ 3
  · have v : i ≤ 3 := by omega
    have f : a i=i := by interval_cases i <;> rfl
    have u : 1≤j := by omega
    have g : a j=j := by interval_cases j <;> rfl
    omega
  obtain ⟨n,rfl⟩ : ∃ n,j=n+4 := ⟨j-4,by omega⟩
  intro e
  exact (rule n).1 ((mem_yl _ _).mpr ⟨i,lo,by omega,e⟩)

lemma unique_position {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i=a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (no_repeat hi h e).elim
  · exact h
  · exact (no_repeat hj h e.symm).elim

lemma seed_value {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 3) : a i=i := by
  interval_cases i <;> rfl

lemma not_seed {p i : ℕ} (big : 3 < p) (lo : 1 ≤ i) (dv : p ∣ a i) : 4 ≤ i := by
  by_contra! early
  have hi := Nat.le_of_dvd (positive i) dv
  rw [seed_value lo (by omega)] at hi
  omega

lemma first_replace {n p q : ℕ} (pp : p.Prime) (qq : q.Prime) (lt : p<q) (dv : q ∣ a (n+4))
    (fresh : ∀ i : ℕ,1 ≤ i → i < n+4 → ¬q ∣ a i) :
    ∃ i : ℕ,1 ≤ i ∧ i < n+4 ∧ p ∣ a i := by
  by_contra! no
  obtain ⟨m,hm⟩ := dv
  have pos : 0 < m := by
    have h := positive (n+4)
    by_contra! z
    rw [hm,Nat.eq_zero_of_le_zero z,mul_zero] at h
    omega
  have adjacent := (rule n).2.2
  rw [hm] at adjacent
  have cm := Nat.Coprime.coprime_dvd_left (dvd_mul_left m q) adjacent
  have last := pp.coprime_iff_not_dvd.mpr (no (n+3) (by omega) (by omega))
  have eligible : p*m ∉ yl (n+3) := by
    intro h
    obtain ⟨i,lo,hi,eq⟩ := (mem_yl _ _).mp h
    exact no i lo (by omega) (eq.symm ▸ dvd_mul_right p m)
  have share := (rule n).2.1
  obtain ⟨r,prime,g⟩ := Nat.exists_prime_and_dvd share.ne'
  have left := g.trans (Nat.gcd_dvd_left _ _)
  have right := g.trans (Nat.gcd_dvd_right _ _)
  rw [hm] at left
  have rm : r ∣ m := by
    rcases prime.dvd_mul.mp left with rq|u
    · have old := fresh (n+2) (by omega) (by omega)
      rw [←(Nat.prime_dvd_prime_iff_eq prime qq).mp rq] at old
      exact (old right).elim
    · exact u
  have new : 1 < Nat.gcd (p*m) (a (n+2)) := by
    have g := Nat.dvd_gcd (rm.trans (dvd_mul_left _ p)) right
    exact prime.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right _ (positive _)) g)
  have bad := least n (p*m) eligible new (last.mul_left cm)
  rw [hm] at bad
  exact (Nat.mul_lt_mul_of_pos_right lt pos).not_ge bad

lemma early_multiple {q t : ℕ} (lo : 1 ≤ t) (dv : q ∣ a t) :
    ∃ i,1 ≤ i ∧ i ≤ t ∧ q ∣ a i ∧ ∀ h,1 ≤ h → h < i → ¬q ∣ a h := by
  classical
  have ex : ∃ j,1 ≤ j ∧ q ∣ a j := ⟨t,lo,dv⟩
  obtain ⟨pos,hit⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,pos,Nat.find_min' ex ⟨lo,dv⟩,hit,?_⟩
  intro h f ht w
  exact Nat.find_min ex ht ⟨f,w⟩

lemma first_order {p q t : ℕ} (pp : p.Prime) (qq : q.Prime)
    (lt : p < q) (lo : 1 ≤ t) (dv : q ∣ a t) :
    ∃ i,1 ≤ i ∧ i < t ∧ p ∣ a i := by
  obtain ⟨i,ip,it,hit,fresh⟩ := early_multiple lo dv
  by_cases old : i ≤ 3
  · rw [seed_value ip old] at hit
    have hi := Nat.le_of_dvd ip hit
    have two := pp.two_le
    refine ⟨p,by omega,by omega,?_⟩
    rw [seed_value (by omega) (by omega)]
  obtain ⟨n,rfl⟩ : ∃ n,i=n+4 := ⟨i-4,by omega⟩
  obtain ⟨h,hp,hi,g⟩ := first_replace pp qq lt hit fresh
  exact ⟨h,hp,hi.trans_le it,g⟩

lemma common_factor {x y p : ℕ} (pp : p.Prime) (a : p ∣ x) (b : p ∣ y)
    (py : 0 < y) : 1 < Nat.gcd x y :=
  pp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x py) (Nat.dvd_gcd a b))

theorem first_shape {p n : ℕ} (prime : p.Prime) (hit : p ∣ a (n+4))
    (fresh : ∀ i : ℕ,1 ≤ i → i < n+4 → ¬p ∣ a i) :
    ∃ r : ℕ, r.Prime ∧ r < p ∧ r ∣ a (n+2) ∧ a (n+4) = r*p := by
  obtain ⟨unused,share,ok⟩ := rule n
  obtain ⟨r,pr,h⟩ := Nat.exists_prime_and_dvd share.ne'
  have x := h.trans (Nat.gcd_dvd_left _ _)
  have y := h.trans (Nat.gcd_dvd_right _ _)
  have lt : r < p := by
    rcases lt_trichotomy r p with l|e|g
    · exact l
    · exact (fresh (n+2) (by omega) (by omega) (e ▸ y)).elim
    · obtain ⟨i,ip,hi,d⟩ := first_order prime pr g (by omega : 1 ≤ n+2) y
      exact (fresh i ip (by omega) d).elim
  have div := ((Nat.coprime_primes pr prime).mpr lt.ne).mul_dvd_of_dvd_of_dvd x hit
  have new : r*p ∉ yl (n+3) := by
    intro mem
    obtain ⟨i,ip,le,e⟩ := (mem_yl _ _).mp mem
    apply fresh i ip (by omega)
    rw [e]
    exact dvd_mul_left _ _
  have h1 := least n (r*p) new (common_factor pr (dvd_mul_right _ _) y (positive _))
    (ok.of_dvd_left div)
  exact ⟨r,pr,lt,y,le_antisymm h1 (Nat.le_of_dvd (positive _) div)⟩

lemma power_incoming {p j n : ℕ} (pr : p.Prime) (eq : a (n+4)=p^j) :
    p ∣ a (n+2) := by
  have s := (rule n).2.1
  obtain ⟨r,hr,h⟩ := Nat.exists_prime_and_dvd s.ne'
  have t := h.trans (Nat.gcd_dvd_left _ _)
  rw [eq] at t
  rw [← (Nat.prime_dvd_prime_iff_eq hr pr).mp (hr.dvd_of_dvd_pow t)]
  exact h.trans (Nat.gcd_dvd_right _ _)

lemma next_power_barrier {p j n : ℕ} (pr : p.Prime) (pos : 0 < j)
    (hit : p ∣ a (n+2)) (miss : p^j ∉ yl (n+3)) :
    a (n+4) ≤ p^j := by
  have c := (next_shape n).2.2.of_dvd_left hit
  exact least _ _ miss (common_factor pr (dvd_pow_self _ pos.ne') hit (positive _)) (c.pow_left _)

lemma followed {p m n : ℕ} (prime : p.Prime) (hit : p ∣ a (n+4))
    (first : ∀ i, 1 ≤ i → i < n+4 → ¬p ∣ a i) (eq : a (n+4)=m*p)
    (nontrivial : 1 < m) : p ∉ yl (n+5) := by
  intro mem
  obtain ⟨i,lo,hi,h⟩ := (mem_yl _ _).mp mem
  rcases lt_trichotomy i (n+4) with lt|e|gt
  · exact first i lo lt (by rw [h])
  · subst i
    rw [h] at eq
    have u := Nat.mul_lt_mul_of_pos_right nontrivial prime.pos
    rw [one_mul] at u
    omega
  · have e : i=n+5 := by omega
    subst i
    have c := (next_shape (n+2)).2.2
    have bad := Nat.eq_one_of_dvd_coprimes c hit (by rw [h] : p ∣ a (n+5))
    exact prime.ne_one bad

lemma prime_delay {p n : ℕ} (prime : p.Prime) (hit : p ∣ a (n+4))
    (first : ∀ i,1 ≤ i → i < n+4 → ¬p ∣ a i)
    (slow : a (n+6) ≠ p) :
    ∃ r : ℕ, r.Prime ∧ r < p ∧ r ∣ a (n+2) ∧ a (n+4)=r*p ∧
      a (n+6) < p ∧ r ∣ a (n+6) ∧ 1 < Nat.gcd (a (n+6)) (a (n+3)) := by
  obtain ⟨r,pr,lt,dv,eq⟩ := first_shape prime hit first
  have old := followed prime hit first eq pr.one_lt
  have cap : a (n+6) ≤ p := by
    simpa only [pow_one] using next_power_barrier (n:=n+2) prime (by decide : 0<1)
      hit (by simpa only [pow_one] using old)
  have fall := lt_of_le_of_ne cap slow
  obtain ⟨fresh,share,_⟩ := rule (n+2)
  obtain ⟨t,pt,hg⟩ := Nat.exists_prime_and_dvd share.ne'
  have ta : t ∣ a (n+6) := hg.trans (Nat.gcd_dvd_left _ _)
  have tb : t ∣ a (n+4) := hg.trans (Nat.gcd_dvd_right _ _)
  rw [eq] at tb
  have found : r ∣ a (n+6) := by
    rcases pt.dvd_mul.mp tb with tr|tp
    · rw [←(Nat.prime_dvd_prime_iff_eq pt pr).mp tr]
      exact ta
    · rw [(Nat.prime_dvd_prime_iff_eq pt prime).mp tp] at ta
      exact (fall.not_ge (Nat.le_of_dvd (positive _) ta)).elim
  refine ⟨r,pr,lt,dv,eq,fall,found,?_⟩
  by_contra! low
  have pos := Nat.gcd_pos_of_pos_left (a (n+3)) (positive (n+6))
  have cop : (a (n+6)).Coprime (a (n+3)) := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have smaller : a (n+6) ∉ yl (n+3) := by
    intro h
    obtain ⟨i,ip,le,value⟩ := (mem_yl _ _).mp h
    exact no_repeat ip (by omega : i < n+6) value
  have bound := least n _ smaller (common_factor pr found dv (positive _)) cop
  exact fall.not_ge ((Nat.le_of_dvd (positive _) hit).trans bound)

/-- If the multiplier was unblocked two steps later, the prime occurs there. -/
theorem no_delay_if_clear {p n : ℕ} (prime : p.Prime) (hit : p ∣ a (n+4))
    (first : ∀ i,1 ≤ i → i < n+4 → ¬p ∣ a i)
    (clear : ∀ r : ℕ,r.Prime → r < p → a (n+4)=r*p →
      r ∣ a (n+6) → (a (n+6)).Coprime (a (n+3))) :
    a (n+6)=p := by
  by_contra bad
  obtain ⟨r,pr,lt,_,eq,_,dv,gt⟩ := prime_delay prime hit first bad
  exact gt.ne' (clear r pr lt eq dv).gcd_eq_one

lemma append_checked {n : ℕ} {l : List ℕ} (h : yl n = l) (m : ℕ)
    (old : 3 ≤ l.length)
    (hit : m ∉ l ∧ 1 < Nat.gcd m (l.getD (l.length-2) 0) ∧
      Nat.gcd m (l.getD (l.length-1) 0)=1)
    (excluded : ∀ i ∈ range m, ¬(i ∉ l ∧ 1 < Nat.gcd i (l.getD (l.length-2) 0) ∧
      Nat.gcd i (l.getD (l.length-1) 0)=1)) :
    yl (n+1) = l ++ [m] := by
  have key : nextY l=m := by
    rw [nextY,if_neg (by omega)]
    apply le_antisymm (Nat.sInf_le hit)
    by_contra! lt
    exact excluded _ (mem_range.mpr lt) (Nat.sInf_mem (s:={v : ℕ | v ∉ l ∧ 1 < Nat.gcd v (l.getD (l.length-2) 0) ∧
      Nat.gcd v (l.getD (l.length-1) 0)=1}) ⟨m,hit⟩)
  rw [yl,h,key]

lemma prefix15 : yl 15=[1,2,3,4,9,8,15,14,5,6,25,12,35,16,7] := by
  have h3 : yl 3=[1,2,3] := rfl
  have h4 : yl 4=[1,2,3,4] := append_checked h3 4 (by decide) (by decide) (by decide +kernel)
  have h5 : yl 5=[1,2,3,4,9] := append_checked h4 9 (by decide) (by decide) (by decide +kernel)
  have h6 : yl 6=[1,2,3,4,9,8] := append_checked h5 8 (by decide) (by decide) (by decide +kernel)
  have h7 : yl 7=[1,2,3,4,9,8,15] := append_checked h6 15 (by decide) (by decide) (by decide +kernel)
  have h8 : yl 8=[1,2,3,4,9,8,15,14] := append_checked h7 14 (by decide) (by decide) (by decide +kernel)
  have h9 : yl 9=[1,2,3,4,9,8,15,14,5] := append_checked h8 5 (by decide) (by decide) (by decide +kernel)
  have h10 : yl 10=[1,2,3,4,9,8,15,14,5,6] := append_checked h9 6 (by decide) (by decide) (by decide +kernel)
  have h11 : yl 11=[1,2,3,4,9,8,15,14,5,6,25] := append_checked h10 25 (by decide) (by decide) (by decide +kernel)
  have h12 : yl 12=[1,2,3,4,9,8,15,14,5,6,25,12] := append_checked h11 12 (by decide) (by decide) (by decide +kernel)
  have h13 : yl 13=[1,2,3,4,9,8,15,14,5,6,25,12,35] := append_checked h12 35 (by decide) (by decide) (by decide +kernel)
  have h14 : yl 14=[1,2,3,4,9,8,15,14,5,6,25,12,35,16] := append_checked h13 16 (by decide) (by decide) (by decide +kernel)
  have h15 : yl 15=[1,2,3,4,9,8,15,14,5,6,25,12,35,16,7] := append_checked h14 7 (by decide) (by decide) (by decide +kernel)
  exact h15

lemma prefix_at {i : ℕ} (hi : 1 ≤ i) (le : i ≤ 15) :
    a i = ([1,2,3,4,9,8,15,14,5,6,25,12,35,16,7] : List ℕ).getD (i-1) 0 := by
  have h : ∀ m : ℕ,i ≤ m → (yl m).getD (i-1) 0=a i := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base =>
      obtain ⟨v,e⟩ : ∃ v,i=v+1 := ⟨i-1,by omega⟩
      subst i
      exact last _
    | succ m _ ih =>
      rw [yl,List.getD_append _ _ _ _ (by rw [length_yl];omega)]
      exact ih
  rw [←prefix15]
  exact (h 15 le).symm

theorem seed_prime_order {p q i j : ℕ} (pp : p.Prime) (qq : q.Prime) (lt : p<q) (sm : p≤7)
    (pi : 1 ≤ i) (pj : 1 ≤ j) (x : a i=p) (y : a j=q) : i<j := by
  have a1 : ∃ r : ℕ,1 ≤ r ∧ r ≤ 15 ∧ a r=p := by
    have options : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      have test : ∀ r : Fin 8,r.val.Prime → r.val=2 ∨ r.val=3 ∨ r.val=5 ∨ r.val=7 := by decide
      exact test ⟨p,by omega⟩ pp
    rcases options with h|h|h|h
    · refine ⟨2,by decide,by decide,?_⟩
      rw [h,prefix_at (by decide) (by decide)]
      rfl
    · refine ⟨3,by decide,by decide,?_⟩
      rw [h,prefix_at (by decide) (by decide)]
      rfl
    · refine ⟨9,by decide,by decide,?_⟩
      rw [h,prefix_at (by decide) (by decide)]
      rfl
    · refine ⟨15,by decide,by decide,?_⟩
      rw [h,prefix_at (by decide) (by decide)]
      rfl
  obtain ⟨r,rp,rl,eq⟩ := a1
  have small : i ≤ 15 := (unique_position pi rp (x.trans eq.symm)).le.trans rl
  by_contra! rev
  have bd := rev.trans small
  rw [prefix_at pi small] at x
  rw [prefix_at pj bd] at y
  let data := ([1,2,3,4,9,8,15,14,5,6,25,12,35,16,7] : List ℕ)
  have checked : ∀ a b : Fin 15,
      (data.getD a.val 0).Prime → (data.getD b.val 0).Prime →
      data.getD a.val 0 < data.getD b.val 0 → a.val < b.val := by
    unfold data
    decide +kernel
  have e := checked ⟨i-1,by omega⟩ ⟨j-1,by omega⟩
  change (data.getD (i-1) 0).Prime → (data.getD (j-1) 0).Prime →
    data.getD (i-1) 0 < data.getD (j-1) 0 → i-1 < j-1 at e
  unfold data at e
  rw [x,y] at e
  have := e pp qq lt
  omega

lemma first_step_before {p q j : ℕ} (pp : p.Prime) (qq : q.Prime)
    (lt : p<q) (high : 7<p) (pj : 1 ≤ j) (value : a j=q) :
    ∃ t : ℕ, t+6 < j ∧ p ∣ a (t+4) ∧ ∀ i : ℕ,1 ≤ i → i < t+4 → ¬p ∣ a i := by
  have bound : 4 ≤ j := not_seed (by omega : 3 < q) pj (by rw [value])
  obtain ⟨n,e⟩ : ∃ n,j=n+4 := ⟨j-4,by omega⟩
  subst j
  have share : q ∣ a (n+2) := power_incoming (j:=1) qq (by rw [pow_one];exact value)
  obtain ⟨k,lk,hi,past⟩ := first_order pp qq lt (by omega : 1 ≤ n+2) share
  obtain ⟨i,li,h,dv,fresh⟩ := early_multiple lk past
  have start : 4 ≤ i := not_seed (by omega) li dv
  obtain ⟨t,ht⟩ : ∃ t,i=t+4 := ⟨i-4,by omega⟩
  subst i
  exact ⟨t,by omega,dv,fresh⟩

theorem ordered_prime_terms
    (h : ∀ p n : ℕ, p.Prime → 7<p → p ∣ a (n+4) →
      (∀ i : ℕ, 1 ≤ i → i < n+4 → ¬p ∣ a i) →
      ∀ r : ℕ,r.Prime → r < p → a (n+4)=r*p →
        r ∣ a (n+6) → (a (n+6)).Coprime (a (n+3)))
    {p q i j : ℕ} (pp : p.Prime) (qq : q.Prime)
    (lt : p<q) (pi : 1 ≤ i) (pj : 1 ≤ j) (x : a i=p) (y : a j=q) : i < j := by
  by_cases high : 7<p
  · obtain ⟨t,hj,dv,fresh⟩ := first_step_before pp qq lt high pj y
    have eq := no_delay_if_clear pp dv fresh (h p t pp high dv fresh)
    have e := unique_position pi (by omega : 1 ≤ t+6) (x.trans eq.symm)
    omega
  · exact seed_prime_order pp qq lt (by omega) pi pj x y

lemma absent_before {i t v : ℕ} (e : a i=v) (small : t < i) :
    v ∉ yl t := by
  intro hit
  obtain ⟨r,hr,rt,val⟩ := (mem_yl _ _).mp hit
  exact no_repeat hr (rt.trans_lt small) (val.trans e.symm)

lemma exit_bound {p j i k : ℕ} (hp : p.Prime) (hj : 0 < j)
    (x : a i=p^j) (active : p ∣ a (k+2)) (before : k+4 < i) :
    a (k+4) < p^j := by
  have e := next_power_barrier hp hj active (absent_before x (by omega : k+3 < i))
  exact lt_of_le_of_ne e (fun f => no_repeat (by omega) before (f.trans x.symm))

lemma multiply_forced {p q n j m : ℕ}
    (hq : q.Prime) (eq : a (n+4)=q^j)
    (clear : ¬ p ∣ a (n+3)) (sq : q ∣ m) (small : m < q^j)
    (factors : ∀ r : ℕ,r.Prime → r ∣ m → r=p ∨ r=q) :
    m ∈ yl (n+3) := by
  have anchor := power_incoming hq eq
  have no : ¬ q ∣ a (n+3) := hq.coprime_iff_not_dvd.mp
    ((next_shape n).2.2.of_dvd_left anchor)
  have free : m.Coprime (a (n+3)) := by
    apply Nat.coprime_of_dvd
    intro r pr div
    rcases factors r pr div with rfl|rfl
    · exact clear
    · exact no
  by_contra miss
  have h := least n m miss (common_factor hq sq anchor (positive _)) free
  exact small.not_ge (eq ▸ h)

lemma power_late {p j t : ℕ} (pp : p.Prime) (hj : 2 ≤ j) (tpos : 1 ≤ t) (y : a t=p^j) :
    4 ≤ t := by
  by_contra! low
  have big : 2^2 ≤ p^j := (Nat.pow_le_pow_left pp.two_le 2).trans
    (Nat.pow_le_pow_right pp.pos hj)
  rw [seed_value tpos (by omega)] at y
  omega

lemma blocked_exit {p j n i : ℕ}
    (pr : p.Prime) (hj : 2 ≤ j) (x : a i=p^j) (late : n+4 < i) (blocked : p ∣ a (n+3)) :
    a (n+5) ≤ p^j :=
  next_power_barrier (n:=n+1) pr (by omega : 0 < j) blocked
    (absent_before x (by omega : n+1+3 < i))

lemma swap_before {n i p q b : ℕ} (pp : p.Prime) (lt : p<q)
    (taller : p < b) (src : a (n+4)=q*b)
    (anchor : 1 < Nat.gcd b (a (n+2))) (unblocked : ¬p ∣ a (n+3))
    (late : n+5 < i) (missing : a i=p^2) :
    ∃ k : ℕ,k+4 < n+4 ∧ a (k+4)=p*b ∧ ¬p ∣ a (k+2) ∧
      1 < Nat.gcd b (a (k+2)) ∧ a (k+6)<p^2 := by
  have cop := (rule n).2.2
  rw [src] at cop
  obtain ⟨r,pr,g⟩ := Nat.exists_prime_and_dvd anchor.ne'
  have old := g.trans (Nat.gcd_dvd_right _ _)
  have rb := g.trans (Nat.gcd_dvd_left _ _)
  have free := (pp.coprime_iff_not_dvd.mpr unblocked).mul_left
    (cop.of_dvd_left (dvd_mul_left b q))
  have pb : 0 < b := pp.pos.trans taller
  have mem : p*b ∈ yl (n+3) := by
    by_contra unused
    have e := least n _ unused (common_factor pr (rb.trans (dvd_mul_left _ p)) old (positive _)) free
    rw [src] at e
    exact (Nat.mul_lt_mul_of_pos_right lt pb).not_ge e
  obtain ⟨s,lo,time,eq⟩ := (mem_yl _ _).mp mem
  have less : p^2 < p*b := by rw [pow_two];exact Nat.mul_lt_mul_of_pos_left taller pp.pos
  have large : 4 ≤ s := by
    by_contra! sm
    rw [seed_value lo (by omega)] at eq
    have sq := Nat.pow_le_pow_left pp.two_le 2
    omega
  obtain ⟨k,hk⟩ : ∃ k,s=k+4 := ⟨s-4,by omega⟩
  subst s
  have nopr : ¬p ∣ a (k+2) := by
    intro h
    have f := exit_bound pp (by decide : 0<2) missing h (by omega)
    omega
  have act : p ∣ a (k+4) := by rw [eq];exact dvd_mul_right _ _
  refine ⟨k,by omega,eq,nopr,?_,exit_bound (k:=k+2) pp (by decide : 0<2) missing act (by omega)⟩
  obtain ⟨v,pv,dg⟩ := Nat.exists_prime_and_dvd (rule k).2.1.ne'
  have u := dg.trans (Nat.gcd_dvd_left _ _)
  have w := dg.trans (Nat.gcd_dvd_right _ _)
  rw [eq] at u
  rcases pv.dvd_mul.mp u with z|z
  · rw [(Nat.prime_dvd_prime_iff_eq pv pp).mp z] at w
    exact (nopr w).elim
  · exact common_factor pv z w (positive _)

lemma mixed_available {p q n j x y : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (endp : a (n+4)=q^j) (clear : ¬p ∣ a (n+3))
    (hx : 0<x) (hy : 0<y) (sum : x+y=j) :
    p^x*q^y ∈ yl (n+3) := by
  have small : p^x*q^y < q^j := by
    rw [←sum,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left lt hx.ne') (pow_pos hq.pos _)
  have qd : q ∣ p^x*q^y := (dvd_pow_self _ hy.ne').trans (dvd_mul_left _ _)
  apply multiply_forced hq endp clear qd small
  intro r pr dv
  rcases pr.dvd_mul.mp dv with u|u
  · exact .inl ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow u))
  · exact .inr ((Nat.prime_dvd_prime_iff_eq pr hq).mp (pr.dvd_of_dvd_pow u))

lemma mixed_present {p q n j i x y : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (late : n+4 < i) (e : a i=p^j) (endp : a (n+4)=q^j)
    (present : p^x*q^y ∈ yl (n+3)) (hx : 0<x) (hy : 0<y) (sum : x+y=j) :
    ∃ k : ℕ, k+6 < n+4 ∧ a (k+4)=p^x*q^y ∧ q ∣ a (k+2) ∧
      ¬p ∣ a (k+2) ∧ a (k+6)<p^j := by
  let m := p^x*q^y
  have big : p^j < m := by
    unfold m
    rw [←sum,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt hy.ne') (pow_pos hp.pos _)
  have pd : p ∣ m := (dvd_pow_self p hx.ne').trans (dvd_mul_right _ _)
  have qd : q ∣ m := (dvd_pow_self q hy.ne').trans (dvd_mul_left _ _)
  have fac (r : ℕ) (pr : r.Prime) (divide : r ∣ m) : r=p ∨ r=q := by
    rcases pr.dvd_mul.mp divide with u|u
    · exact .inl ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow u))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq pr hq).mp (pr.dvd_of_dvd_pow u))
  have hj : 0<j := by omega
  have mem : m ∈ yl (n+3) := present
  obtain ⟨r,lr,rr,val⟩ := (mem_yl _ _).mp mem
  have h4 : 4 ≤ r := by
    by_contra! bad
    rw [seed_value lr (by omega)] at val
    have lb : 2^2 ≤ p^j := (Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.pow_le_pow_right hp.pos (by omega))
    omega
  obtain ⟨k,hk⟩ : ∃ k,r=k+4 := ⟨r-4,by omega⟩
  subst r
  have cross : ¬p ∣ a (k+2) := by
    intro h
    have b := exit_bound hp hj e h (by omega)
    omega
  have same : q ∣ a (k+2) := by
    obtain ⟨s,pr,div⟩ := Nat.exists_prime_and_dvd (rule k).2.1.ne'
    have h := div.trans (Nat.gcd_dvd_left _ _)
    have f := div.trans (Nat.gcd_dvd_right _ _)
    rw [val] at h
    rcases fac s pr h with rfl|rfl
    · exact (cross f).elim
    · exact f
  have act : p ∣ a (k+4) := val.symm ▸ pd
  have dist : k+6 < n+4 := by
    have prior : ¬q ∣ a (n+3) :=
      hq.coprime_iff_not_dvd.mp ((next_shape n).2.2.of_dvd_left (power_incoming hq endp))
    have u : k+4 ≠ n+3 := by
      intro eq
      apply prior
      rw [←eq,val]
      exact (dvd_pow_self q hy.ne').trans (dvd_mul_left _ _)
    by_contra! fail
    have eq : k+4 = n+2 := by omega
    rw [eq] at act
    have bad := exit_bound hp hj e act late
    rw [endp] at bad
    exact (Nat.pow_lt_pow_left lt hj.ne').not_ge bad.le
  have drop : a (k+6)<p^j := exit_bound (k:=k+2) hp hj e act (by omega)
  exact ⟨k,dist,val,same,cross,drop⟩

/-- At first entry of a prime above seven, the possible smaller winner
two steps later cannot be released by a change of the blocking term. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 7<p → p ∣ a (n+4) →
    (∀ i : ℕ,1 ≤ i → i < n+4 → ¬p ∣ a i) →
    ∀ r : ℕ,r.Prime → r < p → a (n+4)=r*p →
      r ∣ a (n+6) → (a (n+6)).Coprime (a (n+3))

/-- If an earlier mixed term was actually blocked, the next step after
q^j overshoots p^j. This needs no estimate if all mixed terms are present. -/
def H2 : Prop :=
  ∀ k j n : ℕ,1 ≤ k → 2 ≤ j →
    let p := pr k
    let q := pr (k+1)
    a (n+4)=q^j → p ∣ a (n+3) →
    (∃ x y : ℕ,0<x ∧ 0<y ∧ x+y=j ∧ p^x*q^y ∉ yl (n+3)) → p^j < a (n+5)

/-- At higher degrees, not all mixed monomials can be entered from q
alone and leave below p^j. This condition only tests mixed terms. -/
def H3 : Prop :=
  ∀ k j : ℕ,1 ≤ k → 3 ≤ j →
    let p := pr k
    let q := pr (k+1)
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x+y=j ∧
      ∀ t : ℕ,a (t+4)=p^x*q^y → q ∣ a (t+2) → ¬p ∣ a (t+2) → p^j ≤ a (t+6)

/-- In the remaining square case seek an earlier q*b, b>p, selected
via b while p is unblocked. The companion p*b either entered via p
or is followed two steps later by a value at least p^2. -/
def H4 : Prop :=
  ∀ k m n : ℕ, 1 ≤ k →
    let p := pr k
    let q := pr (k+1)
    m+6 < n+4 → a (n+4)=q^2 →
    a (m+4)=p*q → q ∣ a (m+2) → ¬p ∣ a (m+2) → a (m+6)<p^2 →
    ∃ s b : ℕ,s+4 < n+4 ∧ p < b ∧ a (s+4)=q*b ∧
      1 < Nat.gcd b (a (s+2)) ∧ ¬p ∣ a (s+3) ∧
      ∀ r : ℕ,r+4 < s+4 → a (r+4)=p*b → ¬p ∣ a (r+2) →
        1 < Nat.gcd b (a (r+2)) → p^2 ≤ a (r+6)

lemma higher_comparison (block : H2) (mixed : H3) (squares : H4)
    (k j i t : ℕ) (low : 1 ≤ k) (degree : 2 ≤ j) (pt : 1 ≤ t)
    (x : a i=pr k^j) (y : a t=pr (k+1)^j) : i < t := by
  let p := pr k
  let q := pr (k+1)
  have pp : p.Prime := Nat.prime_nth_prime _
  have qq : q.Prime := Nat.prime_nth_prime _
  have lt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show k-1 < k+1-1 by omega)
  have start := power_late qq degree pt y
  obtain ⟨n,rfl⟩ : ∃ n,t=n+4 := ⟨t-4,by omega⟩
  by_contra! bad
  have strict : n+4 < i := by
    apply lt_of_le_of_ne bad
    intro eq
    subst i
    have a0 : p^j < q^j := Nat.pow_lt_pow_left lt (by omega)
    exact a0.ne (x.symm.trans y)
  have present (u v : ℕ) (pu : 0<u) (pv : 0<v) (e : u+v=j) :
      p^u*q^v ∈ yl (n+3) := by
    by_cases blocked : p ∣ a (n+3)
    · by_contra notin
      have fail := block k j n low degree y blocked ⟨u,v,pu,pv,e,notin⟩
      exact fail.not_ge (blocked_exit pp degree x strict blocked)
    · exact mixed_available pp qq lt y blocked pu pv e
  have chain := fun u v (pu : 0<u) (pv : 0<v) (e : u+v=j) =>
    mixed_present pp qq lt strict x y (present u v pu pv e) pu pv e
  rcases lt_or_eq_of_le degree with high|eq
  · obtain ⟨u,v,pu,pv,e,h⟩ := mixed k j low high
    obtain ⟨s,_,val,incoming,cross,fall⟩ := chain u v pu pv e
    exact fall.not_ge (h s val incoming cross)
  · subst j
    obtain ⟨m,early,val,incoming,cross,fall⟩ := chain 1 1 (by decide) (by decide) rfl
    rw [pow_one,pow_one] at val
    obtain ⟨s,b,site,gt,src,anchor,free,ok⟩ :=
      squares k m n low early y val incoming cross fall
    have later : s+5 < i := by omega
    obtain ⟨r,order,prod,no,g,small⟩ := swap_before pp lt gt src anchor free later x
    exact small.not_ge (ok r order prod no g)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a253609_R1.H3 := by
  intro first block mixed squares j k i t hj hk hi ht x y
  rcases lt_or_eq_of_le hj with d|d
  · exact higher_comparison block mixed squares k j i t hk d ht x y
  · subst j
    rw [pow_one] at x y
    have lt : pr k < pr (k+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (show k-1 < k+1-1 by omega)
    exact ordered_prime_terms first (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) lt hi ht x y

end OMA.R_oeis_a253609_R1_H3_R1

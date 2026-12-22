import OMAStatements.S_oeis_a393710

/-!
# How frequently a square plus a product has few ordered representations

Clark Kimberling's sequence counts triples of positive integers x < y < z
with x² + yz = n. He conjectured that each fixed count occurs only finitely
often, and specified the last occurrences of zero and one.

A simple square root modulo p lifts to every positive power of p. For
n > 2(p^h)² the first h prime powers give distinct middle coordinates.
The sequence therefore tends to infinity on every progression whose
common residue is a nonzero square modulo an odd prime. A CRT sieve proves
that, for every t, the set where the count is at most t has natural density
zero. High prime-power divisibility gives an independent lower bound,
which also works for composite bases.

For the two exact thresholds the finite window, square case and
multiple-of-four case come from @Mapika's merged A393710.R1, PR #74334.
The catalog statement is by @darealpandaboi. The source of the conjectures
is https://oeis.org/A393710 . @thehalvo's desk notes supply separate
near-square restrictions and a larger checked window. They also discuss
an analytic route from Pollack's work on small split primes.
-/


namespace A393710

/-- Lift a nonzero square root at an odd prime, keeping the initial
residue and certifying each lifted root by integer divisibility. -/
theorem lift_square {p : ℕ} [Fact p.Prime] (n : ℕ) (r : ZMod p)
    (root : r^2=n) (simple : 2*r≠0) (j : ℕ) :
    ∃ u : ℤ, (u : ZMod p)=r ∧ (p : ℤ)^(j+1) ∣ u^2-n := by
  induction j with
  | zero =>
    refine ⟨(r.val : ℤ),by simp,?_⟩
    rw [pow_one,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val,root,sub_self]
  | succ j ih =>
    obtain ⟨u,same,c,err⟩ := ih
    let L : ℤ := (p : ℤ)^(j+1)
    change u^2-n = L*c at err
    have zeroL : (L : ZMod p)=0 := by simp [L,pow_succ]
    let slope : ℤ := 2*u
    have unit : (slope : ZMod p)≠0 := by dsimp [slope]; push_cast; rwa [same]
    let k := (-(c : ZMod p)/(slope : ZMod p)).val
    have step : (k : ZMod p)*(slope : ZMod p) = -c := by
      dsimp [k]; rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ unit]
    have vanish : (p : ℤ) ∣ c + (k:ℤ)*slope + L*(k:ℤ)^2 := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [step,zeroL]; ring
    obtain ⟨v,hv⟩ := vanish
    refine ⟨u+L*k,by push_cast; rw [zeroL,zero_mul,add_zero,same],v,?_⟩
    rw [pow_succ (p:ℤ) (j+1)]
    change (u+L*k)^2-n=(L*p)*v
    calc
      _ = (u^2-n)+L*((k:ℤ)*slope+L*(k:ℤ)^2) := by dsimp [slope]; ring
      _ = L*(c+(k:ℤ)*slope+L*(k:ℤ)^2) := by rw [err]; ring
      _ = _ := by rw [hv]; ring

/-- Each positive prime power supplies a different middle coordinate y. -/
theorem prime_power_triple {p n : ℕ} (prime : p.Prime) (odd : 2<p)
    (r : ZMod p) (nz : r≠0) (root : r^2=n) (j : ℕ)
    (large : 2*(p^(j+1))^2 < n) :
    ∃ x z : ℕ, 0<x ∧ x < p^(j+1) ∧ p^(j+1) < z ∧ x^2+p^(j+1)*z=n := by
  letI : Fact p.Prime := ⟨prime⟩
  let d := p^(j+1)
  have dpos : 0<d := pow_pos prime.pos _
  letI : NeZero d := ⟨dpos.ne'⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (Nat.le_of_dvd (by decide) dvd).not_gt odd
  obtain ⟨u,ur,du⟩ := lift_square n r root (mul_ne_zero two nz) j
  have mod : ((u : ZMod d)^2)=(n:ZMod d) := by
    have div : (d:ℤ) ∣ u^2-n := by simpa [d] using du
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
    push_cast at zero
    exact sub_eq_zero.mp zero
  let x := (u : ZMod d).val
  have bound : x<d := ZMod.val_lt _
  have sq : x^2 ≡ n [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    push_cast
    simpa only [x,ZMod.natCast_zmod_val] using mod)
  have xpos : 0<x := by
    by_contra! h
    have xzero : x=0 := by omega
    have a : 0 ≡ n [MOD d] := by simpa [xzero] using sq
    have dn := Nat.modEq_zero_iff_dvd.mp a.symm
    have pn := (dvd_pow_self p (by omega : j+1≠0)).trans dn
    exact (pow_ne_zero 2 nz) (root.trans ((ZMod.natCast_eq_zero_iff ..).mpr pn))
  have xle : x^2≤d^2 := Nat.pow_le_pow_left bound.le _
  have le : x^2≤n := by change 2*d^2<n at large; omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' le).mp sq
  have sum : x^2+d*z=n := by omega
  have zbig : d<z := by
    by_contra! h
    have v := Nat.mul_le_mul_left d h
    change 2*d^2<n at large
    nlinarith only [v,sum,large,xle]
  exact ⟨x,z,xpos,bound,zbig,sum⟩

end A393710

namespace A393710
open OMA.S_oeis_a393710

/-- If n is a nonzero square modulo an odd prime p, then every one of the
first h positive powers of p gives a triple once n exceeds 2(p^h)^2. -/
theorem local_count {p n : ℕ} (prime : p.Prime) (odd : 2<p)
    (r : ZMod p) (nz : r≠0) (root : r^2=n) (h : ℕ)
    (large : 2*(p^h)^2<n) : h≤a n := by
  classical
  have witness (i : Fin h) : ∃ x z : ℕ, 0<x ∧ x<p^(i.val+1) ∧ p^(i.val+1)<z ∧
      x^2+p^(i.val+1)*z=n := by
    apply prime_power_triple prime odd r nz root i.val
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right prime.pos i.isLt) 2)).trans_lt large
  choose x z cert using witness
  let code (i : Fin h) : ℕ × ℕ × ℕ := (x i,p^(i.val+1),z i)
  have unique : Function.Injective code := by
    intro i j eq
    have mid : p^(i.val+1)=p^(j.val+1) := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) eq
    exact Fin.ext (Nat.add_right_cancel ((pow_right_inj₀ prime.pos prime.ne_one).mp mid))
  let V := ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ t.1^2+t.2.1*t.2.2=n))
  have subset : Finset.univ.map (⟨code,unique⟩ : Fin h ↪ ℕ × ℕ × ℕ) ⊆ V := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨xp,xy,yz,sum⟩ := cert i
    have zle : z i ≤ n := (Nat.le_mul_of_pos_left _ (pow_pos prime.pos (i.val+1))).trans (by omega)
    simp only [V,code,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    change ((1≤x i ∧ x i≤n) ∧ (1≤p^(i.val+1) ∧ p^(i.val+1)≤n) ∧ (1≤z i ∧ z i≤n)) ∧ _
    exact ⟨⟨⟨xp,by omega⟩,⟨by omega,by omega⟩,⟨by omega,zle⟩⟩,xy,yz,sum⟩
  simpa only [V,a,Finset.card_map,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card subset

/-- On every admissible residue class the complete sequence tends to infinity. -/
theorem progression_growth {p : ℕ} (prime : p.Prime) (odd : 2<p) (r : ZMod p) (nz : r≠0)
    (b : ℕ) (hb : r^2=(b:ZMod p)) :
    Filter.Tendsto (fun k : ℕ => a (p*k+b)) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro h
  apply Filter.eventually_atTop.mpr
  refine ⟨2*(p^h)^2+1,?_⟩
  intro k hk
  refine local_count (n:=p*k+b) prime odd r nz ?_ h ?_
  · simpa using hb
  · have hk' : k≤p*k := Nat.le_mul_of_pos_left k prime.pos
    omega

end A393710

namespace A393710
open OMA.S_oeis_a393710

/-- At least (p-1)/2 classes modulo p have a nonzero square root. The selected
representatives are 1,...,(p-1)/2, with pairwise distinct squares. -/
theorem square_residues (p : ℕ) (prime : p.Prime) (large : 5≤p) :
    ∃ good : Finset (ZMod p), good.card=(p-1)/2 ∧
      ∀ v ∈ good, ∃ r : ZMod p, r≠0 ∧ r^2=v := by
  let : Fact p.Prime := ⟨prime⟩
  classical
  let I := Fin ((p-1)/2)
  let rep (i : I) := i.val+1
  let value (i : I) := (rep i : ZMod p)^2
  have pos (i : I) : 0<rep i := Nat.succ_pos _
  have small (i : I) : 2*rep i<p := by have := i.isLt; dsimp [rep]; omega
  have unit (j : ℕ) (lo : 0<j) (hi : j<p) : (j:ZMod p)≠0 :=
    fun hz => hi.not_ge (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff ..).mp hz))
  have inj : Function.Injective value := by
    intro i j h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with same|opp
    · have mod := (ZMod.natCast_eq_natCast_iff ..).mp same
      change rep i%p=rep j%p at mod
      rw [Nat.mod_eq_of_lt (by have := small i; omega : rep i<p),
          Nat.mod_eq_of_lt (by have := small j; omega : rep j<p)] at mod
      exact Fin.ext (Nat.add_right_cancel mod)
    · have zero : ((rep i+rep j : ℕ):ZMod p)=0 := by push_cast; rw [opp,neg_add_cancel]
      exact (unit _ (by have := pos i; omega) (by have := small i; have := small j; omega) zero).elim
  let good := Finset.univ.map (⟨value,inj⟩ : I ↪ ZMod p)
  refine ⟨good,by simp [good,I],?_⟩
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
  exact ⟨(rep i : ZMod p),unit _ (pos i) (by have := small i; omega),rfl⟩

theorem bounded_value_block (t R : ℕ) (pos : 0<R) :
    ∃ M C : ℕ, ∃ bad : Finset (ZMod M), 0<M ∧ R.Coprime M ∧
      5*bad.card≤4*M ∧ ∀ n : ℕ, C≤n → a n≤t → (n:ZMod M) ∈ bad := by
  classical
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (max (R+1) 5)
  have enough : 5≤p := (le_max_right ..).trans large
  have above : R<p := (le_max_left ..).trans large
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨good,card,members⟩ := square_residues p prime enough
  have cop : p.Coprime R := prime.coprime_iff_not_dvd.mpr (fun h => above.not_ge (Nat.le_of_dvd pos h))
  refine ⟨p,2*(p^(t+1))^2+1,goodᶜ,prime.pos,cop.symm,?_,?_⟩
  · have count := Finset.card_compl_add_card good
    rw [ZMod.card,card] at count
    omega
  · intro n large bound
    apply Finset.mem_compl.mpr
    intro mem
    obtain ⟨r,nz,rr⟩ := members _ mem
    have := local_count prime (by omega) r nz rr (t+1) (by omega)
    omega

end A393710

namespace A393710
open OMA.S_oeis_a393710
open Classical

section Sieve

variable (E : ℕ → Prop)
variable (blocks : ∀ R : ℕ, 0<R →
    ∃ M C : ℕ, ∃ bad : Finset (ZMod M), 0<M ∧ R.Coprime M ∧
      5*bad.card ≤ 4*M ∧ ∀ n : ℕ, C ≤ n → E n → (n:ZMod M) ∈ bad)
include blocks

/-- A finite sieve of k disjoint prime blocks confines every sufficiently large exception
to at most (4/5)^k of the residue classes of a single modulus. -/
theorem sieve_modulus (k : ℕ) : ∃ M C : ℕ, ∃ bad : Finset (ZMod M),
    0 < M ∧ 5^k*bad.card ≤ 4^k*M ∧
    ∀ n : ℕ, C ≤ n → E n → (n : ZMod M) ∈ bad := by
  classical
  induction k with
  | zero =>
    exact ⟨1,0,Finset.univ,by decide,by simp,fun _ _ _ => Finset.mem_univ _⟩
  | succ k ih =>
    obtain ⟨M,C,bad,Mpos,bound,covers⟩ := ih
    obtain ⟨P,D,other,positive,cop,count,coverOther⟩ := blocks M Mpos
    let e := ZMod.chineseRemainder cop
    let both := (bad ×ˢ other).map e.symm.toEquiv.toEmbedding
    refine ⟨M*P,max C D,both,Nat.mul_pos Mpos positive,?_,?_⟩
    · have H := Nat.mul_le_mul bound count
      simpa only [both,Finset.card_map,Finset.card_product,pow_succ,mul_assoc,mul_left_comm,mul_comm] using H
    · intro n large exc
      apply Finset.mem_map.mpr
      refine ⟨((n : ZMod M),(n : ZMod P)),Finset.mem_product.mpr
        ⟨covers n ((le_max_left ..).trans large) exc,coverOther n ((le_max_right ..).trans large) exc⟩,?_⟩
      change e.symm ((n : ZMod M),(n : ZMod P))=(n : ZMod (M*P))
      apply e.injective
      rw [e.apply_symm_apply,map_natCast]
      rfl

/-- A bound for the exceptional count with an additive constant independent of x. -/
theorem sieve_count (k : ℕ) : ∃ B : ℕ, ∀ x : ℕ,
    5^k*(((Finset.range x).filter (fun n => E n)).card) ≤ 4^k*x+B := by
  classical
  obtain ⟨M,C,bad,Mpos,bound,covers⟩ := sieve_modulus E blocks k
  let : NeZero M := ⟨Mpos.ne'⟩
  refine ⟨5^k*(C+bad.card),?_⟩
  intro x
  let A := (Finset.range x).filter (fun n => E n)
  let early := A.filter (fun n => n < C)
  let late := A.filter (fun n => ¬ n < C)
  have total : (((Finset.range x).filter (fun n => E n)).card)=early.card+late.card := by
    exact (Finset.card_filter_add_card_filter_not ..).symm
  have first : early.card ≤ C := by
    exact (Finset.card_le_card (show early ⊆ Finset.range C from fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans_eq (Finset.card_range _)
  let box := bad ×ˢ (Finset.range (x/M+1))
  let code (n : ℕ) := ((n : ZMod M),n/M)
  have membership (n : ℕ) (hn : n ∈ late) : code n ∈ box := by
    obtain ⟨a,small⟩ := Finset.mem_filter.mp hn
    obtain ⟨range,exc⟩ := Finset.mem_filter.mp a
    have less := Finset.mem_range.mp range
    exact Finset.mem_product.mpr ⟨covers n (by omega) exc,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right less.le))⟩
  have unique : Function.Injective code := by
    intro a b eq
    have E := (ZMod.natCast_eq_natCast_iff a b M).mp (congrArg Prod.fst eq)
    have Q : a/M=b/M := congrArg Prod.snd eq
    change a%M=b%M at E
    have A := Nat.mod_add_div a M
    have B := Nat.mod_add_div b M
    rw [Q,E] at A
    omega
  have last : late.card ≤ bad.card*(x/M+1) := by
    have sub : late.map (⟨code,unique⟩ : ℕ ↪ ZMod M × ℕ) ⊆ box := by
      intro t ht
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp ht
      exact membership _ hn
    simpa only [box,Finset.card_map,Finset.card_product,Finset.card_range] using Finset.card_le_card sub
  have quotient : 5^k*bad.card*(x/M) ≤ 4^k*x := by
    calc
      _ ≤ 4^k*M*(x/M) := Nat.mul_le_mul_right _ bound
      _ = 4^k*(x/M*M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  rw [total]
  calc
    _ ≤ 5^k*(C+bad.card*(x/M+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add first last)
    _ = 5^k*bad.card*(x/M)+5^k*(C+bad.card) := by ring
    _ ≤ _ := Nat.add_le_add_right quotient _

/-- In the tail the proportion of exceptions is at most 1/d, for every
positive denominator d. This formulation uses only natural numbers. -/
theorem exception_fraction (d : ℕ) : ∃ N : ℕ, ∀ x : ℕ, N ≤ x → d*(((Finset.range x).filter (fun n => E n)).card) ≤ x := by
  have power (i : ℕ) : (i+1)*4^(4*i) ≤ 5^(4*i) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, pow_add]
      calc
        _ ≤ ((i+1)*4^(4*i))*5^4 := by
          have h : (i+1+1)*4^4 ≤ (i+1)*5^4 := by omega
          simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (4^(4*i)) h
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  let k := 4*d
  have gap : d*4^k+1 ≤ 5^k := by
    have h := power d
    change (d+1)*4^k ≤ 5^k at h
    rw [Nat.add_mul,one_mul] at h
    have pos : 0 < 4^k := by positivity
    omega
  obtain ⟨B,h⟩ := sieve_count E blocks k
  refine ⟨d*B,?_⟩
  intro x large
  apply Nat.le_of_mul_le_mul_left (c:=5^k) _ (by positivity)
  calc
    5^k*(d*(((Finset.range x).filter (fun n => E n)).card)) = d*(5^k*(((Finset.range x).filter (fun n => E n)).card)) := by ring
    _ ≤ d*(4^k*x+B) := Nat.mul_le_mul_left d (h x)
    _ ≤ (d*4^k+1)*x := by rw [Nat.mul_add,Nat.add_mul,one_mul,mul_assoc]; omega
    _ ≤ _ := Nat.mul_le_mul_right x gap

/-- The exceptional set has natural density zero. Here the
numerator counts exceptions in [0,x). -/
theorem exceptions_density_zero : Filter.Tendsto
    (fun x : ℕ => ((((Finset.range x).filter (fun n => E n)).card) : ℝ)/(x : ℝ)) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have threshold : 1 < (d : ℝ)*ε := (div_lt_iff₀ pos).mp hd
  obtain ⟨N,h⟩ := exception_fraction E blocks d
  refine ⟨max N 1,?_⟩
  intro x hx
  have positive : 0 < x := (le_max_right ..).trans hx
  have xreal : (0 : ℝ) < x := by exact_mod_cast positive
  have dreal : (0 : ℝ) < d := (lt_trans (one_div_pos.mpr pos) hd)
  have limBound : (d : ℝ)*(((Finset.range x).filter (fun n => E n)).card) ≤ x := by
    exact_mod_cast h x ((le_max_left ..).trans hx)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xreal).mpr
  apply lt_of_mul_lt_mul_left (a:=(d : ℝ)) _ dreal.le
  calc
    (d : ℝ)*(((Finset.range x).filter (fun n => E n)).card) ≤ x := limBound
    _ < ((d : ℝ)*ε)*x := by simpa using mul_lt_mul_of_pos_right threshold xreal
    _ = _ := by ring

end Sieve

/-- For every fixed bound t, inputs having at most t representations have natural density zero. -/
theorem bounded_count_density_zero (t : ℕ) : Filter.Tendsto
    (fun x : ℕ => ((((Finset.range x).filter (fun n => a n≤t)).card) : ℝ)/(x : ℝ)) Filter.atTop (nhds 0) :=
  by
    convert exceptions_density_zero (fun n : ℕ => a n≤t) (bounded_value_block t) using 1
    funext x
    congr 2
    apply congrArg Finset.card
    ext n
    simp only [Finset.mem_filter]

end A393710

/-! Counts, the square case, and the finite window from the merged reduction
A393710.R1 (PR #74334). The modular witnesses and their exact bounds are due to @Mapika.
The inline finite sets below use only Mathlib and the catalog definition. -/

namespace A393710Prior
open OMA.S_oeis_a393710

theorem mem_pairs {n x y : ℕ} : (x,y)∈((Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 n.sqrt).filter (fun p => p.1<p.2 ∧ p.1^2+p.2^2<n ∧ p.1^2 ≡ n [MOD p.2])) ↔
    0<x ∧ x<y ∧ x^2+y^2<n ∧ x^2 ≡ n [MOD y] := by
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,_⟩,h⟩
    exact ⟨hx,h⟩
  · rintro ⟨hx,hxy,he,hm⟩
    refine ⟨⟨⟨hx,Nat.le_sqrt.mpr (by nlinarith)⟩,⟨by omega,Nat.le_sqrt.mpr (by nlinarith)⟩⟩,hxy,he,hm⟩

theorem a_eq_pairs (n : ℕ) : a n=(((Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 n.sqrt).filter (fun p => p.1<p.2 ∧ p.1^2+p.2^2<n ∧ p.1^2 ≡ n [MOD p.2]))).card := by
  unfold a
  apply Finset.card_bij (fun p _ => (p.1,p.2.1))
  · rintro ⟨x,y,z⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    obtain ⟨⟨⟨hx,_⟩,⟨hy,_⟩,_⟩,hxy,hyz,eq⟩ := h
    apply mem_pairs.mpr
    refine ⟨hx,hxy,by nlinarith [Nat.mul_lt_mul_of_pos_left hyz hy],?_⟩
    rw [←eq];simp [Nat.ModEq,Nat.add_mod]
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ hh e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h hh
    have hy : y>0 := h.1.2.1.1
    have hmul : y*z=y*w := by omega
    have hz := Nat.eq_of_mul_eq_mul_left hy hmul
    congr
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hxy,hi,hm⟩ := mem_pairs.mp h
    let z := (n-x^2)/y
    have hy : 0<y := by omega
    have eq : y*z=n-x^2 := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' (by omega : x^2≤n)).mp hm)
    have yz : y<z := by
      by_contra! hz
      have hmul := Nat.mul_le_mul_left y hz
      rw [eq,←sq] at hmul;omega
    have hz : z≤n := by dsimp [z];exact (Nat.div_le_self _ _).trans (Nat.sub_le ..)
    refine ⟨(x,y,z),?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    exact ⟨⟨⟨hx,by omega⟩,⟨hy,by omega⟩,⟨by omega,hz⟩⟩,hxy,yz,by omega⟩

theorem small_le (n : ℕ) : ((fun N : ℕ => (Finset.Icc 2 N.sqrt).filter (fun y => 2*y^2≤N ∧ ∃ x∈Finset.Ico 1 y, x^2 ≡ N [MOD y])) n).card ≤ a n := by
  classical
  rw [a_eq_pairs]
  apply Finset.card_le_card_of_surjOn Prod.snd
  intro y hy
  obtain ⟨_,hy,⟨x,hx,hm⟩⟩ := Finset.mem_filter.mp hy
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
  refine ⟨(x,y),mem_pairs.mpr ⟨h1,h2,?_,hm⟩,rfl⟩
  nlinarith [Nat.mul_self_lt_mul_self h2]

-- Adding the square root modulo y gives a distinct triple throughout this interval.
theorem squares_lower (t : ℕ) : t/2-t/3-1 ≤ a (t^2) := by
  let s := Finset.Ioo (t/3) ((t+1)/2)
  have sub : s ⊆ (fun N : ℕ => (Finset.Icc 2 N.sqrt).filter (fun y => 2*y^2≤N ∧ ∃ x∈Finset.Ico 1 y, x^2 ≡ N [MOD y])) (t^2) := by
    intro y hy
    obtain ⟨l,u⟩ := Finset.mem_Ioo.mp hy
    have hu : 2*y<t := by omega
    have hl : t<3*y := by omega
    have hy2 : 2≤y := by omega
    have hroot : t-2*y<y := by omega
    have es : (t-2*y) + 2*y=t := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hy2,Nat.le_sqrt.mpr (by nlinarith [Nat.mul_self_lt_mul_self hu])⟩,?_,t-2*y,Finset.mem_Ico.mpr ⟨by omega,hroot⟩,?_⟩
    · nlinarith [Nat.mul_self_lt_mul_self hu]
    · have me : (t-2*y) ≡ t [MOD y] := by
        rw [←es] at ⊢;simp [Nat.ModEq,Nat.add_mod]
      exact me.pow 2
  have hc := (Finset.card_le_card sub).trans (small_le (t^2))
  dsimp [s] at hc
  rw [Nat.card_Ioo] at hc
  omega

end A393710Prior

namespace A393710Prior
open OMA.S_oeis_a393710
theorem two_of_hit {n : ℕ} (h : (∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y])) : 2≤a n := by
  obtain ⟨x,y,hx,hxy,hy,hm⟩ := h
  have e : y-x+x=y := by omega
  have hr : (y-x)^2 ≡ x^2 [MOD y] := by
    have ar : (y-x)^2+2*x*y=x^2+y*y := by nlinarith
    have mc := congrArg (fun t => t%y) ar
    simpa [Nat.ModEq,Nat.add_mod] using mc
  rw [a_eq_pairs]
  apply Finset.one_lt_card.mpr
  refine ⟨(x,y),?_,(y-x,y),?_,?_⟩
  · apply mem_pairs.mpr
    refine ⟨hx,by omega,?_,hm⟩
    nlinarith [Nat.mul_self_lt_mul_self (by omega : x<y)]
  · apply mem_pairs.mpr
    refine ⟨by omega,by omega,?_,hr.trans hm⟩
    nlinarith [Nat.mul_self_lt_mul_self (by omega : y-x<y)]
  · intro he
    have hfst := congrArg Prod.fst he
    dsimp at hfst;omega

theorem value_1482 : a 1482=1 := by rw [a_eq_pairs];decide +kernel
theorem value_1722 : a 1722=0 := by rw [a_eq_pairs];decide +kernel
end A393710Prior

namespace A393710Prior
open OMA.S_oeis_a393710
private theorem code_hit {n : ℕ} (h : (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n=true) : (∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y]) := by
  obtain ⟨⟨x,y⟩,_,hh⟩ := List.any_eq_true.mp h
  exact ⟨x,y,of_decide_eq_true hh⟩

private theorem block_0 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 0 := by decide +kernel
private theorem block_1 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 1 := by decide +kernel
private theorem block_2 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 2 := by decide +kernel
private theorem block_3 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 3 := by decide +kernel
private theorem block_4 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 4 := by decide +kernel
private theorem block_5 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 5 := by decide +kernel
private theorem block_6 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 6 := by decide +kernel
private theorem block_7 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 7 := by decide +kernel
private theorem block_8 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 8 := by decide +kernel
private theorem block_9 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 9 := by decide +kernel
private theorem block_10 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 10 := by decide +kernel
private theorem block_11 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 11 := by decide +kernel
private theorem block_12 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 12 := by decide +kernel
private theorem block_13 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 13 := by decide +kernel
private theorem block_14 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 14 := by decide +kernel
private theorem block_15 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 15 := by decide +kernel
private theorem block_16 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 16 := by decide +kernel
private theorem block_17 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 17 := by decide +kernel
private theorem block_18 : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) 18 := by decide +kernel
private theorem checked (i : Fin 186) (j : Fin 100) :
    let n := 1483+100*i.val+j.val
    (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888) := by
  have cover (q : Fin 19) : (fun q : ℕ => ∀ i : Fin 10, ∀ j : Fin 100, (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) (1483+1000*q+100*i.val+j.val)) q.val := by
    fin_cases q
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
    · exact block_15
    · exact block_16
    · exact block_17
    · exact block_18
  have h := cover ⟨i.val/10,by omega⟩ ⟨i.val%10,Nat.mod_lt _ (by decide)⟩ j
  change (fun n : ℕ => (fun n : ℕ => ([(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)] : List (ℕ×ℕ)).any (fun p => decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))) n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)) _ at h ⊢
  convert h using 1
  congr 1
  dsimp
  omega

private theorem mult_eight {n : ℕ} (h : 80<n) (div : 8∣n) : 2≤a n := by
  obtain ⟨k,rfl⟩ := div
  rw [a_eq_pairs]
  apply Finset.one_lt_card.mpr
  refine ⟨(2,4),mem_pairs.mpr ⟨by decide,by decide,by omega,?_⟩,
    (4,8),mem_pairs.mpr ⟨by decide,by decide,by omega,?_⟩,by decide⟩
  · change 0=(8*k)%4;omega
  · change 0=(8*k)%8;omega

theorem four_multiple {n : ℕ} (hn : 128≤n) (h : 4∣n) : 2≤a n := by
  by_cases eight : 8∣n
  · exact mult_eight (by omega) eight
  · apply two_of_hit
    refine ⟨2,8,by decide,by decide,by omega,?_⟩
    change 4=n%8
    omega

theorem finite_window (n : ℕ) (lo : 1482<n) (hi : n≤20000) :
    2≤a n ∨ n=1722 := by
  have h := checked ⟨(n-1483)/100,by omega⟩ ⟨(n-1483)%100,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have e : 1483+100*((n-1483)/100)+(n-1483)%100=n := by omega
  rw [e] at h
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · exact Or.inl (two_of_hit (code_hit h))
  rcases h with rfl|h|rfl|rfl
  · exact Or.inl (mult_eight (by decide) (by decide))
  · exact Or.inr h
  · exact Or.inl (mult_eight (by decide) (by decide))
  · exact Or.inl (mult_eight (by decide) (by decide))
end A393710Prior

namespace A393710
open OMA.S_oeis_a393710 A393710Prior

/-- High divisibility gives many triples as well. In this construction the
middle coordinates are consecutive powers of b, and b may be composite. -/
theorem high_divisibility_count {b n h : ℕ} (base : 2≤b) (div : b^(h+1)∣n)
    (large : 2*(b^(h+1))^2<n) : h≤a n := by
  classical
  have pos : 0<b := by omega
  let code (i : Fin h) : ℕ × ℕ := (b^(i.val+1),b^(i.val+2))
  have inj : Function.Injective code := by
    intro i j eq
    have ys : b^(i.val+2)=b^(j.val+2) := congrArg Prod.snd eq
    exact Fin.ext (Nat.add_right_cancel ((pow_right_inj₀ pos (by omega)).mp ys))
  rw [a_eq_pairs]
  let radii := (Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 n.sqrt).filter
    (fun p => p.1<p.2 ∧ p.1^2+p.2^2<n ∧ p.1^2 ≡ n [MOD p.2])
  have sub : Finset.univ.map (⟨code,inj⟩ : Fin h ↪ ℕ × ℕ) ⊆ radii := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    apply mem_pairs.mpr
    have bound : i.val+2≤h+1 := by have := i.isLt; omega
    have xlt : b^(i.val+1)<b^(i.val+2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have ysq := Nat.pow_le_pow_left (Nat.pow_le_pow_right pos bound) 2
    have xsq := Nat.pow_le_pow_left xlt.le 2
    have xd : b^(i.val+2)∣(b^(i.val+1))^2 := by
      rw [←pow_mul]
      exact pow_dvd_pow b (by omega)
    have yd := (pow_dvd_pow b bound).trans div
    exact ⟨pow_pos pos _,xlt,by omega,(Nat.modEq_zero_iff_dvd.mpr xd).trans
      (Nat.modEq_zero_iff_dvd.mpr yd).symm⟩
  simpa only [radii,Finset.card_map,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card sub

end A393710

namespace OMA.R_oeis_a393710_R2
open OMA.S_oeis_a393710
open A393710Prior

/-- For each t it suffices to control nonsquares that survive two explicit local
tests. At such an n every sufficiently small odd prime has zero or nonsquare residue,
and every sufficiently small base fails the indicated divisibility condition. -/
def H1 : Prop := ∀ t : ℕ, Set.Finite {n : ℕ | a n=t ∧ (∀ u : ℕ, u^2≠n) ∧
    (∀ p : ℕ, p.Prime → 2<p → 2*(p^(t+1))^2<n →
      ∀ r : ZMod p, r≠0 → r^2≠(n:ZMod p)) ∧
    (∀ b : ℕ, 2≤b → 2*(b^(t+2))^2<n → ¬b^(t+2)∣n)}

/-- The last-zero and last-one bounds only require two witnesses at surviving
large nonsquares. The modular conditions and the finite window are unconditional. -/
def H2 : Prop := ∀ n : ℕ, 20000<n → (∀ u : ℕ, u^2≠n) → ¬4∣n →
    (¬∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y]) →
    (∀ b : ℕ, 2≤b → 2*(b^3)^2<n → ¬b^3∣n) →
    2≤a n

/-- Both residual assertions are necessary consequences of the catalog conjecture. -/
theorem necessary (catalog : type_of% @OMA.S_oeis_a393710.main) : H1 ∧ H2 := by
  constructor
  · intro t
    exact (catalog.1 t).subset (fun _ h => h.1)
  · intro n large _ _ _ _
    have positive := catalog.2.1.2 n (by omega)
    have notOne := catalog.2.2.2 n (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393710.main := by
  intro fin sharpRest
  have fullFiber (t : ℕ) : Set.Finite {n : ℕ | a n=t} := by
    refine ((fin t).union (Set.finite_le_nat ((6*t+18)^2))).subset ?_
    intro n hn
    change a n=t at hn
    by_cases small : n≤(6*t+18)^2
    · exact Or.inr small
    left
    refine ⟨hn,?_,?_,?_⟩
    · rintro u rfl
      have hu : 6*t+18<u := by
        by_contra! h
        exact small (Nat.pow_le_pow_left h 2)
      have h := squares_lower u
      omega
    · intro p prime odd size r nz eq
      have h := A393710.local_count prime odd r nz eq (t+1) size
      omega
    · intro b base size div
      have h := A393710.high_divisibility_count (h:=t+1) base div size
      omega
  have sharp {n : ℕ} (hn : 1722<n) : 2≤a n := by
    by_cases small : n≤20000
    · exact (finite_window n (by omega) small).resolve_right (by omega)
    by_cases sq : ∃ t : ℕ,t^2=n
    · obtain ⟨t,rfl⟩ := sq
      have ht : 100<t := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      have := squares_lower t
      omega
    by_cases four : 4∣n
    · exact four_multiple (by omega) four
    by_cases hit : ∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y]
    · exact two_of_hit hit
    by_cases raised : ∃ b : ℕ, 2≤b ∧ 2*(b^3)^2<n ∧ b^3∣n
    · obtain ⟨b,base,size,div⟩ := raised
      exact A393710.high_divisibility_count (h:=2) base div size
    · exact sharpRest n (by omega) (by simpa only [not_exists] using sq) four hit
        (by intro b base size div; exact raised ⟨b,base,size,div⟩)
  refine ⟨fullFiber,⟨value_1722,fun n hn=>by have :=sharp hn;omega⟩,value_1482,?_⟩
  intro n hn
  by_cases hi : n≤1722
  · rcases finite_window n hn (by omega) with more|rfl
    · omega
    · rw [value_1722];decide
  · have := sharp (by omega : 1722<n)
    omega

end OMA.R_oeis_a393710_R2

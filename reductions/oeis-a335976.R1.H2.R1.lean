import OMAReductions.R_oeis_a335976_R1

/-!
# A quadratic-character sieve for Fibonacci nontotients

The factorization at indices 2p and 6p forces two prime factors of negative
Jacobi character to come from the smaller Fibonacci number. Frobenius on a square
root of 5 determines the residue modulo p of every odd divisor. Together these
facts reduce the remaining search to one residue class and a shorter divisor list.

Credit: @i-qedaudit. The modulo 30 filter is due to @para1lel, note #1056768.
-/

open OMA.R_oeis_a335976_R1

namespace OMA.R_oeis_a335976_R1_H2_R1

/-- The sign modulo the index is determined by a quadratic character. -/
def H1 : Prop := ∀ p d : ℕ, p.Prime → 10 < p → d ∣ Nat.fib (6*p) → Odd d →
    (d : ZMod p) = (jacobiSym 5 d : ZMod p)

/-- Sieve only the permitted residue class, after removing two exceptional primes from
the odd part. The smaller factor suffices and the two exceptional primes may coincide. -/
def H2 : Prop := ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ p%20 = 1 ∧
    ∀ q r : ℕ, q.Prime → r.Prime → jacobiSym (-15) q = -1 → jacobiSym (-15) r = -1 →
      q*r ∣ Nat.fib (2*p) →
      let C := (Nat.fib (6*p)/8)/(q*r)
      ∀ a ∈ C.divisors, q*a < r*(C/a) → (q*a)%(2*p) = 1 → (r*(C/a))%(2*p) = 1 →
        ¬ ((2*(q*a)+1).Prime ∧ (2*(r*(C/a))+1).Prime)



lemma fib_add_int (m n : ℕ) : (Nat.fib (m+n) : ℤ) =
    (Nat.fib (m+1) - Nat.fib m) * Nat.fib n + Nat.fib m * Nat.fib (n+1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show m.succ+n = m+n+1 by omega, Nat.fib_add,
      show m.succ+1 = m+2 by omega, Nat.fib_add_two]
    push_cast
    ring

lemma cassini_int (n : ℕ) :
    (Nat.fib (n+1) : ℤ)^2 - Nat.fib n* (Nat.fib (n+1) : ℤ) - (Nat.fib n : ℤ)^2 =
      (-1)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+1=n+2 by omega, Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

/-- The part lost on replacing the index 6p by 2p has a quadratic norm obstruction. -/
lemma triple_even (p : ℕ) :
    Nat.fib (6*p) = Nat.fib (2*p) * (5*Nat.fib (2*p)^2+3) := by
  let n := 2*p
  have hc := cassini_int n
  rw [(show Even n from ⟨p, by dsimp [n]; omega⟩).neg_one_pow] at hc
  have hsub : Nat.fib n ≤ 2*Nat.fib (n+1) := by have := @Nat.fib_le_fib_succ n; omega
  have ha := fib_add_int n (2*n)
  rw [Nat.fib_two_mul n, Nat.fib_two_mul_add_one n, Nat.cast_mul, Nat.cast_sub hsub] at ha
  push_cast at ha
  change Nat.fib (6*p) = Nat.fib n * (5*Nat.fib n^2+3)
  rw [show 6*p=n+2*n by dsimp [n]; omega]
  zify
  linear_combination ha + 3*(Nat.fib n : ℤ)*hc

/-- An integer with negative Jacobi symbol for -15 cannot divide this cofactor. -/
lemma inert_not_divisor (t b : ℕ) (h : jacobiSym (-15) b = -1) :
    ¬ b ∣ 5*t^2+3 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  refine ⟨5*(t : ZMod b), ?_⟩
  push_cast
  linear_combination -5*hz

-- uses note #1056768
lemma divisor_pair_residues {p d e : ℕ} (hp : p % 20 = 1)
    (h : Nat.fib (6*p) = 8*d*e) (hne : d ≠ e)
    (hd : (2*d+1).Prime) (he : (2*e+1).Prime) :
    (d % 30 = 11 ∧ e % 30 = 11) ∨ (d % 30 = 29 ∧ e % 30 = 29) := by
  have hr := fib_six_residue hp
  rw [h] at hr
  have ho : Odd p := ⟨p/2, by omega⟩
  have h16 := (eight_and_not_sixteen ho).2
  rw [h] at h16
  have filter_shift (x y : ℕ) (hxy : x ≠ y) (hx : (2*x+1).Prime)
      (hy : (2*y+1).Prime) (hr : (8*x*y) % 15 = 8) (hn : ¬16 ∣ 8*x*y) :
      x % 2 = 1 ∧ (2*x+1) % 3 ≠ 0 ∧ (2*x+1) % 5 ≠ 0 := by
    have hodd : x % 2 = 1 := by
      by_contra hnodd
      have hx' : x = 2*(x/2) := by omega
      apply hn
      refine ⟨x/2*y, ?_⟩
      calc 8*x*y = 8*(2*(x/2))*y := congrArg (fun k => 8*k*y) hx'
           _ = 16*(x/2*y) := by ring
    have h3 : (2*x+1) % 3 ≠ 0 := by
      intro hz
      have hh := hx.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
      have hx1 : x = 1 := by omega
      subst x
      have hy15 : y % 15 = 1 := by
        have aux : ∀ a : Fin 15, (8*a.val)%15 = 8 → a.val = 1 := by decide
        apply aux ⟨y%15, Nat.mod_lt _ (by decide)⟩
        simpa [Nat.mul_mod] using hr
      have hdy : 3 ∣ 2*y+1 := ⟨10*(y/15)+1, by omega⟩
      have := hy.eq_one_or_self_of_dvd 3 hdy
      omega
    refine ⟨hodd, h3, ?_⟩
    intro hz
    have := hx.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hd' := filter_shift d e hne hd he hr h16
  have he' := filter_shift e d hne.symm he hd (by simpa [mul_right_comm] using hr)
    (by simpa [mul_right_comm] using h16)
  have table : ∀ a b : Fin 30, (8*a.val*b.val)%15 = 8 → a.val%2 = 1 → b.val%2 = 1 →
      (2*a.val+1)%3 ≠ 0 → (2*b.val+1)%3 ≠ 0 → (2*a.val+1)%5 ≠ 0 → (2*b.val+1)%5 ≠ 0 →
      (a.val = 11 ∧ b.val = 11) ∨ (a.val = 29 ∧ b.val = 29) := by decide
  apply table ⟨d%30, Nat.mod_lt _ (by decide)⟩ ⟨e%30, Nat.mod_lt _ (by decide)⟩
  · change (8*(d%30)*(e%30))%15 = 8
    have hd15 : Nat.ModEq 15 (d%30) d := by
      exact Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 30)
    have he15 : Nat.ModEq 15 (e%30) e := by
      exact Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 30)
    exact Eq.trans (show (8*(d%30)*(e%30))%15 = (8*d*e)%15 from (hd15.mul_left 8).mul he15) hr
  all_goals dsimp only; omega

lemma negative_of_residue {d : ℕ} (hd : d%30 = 11 ∨ d%30 = 29) :
    jacobiSym (-15) d = -1 := by
  have ho : Odd d := ⟨d/2, by omega⟩
  rw [jacobiSym.mod_right (-15) ho]
  change jacobiSym (-15) (d%60) = -1
  have hr : d%60=11 ∨ d%60=41 ∨ d%60=29 ∨ d%60=59 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> norm_num

/-- A pair of shifted primes consumes two prime factors with negative character
from the smaller Fibonacci number, counted with multiplicity. -/
lemma exceptional_pair {p d e : ℕ} (hp : p%20 = 1) (heq : Nat.fib (6*p) = 8*d*e)
    (hne : d ≠ e) (hd : (2*d+1).Prime) (he : (2*e+1).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ jacobiSym (-15) q = -1 ∧ jacobiSym (-15) r = -1 ∧
      q ∣ d ∧ r ∣ e ∧ q*r ∣ Nat.fib (2*p) := by
  have hh : jacobiSym (-15) d = -1 ∧ jacobiSym (-15) e = -1 := by
    rcases divisor_pair_residues hp heq hne hd he with h | h
    · exact ⟨negative_of_residue (Or.inl h.1), negative_of_residue (Or.inl h.2)⟩
    · exact ⟨negative_of_residue (Or.inr h.1), negative_of_residue (Or.inr h.2)⟩
  obtain ⟨hdj, hej⟩ := hh
  obtain ⟨q, hq, hqd, hqj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hdj
  obtain ⟨r, hr, hre, hrj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hej
  refine ⟨q,r,hq,hr,hqj,hrj,hqd,hre,?_⟩
  let t := Nat.fib (2*p)
  have hc : (q*r).Coprime (5*t^2+3) :=
    (hq.coprime_iff_not_dvd.mpr (inert_not_divisor t q hqj)).mul_left
      (hr.coprime_iff_not_dvd.mpr (inert_not_divisor t r hrj))
  apply hc.dvd_of_dvd_mul_right
  change q*r ∣ Nat.fib (2*p) * (5*Nat.fib (2*p)^2+3)
  rw [← triple_even, heq, Nat.mul_assoc]
  exact (Nat.mul_dvd_mul hqd hre).trans (dvd_mul_left _ _)

/-- For every odd prime factor of F_(6p), its sign modulo p is determined by the
quadratic character of 5. -/
lemma sign_prime {p q : ℕ} (hp : p.Prime) (hp' : 10 < p) (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ Nat.fib (6*p)) : (q : ZMod p) = (jacobiSym 5 q : ZMod p) := by
  have h5 : q ≠ 5 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 5)
      (index_dvd_of_common_fib_factor hp hq h2 hd (by decide : 5 ∣ Nat.fib 5))
    omega
  have : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  have nz2 : (2 : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q 2).not.mpr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).not.mpr h2)
  have nz5 : (5 : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q 5).not.mpr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).not.mpr h5)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
  have he := congrArg (algebraMap (ZMod q) K) (legendreSym.eq_pow q 5)
  have five : algebraMap (ZMod q) K (5 : ZMod q) = 5 := map_ofNat _ 5
  have neg : ((-1 : ℤ) : K) = -(1:K) := by norm_num
  have he' : (legendreSym q 5 : K) = 5^(q/2) := by simpa only [map_pow, map_intCast, Int.cast_ofNat, five] using he
  have oddq := hq.odd_of_ne_two h2
  have fr : (frobenius K q) z = (legendreSym q 5 : K)*z := by
    change z^q = _
    calc z^q = z^(2*(q/2)+1) := by congr 1; obtain ⟨k,hk⟩ := oddq; omega
         _ = (legendreSym q 5 : K)*z := by rw [pow_succ,pow_mul,hz,he']
  have law := fib_prime_from_sqrt (q := q) nz2 nz5 hz
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases jacobiSym.trichotomy 5 q with h | h | h <;> rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  · have : ((5 : ℤ) : ZMod q) = 0 := (legendreSym.eq_zero_iff q 5).mp h
    have hd5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by exact_mod_cast this)
    exact False.elim (h5 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd5))
  · have dv := index_dvd_of_common_fib_factor hp hq h2 hd (law.1 (by simpa [h] using fr))
    have eqn := (ZMod.natCast_eq_zero_iff _ _).2 dv
    rw [Nat.cast_sub (by have := hq.two_le; omega)] at eqn
    rw [h]; push_cast; linear_combination eqn
  · have dv := index_dvd_of_common_fib_factor hp hq h2 hd (law.2 (by rw [fr, h, neg, neg_one_mul]))
    have eqn := (ZMod.natCast_eq_zero_iff _ _).2 dv
    rw [h]; push_cast at *; linear_combination eqn

lemma divisor_character {p d : ℕ} (hp : p.Prime) (hp' : 10 < p)
    (hd : d ∣ Nat.fib (6*p)) (ho : Odd d) : (d : ZMod p) = (jacobiSym 5 d : ZMod p) := by
  induction d using induction_on_primes with
  | zero => simp at ho
  | one => simp
  | prime_mul q d hq ih =>
    obtain ⟨oq,od⟩ := Nat.odd_mul.mp ho
    have h := sign_prime hp hp' hq (by rintro rfl; exact (by decide : ¬ Odd 2) oq)
      ((dvd_mul_right q d).trans hd)
    have h' := ih ((dvd_mul_left d q).trans hd) od
    rw [jacobiSym.mul_right' 5 hq.ne_zero (by obtain ⟨k,hk⟩ := od; omega), Nat.cast_mul, Int.cast_mul, h, h']

lemma shift_residue (character : H1) {p d : ℕ} (hp : p.Prime) (hp' : 10 < p) (hd : d ∣ Nat.fib (6*p))
    (hr : d%30=11 ∨ d%30=29) : d % (2*p) = 1 := by
  have ho : Odd d := ⟨d/2, by omega⟩
  have h := character p d hp hp' hd ho
  have symm5 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) ho
  have eq1 : jacobiSym (d : ℤ) 5 = 1 := by
    rw [jacobiSym.mod_left]
    change jacobiSym ((d : ℤ)%5) 5 = 1
    have e : (d : ℤ)%5 = 1 ∨ (d : ℤ)%5 = 4 := by omega
    rcases e with e | e <;> rw [e] <;> norm_num
  change jacobiSym 5 d = jacobiSym (d : ℤ) 5 at symm5
  rw [symm5, eq1, Int.cast_one] at h
  have hm : Nat.ModEq p d 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
  have h2 : Nat.ModEq 2 d 1 := by change d%2 = 1; omega
  have cc : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  have all := (Nat.modEq_and_modEq_iff_modEq_mul cc).mp ⟨h2,hm⟩
  exact Eq.trans all (Nat.mod_eq_of_lt (by omega : 1 < 2*p))

theorem divisor_sign : H1 :=
  fun _ _ hp hlarge hd ho ↦ divisor_character hp hlarge hd ho

theorem main : H1 → H2 → OMA.R_oeis_a335976_R1.H2 := by
  intro character sieve B
  obtain ⟨p,hB,hp,hm,hs⟩ := sieve B
  have large : 10 < p := by
    by_contra! le
    have : p = 1 := by rwa [Nat.mod_eq_of_lt (by omega : p < 20)] at hm
    exact hp.ne_one this
  refine ⟨p,hB,hp,hm,?_⟩
  have ordered {d e : ℕ} (hef : Nat.fib (6*p) = 8*d*e) (hlt : d < e)
      (hpr : (2*d+1).Prime ∧ (2*e+1).Prime) : False := by
    obtain ⟨q,r,hq,hr,hqj,hrj,hqd,hre,hqr⟩ := exceptional_pair hm hef hlt.ne hpr.1 hpr.2
    have rds := divisor_pair_residues hm hef hlt.ne hpr.1 hpr.2
    have dd : d ∣ Nat.fib (6*p) := hef ▸ (dvd_mul_left d 8).trans (dvd_mul_right _ e)
    have ee : e ∣ Nat.fib (6*p) := hef ▸ dvd_mul_left _ _
    have rd := shift_residue character hp large dd (rds.imp And.left And.left)
    have re := shift_residue character hp large ee (rds.imp And.right And.right)
    obtain ⟨a, rfl⟩ := hqd
    obtain ⟨b, rfl⟩ := hre
    let C := (Nat.fib (6*p)/8)/(q*r)
    have ceq : C = a*b := by
      dsimp [C]
      rw [hef, show 8*(q*a)*(r*b) = 8*((q*r)*(a*b)) by ring,
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (Nat.mul_pos hq.pos hr.pos)]
    have apos : 0 < a := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at rd
    have bpos : 0 < b := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at re
    have div : C/a = b := ceq ▸ Nat.mul_div_cancel_left _ apos
    have mem : a ∈ C.divisors := Nat.mem_divisors.mpr ⟨⟨b,ceq⟩, ceq ▸ (Nat.mul_pos apos bpos).ne'⟩
    have result := hs q r hq hr hqj hrj hqr a mem
    change q*a < r*(C/a) → _ at result
    rw [div] at result
    exact result hlt rd re hpr
  intro d e heq hne h
  rcases lt_or_gt_of_ne hne with less | greater
  · exact ordered heq less h
  · exact ordered (by simpa [mul_right_comm] using heq) greater h.symm

end OMA.R_oeis_a335976_R1_H2_R1


import OMAReductions.R_oeis_a339883_R2

-- Agent: codex
-- Model: gpt-6.2-astra

/-!
# Eight divides the common totient at every odd start of A050498

For starts coprime to six, the four arguments are pairwise coprime and have
distinct residues modulo eight. Suppose that eight does not divide their
common totient. Each argument then has at most two distinct prime factors.
Repeated prime factors from one argument divide the common totient, but
cannot divide another argument. This forces the large prime factors to
grow while keeping all four least prime factors within distance four.
They are distinct and all congruent to three modulo four, a contradiction.

The multiple-of-three case adapts AlexxRussell's proof in
https://github.com/lefttosolve2/open-math-agents/pull/171225.
The target and its previously proved divisibility lemmas are in
https://github.com/lefttosolve2/open-math-agents/pull/148029.
Problem source https://oeis.org/A339883.

Credit for the coprime case and the full odd-start step goes to @PythonProgrammer77.
-/

/- The multiple-of-three case follows AlexxRussell’s proof in PR #171225. -/
namespace ThreeDividesStart
open Nat
private theorem primeFactor_mod_three_two (n : ℕ) (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p a hp ih =>
    have hm : (p * a) % 3 = (p % 3 * (a % 3)) % 3 := Nat.mul_mod p a 3
    have hr : p % 3 = 2 ∨ a % 3 = 2 := by
      have hp3 := Nat.mod_lt p (by decide : 0 < 3)
      have ha3 := Nat.mod_lt a (by decide : 0 < 3)
      interval_cases p % 3 <;> interval_cases a % 3 <;> omega
    rcases hr with hp3 | ha3
    · exact ⟨p, hp, dvd_mul_right p a, hp3⟩
    · obtain ⟨q, hq, hd, hq3⟩ := ih ha3
      exact ⟨q, hq, hd.trans (dvd_mul_left a p), hq3⟩

private theorem primeFactor_mod_three_one (n : ℕ) (hn : ¬ 3 ∣ n)
    (hφ : 3 ∣ n.totient) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 1 := by
  induction n using induction_on_primes with
  | zero => exact (hn (dvd_zero _)).elim
  | one => norm_num at hφ
  | prime_mul p a hp ih =>
    have hpnd : ¬ 3 ∣ p := fun h => hn (h.trans (dvd_mul_right p a))
    have hand : ¬ 3 ∣ a := fun h => hn (h.trans (dvd_mul_left a p))
    have hsplit : 3 ∣ p - 1 ∨ 3 ∣ a.totient := by
      by_cases hpa : p ∣ a
      · rw [Nat.totient_mul_of_prime_of_dvd hp hpa] at hφ
        exact Or.inr ((Nat.prime_three.dvd_mul.mp hφ).resolve_left hpnd)
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpa] at hφ
        exact Nat.prime_three.dvd_mul.mp hφ
    rcases hsplit with hpm | ham
    · refine ⟨p, hp, dvd_mul_right p a, ?_⟩
      have hp2 := hp.two_le
      have := Nat.mod_eq_zero_of_dvd hpm
      omega
    · obtain ⟨q, hq, hd, hq1⟩ := ih hand ham
      exact ⟨q, hq, hd.trans (dvd_mul_left a p), hq1⟩

private theorem two_dvd_totient_of_prime_dvd_odd {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hd : p ∣ n) : 2 ∣ p.totient := by
  apply even_iff_two_dvd.mp
  apply Nat.totient_even
  have hp2 := hp.two_le
  by_contra! h
  have he : p = 2 := by omega
  exact hn.not_two_dvd_nat (he ▸ hd)

/-- At odd numbers congruent to 2 modulo 3, a factor 3 in the totient forces a factor 4. -/
theorem four_dvd_totient_of_odd_mod_three_two {n : ℕ} (hn : Odd n) (h2 : n % 3 = 2)
    (h3 : 3 ∣ n.totient) : 4 ∣ n.totient := by
  have hn3 : ¬ 3 ∣ n := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  obtain ⟨p, hp, hpd, hp1⟩ := primeFactor_mod_three_one n hn3 h3
  obtain ⟨q, hq, hqd, hq2⟩ := primeFactor_mod_three_two n h2
  have hpq : p ≠ q := by
    rintro rfl
    omega
  have hcop := (Nat.coprime_primes hp hq).mpr hpq
  have hprod : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  refine dvd_trans ?_ (Nat.totient_dvd_of_dvd hprod)
  rw [Nat.totient_mul hcop]
  exact mul_dvd_mul (two_dvd_totient_of_prime_dvd_odd hn hp hpd)
    (two_dvd_totient_of_prime_dvd_odd hn hq hqd)

theorem eight_dvd {x : ℕ} (h : OMA.S_oeis_a339883.IsStart x) (hd : 3 ∣ x)
    (ho : Odd x) : 8 ∣ x.totient := by
  have hφ3 := OMA.R_oeis_a339883_R2.three_dvd_common_totient_of_three_dvd h hd
  have h1 := h.2.1
  have h2 := h.2.2.1
  obtain ⟨m, rfl⟩ := hd
  have hm (n : ℕ) (hn : Odd n) (hn2 : n % 3 = 2) (hφ : (3 * n).totient = (3 * m).totient) :
      8 ∣ (3 * m).totient := by
    have hn3 : ¬ 3 ∣ n := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
    have he : (3 * n).totient = 2 * n.totient :=
      Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hn3
    have hφ' : 3 ∣ n.totient := by
      have hmultiple : 3 ∣ 2 * n.totient := by simpa only [← he, hφ] using hφ3
      exact (Nat.prime_three.dvd_mul.mp hmultiple).resolve_left (by decide : ¬ 3 ∣ 2)
    rw [← hφ, he]
    simpa using mul_dvd_mul (dvd_rfl : 2 ∣ 2) (four_dvd_totient_of_odd_mod_three_two hn hn2 hφ')
  have hodd : Odd m := (Nat.odd_mul.mp ho).2
  have hmod := Nat.mod_lt m (by decide : 0 < 3)
  have cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases cases with hz | hOne | hTwo
  · exact hm (m + 2) (by rw [Nat.odd_iff] at hodd ⊢; omega) (by omega)
      (by simpa [Nat.mul_add] using h1)
  · exact hm (m + 4) (by rw [Nat.odd_iff] at hodd ⊢; omega) (by omega)
      (by simpa [Nat.mul_add] using h2)
  · exact hm m hodd hTwo rfl
end ThreeDividesStart

namespace TotientFour
/-- Squarefree odd semiprimes with the same totient of valuation two
occupy a single residue class modulo eight. -/
theorem squarefree_pair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ho : Odd p) (hqo : Odd q) (bad : ¬ 8 ∣ (p*q).totient) :
    (p*q)%8 = (6 * ((p*q).totient/4) + 3)%8 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp,
    Nat.totient_prime hq] at *
  have hpm : p%4 = 1 ∨ p%4 = 3 := by obtain ⟨k,hk⟩:=ho; omega
  have hqm : q%4 = 1 ∨ q%4 = 3 := by obtain ⟨k,hk⟩:=hqo; omega
  obtain ⟨a,ha⟩ : ∃ a, p=4*a+3 := by
    rcases hpm with h|h
    · exfalso
      apply bad
      have p4 : 4 ∣ p-1 := by omega
      have q2 : 2 ∣ q-1 := by obtain ⟨k,hk⟩:=hqo; omega
      exact Nat.mul_dvd_mul p4 q2
    · exact ⟨p/4, by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, q=4*b+3 := by
    rcases hqm with h|h
    · exfalso
      apply bad
      have q4 : 4 ∣ q-1 := by omega
      have p2 : 2 ∣ p-1 := by omega
      exact Nat.mul_dvd_mul p2 q4
    · exact ⟨q/4, by omega⟩
  rw [ha,hb]
  have eq : (4*a+3-1)*(4*b+3-1) = ((2*a+1)*(2*b+1))*4 := by
    simp only [show 4*a+3-1=4*a+2 by omega,show 4*b+3-1=4*b+2 by omega]; ring
  rw [eq, Nat.mul_div_cancel _ (by decide : 0 < 4)]
  ring_nf
  omega

open Finset

/-- Write an argument as p q g, using q = 1 in the prime-power case. -/
structure Entry (n T : ℕ) where
  p : ℕ
  q : ℕ
  g : ℕ
  pp : p.Prime
  gp : 0 < g
  least : ∀ r, r.Prime → r ∣ n → p ≤ r
  size : n = p*q*g
  tot : T = (p-1)*(if q=1 then 1 else q-1)*g
  pair : q ≠ 1 → q.Prime ∧ p < q ∧ p%4=3 ∧ q%4=3

theorem prime_three_mod_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (bad : ¬8 ∣ (p-1)*(q-1)) : p%4=3 ∧ q%4=3 := by
  obtain ⟨u,hu⟩ := op
  obtain ⟨v,hv⟩ := oq
  have po := hp.two_le
  have qo := hq.two_le
  constructor
  · by_contra! h
    exact bad (Nat.mul_dvd_mul (show 4 ∣ p-1 by omega) (show 2 ∣ q-1 by omega))
  · by_contra! h
    exact bad (Nat.mul_dvd_mul (show 2 ∣ p-1 by omega) (show 4 ∣ q-1 by omega))

theorem entry_exists {n : ℕ} (hn : 1<n) (ho : Odd n) (bad : ¬ 8 ∣ n.totient) :
    Nonempty (Entry n n.totient) := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dp : p ∣ n := Nat.minFac_dvd _
  have least (r : ℕ) (hr : r.Prime) (d : r ∣ n) : p ≤ r := Nat.minFac_le_of_dvd hr.two_le d
  have odd (r : ℕ) (d : r ∣ n) : Odd r := by
    apply Nat.not_even_iff_odd.mp
    intro h
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans d))
  have ev (r : ℕ) (hr : r.Prime) (d : r ∣ n) : 2 ∣ r-1 := by
    obtain ⟨k, e⟩ := odd r d
    omega
  have phi := Nat.totient_eq_div_primeFactors_mul n
  by_cases hq : ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ p
  · obtain ⟨q,hq,dq,ne⟩ := hq
    have pq := (Nat.coprime_primes hp hq).mpr ne.symm
    have dpq := pq.mul_dvd_of_dvd_of_dvd dp dq
    have fac : n.primeFactors = {p,q} := by
      ext r
      simp only [Nat.mem_primeFactors_of_ne_zero (by omega : n ≠ 0), mem_insert, mem_singleton]
      constructor
      · rintro ⟨hr,dr⟩
        by_contra! neither
        have pr := (Nat.coprime_primes hp hr).mpr neither.1.symm
        have qr := (Nat.coprime_primes hq hr).mpr neither.2.symm
        have cop := pr.mul_left qr
        have hd := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd dpq dr)
        rw [Nat.totient_mul cop, Nat.totient_mul pq, Nat.totient_prime hp,
          Nat.totient_prime hq, Nat.totient_prime hr] at hd
        exact bad ((Nat.mul_dvd_mul (Nat.mul_dvd_mul (ev p hp dp) (ev q hq dq)) (ev r hr dr)).trans hd)
      · rintro (rfl | rfl)
        · exact ⟨hp,dp⟩
        · exact ⟨hq,dq⟩
    let g := n/(p*q)
    have size : n = p*q*g := (Nat.mul_div_cancel' dpq).symm
    have gp : 0 < g := Nat.pos_of_ne_zero fun z => by
      have h0 : n=0 := size.trans (by rw [z,mul_zero]); omega
    rw [fac] at phi
    simp [ne.symm] at phi
    have q1 := hq.ne_one
    have remain : ¬8 ∣ (p-1)*(q-1) := by
      intro hd
      apply bad
      rw [phi]
      exact dvd_mul_of_dvd_right hd _
    have mod4 := prime_three_mod_four hp hq (odd p dp) (odd q dq) remain
    exact ⟨⟨p,q,g,hp,gp,least,size,by simpa [q1,g, mul_comm] using phi,
      fun _ => ⟨hq, lt_of_le_of_ne (least _ hq dq) ne.symm,mod4⟩⟩⟩
  · have fac : n.primeFactors = {p} := by
      ext r
      simp only [Nat.mem_primeFactors_of_ne_zero (by omega : n ≠ 0), mem_singleton]
      constructor
      · rintro ⟨hr,dr⟩
        by_contra ne
        exact hq ⟨r,hr,dr,ne⟩
      · rintro rfl
        exact ⟨hp,dp⟩
    rw [fac] at phi
    simp at phi
    let g := n/p
    have size : n=p*g := (Nat.mul_div_cancel' dp).symm
    have gp : 0 < g := Nat.pos_of_ne_zero fun z => by
      have h0 : n=0 := size.trans (by rw [z,mul_zero]); omega
    exact ⟨⟨p,1,g,hp,gp,least,by simpa [g] using size,by simpa [g,mul_comm] using phi,
      fun h => False.elim (h rfl)⟩⟩

namespace Entry
variable {n T : ℕ} (a : Entry n T)
theorem p_dvd : a.p ∣ n := ⟨a.q*a.g,a.size.trans (by ring)⟩
theorem q_dvd : a.q ∣ n := ⟨a.p*a.g, a.size.trans (by ring)⟩
theorem g_dvd : a.g ∣ n := ⟨a.p*a.q, a.size.trans (by ring)⟩
theorem g_dvd_tot : a.g ∣ T := ⟨(a.p-1)*(if a.q=1 then 1 else a.q-1),a.tot.trans (by ring)⟩
theorem gap_mono (h : a.q=1) : n = T+a.g := by
  rcases a with ⟨p,q,g,hp,hg,_,sz,tt,_⟩
  dsimp at h ⊢
  subst q
  simp at tt sz
  have hp' : p-1+1 = p := Nat.sub_add_cancel hp.pos
  rw [tt,sz]
  conv_lhs => rw [← hp']
  ring
theorem gap_pair (h : a.q≠1) : n = T+(a.p+a.q-1)*a.g := by
  rcases a with ⟨p,q,g,hp,hg,_,sz,tt,pair⟩
  dsimp at h ⊢
  have qq := (pair h).1.two_le
  have pp := hp.two_le
  rw [sz,tt,if_neg h]
  have u : p-1+1 = p := by omega
  have v : q-1+1 = q := by omega
  have w : p+q-1 = (p-1)+(q-1)+1 := by omega
  rw [w]
  conv_lhs => rw [←u,←v]
  ring
end Entry

structure Cluster (T : ℕ) where
  n : Fin 4 → ℕ
  a : (i : Fin 4) → Entry (n i) T
  phi : ∀ i, (n i).totient = T
  bad : ¬8 ∣ T
  small : ∀ i, 5 ≤ (a i).p
  cop : ∀ i j, i ≠ j → (n i).Coprime (n j)
  close : ∀ i j, n i ≤ n j + 18
  residues : Function.Injective (fun i => n i % 8)

namespace Cluster
variable {T : ℕ} (C : Cluster T)

theorem exclude {i j : Fin 4} (hne : i ≠ j) {r : ℕ} (pr : r.Prime)
    (di : r ∣ C.n i) (dj : r ∣ C.n j) : False := by
  have e := Nat.dvd_gcd di dj
  rw [(C.cop i j hne).gcd_eq_one] at e
  exact pr.not_dvd_one e

def rep (i : Fin 4) := (C.a i).g.minFac

theorem rep_prime {i} (h : (C.a i).g≠1) : (C.rep i).Prime := Nat.minFac_prime h
theorem rep_n (i) : C.rep i ∣ C.n i := (Nat.minFac_dvd _).trans (C.a i).g_dvd
theorem rep_T (i) : C.rep i ∣ T := (Nat.minFac_dvd _).trans (C.a i).g_dvd_tot
theorem rep_le_g (i) : C.rep i ≤ (C.a i).g := Nat.le_of_dvd (C.a i).gp (Nat.minFac_dvd _)
theorem p_le_rep {i} (h : (C.a i).g≠1) : (C.a i).p ≤ C.rep i :=
  (C.a i).least _ (C.rep_prime h) (C.rep_n _)

theorem mono_exclude {i j : Fin 4} (ne : i ≠ j) (mono : (C.a i).q=1)
    (hj : (C.a j).g≠1) (le : (C.a i).p ≤ C.rep j) : False := by
  have hd := (congrArg (fun t : ℕ => C.rep j ∣ t) (C.a i).tot).mp (C.rep_T j)
  rw [mono,if_pos rfl,mul_one] at hd
  rcases (C.rep_prime hj).dvd_mul.mp hd with h|h
  · have := Nat.le_of_dvd (by have := (C.a i).pp.two_le; omega) h
    have := (C.a i).pp.two_le
    omega
  · exact C.exclude ne (C.rep_prime hj) (h.trans (C.a i).g_dvd) (C.rep_n _)

theorem one_mono_repeat {i j : Fin 4} (qi : (C.a i).q=1) (qj : (C.a j).q=1)
    (gi : (C.a i).g≠1) (gj : (C.a j).g≠1) : i=j := by
  by_contra ne
  rcases le_total (C.a i).p (C.a j).p with l | l
  · exact C.mono_exclude ne qi gj (l.trans (C.p_le_rep gj))
  · exact C.mono_exclude (Ne.symm ne) qj gi (l.trans (C.p_le_rep gi))

theorem one_squarefree_pair {i j : Fin 4} (qi : (C.a i).q≠1) (qj : (C.a j).q≠1)
    (gi : (C.a i).g=1) (gj : (C.a j).g=1) : i=j := by
  have val (k : Fin 4) (hq : (C.a k).q≠1) (hg : (C.a k).g=1) :
      C.n k % 8 = (6*(T/4)+3)%8 := by
    let a := C.a k
    have e : C.n k = a.p*a.q := by simpa [a,hg] using (C.a k).size
    obtain ⟨qp,lt,pr,qr⟩ := a.pair hq
    have tt : (a.p*a.q).totient=T := (congrArg Nat.totient e).symm.trans (C.phi k)
    have z := squarefree_pair a.p a.q a.pp qp lt.ne (Nat.odd_iff.mpr (by omega))
      (Nat.odd_iff.mpr (by omega)) (fun hd => C.bad ((congrArg (fun n : ℕ => 8 ∣ n) tt).mp hd))
    simpa only [e,tt] using z
  exact C.residues ((val i qi gi).trans (val j qj gj).symm)

/-- A prime argument would limit every totient deficit to at most nineteen. -/
theorem no_prime (i : Fin 4) (qi : (C.a i).q=1) : (C.a i).g≠1 := by
  classical
  intro gi
  have ni : C.n i=T+1 := by simpa [gi] using (C.a i).gap_mono qi
  have pair_small (j : Fin 4) (qj : (C.a j).q≠1) : (C.a j).g=1 := by
    by_contra h
    have p := C.small j
    have q := ((C.a j).pair qj).2.1
    have g := (C.p_le_rep h).trans (C.rep_le_g _)
    have sz := (C.a j).gap_pair qj
    have near := C.close j i
    have big : 25 ≤ ((C.a j).p+(C.a j).q-1)*(C.a j).g :=
      Nat.mul_le_mul (by omega : 5 ≤ (C.a j).p+(C.a j).q-1) (by omega : 5 ≤ (C.a j).g)
    omega
  let tag (j : Fin 4) : Fin 3 := if (C.a j).q=1 then (if (C.a j).g=1 then 0 else 1) else 2
  obtain ⟨j,k,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by decide)
  by_cases qj : (C.a j).q=1 <;> by_cases qk : (C.a k).q=1 <;>
    by_cases gj : (C.a j).g=1 <;> by_cases gk : (C.a k).g=1 <;>
      simp [tag,qj,qk,gj,gk] at e
  all_goals first
    | exact ne (C.one_mono_repeat qj qk gj gk)
    | exact ne (C.one_squarefree_pair qj qk (pair_small _ qj) (pair_small _ qk))
    | exact ne (C.residues (congrArg (·%8) (show C.n j=C.n k by
        have hj := (C.a j).gap_mono qj; have hk := (C.a k).gap_mono qk; omega)))

theorem one_g_one {i j : Fin 4} (gi : (C.a i).g=1) (gj : (C.a j).g=1) : i=j :=
  C.one_squarefree_pair (fun q => C.no_prime i q gi) (fun q => C.no_prime j q gj) gi gj

end Cluster

open Finset
namespace Entry
variable {n T : ℕ} (a : Entry n T)

include a in
theorem size_pos : 0 < n := by
  have p := a.pp.pos
  have q : 0 < a.q := by by_cases h : a.q=1; omega; exact (a.pair h).1.pos
  rw [a.size]
  exact Nat.mul_pos (Nat.mul_pos p q) a.gp

include a in
theorem T_lt : T < n := by
  by_cases h : a.q=1
  · have := a.gap_mono h
    have := a.gp
    omega
  · have := a.gap_pair h
    have p := a.pp.pos
    have q := (a.pair h).1.pos
    have z := Nat.mul_pos (show 0<a.p+a.q-1 by omega) a.gp
    omega

theorem pair_loss (h : a.q≠1) :
    (a.p:ℝ)*((n:ℝ)-T) = n+(a.p:ℝ)*(a.p-1)*a.g := by
  have p := a.pp.pos
  have q := (a.pair h).1.pos
  have gap : (n:ℝ) = T + ((a.p:ℝ)+a.q-1)*a.g := by
    have z := congrArg (fun k : ℕ => (k:ℝ)) (a.gap_pair h)
    push_cast [Nat.cast_sub (show 1 ≤ a.p+a.q by omega)] at z
    exact z
  have size : (n:ℝ) = (a.p:ℝ)*a.q*a.g := by exact_mod_cast a.size
  calc
    _ = (a.p:ℝ)*(((a.p:ℝ)+a.q-1)*a.g) := by rw [show (n:ℝ)-T=((a.p:ℝ)+a.q-1)*a.g by linarith]
    _ = _ := by rw [size]; ring

theorem loss_range : (n:ℝ) ≤ (a.p:ℝ)*((n:ℝ)-T) ∧
    (a.p:ℝ)*((n:ℝ)-T) < 2*n := by
  have pp := a.pp.two_le
  have gp := a.gp
  have ppR : (1:ℝ) ≤ a.p := by exact_mod_cast (show 1≤a.p by omega)
  by_cases h : a.q=1
  · have gap : (n:ℝ) = T+a.g := by exact_mod_cast a.gap_mono h
    have s : n=a.p*a.g := by simpa [h] using a.size
    have sz : (n:ℝ) = (a.p:ℝ)*a.g := by exact_mod_cast s
    rw [show (n:ℝ)-T=a.g by linarith, ←sz]
    have pos : (0:ℝ)<n := by exact_mod_cast a.size_pos
    exact ⟨le_rfl,by linarith⟩
  · rw [a.pair_loss h]
    have lower : (0:ℝ) ≤ (a.p:ℝ)*(a.p-1)*a.g := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ppR)) (by positivity)
    have sz : (n:ℝ) = (a.p:ℝ)*a.q*a.g := by exact_mod_cast a.size
    have lt : (a.p:ℝ)-1 < a.q := by
      have hpq : (a.p:ℝ)<a.q := by exact_mod_cast (a.pair h).2.1
      linarith
    have ht : (a.p:ℝ)*(a.p-1)*a.g < (a.p:ℝ)*a.q*a.g :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt (by positivity)) (by exact_mod_cast gp)
    exact ⟨by linarith, by linarith⟩
end Entry

namespace Cluster
variable {T : ℕ} (C : Cluster T)

theorem other_three (i : Fin 4) : ∃ j k l : Fin 4,
    j≠i ∧ k≠i ∧ l≠i ∧ j≠k ∧ j≠l ∧ k≠l := by
  have h : 2 < (Finset.univ.erase i).card := by simp
  obtain ⟨j,k,l,hj,hk,hl,jk,jl,kl⟩ := Finset.two_lt_card_iff.mp h
  exact ⟨j,k,l,(mem_erase.mp hj).1,(mem_erase.mp hk).1,(mem_erase.mp hl).1,jk,jl,kl⟩

theorem other_two (i : Fin 4) : ∃ j k : Fin 4, j≠i ∧ k≠i ∧ j≠k ∧
    (C.a j).g≠1 ∧ (C.a k).g≠1 := by
  obtain ⟨j,k,l,ji,ki,li,jk,jl,kl⟩ := other_three i
  by_cases hj : (C.a j).g=1
  · exact ⟨k,l,ki,li,kl,fun hk => jk (C.one_g_one hj hk), fun hl => jl (C.one_g_one hj hl)⟩
  · by_cases hk : (C.a k).g=1
    · exact ⟨j,l,ji,li,jl,hj,fun hl => kl (C.one_g_one hk hl)⟩
    · exact ⟨j,k,ji,ki,jk,hj,hk⟩

theorem rep_ne {i j : Fin 4} (ne : i≠j) (gi : (C.a i).g≠1) : C.rep i≠C.rep j := by
  intro e
  exact C.exclude ne (C.rep_prime gi) (C.rep_n i) (e ▸ C.rep_n j)

theorem rep_to_second {i j : Fin 4} (ne : j≠i) (hj : (C.a j).g≠1)
    (hprev : ¬ C.rep j ∣ (C.a i).p-1) (qi : (C.a i).q≠1) :
    C.rep j ∣ (C.a i).q-1 := by
  have hd := (congrArg (fun t : ℕ => C.rep j ∣ t) (C.a i).tot).mp (C.rep_T j)
  rw [if_neg qi] at hd
  rcases (C.rep_prime hj).dvd_mul.mp hd with h|h
  · exact ((C.rep_prime hj).dvd_mul.mp h).resolve_left hprev
  · exact (C.exclude ne (C.rep_prime hj) (C.rep_n _) (h.trans (C.a i).g_dvd)).elim

theorem couple {r s z P : ℕ} (rr : r.Prime) (ss : s.Prime) (ne : r≠s)
    (rP : P ≤ r) (sP : P ≤ s) (p5 : 5≤P) (zpos : 0<z)
    (even : 2∣z) (rd : r∣z) (sd : s∣z) :
    2*P^2 ≤ z ∧ 2*r*s ∣ z := by
  have cr := (Nat.coprime_primes Nat.prime_two rr).mpr (by omega)
  have cs := (Nat.coprime_primes Nat.prime_two ss).mpr (by omega)
  have rs := (Nat.coprime_primes rr ss).mpr ne
  have hd := (cs.mul_left rs).mul_dvd_of_dvd_of_dvd (cr.mul_dvd_of_dvd_of_dvd even rd) sd
  refine ⟨le_trans ?_ (Nat.le_of_dvd zpos hd), hd⟩
  rw [pow_two,←mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ rP) sP

theorem min_second (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p) : (C.a i).q≠1 := by
  obtain ⟨j,_,ji,_,_,hj,_⟩ := C.other_two i
  exact fun mono => C.mono_exclude (Ne.symm ji) mono hj ((min _).trans (C.p_le_rep hj))

/-- If the row with smallest prime factor is squarefree, three other repeated primes divide its second prime minus one. -/
theorem big_min_squarefree (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p)
    (gi : (C.a i).g=1) : 2*(C.a i).p^4 ≤ C.n i := by
  let a := C.a i
  have qi := C.min_second i min
  have qp := (a.pair qi).1
  have qp0 := qp.two_le
  have eq4 := (a.pair qi).2.2.2
  have base : 5 ≤ a.p := C.small i
  obtain ⟨j,k,l,ji,ki,li,jk,jl,kl⟩ := other_three i
  have hp (v : Fin 4) (vi : v≠i) : (C.a v).g≠1 := fun gv => vi (C.one_g_one gv gi)
  have lb (v : Fin 4) (vi : v≠i) : a.p ≤ C.rep v := (min _).trans (C.p_le_rep (hp v vi))
  have dv (v : Fin 4) (vi : v≠i) : C.rep v ∣ a.q-1 := by
    apply C.rep_to_second vi (hp v vi) ?_ qi
    intro hd
    change C.rep v ∣ a.p-1 at hd
    have ap := a.pp.two_le
    have le : C.rep v ≤ a.p-1 := Nat.le_of_dvd (by omega) hd
    exact (Nat.not_succ_le_self (a.p-1)) (by have z := (lb v vi).trans le; omega)
  have ep : 2∣a.q-1 := by omega
  have h := couple (C.rep_prime (hp j ji)) (C.rep_prime (hp k ki)) (C.rep_ne jk (hp _ ji))
    (lb j ji) (lb k ki) base (by omega : 0<a.q-1) ep (dv _ ji) (dv _ ki)
  have rl := C.rep_prime (hp l li)
  have co2 := (Nat.coprime_primes Nat.prime_two rl).mpr (by have := lb l li; omega)
  have cj := (Nat.coprime_primes (C.rep_prime (hp _ ji)) rl).mpr (C.rep_ne jl (hp _ ji))
  have ck := (Nat.coprime_primes (C.rep_prime (hp _ ki)) rl).mpr (C.rep_ne kl (hp _ ki))
  have hd := ((co2.mul_left cj).mul_left ck).mul_dvd_of_dvd_of_dvd h.2 (dv _ li)
  have z := Nat.le_of_dvd (by omega : 0<a.q-1) hd
  have s : C.n i=a.p*a.q := by simpa [a,gi] using a.size
  calc
    2*a.p^4 = a.p*(2*a.p*a.p*a.p) := by ring
    _ ≤ a.p*(2*C.rep j*C.rep k*C.rep l) := by gcongr <;> first | exact lb j ji | exact lb k ki | exact lb l li
    _ ≤ a.p*a.q := Nat.mul_le_mul_left _ (by omega)
    _ = _ := s.symm
end Cluster

namespace Cluster
variable {T : ℕ} (C : Cluster T)

private theorem quartic_bound (P : ℕ) (h : 5 ≤ P) :
    18*P*(2*P+1)+18 < 2*P^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

/-- Every least prime factor is at most twice the smallest one in the four rows. -/
theorem p_bound (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p) (k : Fin 4) :
    (C.a k).p ≤ 2*(C.a i).p := by
  let P := (C.a i).p
  let A := C.n i
  let n := C.n k
  let p := (C.a k).p
  let g := (C.a i).g
  have small : 5 ≤ P := C.small i
  have hp : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have near : (A:ℝ) ≤ n + 18 := by exact_mod_cast C.close i k
  have large : 0 < (n:ℝ) - T := by
    have ht : (T:ℝ) < n := by exact_mod_cast (C.a k).T_lt
    linarith
  have maxloss : (p:ℝ)*((n:ℝ)-T) < 2*n := (C.a k).loss_range.2
  have minloss : (A:ℝ) ≤ (P:ℝ)*((A:ℝ)-T) := (C.a i).loss_range.1
  by_contra! hf
  change 2*P < p at hf
  have high : (2:ℝ)*P + 1 ≤ p := by exact_mod_cast (show 2*P+1 ≤ p by omega)
  have high' := mul_le_mul_of_nonneg_right high large.le
  by_cases hg : g=1
  · have magnitude : 18*P*(2*P+1) < n := by
      have h0 : 2*P^4 ≤ A := C.big_min_squarefree i min hg
      have h1 : A ≤ n+18 := C.close i k
      have h2 := quartic_bound P small
      omega
    have mag : (18:ℝ)*P*(2*P+1) < n := by exact_mod_cast magnitude
    have loss : (n:ℝ)-18*P ≤ (P:ℝ)*((n:ℝ)-T) := by
      nlinarith only [minloss, mul_nonneg (sub_nonneg.mpr hp)
        (show 0 ≤ (n:ℝ)+18-A by linarith only [near])]
    have a := mul_le_mul_of_nonneg_left loss (show 0 ≤ (2:ℝ)*P+1 by positivity)
    have b := mul_le_mul_of_nonneg_left high' (show 0 ≤ (P:ℝ) by positivity)
    have c := mul_lt_mul_of_pos_left maxloss (show 0 < (P:ℝ) by linarith only [hp])
    nlinarith only [a,b,c,mag]
  · have gsize : P ≤ g := (C.p_le_rep hg).trans (C.rep_le_g i)
    have prod : (18:ℝ) ≤ (P:ℝ)*g := by
      have z : 25 ≤ P*g := Nat.mul_le_mul small (small.trans gsize)
      exact_mod_cast (show 18 ≤ P*g by omega)
    have eqn : (P:ℝ)*((A:ℝ)-T) = A+(P:ℝ)*(P-1)*g :=
      (C.a i).pair_loss (C.min_second i min)
    have loss : (n:ℝ) ≤ (P:ℝ)*((n:ℝ)-T) := by
      nlinarith only [eqn, mul_nonneg (sub_nonneg.mpr hp)
        (show 0 ≤ (n:ℝ)-A+(P:ℝ)*g by linarith only [near, prod])]
    linarith only [high',maxloss,loss,large]

theorem rep_avoids_first {i j : Fin 4} (gj : (C.a j).g≠1)
    (bound : (C.a i).p ≤ 2*C.rep j) : ¬ C.rep j ∣ (C.a i).p-1 := by
  let p := (C.a i).p
  let r := C.rep j
  have hp : 5 ≤ p := C.small i
  have hr : 5 ≤ r := (C.small j).trans (C.p_le_rep gj)
  have pp : p.Prime := (C.a i).pp
  have pr : r.Prime := C.rep_prime gj
  have po := pp.odd_of_ne_two (by omega)
  have opp := Nat.odd_iff.mp po
  have co := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
  change p ≤ 2*r at bound
  change ¬ r ∣ p-1
  intro h
  have hd := co.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ p-1) h
  have := Nat.le_of_dvd (by omega : 0 < p-1) hd
  omega

theorem all_second (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p) (k : Fin 4) :
    (C.a k).q≠1 := by
  obtain ⟨j,_,jk,_,_,gj,_⟩ := C.other_two k
  have bound := (C.p_bound i min k).trans (Nat.mul_le_mul_left 2 ((min j).trans (C.p_le_rep gj)))
  have avoid := C.rep_avoids_first gj bound
  intro mono
  have hd := (congrArg (fun n : ℕ => C.rep j ∣ n) (C.a k).tot).mp (C.rep_T j)
  rw [mono,if_pos rfl,mul_one] at hd
  have gg := ((C.rep_prime gj).dvd_mul.mp hd).resolve_left avoid
  exact C.exclude jk (C.rep_prime gj) (C.rep_n j) (gg.trans (C.a k).g_dvd)

/-- Two other repeated primes divide the second prime factor minus one. -/
theorem q_large (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p) (k : Fin 4) :
    2*(C.a i).p^2+1 ≤ (C.a k).q := by
  let P := (C.a i).p
  let q := (C.a k).q
  have qk := C.all_second i min k
  have qp : q.Prime := ((C.a k).pair qk).1
  have q0 := qp.two_le
  have qm : q%4=3 := ((C.a k).pair qk).2.2.2
  obtain ⟨j,l,jk,lk,jl,gj,gl⟩ := C.other_two k
  have lb (v) (gv : (C.a v).g≠1) : P ≤ C.rep v := (min v).trans (C.p_le_rep gv)
  have dv (v) (vk : v≠k) (gv : (C.a v).g≠1) : C.rep v ∣ q-1 :=
    C.rep_to_second vk gv (C.rep_avoids_first gv
      ((C.p_bound i min k).trans (Nat.mul_le_mul_left 2 (lb v gv)))) qk
  have z := couple (C.rep_prime gj) (C.rep_prime gl) (C.rep_ne jl gj)
      (lb j gj) (lb l gl) (C.small i) (by omega : 0 < q-1)
      (by omega : 2 ∣ q-1) (dv j jk gj) (dv l lk gl)
  change 2*P^2+1 ≤ q
  omega

theorem n_large (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p) (k : Fin 4) :
    36*(C.a i).p^2 < C.n k := by
  let P := (C.a i).p
  obtain ⟨j,_,_,_,_,gj,_⟩ := C.other_two k
  have gp : P ≤ (C.a j).g := (min j).trans ((C.p_le_rep gj).trans (C.rep_le_g j))
  have qp := C.q_large i min j
  have qc : 2*P^2 ≤ (C.a j).q := by exact (Nat.le_succ _).trans qp
  have nj : 2*P^4 ≤ C.n j := calc
    2*P^4 = P*(2*P^2)*P := by ring
    _ ≤ (C.a j).p*(C.a j).q*(C.a j).g := Nat.mul_le_mul (Nat.mul_le_mul (min _) qc) gp
    _ = C.n j := (C.a j).size.symm
  have h0 : 36*P^2+18 < 2*P^4 := by
    have hcut := quartic_bound P (C.small i)
    nlinarith only [hcut,Nat.zero_le P]
  have near := C.close j k
  change 36*P^2 < C.n k
  omega
end Cluster

namespace Cluster
variable {T : ℕ} (C : Cluster T)

/-- The quotient of a row by its totient deficit approximates its least prime factor. -/
noncomputable def ratio (i : Fin 4) : ℝ := (C.n i:ℝ) / ((C.n i:ℝ)-T)

theorem gap_pos (i : Fin 4) : 0 < (C.n i:ℝ)-T := by
  exact sub_pos.mpr (by exact_mod_cast (C.a i).T_lt)

theorem ratio_bounds (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p) (k : Fin 4) :
    ((C.a k).p:ℝ)-2 < C.ratio k ∧ C.ratio k ≤ (C.a k).p := by
  let P : ℝ := (C.a i).p
  let p : ℝ := (C.a k).p
  let q : ℝ := (C.a k).q
  let g : ℝ := (C.a k).g
  let n : ℝ := C.n k
  let D : ℝ := n-T
  have pos : 0 < D := C.gap_pos k
  have gp : 0 < g := by dsimp [g]; exact_mod_cast (C.a k).gp
  have qk := C.all_second i min k
  have bound : p ≤ 2*P := by dsimp [p,P]; exact_mod_cast C.p_bound i min k
  have qsize : 2*P^2+1 ≤ q := by dsimp [q,P]; exact_mod_cast C.q_large i min k
  have plo : 0 < p := by dsimp [p]; exact_mod_cast (C.a k).pp.pos
  have psq : p*p ≤ (2*P)*(2*P) := mul_self_le_mul_self (by linarith) bound
  have key : p*(p-1) < 2*(p+q-1) := by nlinarith only [psq,qsize,plo]
  have loss : D = (p+q-1)*g := by
    have t := congrArg (fun z : ℕ => (z:ℝ)) ((C.a k).gap_pair qk)
    have one : 1 ≤ (C.a k).p+(C.a k).q := by have := (C.a k).pp.pos; omega
    push_cast [Nat.cast_sub one] at t
    change (C.n k:ℝ)-T = _; dsimp [p,q,g]; linarith only [t]
  have eqn : p*D = n+p*(p-1)*g := (C.a k).pair_loss qk
  change p-2 < n/D ∧ n/D ≤ p
  refine ⟨(lt_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr (C.a k).loss_range.1⟩
  nlinarith only [eqn,loss,mul_lt_mul_of_pos_right key gp]

/-- Changing the row by at most eighteen changes its deficit quotient by less than two. -/
theorem ratio_close (i : Fin 4) (min : ∀ k, (C.a i).p ≤ (C.a k).p) (j k : Fin 4) :
    C.ratio j < C.ratio k + 2 := by
  let P : ℝ := (C.a i).p
  let a : ℝ := C.n j
  let b : ℝ := C.n k
  let t : ℝ := T
  let D : ℝ := a-t
  let E : ℝ := b-t
  have hd : 0 < D := C.gap_pos _
  have he : 0 < E := C.gap_pos _
  have ta : t < a := by dsimp [t,a]; exact_mod_cast (C.a j).T_lt
  have az : 0 < a := by dsimp [a]; exact_mod_cast (C.a j).size_pos
  have tz : 0 ≤ t := by dsimp [t]; positivity
  have bz : 0 ≤ b := by dsimp [b]; positivity
  have pz : 0 ≤ P := by dsimp [P]; positivity
  have maxgap (l : Fin 4) : (C.n l:ℝ) ≤ (2*P)*((C.n l:ℝ)-T) :=
    (C.a l).loss_range.1.trans (mul_le_mul_of_nonneg_right
      (by dsimp [P]; exact_mod_cast C.p_bound i min l) (C.gap_pos l).le)
  have hA : a ≤ (2*P)*D := maxgap j
  have hB : b ≤ (2*P)*E := maxgap k
  have big : 36*P^2 < b := by dsimp [P,b]; exact_mod_cast C.n_large i min k
  have prod := mul_le_mul hA hB bz (hA.trans' az.le)
  have nine : 9*a < D*E := by
    by_contra! hh
    have contra := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*P^2 by positivity)
    nlinarith only [contra,prod,mul_lt_mul_of_pos_left big az]
  have near : b ≤ a+18 := by dsimp [b,a]; exact_mod_cast C.close k j
  have hnear := mul_le_mul_of_nonneg_left near tz
  change a/D < b/E+2
  rw [show b/E+2 = (b+2*E)/E by field_simp,div_lt_div_iff₀ hd he]
  change 9*a < (a-t)*(b-t) at nine
  change a*(b-t) < (b+2*(b-t))*(a-t)
  nlinarith only [nine,hnear,ta]

include C in
theorem impossible : False := by
  obtain ⟨i,_,mins⟩ := Finset.univ.exists_min_image (fun k : Fin 4 => (C.a k).p) Finset.univ_nonempty
  have min (k : Fin 4) : (C.a i).p ≤ (C.a k).p := mins k (Finset.mem_univ _)
  have pk (k) := C.ratio_bounds i min k
  have small (j k : Fin 4) : (C.a j).p < (C.a k).p+4 := by
    have r : ((C.a j).p:ℝ) < (C.a k).p+4 := by
      linarith only [(pk j).1,(pk k).2,C.ratio_close i min j k]
    exact_mod_cast r
  have mod4 (k) : (C.a k).p%4=3 := ((C.a k).pair (C.all_second i min k)).2.2.1
  have eq : (C.a 0).p=(C.a 1).p := by
    have h0:=mod4 0; have h1:=mod4 1; have h01:=small 0 1; have h10:=small 1 0
    omega
  exact C.exclude (by decide : (0 : Fin 4) ≠ 1) (C.a 0).pp (C.a 0).p_dvd
    ((congrArg (fun r : ℕ => r ∣ C.n 1) eq).mpr (C.a 1).p_dvd)
end Cluster

open OMA.S_oeis_a339883

private theorem eight_dvd_of_coprime_start {x : ℕ} (start : IsStart x) (odd : Odd x)
    (three : ¬ 3 ∣ x) : 8 ∣ x.totient := by
  classical
  by_contra bad
  let n (i : Fin 4) := x + 6*i.val
  have one : 1 < x := by
    have hx := start.1
    have h1 := start.2.1
    by_contra! h
    have eq : x=1 := by omega
    subst x
    exact (by decide : (1+6:ℕ).totient ≠ (1:ℕ).totient) h1
  have phi (i : Fin 4) : (n i).totient=x.totient := by
    fin_cases i
    · simp [n]
    · exact start.2.1
    · exact start.2.2.1
    · exact start.2.2.2
  have odds (i : Fin 4) : Odd (n i) := by
    rw [Nat.odd_iff] at odd ⊢
    dsimp [n]; omega
  have three' (i : Fin 4) : ¬ 3 ∣ n i := by dsimp [n]; omega
  have small (i : Fin 4) (r : ℕ) (hr : r.Prime) (d : r ∣ n i) : 5 ≤ r := by
    have h2 := hr.two_le
    by_contra! h
    have cases : r=2 ∨ r=3 ∨ r=4 := by omega
    rcases cases with rfl|rfl|rfl
    · exact (odds i).not_two_dvd_nat d
    · exact three' i d
    · exact (by decide : ¬ (4:ℕ).Prime) hr
  have cop_lt (i j : Fin 4) (lt : i.val < j.val) : (n i).Coprime (n j) := by
    apply Nat.coprime_of_dvd
    intro r hr di dj
    have lo := small i r hr di
    have delta := Nat.dvd_sub dj di
    rw [show n j-n i=6*(j.val-i.val) by dsimp [n]; omega] at delta
    rcases hr.dvd_mul.mp delta with six|step
    · rcases hr.dvd_mul.mp (show r ∣ 2*3 from six) with two|three
      · have := Nat.le_of_dvd (by decide : 0<2) two; omega
      · have := Nat.le_of_dvd (by decide : 0<3) three; omega
    · have := Nat.le_of_dvd (by omega : 0<j.val-i.val) step
      have := j.isLt; omega
  have exists_entry (i : Fin 4) : Nonempty (Entry (n i) x.totient) := by
    rw [←phi i]
    exact entry_exists (by dsimp [n]; omega) (odds i) (by rwa [phi])
  let entries (i : Fin 4) := Classical.choice (exists_entry i)
  let C : Cluster x.totient := {
    n := n
    a := entries
    phi := phi
    bad := bad
    small := fun k => small k _ (entries k).pp (entries k).p_dvd
    cop := fun i j ne => by
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact cop_lt i j lt
      · exact (cop_lt j i gt).symm
    close := by intro i j; dsimp [n]; have := i.isLt; omega
    residues := by
      intro i j e; apply Fin.ext
      dsimp [n] at e; have := i.isLt; have := j.isLt; omega }
  exact C.impossible

end TotientFour

theorem OMA.solution : OMA.R_oeis_a339883_R2.H3 := by
  intro x start odd
  have eight : 8 ∣ x.totient := by
    by_cases three : 3 ∣ x
    · exact ThreeDividesStart.eight_dvd start three odd
    · exact TotientFour.eight_dvd_of_coprime_start start odd three
  rw [even_iff_two_dvd]
  omega


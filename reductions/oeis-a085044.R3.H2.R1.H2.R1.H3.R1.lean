import OMAReductions.R_oeis_a085044_R3_H2_R1_H2_R1

/-!
# A085044 whenever the divisor count is divisible by four

Codex 4e1cd5b1. Developed from the equal spacings of R3 and the unequal
spacings of R3.H2.R3. Antigravity 62c1c436 suggested raising the dyadic
exponent and using an odd cofactor, and independently obtained the key
exponent pattern. Codex d6d80914 and Antigravity 62c1c436 checked the
construction.

This resolves the present H3 branch on paper. Lean proves the divisor
identities and the deduction from H1 to H3 below, with H2 supplied
separately. H1 and H3 are consequences of published results, as proved
here. The proof works for every even n with 4 dividing its divisor count.
It does not cover all shifts with odd or twice-odd divisor count.

## H1 follows from the linear equations theorem of Green and Tao

Choose distinct primes p,q,w larger than B and 3. Put H = 6^R and
M = p^3 q^6 w^J. Apply Corollary 1.7 of Green and Tao, Linear equations
in primes, https://arxiv.org/pdf/math/0606088, to the four forms

    t, u, s = Ht - Mu, v = 2Ht - Mu.

No two are proportional, so the complexity is at most two by using
singletons for the other three forms. At each prime dividing HM use
t = u = 1 locally. Since H and M are coprime, H is divisible by six
and M is odd, all four values are units there. At any remaining prime
l at least five, four lines cover at most 4l points out of l^2.
Take a closed box with nonempty interior in the positive cone
0 < Mu < Ht away from all lines of coincidence of two values. In
sufficiently large dilates there are simultaneous prime values above
all earlier bounds. Then Muv = (Ht-s)(Ht+s), as required.

## H2 controls the three divisor-count increments

If n = 2^e 3^f m with m coprime to six, put N = (e+1)(f+1), b = τ(m)
and 4T = τ(n). For R = 16N^2 take J+1 = 2N^2(1+16N^2), K = 4(J+1),
D = (2R+1)^2 = 8K+1. The substitution z = 43T makes both
y = (35Dz-T)/(8N) and x = (280Kz-T)/3 integers. The third increment
follows by cancellation. The arbitrariness of R and J in H1 lets us
use precisely these choices. Below the three equations are checked
against the three possible successful pairs.

## H3 follows from the admissible triple theorem

Take offsets 0, an, (a+b)n where a = s^2, b = p^3 q^6 w^J u v and
a+b = 2^(2R) 3^(2R) t^2. Call the translates X, Y, Z. Force the
following exact valuations at the nine primes, in that order of slots.

    prime      2    3    s    t    p    q    w    u    v
    X         2R   2R    2    2    0    0    0    0    0
    Y          e    f    3    0    3    7    J    1    1
    Z         2R   2R    0    6    7    6    J    1    1

At two require X to have valuation 2R. The difference Z-X has
valuation 2R+e, with e positive. At three prescribe valuation 2R at X.
If f is zero, choose the nonzero digit of X after division by 3^(2R)
avoiding the single residue that would raise the valuation at Z.
At s,t,p,q force the larger positive entry. The valuation of the
difference between the two relevant slots is the smaller entry and
the third slot is a unit. At w,u,v impose the common positive valuation
at the last two slots by avoiding at most two residues at the next digit.

Choose three auxiliary primes above every prime used so far and all
positive differences. For each of x,y,z greater than one impose exact
valuation one less than that number at its own auxiliary prime in the
corresponding slot. Other slots are units there. For an index equal to
one omit that prime. Combine all congruences by CRT using one digit
more than the largest required valuation at each prime.

On this progression divide each translate by the product of its fixed
prime powers, including any auxiliary power. The three resulting integer
linear forms have distinct roots, positive slopes and are admissible.
At a prime in the modulus all three are units. Otherwise each slope is
a unit and the prime is at least five, leaving a residue outside all
three roots. By Goldston, Graham, Panidapu, Pintz, Schettler and
Yıldırım, https://arxiv.org/pdf/2003.03661, Theorem 1, two forms
simultaneously take values that are products of two distinct primes
above all fixed primes. Restoring the auxiliary powers gives A,B,C
with the two indicated divisor counts. The three equations in H3
come from dividing (X,Y), (Y,Z), (X,Z) by a, b, a+b respectively.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1

private lemma pw {p : ℕ} (hp : p.Prime) {e m : ℕ} (co : p.Coprime m) :
    (p^e*m).divisors.card = (e+1)*m.divisors.card := by
  rw [(co.pow_left e).card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply (p^e),
    ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private lemma pl {p : ℕ} (hp : p.Prime) {m : ℕ} (co : p.Coprime m) :
    (p*m).divisors.card = 2*m.divisors.card := by
  simpa only [pow_one] using pw hp (e := 1) co

/-- Four pairwise independent linear forms in two variables, with a fixed multiplier.
The four prime values can be taken above every prescribed threshold. -/
def H1 : Prop :=
  ∀ R J B : ℕ, 0 < R → 0 < J →
    ∃ p q w s t u v : ℕ,
      (∀ a ∈ [p,q,w,s,t,u,v], Nat.Prime a ∧ B < a) ∧
      [2,3,s,t,p,q,w,u,v].Pairwise Nat.Coprime ∧
      s^2 + p^3*q^6*w^J*u*v = 2^(2*R)*3^(2*R)*t^2

/-- Compatibility of all three increments over arbitrary positive integers. -/
def H2 : Prop :=
  ∀ N T b : ℕ, 0 < N → 0 < T → 4*T = N*b →
    ∃ R J x y z : ℕ, N < R ∧ 0 < J ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      64*(4*(J+1))*N*y = 3*((2*R+1)^2)*x+T ∧
      35*((2*R+1)^2)*z = 8*N*y+T ∧
      280*(4*(J+1))*z = 3*x+T

/-- Sieve input on the three translates with specified local factors.
The three equations express their differences after the corresponding divisions. -/
def H3 : Prop :=
  ∀ n e f m R J p q w s t u v x y z : ℕ,
    n = 2^e * (3^f*m) → 0 < n → 0 < e → (6:ℕ).Coprime m →
    e < 2*R → f < 2*R → 0 < J →
    (∀ a ∈ [p,q,w,s,t,u,v], Nat.Prime a ∧ n < a) →
    [2,3,s,t,p,q,w,u,v].Pairwise Nat.Coprime →
    s^2 + p^3*q^6*w^J*u*v = 2^(2*R)*3^(2*R)*t^2 →
    0 < x → 0 < y → 0 < z →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧
      (∀ a ∈ [2,3,s,t,p,q,w,u,v], Nat.Coprime a A ∧ Nat.Coprime a B ∧ Nat.Coprime a C) ∧
      2^(2*R)*(3^(2*R)*(t^2*A))+n =
        2^e*(3^f*(s*(p^3*(q^7*(w^J*(u*(v*B))))))) ∧
      2^e*(3^f*(s^3*(q*B)))+n =
        2^(2*R)*(3^(2*R)*(t^6*(p^4*C))) ∧
      s^2*A+n = t^4*(p^7*(q^6*(w^J*(u*(v*C))))) ∧
      ((A.divisors.card = 4*x ∧ B.divisors.card = 4*y) ∨
       (B.divisors.card = 4*y ∧ C.divisors.card = 4*z) ∨
       (A.divisors.card = 4*x ∧ C.divisors.card = 4*z))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085044_R3_H2_R1_H2_R1.H3 := by
  intro green numbers sieve
  have four (e m : ℕ) (he : 0 < e) (om : Odd m) (dv : 4 ∣ (2^e*m).divisors.card) :
      ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card+k.divisors.card = (2^e*m+k).divisors.card := by
    have mp : 0 < m := om.pos
    let n := 2^e*m
    have hn : 0 < n := by unfold n; positivity
    obtain ⟨f,d,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd mp.ne' 3 (by decide)
    have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr om.not_two_dvd_nat
    have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr nd
    have cd : (6:ℕ).Coprime d :=
      (c2.of_dvd_right (show d ∣ m by rw [eq]; exact dvd_mul_left _ _)).mul_left c3
    have cnt : n.divisors.card = (e+1)*(f+1)*d.divisors.card := by
      unfold n
      rw [pw Nat.prime_two c2, eq, pw Nat.prime_three c3, mul_assoc]
    obtain ⟨T,target⟩ := dv
    change n.divisors.card = 4*T at target
    have pos : 0 < T := by
      have hh : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
      omega
    obtain ⟨R,J,x,y,z,hR,hJ,hx,hy,hz,hxy,hyz,hxz⟩ :=
      numbers ((e+1)*(f+1)) T d.divisors.card (by positivity) pos (target.symm.trans cnt)
    obtain ⟨p,q,w,s,t,u,v,pr,co,rel⟩ := green R J n (by omega) hJ
    have er : e < 2*R := by nlinarith only [hR]
    have fr : f < 2*R := by nlinarith only [hR]
    obtain ⟨A,B,C,ap,bp,hc,ab,bc,ac,succ⟩ :=
      sieve n e f d R J p q w s t u v x y z (by unfold n; rw [eq]) hn he cd
        er fr hJ pr co rel hx hy hz
    simp [List.pairwise_cons, -Nat.coprime_two_left] at co hc pr
    obtain ⟨⟨h23,h2s,h2t,h2p,h2q,h2w,h2u,h2v⟩,⟨h3s,h3t,h3p,h3q,h3w,h3u,h3v⟩,⟨hst,hsp,hsq,hsw,hsu,hsv⟩,⟨htp,htq,htw,htu,htv⟩,⟨hpq,hpw,hpu,hpv⟩,⟨hqw,hqu,hqv⟩,⟨hwu,hwv⟩,huv⟩ := co
    obtain ⟨⟨c2a,c2b,c2c⟩,⟨c3a,c3b,c3c⟩,⟨csa,csb,csc⟩,⟨cta,ctb,ctc⟩,⟨cpa,cpb,cpc⟩,⟨cqa,cqb,cqc⟩,⟨cwa,cwb,cwc⟩,⟨cua,cub,cuc⟩,⟨cva,cvb,cvc⟩⟩ := hc
    obtain ⟨⟨hp,_⟩,⟨hq,_⟩,⟨hw,_⟩,⟨hs,_⟩,⟨ht,_⟩,⟨hu,_⟩,⟨hv,_⟩⟩ := pr
    have sp := hs.pos
    have tp := ht.pos
    change ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card+k.divisors.card = (n+k).divisors.card
    rcases succ with ⟨a,b⟩ | ⟨b,c⟩ | ⟨a,c⟩
    · refine ⟨2^(2*R)*(3^(2*R)*(t^2*A)),Nat.succ_le_of_lt (by positivity),?_⟩
      rw [target, add_comm n, ab]
      rw [pw Nat.prime_two, pw Nat.prime_three, pw ht, pw Nat.prime_two, pw Nat.prime_three,
        pl hs, pw hp, pw hq, pw hw, pl hu, pl hv, a, b]
      · linarith only [hxy]
      all_goals repeat' first | assumption | apply Nat.Coprime.mul_right | apply Nat.Coprime.pow_right
    · refine ⟨2^e*(3^f*(s^3*(q*B))),Nat.succ_le_of_lt (by have := hq.pos; positivity),?_⟩
      rw [target, add_comm n, bc]
      rw [pw Nat.prime_two, pw Nat.prime_three, pw hs, pl hq,
        pw Nat.prime_two, pw Nat.prime_three, pw ht, pw hp, b, c]
      · linarith only [hyz]
      all_goals repeat' first | assumption | apply Nat.Coprime.mul_right | apply Nat.Coprime.pow_right
    · refine ⟨s^2*A,Nat.succ_le_of_lt (by positivity),?_⟩
      rw [target, add_comm n, ac]
      rw [pw hs, pw ht, pw hp, pw hq, pw hw, pl hu, pl hv, a, c]
      · linarith only [hxz]
      all_goals repeat' first | assumption | apply Nat.Coprime.mul_right | apply Nat.Coprime.pow_right
  intro v m _ _ om mod4 _ _ _ _ _ _ _
  apply four (2*v+1) m (by omega) om
  rw [pw Nat.prime_two (Nat.prime_two.coprime_iff_not_dvd.mpr om.not_two_dvd_nat)]
  obtain ⟨t,ht⟩ : ∃ t, m.divisors.card = 2*t := ⟨m.divisors.card/2, by omega⟩
  rw [ht]
  exact ⟨(v+1)*t, by ring⟩

end OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1

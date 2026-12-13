import OMAReductions.R_oeis_a066023_R4

/-!
Reduction of the large canonical divisor chart. The gap estimate couples the
deficit of A below n to the distance between the primitive carries. The
integral shifted chart has no adjacent carries, including at the prime 7.
The three remaining cases distinguish the integral shift and the two types
of fractional shift. Canonical carry identities use the merged R4 chart.
-/
namespace OMA.R_oeis_a066023_R4_H1_R1

private theorem canonical_equations {n k A L D S : ℤ} (hs0 : S ≠ 0)
    (hs : S = A * n^2 + L) (hbase : n^7 + 1 = D * S)
    (hk : k * S + A = L * n^5) : A * D + k = n^5 ∧ L * D = k * n^2 + 1 := by
  have hmul : S * (n^5 - k) = S * (D * A) := by
    linear_combination n^5 * hs - hk + A * hbase
  have hcut := mul_left_cancel₀ hs0 hmul
  have had : A * D + k = n^5 := by linear_combination -hcut
  refine ⟨had, ?_⟩
  linear_combination -hbase - D * hs - n^2 * had

private theorem canonical_nat {n A L D k : ℕ} (hL : 0 < L)
    (hbase : n^7+1 = D*(A*n^2+L)) (hk : k*(A*n^2+L)+A = L*n^5) :
    A*D+k = n^5 ∧ L*D = k*n^2+1 := by
  have hb : (n:ℤ)^7+1 = D*((A:ℤ)*n^2+L) := by exact_mod_cast hbase
  have hc : (k:ℤ)*((A:ℤ)*n^2+L)+A = L*(n:ℤ)^5 := by exact_mod_cast hk
  have hLp : (0:ℤ) < L := by exact_mod_cast hL
  have hs : (A:ℤ)*n^2+L ≠ 0 := ne_of_gt (by positivity)
  obtain ⟨he1, he2⟩ := canonical_equations hs rfl hb hc
  exact ⟨by exact_mod_cast he1, by exact_mod_cast he2⟩

private theorem no_square_seven (n : ℤ) : ¬ (49 : ℤ) ∣ (n^6-n^5+n^4-n^3+n^2-n+1) := by
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr h
  push_cast at hz
  exact (show ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 by decide) n hz

private theorem complementary_carry {n A L : ℤ} (hF : A*n^2+L ∣ (n^6-n^5+n^4-n^3+n^2-n+1)) :
    ∃ c : ℤ, c*(A*n^2+L) = n*L^3-A^3 := by
  have hN : A*n^2+L ∣ n^7+1 := hF.trans ⟨n+1, by ring⟩
  obtain ⟨D,hD⟩ := hN
  refine ⟨n*(L^2-L*(A*n^2)+(A*n^2)^2)-A^3*D,?_⟩
  linear_combination A^3*hD

private theorem common_shift_divides_seven {n S : ℤ} (hS : S ∣ (n^6-n^5+n^4-n^3+n^2-n+1)) :
    S.gcd (n+1) ∣ 7 := by
  apply Int.natCast_dvd_natCast.mp
  have hleft := (Int.gcd_dvd_left S (n+1)).trans hS
  have hright := Int.gcd_dvd_right S (n+1)
  have h7 : (7:ℤ) = (n^6-n^5+n^4-n^3+n^2-n+1) - (n+1)*(n^5-2*n^4+3*n^3-4*n^2+5*n-6) := by
    ring
  change (↑(S.gcd (n+1)) : ℤ) ∣ (7:ℤ)
  rw [h7]
  exact Int.dvd_sub hleft (hright.mul_right _)

private theorem integral_second_carry {n A L c : ℤ} (hS0 : A*n^2+L ≠ 0)
    (hS : A*n^2+L ∣ (n^6-n^5+n^4-n^3+n^2-n+1)) (hc : c*(A*n^2+L) = n*L^3-A^3) :
    n+1 ∣ c+(A^2-A*L+L^2) := by
  let S := A*n^2+L
  let Q := A^2-A*L+L^2
  let X := A*Q*(n-1)+L^3
  have hrel : (c+Q)*S = (n+1)*X := by
    dsimp [Q,S,X]
    linear_combination hc
  have hd := common_shift_divides_seven hS
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with hone | hseven
  · apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := S)
    · exact ⟨X, by rw [mul_comm, hrel]⟩
    · rwa [Int.gcd_comm]
  · have hn7 : (7:ℤ) ∣ n+1 := by
      have hh := Int.gcd_dvd_right S (n+1)
      rwa [hseven] at hh
    have hS7 : (7:ℤ) ∣ S := by
      have hh := Int.gcd_dvd_left S (n+1)
      rwa [hseven] at hh
    have hX7 : (7:ℤ) ∣ X := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd X 7).mp
      have hNZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hn7
      have hSZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hS7
      dsimp [S] at hSZ
      push_cast at hNZ hSZ
      have hNZ' : (n : ZMod 7) = -1 := eq_neg_of_add_eq_zero_left hNZ
      rw [hNZ'] at hSZ
      norm_num at hSZ
      have hLZ : (L : ZMod 7) = -(A : ZMod 7) := eq_neg_of_add_eq_zero_right hSZ
      dsimp [X,Q]
      push_cast
      rw [hNZ', hLZ]
      have hz7 : (7 : ZMod 7) = 0 := by decide
      linear_combination -(A : ZMod 7)^3 * hz7
    obtain ⟨T,N,hTN,hTS,hNN⟩ := Int.exists_gcd_one
      (show 0 < S.gcd (n+1) by rw [hseven]; decide)
    rw [hseven] at hTS hNN
    push_cast at hTS hNN
    obtain ⟨Y,hY⟩ := hX7
    have hpartial : (c+Q)*T = N*X := by
      apply mul_right_cancel₀ (by decide : (7:ℤ) ≠ 0)
      linear_combination hrel - (c+Q)*hTS + X*hNN
    have hTgcd : T.gcd 7 = 1 := by
      have hh : T.gcd 7 ∣ 7 := by exact_mod_cast Int.gcd_dvd_right T 7
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hh with h | h
      · exact h
      · exfalso
        have ht : (7:ℤ) ∣ T := by
          have hz := Int.gcd_dvd_left T 7
          rwa [h] at hz
        obtain ⟨W,hW⟩ := ht
        apply no_square_seven n
        exact (show (49:ℤ) ∣ S from ⟨W, by linear_combination hTS + 7*hW⟩).trans hS
    have hTX : T ∣ X := Int.dvd_of_dvd_mul_right_of_gcd_one
      ⟨c+Q, by linear_combination -hpartial⟩ hTN
    have hTY : T ∣ Y := Int.dvd_of_dvd_mul_right_of_gcd_one (hY ▸ hTX) hTgcd
    obtain ⟨Z,hZ⟩ := hTY
    have hSX : S ∣ X := ⟨Z, by linear_combination hY + 7*hZ - Z*hTS⟩
    obtain ⟨e,he⟩ := hSX
    refine ⟨e,?_⟩
    apply mul_right_cancel₀ hS0
    linear_combination hrel + (n+1)*he

private theorem adjacent_with_cubic_carry {n A c : ℤ} (hA : 2 ≤ A) (hnA : A < n)
    (hc0 : 0 < c) (hF : A*n^2+(A-1) ∣ (n^6-n^5+n^4-n^3+n^2-n+1))
    (hc : c*(A*n^2+(A-1)) = n*(A-1)^3-A^3) : False := by
  have hn : 0 < n := by omega
  have hA0 : 0 < A := by omega
  have hS : 0 < A*n^2+(A-1) := by nlinarith [mul_pos hA0 (sq_pos_of_pos hn)]
  have hpow : (A-1)^3 < A^3 := pow_lt_pow_left₀ (by omega) (by omega) (by decide)
  have hAc : c < A := by
    apply lt_of_mul_lt_mul_right _ hS.le
    rw [hc]
    nlinarith only [mul_lt_mul_of_pos_left hpow hn,
      mul_lt_mul_of_pos_left hnA (show 0 < A^2*n by positivity),
      mul_pos hA0 (show 0 < A-1 by omega), pow_pos hA0 3]
  obtain ⟨e,he⟩ := integral_second_carry hS.ne' hF hc
  let s := e-c
  have hs : s*(n+1) = A^2-A+1-n*c := by dsimp [s]; linear_combination -he
  let k := n*(A^2-3*A+3)-A^2-c*(n^2+1)
  have hkDef : k = n*(A^2-3*A+3)-A^2-c*(n^2+1) := rfl
  have hk : n = k*A+c := by dsimp [k]; linear_combination hc
  have hk0 : 0 < k := (mul_pos_iff_of_pos_right hA0).mp (show 0 < k*A by omega)
  have hnum : (s*(n+1)-2*A+2)*n = A^2+c+k := by
    linear_combination n*hs - hkDef
  have hs0 : 0 < s := by
    have hnum0 : 0 < A^2+c+k := by positivity
    have hp : 0 < s*(n+1)-2*A+2 := (mul_pos_iff_of_pos_right hn).mp (hnum ▸ hnum0)
    exact (mul_pos_iff_of_pos_right (show 0<n+1 by omega)).mp (by omega)
  have hck : c+k < n := by
    nlinarith only [hk, mul_pos hk0 (show 0 < A-1 by omega)]
  have hnumlt : s*(n+1)-2*A+2 < A+1 := by
    apply lt_of_mul_lt_mul_right _ hn.le
    rw [hnum]
    nlinarith only [hck, mul_lt_mul_of_pos_left hnA hA0]
  have hsk : s*k < 3 := by
    apply lt_of_mul_lt_mul_right _ hA0.le
    nlinarith only [hnumlt, mul_pos hs0 (show 0 < c+1 by omega),
      congrArg (fun t : ℤ => s*t) hk]
  have hs2 : s ≤ 2 := by
    nlinarith only [hsk, mul_nonneg hs0.le (show 0 ≤ k-1 by omega)]
  have hk2 : k ≤ 2 := by
    nlinarith only [hsk, mul_nonneg hk0.le (show 0 ≤ s-1 by omega)]
  have hexact : k = n*((s*k-2)*A+(s-1)*c+2)-A+1-s-c := by
    linear_combination hkDef - (n-1)*hs + n*s*hk
  rcases (show s=1 ∨ s=2 by omega) with hsOne | hsTwo <;>
    rcases (show k=1 ∨ k=2 by omega) with hkOne | hkTwo
  · rw [hsOne, hkOne] at hexact
    nlinarith only [hexact, mul_nonpos_of_nonneg_of_nonpos hn.le (show 2-A ≤ 0 by omega),hA,hc0]
  · rw [hsOne, hkTwo] at hexact
    rw [hkTwo] at hk
    nlinarith only [hexact,hk,hA,hc0]
  · rw [hsTwo, hkOne] at hexact
    rw [hkOne] at hk
    nlinarith only [hexact,hk,hA,hc0,mul_pos hn hc0]
  · rw [hsTwo, hkTwo] at hsk
    norm_num at hsk

/-- The integral shifted chart has no adjacent primitive carries. -/
private theorem adjacent_impossible {n A : ℤ} (hA : 2 ≤ A) (hnA : A < n)
    (hheight : n*A < (A-1)^3) (hF : A*n^2+(A-1) ∣ (n^6-n^5+n^4-n^3+n^2-n+1)) : False := by
  obtain ⟨c,hc⟩ := complementary_carry hF
  have hn : 0 < n := by omega
  have hS : 0 < A*n^2+(A-1) := by nlinarith [mul_pos (show 0<A by omega) (sq_pos_of_pos hn)]
  refine adjacent_with_cubic_carry hA hnA ?_ hF hc
  apply (mul_pos_iff_of_pos_right hS).mp
  rw [hc]
  nlinarith only [mul_lt_mul_of_pos_left hheight hn,
    mul_lt_mul_of_pos_left hnA (show 0 < A*n by positivity),
    mul_lt_mul_of_pos_left hnA (show 0 < A^2 by positivity)]

private theorem phi_dvd_of_split {n A L b : ℤ} (hn : 0 < n)
    (hSplit : (n+1)*b*(A*n^2+L) = n^7+1) : A*n^2+L ∣ (n^6-n^5+n^4-n^3+n^2-n+1) := by
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ (show n+1 ≠ 0 by omega)
  have hFactor : (n+1)*(n^6-n^5+n^4-n^3+n^2-n+1) = n^7+1 := by ring
  linear_combination hFactor - hSplit

/-- A shifted-integral normalized divisor cannot have primitive carries differing by one. -/
private theorem gap_ne_one_of_split {n A L b : ℤ} (hL : 0 < L) (hnA : A < n)
    (hheight : n*A < L^3) (hSplit : (n+1)*b*(A*n^2+L) = n^7+1) : A-L ≠ 1 := by
  intro hgap
  have hLA : L = A-1 := by omega
  have hA : 2 ≤ A := by omega
  have hF := phi_dvd_of_split (show 0 < n by omega) hSplit
  rw [hLA] at hheight hF
  exact adjacent_impossible hA hnA hheight hF

/-- The top carry deficit and the gap between the two carries constrain one another. -/
private theorem gap_and_deficit {n A c b d k : ℤ}
    (hA : 0<A) (hb : 0<b) (hd : 0<d) (hAd : d<A) (hcn : c<A)
    (hbase : n=A+b)
    (hk : n*d^2=k*A+c)
    (hc : c*(A*n^2+(A-d))=n*(A-d)^3-A^3) :
    n ≤ b*(d^2+2)+3*d := by
  have hcarry : A*(k-d^2)=b*d^2-c := by
    linear_combination -hk+d^2*hbase
  have hbd : 0<b*d^2 := by positivity
  have hklo : d^2≤k := by
    by_contra! hbad
    have hmul := mul_le_mul_of_nonneg_left (show k-d^2≤(-1:ℤ) by omega) hA.le
    nlinarith only [hmul,hcarry,hbd,hcn]
  have hcle : c≤b*d^2 := by
    rw [← sub_nonneg, ← hcarry]
    exact mul_nonneg hA.le (sub_nonneg.mpr hklo)
  have hbracket : 0 < (A-d)^3-A*n*(A-b-3*d) := by
    rw [hbase, show (A-d)^3-A*(A+b)*(A-b-3*d) = d^2*(3*A-d)+A*b^2+3*A*b*d by ring]
    have h : 0 < 3*A-d := by omega
    positivity
  have hcL : c*(A-d)<A^2 := by
    have h1 := mul_lt_mul_of_pos_right hcn (show 0<A-d by omega)
    have h2 := mul_le_mul_of_nonneg_left (show A-d≤A by omega) hA.le
    nlinarith only [h1,h2]
  have hn : 0<n := by omega
  have hsquare := pow_le_pow_left₀ (show 0≤A+1 by omega) (show A+1≤n by omega) 2
  have htrim : 0 < A*n^2-A^3-c*(A-d) := by
    have hm := mul_le_mul_of_nonneg_left hsquare hA.le
    nlinarith only [hm,hcL,hA,sq_nonneg A]
  have hpos : 0 < A*n^2*(c-(A-b-3*d-1)) := by
    rw [show A*n^2*(c-(A-b-3*d-1)) =
      n*((A-d)^3-A*n*(A-b-3*d))+(A*n^2-A^3-c*(A-d)) by linear_combination hc]
    positivity
  have hnear := (mul_pos_iff_of_pos_left (show 0<A*n^2 by positivity)).mp hpos
  calc
    n ≤ b*d^2+2*b+3*d := by omega
    _ = b*(d^2+2)+3*d := by ring

private theorem gap_and_deficit_of_complement {n A L D : ℤ}
    (hL : 0<L) (hLA : L<A) (hAn : A<n)
    (hcop : IsCoprime A L) (hDS : n^7+1=D*(A*n^2+L)) :
    n ≤ (n-A)*((A-L)^2+2)+3*(A-L) := by
  let S := A*n^2+L
  have hA : 0<A := by omega
  have hn : 0<n := by omega
  have hS : 0<S := by dsimp [S]; positivity
  have hcd : S ∣ n*L^3-A^3 := by
    refine ⟨n*(L^2-L*A*n^2+A^2*n^4)-A^3*D, ?_⟩
    dsimp [S]
    linear_combination -A^3*hDS
  obtain ⟨c, hc⟩ := hcd
  have h2 := pow_lt_pow_left₀ hLA hL.le (show (3:ℕ)≠0 by decide)
  have hcA : c<A := by
    apply lt_of_mul_lt_mul_right _ hS.le
    rw [mul_comm c S, ← hc]
    have hm := mul_lt_mul_of_pos_left h2 hn
    have ht := mul_lt_mul_of_pos_right hAn (show 0<A^2*n by positivity)
    have hp : 0<A*L := by positivity
    dsimp [S]
    nlinarith only [hm,ht,hp,pow_pos hA 3]
  have hLd : A ∣ L*(n*(A-L)^2-c) := by
    refine ⟨A^2+c*n^2+n*L*(A-2*L), ?_⟩
    dsimp [S] at hc
    linear_combination hc
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hLd
  refine gap_and_deficit (k := k) hA (by omega) (by omega) (by omega) hcA (by omega) ?_ ?_
  · linear_combination hk
  · dsimp [S] at hc
    linear_combination -hc

private theorem gap_and_deficit_of_r4_coordinates {n A L D m : ℕ}
    (hn : 1<n) (hA : 0<A) (hL : 0<L) (hAn : A<n) (hnA : n<A^2)
    (hcop : A.Coprime L) (hDS : n^7+1=D*(A*n^2+L))
    (hm : m*(A*n^2+L)+A=L*n^5) (hmn : m<n^3) :
    L<A ∧ n ≤ (n-A)*((A-L)^2+2)+3*(A-L) := by
  have hAZ : (0:ℤ)<A := by exact_mod_cast hA
  have hnZ : (2:ℤ)≤n := by exact_mod_cast (show 2≤n by omega)
  have hmZ : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast hmn
  have hAnZ : (A:ℤ)<n := by exact_mod_cast hAn
  have hLA : L<A := by
    by_contra! hbad
    have hne : A≠L := by
      intro he
      have hOne : L=1 := by simpa [he, Nat.coprime_iff_gcd_eq_one] using hcop
      have hEq : A=1 := he.trans hOne
      rw [hEq] at hnA
      norm_num at hnA
      omega
    have hALZ : (A:ℤ)+1≤L := by exact_mod_cast (show A+1≤L by omega)
    have hdiff : (0:ℤ)<(n:ℤ)^5-m := by
      have hn53 : (n:ℤ)^3≤(n:ℤ)^5 := by
        have hp := mul_nonneg (show 0≤(n:ℤ)^3 by positivity)
          (show 0≤(n:ℤ)^2-1 by nlinarith only [sq_nonneg ((n:ℤ)-2), hnZ])
        nlinarith only [hp]
      omega
    have hprod := mul_le_mul_of_nonneg_right (show (1:ℤ)≤(L:ℤ)-A by omega) hdiff.le
    have hquot := mul_lt_mul_of_pos_left hmZ (show 0<(n:ℤ)^2+1 by positivity)
    have hprodA : (A:ℤ)*(((n:ℤ)^2+1)*m+1-(n:ℤ)^5)<(A:ℤ)*((n:ℤ)^3+1) := by
      apply mul_lt_mul_of_pos_left _ hAZ
      nlinarith only [hquot]
    have ht : (A:ℤ)*((n:ℤ)^3+1)<(n:ℤ)*((n:ℤ)^3+1) :=
      mul_lt_mul_of_pos_right hAnZ (by positivity)
    have hlo : (n:ℤ)*((n:ℤ)^3+1)≤(n:ℤ)^5-(n:ℤ)^3 := by
      have hbig := mul_nonneg (show (0:ℤ)≤(n:ℤ)^3 by positivity)
        (show (0:ℤ)≤((n:ℤ)-2)*((n:ℤ)+1) by positivity)
      have hcube := mul_nonneg (show (0:ℤ)≤n by omega) (show (0:ℤ)≤(n:ℤ)^2-1 by
        nlinarith only [sq_nonneg ((n:ℤ)-2), hnZ])
      nlinarith only [hbig,hcube]
    have he : ((L:ℤ)-A)*((n:ℤ)^5-m)=(A:ℤ)*(((n:ℤ)^2+1)*m+1-(n:ℤ)^5) := by
      have hm' : (m:ℤ)*((A:ℤ)*(n:ℤ)^2+L)+A=(L:ℤ)*(n:ℤ)^5 := by exact_mod_cast hm
      linear_combination -hm'
    nlinarith only [hprod,hprodA,ht,hlo,hmZ,he]
  have hcopZ : IsCoprime (A:ℤ) (L:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  have hDSZ : (n:ℤ)^7+1=(D:ℤ)*((A:ℤ)*(n:ℤ)^2+L) := by exact_mod_cast hDS
  have hg := gap_and_deficit_of_complement (by exact_mod_cast hL) (by exact_mod_cast hLA) hAnZ hcopZ hDSZ
  have hcast : (((n-A)*((A-L)^2+2)+3*(A-L) : ℕ) : ℤ) =
      ((n:ℤ)-A)*(((A:ℤ)-L)^2+2)+3*((A:ℤ)-L) := by
    push_cast [Nat.cast_sub hAn.le, Nat.cast_sub hLA.le]
    rfl
  exact ⟨hLA, by exact_mod_cast (hcast ▸ hg)⟩

private theorem integral_D {n A L D k v : ℤ} (hcop : IsCoprime A L)
    (hv : k+1=(n+1)*v) (hA : A*D+k=n^5) (hL : L*D=k*n^2+1) : n+1 ∣ D := by
  let G := n^4-n^3+n^2-n+1
  have ha : A*D=(n+1)*(G-v) := by
    dsimp [G]
    linear_combination hA - hv
  have hl : L*D=(n+1)*(v*n^2-(n-1)) := by
    linear_combination hL + n^2*hv
  obtain ⟨x,y,hxy⟩ := hcop
  refine ⟨x*(G-v)+y*(v*n^2-(n-1)),?_⟩
  linear_combination x*ha + y*hl - D*hxy

/-- Integral shifted roots have a carry gap of at least two. -/
def H1 : Prop :=
  ∀ n A L D k : ℕ, 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) →
    n+1 ∣ k+1 → n+1 ∣ D →
    n^7+1=D*(A*n^2+L) → A*n^2+L ∣ A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 → ¬ (n^7+1 ∣ k^7+1)

/-- Adjacent fractional carries force the direction A to lie below (2n+3)/3. -/
def H2 : Prop :=
  ∀ n A D k : ℕ, 1<n → 2≤A → A<n → n<A^2 → n*A<(A-1)^3 →
    n≤3*(n-A)+3 → (¬ (n+1 ∣ k+1)) →
    n^7+1=D*(A*n^2+(A-1)) → A*n^2+(A-1) ∣ A^7+(A-1)^7 → D^2<n^9 →
    A*D+k=n^5 → (A-1)*D=k*n^2+1 → n<k → k<n^3 → ¬ (n^7+1 ∣ k^7+1)

/-- Nonadjacent fractional carries obey the coupled gap and deficit bound. -/
def H3 : Prop :=
  ∀ n A L D k : ℕ, 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) → (¬ (n+1 ∣ k+1)) →
    n^7+1=D*(A*n^2+L) → A*n^2+L ∣ A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 → ¬ (n^7+1 ∣ k^7+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R4.H1 := by
  intro integral adjacent fractional n A L D hn hA hL hcop hAn hsquare hheight
    S hbase hnorm hDsq k hcoord hk hkt hroot
  change n^7+1=D*(A*n^2+L) at hbase
  change A*n^2+L ∣ A^7+L^7 at hnorm
  change k*(A*n^2+L)+A=L*n^5 at hcoord
  have hA2 : 2≤A := by
    by_contra! ha
    have ha1 : A=1 := by omega
    simp [ha1] at hsquare
    omega
  obtain ⟨he1,he2⟩ := canonical_nat hL hbase hcoord
  obtain ⟨hLA,hbound⟩ := gap_and_deficit_of_r4_coordinates hn hA hL hAn hsquare hcop hbase hcoord hkt
  have hLz : (0:ℤ)<L := by exact_mod_cast hL
  have hAnz : (A:ℤ)<n := by exact_mod_cast hAn
  have hheightz : (n:ℤ)*A<(L:ℤ)^3 := by exact_mod_cast hheight
  have hbasez : (n:ℤ)^7+1=D*((A:ℤ)*n^2+L) := by exact_mod_cast hbase
  by_cases hshift : n+1 ∣ k+1
  · obtain ⟨v,hv⟩ := hshift
    have hvz : (k:ℤ)+1=((n:ℤ)+1)*v := by exact_mod_cast hv
    have he1z : (A:ℤ)*D+k=(n:ℤ)^5 := by exact_mod_cast he1
    have he2z : (L:ℤ)*D=k*(n:ℤ)^2+1 := by exact_mod_cast he2
    have hdvd := integral_D hcop.isCoprime hvz he1z he2z
    have hdvdNat : n+1 ∣ D := by exact_mod_cast hdvd
    obtain ⟨B,hB⟩ := hdvd
    have hSplit : ((n:ℤ)+1)*B*((A:ℤ)*n^2+L)=(n:ℤ)^7+1 := by
      rw [← hB, ← hbasez]
    have hgap := gap_ne_one_of_split hLz hAnz hheightz hSplit
    have hgap2 : L+2≤A := by omega
    exact integral n A L D k hn hL hgap2 hcop hAn hsquare hheight hbound ⟨v,hv⟩ hdvdNat
      hbase hnorm hDsq he1 he2 hk hkt hroot
  · by_cases hgap : L+1=A
    · have hl : L=A-1 := by omega
      rw [hl] at hheight hbound hbase hnorm he2
      have hsub : A-(A-1)=1 := by omega
      rw [hsub] at hbound
      have hcut : n≤3*(n-A)+3 := by
        simpa only [one_pow, show 1+2=3 by decide, Nat.mul_comm (n-A), mul_one] using hbound
      exact adjacent n A D k hn hA2 hAn hsquare hheight hcut hshift
        hbase hnorm hDsq he1 he2 hk hkt hroot
    · exact fractional n A L D k hn hL (by omega) hcop hAn hsquare hheight hbound hshift
        hbase hnorm hDsq he1 he2 hk hkt hroot

end OMA.R_oeis_a066023_R4_H1_R1

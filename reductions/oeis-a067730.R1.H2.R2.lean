import OMAReductions.R_oeis_a067730_R1

-- For the motivating failed inequality, see desk notes #155173 and #827917.
namespace OMA.R_oeis_a067730_R1_H2_R2
open ArithmeticFunction Finset

/-- The abundancies of the prime-deletion cofactors of a non-prime-power cannot all equal one integer. -/
def H1 : Prop := ∀ m K : ℕ, 2 ≤ m.primeFactors.card →
  ∃ r ∈ m.primeFactors, sigma 1 (m/r) ≠ K*(m/r)

/-- For fixed positive cofactors A,b,c, inspect their finitely many divisors.
Each triple of divisors yields at most one candidate center and three forced quotients.
The test uses divisor sums only of the cofactors and their divisors. -/
def H2 : Prop := ∀ A b c i j k : ℕ, 0 < A → 0 < b → 0 < c → i ∣ 2*A → j ∣ b → k ∣ c →
  let U : ℤ := sigma 1 (2*A)
  let V : ℤ := sigma 1 b
  let W : ℤ := sigma 1 c
  let D := (b:ℤ)*U*c-A*V*c-A*b*W
  let N := (A:ℤ)*b*c*((sigma 1 j:ℤ)+sigma 1 k-sigma 1 i)+A*b*W-A*c*V
  D ≠ 0 → D ∣ N →
  let n := (N/D).toNat
  let p := n/A
  let q := (n-1)/b
  let r := (n+1)/c
  ¬ (470 < n ∧ Even n ∧ (n-1).primeFactors.card ≤ 3 ∧ 4 ≤ (n+1).primeFactors.card ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ A*p=n ∧ b*q+1=n ∧ c*r=n+1 ∧
      i=ordCompl[p] (2*A) ∧ j=ordCompl[q] b ∧ k=ordCompl[r] c)

theorem power_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p^(k+1)) = p*sigma 1 (p^k)+1 := by
  rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,sum_range_succ']
  simp only [pow_zero,pow_succ',←mul_sum]

private theorem extend {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) :
    sigma 1 (x*p)=p*sigma 1 x + sigma 1 (ordCompl[p] x) := by
  let d := ordCompl[p] x
  let e := x.factorization p
  have hd : p.Coprime d := Nat.coprime_ordCompl hp hx
  have hxe : x=p^e*d := (Nat.ordProj_mul_ordCompl_eq_self x p).symm
  have prod : x*p=p^(e+1)*d := by rw [hxe,pow_succ]; ring
  rw [prod,isMultiplicative_sigma.map_mul_of_coprime (hd.pow_left _),power_step hp]
  have sx : sigma 1 x = sigma 1 (p^e)*sigma 1 d := by
    conv_lhs => rw [hxe,isMultiplicative_sigma.map_mul_of_coprime (hd.pow_left e)]
  rw [sx]
  change _ = _ + sigma 1 d
  ring

private theorem regular (h : H1) {m d : ℕ} (a b : ℕ) (card : 2 ≤ m.primeFactors.card)
    (hd : 0 < d) (cop : m.Coprime d) : ∃ r ∈ m.primeFactors,
    (a:ℤ)*(m/r:ℕ)-b*(m/r:ℕ)-d*(sigma 1 (m/r):ℤ) ≠ 0 := by
  by_contra! bad
  have hm : m ≠ 0 := by rintro rfl; simp at card
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < m.primeFactors.card by omega)
  let c := m/s
  have sd := Nat.dvd_of_mem_primeFactors hs
  have cpos : 0 < c := Nat.div_pos (Nat.le_of_dvd hm.bot_lt sd) (Nat.prime_of_mem_primeFactors hs).pos
  have base := bad s hs
  change (a:ℤ)*c-b*c-d*(sigma 1 c:ℤ)=0 at base
  have divz : (c:ℤ) ∣ d*(sigma 1 c:ℤ) := ⟨(a:ℤ)-b,by linarith only [base]⟩
  have divn : c ∣ d*sigma 1 c := by exact_mod_cast divz
  have ccp := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd sd) cop
  obtain ⟨K,hK⟩ := ccp.dvd_of_dvd_mul_left divn
  have castK : (sigma 1 c:ℤ)=(c:ℤ)*K := by exact_mod_cast hK
  rw [castK] at base
  have ec : ((a:ℤ)-b-d*K)*c=0 := by linarith only [base]
  have slope := (mul_eq_zero.mp ec).resolve_right (by exact_mod_cast cpos.ne')
  obtain ⟨r,hr,hrK⟩ := h m K card
  have br := bad r hr
  have eq : (d:ℤ)*((sigma 1 (m/r):ℤ)-K*(m/r:ℕ))=0 := by
    linear_combination (m/r:ℕ)*slope-br
  have fin := (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast hd.ne')
  exact hrK (by exact_mod_cast (sub_eq_zero.mp fin))

private theorem neighbour_coprime {n : ℕ} (hn : 1 ≤ n) (he : Even n) : (n+1).Coprime (n-1) := by
  apply Nat.coprime_of_dvd
  intro p hp left right
  have d := Nat.dvd_sub left right
  rw [show n+1-(n-1)=2 by omega] at d
  rcases (Nat.dvd_prime Nat.prime_two).mp d with one|two
  · exact hp.ne_one one
  · rcases he with ⟨t,ht⟩
    subst p
    omega

private theorem eliminate (A b c n p q r U V W u v w : ℤ) (h1 : A*p=n)
    (h2 : b*q+1=n) (h3 : c*r=n+1) (s : q*V+v+(r*W+w)=p*U+u) :
    (b*U*c-A*V*c-A*b*W)*n=A*b*c*(v+w-u)+A*b*W-A*c*V := by
  linear_combination -b*c*U*h1+A*c*V*h2+A*b*W*h3-A*b*c*s

theorem main : H1 → H2 → OMA.R_oeis_a067730_R1.H2 := by
  intro vary test n hn he lef right eq
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show n-1 ≠ 1 by omega)
  let A := n/p
  let b := (n-1)/q
  have An : A*p=n := Nat.div_mul_cancel pd
  have bn : b*q=n-1 := Nat.div_mul_cancel qd
  have Ap : 0 < A := Nat.div_pos (Nat.le_of_dvd (by omega) pd) hp.pos
  have bp : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) qd) hq.pos
  have cop : (n+1).Coprime (A*b) := by
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd pd) (by simp)
    · exact Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd qd) (neighbour_coprime (by omega) he)
  obtain ⟨r,hr,reg⟩ := regular vary (b*sigma 1 (2*A)) (A*sigma 1 b) (by omega : 2 ≤ (n+1).primeFactors.card) (Nat.mul_pos Ap bp) cop
  let c := (n+1)/r
  have rd := Nat.dvd_of_mem_primeFactors hr
  have rp := Nat.prime_of_mem_primeFactors hr
  have cn : c*r=n+1 := Nat.div_mul_cancel rd
  have cp : 0 < c := Nat.div_pos (Nat.le_of_dvd (by omega) rd) rp.pos
  let i := ordCompl[p] (2*A)
  let j := ordCompl[q] b
  let k := ordCompl[r] c
  let D := (b:ℤ)*(sigma 1 (2*A):ℤ)*c-A*(sigma 1 b:ℤ)*c-A*b*(sigma 1 c:ℤ)
  let N := (A:ℤ)*b*c*((sigma 1 j:ℤ)+sigma 1 k-sigma 1 i)+A*b*(sigma 1 c:ℤ)-A*c*(sigma 1 b:ℤ)
  have hd : D ≠ 0 := by simpa only [Nat.cast_mul] using reg
  have eq' : q*sigma 1 b+sigma 1 j+(r*sigma 1 c+sigma 1 k) = p*sigma 1 (2*A)+sigma 1 i := by
    rw [←extend bp.ne' hq,←extend cp.ne' rp,←extend (by positivity : 2*A≠0) hp,bn,cn,
      show 2*A*p=2*n by rw [mul_assoc,An]]
    exact eq
  have key : D*(n:ℤ)=N := eliminate A b c n p q r (sigma 1 (2*A)) (sigma 1 b) (sigma 1 c)
    (sigma 1 i) (sigma 1 j) (sigma 1 k) (by exact_mod_cast An) (by exact_mod_cast (show b*q+1=n by omega))
    (by exact_mod_cast cn) (by exact_mod_cast eq')
  have candidate : (N/D).toNat=n := by rw [←key,Int.mul_ediv_cancel_left _ hd]; simp
  have forbid := test A b c i j k Ap bp cp (Nat.ordCompl_dvd _ _) (Nat.ordCompl_dvd _ _) (Nat.ordCompl_dvd _ _) hd ⟨n,key.symm⟩
  change ¬ (let n' := (N/D).toNat; _) at forbid
  rw [candidate] at forbid
  have ps : n/A=p := by rw [←An,mul_comm,Nat.mul_div_cancel _ Ap]
  have qs : (n-1)/b=q := by rw [←bn,mul_comm,Nat.mul_div_cancel _ bp]
  have rs : (n+1)/c=r := by rw [←cn,mul_comm,Nat.mul_div_cancel _ cp]
  simp only [ps,qs,rs] at forbid
  exact forbid ⟨hn,he,lef,right,hp,hq,rp,An,by omega,cn,rfl,rfl,rfl⟩
end OMA.R_oeis_a067730_R1_H2_R2

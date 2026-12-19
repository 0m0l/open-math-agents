import OMAReductions.R_oeis_a290281_R1_H1_R1

/-!
The five-prime case follows from a stronger totient inequality. The sixth prime is addressed by the exact two-prime completion equation. For larger supports,
one can screen each squarefree cofactor without choosing a trial divisor or testing
a candidate prime against the full Korselt congruence. If M = m-1 and G = gcd(L,M),
the congruence forces G to divide p-1. Hence the determined difference d must
divide M/G and the sole remaining prime candidate is G*((M/G)/d)+1.
-/
namespace OMA.R_oeis_a290281_R1_H1_R1_H1_R1

/-- Five distinct Korselt primes give a totient of at least half their product. -/
def H1 : Prop :=
  ∀ m p : ℕ, Squarefree m → m.primeFactors.card = 4 → p.Prime →
    (∀ q ∈ m.primeFactors, q < p) → p - 1 ∣ m - 1 →
    m.primeFactors.lcm (fun q => q - 1) ∣ m * p - 1 → m * p ≤ 2 * m.totient * (p - 1)

/-- A single divisor sieve on each cofactor with at least six prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Squarefree m → 6 ≤ m.primeFactors.card →
    m ≤ (2 * (m.primeFactors.card + 1) + 1) ^ (4 ^ (m.primeFactors.card + 1)) →
    let L := m.primeFactors.lcm (fun q => q - 1)
    let G := L.gcd (m - 1)
    let d := 2 * m.totient + L / G - m
    let v := (m - 1) / G
    let p := G * (v / d) + 1
    m.Coprime L → 0 < d → d ∣ v → (∀ q ∈ m.primeFactors, q < p) → ¬p.Prime

/-- Exclude the exact quotient-two identity on six ordered Korselt primes. -/
def H3 : Prop :=
  ∀ a b c s q r : ℕ, a.Prime → b.Prime → c.Prime → s.Prime → q.Prime → r.Prime →
    a<b → b<c → c<s → s<q → q<r →
    (∀ z ∈ [a,b,c,s,q,r], z-1 ∣ a*b*c*s*q*r-1) →
    a*b*c*s*q*r ≠ 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) +
      ((((a-1).lcm (b-1)).lcm (c-1)).lcm (s-1)).lcm ((q-1).lcm (r-1)) + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a290281_R1_H1_R1.H1 := by
  have exclude_six {m e : ℕ} (six : H3) (sf : Squarefree m)
      (mc : m.primeFactors.card=5) (prime : (e+1).Prime)
      (last : ∀ q ∈ m.primeFactors, q<e+1) (ed : e∣m-1)
      (K : m.primeFactors.lcm (fun z=>z-1) ∣ m*(e+1)-1)
      (E : m*(e+1)=2*m.totient*e+(m.primeFactors.lcm (fun z=>z-1)).lcm e+1) : False := by
    have mn := sf.ne_zero
    have nodup := sf.nodup_primeFactorsList
    have len : m.primeFactorsList.length=5 := by
      rwa [←List.toFinset_card_of_nodup nodup,Nat.toFinset_factors]
    obtain ⟨a,tail,ht,tl⟩ := List.length_eq_succ_iff.mp len
    obtain ⟨b,c,s,q,hrest⟩ := List.length_eq_four.mp tl
    have ls : m.primeFactorsList=[a,b,c,s,q] := by rw [←ht,hrest]
    have inside {z : ℕ} (hz : z ∈ [a,b,c,s,q]) : z ∈ m.primeFactors :=
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (ls.symm ▸ hz)
    have pr {z : ℕ} (hz : z ∈ [a,b,c,s,q]) := Nat.prime_of_mem_primeFactors (inside hz)
    have sorted : m.primeFactorsList.Pairwise (·<·) :=
      (List.pairwise_and_iff.mpr ⟨(Nat.primeFactorsList_sorted m).pairwise,List.nodup_iff_pairwise_ne.mp nodup⟩).imp
        (fun h => lt_of_le_of_ne h.1 h.2)
    rw [ls] at sorted
    obtain ⟨A,st⟩ := List.pairwise_cons.mp sorted
    obtain ⟨B,st⟩ := List.pairwise_cons.mp st
    obtain ⟨C,st⟩ := List.pairwise_cons.mp st
    obtain ⟨S,_⟩ := List.pairwise_cons.mp st
    have prod : m=a*b*c*s*q := by simpa [ls,mul_assoc] using (Nat.prod_primeFactorsList mn).symm
    have phi : m.totient=(a-1)*(b-1)*(c-1)*(s-1)*(q-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
        Nat.div_self mn.bot_lt,one_mul,←Nat.toFinset_factors,List.prod_toFinset _ nodup,ls]
      simp [mul_assoc]
    have LF : m.primeFactors.lcm (fun z=>z-1)=
        ((((a-1).lcm (b-1)).lcm (c-1)).lcm (s-1)).lcm (q-1) := by
      rw [←Nat.toFinset_factors,ls]
      simp [Nat.lcm_assoc,lcm_eq_nat_lcm]
    apply six a b c s q (e+1) (pr (by simp)) (pr (by simp)) (pr (by simp)) (pr (by simp))
      (pr (by simp)) prime (A b (by simp)) (B c (by simp)) (C s (by simp)) (S q (by simp))
      (last q (inside (by simp)))
    · intro z hz
      rw [←prod]
      by_cases eq : z=e+1
      · rw [eq,Nat.add_sub_cancel]
        rw [show m*(e+1)-1=m*e+(m-1) by rw [Nat.mul_add,mul_one,Nat.add_sub_assoc (show 1 ≤ m from Nat.pos_of_ne_zero mn)]]
        exact dvd_add (dvd_mul_left e m) ed
      · have mem : z ∈ [a,b,c,s,q] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
          tauto
        exact Finset.lcm_dvd_iff.mp K z (inside mem)
    · rw [phi,LF,prod] at E
      simpa only [Nat.add_sub_cancel,Nat.lcm_assoc,Nat.mul_assoc] using E
  intro five more six m d hm sf count bound
  let L := m.primeFactors.lcm (fun q => q - 1)
  let G := L.gcd (m - 1)
  let e := (m - 1) / d
  change 0 < d → d ∣ m-1 → d + m = 2*m.totient + L/G → _
  intro hd dvd eq
  dsimp only
  intro last _ korselt hp
  change (e+1).Prime at hp
  change L ∣ m*(e+1)-1 at korselt
  have pos : 0 < e := by have := hp.one_lt; omega
  have prod : d*e = m-1 := Nat.mul_div_cancel' dvd
  have mpos : 0 < m := by omega
  have whole : m*(e+1)-1 = m*e+(m-1) := by rw [Nat.mul_add,mul_one,Nat.add_sub_assoc mpos]
  by_cases four : m.primeFactors.card=4
  · have ed : e ∣ m-1 := ⟨d, by rw [←prod,mul_comm]⟩
    have small := five m (e+1) sf four hp last (by simpa using ed) korselt
    simp only [Nat.add_sub_cancel] at small
    have lower : 2*m.totient*e ≤ (d+m)*e :=
      Nat.mul_le_mul_right e (by rw [eq]; exact Nat.le_add_right _ _)
    rw [Nat.add_mul,prod,Nat.add_comm (m-1),←whole] at lower
    have mp := Nat.mul_pos mpos (Nat.succ_pos e)
    omega
  · have gc : G ∣ m-1 := Nat.gcd_dvd_right _ _
    have gk : G ∣ m*(e+1)-1 := (Nat.gcd_dvd_left L (m-1)).trans korselt
    have split : m*(e+1)-1 = (m-1)*(e+1)+e := by
      calc
        m*(e+1)-1 = ((m-1)+1)*(e+1)-1 := by rw [Nat.sub_add_cancel mpos]
        _ = (m-1)*(e+1)+e := by rw [Nat.add_mul,one_mul]; omega
    rw [split] at gk
    obtain ⟨s,hs⟩ := (Nat.dvd_add_right (dvd_mul_of_dvd_left gc (e+1))).mp gk
    by_cases isFive : m.primeFactors.card=5
    · have ed : e ∣ m-1 := ⟨d, by rw [←prod,mul_comm]⟩
      have ce : L.gcd e=G := Nat.dvd_antisymm
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ed))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ⟨s,hs⟩)
      have lam : L.lcm e=e*(L/G) := by
        rw [Nat.lcm_eq_mul_div,ce,Nat.mul_comm L e,Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
      have eqn : m*(e+1)=2*m.totient*e+L.lcm e+1 := by
        calc
          m*(e+1)=(d+m)*e+1 := by
            rw [Nat.add_mul,prod,Nat.add_comm (m-1),←whole,Nat.sub_add_cancel (Nat.mul_pos mpos (Nat.succ_pos e))]
          _ = _ := by rw [eq,Nat.add_mul,lam,Nat.mul_comm e (L/G)]
      exact exclude_six six sf isFive hp last ed korselt eqn
    have gp : 0 < G := Nat.gcd_pos_of_pos_right _ (Nat.sub_pos_of_lt hm)
    have vs : (m-1)/G = d*s := by
      rw [←prod,hs,←Nat.mul_assoc d, Nat.mul_comm d G,Nat.mul_assoc,Nat.mul_div_cancel_left _ gp]
    have cop : m.Coprime L := by
      by_contra no
      obtain ⟨q,hq,divm,divL⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
      have both := Nat.dvd_sub (dvd_mul_of_dvd_left divm (e+1)) (divL.trans korselt)
      have mp := Nat.mul_pos mpos (Nat.succ_pos e)
      rw [show m*(e+1)-(m*(e+1)-1)=1 by omega] at both
      exact hq.not_dvd_one both
    have found := more m hm sf (by omega) bound
    change m.Coprime L → 0 < 2*m.totient + L/G - m → _ at found
    rw [←eq,Nat.add_sub_cancel,vs,Nat.mul_div_cancel_left _ hd,←hs] at found
    exact found cop hd (dvd_mul_right d s) last hp

end OMA.R_oeis_a290281_R1_H1_R1_H1_R1

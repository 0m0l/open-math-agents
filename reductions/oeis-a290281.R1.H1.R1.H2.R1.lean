import OMAReductions.R_oeis_a290281_R1_H1_R1

/-!
A quotient of at least three forces many distinct prime factors. At higher
support the cofactor and quotient determine just one candidate. The divisibility
test uses the gcd with the cofactor minus one before constructing that candidate.
-/
namespace OMA.R_oeis_a290281_R1_H1_R1_H2_R1

/-- A Carmichael number on at most 1000 primes has totient greater than one third of its order. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 2 ≤ n.primeFactors.card → n.primeFactors.card ≤ 1000 →
    (∀ q ∈ n.primeFactors, q-1 ∣ n-1) → n < 3*n.totient

/-- The remaining cofactor has at least 1000 prime factors, and a determined divisor of v. -/
def H2 : Prop :=
  ∀ m j : ℕ, 3 ≤ j → j ≤ 2*m → 1 < m → Squarefree m → 1000 ≤ m.primeFactors.card →
    m ≤ (2*(m.primeFactors.card+1)+1)^(4^(m.primeFactors.card+1)) →
    let L := m.primeFactors.lcm (fun q => q-1)
    let G := L.gcd (m-1)
    let d := j*m.totient+L/G-m
    let v := (m-1)/G
    let p := G*(v/d)+1
    m.Coprime L → 0 < d → d ∣ v → (∀ q ∈ m.primeFactors, q < p) → ¬p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a290281_R1_H1_R1.H2 := by
  intro small large m d j jlo jhi hm sf count bound
  let L := m.primeFactors.lcm (fun q=>q-1)
  let G := L.gcd (m-1)
  let e := (m-1)/d
  let p := e+1
  change 0 < d → d ∣ m-1 → d+m=j*m.totient+L/G → _
  intro hd dvd eq
  dsimp only
  intro last hc korselt hp
  change p.Prime at hp
  change m.Coprime p at hc
  change L ∣ m*p-1 at korselt
  change ∀ q ∈ m.primeFactors, q < p at last
  have ep : 0 < e := by have := hp.one_lt; change 1 < e+1 at this; omega
  have prod : d*e=m-1 := Nat.mul_div_cancel' dvd
  have mpos : 0 < m := by omega
  have ed : e ∣ m-1 := ⟨d,by rw [←prod,mul_comm]⟩
  have whole : m*p-1=m*e+(m-1) := by dsimp [p]; rw [Nat.mul_add,mul_one,Nat.add_sub_assoc mpos]
  by_cases short : m.primeFactors.card < 1000
  · have sfp : Squarefree (m*p) := Nat.squarefree_mul_iff.mpr ⟨hc,sf,hp.squarefree⟩
    have np : p ∉ m.primeFactors := fun w => (last p w).false
    have pf : (m*p).primeFactors=insert p m.primeFactors := by
      rw [Nat.primeFactors_mul sf.ne_zero hp.ne_zero,hp.primeFactors]
      ext z; simp [or_comm]
    have card : (m*p).primeFactors.card=m.primeFactors.card+1 := by rw [pf,Finset.card_insert_of_notMem np]
    have ks (q : ℕ) (mem : q∈(m*p).primeFactors) : q-1 ∣ m*p-1 := by
      rw [pf] at mem
      rcases Finset.mem_insert.mp mem with rfl|hx
      · change (e+1)-1 ∣ m*p-1
        rw [Nat.add_sub_cancel,whole]
        exact dvd_add (dvd_mul_left e m) ed
      · exact (Finset.dvd_lcm hx).trans korselt
    have up := small (m*p) sfp (by omega) (by omega) ks
    rw [Nat.totient_mul hc,Nat.totient_prime hp] at up
    change m*p < 3*(m.totient*((e+1)-1)) at up
    simp only [Nat.add_sub_cancel] at up
    have le : 3*(m.totient*e) ≤ (d+m)*e := by
      rw [←Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      rw [eq]
      exact (Nat.mul_le_mul_right _ jlo).trans (Nat.le_add_right _ _)
    rw [Nat.add_mul,prod,Nat.add_comm (m-1),←whole] at le
    omega
  · have gc : G ∣ m-1 := Nat.gcd_dvd_right _ _
    have gk : G ∣ m*p-1 := (Nat.gcd_dvd_left L (m-1)).trans korselt
    have split : m*p-1=(m-1)*p+e := by
      change m*(e+1)-1=(m-1)*(e+1)+e
      calc
        m*(e+1)-1=((m-1)+1)*(e+1)-1 := by rw [Nat.sub_add_cancel mpos]
        _ = _ := by rw [Nat.add_mul,one_mul]; omega
    rw [split] at gk
    obtain ⟨s,hs⟩ := (Nat.dvd_add_right (dvd_mul_of_dvd_left gc p)).mp gk
    have gp : 0 < G := Nat.gcd_pos_of_pos_right _ (Nat.sub_pos_of_lt hm)
    have vs : (m-1)/G=d*s := by
      rw [←prod,hs,←Nat.mul_assoc d,Nat.mul_comm d G,Nat.mul_assoc,Nat.mul_div_cancel_left _ gp]
    have cop : m.Coprime L := by
      by_contra no
      obtain ⟨q,hq,divm,divL⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
      have both := Nat.dvd_sub (dvd_mul_of_dvd_left divm p) (divL.trans korselt)
      have mp := Nat.mul_pos mpos hp.pos
      rw [show m*p-(m*p-1)=1 by omega] at both
      exact hq.not_dvd_one both
    have found := large m j jlo jhi hm sf (by omega) bound
    change m.Coprime L → 0 < j*m.totient+L/G-m → _ at found
    rw [←eq,Nat.add_sub_cancel,vs,Nat.mul_div_cancel_left _ hd,←hs] at found
    exact found cop hd (dvd_mul_right d s) last hp

end OMA.R_oeis_a290281_R1_H1_R1_H2_R1

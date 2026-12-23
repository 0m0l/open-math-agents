import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1

/-! Split the two-repeated-prime window according to the exact two-adic
order of the binary exponent. The high-index statement controls small
prime divisors of the entire binary source, including those outside its
initial Fermat factor. At index four, the 65537 valuation of that source
is one, and its missing odd contribution forces an ordinary supplier.
The remaining bounds may be taken separately for each possible partner.
The sixth-index exclusion is the previously merged proof of @jakubkrcmar
(#69264). The partner restrictions here use #39881 and #44980. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1


/-- Determine the index and the small prime divisors of the entire binary source. -/
def H1 : Prop :=
  ∀n y z:ℕ,let a:=padicValNat 2 n
    let S:Finset ℕ:={y,z}
    let P:=(n.primeFactors.erase 2).filter (fun p=>p∉S)
    Erdos1052.IsUnitaryPerfect n → (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → y<z → 25000≤y →
    48≤a → 16∣a → a%64≠32 → (∀p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ),p∣n) →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) →
    (a%32=16 ∧ 65537^16∣n ∧ (n.factorization 65537%32=16 ∨ 128∣n.factorization 65537)) ∨ ∃k t:ℕ,y≤1005996 ∧ 20≤k ∧ Odd t ∧ a=2^k*t ∧
      ((k=23 ∧ z=167772161) ∨ 10000000000≤z) ∧ z∣Nat.fermatNumber k ∧ z%3=2 ∧
      Even (n.factorization y) ∧ Even (n.factorization z) ∧ a.Coprime (2^a+1) ∧
      Odd (padicValNat z (2^a+1)) ∧ (∀p:ℕ,p.Prime → p∣2^a+1 → p<10000000000 → k=23 ∧ p=z ∧ z=167772161 ∧ padicValNat z (2^a+1)=1) ∧ (∃p∈P,Odd ((p+1).factorization z) ∧ 4*z-1≤p)

/-- Locate the other partner and the odd supplier contribution at index four. -/
def H2 : Prop :=
  ∀n y m:ℕ,let a:=padicValNat 2 n
    let S:Finset ℕ:={65537,y}
    let P:=(n.primeFactors.erase 2).filter (fun p=>p∉S)
    Erdos1052.IsUnitaryPerfect n → (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → y≠65537 → 25000≤y →
    48≤a → Odd m → a=16*m → 8∣n.factorization 65537 → (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 →
    (∀p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ),p∣n) →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) → 40423≤y ∧ y<17000000 ∧ (y%3=2 → y<8500000) ∧ 4∣n.factorization y ∧
    ¬65537∣m ∧ (2^a+1).factorization 65537=1 ∧ (∀s∈({67,74,97,193,205,212,289}:Finset ℕ),n.factorization 65537%(2*2^s)≠2^s) ∧ (∃p∈P,Odd ((p+1).factorization 65537) ∧ (p=262147 ∨ 1073758207≤p)) ∧ ((∃p∈P,1073758207≤p ∧ ∃q∈({65537,262147,116917561}:Finset ℕ),q∣p+1) ∨
      (262147∈P ∧ 116917561∈P ∧ 116917561∣1+y^n.factorization y ∧ n.factorization y%8=4 ∧ 3733∣n.factorization y))

/-- Bound the binary exponent at index four, with the partner fixed. -/
def H3 : Prop :=
  ∀Y:Fin 17000000,∃A:ℕ,∀n m:ℕ,let a:=padicValNat 2 n
    let y:=Y.val
    let S:Finset ℕ:={65537,y}
    let P:=(n.primeFactors.erase 2).filter (fun p=>p∉S)
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) → (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → y≠65537 →
    48≤a → Odd m → a=16*m → 65537^16∣n →
    (n.factorization 65537%32=16 ∨ 128∣n.factorization 65537) →
    (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 → ¬8191∣n → (∀p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ),p∣n) →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) →
    (40423≤y ∧ y<17000000 ∧ (y%3=2 → y<8500000) ∧ 4∣n.factorization y ∧
    ¬65537∣m ∧ (2^a+1).factorization 65537=1 ∧ (∀s∈({67,74,97,193,205,212,289}:Finset ℕ),n.factorization 65537%(2*2^s)≠2^s) ∧ (∃p∈P,Odd ((p+1).factorization 65537) ∧ (p=262147 ∨ 1073758207≤p)) ∧ ((∃p∈P,1073758207≤p ∧ ∃q∈({65537,262147,116917561}:Finset ℕ),q∣p+1) ∨
      (262147∈P ∧ 116917561∈P ∧ 116917561∣1+y^n.factorization y ∧ n.factorization y%8=4 ∧ 3733∣n.factorization y))) → a≤A

/-- Bound the binary exponent at high index with its smaller repeated prime fixed. -/
def H4 : Prop :=
  ∀Y:Fin 1005997,∃A:ℕ,∀n z k t:ℕ,let a:=padicValNat 2 n
    let y:=Y.val
    let S:Finset ℕ:={y,z}
    let P:=(n.primeFactors.erase 2).filter (fun p=>p∉S)
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) → (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    25000≤y → y<z → (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 → ¬8191∣n → (∀p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ),p∣n) →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) →
    (y≤1005996 ∧ 20≤k ∧ Odd t ∧ a=2^k*t ∧
      ((k=23 ∧ z=167772161) ∨ 10000000000≤z) ∧ z∣Nat.fermatNumber k ∧ z%3=2 ∧
      Even (n.factorization y) ∧ Even (n.factorization z) ∧ a.Coprime (2^a+1) ∧
      Odd (padicValNat z (2^a+1)) ∧ (∀p:ℕ,p.Prime → p∣2^a+1 → p<10000000000 → k=23 ∧ p=z ∧ z=167772161 ∧ padicValNat z (2^a+1)=1) ∧ (∃p∈P,Odd ((p+1).factorization z) ∧ 4*z-1≤p)) → a≤A

private theorem boundFinite {N:ℕ} (f:Fin N→ℕ) : ∃A:ℕ,∀i,f i≤A :=
  ⟨Finset.univ.sup f,fun i=>Finset.le_sup (f:=f) (Finset.mem_univ i)⟩

private theorem eight_of_phase {e:ℕ} (phase:e%32=16 ∨ 128∣e) : 8∣e := by
  rcases phase with h|h <;> omega

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.H1 := by
  classical
  intro alternative structureLow boundsLow boundsHigh
  let L (i:Fin 17000000):ℕ:=Classical.choose (boundsLow i)
  let H (i:Fin 1005997):ℕ:=Classical.choose (boundsHigh i)
  have low (i:Fin 17000000) := Classical.choose_spec (boundsLow i)
  have high (i:Fin 1005997) := Classical.choose_spec (boundsHigh i)
  obtain ⟨A,hA⟩ := boundFinite L
  obtain ⟨B,hB⟩ := boundFinite H
  refine ⟨max A B,?_⟩
  intro n hn nsq S spec _ _ _ h3 h5 h7 h19 _ step off h31 h223 h607 h3967 h48 thin floor no8191 h7933 h19423 rawGap _ _ card _
  let C:Finset ℕ:={3,5,7,19,31,223,607,3967,7933,19423}
  have all : ∀p∈C,p∣n := by
    intro p mem
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with e|e|e|e|e|e|e|e|e|e <;> subst p <;> assumption
  have gap (p:ℕ) (pr:p.Prime) (ne:p≠2) (dv:p∣n) (ns:¬p^2∣n) (lt:p<49468) : p∈C := by
    simpa only [C,Finset.mem_insert,Finset.mem_singleton] using (rawGap p pr dv ns lt).resolve_left ne
  obtain ⟨u,v,ne,uv⟩ := Finset.card_eq_two.mp card
  have ordered : ∃y z:ℕ,S={y,z} ∧ y<z := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨u,v,uv,h⟩
    · exact ⟨v,u,by simpa only [Finset.pair_comm] using uv,h⟩
  obtain ⟨y,z,pair,lt⟩ := ordered
  have yl := floor y (by simp [pair])
  rcases alternative n y z hn (pair ▸ spec) lt yl h48 step off all gap with ⟨phase,dv,ex⟩|⟨k,t,hi⟩
  · have fix : 65537∈S := (spec 65537).mpr ⟨by norm_num,by decide,Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2≤16) dv⟩
    have other : ∃w:ℕ,S={65537,w} ∧ w≠65537 := by
      rw [pair,Finset.mem_insert,Finset.mem_singleton] at fix
      rcases fix with f|f
      · subst y; exact ⟨z,pair,lt.ne'⟩
      · subst z; exact ⟨y,by simpa only [Finset.pair_comm] using pair,lt.ne⟩
    obtain ⟨w,e,ne⟩ := other
    have wl := floor w (by simp [e])
    obtain ⟨m,om,em⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat.oddMultiplier (k:=4) phase
    have a8 := eight_of_phase ex
    have lowData := structureLow n w m hn (e ▸ spec) ne wl h48 om em a8 (e ▸ thin) all gap
    let W:Fin 17000000:=⟨w,lowData.2.1⟩
    have res := low W n m hn nsq (e ▸ spec) ne h48 om em dv ex (e ▸ thin) no8191 all gap lowData
    exact (res.trans (hA W)).trans (le_max_left _ _)
  · let Y:Fin 1005997:=⟨y,Nat.lt_succ_of_le hi.1⟩
    have res := high Y n z k t hn nsq (pair ▸ spec) yl lt (pair ▸ thin) no8191 all gap hi
    exact (res.trans (hB Y)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1

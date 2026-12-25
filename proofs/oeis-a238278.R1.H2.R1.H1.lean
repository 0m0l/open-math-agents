import OMAReductions.R_oeis_a238278_R1_H2_R1

-- Adapt the factorial sieve of SkylerIreland (proofs/oeis-a246810.R1.H1.lean).
namespace PrimeBlock


def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if 2 ≤ n ∧ n.minFac = n then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h, Nat.prime_def_minFac]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]


private abbrev fits (n p : ℕ) : Prop :=
  let c := countInterval ((p-1)*n+1) (n-1)
  2 ≤ p ∧ p.minFac = p ∧ p < n ∧ p*n ≤ 180^2 ∧ 2 ≤ c ∧ c.minFac = c

private def Block (j : ℕ) : Prop :=
  ∃ word : ℕ, ∀ i : Fin 15, fits (4+15*j+i.val) ((word >>> (8*i.val))%256)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block0 : Block 0 :=
  ⟨0x030b02070202030203020202020302,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block1 : Block 1 :=
  ⟨0x02020202030202110503020d020305,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block2 : Block 2 :=
  ⟨0x0b250d050507030b07070711050703,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block3 : Block 3 :=
  ⟨0x0507130202050d02021f0217020529,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block4 : Block 4 :=
  ⟨0x050503030202030305030202030202,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block5 : Block 5 :=
  ⟨0x030d0b020b02020707070507050d0d,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block6 : Block 6 :=
  ⟨0x020203020202130505030202020305,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block7 : Block 7 :=
  ⟨0x0202020505070303050217020b0303,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block8 : Block 8 :=
  ⟨0x05050505030707020d070202070202,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block9 : Block 9 :=
  ⟨0x170505051d0d030303051f0b050507,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block10 : Block 10 :=
  ⟨0x030b02050705020202020505050507,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block11 : Block 11 :=
  ⟨0x03070d020b02020303020302020202,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block12 : Block 12 :=
  ⟨0x030b0d03251f031703030313020202,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block13 : Block 13 :=
  ⟨0x0705051f2b171d05053d0503030305,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block14 : Block 14 :=
  ⟨0x032b13070b070d0b110202021f050d,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block15 : Block 15 :=
  ⟨0x031711171125070d1f070711111d0d,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block16 : Block 16 :=
  ⟨0x250d02021717030203020202020311,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block17 : Block 17 :=
  ⟨0x03030303050202020202020b020b0b,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block18 : Block 18 :=
  ⟨0x0b2b0302030302110202132f020202,by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem block19 : Block 19 :=
  ⟨0x050d0d0211070703072f1d07071105,by decide +kernel⟩
private theorem allBlocks (j : ℕ) (hj : j < 20) : Block j := by
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19

private theorem valid (n p : ℕ) (h : fits n p) :
    p.Prime ∧ p < n ∧ (Nat.primeCounting (p*n-1)-Nat.primeCounting ((p-1)*n)).Prime := by
  obtain ⟨hp,hmp,hlt,hpn,hc,hmc⟩ := h
  refine ⟨Nat.prime_def_minFac.mpr ⟨hp,hmp⟩,hlt,?_⟩
  have ep : (p-1)*n+1+(n-1) = p*n := by
    have ht := Nat.mul_le_mul_right n (show 1 ≤ p by omega)
    rw [one_mul] at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have ha := count_add_interval ((p-1)*n+1) (n-1) (by omega)
  rw [ep] at ha
  change (Nat.count Nat.Prime (p*n-1+1) - Nat.count Nat.Prime ((p-1)*n+1)).Prime
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p*n),ha,Nat.add_sub_cancel_left]
  exact Nat.prime_def_minFac.mpr ⟨hc,hmc⟩

end PrimeBlock

open PrimeBlock

theorem OMA.solution : OMA.R_oeis_a238278_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨word,h⟩ := allBlocks ((n-4)/15) (by omega)
  have h' := h ⟨(n-4)%15,by omega⟩
  dsimp only at h'
  rw [show 4+15*((n-4)/15)+(n-4)%15 = n by omega] at h'
  exact ⟨_,valid n _ h'⟩

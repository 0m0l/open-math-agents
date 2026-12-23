import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic

/- Distinct prime product and reciprocal orders of Wieferich primes.
Adapted from @LordMike's sieve for Erdős 11. This version covers all odd
primes. Recomputed the small-prime table at scale 2^20, used both reduced
classes modulo six to thin the large-order part of each annulus, and
charged the first hit of each prime to a product. -/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1_H2_R1
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L320-L330 (via LTS Wiki)
theorem powers_same_class (m : ℕ) (cop : Nat.Coprime 2 m) (i j shift : ℕ) :
    2^(i+shift) ≡ 2^(j+shift) [MOD m] ↔
      i ≡ j [MOD orderOf (ZMod.unitOfCoprime 2 cop)] := by
  let u := ZMod.unitOfCoprime 2 cop
  have hu : (u : ZMod m) = 2 := by simp [u,ZMod.coe_unitOfCoprime]
  calc
    _ ↔ (u^(i+shift) : (ZMod m)ˣ) = u^(j+shift) := by
      rw [← ZMod.natCast_eq_natCast_iff, ← Units.val_inj]
      simp only [Nat.cast_pow,Nat.cast_ofNat,Units.val_pow_eq_pow_val,hu]
    _ ↔ u^i = u^j := by simp only [pow_add,mul_left_inj]
    _ ↔ _ := pow_eq_pow_iff_modEq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L332-L341 (via LTS Wiki)
theorem one_class (m n shift : ℕ) (cop : Nat.Coprime 2 m) :
    (∀ j : ℕ, ¬ 2^(j+shift) ≡ n [MOD m]) ∨
      ∃ a : ℕ, ∀ j : ℕ, 2^(j+shift) ≡ n [MOD m] ↔ j ≡ a [MOD orderOf (ZMod.unitOfCoprime 2 cop)] := by
  classical
  by_cases h : ∃ a : ℕ, 2^(a+shift) ≡ n [MOD m]
  · obtain ⟨a,ha⟩ := h
    exact Or.inr ⟨a,fun j => ⟨fun hj => (powers_same_class m cop j a shift).mp (hj.trans ha.symm),
      fun hj => ((powers_same_class m cop j a shift).mpr hj).trans ha⟩⟩
  · exact Or.inl fun j hj => h ⟨j,hj⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L343-L355 (via LTS Wiki)
theorem one_class_bound (m n shift L : ℕ) [NeZero m] (cop : Nat.Coprime 2 m) :
    let r := orderOf (ZMod.unitOfCoprime 2 cop)
    ((range L).filter (fun j => 2^(j+shift) ≡ n [MOD m])).card ≤ L / r + if L % r = 0 then 0 else 1 := by
  intro r
  rcases one_class m n shift cop with absent | ⟨a,cls⟩
  · simp [Finset.filter_eq_empty_iff.mpr (fun j _ => absent j)]
  · have eq : ((range L).filter (fun j => 2^(j+shift) ≡ n [MOD m])) =
        (range L).filter (fun j => j ≡ a [MOD r]) := by
      ext j
      simp only [Finset.mem_filter,cls,r]
    rw [eq,← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (orderOf_pos _) a]
    dsimp only [r]
    split <;> split <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2483-L2499 (via LTS Wiki)
theorem order_dvd_iff_one (m : ℕ) (cop : Nat.Coprime 2 m) (k : ℕ) :
    orderOf (ZMod.unitOfCoprime 2 cop) ∣ k ↔ 2^k ≡ 1 [MOD m] := by
  simpa only [Nat.add_zero,pow_zero,Nat.modEq_zero_iff_dvd] using
    (powers_same_class m cop k 0 0).symm

private theorem binomial_mod_square (p t a : ℕ) :
    (1+p*t)^a ≡ 1+a*p*t [MOD p^2] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    rw [pow_succ]
    calc
      _ ≡ (1+a*p*t)*(1+p*t) [MOD p^2] := ih.mul_right _
      _ = (1+(a+1)*p*t) + p^2*(a*t^2) := by ring
      _ ≡ 1+(a+1)*p*t [MOD p^2] := by simp [Nat.ModEq, Nat.add_mod]

/-- For a non-Wieferich prime, the order of 2 gains exactly a factor p on passage to p². -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2500-L2532 (via LTS Wiki)
theorem order_lift_nonwieferich (p : ℕ) (prime : p.Prime) (cop : Nat.Coprime 2 p)
    (nonw : ¬2^(p-1) ≡ 1 [MOD p^2]) :
    orderOf (ZMod.unitOfCoprime 2 (cop.pow_right 2)) =
      p * orderOf (ZMod.unitOfCoprime 2 cop) := by
  let : NeZero p := ⟨prime.ne_zero⟩
  let r := orderOf (ZMod.unitOfCoprime 2 cop)
  let R := orderOf (ZMod.unitOfCoprime 2 (cop.pow_right 2))
  have pos : 0< r := orderOf_pos _
  have fr : r ∣ p-1 := by
    have card : r ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    simpa only [ZMod.card_units_eq_totient, Nat.totient_prime prime] using card
  have one := (order_dvd_iff_one (p^2) (cop.pow_right 2) R).mp (dvd_refl R)
  have down : r ∣ R := (order_dvd_iff_one p cop R).mpr
    (one.of_dvd (dvd_pow_self p (by decide : 2≠ 0)))
  have first := (order_dvd_iff_one p cop r).mp (dvd_refl r)
  have pospow : 1≤ 2^r := Nat.one_le_pow _ _ (by decide)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' pospow).mp first.symm
  have expr : 2^r=1+p*t := by omega
  have up : R ∣ r*p := by
    apply (order_dvd_iff_one (p^2) (cop.pow_right 2) (r*p)).mpr
    rw [pow_mul,expr]
    apply (binomial_mod_square p t p).trans
    rw [←sq]
    simp [Nat.ModEq,Nat.add_mod]
  obtain ⟨k,hk⟩ := down
  have kd : k ∣ p := by
    rw [hk] at up
    exact (Nat.mul_dvd_mul_iff_left pos).mp up
  rcases (Nat.dvd_prime prime).mp kd with h | h
  · rw [h,mul_one] at hk
    exact False.elim (nonw ((order_dvd_iff_one (p^2) (cop.pow_right 2) (p-1)).mp (show R ∣ p-1 by rw [hk]; exact fr)))
  · change R = p*r
    rw [hk,h,mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2538-L2550 (via LTS Wiki)
/-- When p is non-Wieferich, all contacts beyond the first cost at most L/(p·ord_p(2)). -/
theorem ordinary_extra_hits_bound (p n shift L : ℕ) (prime : p.Prime) (cop : Nat.Coprime 2 p)
    (nonw : ¬2^(p-1) ≡ 1 [MOD p^2]) :
    ((range L).filter (fun j => 2^(j+shift) ≡ n [MOD p^2])).card-1 ≤
      L/(p*orderOf (ZMod.unitOfCoprime 2 cop)) := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ prime.ne_zero⟩
  have bound := one_class_bound (p^2) n shift L (cop.pow_right 2)
  dsimp only at bound
  rw [order_lift_nonwieferich p prime cop nonw] at bound
  rw [Nat.sub_le_iff_le_add]
  apply bound.trans
  split <;> omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2552-L2571 (via LTS Wiki)
theorem ordinary_total_bound (n shift L : ℕ) (A : Finset ℕ)
    (good : ∀ p∈A, p.Prime ∧ Nat.Coprime 2 p ∧ ¬2^(p-1) ≡ 1 [MOD p^2]) :
    (↑(∑ p ∈ A, (((range L).filter (fun j => 2^(j+shift) ≡ n [MOD p^2])).card-1)) : ℝ) ≤
      (L:ℝ) * ∑ p ∈ A.attach, 1/((p.val:ℝ)*orderOf (ZMod.unitOfCoprime 2 (good p.val p.property).2.1)) := by
  rw [Finset.mul_sum, ← Finset.sum_attach A (fun p =>
    (((range L).filter (fun j => 2^(j+shift) ≡ n [MOD p^2])).card-1))]
  push_cast
  apply Finset.sum_le_sum
  intro p _
  obtain ⟨prime,cop,nonw⟩ := good p.val p.property
  let : NeZero p.val := ⟨prime.ne_zero⟩
  let r := orderOf (ZMod.unitOfCoprime 2 cop)
  have positive : 0< p.val*r := Nat.mul_pos prime.pos (orderOf_pos _)
  have bound := ordinary_extra_hits_bound p.val n shift L prime cop nonw
  have scale := (Nat.mul_le_mul_right (p.val*r) bound).trans (Nat.div_mul_le_self L (p.val*r))
  have realScale : (↑(((range L).filter (fun j => 2^(j+shift) ≡ n [MOD p.val^2])).card-1) : ℝ) *
      (p.val*r : ℕ) ≤ L := by exact_mod_cast scale
  rw [mul_one_div]
  apply (le_div_iff₀ (by exact_mod_cast positive : (0:ℝ)< (p.val:ℝ)*r)).2
  simpa only [Nat.cast_mul] using realScale

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2616-L2635 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order_head_certificate :
    ∃ lowCut weightCut : ℕ → ℕ, (∀q : Fin 1024,
      2< q.val → q.val.Prime →
      1048576≤ weightCut q.val*q.val*lowCut q.val ∧ lowCut q.val≤ 64 ∧
        ∀ j : Fin 64, 0< j.val → q.val∣ 2^j.val-1 → lowCut q.val≤ j.val) ∧
      ∑p∈range 1024,weightCut p = 335368 := by
  let lowCut : ℕ → ℕ := fun p : ℕ => (0x200080000000002000000200000000000000000000200000000008000000000000080000000002000000000080000008000000000000000000000002000000000080000000002000000200000000000002000000000000000008000000000000080000008000000000000000000000000000000000080000008001b8000020000000000000000000000008000000800200000020000000000000000000000008000000000000000020008000000800200000000000000000800200000000000000000000200000000000000000800000000000000000000000200000020000000000000200000020000000000800000000000008000000800000000020000000000800000000000008000000000000000020000000000000200000000000000000800000000000002c000000002000000180000000000000000000200080000000002000000000080000008002000000000000000005a000000000000000000080020000002000000000080000000000c80800000000020000000000800000000000000002000000000080020000000000800000000020000000000000000080000000002000000000000000000000000000000080020000000000000000000020000000000800000080000000000000800000080000000000000800000000000000000000800000080020000002000000000000020000000000800000080000000002000560000000000000002000800000000000000002000000000000020000001600000000000020000000000800000080000000002000000000080000000000000800000000020000002000800000000000000000a8000000003c000000000000000000000020000002000800000080000000000000000000000020000000000000000080020000002000000000080020000000000800000000008000000000640000000000000000c0080000000000e80000200080000004a000000000000000000080000000000000000000080020000002000800000000000000002000800000000020000000000800000080000000001a0000000001e02000000000000000008002000000000080000000e00000000000000000000000e00000120080000006602000000180000000000000580000000080000004e000000000480460000080000000001e0074000000001a0000000002e000001c00a00000120000000000a00e000000000160000024004000000600140000006002000400000 >>> (7*p)) % 128
  let weightCut : ℕ → ℕ := fun p : ℕ => (0x4400000004400000000000000000000000004400000000000000004400000000000000000000000000000000000000000000000000004400000000000000000000000004400000000000000000000000000000000004400000000000000000000000004400000000000000000000000004400000000000000004400000000000000000000000000000000000000000000000000000000000004800000000000000000000000004800000000000000000000000004800000000000000004800000000000000000000000000000000004800000000000000000000000000000000000000000004800000000000000000000000000000000004800000000000000004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c00000000000000004c00000005800000000000000004c00000000000000000000000000000000000000000000000000000000000004c00000000000000005000000005000000000000000005000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000005000000005000000000000000005000000005000000000000000000000000000000000000000000005400000005400000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000005800000000000000005800000000000000000000000000000000005800000000000000005800000000000000000000000005800000000000000000000000000000000005c00000000000000005c00000000000000000000000005c00000000000000000000000005c00000000000000000000000000000000005c00000000000000000000000000000000000000000006000000000000000000000000000000000006000000000000000000000000000000000000000000006000000000000000000000000000000000011800000000000000000000000006400000000000000008400000000000000000000000000000000000000000000000000006400000006400000000000000000000000006800000000000000000000000006800000000000000006800000006800000000000000000000000000000000000000000009400000000000000000000000000000000000000000000000000006c00000006c00000000000000006c00000000000000000000000006c00000000000000000000000011800000007000000000000000000000000007000000000000000000000000007000000000000000000000000000000000000000000007400000000000000000000000007400000007400000000000000000000000007800000000000000000000000007800000000000000000000000000000000000000000007800000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000008000000008000000000000000000000000000000000000000000000000000008400000000000000000000000008400000000000000008400000000000000000000000000000000008800000000000000008800000000000000000000000000000000008c0000000000000000000000000000000000000000000000000000900000000000000000900000000900000000000000000900000000000000000000000000000000000940000000000000000000000000940000000000000000980000000000000000000000000980000000e400000000000000000000000000000000000000000009c0000000a00000000000000000000000000000000000000000000a40000000000000000000000000000000000a40000000000000000f40000000000000000000000000000000000ac0000000000000000000000000ac0000000000000000b00000000000000000000000000b00000000000000000000000000b40000000000000000000000000000000000b80000000000000000000000000bc0000000000000000bc0000000c00000000000000000000000000000000000000000002540000000000000000000000001a80000000000000000000000000000000000000000000000000000000000000d00000000000000000d40000000d40000000000000000d80000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000e80000000ec0000000000000000f00000000000000000000000000f40000000f40000000000000000000000000fc0000000000000000000000004000000000000000000000000001500000000000000000000000000000000000000000002d800000011400000000000000000000000027000000000000000012000000012400000000000000020000000000000000000000000000000000000000000000000000013800000000000000000000000000000000000000000000000000014c00000015000000000000000015400000015800000000000000000000000000000000000000000016c00000017000000000000000000000000017c00000000000000000000000018c00000000000000019400000000000000000000000020400000000000000000000000073c0000001b80000000000000000000000000000000000000000001d80000001e00000000000000000000000001f800000000000000127000000000000000000000000000000000000000000000000000000000000053000000000000000043000000026800000000000000032000000028c0000000000000003880000000000000000000000000000000010c00000000000000000000000003180000000000000005540000000000000000000000018f40000006980000000000000003d400000000000000000000000047c0000004cc0000000000000000000000005f4000000000000000000000000f2c000000000000001b380000013fc000000000000000c500000000000000000000000069b80000014300000000000000000000000040c4000000000000002fec00000787c0000000000000069080000094f4000000000000030c340000333340000aaaac0000000000000 >>> (18*p)) % 262144
  let row (q : ℕ) : Prop :=
    2< q → q.Prime → 1048576≤ weightCut q*q*lowCut q ∧ lowCut q≤ 64 ∧
    ∀ j : Fin 64, 0< j.val → q∣ 2^j.val-1 → lowCut q≤ j.val
  have checks (i : Fin 32) : ∀j : Fin 32, row (32*i.val+j.val) := by
    fin_cases i <;> dsimp only [row,lowCut,weightCut] <;> decide +kernel
  refine ⟨lowCut,weightCut,?_,by dsimp only [weightCut]; decide +kernel⟩
  intro q
  have bound : q.val/32< 32 := (Nat.div_lt_iff_lt_mul (by decide)).mpr q.isLt
  have t := checks ⟨_,bound⟩ ⟨q.val%32,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.div_add_mod] using t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2644-L2670 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_order_reciprocal (S : Finset ℕ) (r : ℕ → ℕ)
    (valid : ∀p∈S,p.Prime ∧ 2< p ∧ p< 1024 ∧ 0< r p ∧ p∣ 2^(r p)-1) :
    (∑p∈S, (1:ℝ)/((p:ℝ)*(r p:ℝ))) ≤ 8/25 := by
  obtain ⟨lowCut,weightCut,rows1024,total⟩ := order_head_certificate
  have point (p : ℕ) (hp : p∈S) : (1:ℝ)/((p:ℝ)*(r p:ℝ)) ≤ (weightCut p:ℝ)/1048576 := by
    obtain ⟨prime,big,small,positive,period⟩ := valid p hp
    obtain ⟨bound,leCap,truncated⟩ := (rows1024 ⟨p,small⟩) big prime
    change lowCut p ≤ 64 at leCap
    have le : lowCut p ≤ r p := by
      by_cases hr : r p< 64
      · exact truncated ⟨_,hr⟩ positive period
      · omega
    have finalN : 1048576 ≤ weightCut p * p * (r p) := bound.trans (Nat.mul_le_mul_left _ le)
    have pp : 0< (p:ℝ) := by exact_mod_cast prime.pos
    have rp : 0< (r p:ℝ) := by exact_mod_cast positive
    apply (div_le_div_iff₀ (mul_pos pp rp) (by norm_num)).mpr
    simpa only [one_mul,mul_assoc] using (show (1048576:ℝ) ≤ (weightCut p:ℝ)*p*(r p) by exact_mod_cast finalN)
  have subset : S⊆range 1024 := fun p hp => Finset.mem_range.mpr (valid p hp).2.2.1
  have wt : ∑p∈S,weightCut p ≤ 335368 := total ▸ Finset.sum_le_sum_of_subset_of_nonneg subset (by intros; omega)
  calc
    _ ≤ ∑p∈S,(weightCut p:ℝ)/1048576 := Finset.sum_le_sum point
    _ = ((∑p∈S,weightCut p : ℕ):ℝ)/1048576 := by push_cast; rw [Finset.sum_div]
    _ ≤ 8/25 := by
      have : ((∑p∈S,weightCut p : ℕ):ℝ) ≤ 335368 := by exact_mod_cast wt
      linarith only [this]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2677-L2688 (via LTS Wiki)
theorem order_fiber_card (d : ℕ) (pos : 0< d) (F : Finset ℕ)
    (valid : ∀p∈F,p.Prime ∧ 1024≤ p ∧ p∣ 2^d-1) : 10*F.card ≤ d := by
  have posM : 0< 2^d-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow pos.ne' (by decide))
  have sub : F ⊆ (2^d-1).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(valid p hp).1,(valid p hp).2.2,posM.ne'⟩
  have prod := Nat.le_of_dvd posM
    ((Finset.prod_dvd_prod_of_subset F _ (fun p : ℕ => p) sub).trans (Nat.prod_primeFactors_dvd _))
  have base : (1024:ℕ)^F.card ≤ ∏p∈F,p := by
    simpa using (Finset.prod_le_prod' (fun p hp => (valid p hp).2.1))
  have small : (2:ℕ)^(10*F.card) ≤ 2^d := by
    rw [pow_mul]; exact (base.trans prod).trans (Nat.sub_le _ _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1< 2)).mp small

/-- In a window of length 3a² at most a²+4 candidates can be prime,
by encoding the residues one and five modulo six in consecutive pairs. -/
private theorem sparse {a : ℕ} (ha : 32 ≤ a) (S : Finset ℕ)
    (h : ∀ p ∈ S, Nat.Prime p ∧ a*a ≤ p ∧ p < 4*(a*a)) :
    10*S.card ≤ 11*(a*a) := by
  let code := fun p : ℕ => 2*(p/6) + (p%6)/4
  have big : 1024 ≤ a*a := Nat.mul_le_mul ha ha
  have res (p : ℕ) (hp : p ∈ S) : p%6 = 1 ∨ p%6 = 5 := by
    obtain ⟨prime,lo,_⟩ := h p hp
    have n2 : ¬ 2 ∣ p := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp d
      omega
    have n3 : ¬ 3 ∣ p := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d
      omega
    omega
  have hc : S.card ≤ (Ico (2*(a*a/6)) (2*(4*(a*a)/6)+2)).card := by
    apply card_le_card_of_injOn code
    · intro p hp
      obtain ⟨_,lo,hi⟩ := h p hp
      apply mem_Ico.mpr
      dsimp only [code]
      omega
    · intro p hp q hq he
      have h1 := res p hp
      have h2 := res q hq
      change 2*(p/6)+(p%6)/4 = 2*(q/6)+(q%6)/4 at he
      omega
  rw [Nat.card_Ico] at hc
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2690-L2755 (via LTS Wiki)
theorem order_shell (a : ℕ) (ha : 32≤ a) (S : Finset ℕ) (r : ℕ → ℕ)
    (valid : ∀p∈S,p.Prime ∧ a*a≤ p ∧ p< 4*(a*a) ∧ 0< r p ∧ p∣ 2^(r p)-1) :
    (∑p∈S,(1:ℝ)/((p:ℝ)*(r p:ℝ))) ≤ 2/(3*(a:ℝ)) := by
  classical
  let f (p : ℕ) := (1:ℝ)/((p:ℝ)*(r p:ℝ))
  let low := S.filter (fun p => r p≤ 3*a)
  let high := S.filter (fun p => ¬r p≤ 3*a)
  have ap : 0< (a:ℝ) := by exact_mod_cast (show 0< a by omega)
  have al : 1024≤ a*a := by nlinarith only [ha,Nat.mul_le_mul ha ha]
  have lows (p : ℕ) (hp : p ∈ low) : r p ∈ Finset.Icc 1 (3*a) :=
    Finset.mem_Icc.mpr ⟨(valid p (mem_filter.mp hp).1).2.2.2.1,(mem_filter.mp hp).2⟩
  have per (d : ℕ) (hd : d∈Finset.Icc 1 (3*a)) :
      (∑p∈low.filter (fun p => r p=d),f p) ≤ 1/(10*(a:ℝ)*a) := by
    let F := low.filter (fun p => r p=d)
    have pos : 0< d := (Finset.mem_Icc.mp hd).1
    have dp : 0< (d:ℝ) := by exact_mod_cast pos
    have prs (p : ℕ) (hp : p∈F) : p∈S ∧ r p=d := ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    have bound := order_fiber_card d pos F (fun p hp => by
      obtain ⟨hs,eq⟩ := prs p hp
      obtain ⟨prime,G,_,_,modp⟩ := valid p hs
      exact ⟨prime,al.trans G,eq ▸ modp⟩)
    have one (p : ℕ) (hp : p∈F) : f p ≤ 1/((a:ℝ)*a*d) := by
      obtain ⟨hs,eq⟩ := prs p hp
      dsimp only [f]
      rw [eq]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.mul_le_mul_right d (valid p hs).2.1
    calc
      _ ≤ F.card • (1/((a:ℝ)*a*d)) := Finset.sum_le_card_nsmul F f _ one
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        have b : 10*(F.card:ℝ)≤ d := by exact_mod_cast bound
        field_simp
        linarith only [b]
  have lowBound : (∑p∈low,f p) ≤ 3/(10*(a:ℝ)) := by
    rw [←Finset.sum_fiberwise_of_maps_to lows f]
    refine (Finset.sum_le_card_nsmul (Finset.Icc 1 (3*a)) _ _ per).trans ?_
    simp only [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring_nf
    rfl
  have hc : 10*high.card ≤ 11*(a*a) := sparse ha high (fun p hp => by
    obtain ⟨prime,lo,hi,_,_⟩ := valid p (mem_filter.mp hp).1
    exact ⟨prime,lo,hi⟩)
  have highBound : (∑p∈high,f p) ≤ 11/(30*(a:ℝ)) := by
    have each (p : ℕ) (hp : p∈high) : f p ≤ 1/((a:ℝ)*a*(3*a)) := by
      obtain ⟨hs,ng⟩ := mem_filter.mp hp
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.mul_le_mul (valid p hs).2.1 (Nat.le_of_lt (Nat.lt_of_not_ge ng))
    refine (Finset.sum_le_card_nsmul high f _ each).trans ?_
    rw [nsmul_eq_mul]
    have b : 10*(high.card:ℝ) ≤ 11*((a:ℝ)*a) := by exact_mod_cast hc
    field_simp
    nlinarith only [b]
  have partition : (∑p∈low,f p)+(∑p∈high,f p)=∑p∈S,f p :=
    Finset.sum_filter_add_sum_filter_not S _ f
  change (∑p∈S,f p) ≤ _
  rw [←partition]
  refine (add_le_add lowBound highBound).trans ?_
  field_simp
  ring_nf
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2763-L2821 (via LTS Wiki)
theorem large_order_reciprocal (S : Finset ℕ) (r : ℕ → ℕ)
    (valid : ∀p∈S, p.Prime ∧ 1024≤ p ∧ 0< r p ∧ p∣ 2^(r p)-1) :
    (∑p∈S,(1:ℝ)/((p:ℝ)*(r p:ℝ))) ≤ 1/24 := by
  classical
  let f (p : ℕ) := (1:ℝ)/((p:ℝ)*(r p:ℝ))
  let a (i : ℕ) := 32*(2:ℕ)^i
  let cut (i : ℕ) := S.filter fun p => p< a i*a i
  have apos (i : ℕ) : 32 ≤ a i := by
    dsimp [a]
    have := Nat.mul_le_mul_left 32 (Nat.one_le_pow i 2 (by decide))
    omega
  have double (i : ℕ) : a (i+1)=2*a i := by dsimp [a]; rw [pow_succ]; ring
  have bounded (i : ℕ) : (∑p∈cut i, f p) ≤ 1/24 - 4/(3*(a i:ℝ)) := by
    induction i with
    | zero =>
      have empty : cut 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hs,lt⟩ := mem_filter.mp hp
        have ge := (valid p hs).2.1
        change p< 1024 at lt
        omega
      simp [empty,a]
      norm_num
    | succ i ih =>
      let T := cut (i+1) \ cut i
      have sq : a (i+1)*a (i+1)=4*(a i*a i) := by rw [double]; ring
      have inc : cut i ⊆ cut (i+1) := by
        intro p hp
        obtain ⟨hs,lt⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hs,sq ▸ (show p< 4*(a i*a i) by omega)⟩
      have shell := order_shell (a i) (apos i) T r (by
        intro p hp
        obtain ⟨current,old⟩ := mem_sdiff.mp hp
        obtain ⟨hs,top⟩ := mem_filter.mp current
        obtain ⟨pp,_,rpos,dvd⟩ := valid p hs
        have before : ¬p< a i*a i := fun lt => old (mem_filter.mpr ⟨hs,lt⟩)
        exact ⟨pp,by omega,sq ▸ top,rpos,dvd⟩)
      have sum : (∑p∈T,f p)+(∑p∈cut i,f p)=∑p∈cut (i+1),f p := Finset.sum_sdiff inc
      have positive : 0< (a i:ℝ) := by exact_mod_cast (show 0< a i from lt_of_lt_of_le (by decide) (apos i))
      rw [←sum,double]
      refine (add_le_add shell ih).trans ?_
      push_cast
      field_simp
      ring_nf
      rfl
  let k := S.sup id
  have final : cut k = S := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have pm : p≤ k := Finset.le_sup (f:=id) hp
    have e : k < 2^k := Nat.lt_two_pow_self
    have small : 2^k ≤ a k := by dsimp [a]; omega
    have grow : a k ≤ a k*a k := by
      have gr : 1≤ a k := (by have := apos k; omega)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a k) gr
    omega
  rw [←final]
  exact (bounded k).trans (sub_le_self _ (by positivity))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2827-L2861 (via LTS Wiki)
theorem order_weighted (S : Finset ℕ) (r : ℕ → ℕ)
    (valid : ∀p∈S,p.Prime ∧ 2< p ∧ 0< r p ∧ p∣ 2^(r p)-1) :
    (∑p∈S,(1:ℝ)/((p:ℝ)*(r p:ℝ))) ≤ 8/25+1/24 := by
  let small := S.filter (fun p => p< 1024)
  let large := S.filter (fun p => ¬p< 1024)
  have sh := small_order_reciprocal small r (fun p hp => by
    obtain ⟨mem,head⟩ := mem_filter.mp hp
    exact ⟨(valid p mem).1,(valid p mem).2.1,head,(valid p mem).2.2⟩)
  have bg := large_order_reciprocal large r (fun p hp => by
    obtain ⟨mem,tail⟩ := mem_filter.mp hp
    exact ⟨(valid p mem).1,le_of_not_gt tail,(valid p mem).2.2⟩)
  rw [←Finset.sum_filter_add_sum_filter_not S (fun p => p< 1024)]
  exact (add_le_add sh bg).trans (by norm_num)

theorem ordinary_order_budget (A : Finset ℕ)
    (good : ∀p∈A,p.Prime ∧ 2< p ∧ Nat.Coprime 2 p ∧ ¬2^(p-1)≡1 [MOD p^2]) :
    (∑p∈A.attach,(1:ℝ)/((p.val:ℝ)*orderOf (ZMod.unitOfCoprime 2 (good p.val p.property).2.2.1))) ≤ 8/25+1/24 := by
  classical
  let r (p : ℕ) : ℕ := if hp:p∈A then orderOf (ZMod.unitOfCoprime 2 (good p hp).2.2.1) else 1
  have ok (p : ℕ) (hp : p∈A) : p.Prime ∧ 2< p ∧ 0< r p ∧ p∣ 2^(r p)-1 := by
    obtain ⟨prime,big,cop,_⟩ := good p hp
    let : NeZero p := ⟨prime.ne_zero⟩
    have k : r p = orderOf (ZMod.unitOfCoprime 2 cop) := dif_pos hp
    rw [k]
    refine ⟨prime,big,orderOf_pos _,?_⟩
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
      ((order_dvd_iff_one p cop _).mp (dvd_refl _)).symm
  have bound := order_weighted A r ok
  calc
    _ = ∑p∈A.attach,(1:ℝ)/((p.val:ℝ)*r p.val) := by
      apply Finset.sum_congr rfl
      intro p _
      simp [r,p.property]
    _ = ∑p∈A,(1:ℝ)/((p:ℝ)*r p) := Finset.sum_attach A (fun p : ℕ => (1:ℝ)/((p:ℝ)*r p))
    _ ≤ _ := bound

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L2877-L2904 (via LTS Wiki)
theorem square_order_total (n L : ℕ) (A : Finset ℕ)
    (good : ∀ p∈A, p.Prime ∧ 2< p ∧ Nat.Coprime 2 p) :
    (↑(∑p∈A, (((range L).filter (fun j => 2^(j+1) ≡ n [MOD p^2])).card-1)) : ℝ) ≤
      (L:ℝ) * ∑ p ∈ A.attach, 1/(orderOf (ZMod.unitOfCoprime 2 ((good p.val p.property).2.2.pow_right 2)):ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_attach A (fun p =>
    (((range L).filter (fun j => 2^(j+1) ≡ n [MOD p^2])).card-1))]
  push_cast
  apply Finset.sum_le_sum
  intro p _
  obtain ⟨prime,_,cop⟩ := good p.val p.property
  let : NeZero (p.val^2) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let r := orderOf (ZMod.unitOfCoprime 2 (cop.pow_right 2))
  have pos : 0< r := orderOf_pos _
  rw [mul_one_div]
  apply (le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)< r)).2
  have hit := one_class_bound (p.val^2) n 1 L (cop.pow_right 2)
  have ub : (((range L).filter (fun j => 2^(j+1) ≡ n [MOD p.val^2])).card-1) ≤ L/r := by
    rw [Nat.sub_le_iff_le_add]
    apply hit.trans
    dsimp only [r]
    split <;> omega
  exact_mod_cast (Nat.mul_le_mul_right r ub).trans (Nat.div_mul_le_self L r)


/- The finite check of @nixhound is extended to all odd primes and
the two reciprocal contributions are added exactly. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos11.erdos_11.R1.H1.R1.H2.R1.lean#L50-L81 (via LTS Wiki)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma finite_exceptional_order_mass (S : Finset ℕ) (r : ℕ → ℕ)
    (valid : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p < 4096 ∧
      2^(p-1) ≡ 1 [MOD p^2] ∧ 0 < r p ∧ p^2 ∣ 2^(r p)-1) :
    ∑ p ∈ S, (1 : ℝ) / (r p : ℝ) ≤ 163 / 49140 := by
  have list_ok : ∀ p : Fin 4096, 2 < p.val →
      2^(p.val-1) ≡ 1 [MOD p.val^2] → p.val = 1093 ∨ p.val = 3511 := by
    decide +kernel
  have head1093 : ∀ i : Fin 364, 0 < i.val → ¬ 1093^2 ∣ 2^i.val-1 := by decide +kernel
  have head3511 : ∀ i : Fin 1755, 0 < i.val → ¬ 3511^2 ∣ 2^i.val-1 := by decide +kernel
  let w (p : ℕ) : ℝ := if p = 1093 then 1 / 364 else 1 / 1755
  have head (p : ℕ) (hp : p ∈ S) : p = 1093 ∨ p = 3511 := by
    obtain ⟨_,large,small,wieferich,_,_⟩ := valid p hp
    exact list_ok ⟨p,small⟩ large wieferich
  have term_bound (p : ℕ) (hp : p ∈ S) : (1:ℝ) / (r p:ℝ) ≤ w p := by
    obtain ⟨_,_,_,_,pos,period⟩ := valid p hp
    rcases head p hp with rfl | rfl
    · have h : 364 ≤ r 1093 := le_of_not_gt fun lt => head1093 ⟨_,lt⟩ pos period
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<364) (by exact_mod_cast h)
    · have h : 1755 ≤ r 3511 := le_of_not_gt fun lt => head3511 ⟨_,lt⟩ pos period
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1755) (by exact_mod_cast h)
  have sub : S ⊆ {1093,3511} := by
    intro p hp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using head p hp
  calc
    _ ≤ ∑ p ∈ S, w p := Finset.sum_le_sum term_bound
    _ ≤ ∑ p ∈ ({1093,3511} : Finset ℕ), w p := Finset.sum_le_sum_of_subset_of_nonneg sub (by
      intro p _ _
      dsimp [w]
      split <;> positivity)
    _ ≤ _ := by norm_num [w]

/-- The deficit in replacing each odd prime by 32 is bounded by a constant.
Only the ten odd primes below 32 can decrease the product. -/
private theorem cost (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p ∧ 2 < p) :
    2^(5*A.card) ≤ 2^14 * ∏ p ∈ A, p := by
  let T := (range 32).filter fun p => Nat.Prime p ∧ 2 < p
  have ht : 32^T.card ≤ 2^14 * ∏ p ∈ T, p := by decide +kernel
  let U := A ∪ T
  have ta : T ⊆ U := subset_union_right
  have aa : A ⊆ U := subset_union_left
  have large : 32^(U \ T).card ≤ ∏ p ∈ U \ T, p := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p hp
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hp
    have hpa := hA p ((mem_union.mp hu).resolve_right hn)
    exact Nat.le_of_not_gt (fun h => hn (mem_filter.mpr ⟨mem_range.mpr h,hpa⟩))
  have small : (∏ p ∈ U \ A, p) ≤ 32^(U \ A).card := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p hp
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hp
    have ht' := (mem_union.mp hu).resolve_left hn
    exact (mem_range.mp (mem_filter.mp ht').1).le
  have lower : 32^U.card ≤ 2^14 * ∏ p ∈ U, p := by
    calc
      _ = 32^(U \ T).card * 32^T.card := by rw [← pow_add, card_sdiff_add_card_eq_card ta]
      _ ≤ (∏ p ∈ U \ T, p) * (2^14 * ∏ p ∈ T, p) := Nat.mul_le_mul large ht
      _ = _ := by rw [mul_left_comm, prod_sdiff ta]
  rw [pow_mul, show (2:ℕ)^5 = 32 by decide]
  apply le_of_mul_le_mul_left _ (show 0 < (32:ℕ)^(U \ A).card by positivity)
  calc
    _ = 32^U.card := by rw [← pow_add, card_sdiff_add_card_eq_card aa]
    _ ≤ _ := lower
    _ = 2^14 * ((∏ p ∈ U \ A, p) * ∏ p ∈ A, p) := by rw [prod_sdiff aa]
    _ ≤ 2^14 * (32^(U \ A).card * ∏ p ∈ A, p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
    _ = _ := by rw [mul_left_comm]

/-- This input requires exponent ten. A separate segmented enumeration
found it was the unique such input among n = 5 mod 8 from ten million
through 2^35. Only the assertion at this input is certified here. -/
theorem first_good :
    Squarefree (6915752957-2^10 : ℕ) ∧ ∀ i : ℕ, i < 10 → ¬ Squarefree (6915752957-2^i : ℕ) := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi hsf
  interval_cases i
  · exact (by decide : ¬ IsUnit (2:ℕ)) (hsf 2 (by decide))
  · exact (by decide : ¬ IsUnit (3:ℕ)) (hsf 3 (by decide))
  · exact (by decide : ¬ IsUnit (23:ℕ)) (hsf 23 (by decide))
  · exact (by decide : ¬ IsUnit (17:ℕ)) (hsf 17 (by decide))
  · exact (by decide : ¬ IsUnit (71:ℕ)) (hsf 71 (by decide))
  · exact (by decide : ¬ IsUnit (5:ℕ)) (hsf 5 (by decide))
  · exact (by decide : ¬ IsUnit (31:ℕ)) (hsf 31 (by decide))
  · exact (by decide : ¬ IsUnit (3:ℕ)) (hsf 3 (by decide))
  · exact (by decide : ¬ IsUnit (11:ℕ)) (hsf 11 (by decide))
  · exact (by decide : ¬ IsUnit (7:ℕ)) (hsf 7 (by decide))

/-- Only the terms beyond the two certified exceptional primes remain.
The inequality is strongest for the minimal positive periods. -/
def H1 : Prop := ∀ (S : Finset ℕ) (r : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 4096 ≤ p ∧ 2^(p-1) ≡ 1 [MOD p^2] ∧
      0 < r p ∧ p^2 ∣ 2^(r p)-1) →
    (∑ p ∈ S, (1:ℝ)/(r p:ℝ)) ≤ 1/225


/-- Multiply each odd prime only once, even if its square divides several shifts. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 5 → 10^7 ≤ n →
  let L := Nat.log 2 (n-1)
  let A := (range (n+1)).filter fun p => p.Prime ∧ 2 < p ∧
    ∃ j ∈ range L, p^2 ∣ n-2^(j+1)
  (∏ p ∈ A, p)^2 ≤ n^5

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn hlarge
  let L := Nat.log 2 (n-1)
  let A := (range (n+1)).filter fun p => p.Prime ∧ 2 < p ∧
    ∃ j ∈ range L, p^2 ∣ n-2^(j+1)
  let hits := fun p : ℕ => (range L).filter fun j => 2^(j+1) ≡ n [MOD p^2]
  have hA : ∀ p ∈ A, p.Prime ∧ 2 < p := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.1⟩
  have hlo : 23 ≤ L := by
    have h := Nat.log_mono_right (b:=2) (show 2^23 ≤ n-1 by omega)
    exact le_trans (by decide : 23 ≤ Nat.log 2 (2^23)) h
  have hupper : n ≤ 2^(L+1) := by
    have h : n-1 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
    omega
  have fit : ∀ j ∈ range L, 2^(j+1) < n := by
    intro j hj
    have hf : 2^L ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
    exact (Nat.pow_le_pow_right (by decide) (mem_range.mp hj)).trans_lt (by omega)
  have size : 10*A.card ≤ 28+5*(L+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    calc
      _ = (2^(5*A.card))^2 := by rw [← pow_mul]; congr 1; omega
      _ ≤ (2^14 * ∏ p ∈ A, p)^2 := Nat.pow_le_pow_left (cost A hA) 2
      _ = 2^28 * (∏ p ∈ A, p)^2 := by rw [mul_pow, ← pow_mul]
      _ ≤ 2^28 * n^5 := Nat.mul_le_mul_left _ (h₂ n hn hlarge)
      _ ≤ 2^28 * (2^(L+1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hupper 5)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have repeated : 100 * (∑ p ∈ A, ((hits p).card - 1)) ≤ 37*L := by
    let O := A.filter (fun p => ¬ 2^(p-1) ≡ 1 [MOD p^2])
    let W := A.filter (fun p => 2^(p-1) ≡ 1 [MOD p^2])
    have cop (p : ℕ) (hp : p ∈ A) : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two (hA _ hp).1).mpr (hA _ hp).2.ne
    have go : ∀ p ∈ O, p.Prime ∧ 2 < p ∧ Nat.Coprime 2 p ∧ ¬ 2^(p-1) ≡ 1 [MOD p^2] := by
      intro p hp
      obtain ⟨mem,hr⟩ := mem_filter.mp hp
      exact ⟨(hA _ mem).1,(hA _ mem).2,cop p mem,hr⟩
    have gw : ∀ p ∈ W, p.Prime ∧ 2 < p ∧ Nat.Coprime 2 p ∧ 2^(p-1) ≡ 1 [MOD p^2] := by
      intro p hp
      obtain ⟨mem,hr⟩ := mem_filter.mp hp
      exact ⟨(hA _ mem).1,(hA _ mem).2,cop p mem,hr⟩
    let f := fun p : ℕ => (hits p).card - 1
    have oc : (↑(∑ p ∈ O, f p) : ℝ) ≤ (L:ℝ)*(8/25+1/24) :=
      (ordinary_total_bound n 1 L O (fun p hp => ⟨(go p hp).1,(go p hp).2.2⟩)).trans
        (mul_le_mul_of_nonneg_left (ordinary_order_budget O go) (Nat.cast_nonneg _))
    have wsum : (∑ p ∈ W.attach, 1/(orderOf (ZMod.unitOfCoprime 2
        ((gw p.val p.property).2.2.1.pow_right 2)):ℝ)) ≤ (1:ℝ)/128 := by
      let r := fun p : ℕ => if h : p ∈ W then
        orderOf (ZMod.unitOfCoprime 2 ((gw p h).2.2.1.pow_right 2)) else 1
      have per (p : ℕ) (hp : p ∈ W) : 0 < r p ∧ p^2 ∣ 2^(r p)-1 := by
        let : NeZero (p^2) := ⟨pow_ne_zero _ (gw p hp).1.ne_zero⟩
        have hc := (gw p hp).2.2.1.pow_right 2
        have hr : r p = orderOf (ZMod.unitOfCoprime 2 hc) := dif_pos hp
        rw [hr]
        refine ⟨orderOf_pos _, ?_⟩
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
          ((order_dvd_iff_one (p^2) hc _).mp (dvd_refl _)).symm
      have initial := finite_exceptional_order_mass (W.filter (fun p => p < 4096)) r (by
        intro p hp
        obtain ⟨mem,hl⟩ := mem_filter.mp hp
        exact ⟨(gw p mem).1,(gw p mem).2.1,hl,(gw p mem).2.2.2,per p mem⟩)
      have rest := h₁ (W.filter (fun p => ¬ p < 4096)) r (by
        intro p hp
        obtain ⟨mem,hl⟩ := mem_filter.mp hp
        exact ⟨(gw p mem).1,by omega,(gw p mem).2.2.2,per p mem⟩)
      calc
        _ = ∑ p ∈ W.attach, (1:ℝ)/(r p.val:ℝ) := by
          apply sum_congr rfl
          intro p _
          simp [r,p.property]
        _ = ∑ p ∈ W, (1:ℝ)/(r p:ℝ) := sum_attach W (fun p => (1:ℝ)/(r p:ℝ))
        _ ≤ _ := by
          rw [← sum_filter_add_sum_filter_not W (fun p => p < 4096)]
          exact (add_le_add initial rest).trans (by norm_num)
    have wc : (↑(∑ p ∈ W, f p) : ℝ) ≤ (L:ℝ)*(1/128) :=
      (square_order_total n L W (fun p hp => ⟨(gw p hp).1,(gw p hp).2.1,(gw p hp).2.2.1⟩)).trans
        (mul_le_mul_of_nonneg_left wsum (Nat.cast_nonneg _))
    have eq : (∑ p ∈ W, f p) + (∑ p ∈ O, f p) = ∑ p ∈ A, f p :=
      sum_filter_add_sum_filter_not A _ f
    change 100 * (∑ p ∈ A, f p) ≤ 37*L
    rw [← eq]
    exact_mod_cast (show (100:ℝ) * (↑(∑ p ∈ W, f p) + ↑(∑ p ∈ O, f p)) ≤ 37*L by
      linarith only [wc,oc,Nat.cast_nonneg (α := ℝ) L])
  have few : (A.biUnion hits).card < (range L).card := by
    have hsum : (A.biUnion hits).card ≤ (∑ p ∈ A, ((hits p).card - 1)) + A.card := by
      calc
        _ ≤ ∑ p ∈ A, (hits p).card := card_biUnion_le
        _ ≤ ∑ p ∈ A, ((hits p).card - 1 + 1) := sum_le_sum (fun p _ => by omega)
        _ = _ := by simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    rw [card_range]
    omega
  obtain ⟨j,hj,miss⟩ := exists_mem_notMem_of_card_lt_card few
  have hfit := fit j hj
  refine ⟨n-2^(j+1),j+1,?_,by omega⟩
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hpd := (dvd_mul_right p p).trans hd
  have hpn : p ≤ n := (Nat.le_of_dvd (by omega : 0 < n-2^(j+1)) hpd).trans (Nat.sub_le _ _)
  have hbig : 2 < p := by
    by_contra! h
    have eq : p=2 := le_antisymm h hp.two_le
    subst p
    rw [pow_succ] at hpd hfit
    omega
  have hd2 : p^2 ∣ n-2^(j+1) := by simpa only [pow_two] using hd
  have hmem : p ∈ A := mem_filter.mpr
    ⟨mem_range.mpr (by omega),hp,hbig,j,hj,hd2⟩
  exact miss (mem_biUnion.mpr ⟨p,hmem,mem_filter.mpr
    ⟨hj,(Nat.modEq_iff_dvd' hfit.le).mpr hd2⟩⟩)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1_H2_R1

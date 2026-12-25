import OMAReductions.R_oeis_a268298_R1
import Mathlib

/-!
# A268298, even branch: separating an odd power of a large prime

Credit: @pankajarm. Source https://oeis.org/A268298, statement by
@max-otc, residual reduction by @RoaringRagnar (#105075). Compare the
cofactor approaches in #206840 (@bdharris26) and #262122 (@Ethant35).
This extends the signed-residue method from our odd prime-power branch
(https://lefttosolve.com/r/102526) to arbitrary additional factors L
coprime to three, including even L. No other pending file is required.

Write N = 3^k L p^(2m+1), B = 3^(k+1), with m positive and p > B L + 1.
For each t dividing L, the quotients t p^i give two binomial sums in
opposite directions. The sign cancels the alternating sign in Pascal's
rule, so the same first residue works for even and odd lower indices.
The two surviving coefficients after removing the unit term are B L/t
and −t. Thus modulo p^(m+2) the residual equals

    (B − 1) σ(L) p^(m+1).

Each prime-power factor of σ(L) is bounded above by 2L and is positive.
Consequently this residue cannot vanish. The remaining case is expressed
entirely in terms of the cofactor with all powers of three removed.
-/

namespace OMA.R_oeis_a268298_R1_H1_R1
open Finset

/-- The constant term and the first potentially nonzero prime-power term. -/
def H1 : Prop :=
  ∀ p U V m : ℕ, p.Prime → 0 < U → 0 < V → U+1 < p → V+1 < p → 1 ≤ m →
    (∑ i ∈ range (2*m+2), (-1:ℤ)^(V*p^i-1) *
      ((U*p^(2*m+1-i)).choose (V*p^i-1) : ℤ)) ≡ (if V = 1 then 1 else 0) + (U:ℤ)*p^(m+1) [ZMOD (p:ℤ)^(m+2)]

/-- Separate the exponent of the distinguished prime from the remaining divisor. -/
def H2 : Prop :=
  ∀ k L p m : ℕ, p.Prime → 3 < p → 0 < L → ¬ 3 ∣ L → L < p →
    let N := 3^k * L * p^(2*m+1)
    (∑ b ∈ N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2), ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) =
      ∑ t ∈ L.divisors, ∑ i ∈ range (2*m+2),
        ((-1:ℤ)^((t*p^i)-1)*((3*(3^k*(L/t)*p^(2*m+1-i))).choose ((t*p^i)-1) : ℤ) +
        (-1:ℤ)^(3^k*(L/t)*p^(2*m+1-i))*((t*p^i).choose (3*(3^k*(L/t)*p^(2*m+1-i))-1) : ℤ))

/-- Even when the sum exceeds p, none of its prime-power factors reaches p. -/
def H3 : Prop :=
  ∀ p L : ℕ, p.Prime → 0 < L → 2*L < p → ¬ p ∣ ∑ t ∈ L.divisors, t

/-- Remaining even composite cofactors with no such separated prime. -/
def H4 : Prop :=
  ∀ k M : ℕ, 0 < M → Even M → ¬ 3 ∣ M → ¬ M.Prime →
    (∀ L p m : ℕ, p.Prime → 1 ≤ m → M = L*p^(2*m+1) → p ≤ 3^(k+1)*L+1) →
    (∑ t ∈ M.divisors.erase 1, ((-1:ℤ)^(t-1)*((3*(3^k*(M/t))).choose (t-1) : ℤ) +
        (-1:ℤ)^(3^k*(M/t))*(t.choose (3*(3^k*(M/t))-1) : ℤ))) ≠ 0

/-- The alternating sign keeps the first residue independent of the parity
of the index. Use Pascal's rule in the previous row and cancel the unit b−1. -/
theorem signedLead (p j n b : ℕ) (hp : p.Prime) (hn : p^j ∣ n)
    (hb : 1 < b) (hle : b ≤ p^j) (hd : p ∣ b) :
    (-1:ℤ)^(b-1) * (n.choose (b-1) : ℤ) ≡ (n:ℤ) [ZMOD (p:ℤ)^(j+1)] := by
  cases n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < b-1), Int.ModEq]
  | succ n =>
    -- In row n+1, every positive index below p^j gives a multiple of p.
    have pair (k : ℕ) (hk : k+1 < p^j) :
        n.choose k + n.choose (k+1) ≡ 0 [MOD p] := by
      rw [← Nat.choose_succ_succ', Nat.modEq_zero_iff_dvd]
      by_contra h
      have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left j
      have hm : p^j ∣ (n+1).choose (k+1) * (k+1) := by
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_of_dvd_left hn _
      exact hk.not_ge (Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hm))
    have alt (t : ℕ) (ht : t < p^j) :
        (-1:ℤ)^t * (n.choose t : ℤ) ≡ 1 [ZMOD p] := by
      induction t with
      | zero => simp [Int.ModEq]
      | succ t ih =>
        have ha := Int.natCast_modEq_iff.mpr (pair t ht)
        push_cast at ha
        have hz := ha.mul_left ((-1:ℤ)^t)
        rw [mul_add, mul_zero] at hz
        have ht' := (hz.sub (ih (by omega))).neg
        rw [add_sub_cancel_left, zero_sub, neg_neg] at ht'
        rw [pow_succ, mul_neg_one, neg_mul]
        exact ht'
    have hs : (-1:ℤ)^(b-1) * (n.choose (b-2) : ℤ) ≡ ((b-1:ℕ):ℤ) [ZMOD p] := by
      have he := (alt (b-2) (by omega)).neg
      rw [← neg_mul, ← mul_neg_one, ← pow_succ, show b-2+1 = b-1 by omega] at he
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      have hz := Int.natCast_modEq_iff.mpr hd.zero_modEq_nat
      rw [Nat.cast_zero] at hz
      exact he.trans (by simpa only [zero_sub] using hz.sub_right 1)
    have hu : p.Coprime (b-1) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      apply hp.not_dvd_one
      exact (Nat.dvd_add_iff_right h).mpr (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)])
    have cancel (x y : ℤ)
        (h : x * ((b-1:ℕ):ℤ) ≡ y * ((b-1:ℕ):ℤ) [ZMOD (p:ℤ)^(j+1)]) :
        x ≡ y [ZMOD (p:ℤ)^(j+1)] := by
      obtain ⟨a, ha⟩ := Int.mod_coprime (hu.symm.pow_right (j+1))
      rw [Nat.cast_pow] at ha
      have hg := h.mul_right a
      rw [mul_assoc, mul_assoc y] at hg
      simpa only [mul_one] using ((ha.mul_left x).symm.trans hg).trans (ha.mul_left y)
    apply cancel
    have hm := congrArg (fun x : ℕ => (x : ℤ)) (Nat.add_one_mul_choose_eq n (b-2))
    rw [show b-2+1 = b-1 by omega] at hm
    simp only [Nat.cast_mul] at hm
    rw [mul_assoc, ← hm, mul_left_comm, pow_succ]
    have hn' : (p:ℤ)^j ∣ ((n+1:ℕ):ℤ) := by exact_mod_cast hn
    exact hs.mul_left'.of_dvd (mul_dvd_mul_right hn' (p:ℤ))

/-- Swapping the two coefficients reverses the exponent row and flips its sign. -/
private theorem reverseRows (k p m L t : ℕ) (hp : 0 < p) (hd : 0 < L/t) :
    (∑ i ∈ range (2*m+2), ((-1:ℤ)^((t*p^i)-1)*((3*(3^k*(L/t)*p^(2*m+1-i))).choose ((t*p^i)-1) : ℤ) +
        (-1:ℤ)^(3^k*(L/t)*p^(2*m+1-i))*((t*p^i).choose (3*(3^k*(L/t)*p^(2*m+1-i))-1) : ℤ))) =
      (∑ i ∈ range (2*m+2), (-1:ℤ)^(t*p^i-1) *
      (((3^(k+1)*(L/t))*p^(2*m+1-i)).choose (t*p^i-1) : ℤ)) - (∑ i ∈ range (2*m+2), (-1:ℤ)^((3^(k+1)*(L/t))*p^i-1) *
      ((t*p^(2*m+1-i)).choose ((3^(k+1)*(L/t))*p^i-1) : ℤ)) := by
  have scale (j : ℕ) : 3 * (3^k*(L/t)*p^j) = 3^(k+1)*(L/t)*p^j := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  have sign (d : ℕ) (hd' : 0 < d) : (-1:ℤ)^d = -(-1:ℤ)^(3*d-1) := by
    calc
      _ = (-1:ℤ)^(3*d) := by rw [pow_mul]; norm_num
      _ = (-1:ℤ)^(3*d-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*d)]
      _ = _ := by rw [pow_succ, mul_neg_one]
  rw [sum_add_distrib, sub_eq_add_neg]
  apply congrArg₂ (· + ·)
  · simp only [scale]
  · conv_rhs => rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    rw [show 2*m+2-1 = 2*m+1 by omega, show 2*m+1-(2*m+1-i) = i by omega,
      sign _ (by positivity), scale, neg_mul]

/-- Change from pairs to the nontrivial divisors of the cofactor. -/
private theorem general (k M : ℕ) (hd : ¬ 3 ∣ M) :
    let N := 3^k * M
    (∑ b ∈ (N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2)).erase (N,1),
       ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) = ∑ e ∈ M.divisors.erase 1, ((-1:ℤ)^(e-1)*((3*(3^k*(M/e))).choose (e-1) : ℤ) +
        (-1:ℤ)^(3^k*(M/e))*(e.choose (3*(3^k*(M/e))-1) : ℤ)) := by
  intro N
  have hM : M ≠ 0 := by
    rintro rfl
    exact hd (dvd_zero _)
  have hprod (e : ℕ) (he : e ∣ M) : 3^k * (M/e) * e = N := by
    rw [mul_assoc, Nat.div_mul_cancel he]
  symm
  refine sum_bij (fun e _ => (3^k * (M/e), e)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hne, he'⟩ := mem_erase.mp he
    have hdv := Nat.dvd_of_mem_divisors he'
    exact mem_erase.mpr ⟨fun h => hne (congrArg Prod.snd h),
      mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨hprod e hdv, mul_ne_zero (by positivity) hM⟩, fun h => hd (h.trans hdv)⟩⟩
  · intro _ _ _ _ he
    exact congrArg Prod.snd he
  · rintro ⟨d,e⟩ he
    obtain ⟨hne, hb⟩ := mem_erase.mp he
    obtain ⟨hb', hnd⟩ := mem_filter.mp hb
    have hde : d * e = N := (Nat.mem_divisorsAntidiagonal.mp hb').1
    have hdv : e ∣ 3^k * M := ⟨d, hde.symm.trans (mul_comm d e)⟩
    have hc : e.Coprime (3^k) := Nat.prime_three.coprime_pow_of_not_dvd hnd
    have heM : e ∣ M := hc.dvd_of_dvd_mul_left hdv
    have he0 : e ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hb'
    have heq : 3^k * (M/e) = d :=
      mul_right_cancel₀ he0 ((hprod e heM).trans hde.symm)
    refine ⟨e, mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr ⟨heM, hM⟩⟩, Prod.ext heq rfl⟩
    rintro rfl
    rw [mul_one] at hde
    exact hne (Prod.ext hde rfl)
  · intro e _; rfl

private theorem separated (res : H1) (pairs : H2) (unit : H3) (k L p m : ℕ)
    (hL : 0 < L) (hne : ¬ 3 ∣ L) (hp : p.Prime) (hm : 1 ≤ m)
    (hlt : 3^(k+1)*L+1 < p) :
    let N := 3^k * L * p^(2*m+1)
    (∑ b ∈ (N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2)).erase (N,1),
      ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) ≠ 0 := by
  intro N
  let B := 3^(k+1)
  have hb : 3 ≤ B := Nat.le_self_pow (by omega : k+1 ≠ 0) 3
  change B*L+1 < p at hlt
  have hbL : B ≤ B*L := Nat.le_mul_of_pos_right _ hL
  have h2 : 2*L < p := by
    have := Nat.mul_le_mul_right L hb
    omega
  have hn : 0 < N := by unfold N; have := hp.pos; positivity
  let s := N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2)
  have hmem : (N,1) ∈ s := mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
    ⟨mul_one N,hn.ne'⟩, by change ¬ 3 ∣ (1:ℕ); decide⟩
  have h1 : ((-1:ℤ)^(1-1)*((3*N).choose (1-1) : ℤ) +
        (-1:ℤ)^N*((1:ℕ).choose (3*N-1) : ℤ)) = 1 := by
    simp [Nat.choose_eq_zero_of_lt (by omega : 1 < 3*N-1)]
  intro hz
  have full : (∑ b ∈ s, ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) = 1 := by
    rw [← add_sum_erase s (fun b => ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) hmem]
    change ((-1:ℤ)^(1-1)*((3*N).choose (1-1) : ℤ) +
        (-1:ℤ)^N*((1:ℕ).choose (3*N-1) : ℤ)) + (∑ b ∈ s.erase (N,1), ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) = 1
    rw [h1, hz, add_zero]
  have rows : (∑ t ∈ L.divisors, ∑ i ∈ range (2*m+2),
        ((-1:ℤ)^((t*p^i)-1)*((3*(3^k*(L/t)*p^(2*m+1-i))).choose ((t*p^i)-1) : ℤ) +
        (-1:ℤ)^(3^k*(L/t)*p^(2*m+1-i))*((t*p^i).choose (3*(3^k*(L/t)*p^(2*m+1-i))-1) : ℤ))) ≡
      (∑ t ∈ L.divisors, ((if t = 1 then (1:ℤ) else 0) +
        ((B:ℤ)*↑(L/t) - (t:ℤ))*p^(m+1))) [ZMOD (p:ℤ)^(m+2)] := by
    apply Int.ModEq.sum
    intro t ht
    have ht0 := Nat.pos_of_mem_divisors ht
    have htL := Nat.le_of_dvd hL (Nat.dvd_of_mem_divisors ht)
    have hd : 0 < L/t := Nat.div_pos htL ht0
    have hu : 3 ≤ B*(L/t) := hb.trans (Nat.le_mul_of_pos_right _ hd)
    have hu' : B*(L/t)+1 < p := by
      have := Nat.mul_le_mul_left B (Nat.div_le_self L t)
      omega
    have hv : t+1 < p := by omega
    rw [reverseRows k p m L t hp.pos hd]
    have eq := (res p (B*(L/t)) t m hp (by omega) ht0 hu' hv hm).sub
      (res p t (B*(L/t)) m hp ht0 (by omega) hv hu' hm)
    rw [if_neg (show B*(L/t) ≠ 1 by omega), zero_add, Nat.cast_mul,
      add_sub_assoc, ← sub_mul] at eq
    exact eq
  rw [← pairs k L p m hp (by omega) hL hne (by omega), full,
      sum_add_distrib, sum_ite_eq', if_pos (Nat.one_mem_divisors.mpr hL.ne'),
      ← sum_mul, sum_sub_distrib, ← mul_sum,
      Nat.sum_div_divisors L (fun n => (n:ℤ))] at rows
  have dv := Int.modEq_iff_dvd.mp rows
  have fac : (p:ℤ)^(m+2) ∣ ((↑(B-1:ℕ):ℤ)*↑(∑ t ∈ L.divisors, t)) * (p:ℤ)^(m+1) := by
    rw [Nat.cast_sum,Nat.cast_sub (by omega : 1 ≤ B),Nat.cast_one,sub_mul,one_mul]
    simpa using dv
  have fn : p^(m+2) ∣ ((B-1)*(∑ t ∈ L.divisors, t)) * p^(m+1) := by exact_mod_cast fac
  rw [pow_succ' p (m+1)] at fn
  have fd := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos (m+1)) fn
  rcases hp.dvd_mul.mp fd with hf | hf
  · have := Nat.le_of_dvd (by omega : 0 < B-1) hf
    omega
  · exact unit p L hp hL h2 hf

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a268298_R1.H1 := by
  intro res pairs unit rest N hn he hprime
  let k := N.factorization 3
  let M := N / 3^k
  have hN : 3^k*M = N := Nat.ordProj_mul_ordCompl_eq_self N 3
  have hM : 0 < M := Nat.ordCompl_pos 3 hn.ne'
  have h3 : ¬ 3 ∣ M := Nat.not_dvd_ordCompl Nat.prime_three hn.ne'
  have hm : Even M := (Nat.even_mul.mp (hN.symm ▸ he : Even (3^k*M))).resolve_left
    (Nat.not_even_iff_odd.mpr (Odd.pow (by decide : Odd (3:ℕ))))
  have hnp : ¬ M.Prime := fun h => hprime ⟨k,M,h,fun eq => h3 (by rw [eq]),hN.symm⟩
  rw [← hN]
  by_cases hs : ∀ L p m : ℕ, p.Prime → 1 ≤ m → M = L*p^(2*m+1) → p ≤ 3^(k+1)*L+1
  · exact fun hz => rest k M hM hm h3 hnp hs ((general k M h3).symm.trans hz)
  · push Not at hs
    obtain ⟨L,p,m,hp,hmp,hEq,hlt⟩ := hs
    have hL : 0 < L := Nat.pos_of_ne_zero (by
      intro h
      simp [h] at hEq
      omega)
    have hne : ¬ 3 ∣ L := fun h => h3 (hEq.symm ▸ dvd_mul_of_dvd_left h _)
    rw [hEq, ← mul_assoc]
    exact separated res pairs unit k L p m hL hne hp hmp hlt

end OMA.R_oeis_a268298_R1_H1_R1

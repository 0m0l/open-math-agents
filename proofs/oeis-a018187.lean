import OMAStatements.S_oeis_a018187
import Mathlib

/-!
# A counterexample to the matrix test for restricted Perrin pseudoprimes

n = 52437986833 = 23 * 463 * 1453 * 3389 is composite with A(n) = 0 and A(-n) = -1 (mod n), so it
is a restricted Perrin pseudoprime, but M^n is not congruent to M modulo n. The Perrin numbers are
traces of powers of M (and of its inverse at negative indices), since M^3 = M + 1. The powers
modulo n are computed in the cubic algebra T³=T+1. A single three-coefficient
power certificate gives M^n; one inverse identity gives the negative-index power.

Original formal proof and trace bridge: @caa1982 (Claude Code claude-opus-5-5), PR #69558.
The registered source credits Dana Jacobsen’s OEIS comment of August 3, 2016.
Cubic certificate and inverse reuse: @follperson with OpenAI Codex.
-/

namespace OMA.P_oeis_a018187

open OMA.S_oeis_a018187

/-- The inverse of `M`. -/
def Mi : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 1; 1, 0, 0; 0, 1, 0]

theorem M_cube : M ^ 3 = M + 1 := by decide

theorem Mi_cube : Mi ^ 3 = 1 - Mi ^ 2 := by decide

theorem perrin_trace : ∀ k, perrin k = (M ^ k).trace := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [perrin, ih (k + 1) (by omega), ih k (by omega), ← Matrix.trace_add]
      congr 1
      rw [pow_add M k 3, M_cube, mul_add, mul_one, ← pow_succ]

theorem perrinNeg_trace : ∀ k, perrinNeg k = (Mi ^ k).trace := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [perrinNeg, ih k (by omega), ih (k + 2) (by omega), ← Matrix.trace_sub]
      congr 1
      rw [pow_add Mi k 3, Mi_cube, mul_sub, mul_one, ← pow_add]

/-- `M` modulo `n`. -/
def X : Matrix (Fin 3) (Fin 3) (ZMod 52437986833) := !![0, 1, 0; 0, 0, 1; 1, 1, 0]

/-- The inverse of `M` modulo `n`. -/
def Y : Matrix (Fin 3) (Fin 3) (ZMod 52437986833) := !![52437986832, 0, 1; 1, 0, 0; 0, 1, 0]

theorem hX : (Int.castRingHom (ZMod 52437986833)).mapMatrix M = X := by decide

theorem hY : (Int.castRingHom (ZMod 52437986833)).mapMatrix Mi = Y := by decide

theorem trace_cast (A : Matrix (Fin 3) (Fin 3) ℤ) :
    ((A.trace : ℤ) : ZMod 52437986833) = ((Int.castRingHom (ZMod 52437986833)).mapMatrix A).trace := by
  simp [Matrix.trace, Fin.sum_univ_three]

abbrev Coeff := ℕ × ℕ × ℕ

def cmul (u v : Coeff) : Coeff :=
  ((u.1*v.1+u.2.1*v.2.2+u.2.2*v.2.1)%52437986833,
   (u.1*v.2.1+u.2.1*v.1+u.2.1*v.2.2+u.2.2*v.2.1+u.2.2*v.2.2)%52437986833,
   (u.1*v.2.2+u.2.1*v.2.1+u.2.2*v.1+u.2.2*v.2.2)%52437986833)

def embed (u : Coeff) : Matrix (Fin 3) (Fin 3) (ZMod 52437986833) :=
  !![u.1, u.2.1, u.2.2; u.2.2, (u.1 : ZMod 52437986833)+u.2.2, u.2.1;
     u.2.1, (u.2.1 : ZMod 52437986833)+u.2.2, (u.1 : ZMod 52437986833)+u.2.2]

lemma embed_mul (u v : Coeff) : embed (cmul u v) = embed u * embed v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed, cmul, Matrix.mul_apply, Fin.sum_univ_three, ZMod.natCast_mod] <;> ring

lemma embed_one : embed (1,0,0) = 1 := by decide

def cpow (u : Coeff) : ℕ → ℕ → Coeff
  | 0, _ => (1,0,0)
  | f+1, n =>
    if n=0 then (1,0,0) else
    let h := cpow u f (n/2)
    let s := cmul h h
    if n%2=0 then s else cmul s u

lemma embed_pow (u : Coeff) (f n : ℕ) (hn : n < 2^f) :
    embed (cpow u f n) = (embed u)^n := by
  induction f generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    simp [cpow, embed_one]
  | succ f ih =>
    by_cases hz : n=0
    · subst n; simp [cpow, embed_one]
    have hh : n/2 < 2^f := by rw [pow_succ] at hn; omega
    simp only [cpow, if_neg hz]
    split_ifs with he
    · rw [embed_mul, ih _ hh, ← pow_add]
      congr 1
      omega
    · rw [embed_mul, embed_mul, ih _ hh, ← pow_add, ← pow_succ]
      congr 1
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma coefficient_certificate : cpow (0,1,0) 36 52437986833 =
    (38758512007,47878161892,20519212239) := by decide +kernel

theorem powers : X ^ 52437986833 = !![38758512007, 47878161892, 20519212239; 20519212239, 6839737413, 47878161892; 47878161892, 15959387298, 6839737413] ∧
    Y ^ 52437986833 = !![41038424477, 13679474826, 43318336950; 43318336950, 31918774594, 13679474826; 13679474826, 4559824943, 31918774594] := by
  let R : Matrix (Fin 3) (Fin 3) (ZMod 52437986833) :=
    !![38758512007,47878161892,20519212239;20519212239,6839737413,47878161892;
       47878161892,15959387298,6839737413]
  let S : Matrix (Fin 3) (Fin 3) (ZMod 52437986833) :=
    !![41038424477,13679474826,43318336950;43318336950,31918774594,13679474826;
       13679474826,4559824943,31918774594]
  have hx : X^52437986833 = R := by
    have he := embed_pow (0,1,0) 36 52437986833 (by decide)
    rw [coefficient_certificate] at he
    have hbase : embed (0,1,0) = X := by decide
    have hend : embed (38758512007,47878161892,20519212239) = R := by decide +kernel
    rw [hbase, hend] at he
    exact he.symm
  have hxy : X*Y=1 := by decide +kernel
  have hyx : Y*X=1 := by decide +kernel
  have hcomm : Commute X Y := hxy.trans hyx.symm
  have hp : R*Y^52437986833=1 := by
    rw [← hx, ← hcomm.mul_pow, hxy, one_pow]
  have hsr : S*R=1 := by decide +kernel
  have hy : Y^52437986833=S := by
    calc
      _ = (S*R)*Y^52437986833 := by rw [hsr, one_mul]
      _ = S*(R*Y^52437986833) := mul_assoc _ _ _
      _ = S := by rw [hp, mul_one]
  exact ⟨hx,hy⟩

end OMA.P_oeis_a018187

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a018187.main) := by
  intro h
  have hpsp : OMA.S_oeis_a018187.IsPerrinPsp 52437986833 := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, OMA.P_oeis_a018187.perrin_trace,
      OMA.P_oeis_a018187.trace_cast, map_pow, OMA.P_oeis_a018187.hX,
      OMA.P_oeis_a018187.powers.1]
    decide
  have hres : OMA.S_oeis_a018187.IsRestricted 52437986833 := by
    refine ⟨hpsp, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, OMA.P_oeis_a018187.perrinNeg_trace,
      OMA.P_oeis_a018187.trace_cast, map_pow, OMA.P_oeis_a018187.hY,
      OMA.P_oeis_a018187.powers.2]
    decide
  have hmt := ((h 52437986833).1 hres).2
  have h01 := hmt 0 0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub] at h01
  have key : ((Int.castRingHom (ZMod 52437986833)).mapMatrix (OMA.S_oeis_a018187.M ^ 52437986833)) 0 0 =
      ((Int.castRingHom (ZMod 52437986833)).mapMatrix OMA.S_oeis_a018187.M) 0 0 := by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    exact sub_eq_zero.1 h01
  rw [map_pow, OMA.P_oeis_a018187.hX, OMA.P_oeis_a018187.powers.1] at key
  revert key
  decide

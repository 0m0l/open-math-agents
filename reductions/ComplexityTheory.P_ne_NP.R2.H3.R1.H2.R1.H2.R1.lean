import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1

open Filter Finset
open scoped BigOperators



private theorem eventually_mul_pow_le_exp (c d : ℕ) :
    ∀ᶠ m : ℕ in atTop, c*m^d ≤ 2^m := by
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hs : Tendsto (fun m : ℕ => a * (m : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_exp_div_pow_atTop d).comp hs).eventually_ge_atTop ((c : ℝ)/a^d)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp := (le_div_iff₀ (pow_pos (mul_pos ha hmpos) d)).mp hm
  change (c : ℝ)/a^d * (a * (m : ℝ))^d ≤ Real.exp (a * (m : ℝ)) at hp
  rw [mul_comm a (m : ℝ), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    mul_pow] at hp
  have haPow : a^d ≠ 0 := pow_ne_zero _ ha.ne'
  have cancel : (c : ℝ)/a^d * ((m : ℝ)^d * a^d) = (c : ℝ)*(m : ℝ)^d := by
    field_simp
  rw [cancel] at hp
  exact_mod_cast hp

private theorem eventually_arity_overhead (q c d : ℕ) :
    ∀ᶠ m : ℕ in atTop, c*(q*m+1)^d ≤ 2^m := by
  filter_upwards [eventually_mul_pow_le_exp (c*(q+1)^d) d, eventually_ge_atTop (1 : ℕ)]
    with m hb hm
  have grow : q*m+1 ≤ (q+1)*m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    c*(q*m+1)^d ≤ c*((q+1)*m)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow _)
    _ = (c*(q+1)^d)*m^d := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^m := hb



/-- Unroll the repeated state update on all table bits with shared wire indices. -/
def H1 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  ∀ (N : ℕ) (start : List Bool) (upd read : MultiCircuit), ∃ c : MultiCircuit,
    c.1.length ≤ 2 + N*upd.1.length + read.1.length ∧
    ∀ table : List Bool, table.length = N →
      run c table = run read (table.foldl (fun s b => run upd (s ++ [b])) start)

/-- Every evaluator with short descriptions covers at most half the truth tables. -/
def H2 : Prop :=
  ∀ (eval : List Bool × List Bool → Bool) (n L : ℕ) (p : List Bool → Bool),
    L+2 ≤ 2^n →
    (∀ table : List Bool, table.length = 2^n → p table = true →
      ∃ code : List Bool, code.length ≤ L ∧ ∀ addr : List Bool, addr.length = n →
        eval (code,addr) = table[addr.foldl (fun j b => 2*j+cond b 1 0) 0]?.getD false) →
    (𝔼 x : Fin (2^n) → Bool, if p (List.ofFn x) then (1:ℚ) else 0) ≤ 1/2

/-- Open pseudorandomness assumption, in the spirit of Razborov and Rudich.
Each sampled table has a short NAND description. A distinguisher sees the
whole table and need not be a streaming algorithm. -/
def H3 : Prop :=
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let eval := fun (input : List Bool × List Bool) =>
    let bits := input.1
    let addr := input.2
    let w := 4*(addr.length+1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j+cond b 1 0) 0
    let wires := (List.range (bits.length/(2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  ∀ N : ℕ, ∃ n ≥ N, ∃ T : (Fin ((n+1)^4) → Bool) → List Bool,
    (∀ s, (T s).length = 2^n ∧ ∃ code : List Bool, code.length ≤ (n+1)^4 ∧
      ∀ addr : List Bool, addr.length = n →
        eval (code,addr) = (T s)[addr.foldl (fun j b => 2*j+cond b 1 0) 0]?.getD false) ∧
    ∀ c : MultiCircuit, c.1.length ≤ 2^(2*n) →
      (𝔼 s, if run c (T s) = [true] then (1:ℚ) else 0) ≤
        (𝔼 x : Fin (2^n) → Bool, if run c (List.ofFn x) = [true] then (1:ℚ) else 0) + 1/4

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1.H2 := by
  rintro expand count secure ⟨k,d,scanner⟩
  obtain ⟨N,room⟩ := eventually_atTop.1
    ((eventually_arity_overhead 1 3 4).and (eventually_arity_overhead 1 (4*(d+1)) d))
  obtain ⟨n,hn,T,short,fool⟩ := secure N
  obtain ⟨codes,gates⟩ := room n hn
  rw [one_mul] at codes gates
  have small : (n+1)^4 + 2 ≤ 2^n := by
    have : 0 < (n+1)^4 := by positivity
    omega
  obtain ⟨start,upd,read,_,_,_,uc,_,_,rc,ok⟩ := scanner n
  obtain ⟨c,cost,act⟩ := expand (2^n) start upd read
  have limit : c.1.length ≤ 2^(2*n) := by
    have hp : 1 ≤ (n+1)^d := by exact Nat.one_le_pow _ _ (by omega)
    have hb : 4*((n+1)^d+d) ≤ 2^n := by nlinarith
    change upd.1.length ≤ (n+1)^d+d at uc
    change read.1.length ≤ (n+1)^d+d at rc
    rw [two_mul n, pow_add]
    nlinarith [Nat.mul_le_mul_left (2^n) uc, Nat.mul_le_mul_left (2^n) hb]
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let run := fun (c : MultiCircuit) (x : List Bool) =>
    let wires := c.1.foldl (fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    c.2.map (fun i => wires[i]?.getD false)
  let eval := fun (input : List Bool × List Bool) =>
    let bits := input.1
    let addr := input.2
    let w := 4*(addr.length+1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j+cond b 1 0) 0
    let wires := (List.range (bits.length/(2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  have all (s : Fin ((n+1)^4) → Bool) : (if run c (T s) = [true] then (1:ℚ) else 0) = 1 := by
    obtain ⟨len,code⟩ := short s
    exact if_pos ((act (T s) len).trans ((ok _ len).mpr code))
  have bound := count eval n ((n+1)^4)
    (fun x => decide (run c x = [true])) small (by
      intro table len yes
      apply (ok table len).mp
      rw [← act table len]
      exact of_decide_eq_true yes)
  have gap : (𝔼 s, if run c (T s) = [true] then (1:ℚ) else 0) ≤
      (𝔼 x : Fin (2^n) → Bool, if run c (List.ofFn x) = [true] then (1:ℚ) else 0) + 1/4 :=
    fool c limit
  simp only [all,Fintype.expect_const] at gap
  simp only [decide_eq_true_eq] at bound
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1

import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2

/-! Separate secret reuse from statistical extraction on growing blocks. -/
-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3

open Turing Finset
open scoped BigOperators

private theorem chain (n k D B : ℕ) (hn : 4 ≤ n) (hd : D ≤ n) (hb : 0 < B)
    (f : ℕ → ℚ)
    (step : ∀ a m : ℕ, m = min B (D-a) → a < D →
      f (a+m) - f a ≤ 2/(n:ℚ)^(k+2)) :
    f D - f 0 < 1/(n:ℚ)^k := by
  let ε := 2/(n:ℚ)^(k+2)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have bound (a : ℕ) (ha : a ≤ D) : f D - f a ≤ ((D-a:ℕ):ℚ)*ε := by
    generalize h : D-a = u
    induction u using Nat.strong_induction_on generalizing a with
    | h u ih =>
      by_cases htop : a = D
      · subst a
        simpa using (mul_nonneg (Nat.cast_nonneg (α := ℚ) u) hε)
      have hlt : a < D := by omega
      let m := min B (D-a)
      have hm : 0 < m := lt_min hb (Nat.sub_pos_of_lt hlt)
      have hle : m ≤ D-a := min_le_right _ _
      have htail := ih (D-(a+m)) (by omega) (a+m) (by omega) rfl
      have hsum : ((D-(a+m):ℕ):ℚ) + 1 ≤ u := by exact_mod_cast
        (show D-(a+m)+1 ≤ u by omega)
      calc
        _ = (f D - f (a+m)) + (f (a+m) - f a) := by ring
        _ ≤ ((D-(a+m):ℕ):ℚ)*ε + ε := add_le_add htail (step a m rfl hlt)
        _ = (((D-(a+m):ℕ):ℚ)+1)*ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum hε
  calc
    _ ≤ (D:ℚ)*ε := by simpa using bound 0 (Nat.zero_le D)
    _ ≤ (n:ℚ)*ε := by gcongr
    _ < _ := by
      have hn' : 4 ≤ (n:ℚ) := by exact_mod_cast hn
      unfold ε
      rw [pow_add]
      field_simp
      linarith


/-- An independent short block can replace a uniform interval, even for
unbounded observers with the entire public word and all public coins. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ c : ℕ,
    let d := n.sqrt/2
    let L := 2^d/(16*d)+1
    let Z := (Fin n → Bool) × (Fin c → Bool)
    let wt := fun (z : Z) (i : Fin (2*d)) =>
      let bits := (List.ofFn z.1).drop (2*d)
      ((∑ j ∈ range d, (bits[i.val*d+j]?.getD false).toNat * 2^j : ℕ) : ZMod (2^d))
    let fresh := fun (a m : ℕ) (v : Z → (Fin (2*d) → ZMod (2^d)) → ℚ) =>
      𝔼 z : Z, 𝔼 t : ZMod (2^d), 𝔼 f : Fin m → Fin L, 𝔼 u : Fin (2*d) → ZMod (2^d),
        v z (fun i => if h : a ≤ i.val ∧ i.val < a+m then
          t * wt z i + (f ⟨i.val-a,by omega⟩).val else u i)
    let B := d / ((k+7)*Nat.clog 2 n) - 3
    0 < B ∧ ∀ a m : ℕ, a+m ≤ 2*d → m ≤ B →
      ∀ v : Z → (Fin (2*d) → ZMod (2^d)) → ℚ, (∀ z u, 0 ≤ v z u ∧ v z u ≤ 1) →
        fresh a m v - (𝔼 z, 𝔼 u, v z u) ≤ 1/(n:ℚ)^(k+2)

/-- Computational cost of reusing the prefix scalar on the next block
instead of drawing an independent scalar. Both blocks have genuine noise. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    let c := coins.eval n
    let d := n.sqrt/2
    let L := 2^d/(16*d)+1
    let Z := (Fin n → Bool) × (Fin c → Bool)
    let wt := fun (z : Z) (i : Fin (2*d)) =>
      let bits := (List.ofFn z.1).drop (2*d)
      ((∑ j ∈ range d, (bits[i.val*d+j]?.getD false).toNat * 2^j : ℕ) : ZMod (2^d))
    let fresh := fun (a m : ℕ) (v : Z → (Fin (2*d) → ZMod (2^d)) → ℚ) =>
      𝔼 z : Z, 𝔼 t : ZMod (2^d), 𝔼 f : Fin m → Fin L, 𝔼 u : Fin (2*d) → ZMod (2^d),
        v z (fun i => if h : a ≤ i.val ∧ i.val < a+m then
          t * wt z i + (f ⟨i.val-a,by omega⟩).val else u i)
    let pack := fun b : Fin (2*d) → ZMod (2^d) =>
      (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
    let vote := fun (z : Z) b =>
      if test (n,List.ofFn z.1,List.ofFn z.2,pack b) then (1 : ℚ) else 0
    let pref := fun (a : ℕ) (z : Z) (u : Fin (2*d) → ZMod (2^d)) =>
      𝔼 s : ZMod (2^d), 𝔼 e : Fin (2*d) → Fin L,
        vote z (fun i => if i.val < a then s * wt z i + (e i).val else u i)
    let score := fun a => 𝔼 z, 𝔼 u, pref a z u
    let B := d / ((k+7)*Nat.clog 2 n) - 3
    ∀ a : ℕ, a < 2*d →
      let m := min B (2*d-a)
      score (a+m) - fresh a m (pref a) ≤ 1/(n:ℚ)^(k+2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2.H1 := by
  intro stat reuse test coins timed k
  obtain ⟨N,hN⟩ := stat k
  obtain ⟨M,hM⟩ := reuse test coins timed k
  refine ⟨max 4 (max N M),?_⟩
  intro n hn
  let c := coins.eval n
  let d := n.sqrt/2
  let L := 2^d/(16*d)+1
  let Z := (Fin n → Bool) × (Fin c → Bool)
  let wt := fun (z : Z) (i : Fin (2*d)) =>
    let bits := (List.ofFn z.1).drop (2*d)
    ((∑ j ∈ range d, (bits[i.val*d+j]?.getD false).toNat * 2^j : ℕ) : ZMod (2^d))
  let fresh := fun (a m : ℕ) (v : Z → (Fin (2*d) → ZMod (2^d)) → ℚ) =>
    𝔼 z : Z, 𝔼 t : ZMod (2^d), 𝔼 f : Fin m → Fin L, 𝔼 u : Fin (2*d) → ZMod (2^d),
      v z (fun i => if h : a ≤ i.val ∧ i.val < a+m then
        t * wt z i + (f ⟨i.val-a,by omega⟩).val else u i)
  let pack := fun b : Fin (2*d) → ZMod (2^d) =>
    (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
  let vote := fun (z : Z) b =>
    if test (n,List.ofFn z.1,List.ofFn z.2,pack b) then (1 : ℚ) else 0
  let pref := fun (a : ℕ) (z : Z) (u : Fin (2*d) → ZMod (2^d)) =>
    𝔼 s : ZMod (2^d), 𝔼 e : Fin (2*d) → Fin L,
      vote z (fun i => if i.val < a then s * wt z i + (e i).val else u i)
  let score := fun a => 𝔼 z, 𝔼 u, pref a z u
  let B := d / ((k+7)*Nat.clog 2 n) - 3
  obtain ⟨hb,replace⟩ := hN n (by omega) c
  have hd : 2*d ≤ n := by
    have := Nat.sqrt_le_self n
    unfold d
    omega
  have bound (a : ℕ) (z : Z) (u : Fin (2*d) → ZMod (2^d)) :
      0 ≤ pref a z u ∧ pref a z u ≤ 1 := by
    have hv (b : Fin (2*d) → ZMod (2^d)) : 0 ≤ vote z b ∧ vote z b ≤ 1 := by
      unfold vote
      split <;> norm_num
    constructor
    · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => (hv _).1
    · refine (expect_le_expect (g := fun _ => (1:ℚ)) fun _ _ => ?_).trans_eq
        (Fintype.expect_const _)
      exact (expect_le_expect (g := fun _ => (1:ℚ)) fun _ _ => (hv _).2).trans_eq
        (Fintype.expect_const _)
  have close := chain n k (2*d) B (by omega) hd hb score (by
    intro a m hm ha
    have one : score (a+m) - fresh a m (pref a) ≤ 1/(n:ℚ)^(k+2) := by
      rw [hm]
      exact hM n (by omega) a ha
    have two : fresh a m (pref a) - score a ≤ 1/(n:ℚ)^(k+2) :=
      replace a m (by omega) (show m ≤ B by omega) (pref a) (bound a)
    rw [show (2:ℚ) = 1+1 by norm_num, add_div, ← sub_add_sub_cancel (score (a+m)) (fresh a m (pref a)) (score a)]
    exact add_le_add one two)
  rw [← expect_sub_distrib] at close
  have full (i : Fin (2*d)) : i.val < 2*d := i.isLt
  dsimp only [score,pref] at close
  simp only [full, if_true, Nat.not_lt_zero, if_false, Fintype.expect_const] at close
  exact close

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3

import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2

/-! Replace noisy modular samples by high bits of the exact products.
The grid has polynomially many labels for each fixed accuracy exponent.
A single offset vector, fixed across public data and coins, is used for both
experiments. This is a finite comparison, with no assumption on the number
of samples in an external learning-with-rounding theorem. -/
-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R2

open Turing Finset
open scoped BigOperators

private lemma slack (n k : ℕ) (hn : 4 ≤ n) :
    let d := n.sqrt / 2
    let q := 2^d
    let L := q/(16*d)+1
    let W := L/(n^(k+3))+1
    2*((2*d:ℕ):ℚ)*((↑(W-1):ℚ)/L) + 1/(n:ℚ)^(k+1) < 1/(n:ℚ)^k := by
  intro d q L W
  have npos : 0 < (n : ℚ) := by positivity
  have lpos : 0 < (L : ℚ) := by unfold L; positivity
  have hW : (↑(W-1):ℚ) / L ≤ 1 / (n:ℚ)^(k+3) := by
    apply (div_le_div_iff₀ lpos (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (show (W-1)*n^(k+3) ≤ L by
      unfold W
      rw [Nat.add_sub_cancel]
      exact Nat.div_mul_le_self _ _)
  have hd : 2*d ≤ n := (Nat.mul_div_le _ _).trans (Nat.sqrt_le_self _)
  have hd' : ((2*d:ℕ):ℚ) ≤ n := by exact_mod_cast hd
  have hn' : 4 ≤ (n:ℚ) := by exact_mod_cast hn
  calc
    _ ≤ 2*(n:ℚ)*(1/(n:ℚ)^(k+3)) + 1/(n:ℚ)^(k+1) := by gcongr
    _ < _ := by
      rw [pow_add, pow_succ (n:ℚ) k]
      field_simp
      nlinarith

private lemma dyadic (n k : ℕ) (hn : 4 ≤ n) :
    let d := n.sqrt / 2
    let q := 2^d
    let L := q/(16*d)+1
    let r := min d (Nat.clog 2 (16*d*n^(k+3)))
    let p := 2^r
    let W := 2^(d-r)
    q = p*W ∧ p ≤ 32*d*n^(k+3) ∧
    2*((2*d:ℕ):ℚ)*((↑(W-1):ℚ)/L) + 1/(n:ℚ)^(k+1) < 1/(n:ℚ)^k := by
  intro d q L r p W
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hd : 0 < d := by unfold d; omega
  have hr : r ≤ d := min_le_left _ _
  have hq : q = p*W := by
    unfold q p W
    rw [← pow_add, Nat.add_sub_of_le hr]
  refine ⟨hq, ?_, ?_⟩
  · by_cases h : r = 0
    · unfold p
      rw [h, pow_zero]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hlt : r-1 < Nat.clog 2 (16*d*n^(k+3)) :=
      lt_of_lt_of_le (show r-1 < r by omega) (min_le_right _ _)
    calc
      p = 2^(r-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ (16*d*n^(k+3))*2 := Nat.mul_le_mul_right _ (Nat.pow_lt_of_lt_clog hlt).le
      _ = _ := by ring
  · have hW : W-1 ≤ L / n^(k+3) := by
      by_cases h : r = d
      · simp [W, h]
      have hp : 16*d*n^(k+3) ≤ p := by
        have ht : Nat.clog 2 (16*d*n^(k+3)) ≤ d := by unfold r at h; omega
        unfold p r
        rw [min_eq_right ht]
        exact Nat.le_pow_clog (by decide) _
      have hw : W*n^(k+3) ≤ q/(16*d) := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        rw [hq]
        calc
          _ = (16*d*n^(k+3))*W := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hp
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      exact (Nat.mul_le_mul_right _ (Nat.sub_le W 1)).trans (hw.trans (Nat.le_succ _))
    have H := slack n k hn
    change 2*((2*d:ℕ):ℚ)*((↑(L / n^(k+3) + 1 - 1):ℚ)/L) +
      1/(n:ℚ)^(k+1) < 1/(n:ℚ)^k at H
    rw [Nat.add_sub_cancel] at H
    apply lt_of_le_of_lt _ H
    gcongr

/-- Round before adding noise and then fix one common vector of offsets. -/
def H1 : Prop :=
  ∀ (Z : Type) [Fintype Z] [Nonempty Z] (q L W p m : ℕ) [NeZero q],
    0 < L → 0 < W → 0 < p → q = p*W →
    ∀ v : Z → (Fin m → ZMod q) → ℚ, (∀ z x, 0 ≤ v z x ∧ v z x ≤ 1) →
    ∀ c : Z → ZMod q → Fin m → ZMod q,
    ∃ e : Fin m → Fin L,
      let grid := fun (y : Fin m → ℕ) i => ((y i*W : ℕ) : ZMod q) + ((e i).val : ZMod q)
      (𝔼 z, ((𝔼 s, 𝔼 u : Fin m → Fin L, v z (fun i => c z s i + ((u i).val : ZMod q))) -
        (𝔼 b, v z b))) ≤
        (𝔼 z, ((𝔼 s, v z (grid (fun i => (c z s i).val/W))) -
          (𝔼 y : Fin m → Fin p, v z (grid (fun i => (y i).val))))) +
        2*m*((↑(W-1) : ℚ)/L)

/-- Open high-bit indistinguishability assumption with fixed offsets.
The two label sources are deterministic rounding and independent uniform labels. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let L := 2^d/(16*d)+1
      let r := min d (Nat.clog 2 (16*d*n^(k+3)))
      let W := 2^(d-r)
      ∀ e : Fin (2*d) → Fin L,
        let grid := fun (y : Fin (2*d) → ℕ) i =>
          ((y i*W : ℕ) : ZMod (2^d)) + ((e i).val : ZMod (2^d))
        let pack := fun b : Fin (2*d) → ZMod (2^d) =>
          (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
        (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
          let x := List.ofFn z.1
          let a := x.drop (2*d)
          let wt := fun i : Fin (2*d) =>
            ∑ j ∈ range d, (a[i.val*d+j]?.getD false).toNat * 2^j
          let vote := fun b => if test (n,x,List.ofFn z.2,pack b) then (1 : ℚ) else 0
          (𝔼 s : ZMod (2^d), vote (grid (fun i => (s * (wt i : ZMod (2^d))).val/W))) -
          (𝔼 y : Fin (2*d) → Fin (2^r), vote (grid (fun i => (y i).val)))) ≤ 1/(n:ℚ)^(k+1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2.H1 := by
  intro reduce hard test coins timed k
  obtain ⟨N,h⟩ := hard test coins timed k
  refine ⟨max 4 N,?_⟩
  intro n hn
  let d := n.sqrt / 2
  let L := 2^d/(16*d)+1
  let r := min d (Nat.clog 2 (16*d*n^(k+3)))
  let W := 2^(d-r)
  let Z := (Fin n → Bool) × (Fin (coins.eval n) → Bool)
  let pack := fun b : Fin (2*d) → ZMod (2^d) =>
    (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
  let v := fun (z : Z) b =>
    if test (n,List.ofFn z.1,List.ofFn z.2,pack b) then (1 : ℚ) else 0
  let c := fun (z : Z) (s : ZMod (2^d)) (i : Fin (2*d)) =>
    let a := (List.ofFn z.1).drop (2*d)
    let wt := ∑ j ∈ range d, (a[i.val*d+j]?.getD false).toNat * 2^j
    s * (wt : ZMod (2^d))
  have bound : ∀ z b, 0 ≤ v z b ∧ v z b ≤ 1 := by
    intro z b
    unfold v
    split <;> norm_num
  obtain ⟨eq,_,margin⟩ := dyadic n k (by omega)
  obtain ⟨e,le⟩ := reduce Z (2^d) L W (2^r) (2*d) (Nat.succ_pos _)
    (by unfold W; positivity) (by positivity) eq v bound c
  exact lt_of_le_of_lt (le.trans (add_le_add_left (h n (by omega) e) _))
    (by rw [add_comm]; exact margin)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R2

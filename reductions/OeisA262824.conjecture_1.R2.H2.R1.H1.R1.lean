import OMAReductions.R_OeisA262824_conjecture_1_R2_H2_R1

-- Credit: @Genbox
/-!
The local factor for the minor arcs can be bounded without tracking n modulo
504. For both coefficients the count modulo 9 is constant. Modulo 7 we use
the minimum for that coefficient. Modulo 8 we keep the exceptional class 5,
where the count drops from at least 512 to 384. This leaves two uniform
analytic estimates with no residue counts. The Fourier sums are those of
the parent reduction by BigBastid.
-/
namespace OMA.R_OeisA262824_conjecture_1_R2_H2_R1_H1_R1

open Finset
open scoped Classical

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem bounds (m n : ℕ) (hm : m ∈ ({3,6} : Finset ℕ)) :
    let cnt (q m n : ℕ) :=
      ((Finset.univ : Finset (Fin q × Fin q × Fin q × Fin q)).filter fun x =>
        (x.1.val^2 + x.2.1.val^3 + 2*x.2.2.1.val^3 + m*x.2.2.2.val^3) % q = n % q).card
    (if n%8 = 5 then 384 else 512)*729*(if m = 3 then 336 else 273) ≤
      cnt 8 m n * cnt 9 m n * cnt 7 m n := by
  intro cnt
  have check : ∀ a ∈ ({3,6} : Finset ℕ),
      (∀ i : Fin 8, (if i.val = 5 then 384 else 512) ≤ cnt 8 a i.val) ∧
      (∀ i : Fin 9, 729 ≤ cnt 9 a i.val) ∧
      (∀ i : Fin 7, (if a = 3 then 336 else 273) ≤ cnt 7 a i.val) := by
    decide +kernel
  obtain ⟨e,f,g⟩ := check m hm
  have reduce (q : ℕ) : cnt q m (n%q) = cnt q m n := by simp only [cnt, Nat.mod_mod]
  have x := e ⟨n%8,Nat.mod_lt _ (by decide)⟩
  have y := f ⟨n%9,Nat.mod_lt _ (by decide)⟩
  have z := g ⟨n%7,Nat.mod_lt _ (by decide)⟩
  dsimp only at x y z
  rw [reduce] at x y z
  exact Nat.mul_le_mul (Nat.mul_le_mul x y) z

private theorem weaken (Q n : ℕ) {v w : ℕ} {x : ℝ} (h : v ≤ w)
    (hx : x ≥ -(Q * Real.sqrt n * v / (7 * 504^3))) :
    x ≥ -(Q * Real.sqrt n * w / (7 * 504^3)) := by
  apply le_trans _ hx
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)

def H1 : Prop := ∀ m ∈ ({3,6} : Finset ℕ), ∀ n : ℕ, 32768 < n → n % 8 = 5 →
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S m 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let major := (univ : Finset (ZMod Q)).filter (fun j =>
    ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K)
  let mass : ℕ := 384 * 729 * (if m = 3 then 336 else 273)
  (∑ j ∈ majorᶜ, wave j).re ≥ -(Q * Real.sqrt n * mass / (7 * 504^3))

def H2 : Prop := ∀ m ∈ ({3,6} : Finset ℕ), ∀ n : ℕ, 32768 < n → n % 8 ≠ 5 →
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S m 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let major := (univ : Finset (ZMod Q)).filter (fun j =>
    ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K)
  let mass : ℕ := 512 * 729 * (if m = 3 then 336 else 273)
  (∑ j ∈ majorᶜ, wave j).re ≥ -(Q * Real.sqrt n * mass / (7 * 504^3))

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_1_R2_H2_R1.H1 := by
  intro small other m hm n hn
  have b := bounds m n hm
  by_cases e : n % 8 = 5
  · simp only [if_pos e] at b
    exact weaken (8 * 2^Nat.clog 2 n) n b (small m hm n hn e)
  · simp only [if_neg e] at b
    exact weaken (8 * 2^Nat.clog 2 n) n b (other m hm n hn e)

end OMA.R_OeisA262824_conjecture_1_R2_H2_R1_H1_R1

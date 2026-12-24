import OMAReductions.R_oeis_a307792_R1_H1_R2
import Mathlib

/-!
# A307792, exponents congruent to one modulo four

Source: https://oeis.org/A307792 (Ctibor O. Zizka). We use the exponent
representation of @jiyongparkphysics and the odd branch of @sturdy4days.

Write N = 3^(4a+1) 7^(4b+1), T = N(N+1)/2. The last decimal digit of T
is 1. All its digits must belong to {1,3,7,9} in a solution. For fixed b,
the next k digits determine a modulo 5^k. Indeed, N is 1 modulo 5, so
the sum of two candidate indices plus 1 is a unit at 5. The valuation
of 81^d - 1 for d > 0 is precisely 1 + v₅(d).

H2 implements inversion one base-five digit at a time, testing just five
extensions at each stage. H3 separates the allowed suffix from the rest
of the product. Thus H4 has at most 4^k candidate words per b at scale
5^k, in place of 5^k exponents. The unbounded H4 remains open.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a307792_R1_H1_R2_H2_R1

/-- There are at most four extensions per position. -/
theorem word_bound (k : ℕ) :
  let words : ℕ → Finset (List ℕ) := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ S => (({1,3,7,9} : Finset ℕ) ×ˢ S).image (fun p => p.1 :: p.2))
  (words k).card ≤ 4^k := by
  intro words
  induction k with
  | zero => change ({[]} : Finset (List ℕ)).card ≤ 4^0; simp
  | succ k ih =>
    have hw : words (k+1) = (({1,3,7,9} : Finset ℕ) ×ˢ words k).image
        (fun p => p.1 :: p.2) := rfl
    rw [hw, pow_succ']
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, show ({1,3,7,9} : Finset ℕ).card = 4 by decide]
    exact Nat.mul_le_mul_left _ ih

/-- Finite square of exponents, including indices with hundreds of digits. -/
def H1 : Prop := ∀ a b : ℕ, a < 128 → b < 128 →
  let n := 3^(4*a+1)*7^(4*b+1)
  (Nat.digits 10 (n*(n+1)/2)).prod ≠ n

/-- Correctness of the inverse on every attainable residue. -/
def H2 : Prop :=
  let idx := fun a b : ℕ => 3^(4*a+1)*7^(4*b+1)
  let recover := fun b u : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun k prev =>
      ∑ j ∈ Finset.range 5, let c := prev + 5^k*j
        if idx c b * (idx c b+1) ≡ 2*u [MOD 5^(k+2)] then c else 0)
  ∀ k b u a : ℕ, a < 5^k →
  idx a b * (idx a b+1) ≡ 2*u [MOD 5^(k+1)] → recover b u k = a

/-- A decimal product coprime to ten restricts the suffix alphabet. -/
def H3 : Prop :=
  let words : ℕ → Finset (List ℕ) := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ S => (({1,3,7,9} : Finset ℕ) ×ˢ S).image (fun p => p.1 :: p.2))
  ∀ k n t : ℕ, t % 10 = 1 → n % 2 = 1 → ¬ 5 ∣ n →
  10^k ≤ t → (Nat.digits 10 t).prod = n →
  ∃ w ∈ words k, t % 10^(k+1) = Nat.ofDigits 10 (1 :: w) ∧
    w.prod * ((Nat.digits 10 t).drop (k+1)).prod = n

/-- Remaining product obstruction on the lifted words. -/
def H4 : Prop :=
  let idx := fun a b : ℕ => 3^(4*a+1)*7^(4*b+1)
  let recover := fun b u : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun k prev =>
      ∑ j ∈ Finset.range 5, let c := prev + 5^k*j
        if idx c b * (idx c b+1) ≡ 2*u [MOD 5^(k+2)] then c else 0)
  let words : ℕ → Finset (List ℕ) := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ S => (({1,3,7,9} : Finset ℕ) ×ˢ S).image (fun p => p.1 :: p.2))
  ∀ k b : ℕ, b < 5^k → ∀ w ∈ words k,
  let u := Nat.ofDigits 10 (1 :: w)
  let a := recover b u k
  let n := idx a b
  let t := n*(n+1)/2
  128 ≤ max a b → 5^(k-1) ≤ max a b → t % 10^(k+1) = u →
    w.prod * ((Nat.digits 10 t).drop (k+1)).prod ≠ n

private theorem index_mod (a b : ℕ) : 3^(4*a+1)*7^(4*b+1) ≡ 1 [MOD 20] := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul]
  have h := (((show 3^4 ≡ 1 [MOD 20] by decide).pow a).mul_right 3).mul
    (((show 7^4 ≡ 1 [MOD 20] by decide).pow b).mul_right 7)
  simp only [one_pow, one_mul] at h
  exact h.trans (by decide)

private theorem big (a b : ℕ) : 10^(max a b) ≤ 3^(4*a+1)*7^(4*b+1) := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul]
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    have h1 := Nat.pow_le_pow_left (by decide : 10 ≤ 7^4) b
    have h2 : 0 < (3^4)^a*3 := by positivity
    exact h1.trans (le_trans (by omega : (7^4)^b ≤ (7^4)^b*7) (Nat.le_mul_of_pos_left _ h2))
  · rw [max_eq_left h]
    have h1 := Nat.pow_le_pow_left (by decide : 10 ≤ 3^4) a
    exact h1.trans (le_trans (by omega : (3^4)^a ≤ (3^4)^a*3) (Nat.le_mul_of_pos_right _ (by positivity)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a307792_R1_H1_R2.H2 := by
  intro table lift suffix tail a b n eq
  by_cases h : max a b < 128
  · exact table a b (by omega) (by omega) eq
  let idx := fun a b : ℕ => 3^(4*a+1)*7^(4*b+1)
  let recover := fun b u : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun k prev =>
      ∑ j ∈ Finset.range 5, let c := prev + 5^k*j
        if idx c b * (idx c b+1) ≡ 2*u [MOD 5^(k+2)] then c else 0)
  let k := Nat.log 5 (max a b) + 1
  let t := n*(n+1)/2
  have hm : max a b ≠ 0 := by omega
  have hi : max a b < 5^k := Nat.lt_pow_succ_log_self (by decide) _
  have hlo : 5^(k-1) ≤ max a b := Nat.pow_log_le_self 5 hm
  have hn : n % 20 = 1 := index_mod a b
  have hn' : n*(n+1) % 20 = 2 := by
    rw [Nat.mul_mod, Nat.add_mod, hn]
  have ht : t % 10 = 1 := by unfold t; omega
  have he : n*(n+1) = 2*t := by unfold t; omega
  have hsize : 10^k ≤ t := by
    have hk : k ≤ max a b := Nat.log_lt_self 5 hm
    have hn0 : 0 < n := by omega
    have ht0 : n ≤ t := by unfold t; rw [Nat.le_div_iff_mul_le (by decide)]; nlinarith
    exact (Nat.pow_le_pow_right (by decide) hk).trans ((big a b).trans ht0)
  obtain ⟨w, hw, hs, hp⟩ := suffix k n t ht (by omega) (by omega) hsize eq
  let u := Nat.ofDigits 10 (1 :: w)
  have hz : t ≡ u [MOD 5^(k+1)] := by
    have hm' : t ≡ u [MOD 10^(k+1)] := hs ▸ Nat.mod_modEq t (10^(k+1)) |>.symm
    exact hm'.of_dvd (pow_dvd_pow_of_dvd (by decide) _)
  have ha : recover b u k = a := by
    apply lift k b u a (by omega)
    change n*(n+1) ≡ 2*u [MOD 5^(k+1)]
    rw [he]
    exact hz.mul_left 2
  have hfinal := tail k b (by omega) w hw
  change (let c := recover b u k
          let m := idx c b
          let v := m*(m+1)/2
          128 ≤ max c b → 5^(k-1) ≤ max c b → v % 10^(k+1) = u →
            w.prod * ((Nat.digits 10 v).drop (k+1)).prod ≠ m) at hfinal
  rw [ha] at hfinal
  exact hfinal (by omega) hlo hs hp

end OMA.R_oeis_a307792_R1_H1_R2_H2_R1

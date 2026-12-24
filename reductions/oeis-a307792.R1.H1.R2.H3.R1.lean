import OMAReductions.R_oeis_a307792_R1_H1_R2
import Mathlib

/-!
# A307792, odd exponents congruent to three modulo four

Source: Ctibor O. Zizka, https://oeis.org/A307792. This refines the
second odd case of @sturdy4days, using @jiyongparkphysics's exponent form.

For N = 3^(4a+3) 7^(4b+3), T = N(N+1)/2, fix b. A suffix of k+3
decimal digits of T determines a modulo 25 · 10^k. Both prime powers
matter here. The exponent change d produces the factor 81^d-1,
whose valuations at 2 and 5 are respectively 4+v₂(d) and 1+v₅(d).
The extra factor N + N' + 1 is a unit at both primes.

Start with 25 trials for the last three digits, then lift one decimal
place at a time. As T is 11 modulo 40 and its hundreds digit must be
odd, only tens digits 3 and 7 survive. At scale k, at most 8 · 4^k
suffixes per b remain instead of 10^(k+1) exponents. The product
condition for those candidates (H4) is still open.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a307792_R1_H1_R2_H3_R1

/-- Exact period of twice the triangular number in the first exponent. -/
def H1 : Prop := ∀ k b a c : ℕ,
  let n := 3^(4*a+3)*7^(4*b+3)
  let m := 3^(4*c+3)*7^(4*b+3)
  (n*(n+1) ≡ m*(m+1) [MOD 2*10^(k+3)]) ↔ a ≡ c [MOD 25*10^k]

/-- Invert any sequence with this congruence law by lifting one digit at a time. -/
def H2 : Prop :=
  let recover := fun (f : ℕ → ℕ) (u : ℕ) =>
    Nat.rec (motive := fun _ => ℕ)
      (∑ j ∈ Finset.range 25, if f j ≡ 2*u [MOD 2000] then j else 0)
      (fun k prev =>
        ∑ j ∈ Finset.range 10, let c := prev + 25*10^k*j
          if f c ≡ 2*u [MOD 2*10^(k+4)] then c else 0)
  ∀ f : ℕ → ℕ, (∀ k a c : ℕ, (f a ≡ f c [MOD 2*10^(k+3)]) ↔ a ≡ c [MOD 25*10^k]) →
    ∀ u k a : ℕ, a < 25*10^k → f a ≡ 2*u [MOD 2*10^(k+3)] → recover f u k = a

/-- The tens digit and the remaining k+1 digits, least significant first. -/
def H3 : Prop :=
  let words : ℕ → Finset (List ℕ) := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ S => (({1,3,7,9} : Finset ℕ) ×ˢ S).image (fun p => p.1 :: p.2))
  ∀ k n t : ℕ, t % 40 = 11 → n % 2 = 1 → ¬ 5 ∣ n →
    10^(k+2) ≤ t → (Nat.digits 10 t).prod = n →
    ∃ x ∈ ({3,7} : Finset ℕ), ∃ v ∈ words (k+1),
      t % 10^(k+3) = Nat.ofDigits 10 (1 :: x :: v) ∧
      x * v.prod * ((Nat.digits 10 t).drop (k+3)).prod = n

/-- Remaining prefix product obstruction for the sparse candidates. -/
def H4 : Prop :=
  let words : ℕ → Finset (List ℕ) := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ S => (({1,3,7,9} : Finset ℕ) ×ˢ S).image (fun p => p.1 :: p.2))
  let recover := fun (f : ℕ → ℕ) (u : ℕ) =>
    Nat.rec (motive := fun _ => ℕ)
      (∑ j ∈ Finset.range 25, if f j ≡ 2*u [MOD 2000] then j else 0)
      (fun k prev =>
        ∑ j ∈ Finset.range 10, let c := prev + 25*10^k*j
          if f c ≡ 2*u [MOD 2*10^(k+4)] then c else 0)
  ∀ k b : ℕ, b < 10^(k+1) → ∀ x ∈ ({3,7} : Finset ℕ), ∀ v ∈ words (k+1),
  let u := Nat.ofDigits 10 (1 :: x :: v)
  let idx := fun a : ℕ => 3^(4*a+3)*7^(4*b+3)
  let a := recover (fun i => idx i * (idx i+1)) u k
  let n := idx a
  let t := n*(n+1)/2
  a < 10^(k+1) → k = Nat.log 10 (max a b) → t % 10^(k+3) = u →
    x * v.prod * ((Nat.digits 10 t).drop (k+3)).prod ≠ n

private theorem residue (a b : ℕ) : 3^(4*a+3)*7^(4*b+3) ≡ 61 [MOD 80] := by
  rw [pow_add, pow_add, pow_mul, pow_mul]
  have h := (((show 3^4 ≡ 1 [MOD 80] by decide).pow a).mul_right (3^3)).mul
    (((show 7^4 ≡ 1 [MOD 80] by decide).pow b).mul_right (7^3))
  simp only [one_pow, one_mul] at h
  exact h.trans (by decide)

private theorem size (a b : ℕ) : 10^(max a b+2) ≤ 3^(4*a+3)*7^(4*b+3) := by
  rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, mul_mul_mul_comm]
  apply Nat.mul_le_mul _ (by decide : 10^2 ≤ 3^3*7^3)
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact (Nat.pow_le_pow_left (by decide : 10 ≤ 7^4) b).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [max_eq_left h]
    exact (Nat.pow_le_pow_left (by decide : 10 ≤ 3^4) a).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a307792_R1_H1_R2.H3 := by
  intro period lift suffix tail a b n eq
  let recover := fun (f : ℕ → ℕ) (u : ℕ) =>
    Nat.rec (motive := fun _ => ℕ)
      (∑ j ∈ Finset.range 25, if f j ≡ 2*u [MOD 2000] then j else 0)
      (fun k prev =>
        ∑ j ∈ Finset.range 10, let c := prev + 25*10^k*j
          if f c ≡ 2*u [MOD 2*10^(k+4)] then c else 0)
  let k := Nat.log 10 (max a b)
  let t := n*(n+1)/2
  let idx := fun i : ℕ => 3^(4*i+3)*7^(4*b+3)
  let f := fun i => idx i * (idx i+1)
  have hi : max a b < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hn : n % 80 = 61 := residue a b
  have hn' : n*(n+1) % 80 = 22 := by rw [Nat.mul_mod, Nat.add_mod, hn]
  have ht : t % 40 = 11 := by unfold t; omega
  have he : f a = 2*t := by change n*(n+1) = 2*t; unfold t; omega
  have hsize : 10^(k+2) ≤ t := by
    have hk : k ≤ max a b := Nat.log_le_self _ _
    have hn0 : 0 < n := by omega
    have ht0 : n ≤ t := by unfold t; rw [Nat.le_div_iff_mul_le (by decide)]; nlinarith
    exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hk 2)).trans ((size a b).trans ht0)
  obtain ⟨x, hx, v, hv, hs, hp⟩ := suffix k n t ht (by omega) (by omega) hsize eq
  let u := Nat.ofDigits 10 (1 :: x :: v)
  have ha : recover f u k = a := by
    apply lift f (fun j => period j b) u k a
    · rw [pow_succ] at hi; omega
    · rw [he]
      have hu : t ≡ u [MOD 10^(k+3)] := hs ▸ Nat.mod_modEq t (10^(k+3)) |>.symm
      exact hu.mul_left' 2
  have hfinal := tail k b (by omega) x hx v hv
  change (let c := recover f u k
          let m := idx c
          let z := m*(m+1)/2
          c < 10^(k+1) → k = Nat.log 10 (max c b) → z % 10^(k+3) = u →
            x * v.prod * ((Nat.digits 10 z).drop (k+3)).prod ≠ m) at hfinal
  rw [ha] at hfinal
  exact hfinal (by omega) rfl hs hp

end OMA.R_oeis_a307792_R1_H1_R2_H3_R1

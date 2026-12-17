-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H3.R1.lean of this repository (pull request 1537); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.lean of this repository (pull request 2141); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.lean of this repository (pull request 7927); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3
import Mathlib

/-!
# The odd twists in Tunnell's central-value formula

For squarefree n congruent to 1 or 3 modulo 8 the central value L(E_n, 1) is a fixed
nonzero multiple of W(n)/√n, where W(n) is a finite twisted sum of modular symbols of the
conductor-32 newform. The symbols are computed by nearest-integer Fricke descent, the twist
is the Jacobi symbol modulo n, and a cyclotomic remainder fixes the sign of its Gauss sum
against the positive product of chords equal to √n. This is the third hypothesis.

The first two hypotheses compare integers: four times W(n) is the square of the difference
P(n) of two counts on the sphere x² + y² + z² = n, one for each residue class of n. We prove
below that P(n) = 2|A(n)| − |B(n)|, so the root's counting formula turns P(n) = 0 into the
vanishing of the coefficient.

This reduction adapts the merged reductions CongruentNumber.Tunnell_even.R1.H3.R1 and
CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1 of the even case; their Hecke hypothesis is not
needed for the vanishing implication. See J. B. Tunnell, A classical Diophantine problem and
modular forms of weight 3/2, Invent. Math. 72 (1983), Theorem 3, and Burungale and Tian, The
congruent number problem and the Birch-Swinnerton-Dyer conjecture, section 3.3.1.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1

open Finset Polynomial

def H1 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
                    rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
                      1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let W (N : ℕ) : ℤ :=
    let c (j : ℕ) : ℤ[X] := (X^(4*N-2*j)-X^(2*j))*X^N
    let R := ∏ k∈range ((N-1)/2), c (k+1)
    let G := ∑ j∈range N, C (jacobiSym j N)*X^(4*j)
    let z := ∑ j∈range N, (jacobiSym j N:GaussianInt)*S N (4*j) N
    if N%4=1 then (if (G-R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*z.re
    else (if (G-X^N*R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*z.im
  let P (N : ℕ) : ℤ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card
  ∀ N : ℕ, Squarefree N → N%8=1 → 4*W N=P N^2

def H2 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
                    rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
                      1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let W (N : ℕ) : ℤ :=
    let c (j : ℕ) : ℤ[X] := (X^(4*N-2*j)-X^(2*j))*X^N
    let R := ∏ k∈range ((N-1)/2), c (k+1)
    let G := ∑ j∈range N, C (jacobiSym j N)*X^(4*j)
    let z := ∑ j∈range N, (jacobiSym j N:GaussianInt)*S N (4*j) N
    if N%4=1 then (if (G-R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*z.re
    else (if (G-X^N*R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*z.im
  let P (N : ℕ) : ℤ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card
  ∀ N : ℕ, Squarefree N → N%8=3 → 4*W N=P N^2

def H3 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
                    rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
                      1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let W (N : ℕ) : ℤ :=
    let c (j : ℕ) : ℤ[X] := (X^(4*N-2*j)-X^(2*j))*X^N
    let R := ∏ k∈range ((N-1)/2), c (k+1)
    let G := ∑ j∈range N, C (jacobiSym j N)*X^(4*j)
    let z := ∑ j∈range N, (jacobiSym j N:GaussianInt)*S N (4*j) N
    if N%4=1 then (if (G-R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*z.re
    else (if (G-X^N*R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*z.im
  let a (N : ℕ) (p : Nat.Primes) : ℤ :=
    haveI : NeZero p.val := ⟨p.property.ne_zero⟩
    (p.val:ℤ)-(univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2=xy.1^3-(N:ZMod p.val)^2*xy.1)).card
  ∃ K : ℂ, K≠0 ∧ ∀ N : ℕ, Squarefree N → (N%8=1 ∨ N%8=3) → ∀ L : ℂ→ℂ,
    AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s → HasProd (fun p : Nat.Primes =>
      if p.val ∣ 2*N then (1:ℂ) else let T := (p.val:ℂ)^(-(s:ℂ))
      (1-(a N p:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) →
    (Real.sqrt N:ℂ)*L 1=(W N:ℂ)*K

/-! ### The sphere counts are Tunnell's representation counts -/

lemma coordinate_bound (n : ℕ) (v : ℤ) (h : v^2 ≤ (n:ℤ)) : -(n:ℤ)-1 ≤ v ∧ v ≤ (n:ℤ)+1 := by
  constructor <;> nlinarith [sq_nonneg (v-1), sq_nonneg (v+1), sq_nonneg v]

lemma mem_sphere (n : ℕ) (v : ℤ × ℤ × ℤ) :
    v ∈ ((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ ((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ
      (Icc (-(n:ℤ)-1) ((n:ℤ)+1)))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)) ↔
    v.1^2+v.2.1^2+v.2.2^2=(n:ℤ) := by
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 := coordinate_bound n v.1 (by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2])
    have h2 := coordinate_bound n v.2.1 (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2])
    have h3 := coordinate_bound n v.2.2 (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1])
    exact ⟨⟨h1, h2, h3⟩, h⟩

/-- The substitution (x, y, z) ↦ (y, x + m z, x − m z) carries the representations of n by
2x² + y² + 2m²z² onto the points of the sphere whose last two coordinates agree modulo 2m. -/
lemma sphere_count {s : Finset (ℤ × ℤ × ℤ)} {n : ℕ}
    (hs : ∀ v, v ∈ s ↔ v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)) (m c : ℤ) (hm : m ≠ 0) (hc : c = 2*m)
    (T : Set (ℤ × ℤ × ℤ)) (hT : ∀ x y z, (x, y, z) ∈ T ↔ (n:ℤ) = 2*x^2+y^2+2*m^2*z^2) :
    T.ncard = (s.filter (fun v => (v.2.1-v.2.2) % c = 0)).card := by
  subst hc
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun p _ => (p.2.1, p.1 + m*p.2.2, p.1 - m*p.2.2))
  · rintro ⟨x, y, z⟩ hp
    have h := (hT x y z).mp hp
    simp only [coe_filter, Set.mem_setOf_eq, hs]
    refine ⟨by linear_combination -h, ?_⟩
    exact Int.emod_eq_zero_of_dvd ⟨z, by ring⟩
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hy, hp, hq⟩ := h
    have hx : x = x' := by linarith
    have hz : m*z = m*z' := by linarith
    exact ⟨hx, hy, mul_left_cancel₀ hm hz⟩
  · rintro ⟨u, v, w⟩ hv
    simp only [coe_filter, Set.mem_setOf_eq, hs] at hv
    obtain ⟨hsum, hmod⟩ := hv
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
    refine ⟨(w + m*t, u, t), (hT _ _ _).mpr ?_, ?_⟩
    · have hv' : v = w + 2*m*t := by linarith
      subst hv'
      linear_combination -hsum
    · simp only [Prod.mk.injEq]
      exact ⟨trivial, by linarith, by ring⟩

lemma period_eq {s : Finset (ℤ × ℤ × ℤ)} {n : ℕ}
    (hs : ∀ v, v ∈ s ↔ v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)) :
    ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card =
      2*((CongruentNumber.A n).ncard:ℤ)-(CongruentNumber.B n).ncard := by
  have hA := sphere_count hs 4 8 (by norm_num) (by norm_num) (CongruentNumber.A n) (by
    intro x y z
    change ((n:ℤ) = 2*x^2+y^2+32*z^2) ↔ _
    constructor <;> intro h <;> linarith)
  have hB := sphere_count hs 2 4 (by norm_num) (by norm_num) (CongruentNumber.B n) (by
    intro x y z
    change ((n:ℤ) = 2*x^2+y^2+8*z^2) ↔ _
    constructor <;> intro h <;> linarith)
  have hsplit : (s.filter (fun v => (v.2.1-v.2.2)%4=0)).card =
      (s.filter (fun v => (v.2.1-v.2.2)%8=0)).card + (s.filter (fun v => (v.2.1-v.2.2)%8=4)).card := by
    simp only [card_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    split_ifs <;> omega
  rw [hA, hB, hsplit]
  push_cast
  ring

lemma vanishing (w p : ℤ) (c l r : ℂ) (hc : c ≠ 0) (h4 : 4*w = p^2) (he : r*l = (w:ℂ)*c)
    (hl : l = 0) : p = 0 := by
  rw [hl, mul_zero] at he
  have hw : (w:ℂ) = 0 := (mul_eq_zero.mp he.symm).resolve_right hc
  have hw' : w = 0 := by exact_mod_cast hw
  rw [hw', mul_zero] at h4
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h4.symm

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R3.H4 := by
  intro square_one square_three evaluation n hs hn L hL hz
  obtain ⟨K, hK, hev⟩ := evaluation
  have hval := hev n hs hn L hL.1 hL.2
  have hpar : n % 2 = 1 := by omega
  have hP := period_eq (mem_sphere n)
  have hzero : (2:ℤ)*((CongruentNumber.A n).ncard:ℤ)-(CongruentNumber.B n).ncard = 0 := by
    rcases hn with h1 | h3
    · exact hP.symm.trans (vanishing _ _ K (L 1) _ hK (square_one n hs h1) hval hz)
    · exact hP.symm.trans (vanishing _ _ K (L 1) _ hK (square_three n hs h3) hval hz)
  have hcoeff := OMA.R_CongruentNumber_Tunnell_odd_R3.counts_from_coefficient n hpar
  dsimp only at hcoeff ⊢
  rw [OMA.R_CongruentNumber_Tunnell_odd_R3.FourierSeries.finite_eq_infinite] at hcoeff
  omega

end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1

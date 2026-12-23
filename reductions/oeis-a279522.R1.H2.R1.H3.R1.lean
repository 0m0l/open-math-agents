import OMAReductions.R_oeis_a279522_R1_H2_R1
import Mathlib

/-!
# A279522. A smaller finite search for even arguments

The previous bound for the even case was 110,000,000,000,000. We prove
the assertion from 235,000,000 for n ≡ 2 mod 4 and from 3,750,000,000
for multiples of four outside the descent case. Below those bounds,
the hypotheses can also skip every interval m⁴/39 ≤ n ≤ m⁴/38 with an
eligible m. Only integer comparisons and small congruences are needed
to identify the skipped intervals.

The factor lemma is the reflection argument from the odd branch in
https://github.com/lefttosolve2/open-math-agents/pull/287022. It applies
unchanged to even inputs. The choice of remainder and the finite
verification tasks below concern the even branch.
-/

namespace OMA.R_oeis_a279522_R1_H2_R1_H3_R1

open OMA.S_oeis_a279522

/-- For n ≡ 2 mod 4, every root prime to three is eligible. -/
def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → n < 235000000 →
  (∀ m : ℕ, ¬ 3 ∣ m → m^4 ≤ 39*n → m^4 < 38*n) →
  ∃ w x y z : ℕ, P n w x y z

/-- For 4 ∣ n, the root must have the parity specified in the test. -/
def H2 : Prop := ∀ n : ℕ, 4 ∣ n → ¬ 16 ∣ n → n ≠ 28 → n < 3750000000 →
  (∀ m : ℕ, ¬ 3 ∣ m → m%2 = (if n%8=4 then 1 else 0) →
    m^4 ≤ 39*n → m^4 < 38*n) →
  ∃ w x y z : ℕ, P n w x y z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a279522.R1.H2.R1.H1.lean (via LTS Wiki)
-- Adapted the quaternion product, sign and permutation argument to include reflection.

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem factor (n m a₀ b₀ c₀ : ℤ) (hm : ¬ 3 ∣ m)
    (hN : (m^2)^2+a₀^2+b₀^2+c₀^2=39*n) :
    ∃ q : Quaternion ℤ, Quaternion.normSq q = n ∧
      q.re + 2*q.imI + 3*q.imJ + 5*q.imK = m^2 := by
  let signed {R : Type} [Neg R] (flip : Bool) (x : R) : R :=
    if flip then -x else x

  let permute {R : Type} (p : Fin 6) (a b c : R) : R × R × R :=
    match p with
    | 0 => (a, b, c)
    | 1 => (a, c, b)
    | 2 => (b, a, c)
    | 3 => (b, c, a)
    | 4 => (c, a, b)
    | 5 => (c, b, a)

  let turn {R : Type} [Neg R] (p : Fin 6) (i j k : Bool) (a b c : R) :=
    permute p (signed i a) (signed j b) (signed k c)

  let product {R : Type} [CommRing R] (left : Bool) (t : R) (u : R × R × R) :
      R × R × R × R :=
    let (a,b,c) := u
    let e : R := if left then 1 else -1
    (t-2*a-3*b-5*c, 2*t+a+e*(3*c-5*b), 3*t+b+e*(5*a-2*c), 5*t+c+e*(2*b-3*a))
  let good (t x y z : ZMod 39) : Prop :=
    ∃ (p : Fin 6) (i j k l : Bool), product l t (turn p i j k x y z) = (0,0,0,0)
  have table : ∀ (mode : Bool) (a b c : Fin 20),
      let t : ZMod 39 := if mode then 13 else 1
      let x : ZMod 39 := a.val
      let y : ZMod 39 := b.val
      let z : ZMod 39 := c.val
      t^2 + x^2 + y^2 + z^2 = 0 →
      good t x y z ∨ ∃ i j k : Bool,
        let u := signed i x
        let v := signed j y
        let w := signed k z
        (u+v+w)*13 = 0 ∧ ∀ d : ZMod 39, 3*d = 2*(u+v+w) →
          good t (u-d) (v-d) (w-d) := by
    unfold good product turn permute signed
    decide +kernel
  -- Multiply residues by a unit so the real coordinate is either 1 or 13.
  have normalize : ∀ r : ZMod 39, 13*r ≠ 0 →
      ∃ (mode : Bool) (u v : ZMod 39), v*u = 1 ∧ u*r^2 = if mode then 13 else 1 := by
    decide +kernel
  have div3 (x : ℤ) (hx : 13*(x : ZMod 39) = 0) : 3 ∣ x := by
    have hh : (39 : ℤ) ∣ 13*x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp (by push_cast; exact hx)
    omega
  obtain ⟨mode,U,V,inv,ht⟩ := normalize m (fun h => hm (div3 _ h))
  let L (x : ℤ) : ZMod 39 := U * x
  have cancel (x : ZMod 39) (hx : U * x = 0) : x = 0 := by
    simpa [← mul_assoc,inv] using congrArg (V * ·) hx
  have center (x : ℤ) : ∃ a : ℤ, ∃ i : Fin 20,
      a^2 = x^2 ∧ (i.val : ZMod 39) = L a := by
    have choice : ∀ z : ZMod 39, z.val < 20 ∨ (-z).val < 20 := by decide
    rcases choice (L x) with h|h
    · exact ⟨x, ⟨_,h⟩, rfl, ZMod.natCast_zmod_val (L x)⟩
    · refine ⟨-x, ⟨_,h⟩, by ring, ?_⟩
      change (((-L x).val : ℕ) : ZMod 39) = L (-x)
      rw [ZMod.natCast_zmod_val]
      simp [L]
  obtain ⟨a,ia,sa,ra⟩ := center a₀
  obtain ⟨b,ib,sb,rb⟩ := center b₀
  obtain ⟨c,ic,sc,rc⟩ := center c₀
  rw [← sa, ← sb, ← sc] at hN
  let t := m^2
  have he := congrArg (fun x : ℤ => (x : ZMod 39)) hN
  push_cast at he
  rw [show (39 : ZMod 39) = 0 by decide, zero_mul] at he
  have tL : L t = if mode then 13 else 1 := by simpa [L,t] using ht
  have hz : L t ^ 2 + L a ^ 2 + L b ^ 2 + L c ^ 2 = 0 := by
    unfold L t
    push_cast
    linear_combination U^2 * he
  have tab := table mode ia ib ic
  dsimp only at tab
  rw [ra,rb,rc,← tL] at tab
  have sg (i : Bool) (a : ℤ) : signed i (L a) = L (signed i a) := by
    cases i <;> simp [signed,L]
  have sg2 (i : Bool) (a : ℤ) : (signed i a)^2 = a^2 := by
    cases i <;> simp [signed]
  -- Reflection across the plane x+y+z=0. The table checks all three
  -- possible residues of twice the sum divided by three.
  have rotate (x y z : ℤ)
      (hs : (L x + L y + L z)*13 = 0)
      (all : ∀ d : ZMod 39, 3*d = 2*(L x + L y + L z) →
        good (L t) (L x-d) (L y-d) (L z-d)) :
      ∃ u v w : ℤ, u^2+v^2+w^2=x^2+y^2+z^2 ∧ good (L t) (L u) (L v) (L w) := by
    have div : 3 ∣ x+y+z := by
      apply div3
      apply cancel
      push_cast
      unfold L at hs
      linear_combination hs
    obtain ⟨e,de⟩ := div
    have d : 3 * L (2*e) = 2*(L x + L y + L z) := by
      have hh := congrArg (fun r : ℤ => (r : ZMod 39)) de
      unfold L
      push_cast at hh ⊢
      linear_combination -2 * U * hh
    refine ⟨x-2*e,y-2*e,z-2*e,?_,?_⟩
    · linear_combination -4 * e * de
    · simpa only [L,Int.cast_sub,mul_sub] using all _ d
  obtain ⟨A,B,C,heq,yes⟩ : ∃ A B C : ℤ, A^2+B^2+C^2=a^2+b^2+c^2 ∧
      good (L t) (L A) (L B) (L C) := by
    rcases tab hz with ok|⟨i,j,k,h⟩
    · exact ⟨a,b,c,rfl,ok⟩
    · rw [sg,sg,sg] at h
      simpa only [sg2] using rotate _ _ _ h.1 h.2
  obtain ⟨p,i,j,k,l,ok⟩ := yes
  let u := turn p i j k A B C
  let v := product l t u
  have turnL : turn p i j k (L A) (L B) (L C) = (L u.1,L u.2.1,L u.2.2) := by
    fin_cases p <;> simp [u,turn,permute,sg]
  have prodL (s : ℤ × ℤ × ℤ) :
      product l (L t) (L s.1,L s.2.1,L s.2.2) =
      let r := product l t s
      (L r.1,L r.2.1,L r.2.2.1,L r.2.2.2) := by
    obtain ⟨x,y,z⟩ := s
    cases l <;> simp [L,product] <;> refine ⟨?_,?_,?_,?_⟩ <;> ring
  rw [turnL,prodL] at ok
  change (L v.1,L v.2.1,L v.2.2.1,L v.2.2.2) = (0,0,0,0) at ok
  simp only [Prod.mk.injEq] at ok
  have hw := cancel _ ok.1
  have hx := cancel _ ok.2.1
  have hy := cancel _ ok.2.2.1
  have hz' := cancel _ ok.2.2.2
  obtain ⟨w,ew⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hw
  obtain ⟨x,ex⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hx
  obtain ⟨y,ey⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hy
  obtain ⟨z,ez⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hz'
  have hu : u.1^2 + u.2.1^2 + u.2.2^2 = A^2+B^2+C^2 := by
    fin_cases p <;> simp [u,turn,permute,sg2] <;> ring
  have identities (l : Bool) (t a b c : ℤ) :
      let v := product l t (a,b,c)
      (v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = 39*(t^2+a^2+b^2+c^2)) ∧
        v.1 + 2*v.2.1 + 3*v.2.2.1 + 5*v.2.2.2 = 39*t := by
    cases l <;> constructor <;> dsimp [product] <;> ring
  obtain ⟨hnorm,hlin⟩ := identities l t u.1 u.2.1 u.2.2
  change v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = _ at hnorm
  change v.1 + 2*v.2.1 + 3*v.2.2.1 + 5*v.2.2.2 = _ at hlin
  change v.1 = 39*w at ew
  change v.2.1 = 39*x at ex
  change v.2.2.1 = 39*y at ey
  change v.2.2.2 = 39*z at ez
  rw [ew,ex,ey,ez] at hnorm hlin
  let q : Quaternion ℤ := ⟨w,x,y,z⟩
  refine ⟨q, (Quaternion.normSq_def' q).trans ?_, ?_⟩
  · change w^2 + x^2 + y^2 + z^2 = n
    change t^2+a^2+b^2+c^2 = 39*n at hN
    linarith only [hnorm, hu, hN, heq]
  · change w + 2*x + 3*y + 5*z = t
    linarith only [hlin]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a279522.R1.H2.R1.H2.lean (via LTS Wiki)
-- The three-square theorem below is from merged proofs/mo-302465.R1.H1.lean.
-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩

lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev

lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb

/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMAmo302465R1H1Legendre

private theorem fourth_mod (m : ℕ) :
    m^4 % 16 = if m % 2 = 0 then 0 else 1 := by
  have table : ∀ i : Fin 16, i.val^4 % 16 = if i.val % 2 = 0 then 0 else 1 := by decide
  rw [Nat.pow_mod]
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using
    table ⟨m % 16, Nat.mod_lt _ (by decide)⟩

/-- If the root can have either parity, a gap of two suffices. Otherwise
choose the required parity and avoid multiples of three within four steps. -/
theorem near_fourth (n : ℕ)
    (bound : if n % 4 = 2 then 235000000 ≤ n else 3750000000 ≤ n) :
    ∃ m : ℕ, ¬ 3 ∣ m ∧ 38*n ≤ m^4 ∧ m^4 ≤ 39*n ∧
      (n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0)) := by
  let k := (39*n).sqrt.sqrt
  have lower : k^4 ≤ 39*n := calc
    k^4 = (k^2)^2 := by ring
    _ ≤ (39*n).sqrt^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
    _ ≤ 39*n := Nat.sqrt_le' _
  have upper : 39*n < (k+1)^4 := calc
    39*n < ((k+1)^2)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_sqrt' _)
    _ = (k+1)^4 := by ring
  obtain ⟨m,hmk,free,par,hc⟩ :
      ∃ m ≤ k, ¬ 3 ∣ m ∧ (n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0)) ∧ 38*n ≤ m^4 := by
    split at bound
    · rename_i h
      have hk : 309 ≤ k := by
        apply Nat.le_sqrt'.2
        apply Nat.le_sqrt'.2
        norm_num
        omega
      obtain ⟨m,hm,fr,dist⟩ : ∃ m ≤ k, ¬ 3 ∣ m ∧ k < m + 2 := by
        by_cases f : 3 ∣ k
        · exact ⟨k-1, by omega⟩
        · exact ⟨k, by omega⟩
      have width : 38*(m+2)^4 ≤ 39*m^4 := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 307 ≤ m)
        ring_nf
        omega
      have := upper.trans_le (Nat.pow_le_pow_left dist 4)
      exact ⟨m,hm,fr,Or.inl h,by omega⟩
    · have hk : 617 ≤ k := by
        apply Nat.le_sqrt'.2
        apply Nat.le_sqrt'.2
        norm_num
        omega
      let r := if n%8=4 then 1 else 0
      have hr : r ≤ 1 := by unfold r; split <;> omega
      let j := if k%2=r then k else k-1
      have hj : j ≤ k ∧ k ≤ j+1 ∧ j%2=r := by unfold j; split <;> omega
      obtain ⟨m,hm,fr,pr,dist⟩ : ∃ m ≤ k, ¬ 3 ∣ m ∧ m%2=r ∧ k < m + 4 := by
        by_cases f : 3 ∣ j
        · exact ⟨j-2, by omega⟩
        · exact ⟨j, by omega⟩
      have width : 38*(m+4)^4 ≤ 39*m^4 := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 614 ≤ m)
        ring_nf
        omega
      have := upper.trans_le (Nat.pow_le_pow_left dist 4)
      exact ⟨m,hm,fr,Or.inr pr,by omega⟩
  exact ⟨m,free,hc,(Nat.pow_le_pow_left hmk 4).trans lower,par⟩

/-- Even inputs congruent to two modulo four work with either parity.
For inputs congruent to eight modulo sixteen divide the remainder by four. -/
theorem remainder (n m : ℕ) (hn : Even n) (h16 : ¬ 16 ∣ n)
    (hi : m^4 ≤ 39*n) (par : n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0)) :
    ∃ a b c : ℕ, m^4 + a^2 + b^2 + c^2 = 39*n := by
  let R := 39*n-m^4
  have hR : R + m^4 = 39*n := Nat.sub_add_cancel hi
  have rem := fourth_mod m
  obtain ⟨a,b,c,h⟩ := OMAmo302465R1H1Legendre.legendre_three_squares R (by
    obtain ⟨u,hu⟩ := hn
    intro e v eq
    rcases e with _ | _ | e
    · simp at eq
      rcases par with par|par
      · split at rem <;> omega
      · split at rem <;> split at par <;> omega
    · norm_num at eq
      rcases par with par|par
      · split at rem <;> omega
      · split at rem <;> split at par <;> omega
    · have hdiv : 16 ∣ R := ⟨4^e*(8*v+7), by rw [eq]; ring⟩
      split at rem <;> omega)
  exact ⟨a,b,c,by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a279522.R1.H2.R1.lean (via LTS Wiki)
private theorem dot_bound (p q r x y z : ℤ) :
    (p*x + q*y + r*z)^2 ≤ (p^2 + q^2 + r^2) * (x^2 + y^2 + z^2) := by
  nlinarith only [sq_nonneg (p*y-q*x), sq_nonneg (p*z-r*x), sq_nonneg (q*z-r*y)]

private theorem coordinate_nonneg {v x y z d p q r t n : ℤ}
    (hd : 0 < d) (ht : 0 ≤ t) (hcoeff : p^2 + q^2 + r^2 ≤ 38)
    (hN : v^2 + x^2 + y^2 + z^2 = n) (hT : d*v + (p*x + q*y + r*z) = t)
    (hclose : 38*n ≤ t^2) : 0 ≤ v := by
  by_contra! hneg
  have hlt : t < p*x + q*y + r*z := by nlinarith only [hT, mul_neg_of_pos_of_neg hd hneg]
  have hsq := pow_lt_pow_left₀ hlt ht (by decide : 2 ≠ 0)
  have hc := mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ x^2 + y^2 + z^2 by positivity)
  nlinarith only [hsq, dot_bound p q r x y z, hc, hN, hclose, sq_nonneg v]

theorem of_root {n m : ℕ} (hn : Even n) (h16 : ¬ 16 ∣ n)
    (hm : ¬ 3 ∣ m) (close : 38*n ≤ m^4) (hi : m^4 ≤ 39*n)
    (par : n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0)) :
    ∃ w x y z : ℕ, P n w x y z := by
  obtain ⟨a,b,c,hs⟩ := remainder n m hn h16 hi par
  have hmod : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  obtain ⟨q, hN, hT⟩ := factor n m a b c hmod (by
    rw [← pow_mul]
    exact_mod_cast hs)
  rw [Quaternion.normSq_def'] at hN
  have hclose : 38*(n : ℤ) ≤ ((m : ℤ)^2)^2 := by rw [← pow_mul]; exact_mod_cast close
  have ht := sq_nonneg (m : ℤ)
  have hw := coordinate_nonneg (v := q.re) (d := 1) (p := 2) (q := 3) (r := 5)
    (by decide) ht (by decide) hN (by linarith only [hT]) hclose
  have hx := coordinate_nonneg (v := q.imI) (x := q.re) (y := q.imJ) (z := q.imK)
    (d := 2) (p := 1) (q := 3) (r := 5) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  have hy := coordinate_nonneg (v := q.imJ) (x := q.re) (y := q.imI) (z := q.imK)
    (d := 3) (p := 1) (q := 2) (r := 5) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  have hz := coordinate_nonneg (v := q.imK) (x := q.re) (y := q.imI) (z := q.imJ)
    (d := 5) (p := 1) (q := 2) (r := 3) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  refine ⟨q.re.toNat, q.imI.toNat, q.imJ.toNat, q.imK.toNat, ?_, m, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg, hw, hx, hy, hz] using hN
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg, hw, hx, hy, hz, ← pow_two] using hT

theorem main : H1 → H2 → OMA.R_oeis_a279522_R1_H2_R1.H3 := by
  intro small other n _ hn h16 ne
  by_cases root : ∃ m : ℕ, ¬ 3 ∣ m ∧ 38*n ≤ m^4 ∧ m^4 ≤ 39*n ∧
      (n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0))
  · obtain ⟨m,hm,lo,hi,par⟩ := root
    exact of_root hn h16 hm lo hi par
  have limit := mt (near_fourth n) root
  split at limit
  · rename_i h
    apply small n h (by omega)
    intro m hm hi
    exact lt_of_not_ge fun lo => root ⟨m,hm,lo,hi,Or.inl h⟩
  · obtain ⟨s,hs⟩ := hn
    apply other n (by omega) h16 ne (by omega)
    intro m hm par hi
    exact lt_of_not_ge fun lo => root ⟨m,hm,lo,hi,Or.inr par⟩

end OMA.R_oeis_a279522_R1_H2_R1_H3_R1

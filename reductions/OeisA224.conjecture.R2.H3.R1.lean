import OMAReductions.R_OeisA224_conjecture_R2
import Mathlib

/-!
Squarefree Ordowski moduli. For four ordered primes, integer gaps between the quotient
and successive rational squares give explicit bounds for each new prime and n <= 2^450.
This separates one finite four-prime problem from the residual family with at least five primes.
Credit: @ECqwq, with Codex. The CRT and two-prime proof are due to @HudZah,
the three-prime proof to @marcusbuffett, and the earlier prime count to @BetAdmin237.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.lean
-/

open Finset OeisA224
namespace OrdowskiPrecedents

theorem count_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    a (m*n) = a m * a n := by
  let sqs (R : Type) [Monoid R] [Fintype R] [DecidableEq R] : Finset R :=
    Finset.univ.image fun t : R => t^2

  have mem_sqs {R : Type} [Monoid R] [Fintype R] [DecidableEq R] (x : R) :
      x ∈ sqs R ↔ ∃ r : R, r^2 = x := by simp [sqs]

  have count_mod (n : ℕ) [NeZero n] : a n = (sqs (ZMod n)).card := by
    have eq : (Finset.range n).image (fun k : ℕ => k^2 % n) =
        (sqs (ZMod n)).image ZMod.val := by
      ext x
      constructor
      · rintro hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨(k : ZMod n)^2, (mem_sqs _).mpr ⟨k, rfl⟩,
          by rw [← Nat.cast_pow, ZMod.val_natCast]⟩
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, rfl⟩ := (mem_sqs _).mp hv
        exact Finset.mem_image.mpr ⟨w.val, Finset.mem_range.mpr (ZMod.val_lt _),
          by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
    rw [a, if_neg (NeZero.ne n), eq, Finset.card_image_of_injective _ (ZMod.val_injective _)]

  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let e := ZMod.chineseRemainder h
  have eq : (sqs (ZMod (m*n))).image e = sqs (ZMod m) ×ˢ sqs (ZMod n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, rfl⟩ := (mem_sqs _).mp hy
      rw [map_pow]
      exact Finset.mem_product.mpr ⟨(mem_sqs _).mpr ⟨(e w).1, rfl⟩, (mem_sqs _).mpr ⟨(e w).2, rfl⟩⟩
    · intro hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      obtain ⟨b, hb⟩ := (mem_sqs _).mp h1
      obtain ⟨c, hc⟩ := (mem_sqs _).mp h2
      let w := e.symm (b,c)
      refine Finset.mem_image.mpr ⟨w^2, (mem_sqs _).mpr ⟨w, rfl⟩, ?_⟩
      rw [map_pow, show e w = (b,c) from e.apply_symm_apply _]
      exact Prod.ext hb hc
  rw [count_mod, count_mod m, count_mod n, ← Finset.card_product, ← eq,
    Finset.card_image_of_injective _ e.injective]

private theorem gap {n d k : ℕ} (lo : k*d + 1 < n^2) (hi : n^2 < (k+1)*d+1)
    (hn : 1 ≤ n^2) : ¬ n^2 ≡ 1 [MOD d] := by
  intro ht
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hn).mp ht.symm
  rcases le_or_gt j k with h | h
  · have := Nat.mul_le_mul_right d h
    rw [mul_comm d j] at hj
    omega
  · have := Nat.mul_le_mul_right d (show k+1 ≤ j by omega)
    rw [mul_comm d j] at hj
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem sorted_test {u v : ℕ} (hu : 0 < u) (uv : u < v) :
    ¬ ((2*u+1)*(2*v+1))^2 ≡ 1 [MOD ((u+1)*(v+1))*((u+1)*(v+1)-1)] := by
  have pos : 1 ≤ ((2*u+1)*(2*v+1))^2 := Nat.succ_le_of_lt (by positivity)
  have den : (u+1)*(v+1)-1 = u*v+u+v := by
    rw [Nat.sub_eq_iff_eq_add (Nat.succ_le_of_lt (by positivity))]
    ring
  rw [den]
  by_cases large : 30 ≤ u
  · have vl : 30 ≤ v := by omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le large
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le vl
    apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
  by_cases tail : 901 ≤ v
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le tail
    have upper : u ≤ 29 := by omega
    interval_cases u
    · apply gap (k := 8) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 11) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 12) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 12) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 13) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 13) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 14) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega
    · apply gap (k := 15) _ _ pos <;> ring_nf <;> omega

  have small : ∀ u : Fin 30, ∀ v : Fin 901, 0 < u.val → u.val < v.val →
      ¬ ((2*u.val+1)*(2*v.val+1))^2 ≡ 1 [MOD ((u.val+1)*(v.val+1))*(u.val*v.val+u.val+v.val)] := by
    decide +kernel
  exact small ⟨u, by omega⟩ ⟨v, by omega⟩ hu uv

private theorem ordered_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (hlt : p < q) :
    ¬ (p*q)^2 ≡ 1 [MOD a (p*q) * (a (p*q)-1)] := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at po
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at qo
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hlt.ne
  rw [count_coprime hp.pos hq.pos hc, OMA.R_OeisA224_conjecture_R2.card_squares_prime p hp hp2, OMA.R_OeisA224_conjecture_R2.card_squares_prime q hq hq2]
  obtain ⟨u, hup⟩ := po
  obtain ⟨v, hvq⟩ := qo
  rw [show (p+1)/2 = u+1 by omega, show (q+1)/2 = v+1 by omega, hup, hvq]
  have hpgt := hp.one_lt
  exact sorted_test (by omega) (by omega)

theorem semiprime_fails {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (hne : p ≠ q) :
    ¬ (p*q)^2 ≡ 1 [MOD a (p*q) * (a (p*q)-1)] := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered_primes hp hq po qo h
  · simpa [mul_comm q p] using ordered_primes hq hp qo po h


-- Exactly two distinct prime factors, with at least three factors counted with multiplicity.

set_option maxHeartbeats 1500000 in

private theorem rat_bounds (k x y z p q r : ℚ)
    (hx : 2 ≤ x) (hxy : x < y) (hyz : y < z)
    (hp : p = 2*x-1) (hq : q = 2*y-1) (hr : r = 2*z-1)
    (he : (p*q*r)^2 = k*(x*y*z)*(x*y*z-1)+1) :
    k < 64 ∧ (64-k)*x < 192 ∧ k*x^2 < 16*p^2 ∧
    (16*p^2-k*x^2)*y < 32*p^2 ∧ k*(x*y)^2 < 4*(p*q)^2 ∧
    (p*q^2)^2 < k*(x*y^2)^2 := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have pp : 0 < p := by linarith
  have qp : 0 < q := by linarith
  have rp : 0 < r := by linarith
  let A := x*y*z
  let B := p*q
  let C := x*y
  let N := p*q*r
  have hc : 2 ≤ C := by
    dsimp [C]
    calc 2 ≤ 2*1 := by norm_num
         _ ≤ x*y := by gcongr; linarith
  have ha : 2 ≤ A := by
    change 2 ≤ C*z
    calc 2 ≤ 2*1 := by norm_num
         _ ≤ C*z := by gcongr; linarith
  have han : A < N := by
    dsimp [A,N]
    gcongr <;> linarith
  have ae : N^2 = k*A*(A-1)+1 := he
  have kau : 1 < k*A := by
    by_contra! h
    have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ A-1 by linarith)
    nlinarith only [ae,hu,han,ha,sq_nonneg (N-1)]
  have kl : N^2 < k*A^2 := by nlinarith only [ae,kau]
  have bla : 0 < B := mul_pos pp qp
  have cla : 0 < C := by linarith
  have gap : 0 < 4*z*(C-1)-C := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ z by linarith) (show 0 ≤ C-1 by linarith)
    linarith
  have up : k*C^2 < 4*B^2 := by
    apply lt_of_mul_lt_mul_right (a := A*(A-1))
    calc k*C^2*(A*(A-1)) = (N^2-1)*C^2 := by linear_combination -C^2*ae
         _ < 4*B^2*(A*(A-1)) := by
           change ((B*r)^2-1)*C^2 < 4*B^2*((C*z)*(C*z-1))
           rw [hr]
           nlinarith only [mul_pos (mul_pos (sq_pos_of_pos bla) cla) gap, sq_nonneg C]
    exact mul_nonneg (by linarith) (by linarith)
  have mid : k*x^2 < 16*p^2 := by
    apply lt_of_mul_lt_mul_right (a := y^2)
    calc k*x^2*y^2 = k*C^2 := by dsimp [C]; ring
         _ < 4*B^2 := up
         _ < 16*p^2*y^2 := by
           dsimp [B]
           nlinarith only [mul_pos (sq_pos_of_pos pp) (show 0 < 4*y^2-q^2 by rw [hq]; nlinarith)]
    positivity
  have top : k < 64 := by
    apply lt_of_mul_lt_mul_right (a := x^2)
    calc k*x^2 < 16*p^2 := mid
         _ < 64*x^2 := by rw [hp]; nlinarith
    positivity
  have mono1 : p*y ≤ q*x := by rw [hp,hq]; nlinarith
  have mono2 : q*z ≤ r*y := by rw [hq,hr]; nlinarith
  have mono3 : p*z ≤ r*x := by rw [hp,hr]; nlinarith
  have loy : (p*q^2)^2 < k*(x*y^2)^2 := by
    apply lt_of_mul_lt_mul_right (a := z^2)
    calc (p*q^2)^2*z^2 = (p*q*(q*z))^2 := by ring
         _ ≤ (p*q*(r*y))^2 := by gcongr
         _ = N^2*y^2 := by dsimp [N]; ring
         _ < (k*A^2)*y^2 := mul_lt_mul_of_pos_right kl (sq_pos_of_pos yp)
         _ = k*(x*y^2)^2*z^2 := by dsimp [A]; ring
    positivity
  have lox : p^6 < k*x^6 := by
    apply lt_of_mul_lt_mul_right (a := (y*z)^2)
    calc p^6*(y*z)^2 = (p*(p*y)*(p*z))^2 := by ring
         _ ≤ (p*(q*x)*(r*x))^2 := by gcongr
         _ = N^2*x^4 := by dsimp [N]; ring
         _ < (k*A^2)*x^4 := mul_lt_mul_of_pos_right kl (pow_pos xp 4)
         _ = k*x^6*(y*z)^2 := by dsimp [A]; ring
    positivity
  have bern6 : 64*x^6-192*x^5 ≤ p^6 := by
    subst p
    obtain ⟨u,hu,hu'⟩ : ∃ u : ℚ, 0 ≤ u ∧ x = 2+u := ⟨x-2, by linarith, by ring⟩
    rw [hu']
    ring_nf
    linarith [pow_nonneg hu 2,pow_nonneg hu 3,pow_nonneg hu 4]
  have bern4 : 16*y^4-32*y^3 ≤ q^4 := by
    subst q
    obtain ⟨u,hu,hu'⟩ : ∃ u : ℚ, 0 ≤ u ∧ y = 2+u := ⟨y-2, by linarith, by ring⟩
    rw [hu']
    ring_nf
    linarith [sq_nonneg u]
  refine ⟨top, ?_, mid, ?_, up, loy⟩
  · apply lt_of_mul_lt_mul_right (a := x^5) <;> first | positivity | nlinarith only [lox,bern6]
  · apply lt_of_mul_lt_mul_right (a := y^3) <;> first | positivity |
      nlinarith only [loy,mul_le_mul_of_nonneg_left bern4 (sq_nonneg p)]
-- Split the finite check by the residue of y so individual kernel
-- reductions stay small. The factorial filter discards impossible primes.
set_option maxHeartbeats 20000000 in
private theorem residue_certificate (t : Fin 128) :
    (List.range 64).all (fun k =>
      (List.range (192/(64-k)+1)).all (fun x => Id.run do
        let p := 2*x-1
        if x < 2 || 16*p^2 ≤ k*x^2 || (30 < p && p.gcd (Nat.factorial 30) != 1) then return true
        let bound := 32*p^2/(16*p^2-k*x^2)
        return (List.range (bound/128+1)).all (fun b => Id.run do
          let y := b*128+t.val
          let q := 2*y-1
          let B := p*q
          let C := x*y
          if y ≤ x || 4*B^2 ≤ k*C^2 || (p*q^2)^2 ≥ k*(x*y^2)^2 then return true
          if 30 < q && q.gcd (Nat.factorial 30) != 1 then return true
          let a := 4*B^2-k*C^2
          let b' := 4*B^2-k*C
          let c := B^2-1
          let d := b'^2-4*a*c
          return (b'^2 < 4*a*c || d.sqrt^2 != d || (k == 31 && x == 2 && y == 9)) ) )) = true := by
  fin_cases t <;> as_aux_lemma => decide +kernel

private theorem quadratic_check {k x y : ℕ} (hk : k < 64) (hx : 2 ≤ x)
    (hxy : x < y) (hxb : (64-k)*x < 192)
    (hp : Nat.Prime (2*x-1)) (hq : Nat.Prime (2*y-1))
    (hm : k*x^2 < 16*(2*x-1)^2)
    (hyb : (16*(2*x-1)^2-k*x^2)*y < 32*(2*x-1)^2)
    (hu : k*(x*y)^2 < 4*((2*x-1)*(2*y-1))^2)
    (hl : ((2*x-1)*(2*y-1)^2)^2 < k*(x*y^2)^2) :
    let B := (2*x-1)*(2*y-1)
    let C := x*y
    let a := 4*B^2-k*C^2
    let b := 4*B^2-k*C
    let c := B^2-1
    let d := b^2-4*a*c
    b^2 < 4*a*c ∨ d.sqrt^2 ≠ d ∨ (k=31 ∧ x=2 ∧ y=9) := by
  dsimp only
  let t : Fin 128 := ⟨y%128, Nat.mod_lt _ (by decide)⟩
  have row := List.all_eq_true.mp (residue_certificate t) k (List.mem_range.mpr hk)
  have xmem : x < 192/(64-k)+1 := by
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm x] using hxb.le)
  have slot := List.all_eq_true.mp row x (List.mem_range.mpr xmem)
  have hsieve (p : ℕ) (prime : p.Prime) : 30 < p → p.gcd (Nat.factorial 30) = 1 := by
    intro h
    exact prime.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le_of_gt h) ((prime.dvd_factorial).mp hd))
  have ppass : (decide (30 < 2*x-1) && ((2*x-1).gcd (Nat.factorial 30) != 1)) = false := by
    by_cases h : 30 < 2*x-1
    · simp [h,hsieve _ hp h]
    · simp [h]
  have qpass : (decide (30 < 2*y-1) && ((2*y-1).gcd (Nat.factorial 30) != 1)) = false := by
    by_cases h : 30 < 2*y-1
    · simp [h,hsieve _ hq h]
    · simp [h]
  have notx : ¬ x < 2 := by omega
  simp only [Id.run, notx, decide_false, Nat.not_le_of_gt hm, ppass,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte] at slot
  have yle : y ≤ 32*(2*x-1)^2/(16*(2*x-1)^2-k*x^2) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    simpa only [Nat.mul_comm y] using hyb.le
  have idx := List.all_eq_true.mp slot (y/128) (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right yle)))
  have rebuild : y/128*128+t.val = y := by dsimp [t]; omega
  simp only [rebuild, Nat.not_le_of_gt hxy, Nat.not_le_of_gt hu, Nat.not_le_of_gt hl,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, qpass] at idx
  change (_ || _ || _) = true at idx
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at idx
  tauto

set_option maxHeartbeats 1200000 in
private theorem no_triple (k x y z p q r : ℕ) (hx : 2 ≤ x) (hxy : x < y) (hyz : y < z)
    (hp : p+1=2*x) (hq : q+1=2*y) (hr : r+1=2*z) (pp : p.Prime) (qp : q.Prime)
    (he : (p*q*r)^2 = k*(x*y*z)*(x*y*z-1)+1) : False := by
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  have zp : 0 < z := by omega
  have ara : 1 ≤ x*y*z := Nat.succ_le_of_lt (by positivity)
  have heR : ((p:ℚ)*q*r)^2 = (k:ℚ)*(x*y*z)*(x*y*z-1)+1 := by
    exact_mod_cast (show ((p*q*r:ℕ):ℚ)^2 = ((k*(x*y*z)*(x*y*z-1)+1:ℕ):ℚ) by exact_mod_cast he)
  have hpQ : (p:ℚ)+1=2*x := by exact_mod_cast hp
  have hqQ : (q:ℚ)+1=2*y := by exact_mod_cast hq
  have hrQ : (r:ℚ)+1=2*z := by exact_mod_cast hr
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := rat_bounds k x y z p q r (by exact_mod_cast hx)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz) (by linarith) (by linarith) (by linarith) heR
  have hk : k < 64 := by exact_mod_cast h0
  have hx' : (64-k)*x < 192 := by
    exact_mod_cast (show (((64-k:ℕ):ℚ)*x < 192) by push_cast [Nat.cast_sub hk.le]; exact h1)
  have hmid : k*x^2 < 16*p^2 := by exact_mod_cast h2
  have hy' : (16*p^2-k*x^2)*y < 32*p^2 := by
    exact_mod_cast (show (((16*p^2-k*x^2:ℕ):ℚ)*y < 32*(p:ℚ)^2) by push_cast [Nat.cast_sub hmid.le]; exact h3)
  have hup : k*(x*y)^2 < 4*(p*q)^2 := by exact_mod_cast h4
  have hlo : (p*q^2)^2 < k*(x*y^2)^2 := by exact_mod_cast h5
  have ep : 2*x-1 = p := by omega
  have eq : 2*y-1 = q := by omega
  have cert := quadratic_check hk hx hxy hx' (ep ▸ pp) (eq ▸ qp) (by rwa [ep])
    (by rwa [ep]) (by rwa [ep,eq]) (by rwa [ep,eq])
  dsimp only at cert
  rw [ep,eq] at cert
  let B := p*q
  let C := x*y
  let a := 4*B^2-k*C^2
  let b := 4*B^2-k*C
  let c := B^2-1
  have positiveX : 0 < x := by omega
  have positiveY : 0 < y := by omega
  have positiveZ : 0 < z := by omega
  have bc : 1 ≤ B^2 := by dsimp [B]; have := pp.pos; have := qp.pos; exact Nat.succ_le_of_lt (by positivity)
  have cc : 1 ≤ C := by dsimp [C]; exact Nat.succ_le_of_lt (by positivity)
  have ku : k*C ≤ 4*B^2 := le_trans (Nat.mul_le_mul_left _ (by nlinarith only [cc] : C ≤ C^2)) hup.le
  have quad : (a:ℤ)*z^2+c=b*z := by
    have heI : ((B:ℤ)*r)^2 = (k:ℤ)*(C*z)*(C*z-1)+1 := by
      have h := congrArg (fun t : ℕ => (t:ℤ)) he
      push_cast [Nat.cast_sub ara] at h
      exact h
    have hrI : (r:ℤ)+1=2*z := by exact_mod_cast hr
    rw [show (r:ℤ)=2*z-1 by linarith] at heI
    dsimp only [a,b,c]
    have hu : k*C^2 ≤ 4*B^2 := hup.le
    push_cast [Nat.cast_sub hu, Nat.cast_sub ku, Nat.cast_sub bc]
    linear_combination heI
  have disc : (b:ℤ)^2-4*a*c = (2*(a:ℤ)*z-b)^2 := by linear_combination -4*(a:ℤ)*quad
  let u := (2*(a:ℤ)*z-b).natAbs
  have discriminant : b^2 = 4*a*c + u^2 := by
    have u2 : (u:ℤ)^2 = (2*(a:ℤ)*z-b)^2 := Int.natAbs_sq _
    exact_mod_cast (show (b:ℤ)^2=4*a*c+(u:ℤ)^2 by linarith)
  change b^2 < 4*a*c ∨ (b^2-4*a*c).sqrt^2 ≠ b^2-4*a*c ∨ _ at cert
  have ds : b^2-4*a*c = u^2 := by omega
  rcases cert with bad | bad | ⟨rfl,rfl,rfl⟩
  · omega
  · exact bad (by simp [ds,Nat.sqrt_eq'])
  · norm_num at ep eq
    subst p q
    norm_num [a,b,c,B,C] at quad
    omega


open OeisA224

private theorem triple_fails {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hodd : p ≠ 2) (hpq : p < q) (hqr : q < r) :
    ¬ (p*q*r)^2 ≡ 1 [MOD a (p*q*r)*(a (p*q*r)-1)] := by
  intro htest
  let x := (p+1)/2
  let y := (q+1)/2
  let z := (r+1)/2
  have p3 : 3 ≤ p := by have := hp.two_le; omega
  have halves (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : p+1=2*((p+1)/2) := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two h)
    omega
  have px : p+1=2*x := halves _ hp hodd
  have qy : q+1=2*y := halves _ hq (by omega)
  have rz : r+1=2*z := halves _ hr (by omega)
  have cp := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cr : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hr).mpr (by omega), (Nat.coprime_primes hq hr).mpr hqr.ne⟩
  have ac : a (p*q*r)=x*y*z := by
    rw [count_coprime (Nat.mul_pos hp.pos hq.pos) hr.pos cr,
      count_coprime hp.pos hq.pos cp,
      OMA.R_OeisA224_conjecture_R2.card_squares_prime p hp hodd,
      OMA.R_OeisA224_conjecture_R2.card_squares_prime q hq (by omega),
      OMA.R_OeisA224_conjecture_R2.card_squares_prime r hr (by omega)]
  rw [ac] at htest
  have hs : 1 ≤ (p*q*r)^2 := Nat.succ_le_of_lt (pow_pos (mul_pos (mul_pos hp.pos hq.pos) hr.pos) _)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hs).mp htest.symm
  apply no_triple k x y z p q r (by omega) (by omega) (by omega) px qy rz hp hq
  rw [mul_comm (x*y*z*(x*y*z-1)) k, ← mul_assoc] at hk
  omega

theorem sorted_three (s : Finset ℕ) (h : s.card=3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ s={p,q,r} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := s.card_eq_three.mp h
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hbc with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hac with h₃ | h₃ <;>
    first | omega
          | exact ⟨a,b,c,by omega,by omega,rfl⟩
          | exact ⟨a,c,b,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨b,a,c,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨b,c,a,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨c,a,b,by omega,by omega,by ext; simp; tauto⟩
          | exact ⟨c,b,a,by omega,by omega,by ext; simp; tauto⟩

theorem squarefree_three {n : ℕ} (odd : Odd n) (sf : Squarefree n)
    (hc : n.primeFactors.card=3) : ¬ n^2 ≡ 1 [MOD a n*(a n-1)] := by
  obtain ⟨p,q,r,hpq,hqr,hs⟩ := sorted_three _ hc
  have memp : p ∈ n.primeFactors := by simp [hs]
  have memq : q ∈ n.primeFactors := by simp [hs]
  have memr : r ∈ n.primeFactors := by simp [hs]
  have hpr : p ≠ r := by omega
  have hn := Nat.prod_primeFactors_of_squarefree sf
  have val : n=p*q*r := by
    rw [hs] at hn
    simpa [hpq.ne,hpr,hqr.ne,mul_assoc] using hn.symm
  have po : p ≠ 2 := by
    rintro rfl
    exact odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors memp)
  rw [val]
  exact triple_fails (Nat.prime_of_mem_primeFactors memp) (Nat.prime_of_mem_primeFactors memq)
    (Nat.prime_of_mem_primeFactors memr) po hpq hqr

end OrdowskiPrecedents

namespace OrdowskiPrefix




private theorem product_le_inflate (l : List ℕ) : l.prod ≤ (l.map (·+1)).prod := by
  induction l with
  | nil => simp
  | cons u l ih =>
    change u*l.prod ≤ (u+1)*(l.map (·+1)).prod
    exact Nat.mul_le_mul (by omega) ih

private theorem bernoulli (x : ℕ) (l : List ℕ) (lower : ∀ u ∈ l, x≤u) :
    (x+1)*((l.map (·+1)).prod)^2 ≤ (x+1)*l.prod^2 + (2*l.length)*((l.map (·+1)).prod)^2 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have xu := lower u (by simp)
    have rest := ih (fun v hv => lower v (by simp [hv]))
    let W := (l.map (·+1)).prod
    let V := l.prod
    have vw : V^2 ≤ W^2 := Nat.pow_le_pow_left (product_le_inflate l) 2
    have one : (x+1)*(2*u+1) ≤ 2*(u+1)^2 := by
      nlinarith only [Nat.mul_le_mul_right (2*u+1) (Nat.succ_le_succ xu),Nat.zero_le u]
    have tail := Nat.mul_le_mul_left ((u+1)^2) rest
    change (u+1)^2*((x+1)*W^2) ≤ _ at tail
    have term := Nat.mul_le_mul one vw
    change (x+1)*((u+1)*W)^2 ≤ (x+1)*(u*V)^2 + (2*(l.length+1))*((u+1)*W)^2
    dsimp only [W,V] at *
    nlinarith only [tail,term]

private theorem gap {P B x a k : ℕ} (l : List ℕ) (lower : ∀ u ∈ l, x≤u)
    (vp : 0<l.prod) (ap : 1<a) (kp : 0<k)
    (N : (P*l.prod)^2 = a*(a-1)*k+1) (A : 16*a=B*(l.map (·+1)).prod)
    (extra : B*l.prod+16 ≤ B*(l.map (·+1)).prod) :
    k*B^2 < (16*P)^2 ∧ (x+1)*(16*P)^2 ≤ (x+1)*(k*B^2) + 2*l.length*(16*P)^2 := by
  let V := l.prod
  let W := (l.map (·+1)).prod
  let D := (16*P)^2
  have wp : 0<W := lt_of_lt_of_le vp (product_le_inflate l)
  have pred : a-1+1=a := by omega
  have eb : B*V ≤ 16*(a-1) := by change B*l.prod ≤ _; omega
  have nsmall : (P*V)^2 ≤ k*a^2 := by
    change (P*l.prod)^2 ≤ _
    nlinarith only [N,congrArg (fun z => z*(a*k)) pred,Nat.mul_pos (show 0<a by omega) kp]
  have nlarge : k*(a-1)^2 < (P*V)^2 := by
    change _ < (P*l.prod)^2
    nlinarith only [N,congrArg (fun z => z*((a-1)*k)) pred,Nat.zero_le ((a-1)*k)]
  have gap' : k*B^2 < D := by
    apply Nat.lt_of_mul_lt_mul_right (a := V^2)
    have q := Nat.mul_le_mul_left k (Nat.pow_le_pow_left eb 2)
    dsimp only [D]
    nlinarith only [q,nlarge]
  have near : D*V^2 ≤ (k*B^2)*W^2 := by
    have eqA : 16*a=B*W := A
    dsimp only [D]
    nlinarith only [nsmall,congrArg (fun z => k*z^2) eqA]
  have bern := bernoulli x l lower
  change (x+1)*W^2 ≤ (x+1)*V^2 + 2*l.length*W^2 at bern
  refine ⟨gap',?_⟩
  change (x+1)*D ≤ (x+1)*(k*B^2) + 2*l.length*D
  apply Nat.le_of_mul_le_mul_right (c := W^2) _ (pow_pos wp _)
  nlinarith only [Nat.mul_le_mul_left D bern,Nat.mul_le_mul_left (x+1) near]



theorem prefix_bounds {p q r s a k : ℕ} (hp : 3≤p) (pq : p<q) (qr : q<r) (rs : r<s)
    (ap : 1<a) (hk : 4<k) (N : (p*q*r*s)^2 = a*(a-1)*k+1)
    (A : 16*a=(p+1)*(q+1)*(r+1)*(s+1)) :
    k<256 ∧ (p+1)*(256-k)≤2048 ∧ k*(p+1)^2<256*p^2 ∧
    (q+1)*(256*p^2-k*(p+1)^2)≤1536*p^2 ∧ p*q*r*s≤2^450 := by
  have kp : 0<k := by omega
  have bound (D C F x : ℕ) (h : C<D) (ineq : (x+1)*D ≤ (x+1)*C+F) :
      (x+1)*(D-C) ≤ F ∧ x≤F := by
    have eq := Nat.sub_add_cancel h.le
    have eq' := congrArg (fun z => (x+1)*z) eq
    have lo := Nat.mul_le_mul_left (x+1) (show 1≤D-C by omega)
    constructor <;> nlinarith only [ineq,eq',lo]
  have b0 := gap (P:=1) (B:=1) (x:=p) [p,q,r,s] (by simp; omega)
    (by simp; omega) ap kp (by simpa [mul_assoc] using N) (by simpa [mul_assoc] using A)
    (by simp; ring_nf; omega)
  simp only [List.length_cons,List.length_nil, Nat.reduceAdd, Nat.reduceMul, one_pow, mul_one,
    Nat.reducePow] at b0
  have b1 := gap (P:=p) (B:=p+1) (x:=q) [q,r,s] (by simp; omega)
    (by simp; omega) ap kp (by simpa [mul_assoc] using N) (by simpa [mul_assoc] using A)
    (by simp; ring_nf; omega)
  have b2 := gap (P:=p*q) (B:=(p+1)*(q+1)) (x:=r) [r,s] (by simp; omega)
    (by simp; omega) ap kp (by simpa [mul_assoc] using N) (by simpa [mul_assoc] using A)
    (by simp; nlinarith only [hp,pq,qr,rs,Nat.mul_le_mul hp (show 3≤q by omega)])
  have b3 := gap (P:=p*q*r) (B:=(p+1)*(q+1)*(r+1)) (x:=s) [s] (by simp)
    (by simp; omega) ap kp (by simpa [mul_assoc] using N) (by simpa [mul_assoc] using A)
    (by simp; nlinarith only [hp,pq,qr,rs,Nat.mul_le_mul hp (show 3≤q by omega)])
  have z0 := bound _ _ _ _ b0.1 b0.2
  have z1 := bound _ _ _ _ b1.1 b1.2
  have z2 := bound _ _ _ _ b2.1 b2.2
  have z3 := bound _ _ _ _ b3.1 b3.2
  norm_num [mul_pow] at z0 z1 z2 z3 b1
  have pp : p ≤ 2^11 := by norm_num; omega
  have qq : q ≤ 2^33 := by nlinarith only [z1.2,Nat.pow_le_pow_left pp 2]
  have pqb : p*q ≤ 2^44 := by exact (Nat.mul_le_mul pp qq).trans (by decide)
  have rr : r ≤ 2^98 := by
    have h := Nat.pow_le_pow_left pqb 2
    rw [mul_pow] at h
    nlinarith only [z2.2,h]
  have pqr : p*q*r ≤ 2^142 := (Nat.mul_le_mul pqb rr).trans (by decide)
  have ss : s ≤ 2^293 := by
    calc
      s ≤ 512*(p*q*r)^2 := by nlinarith only [z3.2]
      _ ≤ 512*(2^142)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pqr 2)
      _ ≤ _ := by decide
  exact ⟨b0.1,z0.1,b1.1,by nlinarith only [z1.1],(Nat.mul_le_mul pqr ss).trans (by decide)⟩

end OrdowskiPrefix

open Finset OeisA224
namespace OMA.R_OeisA224_conjecture_R2_H3_R1

private theorem four_factors {n : ℕ} (sf : Squarefree n) (hc : n.primeFactors.card=4) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      p<q ∧ q<r ∧ r<s ∧ n=p*q*r*s := by
  let F := n.primeFactors
  have ne : F.Nonempty := Finset.card_pos.mp (show 0<F.card by change 0<n.primeFactors.card; omega)
  let s := F.max' ne
  have sm : s ∈ F := F.max'_mem ne
  have size : (F.erase s).card=3 := by rw [Finset.card_erase_of_mem sm]; change n.primeFactors.card-1=3; omega
  obtain ⟨p,q,r,pq,qr,E⟩ := OrdowskiPrecedents.sorted_three _ size
  have pm : p ∈ F.erase s := by simp [E]
  have qm : q ∈ F.erase s := by simp [E]
  have rm : r ∈ F.erase s := by simp [E]
  have rs := F.lt_max'_of_mem_erase_max' (H:=ne) rm
  change r<s at rs
  have full : F=insert s {p,q,r} := by rw [←E,Finset.insert_erase sm]
  refine ⟨p,q,r,s,Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase pm),
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase qm),
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase rm),Nat.prime_of_mem_primeFactors sm,
    pq,qr,rs,?_⟩
  have hn := Nat.prod_primeFactors_of_squarefree sf
  change ∏ x ∈ F, x = n at hn
  rw [full] at hn
  simpa [show s≠p by omega,show s≠q by omega,show s≠r by omega,pq.ne,
    show p≠r by omega,qr.ne,mul_comm,mul_left_comm,mul_assoc] using hn.symm

theorem four_count {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (po : 3≤p) (pq : p<q) (qr : q<r) (rs : r<s) :
    16*a (p*q*r*s)=(p+1)*(q+1)*(r+1)*(s+1) := by
  have cop {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (lt : u<v) := (Nat.coprime_primes hu hv).mpr lt.ne
  have cp := cop hp hq pq
  have cr := Nat.coprime_mul_iff_left.mpr ⟨cop hp hr (by omega),cop hq hr qr⟩
  have cs := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
    ⟨cop hp hs (by omega),cop hq hs (by omega)⟩,cop hr hs rs⟩
  rw [OrdowskiPrecedents.count_coprime (mul_pos (mul_pos hp.pos hq.pos) hr.pos) hs.pos cs,
    OrdowskiPrecedents.count_coprime (mul_pos hp.pos hq.pos) hr.pos cr,
    OrdowskiPrecedents.count_coprime hp.pos hq.pos cp]
  have twice (u : ℕ) (hu : u.Prime) (h : u≠2) : 2*a u=u+1 := by
    rw [OMA.R_OeisA224_conjecture_R2.card_squares_prime u hu h]
    have := Nat.odd_iff.mp (hu.odd_of_ne_two h)
    omega
  rw [←twice p hp (by omega),←twice q hq (by omega),←twice r hr (by omega),←twice s hs (by omega)]
  ring

/-- A bounded equation for the four distinct prime factors. -/
def H1 : Prop := ∀ p q r s b k : ℕ, p.Prime → q.Prime → r.Prime → s.Prime →
    3≤p → p<q → q<r → r<s → 1<b → 4<k → k<256 → p*q*r*s≤2^450 →
    16*b=(p+1)*(q+1)*(r+1)*(s+1) → (p*q*r*s)^2≠b*(b-1)*k+1

/-- The original mixed-support condition for at least five distinct prime factors. -/
def H2 : Prop := ∀ n k : ℕ, 5≤n.primeFactors.card → 2≤n → Odd n → ¬ n.Prime →
    ¬ IsPrimePow (a n) → ¬ IsPrimePow (a n-1) → Squarefree n → 4<k → n.Coprime k →
    ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) → n^2≠a n*(a n-1)*k+1

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R2.H3 := by
  intro four many n k hn odd comp ha ha' sf hk cop md eqn
  by_cases large : 5≤n.primeFactors.card
  · exact many n k large hn odd comp ha ha' sf hk cop md eqn
  have test : n^2 ≡ 1 [MOD a n*(a n-1)] := by rw [eqn]; simp [Nat.ModEq]
  have prod := Nat.prod_primeFactors_of_squarefree sf
  by_cases h4 : n.primeFactors.card=4
  · obtain ⟨p,q,r,s,hp,hq,hr,hs,pq,qr,rs,rfl⟩ := four_factors sf h4
    have po : 3≤p := by
      have pd : p∣p*q*r*s := ⟨q*r*s,by ring⟩
      have ne : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat pd
      have := hp.two_le
      omega
    have A := four_count hp hq hr hs po pq qr rs
    have big := OMA.R_OeisA224_conjecture_R2.two_le_a _ hn
    obtain ⟨ku,_,_,_,bound⟩ := OrdowskiPrefix.prefix_bounds po pq qr rs big hk eqn A
    exact four p q r s _ k hp hq hr hs po pq qr rs big hk ku bound A eqn
  by_cases h3 : n.primeFactors.card=3
  · exact OrdowskiPrecedents.squarefree_three odd sf h3 test
  by_cases h2 : n.primeFactors.card=2
  · obtain ⟨p,q,ne,E⟩ := Finset.card_eq_two.mp h2
    have pm : p ∈ n.primeFactors := by simp [E]
    have qm : q ∈ n.primeFactors := by simp [E]
    rw [E] at prod
    have N : n=p*q := by simpa [ne] using prod.symm
    rw [N] at test odd
    exact OrdowskiPrecedents.semiprime_fails (Nat.prime_of_mem_primeFactors pm)
      (Nat.prime_of_mem_primeFactors qm) (Nat.odd_mul.mp odd).1 (Nat.odd_mul.mp odd).2 ne test
  by_cases h1 : n.primeFactors.card=1
  · obtain ⟨p,E⟩ := Finset.card_eq_one.mp h1
    have pm : p ∈ n.primeFactors := by simp [E]
    have pp := Nat.prime_of_mem_primeFactors pm
    rw [E] at prod
    exact comp (by simpa [←prod] using pp)
  have empty := Finset.card_eq_zero.mp (show n.primeFactors.card=0 by omega)
  simp [empty] at prod
  omega

end OMA.R_OeisA224_conjecture_R2_H3_R1

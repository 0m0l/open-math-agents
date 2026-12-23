import OMAStatements.S_mo_462632

/-!
# The quadratic forms in Tito Piezas III's twist-rank question

For primes under consideration, representation by x²+72y² is exactly the
congruence p ≡ 1 mod 24. A short lattice argument constructs the norm
x²+2y² from a square root of −2 modulo p. The rank-two obstruction is
then expressed using the even coordinate of an ordinary sum of squares.

Source: https://mathoverflow.net/questions/462632
-/

namespace OMA.R_mo_462632_R1
open OMA.S_mo_462632

private theorem square_difference_bound {a b s : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (has : a ≤ s) (hbs : b ≤ s) :
    (a - b)^2 ≤ s^2 := by
  have h₁ : 0 ≤ s + (a - b) := by omega
  have h₂ : 0 ≤ s - (a - b) := by omega
  nlinarith [mul_nonneg h₁ h₂]

/-- Two points in a square of side floor(sqrt p)+1 have the same residue.
Their difference has positive norm below 3p, so its norm is p or 2p. -/
private theorem represented_two (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 1) :
    RepresentedBy p 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) hne).2 (Or.inl hp8)
  have ht₂ : t^2 = (-2 : ZMod p) := by simpa [pow_two] using ht.symm
  let s := Nat.sqrt p
  have hsq : s^2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
    intro he
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨s, by simpa [pow_two] using he.symm⟩
  let f (q : Fin (s+1) × Fin (s+1)) : ZMod p :=
    (q.1.val : ZMod p) + t * (q.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s, pow_two] using Nat.lt_succ_sqrt' p
  obtain ⟨a, b, hab, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (a.1.val : ℤ) - b.1.val
  let y : ℤ := (a.2.val : ℤ) - b.2.val
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hab
    apply Prod.ext <;> apply Fin.ext
    · exact_mod_cast sub_eq_zero.mp h.1
    · exact_mod_cast sub_eq_zero.mp h.2
  have bound (i j : Fin (s+1)) :
      ((i.val : ℤ) - j.val)^2 ≤ (s : ℤ)^2 := by
    apply square_difference_bound (by positivity) (by positivity)
    · exact_mod_cast Nat.le_of_lt_succ i.isLt
    · exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hx : ((x : ZMod p) : ZMod p) = -t * (y : ZMod p) := by
    dsimp [x,y]
    push_cast
    dsimp [f] at hsame
    linear_combination hsame
  have hdiv : (p : ℤ) ∣ x^2 + 2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    push_cast
    rw [hx]
    linear_combination (y : ZMod p)^2 * ht₂
  have hpos : 0 < x^2 + 2*y^2 := by
    rcases hxy with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]
  have hsqz : (s : ℤ)^2 < p := by exact_mod_cast hsq
  have hmax : x^2 + 2*y^2 < 3*p := by
    dsimp [x,y]
    linarith [bound a.1 b.1, bound a.2 b.2]
  obtain ⟨k, hk⟩ := hdiv
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hpz.le h]
  have hk3 : k < 3 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hpz.le]
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact ⟨x,y,by norm_num at hk ⊢; linarith⟩
  · have hx2 : (2:ℤ) ∣ x := by
      have hs : (2:ℤ) ∣ x^2 := ⟨p-y^2, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow hs
    obtain ⟨z,hz⟩ := hx2
    rw [hz] at hk
    exact ⟨y,z,by norm_num; nlinarith only [hk]⟩

private theorem cast_one {p m : ℕ} [NeZero m] (h : p % m = 1) :
    (p : ZMod m) = 1 := by
  rw [← ZMod.natCast_mod p m, h]
  simp

theorem represented72_iff {p : ℕ} (hp : p.Prime) (h6 : p % 6 = 1) :
    RepresentedBy p 72 ↔ p % 24 = 1 := by
  constructor
  · rintro ⟨u,v,h⟩
    have hm := congrArg (fun n : ℤ => (n : ZMod 24)) h
    push_cast at hm
    have hzero : (72 : ZMod 24) = 0 := by decide
    rw [hzero, zero_mul, add_zero] at hm
    have hv := congrArg ZMod.val hm
    rw [ZMod.val_natCast] at hv
    have h6' : (p % 24) % 6 = 1 := by
      simpa only [Nat.mod_mod_of_dvd p (by decide : 6 ∣ 24)] using h6
    have squares : ∀ z : ZMod 24, (z^2).val % 6 = 1 → (z^2).val = 1 := by decide
    rw [hv] at h6' ⊢
    exact squares _ h6'
  · intro h24
    obtain ⟨u,v,h⟩ := represented_two p hp (by omega)
    have hm := congrArg (fun n : ℤ => (n : ZMod 24)) h
    push_cast at hm
    rw [cast_one h24] at hm
    have residues : ∀ a b : ZMod 24, 1 = a^2 + 2*b^2 → 4*b = 0 := by decide
    have hdiv : (24 : ℤ) ∣ 4*v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1
      (by push_cast; exact residues u v hm)
    obtain ⟨w,hw⟩ : (6:ℤ) ∣ v := by omega
    refine ⟨u,w,?_⟩
    norm_num at h ⊢
    rw [hw] at h
    nlinarith only [h]

private theorem ordinary_representation {p : ℕ} (hp : p.Prime) (h24 : p % 24 = 1) :
    ∃ u v : ℤ, (p : ℤ) = u^2+v^2 ∧ (4:ℤ) ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hz : (p : ℤ) = (a : ℤ)^2 + (b : ℤ)^2 := by exact_mod_cast h.symm
  have hm := congrArg (fun n : ℤ => (n : ZMod 8)) hz
  push_cast at hm
  rw [cast_one (show p % 8 = 1 by omega)] at hm
  have residues : ∀ i j : ZMod 8, 1 = i^2+j^2 → 2*i = 0 ∨ 2*j = 0 := by decide
  have div4 (v : ℕ) (h0 : 2*(v : ZMod 8) = 0) : (4:ℤ) ∣ (v : ℤ) := by
    have hd : (8:ℤ) ∣ 2*(v:ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1
      (by push_cast; exact h0)
    omega
  rcases residues a b hm with ha | hb
  · exact ⟨b,a,by linarith,div4 a ha⟩
  · exact ⟨a,b,hz,div4 b hb⟩

/-- Compute the parity of the rational Mordell–Weil rank in the admissible family. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 6 = 1 → RepresentedBy p 3 →
  (Even (mordellWeilRank p) ↔ p % 24 = 1)

/-- The rank-two descent obstruction, stated on the even coordinate of an
ordinary sum of squares. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 24 = 1 → RepresentedBy p 3 →
  mordellWeilRank p = 2 → ∀ u v : ℤ, (p : ℤ) = u^2+v^2 → Even v → (3:ℤ) ∣ v

theorem main : H1 → H2 → type_of% @OMA.S_mo_462632.main := by
  intro h1 h2 p hp h6 h3
  have hpar := h1 p hp h6 h3
  refine ⟨hpar.trans (represented72_iff hp h6).symm, ?_⟩
  intro hr
  have h24 := hpar.1 (by rw [hr]; decide)
  obtain ⟨u,v,h,hd⟩ := ordinary_representation hp h24
  have h3v := h2 p hp h24 h3 hr u v h (by obtain ⟨k,hk⟩ := hd; exact ⟨2*k,by omega⟩)
  obtain ⟨w,hw⟩ : (12:ℤ) ∣ v := by omega
  refine ⟨u,w,?_⟩
  norm_num
  rw [hw] at h
  nlinarith only [h]

end OMA.R_mo_462632_R1

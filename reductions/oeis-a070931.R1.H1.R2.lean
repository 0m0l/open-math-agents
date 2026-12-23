import OMAReductions.R_oeis_a070931_R1

/-!
# Primitive slopes for equal cube and square gaps

Credit: @William7743 with Codex. This refines @LeoPeo1310's R1 for
https://oeis.org/A070931. See also @para1lel’s desk note #2328547 and PR #250039
for the earlier parity split and finite check.

For a positive common gap write k = d*u, c = d*x where c is the upper
cube base and u,x are coprime. The square base is d*z. The gap is d²*h,
with 0 < h < 3*x² and d*x³ = u²+h. Eliminating d gives

    x³*z² = u⁵ + h*(u³+x³).

Every prime divisor of u³+x³ sees a square root of -1. Away from u+x
it also sees a nontrivial cube root of unity. The case x = 1 leaves
one quintic after reduction modulo 3. For x = 2 a check modulo 8
forces h = 7. The remaining cases have a short interval for h.
-/

-- uses note #2328547
namespace OMA.R_oeis_a070931_R1_H1_R2
open OMA.S_oeis_a070931

/-- Primitive cube base 1. The other possible gap is impossible modulo 3. -/
def H1 : Prop :=
  ∀ u z : ℕ, 5 ≤ u → Even u →
    (∀ p : ℕ, p.Prime → p ∣ u^3+1 →
      (p = 2 ∨ p % 4 = 1) ∧ (p ∣ u+1 ∨ p % 12 = 1)) →
    z^2 ≠ u^5 + u^3 + 1

/-- Primitive cube base 2. The short gap and odd square residue fix h = 7. -/
def H2 : Prop :=
  ∀ u z : ℕ, 11 ≤ u → u % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ u^3+8 →
      (p = 2 ∨ p % 4 = 1) ∧ (p ∣ u+2 ∨ p % 12 = 1)) →
    8*z^2 ≠ u^5 + 7*(u^3+8)

/-- The scale and gap are determined by the coprime pair (u,x). -/
def H3 : Prop :=
  ∀ u x z : ℕ, 3 ≤ x → x < u → u.Coprime x →
    (∀ p : ℕ, p.Prime → p ∣ u^3+x^3 →
      (p = 2 ∨ p % 4 = 1) ∧ (p ∣ u+x ∨ p % 12 = 1)) →
    let d := u^2 / x^3 + 1
    let h := x^3 - u^2 % x^3
    121 ≤ u*d → h < 3*x^2 →
    (x*d-1)^3 < (u*d)^2 → (d*z-1)^2 < (u*d)^3 →
    x^3*z^2 ≠ u^5 + h*(u^3+x^3)

lemma zero_case {k c y : ℕ} (hk : 0 < k) (hc : c^3 = k^2) (hy : y^2 = k^3) :
    ∃ t : ℕ, k = t^6 := by
  have h : y^6 = (c^2)^6 * k := by
    calc
      y^6 = (y^2)^3 := by ring
      _ = (c^3)^4 * k := by rw [hy, hc]; ring
      _ = _ := by ring
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (n := 6) (by decide)).mp (Dvd.intro k h.symm)
  rw [ht, mul_pow] at h
  have pos : 0 < c := Nat.pos_of_ne_zero (by intro hz; subst c; exact (ne_of_gt (pow_pos hk 2)) (by simpa using hc.symm))
  exact ⟨t, Nat.mul_left_cancel (by positivity : 0 < (c^2)^6) h.symm⟩

lemma residues {u x z d : ℕ} (cop : u.Coprime x)
    (norm : z^2 + u^2 = d*(u^3+x^3)) :
    ∀ p : ℕ, p.Prime → p ∣ u^3+x^3 →
      (p = 2 ∨ p % 4 = 1) ∧ (p ∣ u+x ∨ p % 12 = 1) := by
  intro p hp dvd
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (u : ZMod p) ≠ 0 := by
    intro h
    have du := (ZMod.natCast_eq_zero_iff u p).mp h
    have dx : p ∣ x^3 := (Nat.dvd_add_iff_right (dvd_pow du (by decide : 3 ≠ 0))).mpr dvd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,du,hp.dvd_of_dvd_pow dx⟩) cop
  have eq : (z : ZMod p)^2 + (u : ZMod p)^2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (z^2+u^2) p).mpr
      (norm.symm ▸ dvd_mul_of_dvd_right dvd d)
    push_cast at h
    exact h
  have root : IsSquare (-1 : ZMod p) := by
    refine ⟨(z : ZMod p) / u, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero _ nz)]
    linear_combination -eq
  have mod4 : p = 2 ∨ p % 4 = 1 := by
    have := ZMod.exists_sq_eq_neg_one_iff.mp root
    have := hp.eq_two_or_odd
    omega
  refine ⟨mod4, or_iff_not_imp_left.mpr fun h => ?_⟩
  have cube : (u : ZMod p)^3 + (x : ZMod p)^3 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr dvd
  let a : ZMod p := -(x : ZMod p) / u
  have power : a^3 = 1 := by
    unfold a
    rw [div_pow, div_eq_iff (pow_ne_zero _ nz)]
    linear_combination -cube
  have ne : a ≠ 1 := by
    intro ha
    rw [show a = -(x : ZMod p) / u from rfl, div_eq_iff nz, one_mul] at ha
    apply h
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← ha, neg_add_cancel]
  have ord : orderOf a = 3 := orderOf_eq_prime power ne
  have three := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one
    (show a ≠ 0 by intro e; rw [e] at power; simp at power))
  rw [ord] at three
  have := hp.two_le
  omega

lemma ceiling_gap (k n j : ℕ) (hk : 0 < k) (hn : 0 < n) :
    ∃ a : ℕ, 0 < a ∧ (a-1)^n < k^j ∧
      a^n = k^j + sInf {v : ℕ | ∃ z : ℤ, z^n - (k:ℤ)^j = v} := by
  let S := {v : ℕ | ∃ z : ℤ, z^n - (k:ℤ)^j = v}
  have member (b : ℕ) (h : k^j ≤ b^n) : b^n - k^j ∈ S :=
    ⟨b, by rw [Nat.cast_sub h]; push_cast; rfl⟩
  have nonempty : S.Nonempty :=
    ⟨_, member (k^j) (by simpa using Nat.pow_le_pow_right (pow_pos hk j) hn)⟩
  obtain ⟨z,hz⟩ := (show sInf S ∈ S from Nat.sInf_mem nonempty)
  have h : z^n = ((k^j + sInf S : ℕ) : ℤ) := by push_cast; omega
  have eq : z.natAbs^n = k^j + sInf S := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs h
  have pos : 0 < z.natAbs := by
    have a := pow_pos hk j
    by_contra! q
    rw [Nat.eq_zero_of_le_zero q, zero_pow hn.ne'] at eq
    omega
  refine ⟨_,pos,?_,eq⟩
  by_contra! bad
  have le := Nat.sInf_le (member _ bad)
  have lt : (z.natAbs-1)^n < z.natAbs^n :=
    Nat.pow_lt_pow_left (by omega) hn.ne'
  omega

lemma rule_one (u h z : ℕ) (pos : 0 < h) (small : h < 3)
    (eq : z^2 = u^5 + h*(u^3+1)) : h = 1 := by
  by_contra! ne
  have test : ∀ a b : ZMod 3, b^2 ≠ a^5 + 2*(a^3+1) := by decide
  rw [show h = 2 by omega] at eq
  exact test u z (by simpa using congrArg (Nat.cast : ℕ → ZMod 3) eq)

lemma rule_two (u h d : ℕ) (pos : 0 < h) (small : h < 12)
    (cop : u.Coprime 2) (eq : d*8 = u^2+h) : h = 7 := by
  have odd : u%2 = 1 := by
    by_contra! bad
    have dv : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,dv,dvd_refl _⟩ cop
  have one : u^2%8=1 := by
    rw [Nat.pow_mod]
    have aux : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    rcases aux with h|h|h|h <;> rw [h]
  omega

lemma normalize {d u x y g : ℕ} (hd : 0 < d) (hx : 0 < x) (hg : 0 < g)
    (lo : (x*d-1)^3 < (u*d)^2) (hi : (x*d)^3 = (u*d)^2 + g)
    (sq : y^2 = (u*d)^3 + g) :
    ∃ h z : ℕ, 0 < h ∧ h < 3*x^2 ∧ y = d*z ∧ d*x^3 = u^2+h ∧
      z^2 + u^2 = d*(u^3+x^3) ∧ x^3*z^2 = u^5 + h*(u^3+x^3) := by
  have dz : d^2 ∣ (u*d)^2 := by rw [mul_pow]; exact dvd_mul_left _ _
  have dp (a : ℕ) : d^2 ∣ (a*d)^3 := ⟨a^3*d, by ring⟩
  have dg : d^2 ∣ g := (Nat.dvd_add_iff_right dz).mpr (hi ▸ dp x)
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (n := 2) (by decide)).mp
    (show d^2 ∣ y^2 by rw [sq]; exact dvd_add (dp _) dg)
  obtain ⟨h,hg'⟩ := dg
  have hpos : 0 < h := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, mul_zero] at hg'
    omega
  have de : d*x^3 = u^2+h := by
    apply Nat.mul_left_cancel (pow_pos hd 2)
    rw [hg'] at hi
    linear_combination hi
  have ze : z^2 = d*u^3+h := by
    apply Nat.mul_left_cancel (pow_pos hd 2)
    rw [hz, hg'] at sq
    linear_combination sq
  have short : h < 3*x^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (d^2))
    rw [← hg']
    have upper : (x*d)^3 ≤ (x*d-1)^3 + 3*(x*d)^2 := by
      have pos : 0 < x*d := Nat.mul_pos hx hd
      generalize x*d = b at *
      cases b with
      | zero => omega
      | succ b => rw [Nat.succ_sub_one]; nlinarith
    nlinarith only [lo,hi,upper]
  refine ⟨h,z,hpos,short,hz,de,?_,?_⟩
  · rw [ze, mul_add d, de]; ring
  · rw [ze]; linear_combination u^3 * de

lemma quotient {d u x h : ℕ} (hx : 3 ≤ x) (hh : 0 < h) (hs : h < 3*x^2)
    (de : d*x^3 = u^2+h) :
    d = u^2 / x^3 + 1 ∧ h = x^3 - u^2 % x^3 := by
  have xp : 0 < x^3 := by positivity
  have bound : h < x^3 := hs.trans_le (by nlinarith [Nat.mul_le_mul_right (x^2) hx])
  have upper : u^2 / x^3 < d := (Nat.div_lt_iff_lt_mul xp).mpr (by omega)
  have lower : d-1 ≤ u^2 / x^3 := by
    rw [Nat.le_div_iff_mul_le xp, Nat.sub_mul, one_mul]
    omega
  have q : d = u^2 / x^3 + 1 := by omega
  refine ⟨q, ?_⟩
  rw [q, add_mul, one_mul, mul_comm (u^2 / x^3)] at de
  have := Nat.mod_add_div (u^2) (x^3)
  omega

lemma unit_even {u z : ℕ} (eq : z^2 = u^5 + u^3 + 1) : Even u := by
  have test : ∀ a b : ZMod 4, b^2 = a^5 + a^3 + 1 → a.val % 2 = 0 := by decide
  have h := test u z (by simpa using congrArg (Nat.cast : ℕ → ZMod 4) eq)
  rw [ZMod.val_natCast] at h
  rw [Nat.even_iff]
  omega

lemma smaller {k c : ℕ} (hk : 121 ≤ k) (lo : (c-1)^3 < k^2) : c < k := by
  by_contra! bad
  have h : (k-1)^3 < k^2 :=
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right bad 1) 3).trans_lt lo
  have eq : k-1+1 = k := by omega
  generalize k-1 = a at *
  subst k
  have p : 120 ≤ a := by omega
  nlinarith [Nat.mul_le_mul_right (a^2) p, Nat.mul_le_mul_right a p]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a070931_R1.H1 := by
  intro one two rest k hk hp
  obtain ⟨c,hc,cl,ch⟩ := ceiling_gap k 3 2 hp.1 (by decide)
  obtain ⟨y,_,yl,yh⟩ := ceiling_gap k 2 3 hp.1 (by decide)
  change c^3 = k^2 + minCube k at ch
  change y^2 = k^3 + minSquare k at yh
  rw [← hp.2] at yh
  by_cases hg : minCube k = 0
  · exact zero_case (c := c) (y := y) hp.1 (by rw [ch, hg, add_zero]) (by rw [yh,hg,add_zero])
  exfalso
  have small := smaller hk cl
  obtain ⟨d,u,x,hd,cop,ku,cx⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c hp.1)
  rw [ku] at hk
  rw [cx] at hc
  rw [cx,ku] at small
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hc; omega)
  have xu := lt_of_mul_lt_mul_right small (Nat.zero_le d)
  rw [cx,ku] at cl
  obtain ⟨h,z,pos,hs,yz,de,norm,curve⟩ :=
    normalize (y := y) hd hx (Nat.pos_of_ne_zero hg) cl
      (by rw [← cx,← ku]; exact ch) (by rw [← ku]; exact yh)
  have sieve := residues cop norm
  by_cases x1 : x = 1
  · subst x
    norm_num at hs de sieve curve
    have h1 := rule_one u h z pos hs curve
    subst h
    have hu : 5 ≤ u := by
      by_contra! h
      have b := Nat.pow_le_pow_left (show u ≤ 4 by omega) 2
      have := Nat.mul_le_mul (show u ≤ 4 by omega) (show d ≤ 17 by omega)
      omega
    have eq : z^2 = u^5 + u^3 + 1 := by linear_combination curve
    exact one u z hu (unit_even eq) sieve eq
  by_cases x2 : x = 2
  · subst x
    norm_num at hs de sieve curve
    have h7 := rule_two u h d pos hs cop de
    subst h
    have odd : u%2 = 1 := by
      by_contra! bad
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2,Nat.prime_two,Nat.dvd_of_mod_eq_zero (by omega),dvd_refl _⟩ cop
    have hu : 11 ≤ u := by
      by_contra! h
      have b := Nat.pow_le_pow_left (show u ≤ 9 by omega) 2
      have := Nat.mul_le_mul (show u ≤ 9 by omega) (show d ≤ 11 by omega)
      omega
    exact two u z hu odd sieve curve
  have x3 : 3 ≤ x := by omega
  obtain ⟨qd,qh⟩ := quotient x3 pos hs de
  rw [yz, ku] at yl
  have target := rest u x z x3 xu cop sieve
  dsimp only at target
  rw [← qd, ← qh] at target
  exact target hk hs cl yl curve

end OMA.R_oeis_a070931_R1_H1_R2


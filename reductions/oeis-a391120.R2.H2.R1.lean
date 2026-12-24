import OMAReductions.R_oeis_a391120_R2

/-!
Refine the equal-gap case of A391120 using stable low coefficient blocks.

Short spacings retain only candidates passing a two-digit extension of the
low suffix. Wide spacings require only six pairs of low nonzero digits
and use the third coefficient modulo at most a million.

Credit: @YizhiJiao for the parent reduction and @AllInStride for the earlier
low-block analysis in Left to Solve, note 1018597.
-/

/-! Quadratic coefficients control the low digits of an arbitrarily high block. -/

namespace DigitNineBlocks

open Finset
open OMA.R_oeis_a391120_R2 (lift_mod nine_append)

private theorem mul_low3 (B x y z b a c : ℕ) :
    (x + B*y + B^2*z) * (b + B*a + B^2*c) ≡
      x*b + B*(x*a + y*b) + B^2*(x*c + y*a + z*b) [MOD B^3] := by
  let t := y*c + z*a + B*z*c
  have he : (x + B*y + B^2*z) * (b + B*a + B^2*c) =
      (x*b + B*(x*a + y*b) + B^2*(x*c + y*a + z*b)) + B^3*t := by
    dsimp [t]
    ring
  rw [he]
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (B^3) t)).add_left
      (x*b + B*(x*a + y*b) + B^2*(x*c + y*a + z*b))

private theorem modEq_of_eq {n a b : ℕ} (h : a = b) : a ≡ b [MOD n] := by
  subst a
  rfl

theorem quadratic_power (B b a c k : ℕ) :
    (b + B*a + B^2*c)^k ≡
      b^k + B*(k*a*b^(k-1)) +
        B^2*(k*c*b^(k-1) + k.choose 2*a^2*b^(k-2)) [MOD B^3] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · rw [pow_succ]
      refine (ih.mul_right _).trans ((mul_low3 B _ _ _ b a c).trans (modEq_of_eq ?_))
      have h₁ : k-1+1 = k := by omega
      have h₂ : k-2+1 = k-1 := by omega
      have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
        simpa using Nat.choose_succ_succ k 1
      rw [hchoose, show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega, pow_succ b k]
      calc
        _ = b^k*b + B*(b^k*a + (k*a*b^(k-1))*b) +
            B^2*(b^k*c + (k*a*b^(k-1))*a + (k*c*b^(k-1))*b +
              (k.choose 2*a^2*b^(k-2))*b) := by ring
        _ = _ := by
          rw [mul_assoc (k*a) (b^(k-1)) b, mul_assoc (k*c) (b^(k-1)) b,
            mul_assoc (k.choose 2*a^2) (b^(k-2)) b, ← pow_succ, ← pow_succ, ← pow_succ,
            h₁, h₂]
          ring
    · interval_cases k
      · simp [Nat.ModEq]
      · rw [pow_two (b + B*a + B^2*c)]
        refine (mul_low3 B b a c b a c).trans (modEq_of_eq ?_)
        norm_num [Nat.choose]
        ring

private theorem hit_of_mod {n x q : ℕ} (h : n ≡ x [MOD 10^q])
    (hx : x < 10^q) (hx9 : 9 ∈ Nat.digits 10 x) : 9 ∈ Nat.digits 10 n := by
  simpa only [pow_one] using (lift_mod (k := 1) h (by simpa only [pow_one] using hx)
    (by simpa only [pow_one] using hx9))

theorem hit_short_prefix (a b c r d f k : ℕ)
    (h : 9 ∈ Nat.digits 10
      (((10^(2*d+f)*(r%100) + (c*10^(2*d) + a*10^d + b))^k) % 10^(2*d+f+2))) :
    9 ∈ Nat.digits 10 ((10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b))^k) := by
  have hc : 10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b) ≡
      10^(2*d+f)*(r%100) + (c*10^(2*d) + a*10^d + b) [MOD 10^(2*d+f+2)] := by
    rw [pow_add]
    exact ((Nat.mod_modEq r 100).symm.mul_left' (10^(2*d+f))).add_right _
  exact hit_of_mod ((hc.pow k).trans (Nat.mod_modEq _ _).symm)
    (Nat.mod_lt _ (by positivity)) h

private theorem raw_block_power (a b c r d f k : ℕ) :
    (10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b))^k ≡
      b^k + 10^d*(k*a*b^(k-1)) +
        (10^d)^2*(k*(c+10^f*r)*b^(k-1) + k.choose 2*a^2*b^(k-2)) [MOD (10^d)^3] := by
  rw [pow_add, show (10 : ℕ)^(2*d) = (10^d)^2 by rw [← pow_mul, Nat.mul_comm]]
  convert quadratic_power (10^d) b a (c+10^f*r) k using 1
  ring

private theorem bounds (a b d k : ℕ) (ha : a ≤ 9) (hb : b ≤ 2) (hd : 6 ≤ d) (hk : k ≤ 11) :
    b^k < 10^d ∧ k*a*b^(k-1) < 10^d := by
  have hd' : 10^6 ≤ (10 : ℕ)^d := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hd
  constructor
  · have hb' : b^k ≤ 2^11 :=
      (Nat.pow_le_pow_left hb k).trans (Nat.pow_le_pow_right (by decide) hk)
    exact (hb'.trans_lt (by decide : 2^11 < 10^6)).trans_le hd'
  · have hh : k*a*b^(k-1) ≤ 11*9*2^10 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hk ha)
        ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact (hh.trans_lt (by decide : 11*9*2^10 < 10^6)).trans_le hd'

theorem hit_large_block (a b c r d f k : ℕ) (ha : a ≤ 9) (hb : b ≤ 2)
    (hd : 6 ≤ d) (hk : k ≤ 11)
    (h : 9 ∈ Nat.digits 10 (b^k) ∨ 9 ∈ Nat.digits 10 (k*a*b^(k-1)) ∨
      9 ∈ Nat.digits 10 ((k*(c+10^f*r)*b^(k-1) + k.choose 2*a^2*b^(k-2)) % 10^(min (f+2) 6))) :
    9 ∈ Nat.digits 10 ((10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b))^k) := by
  let B := (10 : ℕ)^d
  let u := min (f+2) 6
  let x := b^k
  let y := k*a*b^(k-1)
  let z := k*(c+10^f*r)*b^(k-1) + k.choose 2*a^2*b^(k-2)
  let Z := z % 10^u
  obtain ⟨hx,hy⟩ := bounds a b d k ha hb hd hk
  have hu : u ≤ d := (min_le_right _ _).trans hd
  have hmodulus : 10^(2*d+u) = B^2 * 10^u := by
    rw [pow_add]
    simp [B, ← pow_mul, Nat.mul_comm 2 d]
  have hdiv : 10^(2*d+u) ∣ B^3 := by
    dsimp only [B]
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hc := (raw_block_power a b c r d f k).of_dvd hdiv
  have hz : x + B*y + B^2*z ≡ x + B*y + B^2*Z [MOD 10^(2*d+u)] := by
    rw [hmodulus]
    exact ((Nat.mod_modEq z (10^u)).symm.mul_left' (B^2)).add_left (x + B*y)
  have hsmall : x + B*y < B^2 := by
    calc
      _ < B*(y+1) := by rw [Nat.mul_succ]; omega
      _ ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hy
  have hres : x + B*y + B^2*Z < 10^(2*d+u) := by
    rw [hmodulus]
    calc
      _ < B^2*(Z+1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mod_lt _ (by positivity))
  apply hit_of_mod (hc.trans hz) hres
  have hB2 : B^2 = (10 : ℕ)^(2*d) := by
    change ((10 : ℕ)^d)^2 = _
    rw [← pow_mul, Nat.mul_comm]
  rw [hB2, nine_append (by rwa [← hB2]), nine_append (d := d) hx]
  simpa [x,y,z,Z,u,or_assoc] using h

theorem terminal_four_or_eight (a b c r d f : ℕ) (hd : 2 ≤ d) (hb : b = 4 ∨ b = 8) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10
      ((10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b))^k) := by
  let n := 10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b)
  have dvd100 (q : ℕ) (hq : 2 ≤ q) : 100 ∣ (10 : ℕ)^q :=
    pow_dvd_pow 10 hq
  have hh : n ≡ b [MOD 100] := by
    have hu : 100 ∣ 10^(2*d+f)*r + (c*10^(2*d) + a*10^d) :=
      dvd_add ((dvd100 _ (by omega)).mul_right r)
        (dvd_add ((dvd100 _ (by omega)).mul_left c) ((dvd100 _ hd).mul_left a))
    have hm := (Nat.modEq_zero_iff_dvd.mpr hu).add_right b
    simpa [n, add_assoc] using hm
  rcases hb with rfl | rfl
  · exact ⟨6, by decide, hit_of_mod (q := 2)
      ((hh.pow 6).trans (by decide : 4^6 ≡ 96 [MOD 100])) (by decide) (by decide)⟩
  · exact ⟨4, by decide, hit_of_mod (q := 2)
      ((hh.pow 4).trans (by decide : 8^4 ≡ 96 [MOD 100])) (by decide) (by decide)⟩

theorem initial_nine (a b c r d f : ℕ) (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9)
    (hd : 0 < d) (hf : 0 < f) (hn : a = 9 ∨ c = 9) :
    9 ∈ Nat.digits 10 (10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b)) := by
  have hd' : 10 ≤ (10 : ℕ)^d := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hd
  have hf' : 10 ≤ (10 : ℕ)^f := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hf
  have ha' := ha.trans_lt (lt_of_lt_of_le (by decide : 9 < 10) hd')
  have hb' := hb.trans_lt (lt_of_lt_of_le (by decide : 9 < 10) hd')
  have hc' := hc.trans_lt (lt_of_lt_of_le (by decide : 9 < 10) hf')
  have he : 10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b) =
      b + 10^d*(a + 10^d*(c + 10^f*r)) := by
    rw [pow_add, show (10 : ℕ)^(2*d) = (10^d)^2 by rw [← pow_mul, Nat.mul_comm]]
    ring
  rw [he, nine_append hb', nine_append ha', nine_append hc']
  rcases hn with rfl | rfl
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inl (by decide)))

theorem second_coefficient_mod (a b c r f k : ℕ) :
    (k*(c+10^f*r)*b^(k-1) + k.choose 2*a^2*b^(k-2)) % 10^(min (f+2) 6) =
      (k*(c+10^f*(r%100))*b^(k-1) + k.choose 2*a^2*b^(k-2)) % 10^(min (f+2) 6) := by
  have hdiv : 10^(min (f+2) 6) ∣ (10 : ℕ)^f * 100 := by
    rw [← show (10 : ℕ)^(f+2) = 10^f * 100 by rw [pow_add]; rfl]
    exact pow_dvd_pow _ (min_le_left _ _)
  have hcongr := ((Nat.mod_modEq r 100).symm.mul_left' (10^f)).of_dvd hdiv
  exact (((hcongr.add_left c).mul_left k).mul_right (b^(k-1))).add_right _

end DigitNineBlocks

/-! Tests for short spacings and a stable three-block test for wide spacings. -/

namespace OMA.R_oeis_a391120_R2_H2_R1

open Finset
open DigitNineBlocks

/-- Only candidates that pass the low-digit test through two digits of the upper block remain. -/
def H1 : Prop := ∀ a b c r d f : ℕ,
  a ∈ Icc 1 8 → b ∈ ([1, 2, 4, 8] : List ℕ) → c ∈ Icc 1 8 →
  ¬ 10 ∣ r → 0 < d → d < 6 → (d = 1 ∨ b = 1 ∨ b = 2) → 0 < f →
  2*d+f < (if d ≤ 2 then 9 else 3*d+4) →
  (∀ k ∈ Icc 1 11, 9 ∉ Nat.digits 10
    (((10^(2*d+f)*(r%100) + (c*10^(2*d) + a*10^d + b))^k) % 10^(2*d+f+2))) →
  ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 ((10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b))^k)

/-- At wide spacings the two lowest coefficients fit in their own blocks.
Only six pairs of low nonzero digits can survive the first two blocks. -/
def H2 : Prop := ∀ a b c r d f : ℕ,
  ((b = 1 ∧ a ∈ ([2, 4, 5, 6, 8] : List ℕ)) ∨ (b = 2 ∧ a = 7)) →
  c ∈ Icc 1 8 → ¬ 10 ∣ r → 6 ≤ d → 0 < f → f < d+4 →
  (∀ k ∈ Icc 1 11, 9 ∉ Nat.digits 10
    ((k*(c+10^f*(r%100))*b^(k-1) + k.choose 2*a^2*b^(k-2)) % 10^(min (f+2) 6))) →
  ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 ((10^(2*d+f)*r + (c*10^(2*d) + a*10^d + b))^k)

private theorem checked_units_one :
    ∀ a : Fin 10, 0 < (a : ℕ) → (a : ℕ) ∉ ([2,4,5,6,8] : List ℕ) →
      ∃ k : Fin 11, 9 ∈ Nat.digits 10 ((k.val+1)*(a : ℕ)) := by
  decide +kernel

private theorem checked_units_two :
    ∀ a : Fin 10, 0 < (a : ℕ) → (a : ℕ) ≠ 7 →
      ∃ k : Fin 11, 9 ∈ Nat.digits 10 ((k.val+1)*(a : ℕ)*2^k.val) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a391120_R2.H2 := by
  intro small large a b c r d f ha hb hc hr hd hf hgap
  obtain ⟨ha1,ha9⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hc1,hc9⟩ := Finset.mem_Icc.mp hc
  by_contra! h
  have hb_cases : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 := by simpa using hb
  have hb9 : b ≤ 9 := by rcases hb_cases with rfl | rfl | rfl | rfl <;> decide
  have ha8 : a ∈ Icc 1 8 := by
    refine mem_Icc.mpr ⟨ha1, ?_⟩
    by_contra! ha'
    exact h 1 (by decide) (by
      simpa only [pow_one] using initial_nine a b c r d f ha9 hb9 hc9 hd hf (Or.inl (by omega)))
  have hc8 : c ∈ Icc 1 8 := by
    refine mem_Icc.mpr ⟨hc1, ?_⟩
    by_contra! hc'
    exact h 1 (by decide) (by
      simpa only [pow_one] using initial_nine a b c r d f ha9 hb9 hc9 hd hf (Or.inr (by omega)))
  have hUnits : d = 1 ∨ b = 1 ∨ b = 2 := by
    by_contra! hu
    have hh : b = 4 ∨ b = 8 := by
      rcases hb_cases with h1 | h2 | h4 | h8
      · exact (hu.2.1 h1).elim
      · exact (hu.2.2 h2).elim
      · exact Or.inl h4
      · exact Or.inr h8
    obtain ⟨k,hk,h9⟩ := terminal_four_or_eight a b c r d f (by omega) hh
    exact h k hk h9
  by_cases hsmall : d < 6
  · have hlo : ∀ k ∈ Icc 1 11, 9 ∉ Nat.digits 10
        (((10^(2*d+f)*(r%100) + (c*10^(2*d) + a*10^d + b))^k) % 10^(2*d+f+2)) := by
      intro k hk h9
      exact h k (mem_Icc.mp hk).2 (hit_short_prefix a b c r d f k h9)
    obtain ⟨k,hk,h9⟩ := small a b c r d f ha8 hb hc8 hr hd hsmall hUnits hf hgap hlo
    exact h k hk h9
  · have hWide : 6 ≤ d := by omega
    have hb12 : b = 1 ∨ b = 2 := hUnits.resolve_left (by omega)
    have hb2 : b ≤ 2 := by rcases hb12 with rfl | rfl <;> decide
    have hPair : (b = 1 ∧ a ∈ ([2,4,5,6,8] : List ℕ)) ∨ (b = 2 ∧ a = 7) := by
      rcases hb12 with rfl | rfl
      · left
        refine ⟨rfl, ?_⟩
        by_contra ha'
        obtain ⟨k,h9⟩ := checked_units_one ⟨a,by omega⟩ ha1 ha'
        exact h (k.val+1) k.isLt (hit_large_block a 1 c r d f (k.val+1)
          ha9 (by decide) hWide k.isLt (Or.inr (Or.inl (by simpa using h9))))
      · right
        refine ⟨rfl, ?_⟩
        by_contra ha'
        obtain ⟨k,h9⟩ := checked_units_two ⟨a,by omega⟩ ha1 ha'
        exact h (k.val+1) k.isLt (hit_large_block a 2 c r d f (k.val+1)
          ha9 (by decide) hWide k.isLt
            (Or.inr (Or.inl (by simpa only [Nat.add_sub_cancel] using h9))))
    have hNo : ∀ k ∈ Icc 1 11, 9 ∉ Nat.digits 10
        ((k*(c+10^f*(r%100))*b^(k-1) + k.choose 2*a^2*b^(k-2)) % 10^(min (f+2) 6)) := by
      intro k hk h9
      have hk11 := (mem_Icc.mp hk).2
      rw [← second_coefficient_mod] at h9
      exact h k hk11 (hit_large_block a b c r d f k ha9 hb2 hWide hk11 (Or.inr (Or.inr h9)))
    have hf' : f < d+4 := by
      have hnd : ¬ d ≤ 2 := by omega
      rw [if_neg hnd] at hgap
      omega
    obtain ⟨k,hk,h9⟩ := large a b c r d f hPair hc8 hr hWide hf hf' hNo
    exact h k hk h9

end OMA.R_oeis_a391120_R2_H2_R1

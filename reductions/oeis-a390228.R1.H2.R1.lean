import OMAReductions.R_oeis_a390228_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Reduction oeis-a390228.R1.H2.R1 of step oeis-a390228.R1.H2
-- Credit: @DanielP-clario

/-! Universal capacity bounds for transformed coefficients x(x-1).
The involution x ↦ 1-x gives a folded canonical residue key.
Combine keys using coprime factors or quotient lifting. If an odd
square divides the modulus, its fixed-point fibre collapses modulo that
square, improving the lifting bound. Even minimal moduli with exactly
one factor of 2 are impossible by the CRT and universal evenness. -/

namespace OMA.R_oeis_a390228_R1_H2_R1
open Nat

private def t (c : ℕ → ℕ) (k : ℕ) : ℕ := c k * (c k - 1)
private def Disc (c : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ ∀ i j : ℕ, i < j → j < n → t c i % m ≠ t c j % m

private theorem even_t (c : ℕ → ℕ) (k : ℕ) : 2 ∣ t c k := by
  unfold t
  rcases Nat.mod_two_eq_zero_or_one (c k) with h | h
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (c k - 1)%2 = 0)) _

private theorem no_twice_odd (c : ℕ → ℕ) (n m : ℕ)
    (h : IsLeast {d : ℕ | Disc c n d} m) : m % 4 ≠ 2 := by
  intro hm
  let d := m/2
  have hd : 0 < d := by dsimp [d]; omega
  have hmd : m = 2*d := by dsimp [d]; omega
  have hodd : d%2 = 1 := by dsimp [d]; omega
  have hc : Nat.Coprime 2 d := by
    rw [Nat.coprime_comm, Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hodd
  have hh : Disc c n d := by
    refine ⟨hd, ?_⟩
    intro i j hij hj he
    have h2 : t c i ≡ t c j [MOD 2] := by
      exact (Nat.modEq_zero_iff_dvd.mpr (even_t c i)).trans
        (Nat.modEq_zero_iff_dvd.mpr (even_t c j)).symm
    have he' : t c i ≡ t c j [MOD 2*d] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h2,he⟩
    rw [← hmd] at he'
    exact h.1.2 i j hij hj he'
  have := h.2 hh
  dsimp [d] at this
  omega

private def foldKey {m : ℕ} (a : ZMod m) : ℕ := min a.val (1-a).val

private theorem foldKey_sum {m : ℕ} [NeZero m] (hm : 1 < m) (a : ZMod m) :
    a.val + (1-a).val ≤ m+1 := by
  have hv : a.val < m := ZMod.val_lt _
  have hw : (1-a).val < m := ZMod.val_lt _
  have he : ((a.val + (1-a).val : ℕ) : ZMod m) = (1 : ℕ) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  rw [Nat.mod_eq_of_lt hm] at hh
  by_cases hlt : a.val + (1-a).val < m
  · rw [Nat.mod_eq_of_lt hlt] at hh
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ a.val+(1-a).val),
        Nat.mod_eq_of_lt (by omega : a.val+(1-a).val-m<m)] at hh
    omega

private theorem foldKey_ne_one {m : ℕ} [NeZero m] (_hm : 1 < m) (a : ZMod m) :
    foldKey a ≠ 1 := by
  intro h
  unfold foldKey at h
  rw [min_def] at h
  split at h
  · rename_i hle
    have ha : a = 1 := by
      rw [← ZMod.natCast_zmod_val a, h, Nat.cast_one]
    rw [h, show (1-a).val = 0 by simp [ha]] at hle
    omega
  · rename_i hlt
    have ha : 1-a = 1 := by
      rw [← ZMod.natCast_zmod_val (1-a), h, Nat.cast_one]
    have hz : a = 0 := by linear_combination -ha
    simp [hz] at hlt

private theorem foldKey_lt {m : ℕ} [NeZero m] (hm : 1 < m) (a : ZMod m) :
    foldKey a - 1 < (m+1)/2 := by
  have hs := foldKey_sum hm a
  have hx : foldKey a ≤ a.val := min_le_left _ _
  have hy : foldKey a ≤ (1-a).val := min_le_right _ _
  omega

private theorem foldKey_eq {m : ℕ} [NeZero m] (hm : 1 < m) {a b : ZMod m}
    (h : foldKey a - 1 = foldKey b - 1) : a*(a-1) = b*(b-1) := by
  have ha := foldKey_ne_one hm a
  have hb := foldKey_ne_one hm b
  have h' : foldKey a = foldKey b := by omega
  unfold foldKey at h'
  rw [min_def, min_def] at h'
  split at h' <;> split at h'
  all_goals
    have hc := congrArg (fun x : ℕ => (x : ZMod m)) h'
    simp only [ZMod.natCast_zmod_val] at hc
    first | (rw [hc]; ring) | (rw [← hc]; ring) | linear_combination (a+b-1)*hc | linear_combination -(a+b-1)*hc

private theorem cast_t (c : ℕ → ℕ) (k m : ℕ) :
    (t c k : ZMod m) = (c k : ZMod m)*((c k : ZMod m)-1) := by
  by_cases h : c k = 0
  · simp [t,h]
  · unfold t
    push_cast [Nat.cast_sub (by omega : 1 ≤ c k)]
    rfl

private theorem disc_lower_bound (c : ℕ → ℕ) (n m : ℕ)
    (hm : 1 < m) (h : Disc c n m) : 2*n ≤ m+1 := by
  let : NeZero m := ⟨by omega⟩
  let key : Fin n → Fin ((m+1)/2) := fun i =>
    ⟨foldKey (c i.val : ZMod m)-1, foldKey_lt hm _⟩
  have hi : Function.Injective key := by
    intro i j he
    have hh : foldKey (c i.val : ZMod m)-1 = foldKey (c j.val : ZMod m)-1 :=
      congrArg Fin.val he
    have hc := foldKey_eq hm hh
    rw [← cast_t c i.val m, ← cast_t c j.val m] at hc
    have hd := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact h.2 i.val j.val hlt j.isLt hd
    · exact h.2 j.val i.val hgt i.isLt hd.symm
  have hc := Fintype.card_le_of_injective key hi
  simp only [Fintype.card_fin] at hc
  omega

private theorem disc_crt_bound (c : ℕ → ℕ) (n a b : ℕ) (ha : 1 < a) (hb : 1 < b)
    (hab : Nat.Coprime a b) (h : Disc c n (a*b)) :
    n ≤ ((a+1)/2)*((b+1)/2) := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  let key : Fin n → Fin ((a+1)/2) × Fin ((b+1)/2) := fun i =>
    (⟨foldKey (c i.val : ZMod a)-1, foldKey_lt ha _⟩,
     ⟨foldKey (c i.val : ZMod b)-1, foldKey_lt hb _⟩)
  have hi : Function.Injective key := by
    intro i j he
    have hka : foldKey (c i.val : ZMod a)-1 = foldKey (c j.val : ZMod a)-1 :=
      congrArg (fun x => x.1.val) he
    have hkb : foldKey (c i.val : ZMod b)-1 = foldKey (c j.val : ZMod b)-1 :=
      congrArg (fun x => x.2.val) he
    have hca := foldKey_eq ha hka
    have hcb := foldKey_eq hb hkb
    rw [← cast_t c i.val a, ← cast_t c j.val a] at hca
    rw [← cast_t c i.val b, ← cast_t c j.val b] at hcb
    have hda := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hca
    have hdb := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcb
    have hd := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hda,hdb⟩
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact h.2 i.val j.val hlt j.isLt hd
    · exact h.2 j.val i.val hgt i.isLt hd.symm
  have hc := Fintype.card_le_of_injective key hi
  simpa only [Fintype.card_prod, Fintype.card_fin] using hc

private theorem disc_lift_bound (c : ℕ → ℕ) (n a b : ℕ) (ha : 1 < a) (hb : 0 < b)
    (h : Disc c n (a*b)) : n ≤ ((a+1)/2)*b := by
  let : NeZero a := ⟨by omega⟩
  have hab : 0 < a*b := Nat.mul_pos (by omega) hb
  have hdiv (k : ℕ) : (t c k % (a*b))/a < b := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mpr
    simpa only [Nat.mul_comm b a] using Nat.mod_lt (t c k) hab
  let key : Fin n → Fin ((a+1)/2) × Fin b := fun i =>
    (⟨foldKey (c i.val : ZMod a)-1, foldKey_lt ha _⟩,
     ⟨(t c i.val % (a*b))/a,hdiv _⟩)
  have hi : Function.Injective key := by
    intro i j he
    have hka : foldKey (c i.val : ZMod a)-1 = foldKey (c j.val : ZMod a)-1 :=
      congrArg (fun x => x.1.val) he
    have hkb : (t c i.val % (a*b))/a = (t c j.val % (a*b))/a :=
      congrArg (fun x => x.2.val) he
    have hca := foldKey_eq ha hka
    rw [← cast_t c i.val a, ← cast_t c j.val a] at hca
    have hda := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hca
    have hm : (t c i.val % (a*b)) % a = (t c j.val % (a*b)) % a := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right a b), Nat.mod_mod_of_dvd _ (dvd_mul_right a b),hda]
    have hd : t c i.val % (a*b) = t c j.val % (a*b) := by
      calc
        _ = (t c i.val % (a*b))%a + a*((t c i.val % (a*b))/a) := (Nat.mod_add_div _ _).symm
        _ = (t c j.val % (a*b))%a + a*((t c j.val % (a*b))/a) := by rw [hm,hkb]
        _ = _ := Nat.mod_add_div _ _
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact h.2 i.val j.val hlt j.isLt hd
    · exact h.2 j.val i.val hgt i.isLt hd.symm
  have hc := Fintype.card_le_of_injective key hi
  simpa only [Fintype.card_prod, Fintype.card_fin] using hc



private theorem fixed_collision (c : ℕ → ℕ) {i j p : ℕ} (hp : 1 < p) (ho : p%2 = 1)
    (hi : c i % p = (p+1)/2) (hj : c j % p = (p+1)/2) :
    t c i ≡ t c j [MOD p*p] := by
  let r := (p+1)/2
  let x := c i / p
  let y := c j / p
  have hr : 2*r = p+1 := by dsimp [r]; omega
  have hci : c i = r+p*x := by simpa [r,x,hi] using (Nat.mod_add_div (c i) p).symm
  have hcj : c j = r+p*y := by simpa [r,y,hj] using (Nat.mod_add_div (c j) p).symm
  have hci0 : 1 ≤ c i := by rw [hci]; omega
  have hcj0 : 1 ≤ c j := by rw [hcj]; omega
  have hciZ : (c i : ℤ) = (r : ℤ)+(p : ℤ)*(x : ℤ) := by exact_mod_cast hci
  have hcjZ : (c j : ℤ) = (r : ℤ)+(p : ℤ)*(y : ℤ) := by exact_mod_cast hcj
  have hrZ0 : 2*(r : ℤ) = (p : ℤ)+1 := by exact_mod_cast hr
  have hrZ : 2*(r : ℤ)-1=(p : ℤ) := by omega
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨((y:ℤ)-(x:ℤ))*(1+(y:ℤ)+(x:ℤ)), ?_⟩
  unfold t
  push_cast [Nat.cast_sub hci0, Nat.cast_sub hcj0]
  rw [hciZ,hcjZ]
  calc
    _ = (p : ℤ)*((y:ℤ)-(x:ℤ))*(2*(r:ℤ)-1+(p:ℤ)*((y:ℤ)+(x:ℤ))) := by ring
    _ = _ := by rw [hrZ]; ring

private theorem nonfixed_key_lt {p : ℕ} [NeZero p] (hp : 1 < p) (ho : p%2 = 1)
    (x : ℕ) (hx : x%p ≠ (p+1)/2) :
    foldKey (x : ZMod p)-1 < (p-1)/2 := by
  have hs := foldKey_sum hp (x : ZMod p)
  have h₁ : foldKey (x : ZMod p) ≤ (x : ZMod p).val := min_le_left _ _
  have h₂ : foldKey (x : ZMod p) ≤ (1-(x : ZMod p)).val := min_le_right _ _
  rw [ZMod.val_natCast] at hs h₁
  omega

private theorem square_factor_bound (c : ℕ → ℕ) (n p b : ℕ) (hp : 1 < p) (ho : p%2 = 1)
    (_hb : 0 < b) (h : Disc c n (p*p*b)) :
    n ≤ ((p-1)/2)*(p*b) + b := by
  let : NeZero p := ⟨by omega⟩
  let m := p*p*b
  have hm : 0 < m := h.1
  have hdiv1 (k : ℕ) : (t c k % m)/p < p*b := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr
    simpa [m, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mod_lt (t c k) hm
  have hdiv2 (k : ℕ) : (t c k % m)/(p*p) < b := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega : 0<p) (by omega : 0<p))).mpr
    simpa [m, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mod_lt (t c k) hm
  let key : Fin n → (Fin ((p-1)/2) × Fin (p*b)) ⊕ Fin b := fun i =>
    if he : c i.val % p = (p+1)/2 then
      Sum.inr ⟨(t c i.val % m)/(p*p), hdiv2 _⟩
    else
      Sum.inl (⟨foldKey (c i.val : ZMod p)-1,nonfixed_key_lt hp ho _ he⟩,
               ⟨(t c i.val % m)/p, hdiv1 _⟩)
  have recover (a : ℕ) {i j : ℕ} (ha : a ∣ m)
      (hmod : t c i ≡ t c j [MOD a])
      (hq : (t c i % m)/a = (t c j % m)/a) :
      t c i % m = t c j % m := by
    have hr : (t c i % m)%a = (t c j % m)%a := by
      rwa [Nat.mod_mod_of_dvd _ ha, Nat.mod_mod_of_dvd _ ha]
    calc
      _ = (t c i % m)%a + a*((t c i % m)/a) := (Nat.mod_add_div _ _).symm
      _ = (t c j % m)%a + a*((t c j % m)/a) := by rw [hr,hq]
      _ = _ := Nat.mod_add_div _ _
  have hi : Function.Injective key := by
    intro i j he
    have hd : t c i.val % m = t c j.val % m := by
      dsimp [key] at he
      split at he <;> split at he
      next h₁ h₂ =>
        have hq := congrArg Fin.val (Sum.inr.inj he)
        exact recover (p*p) (dvd_mul_right _ _) (fixed_collision c hp ho h₁ h₂) hq
      next => cases he
      next => cases he
      next h₁ h₂ =>
        have he' := Sum.inl.inj he
        have hq := congrArg (fun x => x.2.val) he'
        have hk := congrArg (fun x => x.1.val) he'
        have ha := foldKey_eq hp hk
        rw [← cast_t c i.val p, ← cast_t c j.val p] at ha
        have hm' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp ha
        exact recover p (by dsimp [m]; rw [Nat.mul_assoc]; exact dvd_mul_right _ _) hm' hq
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact h.2 i.val j.val hlt j.isLt hd
    · exact h.2 j.val i.val hgt i.isLt hd.symm
  have hc := Fintype.card_le_of_injective key hi
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hc


open OMA.S_oeis_a390228

/-- Exclude remaining even minimal discriminators, with all capacity bounds. -/
def H1 : Prop := ∀ n m : ℕ, 4 < n → 4 ∣ m → 2*n ≤ m →
  (∀ a b : ℕ, 1 < a → 0 < b → a*b = m → n ≤ ((a+1)/2)*b) →
  (∀ a b : ℕ, 1 < a → 1 < b → a.Coprime b → a*b = m →
      n ≤ ((a+1)/2)*((b+1)/2)) →
  (∀ p b : ℕ, 1 < p → p%2 = 1 → 0 < b → p*p*b = m →
      n ≤ ((p-1)/2)*(p*b)+b) →
  ¬ IsLeast {d : ℕ | Discriminates n d} m

/-- Exclude odd prime powers of exponent at least two, with the fixed-fibre bound. -/
def H2 : Prop := ∀ n p e : ℕ, 4 < n → p.Prime → 2 < p →
  n ≤ ((p-1)/2)*(p*p^e)+p^e →
  ¬ IsLeast {d : ℕ | Discriminates n d} (p^(2+e))

/-- Exclude odd minimal discriminators with at least two distinct prime factors. -/
def H3 : Prop := ∀ n m : ℕ, 4 < n → Odd m → 1 < m → ¬ IsPrimePow m →
  2*n ≤ m+1 →
  (∀ a b : ℕ, 1 < a → 0 < b → a*b = m → n ≤ ((a+1)/2)*b) →
  (∀ a b : ℕ, 1 < a → 1 < b → a.Coprime b → a*b = m →
      n ≤ ((a+1)/2)*((b+1)/2)) →
  (∀ p b : ℕ, 1 < p → p%2 = 1 → 0 < b → p*p*b = m →
      n ≤ ((p-1)/2)*(p*b)+b) →
  ¬ IsLeast {d : ℕ | Discriminates n d} m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a390228_R1.H2 := by
  intro h₁ h₂ h₃ n hn m h
  have hm : 1 < m := by
    have hp : 0 < m := h.1.1
    by_contra! hh
    have hm1 : m = 1 := by omega
    exact h.1.2 0 1 (by decide) (by omega) (by rw [hm1, Nat.mod_one, Nat.mod_one])
  have hd : Disc jCoeff n m := h.1
  have hl : IsLeast {d : ℕ | Disc jCoeff n d} m := h
  have hcap := disc_lower_bound jCoeff n m hm hd
  have hpar := no_twice_odd jCoeff n m hl
  have hLift (a b : ℕ) (ha : 1 < a) (hb : 0 < b) (he : a*b = m) :
      n ≤ ((a+1)/2)*b := disc_lift_bound jCoeff n a b ha hb (he ▸ hd)
  have hCRT (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b) (he : a*b = m) :
      n ≤ ((a+1)/2)*((b+1)/2) :=
    disc_crt_bound jCoeff n a b ha hb hc (he ▸ hd)
  have hSq (p b : ℕ) (hp : 1 < p) (ho : p%2=1) (hb : 0 < b) (he : p*p*b = m) :
      n ≤ ((p-1)/2)*(p*b)+b :=
    square_factor_bound jCoeff n p b hp ho hb (he ▸ hd)
  by_cases hp : m.Prime
  · exact hp
  · exfalso
    by_cases h4 : 4 ∣ m
    · have h4m := Nat.mod_eq_zero_of_dvd h4
      exact h₁ n m hn h4 (by omega) hLift hCRT hSq h
    · have ho : Odd m := by
        have h4m : m%4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        exact Nat.odd_iff.mpr (by omega)
      by_cases hpow : IsPrimePow m
      · obtain ⟨p,e,hp',he,hm'⟩ := (isPrimePow_nat_iff m).mp hpow
        have he2 : 2 ≤ e := by
          by_contra! hh
          have he1 : e = 1 := by omega
          rw [he1,pow_one] at hm'
          exact hp (hm' ▸ hp')
        have hp2 : 2 < p := by
          by_contra! hn2
          have hpEq : p = 2 := by have := hp'.two_le; omega
          have hpdm : p ∣ m := by rw [← hm']; exact dvd_pow_self p (by omega)
          rw [hpEq] at hpdm
          have := Nat.mod_eq_zero_of_dvd hpdm
          have := Nat.odd_iff.mp ho
          omega
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he2
        have hprod : p*p*p^k = m := by simpa [pow_add,pow_two] using hm'
        have hk := hSq p (p^k) (by omega) (Nat.odd_iff.mp (hp'.odd_of_ne_two (by omega)))
          (Nat.pow_pos (by omega)) hprod
        exact h₂ n p k hn hp' hp2 hk (hm' ▸ h)
      · exact h₃ n m hn ho hm hpow hcap hLift hCRT hSq h

end OMA.R_oeis_a390228_R1_H2_R1


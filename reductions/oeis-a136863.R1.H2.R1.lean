import OMAReductions.R_oeis_a136863_R1

/-! The reduced square splits after its first nonzero block. Checking
the next two decimal columns, with carries, restricts the terminal
pair of digits of the tail in both spacing regimes. -/
namespace OMA.R_oeis_a136863_R1_H2_R1
open OMA.S_oeis_a136863
open OMA.R_oeis_a136863_R1 (read_high last_ok div_one_ok)

private theorem aboveBlock (t d v : ℕ) (hd : 2≤d) (hdt : d≤t)
    (h : UsesDigits (2*(7+10^d*v)+10^t*(7+10^d*v)^2)) :
    UsesDigits (2*v+10^(t-d)*(7+10^d*v)^2) := by
  have ep : 10^t = 10^d * 10^(t-d) := by
    rw [← pow_add, show d+(t-d)=t by omega]
  apply read_high d h (lo:=14)
  · rw [ep]
    ring
  · have h100 := Nat.pow_le_pow_right (by decide : 0<10) hd
    omega

private theorem longWindow {d v : ℕ} (hd : 2≤d) :
    (7+10^d*v)^2 ≡ 49 [MOD 100] := by
  have hp : 100 ∣ 10^d := Nat.pow_dvd_pow 10 hd
  have hz : 10^d*v ≡ 0 [MOD 100] :=
    Nat.modEq_zero_iff_dvd.mpr (hp.trans (Nat.dvd_mul_right _ _))
  simpa using ((Nat.ModEq.refl 7).add hz).pow 2

private theorem aligned {d v : ℕ} (hd : 2≤d) (hv : UsesDigits v)
    (h : v%10=1 ∨ v%10=4)
    (safe : UsesDigits (2*(7+10^d*v)+10^d*(7+10^d*v)^2)) :
    v%100=11 ∨ v%100=14 := by
  have upper := aboveBlock d d v hd le_rfl safe
  simp only [Nat.sub_self, pow_zero, one_mul] at upper
  have hm := ((Nat.ModEq.refl (2*v)).add (longWindow (d:=d) (v:=v) hd))
  change (2*v+(7+10^d*v)^2)%100=(2*v+49)%100 at hm
  have vi := last_ok (div_one_ok hv)
  have wi := last_ok (div_one_ok upper)
  omega

private theorem gapped {t d v : ℕ} (hd : 2≤d) (gap : d<t) (hv : UsesDigits v)
    (h : v%10=7)
    (safe : UsesDigits (2*(7+10^d*v)+10^t*(7+10^d*v)^2)) :
    (t=d+1 ∧ (v%100=7 ∨ v%100=77)) ∨ (d+2≤t ∧ v%100=7) := by
  have upper := aboveBlock t d v hd (by omega) safe
  have vi := last_ok (div_one_ok hv)
  have wi := last_ok (div_one_ok upper)
  by_cases adjacent : t=d+1
  · have ep : t-d=1 := by omega
    have hm := (Nat.ModEq.refl (2*v)).add ((longWindow (d:=d) (v:=v) hd).mul_left 10)
    change (2*v+10*(7+10^d*v)^2)%100=(2*v+490)%100 at hm
    rw [ep,pow_one] at wi
    omega
  · have dv : 100 ∣ 10^(t-d) := Nat.pow_dvd_pow 10 (by omega : 2≤t-d)
    have hz : 10^(t-d)*(7+10^d*v)^2 ≡ 0 [MOD 100] :=
      Nat.modEq_zero_iff_dvd.mpr (dv.trans (Nat.dvd_mul_right _ _))
    have hm := (Nat.ModEq.refl (2*v)).add hz
    change (2*v+10^(t-d)*(7+10^d*v)^2)%100=(2*v+0)%100 at hm
    omega

def H1 : Prop := ∀ d v : ℕ, 2≤d → 10≤v → UsesDigits v →
  (v%100=11 ∨ v%100=14) →
  let u := 7+10^d*v
  10^d≤2*u → ¬UsesDigits (2*u+10^d*u^2)

def H2 : Prop := ∀ t d v : ℕ, 2≤d → 10≤v → UsesDigits v →
  ((t=d+1 ∧ (v%100=7 ∨ v%100=77)) ∨ (d+2≤t ∧ v%100=7)) →
  let u := 7+10^d*v
  10^t≤2*u → ¬UsesDigits (2*u+10^t*u^2)

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1.H2 := by
  intro h₁ h₂ t d v _ hd large _ hv spacing
  dsimp only
  intro carry safe
  rcases spacing with ⟨rfl, tail⟩ | ⟨gap, tail⟩
  · exact h₁ d v hd large hv (aligned hd hv tail safe) carry safe
  · exact h₂ t d v hd large hv (gapped hd gap hv tail safe) carry safe

end OMA.R_oeis_a136863_R1_H2_R1

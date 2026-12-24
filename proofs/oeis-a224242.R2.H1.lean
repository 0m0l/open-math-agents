import OMAReductions.R_oeis_a224242_R2
import Mathlib

private theorem signedRoot (B x r z : ℤ) (hs : ∃ s : ℕ, B = 2^s)
    (hb : 64 ≤ B) (eq : x^2 = 1 + 2*B*r + B^2*z) :
    ∃ a : ℤ, B ∣ r^2 - a^2 ∧ (x = B*a+1 ∨ -x = B*a+1) := by
  obtain ⟨s,h⟩ := hs
  have hs2 : 2 ≤ s := by
    by_contra! hle
    interval_cases s <;> norm_num at h <;> omega
  obtain ⟨D,hD⟩ : ∃ D : ℤ, B = 4*D := by
    refine ⟨2^(s-2),?_⟩
    rw [h,show (4:ℤ)=2^2 by norm_num,← pow_add,show 2+(s-2)=s by omega]
  have ho : x%2 = 1 := by
    by_contra hn
    obtain ⟨a,ha⟩ : ∃ a : ℤ, x = 2*a := ⟨x/2,by omega⟩
    rw [ha,hD] at eq
    ring_nf at eq
    omega
  obtain ⟨w,t,hw,ht⟩ : ∃ w t : ℤ, (x=w ∨ -x=w) ∧ w=4*t+1 := by
    by_cases h4 : x%4 = 1
    · exact ⟨x,x/4,Or.inl rfl,by omega⟩
    · exact ⟨-x,(-x)/4,Or.inr rfl,by omega⟩
  have he : w^2 = 1 + 2*B*r + B^2*z := by rcases hw with e|e <;> rw [← e] <;> nlinarith
  have cp : IsCoprime B (2*t+1) := by
    rw [h]
    exact (show IsCoprime (2:ℤ) (2*t+1) from ⟨-t,1,by ring⟩).pow_left
  have div : B ∣ (w-1)*(2*t+1) := by
    refine ⟨r+2*D*z,?_⟩
    rw [ht,hD] at he ⊢
    linarith
  obtain ⟨a,ha⟩ := cp.dvd_of_dvd_mul_right div
  have wa : w = B*a+1 := by omega
  have ea : 2*a = 2*r + B*(z-a^2) := by
    apply mul_left_cancel₀ (by omega : B ≠ 0)
    rw [wa] at he
    linarith
  have ea' : a = r+2*D*(z-a^2) := by rw [hD] at ea; linarith
  refine ⟨a,⟨-(z-a^2)*(r+D*(z-a^2)),?_⟩,by rwa [← wa]⟩
  linear_combination -(a+r+2*D*(z-a^2))*ea' + (z-a^2)*(r+D*(z-a^2))*hD

theorem OMA.solution : OMA.R_oeis_a224242_R2.H1 := by
  rintro B q x ⟨s,hs⟩ hb hq hc
  have hm : 1 < B^2 := by nlinarith
  obtain ⟨r,z,hr,he⟩ : ∃ r z : ℤ, r^2=(q:ℤ)^2 ∧
      (x:ℤ)^2 = 1 + 2*B*r + (B:ℤ)^2*z := by
    rcases hc with h|h
    · obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (show x^2 ≡ 2*B*q+1 [MOD B^2] from h)
      push_cast at hk
      exact ⟨q,-k,rfl,by linarith⟩
    · have h' : x^2+2*B*q ≡ 1 [MOD B^2] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hm]; exact h
      obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp h'
      push_cast at hk
      exact ⟨-(q:ℤ),-k,by ring,by linarith⟩
  obtain ⟨a,hd,ha⟩ := signedRoot B x r z ⟨s,by exact_mod_cast hs⟩ (by omega) he
  rw [hr] at hd
  have eq : a.natAbs^2 ≡ q^2 [MOD B] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    simpa [sq_abs] using hd
  have evenB : 2 ∣ B := by
    rw [hs]
    apply dvd_pow (dvd_refl _)
    intro e
    rw [e,pow_zero] at hs
    omega
  have ho : a.natAbs % 2 = 1 := by
    have hh := eq.of_dvd evenB
    rw [Nat.ModEq,pow_two,pow_two,Nat.mul_mod,Nat.mul_mod q q,hq] at hh
    by_contra hn
    rw [show a.natAbs%2=0 by omega] at hh
    norm_num at hh
  refine ⟨a.natAbs,ho,eq,?_⟩
  have ht : (B*a.natAbs:ℕ) = ((B:ℤ)*a).natAbs := by rw [Int.natAbs_mul]; rfl
  omega

import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2
import Mathlib.RingTheory.Radical.NatInt

/-
A primitive triple supported on seven shifts

Use the sextic identity discussed by @iLvoznyi, @FelixDou and @0thomas
in the Left to Solve work on Erdős 137. Here x = t+1. Division by the
gcd costs a factor at most 34560. The constant 432 costs at most 6
in the radical. Only arithmetic is used in this construction.
-/

open Filter UniqueFactorizationMonoid

namespace E137SevenShifts

def Primitive (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a+b = c

lemma rad_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    radical a ≤ radical b :=
  Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical h hb.ne')

lemma rad_mul (a b : ℕ) : radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd

lemma rad_pow (a i : ℕ) : radical (a^i) ≤ radical a :=
  Nat.le_of_dvd (Nat.radical_pos _) radical_pow_dvd

lemma primitive_of_add {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (he : A+B=C)
    {g : ℕ} (hg : g = Nat.gcd A B) :
    ∃ a b c : ℕ, Primitive a b c ∧ A = g*a ∧ B = g*b ∧ C = g*c ∧
      radical (a*b*c) ≤ radical (A*B*C) := by
  subst g
  have hg := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right A B
  have ha' : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at ha; omega)
  have hb' : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hb; omega)
  have hc : C = Nat.gcd A B * (a+b) := by rw [mul_add,← ha,← hb,he]
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hda : A / Nat.gcd A B = a := by
    exact (congrArg (fun u => u / Nat.gcd A B) ha).trans (Nat.mul_div_cancel_left _ hg)
  have hdb : B / Nat.gcd A B = b := by
    exact (congrArg (fun u => u / Nat.gcd A B) hb).trans (Nat.mul_div_cancel_left _ hg)
  rw [hda,hdb] at hcop
  refine ⟨a,b,a+b,⟨ha',hb',by omega,hcop,rfl⟩,ha,hb,hc,?_⟩
  have hC : 0 < C := by omega
  apply rad_mono _ (by positivity)
  exact mul_dvd_mul (mul_dvd_mul (ha.symm ▸ dvd_mul_left _ _) (hb.symm ▸ dvd_mul_left _ _))
    (hc.symm ▸ dvd_mul_left _ _)

def A (x : ℕ) := x * (x+4)^3 * (x+9)^2
def B (x : ℕ) := 432 * (x+5)
def C (x : ℕ) := (x+10) * (x+6)^3 * (x+1)^2
def G (x : ℕ) := Nat.gcd (A x) (B x)

lemma sum_eq (x : ℕ) : A x + B x = C x := by
  unfold A B C
  ring

lemma gcd_bound (x : ℕ) : G x ∣ 34560 := by
  have hA : G x ∣ A x := Nat.gcd_dvd_left _ _
  have hB : G x ∣ B x := Nat.gcd_dvd_right _ _
  let Q := 1040*x + 800*x^2 + 220*x^3 + 25*x^4 + x^5
  have he : 34560 + B x * Q = 432*A x + B x * 16 := by
    unfold A B Q
    ring
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hB Q)).mpr
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_left hB _)

def shifts (x : ℕ) : Finset ℕ := {x,x+4,x+9,x+5,x+10,x+6,x+1}

lemma window (t : ℕ) : shifts (t+1) ⊆ Finset.Ioc t (t+11) := by
  intro y hy
  simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at hy
  rw [Finset.mem_Ioc]
  omega

lemma size (x : ℕ) : (shifts x).card = 7 := by
  unfold shifts
  repeat rw [Finset.card_insert_of_notMem (by simp)]
  rfl

lemma rad_bound (x : ℕ) :
    radical (A x * B x * C x) ≤ 6 * ∏ y ∈ shifts x, radical y := by
  have ha : radical (A x) ≤ radical x * radical (x+4) * radical (x+9) :=
    (rad_mul _ _).trans (Nat.mul_le_mul
      ((rad_mul _ _).trans (Nat.mul_le_mul_left _ (rad_pow _ _))) (rad_pow _ _))
  have h6 : radical (432 : ℕ) ≤ 6 := by
    have hv : (432 : ℕ) ∣ 6^4 := by decide
    exact (rad_mono hv (by decide)).trans
      ((rad_pow _ _).trans (Nat.radical_le_self_iff.mpr (by decide)))
  have hb : radical (B x) ≤ 6 * radical (x+5) :=
    (rad_mul _ _).trans (Nat.mul_le_mul_right _ h6)
  have hc : radical (C x) ≤ radical (x+10) * radical (x+6) * radical (x+1) :=
    (rad_mul _ _).trans (Nat.mul_le_mul
      ((rad_mul _ _).trans (Nat.mul_le_mul_left _ (rad_pow _ _))) (rad_pow _ _))
  refine (rad_mul _ _).trans ((Nat.mul_le_mul ((rad_mul _ _).trans
    (Nat.mul_le_mul ha hb)) hc).trans ?_)
  unfold shifts
  repeat rw [Finset.prod_insert (by simp)]
  rw [Finset.prod_singleton]
  exact le_of_eq (by ring)

lemma c_lower (x : ℕ) : x^6 ≤ C x := by
  calc
    _ = x * x^3 * x^2 := by ring
    _ ≤ C x := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)

lemma height {x b c : ℕ} (hx : 34560 * 864^5 ≤ x)
    (hbx : b ≤ B x) (hxc : x^6 ≤ 34560 * c) :
    b^5 ≤ c ∧ x ≤ c := by
  have hb : b ≤ 864*x := by unfold B at hbx; omega
  have h : (864*x)^5 ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 34560)
    calc
      _ = 34560 * 864^5 * x^5 := by rw [mul_pow, mul_assoc]
      _ ≤ x * x^5 := Nat.mul_le_mul_right _ hx
      _ = x^6 := (pow_succ' x 5).symm
      _ ≤ _ := hxc
  exact ⟨(Nat.pow_le_pow_left hb _).trans h,
    (show x ≤ 864*x by omega).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans h)⟩

end E137SevenShifts

open E137SevenShifts

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H2
  filter_upwards [eventually_ge_atTop (34560 * 864^5 : ℕ)] with t ht
  let x := t + 1
  have hx : 34560 * 864^5 ≤ x := ht.trans (Nat.le_succ _)
  have hA : 0 < A x := by unfold A x; positivity
  have hB : 0 < B x := by unfold B; positivity
  obtain ⟨a,b,c,⟨ha,hb,_,hab,hs⟩,_,hgb,hgc,hr⟩ :=
    primitive_of_add hA hB (sum_eq x) (show G x = _ from rfl)
  have hg := Nat.le_of_dvd (by decide : 0 < 34560) (gcd_bound x)
  have hxc : x^6 ≤ 34560*c :=
    (c_lower x).trans (hgc.le.trans (Nat.mul_le_mul_right _ hg))
  have hbx : b ≤ B x := Nat.le_of_dvd hB (hgb.symm ▸ dvd_mul_left _ _)
  obtain ⟨hsmall,hc⟩ := height hx hbx hxc
  refine ⟨shifts x,window t,size x,b,a,c,hb,ha,hab.symm,(add_comm ..).trans hs,
    hsmall,(Nat.le_succ t).trans hc,(Nat.pow_le_pow_left (Nat.le_succ t) _).trans hxc,?_⟩
  rw [mul_comm b a]
  exact hr.trans (rad_bound x)

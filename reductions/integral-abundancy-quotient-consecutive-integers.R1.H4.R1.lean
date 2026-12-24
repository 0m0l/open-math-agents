import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1

-- Credit: @a458312

/-!
For a nonintegral reduced right abundancy s/d, the product of the
indices is at least 81/7, except at (r,s,d)=(7,7,5). In the exceptional
case v+1 must be an odd square divisible by 25.
-/

namespace OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1
open ArithmeticFunction Finset
open scoped sigma

/-- An extremal divisor-sum estimate. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 81*n ≤ 7*σ 1 n → 7*10^297 < n ∧ 116 ≤ n.primeFactors.card

/-- Exclusion of right index 7/5 in a finite range by forced divisors. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 318478853712049995294903882476492708253856206070307751809528680 →
    ¬ 2 ∣ n → ¬ 3 ∣ n → 5*σ 1 n ≠ 7*n

/-- Remaining index 7/5 case, with v one below the square of a multiple of 5. -/
def H3 : Prop :=
  ∀ v x : ℕ, 318478853712049995294903882476492708253856206070307751809528680 ≤ v →
    24 ∣ v → v+1 = 25*x^2 → σ 1 v = 7*v → σ 1 (v+1) ≠ 35*x^2

/-- Remaining large multipliers. -/
def H4 : Prop :=
  ∀ v r s d m : ℕ, 8*10^148 ≤ v → 8 ≤ r → 4 ≤ v.primeFactors.card →
    116 ≤ (v*(v+1)).primeFactors.card → 81*d ≤ 7*r*s →
    σ 1 v = r*v → (3 ∣ v+1 → 3 ∣ r) → (4 ∣ v+1 → 4 ∣ r) →
    (Odd v → 3 ∣ r ∨ 4 ∣ r) → 2 ≤ d → 2 ≤ m → v+1 = d*m →
    s.Coprime d → s ∣ r → σ 1 d < s → σ 1 (v+1) ≠ s*m

open OMA.R_integral_abundancy_quotient_consecutive_integers_R1 (strict_sigma pair_divisors)

lemma limited {r s d : ℕ} (hr : 4 ≤ r) (hd : 2 ≤ d) (cap : σ 1 d < s)
    (cd : s.Coprime d) (sd : s ∣ r) (f : 3 ∣ d → 3 ∣ r)
    (g : 2 ∣ d → 3 ∣ r ∨ 4 ∣ r) :
    (r = 7 ∧ s = 7 ∧ d = 5) ∨ (8 ≤ r ∧ 81*d ≤ 7*r*s) := by
  have up : s ≤ r := Nat.le_of_dvd (by omega) sd
  have d2 : d+2 ≤ s := by have := strict_sigma (n := d) hd; omega
  by_cases small : r ≤ 8
  · have table : ∀ i j k : Fin 9, 4 ≤ i.val → 2 ≤ k.val → k.val+2 ≤ j.val →
        σ 1 k.val < j.val → j.val.Coprime k.val → j.val ∣ i.val →
        (3 ∣ k.val → 3 ∣ i.val) → (2 ∣ k.val → 3 ∣ i.val ∨ 4 ∣ i.val) →
        (i.val = 7 ∧ j.val = 7 ∧ k.val = 5) ∨ (8 ≤ i.val ∧ 81*k.val ≤ 7*i.val*j.val) := by
      decide +kernel
    exact table ⟨r,by omega⟩ ⟨s,by omega⟩ ⟨d,by omega⟩ hr hd d2 cap cd sd f g
  refine .inr ⟨by omega,?_⟩
  rcases le_total d 7 with h|h
  · have := Nat.mul_le_mul (by omega : 7*9 ≤ 7*r) d2
    omega
  · have := Nat.mul_le_mul (Nat.mul_le_mul_left 7 (d2.trans up)) d2
    nlinarith only [this,h]

lemma square {n : ℕ} (hn : ¬2 ∣ n) (odd : ¬2 ∣ σ 1 n) : IsSquare n := by
  by_contra hs
  apply odd
  apply pair_divisors (by omega)
  intro a b e
  have h : ¬2 ∣ a := fun h => hn (e ▸ dvd_mul_of_dvd_left h b)
  have f : ¬2 ∣ b := fun h => hn (e ▸ dvd_mul_of_dvd_right h a)
  exact ⟨by omega, fun h => hs ⟨a,by rw [h] at e ⊢; exact e.symm⟩⟩

lemma square_mod {v x : ℕ} (he : v+1 = x*x) (odd : ¬2 ∣ v+1)
    (three : ¬3 ∣ v+1) : 24 ∣ v := by
  have t : ∀ i : Fin 24, ¬ 2 ∣ i.val*i.val%24 → ¬ 3 ∣ i.val*i.val%24 →
      i.val*i.val%24 = 1 := by decide +kernel
  have h := t ⟨x%24,by omega⟩
  change (¬2 ∣ x%24*(x%24)%24) → (¬3 ∣ x%24*(x%24)%24) → x%24*(x%24)%24 = 1 at h
  rw [← Nat.mul_mod,← he] at h
  omega

lemma handle7 (finite : H2) (huge : H3) {v m : ℕ} (left : σ 1 v = 7*v)
    (f : 3 ∣ v+1 → 3 ∣ 7) (alt : Odd v → 3 ∣ 7 ∨ 4 ∣ 7)
    (hm : v+1 = 5*m) (right : σ 1 (v+1) = 7*m) : False := by
  have ho : ¬2 ∣ v+1 := by
    intro h
    have := alt (by rw [Nat.odd_iff];omega)
    omega
  have ht : ¬3 ∣ v+1 := fun h => (by decide : ¬3 ∣ 7) (f h)
  have lower : 318478853712049995294903882476492708253856206070307751809528680 ≤ v := by
    by_contra! h
    apply finite _ (by omega) (by omega) ho ht
    rw [right,hm]
    ring
  obtain ⟨x,hx⟩ := square ho (by rw [right];omega)
  have di := square_mod hx ho ht
  have h5 : 5 ∣ x*x := by rw [← hx,hm]; exact dvd_mul_right _ _
  obtain ⟨u,eu⟩ := Or.elim ((by decide : Nat.Prime 5).dvd_mul.mp h5) id id
  rw [eu] at hx
  have hv : v+1 = 25*u^2 := by rw [hx];ring
  have he : m = 5*u^2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 5)
    rw [← hm,hv];ring
  apply huge v u lower di hv left
  rw [right,he]
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_integral_abundancy_quotient_consecutive_integers_R1.H4 := by
  intro weight finite huge rest v r s d m hv hr count left div3 div4 alt hd h2 hm cd sd cap right
  have f : 3 ∣ d → 3 ∣ r := fun h => div3 (by rw [hm];exact dvd_mul_of_dvd_left h m)
  have g : 2 ∣ d → 3 ∣ r ∨ 4 ∣ r := by
    intro h
    have h1 : 2 ∣ v+1 := by rw [hm];exact dvd_mul_of_dvd_left h m
    exact alt (by rw [Nat.odd_iff]; omega)
  rcases limited hr hd cap cd sd f g with ⟨rfl,rfl,rfl⟩|⟨ge,bound⟩
  · exact handle7 finite huge left div3 alt hm right
  have cop : v.Coprime (v+1) := Nat.coprime_self_add_right.mpr (by simp)
  have he : 81*(v*(v+1)) ≤ 7*σ 1 (v*(v+1)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,left,right,hm]
    convert Nat.mul_le_mul_right (v*m) bound using 1 <;> ring
  obtain ⟨lo,many⟩ := weight _ (by nlinarith) he
  have big : 8*10^148 ≤ v := by
    by_contra! h
    have := Nat.mul_le_mul h.le (show v+1 ≤ 8*10^148 by omega)
    have z : (8*10^148)*(8*10^148) ≤ (7*10^297 : ℕ) := by decide +kernel
    exact lo.not_ge (this.trans z)
  exact rest v r s d m big ge count many bound left div3 div4 alt hd h2 hm cd sd cap right

end OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1

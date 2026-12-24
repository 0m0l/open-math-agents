import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1

-- Credit: @a458312

/-!
For consecutive multiperfect numbers, sigma(v(v+1)) is exactly rs v(v+1).
The threshold is nine, except for r=4 and s=2. The exceptional case is
controlled by a bound for odd perfect numbers coprime to three and by the
residue of even perfect numbers. This also imposes restrictions on the
two remaining, unbounded families.
-/

namespace OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H3_R1
open ArithmeticFunction Finset
open scoped sigma

/-- A size threshold and a prime support bound for abundancy at least nine. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 9*n ≤ σ 1 n →
    2640613187108172385060527075832127439576877188692288659543713302176447365 < n ∧
    35 ≤ n.primeFactors.card

/-- The small even exceptions, and the range for an odd perfect number prime to three. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → σ 1 n = 2*n →
    n = 6 ∨ n = 28 ∨ 8 ∣ n ∨
    (Odd n ∧ (3 ∣ n ∨ 1624996365259988015417170889385825904 < n))

/-- The right neighbor is perfect. For an even neighbor, eight must
divide the left multiplier. -/
def H3 : Prop :=
  ∀ v r : ℕ, 1624996365259988015417170889385825904 ≤ v →
    4 ≤ r → 2 ∣ r → 4 ≤ v.primeFactors.card →
    (3 ∣ v+1 → 3 ∣ r) → (2 ∣ v+1 → 8 ∣ r) →
    (r = 4 → Odd (v+1) ∧ 3 ∣ v) →
    (6 ≤ r → 35 ≤ (v*(v+1)).primeFactors.card) →
    σ 1 v = r*v → σ 1 (v+1) ≠ 2*(v+1)

/-- Both multipliers at least three. In particular if the right number and
its multiplier are both odd, the right number must be a square. -/
def H4 : Prop :=
  ∀ v r s : ℕ, 1624996365259988015417170889385825904 ≤ v →
    3 ≤ s → s ∣ r → 4 ≤ v.primeFactors.card →
    35 ≤ (v*(v+1)).primeFactors.card →
    (3 ∣ v+1 → 3 ∣ r) → (4 ∣ v+1 → 4 ∣ r) → (8 ∣ v+1 → 8 ∣ r) →
    (3 ∣ v+2 → 3 ∣ s) → (4 ∣ v+2 → 4 ∣ s) → (8 ∣ v+2 → 8 ∣ s) →
    (¬3 ∣ r → 3 ∣ v) → (Odd v → 3 ∣ r ∨ 4 ∣ r) →
    (Odd v → Odd r → IsSquare v) → (Odd (v+1) → Odd s → IsSquare (v+1)) →
    σ 1 v = r*v → σ 1 (v+1) ≠ s*(v+1)

open OMA.R_integral_abundancy_quotient_consecutive_integers_R1 (pair_divisors three four)

lemma mod8 {n : ℕ} (hn : 0 < n) (h : 8 ∣ n+1) : 8 ∣ σ 1 n := by
  apply pair_divisors hn
  intro a b eq
  have e : (a%8)*(b%8)%8 = 7 := by rw [← Nat.mul_mod, eq]; omega
  have test : ∀ x y : Fin 8, x.val*y.val%8 = 7 → (x.val+y.val)%8 = 0 ∧ x.val ≠ y.val := by decide
  have w := test ⟨a%8, by omega⟩ ⟨b%8, by omega⟩ e
  change (a%8+b%8)%8 = 0 ∧ a%8 ≠ b%8 at w
  rw [← Nat.add_mod] at w
  omega

lemma lift {n q r : ℕ} (eq : σ 1 n = r*n) (h : q ∣ n+1) (t : q ∣ σ 1 n) : q ∣ r := by
  have cp : (n+1).Coprime n := Nat.coprime_self_add_left.mpr (by simp)
  exact (cp.of_dvd_left h).dvd_of_dvd_mul_right (eq ▸ t)

lemma square {n r : ℕ} (eq : σ 1 n = r*n) (hn : Odd n) (hr : Odd r) : IsSquare n := by
  by_contra hs
  rw [Nat.odd_iff] at hn hr
  have d : 2 ∣ σ 1 n := by
    apply pair_divisors (by omega)
    intro a b he
    have u : a%2*(b%2)%2 = 1 := by rw [← Nat.mul_mod,he,hn]
    have v : ∀ x y : Fin 2, x.val*y.val%2 = 1 → (x.val+y.val)%2 = 0 := by decide
    have w := v ⟨a%2,by omega⟩ ⟨b%2,by omega⟩ u
    change (a%2+b%2)%2 = 0 at w
    rw [← Nat.add_mod] at w
    exact ⟨by omega, fun h => hs ⟨a,by rw [h] at he ⊢; exact he.symm⟩⟩
  rw [eq,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,hn,hr] at d
  contradiction

lemma threshold (cap : H1) {v r s : ℕ} (hv : 2 ≤ v)
    (left : σ 1 v = r*v) (right : σ 1 (v+1) = s*(v+1)) (h : 9 ≤ r*s) :
    1624996365259988015417170889385825904 ≤ v ∧
    35 ≤ (v*(v+1)).primeFactors.card := by
  have cop : v.Coprime (v+1) := Nat.coprime_self_add_right.mpr (by simp)
  have he : 9*(v*(v+1)) ≤ σ 1 (v*(v+1)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,left,right]
    convert Nat.mul_le_mul_right (v*(v+1)) h using 1
    ring
  obtain ⟨lo,count⟩ := cap _ (by nlinarith) he
  refine ⟨?_,count⟩
  by_contra! h
  have := Nat.mul_le_mul (by omega : v ≤ 1624996365259988015417170889385825903)
    (by omega : v+1 ≤ 1624996365259988015417170889385825904)
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_integral_abundancy_quotient_consecutive_integers_R1.H3 := by
  intro cap perfect one two v r s hv hr count left div3 div4 alt hs dv right
  have d8 : 8 ∣ v+1 → 8 ∣ r := fun h => lift left h (mod8 (by omega) h)
  have e3 : 3 ∣ v+2 → 3 ∣ s := fun h => lift right h (three (by omega) h)
  have e4 : 4 ∣ v+2 → 4 ∣ s := fun h => lift right h (four (by omega) h)
  have e8 : 8 ∣ v+2 → 8 ∣ s := fun h => lift right h (mod8 (by omega) h)
  have missing : ¬3 ∣ r → 3 ∣ v := by
    intro h
    have u : ¬3 ∣ v+1 := fun d => h (div3 d)
    have w : ¬3 ∣ v+2 := fun d => h ((e3 d).trans dv)
    omega
  by_cases small : s = 2
  · subst s
    have r4 : 4 ≤ r := by omega
    have even : 2 ∣ v+1 → 8 ∣ r := by
      intro h
      rcases perfect _ (by omega) right with h6|h28|h8|⟨odd,_⟩
      · have : v = 5 := by omega
        subst v
        exact (by decide +kernel : ¬ 4 ≤ (5:ℕ).primeFactors.card) count |>.elim
      · have : v = 27 := by omega
        subst v
        exact (by decide +kernel : ¬ 4 ≤ (27:ℕ).primeFactors.card) count |>.elim
      · exact d8 h8
      · rw [Nat.odd_iff] at odd
        omega
    have corner : r = 4 → Odd (v+1) ∧ 3 ∣ v := by
      intro h
      have := missing (by omega)
      rw [Nat.odd_iff]
      omega
    have many : 6 ≤ r → 1624996365259988015417170889385825904 ≤ v ∧
        35 ≤ (v*(v+1)).primeFactors.card := fun h => threshold cap hv left right (by omega)
    have big : 1624996365259988015417170889385825904 ≤ v := by
      by_cases h : 6 ≤ r
      · exact (many h).1
      have e : r = 4 := by omega
      obtain ⟨od,str⟩ := corner e
      rw [Nat.odd_iff] at od
      rcases perfect _ (by omega) right with h6|h28|h8|⟨_,h3|hi⟩ <;> omega
    exact one v r big r4 dv count div3 even corner (fun h => (many h).2) left right
  have rs := Nat.le_of_dvd (by omega : 0 < r) dv
  have s3 : 3 ≤ s := by omega
  obtain ⟨big,many⟩ := threshold cap hv left right (Nat.mul_le_mul (s3.trans rs) s3)
  exact two v r s big s3 dv count many div3 div4 d8 e3 e4 e8 missing alt
    (square left) (square right) left right

end OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H3_R1

import OMAStatements.S_oeis_a074483

/-!
Two families of rows reach a fixed ray after one or two modular wraps.
For the other rows, on an even denominator 2u the two residues q+1 and
q+u+1 agree modulo u. The upper one lands on a fixed ray immediately.
The lower one has error exactly one relative to the quotient-q ray.
The half-hit criterion was observed in desk notes 1086638 and 1087158.
-/
namespace OMA.R_oeis_a074483_R2

open OMA.S_oeis_a074483

private theorem step (n k : ℕ) (hk : 0 < k) :
    b n (k+1) = b n k + b n k % (k+n) := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem digit (v t q : ℕ) (lo : q*t ≤ v) (hi : v < q*t+t) :
    v % t = v-q*t := by
  have e : v = q*t+(v-q*t) := by omega
  calc
    v % t = (q*t+(v-q*t)) % t := congrArg (fun w : ℕ => w % t) e
    _ = v-q*t := by simp [Nat.add_mod, Nat.mod_eq_of_lt (show v-q*t < t by omega)]

private theorem ray_steps (n k q : ℕ) (hk : 0 < k) (hq : q < k+n)
    (hv : b n k = q*(k+n+1)) :
    ∀ i ≥ k, b n (i+1) = b n i + q := by
  have ray (d : ℕ) : b n (k+d) = q*(k+d+n+1) := by
    induction d with
    | zero => simpa using hv
    | succ d ih =>
      rw [← Nat.add_assoc, step n (k+d) (by omega), ih]
      have eqn : q*(k+d+n+1) = q*(k+d+n)+q := by ring
      rw [eqn]
      have rem : (q*(k+d+n)+q) % (k+d+n) = q := by
        simp [Nat.add_mod, Nat.mod_eq_of_lt (show q < k+d+n by omega)]
      rw [rem]
      ring
  intro i hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  have next := ray (d+1)
  rw [← Nat.add_assoc] at next
  rw [next, ray d]
  ring

private theorem ray_tail (n k q : ℕ) (hk : 0 < k) (hq : q < k+n)
    (hv : b n k = q*(k+n+1)) :
    ∃ x N : ℕ, ∀ i ≥ N, b n (i+1) = b n i + x :=
  ⟨q,k,ray_steps n k q hk hq hv⟩

private theorem doubling_prefix (n h : ℕ) (hsmall : 2^h < n+h+1) :
    b n (h+2) = 2^(h+1) := by
  induction h with
  | zero =>
    have h1 : b n 1 = 1 := rfl
    have hs : 1 < 1+n := by simpa [Nat.add_comm] using hsmall
    rw [step n 1 (by decide), h1, Nat.mod_eq_of_lt hs] <;> decide
  | succ h ih =>
    have hpos : 0 < 2^h := by positivity
    have hs : 2^h < n+h+1 := by rw [pow_succ] at hsmall; omega
    have hmod : 2^(h+1) < h+2+n := by omega
    rw [step n (h+2) (by omega), ih hs, Nat.mod_eq_of_lt hmod, pow_succ (2:ℕ) (h+1)] <;> omega

/-- The first modular wrap lands on the slope-two ray. -/
theorem slope_two (n h : ℕ) (hh : 3 ≤ h) (he : 3*(h+2+n)+4 = 2*2^(h+1)) :
    b n (h+3) = 2*(h+3+n+1) := by
  have hp : 8 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have he' := he
  rw [pow_succ] at he'
  have hv := doubling_prefix n h (by omega)
  have rem := digit (2^(h+1)) (h+2+n) 1 (by simp; omega) (by simp; omega)
  rw [step n (h+2) (by omega), hv, rem]
  simp only [one_mul]
  omega

/-- The second modular wrap lands on the slope-three ray. -/
theorem slope_three (n h : ℕ) (hh : 5 ≤ h) (he : 7*(h+2+n)+11 = 4*2^(h+1)) :
    b n (h+4) = 3*(h+4+n+1) := by
  have hp : 32 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have he' := he
  rw [pow_succ] at he'
  have hv := doubling_prefix n h (by omega)
  have rem := digit (2^(h+1)) (h+2+n) 1 (by simp; omega) (by simp; omega)
  have v1 : b n (h+3) = 2^(h+1) + (2^(h+1) - (h+2+n)) := by
    rw [step n (h+2) (by omega), hv, rem, one_mul]
  have rem' := digit (b n (h+3)) (h+3+n) 2 (by rw [v1]; omega) (by rw [v1]; omega)
  rw [step n (h+3) (by omega), rem', v1]
  omega

/-- Every lower bound is exceeded by a row of eventual increment two. -/
theorem arbitrarily_large_slope_two (B : ℕ) :
    ∃ n ≥ B, ∃ N : ℕ, ∀ i ≥ N, b n (i+1) = b n i + 2 := by
  have witnesses (bound : ℕ) : ∃ n ≥ bound, ∃ h : ℕ,
      3 ≤ h ∧ 3*(h+2+n)+4 = 2*2^(h+1) := by
    induction bound with
    | zero => exact ⟨14, by decide, 4, by decide, by decide⟩
    | succ bound ih =>
      obtain ⟨n,hn,h,hh,he⟩ := ih
      refine ⟨4*n+3*h+8, by omega, h+2, by omega, ?_⟩
      rw [show h+2+1 = (h+1)+2 by omega, pow_add]
      norm_num only [Nat.reducePow]
      omega
  obtain ⟨n,hn,h,hh,he⟩ := witnesses B
  exact ⟨n,hn,h+3,ray_steps n (h+3) 2 (by omega) (by omega) (slope_two n h hh he)⟩

/-- Every lower bound is exceeded by a row of eventual increment three. -/
theorem arbitrarily_large_slope_three (B : ℕ) :
    ∃ n ≥ B, ∃ N : ℕ, ∀ i ≥ N, b n (i+1) = b n i + 3 := by
  have witnesses (bound : ℕ) : ∃ n ≥ bound, ∃ h : ℕ,
      5 ≤ h ∧ 7*(h+2+n)+11 = 4*2^(h+1) := by
    induction bound with
    | zero => exact ⟨28, by decide, 5, by decide, by decide⟩
    | succ bound ih =>
      obtain ⟨n,hn,h,hh,he⟩ := ih
      refine ⟨8*n+7*h+22, by omega, h+3, by omega, ?_⟩
      rw [show h+3+1 = (h+1)+3 by omega, pow_add]
      norm_num only [Nat.reducePow]
      omega
  obtain ⟨n,hn,h,hh,he⟩ := witnesses B
  exact ⟨n,hn,h+4,ray_steps n (h+4) 3 (by omega) (by omega) (slope_three n h hh he)⟩

/-- Outside the two explicit families, reach the half-modulus residue class. -/
def H1 : Prop := ∀ n : ℕ,
    (¬ ∃ h : ℕ, 3 ≤ h ∧ 3*(h+2+n)+4 = 2*2^(h+1)) →
    (¬ ∃ h : ℕ, 5 ≤ h ∧ 7*(h+2+n)+11 = 4*2^(h+1)) →
    ∃ k u q r : ℕ, 2 ≤ k ∧ k+n = 2*u ∧ q+1 < u ∧ r < 2*u ∧
      b n k = q*(2*u)+r ∧ r % u = q+1

/-- From the lower representative (unit error), eventually reach a fixed ray. -/
def H2 : Prop := ∀ n k u q : ℕ, 2 ≤ k → k+n = 2*u → q+1 < u →
    b n k = q*(k+n+1)+1 →
    ∃ j p : ℕ, k ≤ j ∧ p < j+n ∧ b n j = p*(j+n+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074483.main := by
  intro hit near n
  by_cases two : ∃ h : ℕ, 3 ≤ h ∧ 3*(h+2+n)+4 = 2*2^(h+1)
  · obtain ⟨h,hh,he⟩ := two
    exact ray_tail n (h+3) 2 (by omega) (by omega) (slope_two n h hh he)
  by_cases three : ∃ h : ℕ, 5 ≤ h ∧ 7*(h+2+n)+11 = 4*2^(h+1)
  · obtain ⟨h,hh,he⟩ := three
    exact ray_tail n (h+4) 3 (by omega) (by omega) (slope_three n h hh he)
  obtain ⟨k,u,q,r,hk,ht,hu,hr,hv,hm⟩ := hit n two three
  by_cases small : r < u
  · rw [Nat.mod_eq_of_lt small] at hm
    have error_one : b n k = q*(k+n+1)+1 := by
      rw [hv, ht, Nat.mul_add, Nat.mul_one, hm]
      omega
    obtain ⟨j,p,hj,hp,he⟩ := near n k u q hk ht hu error_one
    exact ray_tail n j p (by omega) hp he
  · rw [Nat.mod_eq_sub_mod (show u ≤ r by omega),
        Nat.mod_eq_of_lt (show r-u < u by omega)] at hm
    have rform : r = q+u+1 := by omega
    have rest : b n k % (k+n) = r := by
      rw [ht,hv]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    apply ray_tail n (k+1) (q+1) (by omega) (by omega)
    rw [step n k (by omega), rest, hv, rform]
    rw [show k+1+n+1 = 2*u+2 by omega]
    ring

end OMA.R_oeis_a074483_R2

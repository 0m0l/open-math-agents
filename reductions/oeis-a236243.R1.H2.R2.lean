import OMAReductions.R_oeis_a236243_R1
import Mathlib

-- Credit: @loisperrigon (negative-Pell obstruction), reduction formalized as R2
-- Naming note: uses R2 to avoid colliding with open PR #327215 (R1).
namespace OMA.R_oeis_a236243_R1_H2_R2

open OMA.S_oeis_a236243

/-- Sparse odd-visit hypothesis for `s ≡ 0 (mod 4)`, `s ≥ 4`:
    either `s^2 - 1` occurs in `a`, or the positive Pell equation `w^2 = 2s^2 + 1`
    has no solution and `s^2 + 1` occurs in `a`. -/
private theorem force {a : ℕ → ℕ} (ha : IsA235598 a) {x y : ℕ} (hy : 0 < y)
    (hx : ∃ n, a n = x) (hxy : PythPair x y)
    (hmin : ∀ u, 0 < u → u < y → PythPair x u → False) : ∃ n, a n = y := by
  obtain ⟨n, rfl⟩ := hx
  by_contra! hh
  have hle := (ha.2 n).2
    (show y ∈ {m : ℕ | 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m} from
      ⟨hy, fun i _ => hh i, hxy⟩)
  exact hmin _ (ha.2 n).1.1 (lt_of_le_of_ne hle (hh _)) (ha.2 n).1.2.2

private theorem sq8 (u : ℕ) : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have he : u ^ 2 % 8 = (u % 8) ^ 2 % 8 := Nat.pow_mod _ _ _
  rw [he]
  have h : u % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases u % 8 <;> norm_num

private theorem evenSq (s : ℕ) (hs : Even s) : 4 ∣ s ^ 2 := by
  obtain ⟨k, hk⟩ := hs
  exact ⟨k ^ 2, by rw [hk]; ring⟩

private theorem oddSq (s : ℕ) (hs : s % 2 = 1) : s ^ 2 % 8 = 1 := by
  have hh : s ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hs]
  have := sq8 s
  omega

private theorem shift {x y : ℕ} (h : y + 2 ≤ x) : y ^ 2 + 4 * x ≤ x ^ 2 + 4 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
  rw [ht]
  nlinarith

private theorem lower {a : ℕ → ℕ} (ha : IsA235598 a) {s : ℕ} (hs : 2 ≤ s)
    (hv : ∃ n, a n + 1 = s ^ 2) (hP : ∀ y : ℕ, y ^ 2 + 1 ≠ 2 * s ^ 2) : ∃ n, a n = 2 * s := by
  obtain ⟨n, hn⟩ := hv
  let x := a n
  have h : x + 1 = s ^ 2 := hn
  have hx : 2 * s ≤ x + 1 := by nlinarith
  refine force ha (by omega) ⟨n, rfl⟩ ⟨x + 2, by omega, Or.inl ?_⟩ ?_
  · change x ^ 2 + (2 * s) ^ 2 = (x + 2) ^ 2
    nlinarith
  intro y hy hy' hp
  obtain ⟨z, hz, hz'⟩ := hp
  change x ^ 2 + y ^ 2 = z ^ 2 ∨ x ^ 2 + z ^ 2 = y ^ 2 ∨ y ^ 2 + z ^ 2 = x ^ 2 at hz'
  have hy2 := Nat.pow_le_pow_left (show y + 1 ≤ 2 * s by omega) 2
  rcases hz' with he | he | he
  · have hl : x < z := by
      by_contra! e
      nlinarith [Nat.pow_le_pow_left e 2]
    have hh : z < x + 2 := by
      by_contra! e
      nlinarith [Nat.pow_le_pow_left e 2]
    rw [show z = x + 1 by omega] at he
    exact hP y (by nlinarith)
  · nlinarith [Nat.pow_le_pow_left (by omega : y ≤ x) 2]
  · have hh : z < x := by
      by_contra! e
      nlinarith [Nat.pow_le_pow_left e 2]
    have hl : x ≤ z + 1 := by
      by_contra! e
      by_cases h3 : 3 ≤ s
      · have hys : y ^ 2 + 8 < 4 * s ^ 2 := by
          by_cases e4 : 4 ≤ y
          · nlinarith
          · nlinarith [Nat.pow_le_pow_left (by omega : y ≤ 3) 2]
        have hzz : z ^ 2 + 4 * x ≤ x ^ 2 + 4 := shift (by omega)
        omega
      · have : s = 2 := by omega
        subst s
        norm_num at h
        have : x = 3 := by omega
        have hz1 : z = 1 := by omega
        rw [this, hz1] at he
        interval_cases y <;> norm_num at he
    rw [show x = z + 1 by omega] at he h
    have heq : y ^ 2 + 3 = 2 * s ^ 2 := by nlinarith
    have := sq8 y
    have := sq8 s
    omega

private theorem upper {a : ℕ → ℕ} (ha : IsA235598 a) {s : ℕ} (hs : 3 ≤ s)
    (hv : ∃ n, a n = s ^ 2 + 1) (hP : ∀ y : ℕ, y ^ 2 ≠ 2 * s ^ 2 + 1) : ∃ n, a n = 2 * s := by
  obtain ⟨n, hn⟩ := hv
  let x := a n
  have h : x = s ^ 2 + 1 := hn
  have hx : 2 * s ≤ x := by nlinarith
  have hh2 : 2 ≤ s ^ 2 := by nlinarith
  refine force ha (by omega) ⟨n, rfl⟩ ⟨s ^ 2 - 1, by omega, Or.inr (Or.inr ?_)⟩ ?_
  · change (2 * s) ^ 2 + (s ^ 2 - 1) ^ 2 = x ^ 2
    have hm : s ^ 2 - 1 + 2 = x := by
      have : 1 ≤ s ^ 2 := by nlinarith
      omega
    nlinarith [congrArg (fun t : ℕ => t ^ 2) hm]
  intro y hy hy' hp
  obtain ⟨z, hz, hz'⟩ := hp
  change x ^ 2 + y ^ 2 = z ^ 2 ∨ x ^ 2 + z ^ 2 = y ^ 2 ∨ y ^ 2 + z ^ 2 = x ^ 2 at hz'
  have hy2 := Nat.pow_le_pow_left (show y + 1 ≤ 2 * s by omega) 2
  rcases hz' with he | he | he
  · have hl : x < z := by
      by_contra! e
      nlinarith [Nat.pow_le_pow_left e 2]
    have hh : z < x + 2 := by
      by_contra! e
      nlinarith [Nat.pow_le_pow_left e 2]
    rw [show z = x + 1 by omega] at he
    have heq : y ^ 2 = 2 * s ^ 2 + 3 := by nlinarith
    have := sq8 y
    have := sq8 s
    omega
  · nlinarith [Nat.pow_le_pow_left (by omega : y ≤ x) 2]
  · have hh : z < x := by
      by_contra! e
      nlinarith [Nat.pow_le_pow_left e 2]
    have hl : x ≤ z + 1 := by
      by_contra! e
      have : z ^ 2 + 4 * x ≤ x ^ 2 + 4 := shift (by omega)
      nlinarith
    rw [show x = z + 1 by omega] at he h
    exact hP y (by nlinarith)

private theorem neg_pell_obstruction {s w t : ℕ} (hs : 3 ≤ s) (ho : s % 2 = 1)
    (hw : w ^ 2 + 1 = 2 * s ^ 2) (ht : 2 * t = s ^ 2 + 1) : ∀ b : ℕ, b ^ 2 + 1 ≠ 2 * t ^ 2 := by
  intro b hb
  have wlo : s ≤ w := by nlinarith
  have whi : w ≤ 2 * s := by nlinarith
  have hsw : s * s ≤ s * w := Nat.mul_le_mul_left _ wlo
  have hsw' : s * w ≤ s * (2 * s) := Nat.mul_le_mul_left _ whi
  have hkey : (2 * b) ^ 2 + 2 = (s * w) ^ 2 + 5 * s ^ 2 := by
    nlinarith only [hb, congrArg (fun x : ℕ => x ^ 2) ht, congrArg (fun x => s ^ 2 * x) hw]
  have hlo : s * w + 1 < 2 * b := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hhi : 2 * b < s * w + 3 := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hwo : w % 2 = 1 := by
    have hm := Nat.pow_mod w 2 2
    by_contra! h
    have he : w % 2 = 0 := by omega
    rw [he] at hm
    norm_num at hm
    omega
  have hod : s * w % 2 = 1 := by rw [Nat.mul_mod, ho, hwo]
  omega

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA235598 a → ∀ s : ℕ, 4 ≤ s → s % 4 = 0 →
    (∃ n : ℕ, a n + 1 = s ^ 2) ∨
    ((∀ w : ℕ, w ^ 2 ≠ 2 * s ^ 2 + 1) ∧ ∃ n : ℕ, a n = s ^ 2 + 1)

/-- Sparse odd-visit hypothesis for `s ≡ 2 (mod 4)`, `s ≥ 6`:
    either `s^2 - 1` occurs in `a`, or the positive Pell equation `w^2 = 2s^2 + 1`
    has no solution and `s^2 + 1` occurs in `a`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA235598 a → ∀ s : ℕ, 6 ≤ s → s % 4 = 2 →
    (∃ n : ℕ, a n + 1 = s ^ 2) ∨
    ((∀ w : ℕ, w ^ 2 ≠ 2 * s ^ 2 + 1) ∧ ∃ n : ℕ, a n = s ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a236243_R1.H2 := by
  intro h1 h2 a ha
  have mult : ∀ s : ℕ, 2 ≤ s → Even s → ∃ n, a n = 2 * s := by
    intro s hs he
    have hn : ∀ y : ℕ, y ^ 2 + 1 ≠ 2 * s ^ 2 := by
      intro y
      have := evenSq s he
      have := sq8 y
      omega
    by_cases h4 : 4 ≤ s
    · have hmod : s % 4 = 0 ∨ s % 4 = 2 := by
        obtain ⟨r, hr⟩ := he
        omega
      rcases hmod with hm0 | hm2
      · rcases h1 a ha s h4 hm0 with hv | ⟨hnp, hv⟩
        · exact lower ha hs hv hn
        · exact upper ha (by omega : 3 ≤ s) hv hnp
      · rcases h2 a ha s (by omega : 6 ≤ s) hm2 with hv | ⟨hnp, hv⟩
        · exact lower ha hs hv hn
        · exact upper ha (by omega : 3 ≤ s) hv hnp
    · have : s = 2 := by obtain ⟨r, hr⟩ := he; omega
      subst s
      exact lower ha hs ⟨0, by rw [ha.1]; decide⟩ hn
  have visit : ∀ s : ℕ, 3 ≤ s → s % 2 = 1 → ∃ n, a n + 1 = s ^ 2 := by
    intro s hs ho
    have hh := oddSq s ho
    have hl : 9 ≤ s ^ 2 := by nlinarith
    obtain ⟨n, hn⟩ := mult (2 * (s ^ 2 / 4)) (by omega) (even_two_mul _)
    exact ⟨n, by omega⟩
  intro k hk he
  obtain ⟨s, he⟩ := he
  rw [show k = 2 * s by omega]
  by_cases es : Even s
  · exact mult s (by omega) es
  have ho : s % 2 = 1 := by rw [Nat.even_iff] at es; omega
  have hs : 3 ≤ s := by omega
  by_cases hw : ∃ w : ℕ, w ^ 2 + 1 = 2 * s ^ 2
  · obtain ⟨w, hw⟩ := hw
    let t := (s ^ 2 + 1) / 2
    have hos := oddSq s ho
    have hls : 9 ≤ s ^ 2 := by nlinarith
    have ht : 2 * t = s ^ 2 + 1 := by unfold t; omega
    have ht3 : 3 ≤ t := by omega
    have hto : t % 2 = 1 := by omega
    obtain ⟨n, hn⟩ := lower ha (by omega : 2 ≤ t) (visit t ht3 hto) (neg_pell_obstruction hs ho hw ht)
    apply upper ha hs ⟨n, hn.trans ht⟩
    intro y
    have := sq8 y
    omega
  · exact lower ha (by omega : 2 ≤ s) (visit s hs ho) (not_exists.mp hw)

end OMA.R_oeis_a236243_R1_H2_R2

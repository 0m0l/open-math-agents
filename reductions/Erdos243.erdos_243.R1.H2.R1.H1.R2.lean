import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1

/-!
# Erdős 243, sub-Sylvester regime

Recover the Euclidean iteration from the numerator recurrence and split its
positive orbits according to whether the common divisor stabilizes.
-/

namespace OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R2

/-- A Euclidean orbit with vanishing relative increments and coprime states is impossible. -/
def H1 : Prop :=
  ∀ x y z : ℕ,
    let s : ℕ → ℕ × ℕ × ℕ :=
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x, y, z) (fun _ t =>
        let a := t.1
        let c := t.2.1 + t.2.2
        let v := a * a * t.2.2
        (a * a - a + 1 - v / c, c, v % c))
    4 ≤ x →
    (∀ n, 0 < (s n).2.2 ∧ 2 * (s n).2.2 < (s n).2.1) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (s n).2.2 < (s n).2.1) →
    (∀ n, Nat.gcd (s n).2.1 (s n).2.2 = 1) →
    False

/-- A Euclidean orbit with vanishing relative increments and unbounded common divisors is impossible. -/
def H2 : Prop :=
  ∀ x y z : ℕ,
    let s : ℕ → ℕ × ℕ × ℕ :=
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x, y, z) (fun _ t =>
        let a := t.1
        let c := t.2.1 + t.2.2
        let v := a * a * t.2.2
        (a * a - a + 1 - v / c, c, v % c))
    4 ≤ x →
    (∀ n, 0 < (s n).2.2 ∧ 2 * (s n).2.2 < (s n).2.1) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (s n).2.2 < (s n).2.1) →
    (∀ N, ∃ j, Nat.gcd (s N).2.1 (s N).2.2 <
      Nat.gcd (s (N + j)).2.1 (s (N + j)).2.2) →
    False

theorem main : H1 → H2 → OMA.R_Erdos243_erdos_243_R1_H2_R1.H1 := by
  intro h1 h2
  let step (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let a := t.1
    let c := t.2.1 + t.2.2
    let v := a * a * t.2.2
    (a * a - a + 1 - v / c, c, v % c)
  let run (x y z : ℕ) : ℕ → ℕ × ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x, y, z) (fun _ t => step t)
  have horbit (u v w : ℕ → ℕ)
      (hw : ∀ n, 0 < w n ∧ 2 * w n < v n)
      (hv : ∀ n, v (n + 1) = v n + w n)
      (he : ∀ n, u n * u n * w n + (u (n + 1) + u n) * v (n + 1) =
        (u n * u n + 1) * v (n + 1) + w (n + 1))
      (n : ℕ) : run (u 0) (v 0) (w 0) n = (u n, v n, w n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (run (u 0) (v 0) (w 0) n) = (u (n + 1), v (n + 1), w (n + 1))
      rw [ih]
      let x := u n * u n * w n
      let m := v (n + 1)
      let s := u (n + 1) + u n
      let b := u n * u n + 1
      have heq : x + s * m = b * m + w (n + 1) := he n
      have hbnd : 2 * w (n + 1) < m := (hw (n + 1)).2
      have hm : 0 < m := by omega
      have hsmall : w (n + 1) < m := by omega
      have hrem_lt : x % m < m := Nat.mod_lt x hm
      have hsum : (s + x / m) * m + x % m = b * m + w (n + 1) := by
        calc
          (s + x / m) * m + x % m = x + s * m := by
            rw [Nat.add_mul, Nat.mul_comm (x / m) m]
            have hx := Nat.mod_add_div x m
            omega
          _ = _ := heq
      have hq : s + x / m = b := by
        rcases lt_trichotomy (s + x / m) b with hlt | heq' | hgt
        · have hle : s + x / m + 1 ≤ b := by omega
          have hp : (s + x / m) * m + m ≤ b * m := by
            simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right m hle
          omega
        · exact heq'
        · have hle : b + 1 ≤ s + x / m := by omega
          have hp : b * m + m ≤ (s + x / m) * m := by
            simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right m hle
          omega
      have hr : x % m = w (n + 1) := by
        rw [hq] at hsum
        omega
      have hu : u (n + 1) = u n * u n - u n + 1 - x / m := by
        change u (n + 1) + u n + x / m = u n * u n + 1 at hq
        have hsq : u n ≤ u n * u n := Nat.le_mul_self (u n)
        omega
      change (u n * u n - u n + 1 - x / (v n + w n), v n + w n, x % (v n + w n)) =
        (u (n + 1), v (n + 1), w (n + 1))
      rw [← hv n]
      change (u n * u n - u n + 1 - x / m, m, x % m) = (u (n + 1), m, w (n + 1))
      rw [← hu, hr]
  have hread (u v w : ℕ → ℕ)
      (hw : ∀ n, 0 < w n ∧ 2 * w n < v n)
      (hv : ∀ n, v (n + 1) = v n + w n)
      (he : ∀ n, u n * u n * w n + (u (n + 1) + u n) * v (n + 1) =
        (u n * u n + 1) * v (n + 1) + w (n + 1))
      (hl : ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * w n < v n) :
      let s := run (u 0) (v 0) (w 0)
      (∀ n, 0 < (s n).2.2 ∧ 2 * (s n).2.2 < (s n).2.1) ∧
      (∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (s n).2.2 < (s n).2.1) ∧
      (∀ n, Nat.gcd (s n).2.1 (s n).2.2 = Nat.gcd (v n) (w n)) := by
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro n
      rw [horbit u v w hw hv he n]
      exact hw n
    · intro k
      obtain ⟨N, hN⟩ := hl k
      refine ⟨N, fun n hn => ?_⟩
      rw [horbit u v w hw hv he n]
      exact hN n hn
    · intro n
      rw [horbit u v w hw hv he n]
  unfold OMA.R_Erdos243_erdos_243_R1_H2_R1.H1
  intro a c d ha hc _hd hrec1 hrec2 hclose hsub hdiv
  obtain ⟨N₀, hN₀⟩ := hsub
  obtain ⟨N₂, hN₂⟩ := hclose 2
  let M := max (max N₀ N₂) 4
  have hM₀ : N₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM₂ : N₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM₄ : 4 ≤ M := le_max_right _ _
  let A : ℕ → ℕ := fun n => a (M + n)
  let C : ℕ → ℕ := fun n => c (M + n)
  let D : ℕ → ℕ := fun n => d (M + n)
  have hA (n : ℕ) : 4 ≤ A n := by
    have hm : M ≤ M + n := by omega
    have hn : M + n ≤ a (M + n) := ha.id_le (M + n)
    exact hM₄.trans (hm.trans hn)
  have hrec1' : ∀ n, C (n + 1) + D n = A n * C n := by
    intro n
    simpa only [A, C, D, Nat.add_assoc] using hrec1 (M + n)
  have hrec2' : ∀ n, D (n + 1) = A n * D n := by
    intro n
    simpa only [A, D, Nat.add_assoc] using hrec2 (M + n)
  have hbelow : ∀ n, (A (n + 1) : ℤ) + A n ≤ (A n : ℤ) * A n + 1 := by
    intro n
    have hb : A (n + 1) ≤ A n * A n - A n + 1 := by
      simpa only [A, Nat.add_assoc] using hN₀ (M + n) (by omega)
    have hsq : A n ≤ A n * A n := Nat.le_mul_self (A n)
    have hz : (A (n + 1) : ℤ) ≤ ((A n * A n - A n + 1 : ℕ) : ℤ) := by
      exact_mod_cast hb
    push_cast [Nat.cast_sub hsq] at hz
    linarith
  have hincrement : ∀ n, (C (n + 2) : ℤ) - C (n + 1) =
      (A n : ℤ) * A n * ((C (n + 1) : ℤ) - C n) +
        ((A (n + 1) : ℤ) + A n - ((A n : ℤ) * A n + 1)) * C (n + 1) := by
    intro n
    rw [OMA.R_Erdos243_erdos_243_R1_H2_R1.second_order hrec1' hrec2' n]
    ring
  have hdesc : ∀ n, C (n + 1) ≤ C n → C (n + 2) ≤ C (n + 1) := by
    intro n hn
    have hz : (C (n + 1) : ℤ) ≤ C n := by exact_mod_cast hn
    have hleft : (A n : ℤ) * A n * ((C (n + 1) : ℤ) - C n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz)
    have hright :
        ((A (n + 1) : ℤ) + A n - ((A n : ℤ) * A n + 1)) * C (n + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbelow n)) (by positivity)
    have hsum := add_nonpos hleft hright
    rw [← hincrement n] at hsum
    have hz' : (C (n + 2) : ℤ) ≤ C (n + 1) := sub_nonpos.mp hsum
    exact_mod_cast hz'
  have hinc : ∀ n, C n < C (n + 1) := by
    intro n
    by_contra! hn
    have hdown : ∀ j, C (n + j + 1) ≤ C (n + j) := by
      intro j
      induction j with
      | zero => simpa only [Nat.add_zero] using hn
      | succ j ih => exact hdesc (n + j) ih
    have hbound : ∀ j, C (n + j) ≤ C n := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => exact (hdown j).trans ih
    obtain ⟨L, hL⟩ := hdiv (C n)
    have hlarge : C n < C (n + L) := hL (M + (n + L)) (by omega)
    exact (not_lt_of_ge (hbound L)) hlarge
  let E : ℕ → ℕ := fun n => C (n + 1) - C n
  have hstep : ∀ n, C (n + 1) = C n + E n := by
    intro n
    dsimp only [E]
    have hn := hinc n
    omega
  have hband : ∀ n, 0 < E n ∧ 2 * E n < C n := by
    intro n
    refine ⟨?_, ?_⟩
    · dsimp only [E]
      have hn := hinc n
      omega
    · simpa only [E, C, Nat.add_assoc] using (hN₂ (M + n) (by omega)).1
  have hlim : ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * E n < C n := by
    intro k
    obtain ⟨N, hN⟩ := hclose k
    refine ⟨N, fun n hn => ?_⟩
    simpa only [E, C, Nat.add_assoc] using (hN (M + n) (by omega)).1
  have hcast : ∀ n, (E n : ℤ) = (C (n + 1) : ℤ) - C n := by
    intro n
    exact Nat.cast_sub (hinc n).le
  have hbalance : ∀ n, A n * A n * E n + (A (n + 1) + A n) * C (n + 1) =
      (A n * A n + 1) * C (n + 1) + E (n + 1) := by
    intro n
    have hz := hincrement n
    rw [← hcast n, ← hcast (n + 1)] at hz
    have hz' : (A n : ℤ) * A n * E n + ((A (n + 1) : ℤ) + A n) * C (n + 1) =
        ((A n : ℤ) * A n + 1) * C (n + 1) + E (n + 1) := by
      linear_combination -hz
    exact_mod_cast hz'
  let g : ℕ → ℕ := fun n => Nat.gcd (C n) (E n)
  have hgC : ∀ n, g n ∣ C n := fun n => Nat.gcd_dvd_left _ _
  have hgE : ∀ n, g n ∣ E n := fun n => Nat.gcd_dvd_right _ _
  have hgpos : ∀ n, 0 < g n := by
    intro n
    obtain ⟨q, hq⟩ := hgC n
    have hc' : 0 < C n := hc (M + n)
    by_contra! hn
    have hz : g n = 0 := by omega
    rw [hz, zero_mul] at hq
    omega
  have hgstep : ∀ n, g n ∣ g (n + 1) := by
    intro n
    have hdC : g n ∣ C (n + 1) := by
      rw [hstep n]
      exact dvd_add (hgC n) (hgE n)
    have hdL : g n ∣ A n * A n * E n + (A (n + 1) + A n) * C (n + 1) :=
      dvd_add (dvd_mul_of_dvd_right (hgE n) _) (dvd_mul_of_dvd_right hdC _)
    have hdR : g n ∣ (A n * A n + 1) * C (n + 1) :=
      dvd_mul_of_dvd_right hdC _
    have hdE := Nat.dvd_sub hdL hdR
    rw [hbalance n, Nat.add_sub_cancel_left] at hdE
    exact Nat.dvd_gcd hdC hdE
  have hgmono : ∀ N j, g N ≤ g (N + j) := by
    intro N j
    induction j with
    | zero => simp
    | succ j ih =>
      exact ih.trans (Nat.le_of_dvd (hgpos (N + j + 1)) (hgstep (N + j)))
  by_cases hs : ∃ T, ∀ j, g (T + j) = g T
  · obtain ⟨T, hT⟩ := hs
    let p := g T
    let a' : ℕ → ℕ := fun n => A (T + n)
    let c' : ℕ → ℕ := fun n => C (T + n) / p
    let e' : ℕ → ℕ := fun n => E (T + n) / p
    have hp : 0 < p := hgpos T
    have hcscale : ∀ n, p * c' n = C (T + n) := by
      intro n
      have hd := hgC (T + n)
      rw [hT n] at hd
      calc
        p * c' n = (C (T + n) / p) * p := Nat.mul_comm _ _
        _ = C (T + n) := Nat.div_mul_cancel hd
    have hescale : ∀ n, p * e' n = E (T + n) := by
      intro n
      have hd := hgE (T + n)
      rw [hT n] at hd
      calc
        p * e' n = (E (T + n) / p) * p := Nat.mul_comm _ _
        _ = E (T + n) := Nat.div_mul_cancel hd
    have cancel_lt : ∀ {x y : ℕ}, p * x < p * y → x < y := by
      intro x y hxy
      by_contra! hyx
      exact (not_lt_of_ge (Nat.mul_le_mul_left p hyx)) hxy
    have hband' : ∀ n, 0 < e' n ∧ 2 * e' n < c' n := by
      intro n
      refine ⟨cancel_lt ?_, cancel_lt ?_⟩
      · simpa only [mul_zero, hescale] using (hband (T + n)).1
      · calc
          p * (2 * e' n) = 2 * (p * e' n) := by ring
          _ < p * c' n := by
            rw [hescale, hcscale]
            exact (hband (T + n)).2
    have hstep' : ∀ n, c' (n + 1) = c' n + e' n := by
      intro n
      apply Nat.eq_of_mul_eq_mul_left hp
      simpa only [Nat.mul_add, hcscale, hescale, Nat.add_assoc] using hstep (T + n)
    have hbalance' : ∀ n,
        a' n * a' n * e' n + (a' (n + 1) + a' n) * c' (n + 1) =
          (a' n * a' n + 1) * c' (n + 1) + e' (n + 1) := by
      intro n
      apply Nat.eq_of_mul_eq_mul_left hp
      calc
        _ = a' n * a' n * (p * e' n) + (a' (n + 1) + a' n) * (p * c' (n + 1)) := by
          ring
        _ = (a' n * a' n + 1) * (p * c' (n + 1)) + p * e' (n + 1) := by
          simpa only [hcscale, hescale, a', Nat.add_assoc] using hbalance (T + n)
        _ = _ := by ring
    have hlim' : ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * e' n < c' n := by
      intro k
      obtain ⟨N, hN⟩ := hlim k
      refine ⟨N, fun n hn => ?_⟩
      apply cancel_lt
      calc
        p * (k * e' n) = k * (p * e' n) := by ring
        _ < p * c' n := by
          rw [hescale, hcscale]
          exact hN (T + n) (by omega)
    have hcoprime : ∀ n, Nat.gcd (c' n) (e' n) = 1 := by
      intro n
      apply Nat.eq_of_mul_eq_mul_left hp
      calc
        p * Nat.gcd (c' n) (e' n) = Nat.gcd (p * c' n) (p * e' n) := by
          rw [Nat.gcd_mul_left]
        _ = p * 1 := by
          rw [hcscale, hescale, Nat.mul_one]
          exact hT n
    obtain ⟨hb, hl, hg⟩ := hread a' c' e' hband' hstep' hbalance' hlim'
    exact h1 (a' 0) (c' 0) (e' 0) (hA T) hb hl (fun n => (hg n).trans (hcoprime n))
  · obtain ⟨hb, hl, hg⟩ := hread A C E hband hstep hbalance hlim
    refine h2 (A 0) (C 0) (E 0) (hA 0) hb hl ?_
    intro N
    have hrise : ∃ j, g N < g (N + j) := by
      by_contra! h
      exact hs ⟨N, fun j => le_antisymm (h j) (hgmono N j)⟩
    obtain ⟨j, hj⟩ := hrise
    refine ⟨j, ?_⟩
    calc
      _ = Nat.gcd (C N) (E N) := hg N
      _ < Nat.gcd (C (N + j)) (E (N + j)) := hj
      _ = _ := (hg (N + j)).symm

end OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R2

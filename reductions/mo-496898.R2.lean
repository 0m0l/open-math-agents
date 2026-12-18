import OMAStatements.S_mo_496898
import Mathlib

/-!
Credit: @bigdegenenergy.

A finite set of columns admits an entire arithmetic progression of
composite tail rows, even with a prescribed modulus. For the prime
columns it suffices to assume prime tuples for factorially divisible
shifts: the shift at index `i` is divisible by `(i+2)!`. Each stage first
chooses the new column using the old shifts, then chooses a row in the
composite progression for all columns chosen so far. The progression's
modulus enforces the factorial condition for the next stage.
-/

namespace OMA.R_mo_496898_R2

/-- A composite tail for any finite family of columns. Taking the step to be
positive permits the tail to begin beyond any given finite row prefix. -/
def H1 : Prop :=
  ∀ (n x m : ℕ) (b : ℕ → ℕ), 0 < m →
    (∀ j < n, 1 < x + b j) →
    ∃ d : ℕ, 0 < d ∧ m ∣ d ∧
      ∀ t : ℕ, 0 < t → ∀ j < n,
        1 < (x + t * d) + b j ∧ ¬ Nat.Prime ((x + t * d) + b j)

/-- The open prime-tuples input, restricted to factorially divisible shifts.
The residue lemma below verifies admissibility: modulo each prime `p` a
residue is missing, so its negative gives a locally unobstructed translate.
Already the two shifts 0 and 6 ask for infinitely many prime pairs at gap 6. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ),
    (∀ i j : ℕ, i < j → j < n → a i < a j) →
    (∀ i < n, (i + 2).factorial ∣ a i) →
    ∀ M : ℕ, ∃ y > M, ∀ i < n, Nat.Prime (a i + y)

theorem composite_progression : H1 := by
  intro n x m b hm hb
  let P := ∏ j ∈ Finset.range n, (x + b j)
  have hP : 0 < P := Finset.prod_pos fun j hj =>
    lt_trans Nat.zero_lt_one (hb j (Finset.mem_range.mp hj))
  refine ⟨m * P, Nat.mul_pos hm hP, ⟨P, rfl⟩, ?_⟩
  intro t ht j hj
  have hdivP : (x + b j) ∣ P :=
    Finset.dvd_prod_of_mem (fun k => x + b k) (Finset.mem_range.mpr hj)
  have hdiv : (x + b j) ∣ t * (m * P) :=
    hdivP.trans ⟨t * m, by ac_rfl⟩
  have hproper : x + b j < (x + t * (m * P)) + b j := by
    have := Nat.mul_pos ht (Nat.mul_pos hm hP)
    omega
  refine ⟨(hb j hj).trans hproper, fun hp => ?_⟩
  have hsum : (x + b j) ∣ (x + t * (m * P)) + b j := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      dvd_add (dvd_refl (x + b j)) hdiv
  exact hproper.ne ((Nat.dvd_prime_two_le hp (hb j hj)).mp hsum)

lemma factorial_prefix_omits_residue (a : ℕ → ℕ) (n p : ℕ) (hp : 2 ≤ p)
    (ha : ∀ i < n, (i + 2).factorial ∣ a i) :
    ∃ r < p, ∀ i < n, a i % p ≠ r := by
  let s := (Finset.range (p - 2)).image (fun i => a i % p)
  have hs : s.card ≤ p - 2 := by
    simpa [s] using (Finset.card_image_le (s := Finset.range (p - 2))
      (f := fun i => a i % p))
  have hc : (insert 0 s).card < p := by
    have := Finset.card_insert_le 0 s
    omega
  have hr : ∃ r, r ∈ Finset.range p ∧ r ∉ insert 0 s := by
    by_contra! h
    have hle := Finset.card_le_card (s := Finset.range p) (t := insert 0 s) h
    simp only [Finset.card_range] at hle
    omega
  obtain ⟨r, hr, hout⟩ := hr
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  intro i hi heq
  apply hout
  rw [← heq]
  by_cases hsmall : i < p - 2
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr hsmall, rfl⟩)
  · have hdiv : p ∣ a i := (Nat.dvd_factorial (by omega) (by omega)).trans (ha i hi)
    rw [Nat.mod_eq_zero_of_dvd hdiv]
    exact Finset.mem_insert_self _ _

theorem main : H1 → H2 → type_of% @OMA.S_mo_496898.main := by
  intro h1 h2
  classical
  let Good (n : ℕ) (a b : ℕ → ℕ) : Prop :=
    (∀ i j : ℕ, i < j → j < n → a i < a j) ∧
    (∀ i j : ℕ, i < j → j < n → b i < b j) ∧
    (∀ i < n, (i + 2).factorial ∣ a i) ∧
    (∀ j < n, 1 < b j) ∧
    (∀ i j : ℕ, i < j → j < n → Nat.Prime (a i + b j)) ∧
    (∀ i j : ℕ, j ≤ i → i < n → 1 < a i + b j ∧ ¬ Nat.Prime (a i + b j))
  let T (n : ℕ) := {s : (ℕ → ℕ) × (ℕ → ℕ) // Good n s.1 s.2}
  have step (n : ℕ) (s : T n) :
      ∃ z : T (n + 1), ∀ i < n, z.val.1 i = s.val.1 i ∧ z.val.2 i = s.val.2 i := by
    let a := s.val.1
    let b := s.val.2
    have hs : Good n a b := s.property
    obtain ⟨ha, hb, hf, hg, hp, hc⟩ := hs
    let Amax := (Finset.range n).sup a
    let Bmax := (Finset.range n).sup b
    obtain ⟨y, hy, hpy⟩ := h2 n a ha hf (max 1 Bmax)
    have hy1 : 1 < y := lt_of_le_of_lt (le_max_left _ _) hy
    let B := Function.update b n y
    have B_old (i : ℕ) (hi : i < n) : B i = b i := by
      simp [B, ne_of_lt hi]
    have B_new : B n = y := by simp [B]
    have B_gt (j : ℕ) (hj : j < n + 1) : 1 < B j := by
      by_cases h : j < n
      · rw [B_old j h]
        exact hg j h
      · have e : j = n := by omega
        simpa [e, B_new] using hy1
    have B_mono (i j : ℕ) (hij : i < j) (hj : j < n + 1) : B i < B j := by
      rw [B_old i (by omega)]
      by_cases h : j < n
      · rw [B_old j h]
        exact hb i j hij h
      · have e : j = n := by omega
        rw [e, B_new]
        exact lt_of_le_of_lt (le_trans
          (Finset.le_sup (f := b) (Finset.mem_range.mpr (show i < n by omega)))
          (le_max_right _ _)) hy
    obtain ⟨d, hd, hdvd, hcomp⟩ := h1 (n + 1) 0 (n + 2).factorial B
      (Nat.factorial_pos _) (by simpa only [Nat.zero_add] using B_gt)
    let t := Amax + 1
    let A := Function.update a n (t * d)
    have ht : 0 < t := Nat.succ_pos _
    have A_old (i : ℕ) (hi : i < n) : A i = a i := by
      simp [A, ne_of_lt hi]
    have A_new : A n = t * d := by simp [A]
    have htd : t ≤ t * d := by
      simpa only [mul_one] using Nat.mul_le_mul_left t (show 1 ≤ d by omega)
    refine ⟨⟨(A, B), ?_⟩, fun i hi => ⟨A_old i hi, B_old i hi⟩⟩
    change Good (n + 1) A B
    refine ⟨?_, B_mono, ?_, B_gt, ?_, ?_⟩
    · intro i j hij hj
      rw [A_old i (by omega)]
      by_cases h : j < n
      · rw [A_old j h]
        exact ha i j hij h
      · have e : j = n := by omega
        rw [e, A_new]
        have hbound : a i ≤ Amax := Finset.le_sup (Finset.mem_range.mpr (by omega))
        exact (Nat.lt_succ_of_le hbound).trans_le htd
    · intro i hi
      by_cases h : i < n
      · rw [A_old i h]
        exact hf i h
      · have e : i = n := by omega
        rw [e, A_new]
        exact hdvd.trans ⟨t, Nat.mul_comm t d⟩
    · intro i j hij hj
      have hi : i < n := by omega
      rw [A_old i hi]
      by_cases h : j < n
      · rw [B_old j h]
        exact hp i j hij h
      · have e : j = n := by omega
        rw [e, B_new]
        exact hpy i hi
    · intro i j hji hi
      by_cases h : i < n
      · rw [A_old i h, B_old j (by omega)]
        exact hc i j hji h
      · have e : i = n := by omega
        rw [e, A_new]
        simpa only [Nat.zero_add] using hcomp t ht j (show j < n + 1 by omega)
  let base : T 0 := ⟨(fun _ => 0, fun _ => 0), by
    change Good 0 (fun _ => 0) (fun _ => 0)
    simp [Good]⟩
  let next (n : ℕ) (s : T n) : T (n + 1) := Classical.choose (step n s)
  let tower (n : ℕ) : T n := Nat.rec base next n
  have coherent (n i : ℕ) (hi : i < n) :
      (tower (n + 1)).val.1 i = (tower n).val.1 i ∧
      (tower (n + 1)).val.2 i = (tower n).val.2 i :=
    Classical.choose_spec (step n (tower n)) i hi
  have stable (n : ℕ) : ∀ i < n,
      (tower n).val.1 i = (tower (i + 1)).val.1 i ∧
      (tower n).val.2 i = (tower (i + 1)).val.2 i := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      by_cases h : i < n
      · exact ⟨(coherent n i h).1.trans (ih i h).1, (coherent n i h).2.trans (ih i h).2⟩
      · have e : i + 1 = n + 1 := by omega
        rw [e]
        exact ⟨rfl, rfl⟩
  let a (i : ℕ) := (tower (i + 1)).val.1 i
  let b (i : ℕ) := (tower (i + 1)).val.2 i
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h : Good (j + 1) (tower (j + 1)).val.1 (tower (j + 1)).val.2 :=
      (tower (j + 1)).property
    have h' := h.1 i j hij (Nat.lt_succ_self j)
    rw [(stable (j + 1) i (by omega)).1] at h'
    exact h'
  · intro i j hij
    have h : Good (j + 1) (tower (j + 1)).val.1 (tower (j + 1)).val.2 :=
      (tower (j + 1)).property
    have h' := h.2.1 i j hij (Nat.lt_succ_self j)
    rw [(stable (j + 1) i (by omega)).2] at h'
    exact h'
  · intro i j hij
    have h : Good (j + 1) (tower (j + 1)).val.1 (tower (j + 1)).val.2 :=
      (tower (j + 1)).property
    have h' := h.2.2.2.2.1 i j hij (Nat.lt_succ_self j)
    rw [(stable (j + 1) i (by omega)).1] at h'
    exact h'
  · intro i j hji
    have h : Good (i + 1) (tower (i + 1)).val.1 (tower (i + 1)).val.2 :=
      (tower (i + 1)).property
    have h' := h.2.2.2.2.2 i j hji (Nat.lt_succ_self i)
    rw [(stable (i + 1) j (by omega)).2] at h'
    exact h'

end OMA.R_mo_496898_R2

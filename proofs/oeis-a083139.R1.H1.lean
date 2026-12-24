import OMAReductions.R_oeis_a083139_R1

/-!
# Proof of Step H1 of `oeis-a083139.R1`

Constructs the greedy coprime palindrome sequence `IsA083137` by showing that
at every finite prefix `l`, `10 ^ ((l.sum + 1)!) + 1` is a decimal palindrome
strictly exceeding and coprime to every positive member of `l` (adapted from
`proofs/oeis-a083137.lean`).
-/

namespace OMA.ProofOeisA083139R1H1

open OMA.S_oeis_a083139

theorem pal_ten_pow_add_one {e : ℕ} (he : 0 < e) : palindrome (10 ^ e + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, e = 1 + j := ⟨e - 1, by omega⟩
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (n := 1) (m := 1) (k := j)
    (by decide) (by decide)
  rw [show Nat.digits 10 1 = [1] by decide] at h
  simp only [List.length_singleton, mul_one] at h
  rw [palindrome, hj, Nat.add_comm (10 ^ (1 + j)) 1, ← h]
  simp

theorem coprime_ten_pow_factorial_add_one (M b : ℕ) (hb : 0 < b) (hbM : b ≤ M) :
    (10 ^ ((M + 1).factorial) + 1).Coprime b := by
  by_contra h
  obtain ⟨p, hp, hx, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have he : (M + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  by_cases hten : p ∣ 10
  · have hpw : p ∣ 10 ^ ((M + 1).factorial) := hten.trans (dvd_pow_self _ he)
    have h1 := Nat.dvd_sub hx hpw
    simp only [Nat.add_sub_cancel_left] at h1
    exact hp.not_dvd_one h1
  · have hpm := Nat.le_of_dvd hb hpb
    have hp2 := hp.two_le
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < p - 1) (by omega : p - 1 ≤ M + 1)
    have hpw := (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hten).symm).pow c
    have heq : 10 ^ ((M + 1).factorial) + 1 ≡ 2 [MOD p] := by
      rw [hc, pow_mul]
      simpa using hpw.add_right 1
    exact hten (((heq.dvd_iff (dvd_refl p)).mp hx).trans (by decide : 2 ∣ 10))

def ValidNext (l : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ palindrome x ∧ ∀ b ∈ l, b < x ∧ (0 < b → x.Coprime b)

theorem exists_validNext (l : List ℕ) : ∃ x, ValidNext l x := by
  let e := (l.sum + 1).factorial
  have he : 0 < e := Nat.factorial_pos _
  have hbound : l.sum < 10 ^ e + 1 := by
    have h₀ : l.sum + 1 ≤ e := Nat.self_le_factorial _
    have h₁ : e < 10 ^ e := Nat.lt_pow_self (by decide)
    omega
  refine ⟨10 ^ e + 1, by omega, pal_ten_pow_add_one he, ?_⟩
  intro b hb
  have hle : b ≤ l.sum := List.le_sum_of_mem hb
  exact ⟨hle.trans_lt hbound, fun hbpos => coprime_ten_pow_factorial_add_one _ _ hbpos hle⟩

noncomputable def pick (l : List ℕ) : ℕ := by
  classical
  exact Nat.find (exists_validNext l)

theorem pick_spec (l : List ℕ) : ValidNext l (pick l) := by
  classical
  exact Nat.find_spec (exists_validNext l)

theorem pick_min (l : List ℕ) {p : ℕ} (hp : ValidNext l p) : pick l ≤ p := by
  classical
  exact Nat.find_min' (exists_validNext l) hp

noncomputable def prefixList : ℕ → List ℕ
  | 0 => []
  | n + 1 => pick (prefixList n) :: prefixList n

noncomputable def seq (n : ℕ) : ℕ := pick (prefixList n)

theorem mem_prefixList (n x : ℕ) : x ∈ prefixList n ↔ ∃ i < n, seq i = x := by
  induction n with
  | zero => simp [prefixList]
  | succ n ih =>
    change x ∈ seq n :: prefixList n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = n
      · simp [h]
      · exact Or.inr ⟨i, by omega, rfl⟩

theorem prove_h1 : OMA.R_oeis_a083139_R1.H1 := by
  have hpos (i : ℕ) : 0 < seq i := (pick_spec (prefixList i)).1
  refine ⟨seq, ?_, ?_⟩
  · have h1 : ValidNext [] 1 := ⟨by decide, by unfold palindrome; decide, by simp⟩
    have hle : seq 0 ≤ 1 := pick_min [] h1
    have hp0 := hpos 0
    omega
  · intro n
    have hs := pick_spec (prefixList (n + 1))
    constructor
    · refine ⟨hs.2.1, ?_⟩
      intro i hi
      have hi' : seq i ∈ prefixList (n + 1) := (mem_prefixList _ _).mpr ⟨i, by omega, rfl⟩
      exact ⟨(hs.2.2 _ hi').1, (hs.2.2 _ hi').2 (hpos i)⟩
    · intro p hp
      have h₀ := (hp.2 0 n.zero_le).1
      apply pick_min
      refine ⟨by omega, hp.1, ?_⟩
      intro b hb
      obtain ⟨i, hi, rfl⟩ := (mem_prefixList _ _).mp hb
      have hh := hp.2 i (by omega)
      exact ⟨hh.1, fun _ => hh.2⟩

end OMA.ProofOeisA083139R1H1

theorem OMA.solution : OMA.R_oeis_a083139_R1.H1 :=
  OMA.ProofOeisA083139R1H1.prove_h1

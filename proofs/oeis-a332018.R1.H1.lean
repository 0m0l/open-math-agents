import OMAReductions.R_oeis_a332018_R1

open OMA.S_oeis_a332018

private def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p = 0 then
      let (exponent, remainder) := strip p fuel (n / p)
      (exponent + 1, remainder)
    else (0, n)

private def raw (n : ℕ) : ℕ :=
  if n % 2 = 0 ∨ n % 3 = 0 then n else 5 * n + 1

private def checkedStep (n : ℕ) : Option ℕ :=
  let (e, u) := strip 2 32 (raw n)
  let (f, v) := strip 3 32 u
  if raw n = 2 ^ e * 3 ^ f * v ∧ v % 2 ≠ 0 ∧ v % 3 ≠ 0 then some v else none

private theorem remove_of_factors {n e f v : ℕ}
    (hn : n = 2 ^ e * 3 ^ f * v) (h2 : v % 2 ≠ 0) (h3 : v % 3 ≠ 0) :
    removeTwoThree n = v := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha : 2 ^ e * 3 ^ f ≠ 0 := by positivity
  have hv : v ≠ 0 := by omega
  have h2' : padicValNat 2 v = 0 :=
    padicValNat.eq_zero_of_not_dvd (mt Nat.dvd_iff_mod_eq_zero.mp h2)
  have h3' : padicValNat 3 v = 0 :=
    padicValNat.eq_zero_of_not_dvd (mt Nat.dvd_iff_mod_eq_zero.mp h3)
  have he : padicValNat 2 n = e := by
    rw [hn, padicValNat.mul ha hv, padicValNat_mul_pow_left e f (by decide), h2', Nat.add_zero]
  have hf : padicValNat 3 n = f := by
    rw [hn, padicValNat.mul ha hv, padicValNat_mul_pow_right e f (by decide), h3', Nat.add_zero]
  unfold removeTwoThree
  rw [he, hf, hn, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]

private theorem checkedStep_sound {n v : ℕ} (h : checkedStep n = some v) : a n = v := by
  unfold checkedStep at h
  obtain ⟨e, u, h2⟩ : ∃ e u, strip 2 32 (raw n) = (e, u) := ⟨_, _, rfl⟩
  obtain ⟨f, w, h3⟩ : ∃ f w, strip 3 32 u = (f, w) := ⟨_, _, rfl⟩
  rw [h2] at h
  change (if raw n = 2 ^ e * 3 ^ (strip 3 32 u).1 * (strip 3 32 u).2 ∧
    (strip 3 32 u).2 % 2 ≠ 0 ∧ (strip 3 32 u).2 % 3 ≠ 0 then
      some (strip 3 32 u).2 else none) = some v at h
  rw [h3] at h
  split at h
  next hv =>
    have hw := Option.some.inj h
    subst v
    have ha : a n = removeTwoThree (raw n) := by
      unfold a raw
      split <;> simp_all
    rw [ha]
    exact remove_of_factors hv.1 hv.2.1 hv.2.2
  next => contradiction

private def settles : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n => n == 1 || ((checkedStep n).any (settles fuel))

private theorem settles_sound (fuel n : ℕ) (h : settles fuel n = true) :
    ∃ k : ℕ, a^[k] n = 1 := by
  induction fuel generalizing n with
  | zero =>
    exact ⟨0, beq_iff_eq.mp h⟩
  | succ fuel ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0, beq_iff_eq.mp h⟩
    · cases hs : checkedStep n with
      | none => simp [hs] at h
      | some v =>
        have hv : a n = v := checkedStep_sound hs
        obtain ⟨k, hk⟩ := ih v (by simpa [hs] using h)
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply, hv]⟩

private theorem fixed : a 1 = 1 := checkedStep_sound (by decide : checkedStep 1 = some 1)

private def checkedBlock (b : ℕ) : Bool :=
  (List.range 100).all (fun i => settles 36 (100 * b + 1 + i))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b0 : checkedBlock 0 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b1 : checkedBlock 1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b2 : checkedBlock 2 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b3 : checkedBlock 3 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b4 : checkedBlock 4 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b5 : checkedBlock 5 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b6 : checkedBlock 6 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b7 : checkedBlock 7 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b8 : checkedBlock 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b9 : checkedBlock 9 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b10 : checkedBlock 10 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b11 : checkedBlock 11 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b12 : checkedBlock 12 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b13 : checkedBlock 13 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b14 : checkedBlock 14 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b15 : checkedBlock 15 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b16 : checkedBlock 16 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b17 : checkedBlock 17 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b18 : checkedBlock 18 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b19 : checkedBlock 19 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b20 : checkedBlock 20 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b21 : checkedBlock 21 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b22 : checkedBlock 22 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b23 : checkedBlock 23 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b24 : checkedBlock 24 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b25 : checkedBlock 25 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b26 : checkedBlock 26 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b27 : checkedBlock 27 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b28 : checkedBlock 28 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b29 : checkedBlock 29 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b30 : checkedBlock 30 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b31 : checkedBlock 31 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b32 : checkedBlock 32 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b33 : checkedBlock 33 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b34 : checkedBlock 34 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b35 : checkedBlock 35 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b36 : checkedBlock 36 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b37 : checkedBlock 37 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b38 : checkedBlock 38 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b39 : checkedBlock 39 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b40 : checkedBlock 40 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b41 : checkedBlock 41 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b42 : checkedBlock 42 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b43 : checkedBlock 43 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b44 : checkedBlock 44 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b45 : checkedBlock 45 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b46 : checkedBlock 46 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b47 : checkedBlock 47 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b48 : checkedBlock 48 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b49 : checkedBlock 49 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b50 : checkedBlock 50 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b51 : checkedBlock 51 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b52 : checkedBlock 52 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b53 : checkedBlock 53 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b54 : checkedBlock 54 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b55 : checkedBlock 55 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b56 : checkedBlock 56 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b57 : checkedBlock 57 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b58 : checkedBlock 58 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b59 : checkedBlock 59 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b60 : checkedBlock 60 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b61 : checkedBlock 61 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b62 : checkedBlock 62 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b63 : checkedBlock 63 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b64 : checkedBlock 64 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b65 : checkedBlock 65 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b66 : checkedBlock 66 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b67 : checkedBlock 67 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b68 : checkedBlock 68 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b69 : checkedBlock 69 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b70 : checkedBlock 70 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b71 : checkedBlock 71 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b72 : checkedBlock 72 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b73 : checkedBlock 73 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b74 : checkedBlock 74 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b75 : checkedBlock 75 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b76 : checkedBlock 76 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b77 : checkedBlock 77 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b78 : checkedBlock 78 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b79 : checkedBlock 79 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b80 : checkedBlock 80 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b81 : checkedBlock 81 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b82 : checkedBlock 82 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b83 : checkedBlock 83 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b84 : checkedBlock 84 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b85 : checkedBlock 85 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b86 : checkedBlock 86 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b87 : checkedBlock 87 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b88 : checkedBlock 88 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b89 : checkedBlock 89 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b90 : checkedBlock 90 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b91 : checkedBlock 91 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b92 : checkedBlock 92 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b93 : checkedBlock 93 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b94 : checkedBlock 94 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b95 : checkedBlock 95 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b96 : checkedBlock 96 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b97 : checkedBlock 97 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b98 : checkedBlock 98 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b99 : checkedBlock 99 = true := by decide

private theorem g0 (b : ℕ) (hl : 0 ≤ b) (hu : b ≤ 9) :
    checkedBlock b = true := by
  interval_cases b
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9

private theorem g1 (b : ℕ) (hl : 10 ≤ b) (hu : b ≤ 19) :
    checkedBlock b = true := by
  interval_cases b
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19

private theorem g2 (b : ℕ) (hl : 20 ≤ b) (hu : b ≤ 29) :
    checkedBlock b = true := by
  interval_cases b
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29

private theorem g3 (b : ℕ) (hl : 30 ≤ b) (hu : b ≤ 39) :
    checkedBlock b = true := by
  interval_cases b
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39

private theorem g4 (b : ℕ) (hl : 40 ≤ b) (hu : b ≤ 49) :
    checkedBlock b = true := by
  interval_cases b
  · exact b40
  · exact b41
  · exact b42
  · exact b43
  · exact b44
  · exact b45
  · exact b46
  · exact b47
  · exact b48
  · exact b49

private theorem g5 (b : ℕ) (hl : 50 ≤ b) (hu : b ≤ 59) :
    checkedBlock b = true := by
  interval_cases b
  · exact b50
  · exact b51
  · exact b52
  · exact b53
  · exact b54
  · exact b55
  · exact b56
  · exact b57
  · exact b58
  · exact b59

private theorem g6 (b : ℕ) (hl : 60 ≤ b) (hu : b ≤ 69) :
    checkedBlock b = true := by
  interval_cases b
  · exact b60
  · exact b61
  · exact b62
  · exact b63
  · exact b64
  · exact b65
  · exact b66
  · exact b67
  · exact b68
  · exact b69

private theorem g7 (b : ℕ) (hl : 70 ≤ b) (hu : b ≤ 79) :
    checkedBlock b = true := by
  interval_cases b
  · exact b70
  · exact b71
  · exact b72
  · exact b73
  · exact b74
  · exact b75
  · exact b76
  · exact b77
  · exact b78
  · exact b79

private theorem g8 (b : ℕ) (hl : 80 ≤ b) (hu : b ≤ 89) :
    checkedBlock b = true := by
  interval_cases b
  · exact b80
  · exact b81
  · exact b82
  · exact b83
  · exact b84
  · exact b85
  · exact b86
  · exact b87
  · exact b88
  · exact b89

private theorem g9 (b : ℕ) (hl : 90 ≤ b) (hu : b ≤ 99) :
    checkedBlock b = true := by
  interval_cases b
  · exact b90
  · exact b91
  · exact b92
  · exact b93
  · exact b94
  · exact b95
  · exact b96
  · exact b97
  · exact b98
  · exact b99

private theorem blocks (b : ℕ) (hb : b < 100) : checkedBlock b = true := by
  let g := b / 10
  have hg : g < 10 := by dsimp [g]; omega
  have hl : 10 * g ≤ b := by dsimp [g]; omega
  have hu : b ≤ 10 * g + 9 := by dsimp [g]; omega
  clear_value g
  interval_cases g
  · exact g0 b (by omega) (by omega)
  · exact g1 b (by omega) (by omega)
  · exact g2 b (by omega) (by omega)
  · exact g3 b (by omega) (by omega)
  · exact g4 b (by omega) (by omega)
  · exact g5 b (by omega) (by omega)
  · exact g6 b (by omega) (by omega)
  · exact g7 b (by omega) (by omega)
  · exact g8 b (by omega) (by omega)
  · exact g9 b (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a332018_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 100
  let i := (n - 1) % 100
  have hb : b < 100 := by dsimp [b]; omega
  have hi : i ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 100 * b + 1 + i = n := by dsimp [b, i]; omega
  have hv := List.all_eq_true.mp (blocks b hb) i hi
  change settles 36 (100 * b + 1 + i) = true at hv
  rw [he] at hv
  obtain ⟨k, hk⟩ := settles_sound 36 n hv
  exact ⟨k, 1, by decide, by rw [Function.iterate_succ_apply', hk, fixed]⟩

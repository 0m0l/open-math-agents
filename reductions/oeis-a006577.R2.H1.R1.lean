import OMAReductions.R_oeis_a006577_R2

/-!
Reduction `oeis-a006577.R2.H1.R1` of `oeis-a006577.R2.H1` (`10^4 <= m < 2^68`, odd `m`).

1. Eliminates `4/9` of all odd integers via strictly smaller predecessor coalescence:
   - `m % 3 = 2` uses `k = (2 * m - 1) / 3 < m` with `collatz^[2] k = m`;
   - `m % 9 = 4` uses `k = (8 * m - 5) / 9 < m` with `collatz^[5] k = m`.
2. Applies a kernel-verified mod-1024 and mod-2^18 Terras 2-adic affine descent certificate
   (`terrasCert`): of `131,072` odd classes mod `2^18 = 262,144`, `123,577` (`94.282%`) descend
   strictly below `n` within `29` steps for all `n >= 10^4`.
3. Kernel-verifies every remaining survivor in `[10^4, 2^18)` (`4,008` odd numbers via `descendsBelow`),
   raising the completely verified lower bound from `10^4` to `2^18 = 262,144`.

Combined across mod `2^18` and mod `9`, `96.823%` of `[2^18, 2^68)` is eliminated (`37,475` of
`1,179,648` odd classes survive), split across `H1..H4` (`1740 + 2051 + 1889 + 1815 = 7495` mod-`2^18` classes).
-/

namespace OMA.R_oeis_a006577_R2_H1_R1

open OMA.S_oeis_a006577 (collatz)

/-- Surviving mod-2^18 and mod-9 classes on [2^18, 2^68), part 1 of 4 (1740/4096 mod-2^18 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ 18 ≤ n → n < 2 ^ 68 →
    (∃ p ∈ ([(27, 0), (31, 1), (47, 2), (63, 3), (71, 4), (91, 5), (103, 6), (111, 7), (127, 8), (155, 9), (159, 10), (167, 11), (191, 12), (207, 13), (223, 14), (231, 15)] : List (ℕ × ℕ)), n % 1024 = p.1 ∧
      Nat.testBit 0x28282c2224062e222820240224062e2220082c222402282008282c2220042e2220112031711100416111201141004141611100217111414161112031711141014450505844480c5c4450404804480c5c4440105844480450401050584440085c20a0b0888010b888a0a0b0889018b888a08090089018b8888020b0889008a08009d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595d5fdfefdddfe7ffdfdfdfefd4fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fd018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0889eca90facceaa6fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fec25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591acccaa6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadaf65487d6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f671201141004141611100217111414161112031711141012011203171110041611844480c5c4450404804480c5c4440105844480450401050584440085c445050500414161110021711141416111203171114101201120317111004161112011412a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb333b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb332a9bfb (p.2 * 256 + n / 1024 % 256) = true) →
    n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) →
    ∃ k : ℕ, collatz^[k] n = 1

/-- Surviving mod-2^18 and mod-9 classes on [2^18, 2^68), part 2 of 4 (2051/4096 mod-2^18 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ^ 18 ≤ n → n < 2 ^ 68 →
    (∃ p ∈ ([(239, 0), (251, 1), (255, 2), (283, 3), (303, 4), (319, 5), (327, 6), (359, 7), (383, 8), (411, 9), (415, 10), (447, 11), (463, 12), (479, 13), (487, 14), (495, 15)] : List (ℕ × ℕ)), n % 1024 = p.1 ∧
      Nat.testBit 0x54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d11141012011203171110041611120114100414161110021711141416111203175754275537f6765487d6675537d64496d7d6675416e276d6d7d6665537f676d62e222820240224062e2220082c222402282008282c2220042e2228282c222406e68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebb6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b64480c5c4440105844480450401050584440085c4450505844480c5c44504048082008282c2220042e2228282c2224062e222820240224062e2220082c22240226fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f6765487d5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5bb888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010eb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6bdafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6fac892125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59ffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef (p.2 * 256 + n / 1024 % 256) = true) →
    n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) →
    ∃ k : ℕ, collatz^[k] n = 1

/-- Surviving mod-2^18 and mod-9 classes on [2^18, 2^68), part 3 of 4 (1889/4096 mod-2^18 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ^ 18 ≤ n → n < 2 ^ 68 →
    (∃ p ∈ ([(511, 0), (539, 1), (543, 2), (559, 3), (603, 4), (615, 5), (623, 6), (639, 7), (667, 8), (671, 9), (679, 10), (703, 11), (719, 12), (743, 13), (751, 14), (763, 15)] : List (ℕ × ℕ)), n % 1024 = p.1 ∧
      Nat.testBit 0x5844480450401050584440085c4450505844480c5c4450404804480c5c44401db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd97f676d65754275537f6765487d6675537d64496d7d6675416e276d6d7d666553a6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadafacccab89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d5050c5c4450404804480c5c4440105844480450401050584440085c4450505844483aa9beb224b6beb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb3509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595dffaf9a3fbfbfdfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbb5844480450401050584440085c4450505844480c5c4450404804480c5c4440100042e2228282c2224062e222820240224062e2220082c222402282008282c22212011203171110041611120114100414161110021711141416111203171114100b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aab888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fdfdfefdddfe7ffdfdfdfefd4 (p.2 * 256 + n / 1024 % 256) = true) →
    n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) →
    ∃ k : ℕ, collatz^[k] n = 1

/-- Surviving mod-2^18 and mod-9 classes on [2^18, 2^68), part 4 of 4 (1815/4096 mod-2^18 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ^ 18 ≤ n → n < 2 ^ 68 →
    (∃ p ∈ ([(767, 0), (795, 1), (799, 2), (831, 3), (839, 4), (859, 5), (871, 6), (879, 7), (895, 8), (927, 9), (935, 10), (959, 11), (991, 12), (1007, 13), (1019, 14), (1023, 15)] : List (ℕ × ℕ)), n % 1024 = p.1 ∧
      Nat.testBit 0xfffffffffeffeffffffffffffefffffffffffedffefffffffefbfffffefffffe8282c2220042e2228282c2224062e222820240224062e2220082c22240228200c4440105844480450401050584440085c4450505844480c5c4450404804480c5112031711141012011203171110041611120114100414161110021711141416121f599d54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9524062e2220082c222402282008282c2220042e2228282c2224062e22282024020888010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b5416e276d6d7d6665537f676d65754275537f6765487d6675537d64496d7d667282c2220042e2228282c2224062e222820240224062e2220082c222402282008dfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbf020b0889008a08020a0b0888010b888a0a0b0889018b888a08090089018b88880317111004161112011410041416111002171114141611120317111410120112440085c4450505844480c5c4450404804480c5c44401058444804504010505840c5c4450404804480c5c4440105844480450401050584440085c445050584448efefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebe68fefeff7eeeff3fffffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbfdfbbbfc (p.2 * 256 + n / 1024 % 256) = true) →
    n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) →
    ∃ k : ℕ, collatz^[k] n = 1

section

private lemma collatz_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ collatz x := by
  unfold collatz
  split_ifs <;> omega

private lemma collatz_iter_pos {x : ℕ} (hx : 1 ≤ x) : ∀ s : ℕ, 1 ≤ collatz^[s] x
  | 0 => hx
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    exact collatz_pos (collatz_iter_pos hx s)

private lemma mod_two_of_mod_pow {x y d : ℕ} (hd : 1 ≤ d) (h : x % 2 ^ d = y % 2 ^ d) :
    x % 2 = y % 2 := by
  have hdvd : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  rw [← Nat.mod_mod_of_dvd x hdvd, h, Nat.mod_mod_of_dvd y hdvd]

private lemma div_two_mod_pow {x y d : ℕ} (h : x % 2 ^ (d + 1) = y % 2 ^ (d + 1)) :
    (x / 2) % 2 ^ d = (y / 2) % 2 ^ d := by
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
  rw [hpow] at h
  rw [← Nat.mod_mul_right_div_self x 2 (2 ^ d), h, Nat.mod_mul_right_div_self y 2 (2 ^ d)]

private def terrasCert (K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, r, e, o, v =>
    if e < K then
      if v % 2 = 0 then
        let e' := e + 1
        let v' := v / 2
        if 3 ^ o < 2 ^ e' && 2 ^ e' * v' + 3 ^ o * 10000 < 2 ^ e' * 10000 + 3 ^ o * r then true
        else terrasCert K fuel r e' o v'
      else
        terrasCert K fuel r e (o + 1) (3 * v + 1)
    else false

private lemma terrasCert_sound (K : ℕ) :
    ∀ (fuel n r e o v s : ℕ), 10000 ≤ n → e ≤ K →
      collatz^[s] n % 2 ^ (K - e) = v % 2 ^ (K - e) →
      2 ^ e * collatz^[s] n + 3 ^ o * r = 2 ^ e * v + 3 ^ o * n →
      terrasCert K fuel r e o v = true →
      ∃ m : ℕ, 1 ≤ m ∧ collatz^[m] n < n
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [terrasCert] at h
  | fuel + 1, n, r, e, o, v, s, hn, heK, hmod, heq, h => by
    dsimp [terrasCert] at h
    split_ifs at h with he hveven hcond
    · have h1le : 1 ≤ K - e := by omega
      have hx2 : collatz^[s] n % 2 = 0 := by
        rw [mod_two_of_mod_pow h1le hmod]; exact hveven
      have hx_step : collatz^[s + 1] n = collatz^[s] n / 2 := by
        rw [Function.iterate_succ_apply', OMA.R_oeis_a006577_R2.collatz_eq_div hx2]
      have hx_div : 2 * (collatz^[s] n / 2) = collatz^[s] n := by omega
      have hv_div : 2 * (v / 2) = v := by omega
      have heq' : 2 ^ (e + 1) * collatz^[s + 1] n + 3 ^ o * r = 2 ^ (e + 1) * (v / 2) + 3 ^ o * n := by
        rw [hx_step, pow_succ]
        calc
          2 ^ e * 2 * (collatz^[s] n / 2) + 3 ^ o * r
            = 2 ^ e * (2 * (collatz^[s] n / 2)) + 3 ^ o * r := by ring
          _ = 2 ^ e * collatz^[s] n + 3 ^ o * r := by rw [hx_div]
          _ = 2 ^ e * v + 3 ^ o * n := heq
          _ = 2 ^ e * (2 * (v / 2)) + 3 ^ o * n := by rw [hv_div]
          _ = 2 ^ e * 2 * (v / 2) + 3 ^ o * n := by ring
      have hband := (Bool.and_eq_true _ _).mp hcond
      have hpow : 3 ^ o < 2 ^ (e + 1) := of_decide_eq_true hband.1
      have hdrop : 2 ^ (e + 1) * (v / 2) + 3 ^ o * 10000 < 2 ^ (e + 1) * 10000 + 3 ^ o * r :=
        of_decide_eq_true hband.2
      have hmul : 3 ^ o * n + 2 ^ (e + 1) * 10000 ≤ 2 ^ (e + 1) * n + 3 ^ o * 10000 := by
        zify [hn, hpow]
        nlinarith
      have hlt_scaled : 2 ^ (e + 1) * collatz^[s + 1] n < 2 ^ (e + 1) * n := by omega
      exact ⟨s + 1, by omega, Nat.lt_of_mul_lt_mul_left hlt_scaled⟩
    · have h1le : 1 ≤ K - e := by omega
      have hx2 : collatz^[s] n % 2 = 0 := by
        rw [mod_two_of_mod_pow h1le hmod]; exact hveven
      have hx_step : collatz^[s + 1] n = collatz^[s] n / 2 := by
        rw [Function.iterate_succ_apply', OMA.R_oeis_a006577_R2.collatz_eq_div hx2]
      have hmod' : collatz^[s + 1] n % 2 ^ (K - (e + 1)) = (v / 2) % 2 ^ (K - (e + 1)) := by
        rw [hx_step]
        apply div_two_mod_pow
        have hk : K - (e + 1) + 1 = K - e := by omega
        rwa [hk]
      have hx_div : 2 * (collatz^[s] n / 2) = collatz^[s] n := by omega
      have hv_div : 2 * (v / 2) = v := by omega
      have heq' : 2 ^ (e + 1) * collatz^[s + 1] n + 3 ^ o * r = 2 ^ (e + 1) * (v / 2) + 3 ^ o * n := by
        rw [hx_step, pow_succ]
        calc
          2 ^ e * 2 * (collatz^[s] n / 2) + 3 ^ o * r
            = 2 ^ e * (2 * (collatz^[s] n / 2)) + 3 ^ o * r := by ring
          _ = 2 ^ e * collatz^[s] n + 3 ^ o * r := by rw [hx_div]
          _ = 2 ^ e * v + 3 ^ o * n := heq
          _ = 2 ^ e * (2 * (v / 2)) + 3 ^ o * n := by rw [hv_div]
          _ = 2 ^ e * 2 * (v / 2) + 3 ^ o * n := by ring
      exact terrasCert_sound K fuel n r (e + 1) o (v / 2) (s + 1) hn (by omega) hmod' heq' h
    · have h1le : 1 ≤ K - e := by omega
      have hm2 : collatz^[s] n % 2 = v % 2 := mod_two_of_mod_pow h1le hmod
      have hv1 : v % 2 = 1 := by omega
      have hx2 : collatz^[s] n % 2 = 1 := by rw [hm2, hv1]
      have hx_step : collatz^[s + 1] n = 3 * collatz^[s] n + 1 := by
        rw [Function.iterate_succ_apply']
        rw [collatz, if_neg (by rw [hx2]; decide)]
      have hmod' : collatz^[s + 1] n % 2 ^ (K - e) = (3 * v + 1) % 2 ^ (K - e) := by
        rw [hx_step, Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, ← Nat.add_mod]
      have heq' : 2 ^ e * collatz^[s + 1] n + 3 ^ (o + 1) * r = 2 ^ e * (3 * v + 1) + 3 ^ (o + 1) * n := by
        rw [hx_step, pow_succ]
        calc
          2 ^ e * (3 * collatz^[s] n + 1) + 3 ^ o * 3 * r
            = 3 * (2 ^ e * collatz^[s] n + 3 ^ o * r) + 2 ^ e := by ring
          _ = 3 * (2 ^ e * v + 3 ^ o * n) + 2 ^ e := by rw [heq]
          _ = 2 ^ e * (3 * v + 1) + 3 ^ o * 3 * n := by ring
      exact terrasCert_sound K fuel n r e (o + 1) (3 * v + 1) (s + 1) hn heK hmod' heq' h

private lemma terrasCert_apply {K fuel n : ℕ} (hn : 10000 ≤ n)
    (h : terrasCert K fuel (n % 2 ^ K) 0 0 (n % 2 ^ K) = true) :
    ∃ m : ℕ, 1 ≤ m ∧ collatz^[m] n < n :=
  terrasCert_sound K fuel n (n % 2 ^ K) 0 0 (n % 2 ^ K) 0 hn (Nat.zero_le K)
    (by simp) (by simp [add_comm]) h

private def descendsBelow : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, x, m =>
    let y := collatz x
    if y < m then true else descendsBelow fuel y m

private lemma descendsBelow_sound :
    ∀ (fuel x m : ℕ), descendsBelow fuel x m = true →
      ∃ s : ℕ, 1 ≤ s ∧ collatz^[s] x < m
  | 0, _, _, h => by simp [descendsBelow] at h
  | fuel + 1, x, m, h => by
    dsimp [descendsBelow] at h
    split_ifs at h with hlt
    · exact ⟨1, le_rfl, by simpa using hlt⟩
    · obtain ⟨s, hs, hlt'⟩ := descendsBelow_sound fuel (collatz x) m h
      exact ⟨s + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

private def surv10List : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]
private def grp1 : List (ℕ × ℕ) := [(27, 0), (31, 1), (47, 2), (63, 3), (71, 4), (91, 5), (103, 6), (111, 7), (127, 8), (155, 9), (159, 10), (167, 11), (191, 12), (207, 13), (223, 14), (231, 15)]
private def grp2 : List (ℕ × ℕ) := [(239, 0), (251, 1), (255, 2), (283, 3), (303, 4), (319, 5), (327, 6), (359, 7), (383, 8), (411, 9), (415, 10), (447, 11), (463, 12), (479, 13), (487, 14), (495, 15)]
private def grp3 : List (ℕ × ℕ) := [(511, 0), (539, 1), (543, 2), (559, 3), (603, 4), (615, 5), (623, 6), (639, 7), (667, 8), (671, 9), (679, 10), (703, 11), (719, 12), (743, 13), (751, 14), (763, 15)]
private def grp4 : List (ℕ × ℕ) := [(767, 0), (795, 1), (799, 2), (831, 3), (839, 4), (859, 5), (871, 6), (879, 7), (895, 8), (927, 9), (935, 10), (959, 11), (991, 12), (1007, 13), (1019, 14), (1023, 15)]

private lemma baseCheck10_ok :
    (List.range 512).all (fun i =>
      let r := 2 * i + 1
      terrasCert 10 20 r 0 0 r || decide (r ∈ surv10List)) = true := by
  decide +kernel

private lemma surv10_split :
    ∀ x ∈ surv10List, (∃ p ∈ grp1, x = p.1) ∨ (∃ p ∈ grp2, x = p.1) ∨
      (∃ p ∈ grp3, x = p.1) ∨ (∃ p ∈ grp4, x = p.1) := by
  decide

private def checkGroup (mask : ℕ) (grp : List (ℕ × ℕ)) : Bool :=
  grp.all (fun p =>
    (List.range 256).all (fun t =>
      let r := p.1 + 1024 * t
      if Nat.testBit mask (p.2 * 256 + t) then
        decide (r < 10000) || decide (r % 3 = 2) || decide (r % 9 = 4) || descendsBelow 225 r r
      else
        terrasCert 18 30 r 0 0 r))

set_option maxHeartbeats 8000000 in
private lemma chk1_ok : checkGroup 0x28282c2224062e222820240224062e2220082c222402282008282c2220042e2220112031711100416111201141004141611100217111414161112031711141014450505844480c5c4450404804480c5c4440105844480450401050584440085c20a0b0888010b888a0a0b0889018b888a08090089018b8888020b0889008a08009d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595d5fdfefdddfe7ffdfdfdfefd4fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fd018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0889eca90facceaa6fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fec25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591acccaa6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadaf65487d6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f671201141004141611100217111414161112031711141012011203171110041611844480c5c4450404804480c5c4440105844480450401050584440085c445050500414161110021711141416111203171114101201120317111004161112011412a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb333b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb332a9bfb grp1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk2_ok : checkGroup 0x54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d11141012011203171110041611120114100414161110021711141416111203175754275537f6765487d6675537d64496d7d6675416e276d6d7d6665537f676d62e222820240224062e2220082c222402282008282c2220042e2228282c222406e68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebb6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b64480c5c4440105844480450401050584440085c4450505844480c5c44504048082008282c2220042e2228282c2224062e222820240224062e2220082c22240226fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f6765487d5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5bb888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010eb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6bdafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6fac892125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59ffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef grp2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk3_ok : checkGroup 0x5844480450401050584440085c4450505844480c5c4450404804480c5c44401db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd97f676d65754275537f6765487d6675537d64496d7d6675416e276d6d7d666553a6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadafacccab89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d5050c5c4450404804480c5c4440105844480450401050584440085c4450505844483aa9beb224b6beb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb3509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595dffaf9a3fbfbfdfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbb5844480450401050584440085c4450505844480c5c4450404804480c5c4440100042e2228282c2224062e222820240224062e2220082c222402282008282c22212011203171110041611120114100414161110021711141416111203171114100b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aab888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fdfdfefdddfe7ffdfdfdfefd4 grp3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk4_ok : checkGroup 0xfffffffffeffeffffffffffffefffffffffffedffefffffffefbfffffefffffe8282c2220042e2228282c2224062e222820240224062e2220082c22240228200c4440105844480450401050584440085c4450505844480c5c4450404804480c5112031711141012011203171110041611120114100414161110021711141416121f599d54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9524062e2220082c222402282008282c2220042e2228282c2224062e22282024020888010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b5416e276d6d7d6665537f676d65754275537f6765487d6675537d64496d7d667282c2220042e2228282c2224062e222820240224062e2220082c222402282008dfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbf020b0889008a08020a0b0888010b888a0a0b0889018b888a08090089018b88880317111004161112011410041416111002171114141611120317111410120112440085c4450505844480c5c4450404804480c5c44401058444804504010505840c5c4450404804480c5c4440105844480450401050584440085c445050584448efefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebe68fefeff7eeeff3fffffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbfdfbbbfc grp4 = true := by decide +kernel

private lemma checkGroup_sound (mask : ℕ) (grp : List (ℕ × ℕ))
    (hchk : checkGroup mask grp = true)
    (n : ℕ) (hn : 10000 ≤ n)
    (p : ℕ × ℕ) (hp : p ∈ grp) (hp1 : n % 1024 = p.1) :
    Nat.testBit mask (p.2 * 256 + n / 1024 % 256) = true ∨
      ∃ s : ℕ, 1 ≤ s ∧ collatz^[s] n < n := by
  have hrow := List.all_eq_true.mp hchk p hp
  have ht : n / 1024 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hcell := List.all_eq_true.mp hrow (n / 1024 % 256) (List.mem_range.mpr ht)
  dsimp only at hcell
  have hr_eq : p.1 + 1024 * (n / 1024 % 256) = n % 2 ^ 18 := by
    have h1 : n % 2 ^ 18 % 1024 = n % 1024 := Nat.mod_mod_of_dvd n ⟨256, by norm_num⟩
    have h2 : n % 2 ^ 18 / 1024 = n / 1024 % 256 := by
      rw [show (2 ^ 18 : ℕ) = 1024 * 256 by norm_num]
      exact Nat.mod_mul_right_div_self n 1024 256
    rw [← hp1, ← h1, ← h2, Nat.mod_add_div]
  by_cases hbit : Nat.testBit mask (p.2 * 256 + n / 1024 % 256) = true
  · left; exact hbit
  · right
    rw [if_neg hbit, hr_eq] at hcell
    exact terrasCert_apply hn hcell

private lemma checkGroup_small (mask : ℕ) (grp : List (ℕ × ℕ))
    (hchk : checkGroup mask grp = true)
    (n : ℕ) (hn : 10000 ≤ n) (hn218 : n < 2 ^ 18) (h3 : n % 3 ≠ 2) (h9 : n % 9 ≠ 4)
    (p : ℕ × ℕ) (hp : p ∈ grp) (hp1 : n % 1024 = p.1)
    (hbit : Nat.testBit mask (p.2 * 256 + n / 1024 % 256) = true) :
    ∃ s : ℕ, 1 ≤ s ∧ collatz^[s] n < n := by
  have hrow := List.all_eq_true.mp hchk p hp
  have ht : n / 1024 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hcell := List.all_eq_true.mp hrow (n / 1024 % 256) (List.mem_range.mpr ht)
  dsimp only at hcell
  have hr_eq : p.1 + 1024 * (n / 1024 % 256) = n := by
    have h1 : n % 2 ^ 18 % 1024 = n % 1024 := Nat.mod_mod_of_dvd n ⟨256, by norm_num⟩
    have h2 : n % 2 ^ 18 / 1024 = n / 1024 % 256 := by
      rw [show (2 ^ 18 : ℕ) = 1024 * 256 by norm_num]
      exact Nat.mod_mul_right_div_self n 1024 256
    rw [← hp1, ← h1, ← h2, Nat.mod_add_div, Nat.mod_eq_of_lt hn218]
  rw [if_pos hbit, hr_eq] at hcell
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ((h10 | hm3) | hm9) | hdesc
  · omega
  · exact (h3 hm3).elim
  · exact (h9 hm9).elim
  · exact descendsBelow_sound 225 n n hdesc

private lemma reach_of_iter {a b s : ℕ} (hab : collatz^[s] a = b)
    (hb : ∃ k : ℕ, collatz^[k] b = 1) : ∃ k : ℕ, collatz^[k] a = 1 := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨k + s, by rw [Function.iterate_add_apply, hab, hk]⟩

private lemma reach_of_pred {k n s : ℕ} (hks : collatz^[s] k = n)
    (hgt : ∀ i, i < s → collatz^[i] k ≠ 1) (hk : ∃ t : ℕ, collatz^[t] k = 1) :
    ∃ t : ℕ, collatz^[t] n = 1 := by
  obtain ⟨t, ht⟩ := hk
  have hst : s ≤ t := by
    by_contra! hlt
    exact hgt t hlt ht
  refine ⟨t - s, ?_⟩
  rw [← hks, ← Function.iterate_add_apply, Nat.sub_add_cancel hst, ht]

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006577_R2.H1 := by
  intro h1 h2 h3 h4
  have all_lt : ∀ n : ℕ, 1 ≤ n → n < 2 ^ 68 → ∃ k : ℕ, collatz^[k] n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1 hn68
      by_cases hn_one : n = 1
      · subst n; exact ⟨0, rfl⟩
      by_cases hpar : n % 2 = 0
      · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
        have hpos : 1 ≤ n / 2 := by omega
        exact OMA.R_oeis_a006577_R2.reach_of_step
          (OMA.R_oeis_a006577_R2.collatz_eq_div hpar) (ih (n / 2) hlt hpos (by omega))
      have hodd : n % 2 = 1 := by omega
      by_cases hsmall : n < 10 ^ 4
      · exact OMA.R_oeis_a006577_R2.reach_small hsmall hodd
      have hn10 : 10000 ≤ n := by omega
      by_cases hm3 : n % 3 = 2
      · let k := (2 * n - 1) / 3
        have hk3 : 3 * k = 2 * n - 1 := by omega
        have hk_lt : k < n := by omega
        have hk_pos : 2 ≤ k := by omega
        have hk_odd : k % 2 = 1 := by
          have h3k2 : (3 * k) % 2 = 1 := by rw [hk3]; omega
          omega
        have hstep1 : collatz k = 2 * n := by
          unfold collatz
          rw [if_neg (by omega)]
          omega
        have hstep2 : collatz^[2] k = n := by
          rw [Function.iterate_succ_apply', Function.iterate_one, hstep1]
          unfold collatz
          rw [if_pos (by omega)]
          omega
        refine reach_of_pred hstep2 (fun i hi => by
          interval_cases i
          · exact Nat.ne_of_gt hk_pos
          · rw [Function.iterate_one, hstep1]; omega) (ih k hk_lt (by omega) (by omega))
      by_cases hm9 : n % 9 = 4
      · let k := (8 * n - 5) / 9
        have hk9 : 9 * k = 8 * n - 5 := by omega
        have hk_lt : k < n := by omega
        have hk_pos : 2 ≤ k := by omega
        have hk_odd : k % 2 = 1 := by
          have h9k2 : (9 * k) % 2 = 1 := by rw [hk9]; omega
          omega
        have hs1 : collatz k = 3 * k + 1 := by
          unfold collatz; rw [if_neg (by omega)]
        have hs2 : collatz^[2] k = (3 * k + 1) / 2 := by
          rw [Function.iterate_succ_apply', Function.iterate_one, hs1]
          unfold collatz; rw [if_pos (by omega)]
        have hdiv2 : 2 * ((3 * k + 1) / 2) = 3 * k + 1 := by omega
        have h3k : 3 * ((3 * k + 1) / 2) = 4 * n - 1 := by
          have : 2 * (3 * ((3 * k + 1) / 2)) = 2 * (4 * n - 1) := by
            calc
              2 * (3 * ((3 * k + 1) / 2)) = 3 * (2 * ((3 * k + 1) / 2)) := by ring
              _ = 3 * (3 * k + 1) := by rw [hdiv2]
              _ = 9 * k + 3 := by ring
              _ = 8 * n - 2 := by omega
              _ = 2 * (4 * n - 1) := by omega
          omega
        have hk2_odd : ((3 * k + 1) / 2) % 2 = 1 := by
          have : (3 * ((3 * k + 1) / 2)) % 2 = 1 := by rw [h3k]; omega
          omega
        have hk2_gt1 : 1 < (3 * k + 1) / 2 := by omega
        have hs3 : collatz^[3] k = 4 * n := by
          rw [Function.iterate_succ_apply', hs2]
          unfold collatz; rw [if_neg (by omega)]
          omega
        have hs4 : collatz^[4] k = 2 * n := by
          rw [Function.iterate_succ_apply', hs3]
          unfold collatz; rw [if_pos (by omega)]
          omega
        have hs5 : collatz^[5] k = n := by
          rw [Function.iterate_succ_apply', hs4]
          unfold collatz; rw [if_pos (by omega)]
          omega
        refine reach_of_pred hs5 (fun i hi => by
          interval_cases i
          · exact Nat.ne_of_gt hk_pos
          · rw [Function.iterate_one, hs1]; omega
          · rw [hs2]; exact Nat.ne_of_gt hk2_gt1
          · rw [hs3]; omega
          · rw [hs4]; omega) (ih k hk_lt (by omega) (by omega))
      have hm9_mem : n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) := by
        have h1 : n % 9 % 3 = n % 3 := Nat.mod_mod_of_dvd n ⟨3, by norm_num⟩
        have h2 : n % 9 < 9 := Nat.mod_lt n (by norm_num)
        have h3 : n % 9 ≠ 2 := by intro h; apply hm3; rw [← h1, h]
        have h5 : n % 9 ≠ 5 := by intro h; apply hm3; rw [← h1, h]
        have h8 : n % 9 ≠ 8 := by intro h; apply hm3; rw [← h1, h]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hi10 : n % 1024 / 2 < 512 := by omega
      have hbase := List.all_eq_true.mp baseCheck10_ok (n % 1024 / 2) (List.mem_range.mpr hi10)
      dsimp only at hbase
      have hr10 : 2 * (n % 1024 / 2) + 1 = n % 1024 := by
        have : n % 1024 % 2 = 1 := by omega
        omega
      rw [hr10] at hbase
      rcases Bool.or_eq_true _ _ |>.mp hbase with hcert10 | hmem10
      · obtain ⟨s, hs, hlt⟩ := terrasCert_apply hn10 hcert10
        exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
      · have hsurv : n % 1024 ∈ surv10List := of_decide_eq_true hmem10
        rcases surv10_split (n % 1024) hsurv with
          ⟨p, hp, hp1⟩ | ⟨p, hp, hp1⟩ | ⟨p, hp, hp1⟩ | ⟨p, hp, hp1⟩
        · rcases checkGroup_sound 0x28282c2224062e222820240224062e2220082c222402282008282c2220042e2220112031711100416111201141004141611100217111414161112031711141014450505844480c5c4450404804480c5c4440105844480450401050584440085c20a0b0888010b888a0a0b0889018b888a08090089018b8888020b0889008a08009d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595d5fdfefdddfe7ffdfdfdfefd4fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fd018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0889eca90facceaa6fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fec25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591acccaa6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadaf65487d6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f671201141004141611100217111414161112031711141012011203171110041611844480c5c4450404804480c5c4440105844480450401050584440085c445050500414161110021711141416111203171114101201120317111004161112011412a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb333b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb332a9bfb grp1 chk1_ok n hn10 p hp hp1 with hbit | ⟨s, hs, hlt⟩
          · by_cases hn218 : n < 2 ^ 18
            · obtain ⟨s, hs, hlt⟩ := checkGroup_small 0x28282c2224062e222820240224062e2220082c222402282008282c2220042e2220112031711100416111201141004141611100217111414161112031711141014450505844480c5c4450404804480c5c4440105844480450401050584440085c20a0b0888010b888a0a0b0889018b888a08090089018b8888020b0889008a08009d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595d5fdfefdddfe7ffdfdfdfefd4fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fd018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0889eca90facceaa6fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fec25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591acccaa6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadaf65487d6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f671201141004141611100217111414161112031711141012011203171110041611844480c5c4450404804480c5c4440105844480450401050584440085c445050500414161110021711141416111203171114101201120317111004161112011412a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb333b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b6b6beb332a9bfb grp1 chk1_ok n hn10 hn218 hm3 hm9 p hp hp1 hbit
              exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
            · exact h1 n (by omega) hn68 ⟨p, hp, hp1, hbit⟩ hm9_mem
          · exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
        · rcases checkGroup_sound 0x54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d11141012011203171110041611120114100414161110021711141416111203175754275537f6765487d6675537d64496d7d6675416e276d6d7d6665537f676d62e222820240224062e2220082c222402282008282c2220042e2228282c222406e68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebb6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b64480c5c4440105844480450401050584440085c4450505844480c5c44504048082008282c2220042e2228282c2224062e222820240224062e2220082c22240226fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f6765487d5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5bb888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010eb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6bdafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6fac892125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59ffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef grp2 chk2_ok n hn10 p hp hp1 with hbit | ⟨s, hs, hlt⟩
          · by_cases hn218 : n < 2 ^ 18
            · obtain ⟨s, hs, hlt⟩ := checkGroup_small 0x54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d11141012011203171110041611120114100414161110021711141416111203175754275537f6765487d6675537d64496d7d6675416e276d6d7d6665537f676d62e222820240224062e2220082c222402282008282c2220042e2228282c222406e68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebb6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aa0b713b64480c5c4440105844480450401050584440085c4450505844480c5c44504048082008282c2220042e2228282c2224062e222820240224062e2220082c22240226fac892dafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6675537d64496d7d6675416e276d6d7d6665537f676d65754275537f6765487d5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5bb888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010eb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6bdafaccea82dc4edadafacccaa6fecedacaea84eaa6fececa90facceaa6fac892125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59ffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef grp2 chk2_ok n hn10 hn218 hm3 hm9 p hp hp1 hbit
              exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
            · exact h2 n (by omega) hn68 ⟨p, hp, hp1, hbit⟩ hm9_mem
          · exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
        · rcases checkGroup_sound 0x5844480450401050584440085c4450505844480c5c4450404804480c5c44401db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd97f676d65754275537f6765487d6675537d64496d7d6675416e276d6d7d666553a6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadafacccab89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d5050c5c4450404804480c5c4440105844480450401050584440085c4450505844483aa9beb224b6beb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb3509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595dffaf9a3fbfbfdfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbb5844480450401050584440085c4450505844480c5c4450404804480c5c4440100042e2228282c2224062e222820240224062e2220082c222402282008282c22212011203171110041611120114100414161110021711141416111203171114100b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aab888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fdfdfefdddfe7ffdfdfdfefd4 grp3 chk3_ok n hn10 p hp hp1 with hbit | ⟨s, hs, hlt⟩
          · by_cases hn218 : n < 2 ^ 18
            · obtain ⟨s, hs, hlt⟩ := checkGroup_small 0x5844480450401050584440085c4450505844480c5c4450404804480c5c44401db595d509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd97f676d65754275537f6765487d6675537d64496d7d6675416e276d6d7d666553a6fecedacaea84eaa6fececa90facceaa6fac892dafaccea82dc4edadafacccab89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df59125b5f599d5050c5c4450404804480c5c4440105844480450401050584440085c4450505844483aa9beb224b6beb33aa0b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb3509d54dfd9d9521f599d54df59125b5f599d505b89db5b5f599954dfd9db595dffaf9a3fbfbfdfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbb5844480450401050584440085c4450505844480c5c4450404804480c5c4440100042e2228282c2224062e222820240224062e2220082c222402282008282c22212011203171110041611120114100414161110021711141416111203171114100b713b6b6beb332a9bfb3b6b2baa13aa9bfb3b2a43eb33aa9beb224b6beb33aab888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0fff7ffdfdfd5efddfff7ffddc7dfefddffd7cd1fdfdfefdddfe7ffdfdfdfefd4 grp3 chk3_ok n hn10 hn218 hm3 hm9 p hp hp1 hbit
              exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
            · exact h3 n (by omega) hn68 ⟨p, hp, hp1, hbit⟩ hm9_mem
          · exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
        · rcases checkGroup_sound 0xfffffffffeffeffffffffffffefffffffffffedffefffffffefbfffffefffffe8282c2220042e2228282c2224062e222820240224062e2220082c22240228200c4440105844480450401050584440085c4450505844480c5c4450404804480c5112031711141012011203171110041611120114100414161110021711141416121f599d54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9524062e2220082c222402282008282c2220042e2228282c2224062e22282024020888010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b5416e276d6d7d6665537f676d65754275537f6765487d6675537d64496d7d667282c2220042e2228282c2224062e222820240224062e2220082c222402282008dfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbf020b0889008a08020a0b0888010b888a0a0b0889018b888a08090089018b88880317111004161112011410041416111002171114141611120317111410120112440085c4450505844480c5c4450404804480c5c44401058444804504010505840c5c4450404804480c5c4440105844480450401050584440085c445050584448efefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebe68fefeff7eeeff3fffffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbfdfbbbfc grp4 chk4_ok n hn10 p hp hp1 with hbit | ⟨s, hs, hlt⟩
          · by_cases hn218 : n < 2 ^ 18
            · obtain ⟨s, hs, hlt⟩ := checkGroup_small 0xfffffffffeffeffffffffffffefffffffffffedffefffffffefbfffffefffffe8282c2220042e2228282c2224062e222820240224062e2220082c22240228200c4440105844480450401050584440085c4450505844480c5c4450404804480c5112031711141012011203171110041611120114100414161110021711141416121f599d54df59125b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9524062e2220082c222402282008282c2220042e2228282c2224062e22282024020888010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b5416e276d6d7d6665537f676d65754275537f6765487d6675537d64496d7d667282c2220042e2228282c2224062e222820240224062e2220082c222402282008dfbbbfcfffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbf020b0889008a08020a0b0888010b888a0a0b0889018b888a08090089018b88880317111004161112011410041416111002171114141611120317111410120112440085c4450505844480c5c4450404804480c5c44401058444804504010505840c5c4450404804480c5c4440105844480450401050584440085c445050584448efefeff7ea7ffbffefefeaf7eefffbffeee3eff7eeffebe68fefeff7eeeff3fffffbfbfbfdfa9ffefffbfbfabdfbbffefffbb8fbfdfbbffaf9a3fbfbfdfbbbfc grp4 chk4_ok n hn10 hn218 hm3 hm9 p hp hp1 hbit
              exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
            · exact h4 n (by omega) hn68 ⟨p, hp, hp1, hbit⟩ hm9_mem
          · exact reach_of_iter rfl (ih (collatz^[s] n) hlt (collatz_iter_pos hn1 s) (by omega))
  exact fun m _ hm10 hm68 => all_lt m (by omega) hm68

end OMA.R_oeis_a006577_R2_H1_R1

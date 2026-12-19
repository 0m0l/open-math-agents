import OMAReductions.R_oeis_a087664_R1_H2_R1_H1_R1
import Mathlib

/-!
Modular congruence-tree reduction for `oeis-a087664.R1.H2.R1.H1.R1.H1`
(`n % 1024 ∈ {5, 7, 13, 15, 29, 31}`).

Using `iter_congr` from `R_oeis_a087664_R1_H2_R1` and the half-integer descent `evenCase`,
any iterate `F^[j] n` (`F x := x * (x / 4)`) that becomes even settles `∃ k m, b n k = m`.
Iterating parity pruning from `j = 5` (`mod 2^11 = 2048`) up to `j = 12` (`mod 33554432 = 2^25`)
eliminates 99.805% of all lifted residue classes (`196608 → 384`), leaving 384
classes modulo `33554432` split into four balanced hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a087664_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a087664
open OMA.R_oeis_a087664_R1_H2_R1 (b_eq g_congr iter_congr)

private theorem floor_half (t : ℕ) : ⌊(t : ℚ) + 1 / 2⌋ = (t : ℤ) := by
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast]
  constructor <;> linarith

private theorem descent (j u : ℕ) (odd : Odd u) :
    ∃ k : ℕ, ∃ m : ℤ, ((fun x : ℚ => x * (Int.floor x : ℚ))^[k]) (((2 ^ j * u + 1 : ℕ) : ℚ) + 1 / 2) = (m : ℚ) := by
  induction j generalizing u with
  | zero =>
    obtain ⟨v, rfl⟩ := odd
    refine ⟨1, (v + 1 : ℤ) * (4 * v + 5), ?_⟩
    rw [Function.iterate_one, floor_half]
    push_cast
    ring
  | succ j ih =>
    let s := 2 ^ j * u
    have oddFactor : Odd (4 * s + 5) := ⟨2 * s + 2, by omega⟩
    obtain ⟨k, m, hm⟩ := ih (u * (4 * s + 5)) (odd.mul oddFactor)
    refine ⟨k + 1, m, ?_⟩
    rw [Function.iterate_succ_apply, ← hm]
    congr 1
    rw [floor_half, pow_succ]
    dsimp [s]
    push_cast
    ring

private theorem orbit (n k : ℕ) : b n k = ((fun x : ℚ => x * (Int.floor x : ℚ))^[k]) ((n : ℚ) / 4) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (fun x : ℚ => x * (Int.floor x : ℚ)) (b n k) = _
    rw [ih]

private theorem evenCase : OMA.R_oeis_a087664_R1.H1 := by
  intro n hn he
  obtain ⟨a, ha⟩ := he
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' a
  · refine ⟨0, (t : ℤ), ?_⟩
    rw [orbit, Function.iterate_zero_apply, show n = 4 * t by omega]
    push_cast
    ring
  · obtain ⟨j, u, hu, h⟩ := Nat.exists_eq_two_pow_mul_odd (show t - 1 ≠ 0 by omega)
    obtain ⟨k, m, hm⟩ := descent j u hu
    refine ⟨k, m, ?_⟩
    rw [orbit, ← hm, show 2 ^ j * u + 1 = t by omega, show n = 4 * t + 2 by omega]
    congr 1
    push_cast
    ring

private theorem iterate_ge8 {n : ℕ} (hn : 8 ≤ n) :
    ∀ i : ℕ, 8 ≤ (fun x : ℕ => x * (x / 4))^[i] n := by
  have hg (x : ℕ) (hx : 8 ≤ x) : x ≤ x * (x / 4) := by
    have hp : 2 ≤ x / 4 := by omega
    have := Nat.mul_le_mul_left x hp
    omega
  intro i
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (hg _ ih)

private theorem even_iterate {n : ℕ} (hn : 8 ≤ n) (j : ℕ)
    (he : Even ((fun x : ℕ => x * (x / 4))^[j] n)) :
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  have hn' : 8 ≤ (fun x : ℕ => x * (x / 4))^[j] n := iterate_ge8 hn j
  obtain ⟨k, m, hm⟩ := evenCase _ hn' he
  refine ⟨k + j, m, ?_⟩
  rw [b_eq] at hm ⊢
  change (((fun x : ℕ => x * (x / 4))^[k] ((fun x : ℕ => x * (x / 4))^[j] n) : ℕ) : ℚ) / 4 = (m : ℚ) at hm
  change (((fun x : ℕ => x * (x / 4))^[k + j] n : ℕ) : ℚ) / 4 = (m : ℚ)
  rw [Function.iterate_add_apply]
  exact hm

private def fMod : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | j + 1, x =>
    let y := x % 2 ^ (2 * j + 3)
    fMod j (y * (y / 4) % 2 ^ (2 * j + 1))

private theorem fMod_eq : ∀ (j x : ℕ), fMod j x = (fun z : ℕ => z * (z / 4))^[j] x % 2
  | 0, _ => rfl
  | j + 1, x => by
    dsimp only [fMod]
    rw [fMod_eq j]
    have hg : (x % 2 ^ (2 * j + 3)) * ((x % 2 ^ (2 * j + 3)) / 4) % 2 ^ (2 * j + 1) =
        x * (x / 4) % 2 ^ (2 * j + 1) := by
      apply g_congr (2 * j + 1)
      rw [show 2 * j + 1 + 2 = 2 * j + 3 by ring]
      exact Nat.mod_mod _ _
    rw [hg]
    have hi : (fun z : ℕ => z * (z / 4))^[j] (x * (x / 4) % 2 ^ (2 * j + 1)) % 2 ^ 1 =
        (fun z : ℕ => z * (z / 4))^[j] (x * (x / 4)) % 2 ^ 1 := by
      apply iter_congr j 1
      rw [show 1 + 2 * j = 2 * j + 1 by ring]
      exact Nat.mod_mod _ _
    simpa only [pow_one, Function.iterate_succ_apply] using hi

private def step5 (L : List ℕ) : List ℕ :=
  L.flatMap fun r =>
    (List.range 2).filterMap fun d =>
      let r' := r + d * 1024
      if fMod 5 r' = 1 then some r' else none

private def stepList (j : ℕ) (L : List ℕ) : List ℕ :=
  L.flatMap fun r =>
    (List.range 4).filterMap fun d =>
      let r' := r + d * 2 ^ (2 * j + 1)
      if fMod (j + 1) r' = 1 then some r' else none

private def expand : ℕ → List ℕ
  | 0 => step5 [5, 7, 13, 15, 29, 31]
  | k + 1 => stepList (5 + k) (expand k)

private theorem step5_sound (n : ℕ) (L : List ℕ) (hn : n % 1024 ∈ L) :
    n % 2 ^ 11 ∈ step5 L ∨ ((fun x : ℕ => x * (x / 4))^[5] n) % 2 = 0 := by
  have hpow : (2 ^ 11 : ℕ) = 2 * 1024 := by decide
  let r := n % 1024
  let d := (n / 1024) % 2
  have hd_lt : d < 2 := Nat.mod_lt _ (by decide)
  have hr_lt : r < 1024 := Nat.mod_lt _ (by decide)
  have heq : r + d * 1024 = n % 2 ^ 11 := by
    rw [hpow]
    have hdiv : n = (r + d * 1024) + (n / (2 * 1024)) * (2 * 1024) := by
      have h1 := Nat.div_add_mod n 1024
      have h2 := Nat.div_add_mod (n / 1024) 2
      have h3 : n / (2 * 1024) = (n / 1024) / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm 2 1024]
      dsimp [r, d]
      rw [h3]
      nlinarith
    have hlt : r + d * 1024 < 2 * 1024 := by nlinarith
    conv_lhs => rw [← Nat.mod_eq_of_lt hlt]
    conv_rhs => rw [hdiv, Nat.add_mul_mod_self_right]
  have hf : fMod 5 (r + d * 1024) = ((fun x : ℕ => x * (x / 4))^[5] n) % 2 := by
    rw [fMod_eq, heq]
    have hi : (fun x : ℕ => x * (x / 4))^[5] (n % 2 ^ 11) % 2 ^ 1 =
        (fun x : ℕ => x * (x / 4))^[5] n % 2 ^ 1 := by
      apply iter_congr 5 1
      simp
    simpa only [pow_one] using hi
  by_cases h1 : fMod 5 (r + d * 1024) = 1
  · left
    rw [← heq]
    exact List.mem_flatMap.mpr ⟨r, hn, List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt, by rw [if_pos h1]⟩⟩
  · right
    rw [← hf]
    have hlt2 : fMod 5 (r + d * 1024) < 2 := by rw [fMod_eq]; exact Nat.mod_lt _ (by decide)
    omega

private theorem stepList_sound (j n : ℕ) (L : List ℕ)
    (hn : n % 2 ^ (2 * j + 1) ∈ L) :
    n % 2 ^ (2 * (j + 1) + 1) ∈ stepList j L ∨
      ((fun x : ℕ => x * (x / 4))^[j + 1] n) % 2 = 0 := by
  let m := 2 ^ (2 * j + 1)
  have hm_pos : 0 < m := Nat.pow_pos (by decide)
  have hpow : 2 ^ (2 * (j + 1) + 1) = 4 * m := by
    dsimp [m]
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add]
    ring
  let r := n % m
  let d := (n / m) % 4
  have hd_lt : d < 4 := Nat.mod_lt _ (by decide)
  have hr_lt : r < m := Nat.mod_lt _ hm_pos
  have heq : r + d * m = n % 2 ^ (2 * (j + 1) + 1) := by
    rw [hpow]
    have hdiv : n = (r + d * m) + (n / (4 * m)) * (4 * m) := by
      have h1 := Nat.div_add_mod n m
      have h2 := Nat.div_add_mod (n / m) 4
      have h3 : n / (4 * m) = (n / m) / 4 := by
        rw [Nat.div_div_eq_div_mul, mul_comm 4 m]
      dsimp [r, d]
      rw [h3]
      nlinarith
    have hlt : r + d * m < 4 * m := by nlinarith
    conv_lhs => rw [← Nat.mod_eq_of_lt hlt]
    conv_rhs => rw [hdiv, Nat.add_mul_mod_self_right]
  have hf : fMod (j + 1) (r + d * m) = ((fun x : ℕ => x * (x / 4))^[j + 1] n) % 2 := by
    rw [fMod_eq, heq]
    have hi : (fun x : ℕ => x * (x / 4))^[j + 1] (n % 2 ^ (2 * (j + 1) + 1)) % 2 ^ 1 =
        (fun x : ℕ => x * (x / 4))^[j + 1] n % 2 ^ 1 := by
      apply iter_congr (j + 1) 1
      rw [show 1 + 2 * (j + 1) = 2 * (j + 1) + 1 by ring]
      exact Nat.mod_mod _ _
    simpa only [pow_one] using hi
  by_cases h1 : fMod (j + 1) (r + d * m) = 1
  · left
    rw [← heq]
    refine List.mem_flatMap.mpr ⟨r, hn, List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt, ?_⟩⟩
    dsimp [m]
    rw [if_pos h1]
  · right
    rw [← hf]
    have hlt2 : fMod (j + 1) (r + d * m) < 2 := by
      rw [fMod_eq]
      exact Nat.mod_lt _ (by decide)
    omega

private theorem expand_sound : ∀ (k n : ℕ),
    n % 1024 ∈ ([5, 7, 13, 15, 29, 31] : List ℕ) →
    n % 2 ^ (2 * (5 + k) + 1) ∈ expand k ∨
      ∃ j : ℕ, ((fun x : ℕ => x * (x / 4))^[j] n) % 2 = 0
  | 0, n, hn => (step5_sound n _ hn).elim Or.inl (fun h0 => Or.inr ⟨5, h0⟩)
  | k + 1, n, hn => by
    rcases expand_sound k n hn with hmem | ⟨j, hj⟩
    · rcases stepList_sound (5 + k) n (expand k) hmem with hmem' | h0
      · exact Or.inl hmem'
      · exact Or.inr ⟨5 + k + 1, h0⟩
    · exact Or.inr ⟨j, hj⟩

private def La : List ℕ :=
[
  5,7,75783,103439,125967,267279,335877,468999,524293,524295,627727,650255,657415,791567,854021,1024005,
  1081349,1179653,1181703,1280005,1305615,1312775,1788943,1867783,1908741,1920015,1935367,2214927,2260997,2301957,2392071,2405391,
  2566151,2621445,2621447,2654213,2721797,2852869,2878479,2888719,2929679,3039239,3082245,3132431,3268615,3276805,3361807,3475461,
  3492879,3656719,3661831,3713029,3778567,3847183,4025359,4294661,4312079,4358149,4399109,4469775,4694021,4751365,4818949,4942863,
  4994063,5087237,5144583,5351431,5379087,5458959,5758983,5810181,5884943,5898245,6122511,6260743,6291463,6578183,6717447,6791173,
  6891525,6891527,6951951,6979589,7102471,7184389,7315461,7383045,7448583,7776261,7833607,8071173,8128519,8388613,8388615,8464389]

private def Lb : List ℕ :=
[
  8464391,8683527,8724485,8743951,8912901,8912903,9046023,9049103,9169935,9180175,9306119,9349125,9412613,9568261,9668613,9671695,
  9694223,9701383,9784335,9805829,9830407,9854983,9897989,10084359,10168325,10256391,10308623,10323975,10561541,10586117,10589199,10611727,
  10649605,10780679,10793999,10821637,10954759,11042821,11110405,11241477,11427847,11446277,11470853,11657223,11665413,11768847,11864069,11896839,
  12176399,12189701,12235791,12394501,12413967,12527623,12700687,12746757,12760079,12787717,12789765,13139973,13271045,13331471,13346823,13393927,
  13533191,13618191,13740039,13855759,13961221,13993991,14038031,14147591,14198789,14286853,14360581,14390287,14511119,14624775,14649351,14955535,
  14966791,15035407,15280135,15340559,15368197,15443975,15491079,15630343,15704069,15720455,15761413,15771653,15837191,15992839,16121863,16135183]

private def Lc : List ℕ :=
[
  16457733,16459781,16469007,16547847,16746503,16852997,17072135,17132559,17203207,17377287,17437711,17532933,17558543,17609743,17694727,17737733,
  17817607,18060303,18065415,18172943,18194437,18219015,18243591,18286597,18319367,18458631,18472967,18527247,18556933,18756623,18874373,18950149,
  18950151,18974725,18977807,19000335,19051535,19081221,19210245,19502095,19524623,19531783,19622927,19834885,20056071,20059151,20147215,20157455,
  20285447,20291589,20340743,20383749,20565007,20570119,20578309,20681743,20783109,20916231,21148687,21178373,21258247,21279759,21571589,21659653,
  21735431,21782535,21913607,21956613,22006799,22063109,22142983,22244367,22349829,22382599,22426639,22456325,22531087,22749189,22778895,22808583,
  23013383,23335951,23344143,23424015,23832583,23868431,23922693,23986183,24018951,24109063,24150021,24348677,24356871,24374287,24381447,24510471]

private def Ld : List ℕ :=
[
  24523791,24846341,24857615,24936455,24988687,25004039,25048079,25135111,25269263,25291791,25433103,25591815,25634823,25765895,25793551,25816079,
  25921541,25998351,26019845,26206215,26247173,26347527,26454023,26707975,26847239,26915855,26954767,27074565,27145231,27262981,27338759,27380751,
  27440143,27467781,27469829,27787269,27787271,27890703,27913231,27920391,28011535,28044303,28054543,28095503,28298255,28444679,28447759,28527631,
  28535823,28658703,28680197,28729351,28772357,28822543,28827655,28878853,28944391,28958727,29070351,29460485,29635599,29646855,29668367,29859845,
  29960197,29984773,30159887,30253061,30302215,30345221,30451717,30531591,30544911,30624783,30844933,30919695,31050767,31197191,31457287,31724559,
  31883271,31956997,32057349,32257039,32311301,32350213,32374791,32737285,32745479,32762895,32942085,32999431,33294343,33377295,33392647,33436687]

private theorem expand_sub :
    (expand 7).all (fun x =>
      decide (x ∈ La) || decide (x ∈ Lb) || decide (x ∈ Lc) || decide (x ∈ Ld)) = true := by
  decide +kernel

/-- Surviving classes modulo `33554432`, part 1 of 4 (96 classes). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  5,7,75783,103439,125967,267279,335877,468999,524293,524295,627727,650255,657415,791567,854021,1024005,
  1081349,1179653,1181703,1280005,1305615,1312775,1788943,1867783,1908741,1920015,1935367,2214927,2260997,2301957,2392071,2405391,
  2566151,2621445,2621447,2654213,2721797,2852869,2878479,2888719,2929679,3039239,3082245,3132431,3268615,3276805,3361807,3475461,
  3492879,3656719,3661831,3713029,3778567,3847183,4025359,4294661,4312079,4358149,4399109,4469775,4694021,4751365,4818949,4942863,
  4994063,5087237,5144583,5351431,5379087,5458959,5758983,5810181,5884943,5898245,6122511,6260743,6291463,6578183,6717447,6791173,
  6891525,6891527,6951951,6979589,7102471,7184389,7315461,7383045,7448583,7776261,7833607,8071173,8128519,8388613,8388615,8464389] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Surviving classes modulo `33554432`, part 2 of 4 (96 classes). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  8464391,8683527,8724485,8743951,8912901,8912903,9046023,9049103,9169935,9180175,9306119,9349125,9412613,9568261,9668613,9671695,
  9694223,9701383,9784335,9805829,9830407,9854983,9897989,10084359,10168325,10256391,10308623,10323975,10561541,10586117,10589199,10611727,
  10649605,10780679,10793999,10821637,10954759,11042821,11110405,11241477,11427847,11446277,11470853,11657223,11665413,11768847,11864069,11896839,
  12176399,12189701,12235791,12394501,12413967,12527623,12700687,12746757,12760079,12787717,12789765,13139973,13271045,13331471,13346823,13393927,
  13533191,13618191,13740039,13855759,13961221,13993991,14038031,14147591,14198789,14286853,14360581,14390287,14511119,14624775,14649351,14955535,
  14966791,15035407,15280135,15340559,15368197,15443975,15491079,15630343,15704069,15720455,15761413,15771653,15837191,15992839,16121863,16135183] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Surviving classes modulo `33554432`, part 3 of 4 (96 classes). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  16457733,16459781,16469007,16547847,16746503,16852997,17072135,17132559,17203207,17377287,17437711,17532933,17558543,17609743,17694727,17737733,
  17817607,18060303,18065415,18172943,18194437,18219015,18243591,18286597,18319367,18458631,18472967,18527247,18556933,18756623,18874373,18950149,
  18950151,18974725,18977807,19000335,19051535,19081221,19210245,19502095,19524623,19531783,19622927,19834885,20056071,20059151,20147215,20157455,
  20285447,20291589,20340743,20383749,20565007,20570119,20578309,20681743,20783109,20916231,21148687,21178373,21258247,21279759,21571589,21659653,
  21735431,21782535,21913607,21956613,22006799,22063109,22142983,22244367,22349829,22382599,22426639,22456325,22531087,22749189,22778895,22808583,
  23013383,23335951,23344143,23424015,23832583,23868431,23922693,23986183,24018951,24109063,24150021,24348677,24356871,24374287,24381447,24510471] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Surviving classes modulo `33554432`, part 4 of 4 (96 classes). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  24523791,24846341,24857615,24936455,24988687,25004039,25048079,25135111,25269263,25291791,25433103,25591815,25634823,25765895,25793551,25816079,
  25921541,25998351,26019845,26206215,26247173,26347527,26454023,26707975,26847239,26915855,26954767,27074565,27145231,27262981,27338759,27380751,
  27440143,27467781,27469829,27787269,27787271,27890703,27913231,27920391,28011535,28044303,28054543,28095503,28298255,28444679,28447759,28527631,
  28535823,28658703,28680197,28729351,28772357,28822543,28827655,28878853,28944391,28958727,29070351,29460485,29635599,29646855,29668367,29859845,
  29960197,29984773,30159887,30253061,30302215,30345221,30451717,30531591,30544911,30624783,30844933,30919695,31050767,31197191,31457287,31724559,
  31883271,31956997,32057349,32257039,32311301,32350213,32374791,32737285,32745479,32762895,32942085,32999431,33294343,33377295,33392647,33436687] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087664_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  rcases expand_sound 7 n hmem with hsurv | ⟨j, hj⟩
  · rw [show (2 ^ (2 * (5 + 7) + 1) : ℕ) = 33554432 by decide] at hsurv
    have hs := List.all_eq_true.mp expand_sub _ hsurv
    rcases Bool.or_eq_true _ _ |>.mp hs with habc | hd
    · rcases Bool.or_eq_true _ _ |>.mp habc with hab | hc
      · rcases Bool.or_eq_true _ _ |>.mp hab with ha | hb
        · exact h1 n hn (of_decide_eq_true ha)
        · exact h2 n hn (of_decide_eq_true hb)
      · exact h3 n hn (of_decide_eq_true hc)
    · exact h4 n hn (of_decide_eq_true hd)
  · exact even_iterate hn j (Nat.even_iff.mpr hj)

end OMA.R_oeis_a087664_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_oeis_a087664_R1_H2_R1_H1_R1
import Mathlib

/-!
Modular congruence-tree reduction for `oeis-a087664.R1.H2.R1.H1.R1.H3`
(`n % 1024 ∈ {77, 89, 103, 133, 135, 141}`).

Using `iter_congr` from `R_oeis_a087664_R1_H2_R1` and the half-integer descent `evenCase`,
any iterate `F^[j] n` (`F x := x * (x / 4)`) that becomes even settles `∃ k m, b n k = m`.
Iterating parity pruning from `j = 5` (`mod 2^11 = 2048`) up to `j = 12` (`mod 33554432 = 2^25`)
eliminates 99.805% of all lifted residue classes (`196608 → 384`), leaving 384
classes modulo `33554432` split into four balanced hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a087664_R1_H2_R1_H1_R1_H3_R1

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
  | 0 => step5 [77, 89, 103, 133, 135, 141]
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
    n % 1024 ∈ ([77, 89, 103, 133, 135, 141] : List ℕ) →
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
  69735,82053,283783,307303,366695,475269,606341,849031,882791,981125,987239,1006727,1192039,1382533,1546343,1564805,
  1622149,1629319,1735815,1760391,1841255,2011239,2061447,2070631,2166887,2300037,2365543,2380935,2404455,2421895,2422887,2496615,
  2539653,2555015,2572421,2691175,2824325,2905223,2947205,2972807,2979943,3020903,3248231,3250309,3333255,3479685,3504231,3641447,
  3719301,3774597,3813479,3832967,3944551,4003973,4167783,4243589,4314247,4519047,4545671,4632679,4652167,4788327,4838535,4946053,
  5002375,5025895,5044357,5069959,5103749,5174407,5176455,5193861,5345383,5395591,5493895,5517415,5601383,5628037,5738599,5862535,
  5994599,6092903,6101125,6250629,6387845,6454407,6527109,6585479,6774917,7010407,7271559,7272581,7273607,7492743,7591047,7665797]

private def Lb : List ℕ :=
[
  7666823,7822471,7966823,8091751,8158343,8190055,8302695,8360039,8380549,8624261,8714343,8755303,8844423,8863877,9279591,9375847,
  9624711,9763975,9771141,9900135,9919623,10017927,10066053,10197125,10212487,10399847,10450055,10459239,10477701,10688645,10810503,10811495,
  10837127,10885223,10924135,10961029,11079783,11293831,11361415,11492487,11636839,11638917,11761797,11808871,11868293,11892839,11919493,12022919,
  12050565,12115079,12163205,12202087,12327015,12392581,12907655,13021287,13025413,13066373,13334661,13414503,13492357,13549701,13565063,13582469,
  13733991,13882503,14016645,14088325,14120071,14258279,14299239,14449799,14639237,14800007,14843015,15046759,15163525,15399015,15511655,15529095,
  15571047,15660167,15661189,15667303,15679621,15881351,15923303,15979655,16054405,16191591,16343173,16355431,16440455,16480359,16503943,16748647]

private def Lc : List ℕ :=
[
  16873605,16940167,17012869,17102951,17233031,17397893,17454215,17668199,17700967,17930373,18013319,18053223,18151557,18152583,18288743,18308231,
  18454661,18585733,18601095,18624615,18845799,18866309,19225735,19312743,19480709,19551367,19725447,19783813,19841157,19881095,20013189,20018311,
  20150375,20150405,20197479,20308101,20411527,20439173,20503687,20715623,20930693,21174405,21239911,21265543,21370983,21414021,21454981,21690471,
  21698693,21822599,21938309,22076551,22110341,22115463,22214759,22247557,22476933,22508679,22634629,22646887,22687847,22838407,23117957,23150725,
  23188615,23435367,23524487,23689349,23712903,23820421,23900263,23917703,23959655,24055911,24068229,24173703,24260711,24311911,24574085,24580199,
  24615015,24731781,24736903,24829063,24877189,24892551,25130119,25235559,25247877,25262213,25328775,25449607,25473127,25772165,25786501,25842823]

private def Ld : List ℕ :=
[
  26014855,26048615,26089575,26146949,26172551,26318981,26357863,26441831,26540165,26712167,26730629,26787973,26901639,26926215,27007079,27013223,
  27234407,27332711,27531367,27546759,27570279,27705477,27720839,27869317,27939975,27990149,28113029,28114055,28145767,28172421,28186727,28229765,
  28401797,28406919,28499079,28538983,28807271,28885125,28998791,29110375,29319301,29333607,29409413,29480071,29563013,29628519,29654151,29711495,
  29759591,29817991,29954151,30004359,30079079,30087301,30168199,30210181,30211207,30235783,30340231,30465159,30498949,30504071,30561415,30603367,
  30636165,30683239,30767207,30904423,31023237,31028359,31160423,31258727,31266949,31506565,31539333,31553669,31692933,31751303,31913095,32077957,
  32101511,32209029,32439431,32562311,32649319,32832647,32962693,32988295,33003623,33125511,33265797,33324167,33355879,33468519,33518727,33546373]

private theorem expand_sub :
    (expand 7).all (fun x =>
      decide (x ∈ La) || decide (x ∈ Lb) || decide (x ∈ Lc) || decide (x ∈ Ld)) = true := by
  decide +kernel

/-- Surviving classes modulo `33554432`, part 1 of 4 (96 classes). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  69735,82053,283783,307303,366695,475269,606341,849031,882791,981125,987239,1006727,1192039,1382533,1546343,1564805,
  1622149,1629319,1735815,1760391,1841255,2011239,2061447,2070631,2166887,2300037,2365543,2380935,2404455,2421895,2422887,2496615,
  2539653,2555015,2572421,2691175,2824325,2905223,2947205,2972807,2979943,3020903,3248231,3250309,3333255,3479685,3504231,3641447,
  3719301,3774597,3813479,3832967,3944551,4003973,4167783,4243589,4314247,4519047,4545671,4632679,4652167,4788327,4838535,4946053,
  5002375,5025895,5044357,5069959,5103749,5174407,5176455,5193861,5345383,5395591,5493895,5517415,5601383,5628037,5738599,5862535,
  5994599,6092903,6101125,6250629,6387845,6454407,6527109,6585479,6774917,7010407,7271559,7272581,7273607,7492743,7591047,7665797] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Surviving classes modulo `33554432`, part 2 of 4 (96 classes). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  7666823,7822471,7966823,8091751,8158343,8190055,8302695,8360039,8380549,8624261,8714343,8755303,8844423,8863877,9279591,9375847,
  9624711,9763975,9771141,9900135,9919623,10017927,10066053,10197125,10212487,10399847,10450055,10459239,10477701,10688645,10810503,10811495,
  10837127,10885223,10924135,10961029,11079783,11293831,11361415,11492487,11636839,11638917,11761797,11808871,11868293,11892839,11919493,12022919,
  12050565,12115079,12163205,12202087,12327015,12392581,12907655,13021287,13025413,13066373,13334661,13414503,13492357,13549701,13565063,13582469,
  13733991,13882503,14016645,14088325,14120071,14258279,14299239,14449799,14639237,14800007,14843015,15046759,15163525,15399015,15511655,15529095,
  15571047,15660167,15661189,15667303,15679621,15881351,15923303,15979655,16054405,16191591,16343173,16355431,16440455,16480359,16503943,16748647] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Surviving classes modulo `33554432`, part 3 of 4 (96 classes). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  16873605,16940167,17012869,17102951,17233031,17397893,17454215,17668199,17700967,17930373,18013319,18053223,18151557,18152583,18288743,18308231,
  18454661,18585733,18601095,18624615,18845799,18866309,19225735,19312743,19480709,19551367,19725447,19783813,19841157,19881095,20013189,20018311,
  20150375,20150405,20197479,20308101,20411527,20439173,20503687,20715623,20930693,21174405,21239911,21265543,21370983,21414021,21454981,21690471,
  21698693,21822599,21938309,22076551,22110341,22115463,22214759,22247557,22476933,22508679,22634629,22646887,22687847,22838407,23117957,23150725,
  23188615,23435367,23524487,23689349,23712903,23820421,23900263,23917703,23959655,24055911,24068229,24173703,24260711,24311911,24574085,24580199,
  24615015,24731781,24736903,24829063,24877189,24892551,25130119,25235559,25247877,25262213,25328775,25449607,25473127,25772165,25786501,25842823] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Surviving classes modulo `33554432`, part 4 of 4 (96 classes). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n → n % 33554432 ∈ ([
  26014855,26048615,26089575,26146949,26172551,26318981,26357863,26441831,26540165,26712167,26730629,26787973,26901639,26926215,27007079,27013223,
  27234407,27332711,27531367,27546759,27570279,27705477,27720839,27869317,27939975,27990149,28113029,28114055,28145767,28172421,28186727,28229765,
  28401797,28406919,28499079,28538983,28807271,28885125,28998791,29110375,29319301,29333607,29409413,29480071,29563013,29628519,29654151,29711495,
  29759591,29817991,29954151,30004359,30079079,30087301,30168199,30210181,30211207,30235783,30340231,30465159,30498949,30504071,30561415,30603367,
  30636165,30683239,30767207,30904423,31023237,31028359,31160423,31258727,31266949,31506565,31539333,31553669,31692933,31751303,31913095,32077957,
  32101511,32209029,32439431,32562311,32649319,32832647,32962693,32988295,33003623,33125511,33265797,33324167,33355879,33468519,33518727,33546373] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087664_R1_H2_R1_H1_R1.H3 := by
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

end OMA.R_oeis_a087664_R1_H2_R1_H1_R1_H3_R1

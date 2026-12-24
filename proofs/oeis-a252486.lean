import OMAStatements.S_oeis_a252486
import Mathlib

/-!
# OEIS A252486: ∀ n ≥ 2, a(n) ≤ a(2) = 64

Source: https://oeis.org/A252486
Credit: @Rickxscz
Source: proofs/oeis-a252487.lean (merged on main; Credit: @JohannesDav)

Complete, self-contained formalization proving that every sixth power n^6 (n ≥ 2)
is a sum of at most 64 positive sixth powers strictly less than n, via:
1. Pillar A (Finite range n ≤ 2^7730): explicit lists for n ≤ 27, a 17-power
   scheduled bitset certificate covering [71059581, 81059581], and a 46-step
   ascending interval certificate reaching W_63 ≥ 2^38690.
2. Pillar B (Singular series for k = 6): Gauss/Hua-style bounds for all prime
   powers, exact local factor bounds at {2, 3, 7, 13, 19, 37, ...}, and an
   Euler-product split giving ‖B - 1‖ ≤ 2/3, total 32-power mass ≤ 2^9, and
   tail mass ≤ 2^72 / Q^2.
3. Pillar C (Hardy-Littlewood circle method, 64 = 32 broad + 2 × 16 diminishing):
   major-arc approximation (H = 2^(7e/8), Q = 2^105, T = 2^45) yielding
   ‖P^6 M‖ > 2^(-45), combined with a 5th-difference Weyl bound and diminishing-
   range mean-value theorem yielding ‖P^6 m‖ ≤ 2^(-100) for all P ≥ 2^7730.
-/



/-!
# OEIS A252486 — Pillar A: Finite Range Certificate (`n ≤ 2^7730`)
Source: proofs/oeis-a252487.lean (merged on main; Credit: @JohannesDav)
Source: statements/oeis-a252486.lean (Credit: @Rickxscz)
-/

namespace A252486Research

def WithPowers (s m : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ s ∧ (∀ b ∈ l, 0 < b) ∧ (l.map (· ^ 6)).sum = m

theorem more_slots {s m : ℕ} (h : WithPowers s m) : WithPowers (s+1) m := by
  obtain ⟨l,hl,hp,hs⟩ := h
  exact ⟨l,by omega,hp,hs⟩

theorem append_power {s m b : ℕ} (h : WithPowers s m) (hb : 0 < b) :
    WithPowers (s+1) (b^6+m) := by
  obtain ⟨l,hl,hp,hs⟩ := h
  exact ⟨b::l,by simp; omega,by simpa using And.intro hb hp,by simp [hs]⟩

private def extendUnmasked (old : ℕ) (bs : List ℕ) (acc : ℕ) : ℕ :=
  bs.foldl (fun a b => a ||| (old <<< (b^6))) acc

private theorem extendUnmasked_sound {old s : ℕ} (bs : List ℕ)
    (hbs : ∀ b ∈ bs, 0 < b) (hold : ∀ m, old.testBit m → WithPowers s m)
    (acc : ℕ) (ha : ∀ m, acc.testBit m → WithPowers (s+1) m) :
    ∀ m, (extendUnmasked old bs acc).testBit m → WithPowers (s+1) m := by
  induction bs generalizing acc with
  | nil => exact ha
  | cons b bs ih =>
    apply ih (fun v hv => hbs v (.tail _ hv))
    intro m hm
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with keep | ⟨hb, hit⟩
    · exact ha _ keep
    · have h := append_power (hold _ hit) (hbs b (.head _))
      simpa [Nat.add_sub_of_le hb] using h

private def extendMasked (old mask : ℕ) (bs : List ℕ) : ℕ :=
  (extendUnmasked old bs old) &&& mask

private def seedSched (mask : ℕ) : List (List ℕ) → ℕ
  | [] => 1
  | bs :: rest =>
    let old := seedSched mask rest
    extendMasked old mask bs

private theorem seedSched_sound (mask : ℕ) (sched : List (List ℕ))
    (hpos : ∀ bs ∈ sched, ∀ b ∈ bs, 0 < b) (m : ℕ)
    (h : (seedSched mask sched).testBit m) : WithPowers sched.length m := by
  induction sched generalizing m with
  | nil =>
    cases m with
    | zero => exact ⟨[], by simp, by simp, by simp⟩
    | succ k => simp [seedSched, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  | cons bs rest ih =>
    simp only [seedSched, extendMasked, Nat.testBit_and, Bool.and_eq_true] at h
    exact extendUnmasked_sound bs (hpos bs (.head _))
      (fun _ hm => ih (fun l hl => hpos l (.tail _ hl)) _ hm)
      _ (fun _ hm => more_slots (ih (fun l hl => hpos l (.tail _ hl)) _ hm)) m h.1

private def r15 : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def r16 : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
private def r17 : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
private def r18 : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
private def r20 : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

private def sched17 : List (List ℕ) :=
  [r20, r18, r17, r16, r15, r15, r15, r15, r15, r15, r15, r15, r15, r15, r15, r15, r15]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem seedBits_check :
    (seedSched ((1 <<< 81059582) - 1) sched17) >>> 71059581 = (1 <<< 10000001) - 1 := by
  decide +kernel

theorem finite_seed (m : ℕ) (hlo : 71059581 ≤ m) (hhi : m ≤ 81059581) :
    WithPowers 17 m := by
  have hlen : sched17.length = 17 := by decide
  rw [← hlen]
  apply seedSched_sound ((1 <<< 81059582) - 1) sched17 (by decide)
  have h := congrArg (fun z : ℕ => z.testBit (m - 71059581)) seedBits_check
  change (seedSched ((1 <<< 81059582) - 1) sched17 >>> 71059581).testBit (m - 71059581) =
    ((1 <<< 10000001) - 1).testBit (m - 71059581) at h
  have maskbit (k i : ℕ) (hi : i < k) : (((1 : ℕ) <<< k) - 1).testBit i := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hlo, maskbit _ _ (by omega)] at h
  exact h

set_option maxRecDepth 10000 in
theorem small_powers (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 20) : WithPowers 63 (n^6-1) := by
  interval_cases n
  · exact ⟨List.replicate 63 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 11 2 ++ List.replicate 24 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 5 3 ++ List.replicate 7 2 ++ List.replicate 2 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 3 4 ++ List.replicate 4 3 ++ List.replicate 6 2 ++ List.replicate 36 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 5 ++ List.replicate 3 4 ++ List.replicate 4 3 ++ List.replicate 3 2 ++ List.replicate 9 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 6 ++ List.replicate 1 5 ++ List.replicate 2 4 ++ List.replicate 8 2 ++ List.replicate 7 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 7 ++ List.replicate 1 5 ++ List.replicate 2 4 ++ List.replicate 4 3 ++ List.replicate 1 2 ++ List.replicate 48 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 8 ++ List.replicate 1 4 ++ List.replicate 4 3 ++ List.replicate 2 2 ++ List.replicate 12 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 9 ++ List.replicate 1 8 ++ List.replicate 1 7 ++ List.replicate 1 6 ++ List.replicate 2 5 ++ List.replicate 2 4 ++ List.replicate 3 3 ++ List.replicate 7 2 ++ List.replicate 32 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 10 ++ List.replicate 1 9 ++ List.replicate 2 7 ++ List.replicate 1 4 ++ List.replicate 11 2 ++ List.replicate 21 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 11 ++ List.replicate 1 10 ++ List.replicate 1 7 ++ List.replicate 2 6 ++ List.replicate 4 3 ++ List.replicate 8 2 ++ List.replicate 33 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 12 ++ List.replicate 1 11 ++ List.replicate 1 6 ++ List.replicate 1 5 ++ List.replicate 1 4 ++ List.replicate 2 3 ++ List.replicate 22 2 ++ List.replicate 20 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 13 ++ List.replicate 1 11 ++ List.replicate 1 9 ++ List.replicate 1 8 ++ List.replicate 1 7 ++ List.replicate 1 5 ++ List.replicate 1 4 ++ List.replicate 3 2 ++ List.replicate 18 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 14 ++ List.replicate 1 12 ++ List.replicate 1 9 ++ List.replicate 1 8 ++ List.replicate 1 6 ++ List.replicate 2 5 ++ List.replicate 3 3 ++ List.replicate 22 2 ++ List.replicate 18 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 15 ++ List.replicate 1 13 ++ List.replicate 1 9 ++ List.replicate 1 5 ++ List.replicate 3 4 ++ List.replicate 6 2 ++ List.replicate 43 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 16 ++ List.replicate 1 13 ++ List.replicate 1 11 ++ List.replicate 1 9 ++ List.replicate 1 7 ++ List.replicate 2 6 ++ List.replicate 1 5 ++ List.replicate 4 3 ++ List.replicate 16 2 ++ List.replicate 15 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 17 ++ List.replicate 1 14 ++ List.replicate 1 11 ++ List.replicate 1 9 ++ List.replicate 2 5 ++ List.replicate 2 4 ++ List.replicate 3 3 ++ List.replicate 7 2 ++ List.replicate 39 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 18 ++ List.replicate 1 15 ++ List.replicate 1 10 ++ List.replicate 1 9 ++ List.replicate 2 6 ++ List.replicate 1 5 ++ List.replicate 3 3 ++ List.replicate 7 2 ++ List.replicate 18 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 19 ++ List.replicate 1 16 ++ List.replicate 1 7 ++ List.replicate 1 6 ++ List.replicate 2 4 ++ List.replicate 6 3 ++ List.replicate 31 1, by decide, by decide, by decide⟩

def Covered (A : ℕ → ℕ → Prop) (s L W : ℕ) : Prop :=
  ∀ m, L ≤ m → m ≤ L + W → A s m

private theorem gap_mono {x y : ℕ} (h : x ≤ y) :
    (x+1)^6 + y^6 ≤ (y+1)^6+x^6 := by
  let D (n : ℕ) := 6*n^5+15*n^4+20*n^3+15*n^2+6*n+1
  have he (n : ℕ) : (n+1)^6 = n^6 + D n := by dsimp [D]; ring
  have hh : D x ≤ D y := by dsimp [D]; gcongr
  rw [he x, he y]
  omega

private theorem ascend (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^6))
    {L W s : ℕ} (h : Covered A s L W) (r : ℕ)
    (gap : ∀ j < r, (j+1)^6 ≤ j^6+W+1) : Covered A (s+1) L (W+r^6) := by
  induction r with
  | zero =>
    intro m hL hU
    exact mono _ _ (h m hL (by simpa using hU))
  | succ r ih =>
    intro m hL hU
    by_cases hm : m ≤ L+(W+r^6)
    · exact ih (fun j hj => gap j (by omega)) m hL hm
    · have hg := gap r (by omega)
      have hlower : L ≤ m - (r+1)^6 := by omega
      have hupper : m - (r+1)^6 ≤ L+W := by omega
      have he : m - (r+1)^6 + (r+1)^6 = m := by omega
      rw [← he]
      exact add _ _ _ (by omega) (h _ hlower hupper)

private theorem ascend_exact (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^6))
    {L W s : ℕ} (h : Covered A s L W) (r : ℕ)
    (gap : r^6 ≤ (r-1)^6+W+1) : Covered A (s+1) L (W+r^6) := by
  apply ascend A mono add h
  intro j hj
  have hr : r-1+1 = r := by omega
  have hh := gap_mono (x:=j) (y:=r-1) (by omega)
  rw [hr] at hh
  omega

private theorem ascend_mant (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^6))
    {L s m e : ℕ} (h : Covered A s L (m * 2^e))
    (c k m' e' : ℕ) (hk : 5*k ≤ e) (he' : 6*k ≤ e')
    (hstep : 6 * c^5 ≤ m * 2^(e - 5*k))
    (hout : m' * 2^(e' - 6*k) ≤ c^6) :
    Covered A (s+1) L (m' * 2^e') := by
  have h5k : (2^k)^5 = 2^(5*k) := by rw [← pow_mul]; ring_nf
  have h6k : (2^k)^6 = 2^(6*k) := by rw [← pow_mul]; ring_nf
  have H := ascend A mono add h (c * 2^k) (by
    intro j hj
    have step : (j+1)^6 ≤ j^6 + 6*(j+1)^5 := by ring_nf; omega
    have h5 : (j+1)^5 ≤ (c * 2^k)^5 := Nat.pow_le_pow_left (by omega) 5
    have hb : 6 * (c * 2^k)^5 ≤ m * 2^e := by
      calc 6 * (c * 2^k)^5 = (6 * c^5) * 2^(5*k) := by rw [mul_pow, h5k]; ring
        _ ≤ (m * 2^(e - 5*k)) * 2^(5*k) := Nat.mul_le_mul_right _ hstep
        _ = m * (2^(e - 5*k) * 2^(5*k)) := by ring
        _ = m * 2^e := by rw [← pow_add, Nat.sub_add_cancel hk]
    omega)
  intro x hl hu
  apply H x hl
  have heq : (c * 2^k)^6 = c^6 * 2^(6*k) := by rw [mul_pow, h6k]
  have hbound : m' * 2^e' ≤ m * 2^e + c^6 * 2^(6*k) := by
    calc m' * 2^e' = (m' * 2^(e' - 6*k)) * 2^(6*k) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he']
      _ ≤ c^6 * 2^(6*k) := Nat.mul_le_mul_right _ hout
      _ ≤ m * 2^e + c^6 * 2^(6*k) := Nat.le_add_left _ _
  rw [heq]
  exact hu.trans (Nat.add_le_add_left hbound _)

theorem ascend_certificate_tight (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^6))
    (L : ℕ) (h17 : Covered A 17 L 10000000) :
    Covered A 63 L (2^38690) := by
  have h18 : Covered A 18 L 44012224 := ascend_exact A mono add h17 18 (by decide)
  have h19 : Covered A 19 L 235115200 := ascend_exact A mono add h18 24 (by decide)
  have h20 : Covered A 20 L 1526583169 := ascend_exact A mono add h19 33 (by decide)
  have h21 : Covered A 21 L 13757173633 := ascend_exact A mono add h20 48 (by decide)
  have h22 : Covered A 22 L 177963663809 := ascend_exact A mono add h21 74 (by decide)
  have h23 : Covered A 23 L 3813178741185 := ascend_exact A mono add h22 124 (by decide)
  have h24 : Covered A 24 L 148028995543306 := ascend_exact A mono add h23 229 (by decide)
  have h25 : Covered A 25 L 11927079238300195 := ascend_exact A mono add h24 477 (by decide)
  have h26 : Covered A 26 L 2289018711664711724 := ascend_exact A mono add h25 1147 (by decide)
  have h27 : Covered A 27 L 1254349466050611030693 := ascend_exact A mono add h26 3283 (by decide)
  have h28 : Covered A 28 L 2423821238924763278052654 := ascend_exact A mono add h27 11589 (by decide)
  have h29 : Covered A 29 L 21264137078175207605193071470 := ascend_exact A mono add h28 52634 (by decide)
  have h30 : Covered A 30 L 1146586445367174073433529432026351 := ascend_exact A mono add h29 323519 (by decide)
  have h31 : Covered A 31 L 546395747434647546852518330741164343000 := ascend_exact A mono add h30 2859243 (by decide)
  have h32 : Covered A 32 L 3558175233454568216783262931441250645242528001 := ascend_exact A mono add h31 39072501 (by decide)
  have h33 : Covered A 33 L 534184523161427253463904865900765330893401333140486465 := ascend_exact A mono add h32 900772702 (by decide)
  have h34 : Covered A 34 L 3462964671117781216693489675381957417269690813489954363993532834 := ascend_exact A mono add h33 38896274833 (by decide)
  have h35 : Covered A 35 L 2058525127773645508884211162786691829614888170062391427801456227935402247915 := ascend_exact A mono add h34 3566640708069 (by decide)
  have hm35 : Covered A 35 L (37282 * 2^235) := fun x hl hu => h35 x hl (hu.trans (Nat.add_le_add_left (by decide) _))
  have hm36 : Covered A 36 L (35629 * 2^282) := ascend_mant A mono add hm35 5874 37 35629 282 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm37 : Covered A 37 L (44529 * 2^338) := ascend_mant A mono add hm36 7681 46 44529 338 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm38 : Covered A 38 L (33431 * 2^406) := ascend_mant A mono add hm37 9226 57 33431 406 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm39 : Covered A 39 L (35910 * 2^487) := ascend_mant A mono add hm38 6602 71 35910 487 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm40 : Covered A 40 L (44948 * 2^584) := ascend_mant A mono add hm39 7693 87 44948 584 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm41 : Covered A 41 L (38820 * 2^701) := ascend_mant A mono add hm40 10617 106 38820 701 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm42 : Covered A 42 L (42952 * 2^841) := ascend_mant A mono add hm41 6802 130 42952 841 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm43 : Covered A 43 L (48495 * 2^1009) := ascend_mant A mono add hm42 6941 158 48495 1009 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm44 : Covered A 44 L (42536 * 2^1211) := ascend_mant A mono add hm43 10780 191 42536 1211 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm45 : Covered A 45 L (47953 * 2^1453) := ascend_mant A mono add hm44 6928 232 47953 1453 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm46 : Covered A 46 L (36523 * 2^1744) := ascend_mant A mono add hm45 9363 280 36523 1744 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm47 : Covered A 47 L (60548 * 2^2092) := ascend_mant A mono add hm46 10186 338 60548 2092 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm48 : Covered A 48 L (42058 * 2^2511) := ascend_mant A mono add hm47 8540 408 42058 2511 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm49 : Covered A 49 L (47292 * 2^3013) := ascend_mant A mono add hm48 6912 492 47292 3013 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm50 : Covered A 50 L (35919 * 2^3616) := ascend_mant A mono add hm49 9337 592 35919 3616 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm51 : Covered A 51 L (39124 * 2^4339) := ascend_mant A mono add hm50 6697 713 39124 4339 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm52 : Covered A 52 L (32877 * 2^5207) := ascend_mant A mono add hm51 10327 857 32877 5207 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm53 : Covered A 53 L (40418 * 2^6248) := ascend_mant A mono add hm52 7558 1031 40418 6248 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm54 : Covered A 54 L (59526 * 2^7497) := ascend_mant A mono add hm53 9049 1239 59526 7497 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm55 : Covered A 55 L (41209 * 2^8997) := ascend_mant A mono add hm54 8511 1489 41209 8997 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm56 : Covered A 56 L (53032 * 2^10796) := ascend_mant A mono add hm55 7908 1789 53032 10796 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm57 : Covered A 57 L (62459 * 2^12955) := ascend_mant A mono add hm56 7240 2149 62459 12955 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm58 : Covered A 58 L (33102 * 2^15547) := ascend_mant A mono add hm57 6513 2581 33102 15547 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm59 : Covered A 59 L (40772 * 2^18656) := ascend_mant A mono add hm58 7569 3099 40772 18656 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm60 : Covered A 60 L (45554 * 2^22387) := ascend_mant A mono add hm59 6869 3721 45554 22387 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm61 : Covered A 61 L (59804 * 2^26864) := ascend_mant A mono add hm60 8068 4467 59804 26864 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm62 : Covered A 62 L (54686 * 2^32237) := ascend_mant A mono add hm61 11241 5362 54686 32237 (by omega) (by omega) (by norm_num) (by norm_num)
  have hm63 : Covered A 63 L (37225 * 2^38685) := ascend_mant A mono add hm62 8368 6437 37225 38685 (by omega) (by omega) (by norm_num) (by norm_num)
  intro x hl hu
  apply hm63 x hl
  apply hu.trans
  apply Nat.add_le_add_left
  calc 2^38690 = 2^5 * 2^38685 := by rw [← pow_add]
    _ ≤ 37225 * 2^38685 := Nat.mul_le_mul_right _ (by norm_num)

theorem mid_powers (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 27) : WithPowers 63 (n^6 - (n-1)^6) := by
  interval_cases n
  · exact ⟨List.replicate 1 16 ++ List.replicate 1 13 ++ List.replicate 1 7 ++ List.replicate 2 5 ++ List.replicate 3 4 ++ List.replicate 1 3 ++ List.replicate 2 2 ++ List.replicate 52 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 17 ++ List.replicate 1 12 ++ List.replicate 1 8 ++ List.replicate 1 7 ++ List.replicate 2 6 ++ List.replicate 1 5 ++ List.replicate 2 3 ++ List.replicate 42 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 18 ++ List.replicate 1 9 ++ List.replicate 2 6 ++ List.replicate 1 5 ++ List.replicate 4 3 ++ List.replicate 7 2 ++ List.replicate 19 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 18 ++ List.replicate 1 14 ++ List.replicate 1 10 ++ List.replicate 2 8 ++ List.replicate 16 2 ++ List.replicate 15 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 19 ++ List.replicate 1 13 ++ List.replicate 1 10 ++ List.replicate 1 7 ++ List.replicate 1 6 ++ List.replicate 10 2 ++ List.replicate 14 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 20 ++ List.replicate 1 9 ++ List.replicate 2 7 ++ List.replicate 2 4 ++ List.replicate 3 2 ++ List.replicate 28 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 20 ++ List.replicate 1 15 ++ List.replicate 1 12 ++ List.replicate 1 7 ++ List.replicate 2 4 ++ List.replicate 3 3 ++ List.replicate 1 2 ++ List.replicate 12 1, by decide, by decide, by decide⟩

end A252486Research


/-!
# OEIS A252486 — Pillar B: Singular Series Bounds (`k = 6`, `b = 32`, `s = 64`)
Source: proofs/oeis-a252487.lean (merged on main; Credit: @JohannesDav)
Source: statements/oeis-a252486.lean (Credit: @Rickxscz)
-/

open scoped BigOperators

namespace A252486Research

noncomputable def sixthB (q a : ℕ) : ℂ :=
  (q:ℂ)⁻¹ * ∑ x ∈ Finset.range q,
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*x^6:ℕ)/(q:ℂ))

theorem zmod_sum_range {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
    ∑ x : ZMod q, f x = ∑ x ∈ Finset.range q, f x := by
  classical
  apply Finset.sum_nbij' ZMod.val (fun x : ℕ => (x:ZMod q))
  · intro x _; exact Finset.mem_range.mpr x.val_lt
  · intro _ _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro x hx; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)
  · intro x _; rw [ZMod.natCast_zmod_val]

theorem sixthB_eq {q : ℕ} [NeZero q] (a : ℕ) :
    sixthB q a = (q:ℂ)⁻¹ * ∑ x : ZMod q, ZMod.stdAddChar ((a:ZMod q)*x^6) := by
  rw [sixthB, zmod_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

theorem sixthB_one (a : ℕ) : sixthB 1 a = 1 := by simp [sixthB]

theorem shifted_primitive {q : ℕ} [NeZero q] {a : ℕ} (hc : a.Coprime q) :
    (ZMod.stdAddChar.mulShift (a:ZMod q)).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x h
  rw [AddChar.mulShift_apply, (ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff] at h
  apply ((ZMod.isUnit_iff_coprime a q).mpr hc).mul_left_cancel
  simpa using h

private def joinRes {m n : ℕ} (u : ZMod m × ZMod n) : ZMod (m*n) :=
  ↑(n*u.1.val + m*u.2.val)

private theorem join_bij {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    Function.Bijective (@joinRes m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [ZMod.card]⟩
  intro u v huv
  change (↑(n*u.1.val+m*u.2.val) : ZMod (m*n)) = ↑(n*v.1.val+m*v.2.val) at huv
  have he := (ZMod.natCast_eq_natCast_iff ..).mp huv
  apply Prod.ext
  · have h := he.of_dvd (dvd_mul_right m n)
    have hv : m*u.2.val ≡ m*v.2.val [MOD m] := by simp [Nat.ModEq]
    exact ZMod.val_injective m ((Nat.ModEq.cancel_left_of_coprime hc (hv.add_right_cancel h)).eq_of_lt_of_lt u.1.val_lt v.1.val_lt)
  · have h := he.of_dvd (dvd_mul_left n m)
    have hv : n*u.1.val ≡ n*v.1.val [MOD n] := by simp [Nat.ModEq]
    exact ZMod.val_injective n ((Nat.ModEq.cancel_left_of_coprime hc.symm (hv.add_left_cancel h)).eq_of_lt_of_lt u.2.val_lt v.2.val_lt)

private theorem char_at {q : ℕ} [NeZero q] (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q)^6) =
     Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*k^6 : ℕ)/q) := by
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

private theorem char_factor {m n : ℕ} [NeZero m] [NeZero n] (a i : ℕ) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(↑(n*i) : ZMod (m*n))^6) =
    ZMod.stdAddChar ((↑(a*n^5): ZMod m)*(i : ZMod m)^6) := by
  rw [char_at, char_at]
  congr 1; push_cast; field_simp

private theorem char_factor' {m n : ℕ} [NeZero m] [NeZero n] (a i : ℕ) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(↑(m*i) : ZMod (m*n))^6) =
    ZMod.stdAddChar ((↑(a*m^5): ZMod n)*(i : ZMod n)^6) := by
  rw [char_at, char_at]
  congr 1; push_cast; field_simp

private theorem join_formula {m n : ℕ} [NeZero m] [NeZero n] (a : ℕ) (u : ZMod m × ZMod n) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(joinRes u)^6) =
      ZMod.stdAddChar ((↑(a*n^5): ZMod m)*u.1^6) * ZMod.stdAddChar ((↑(a*m^5):ZMod n)*u.2^6) := by
  let x : ZMod (m*n) := ↑(n*u.1.val)
  let y : ZMod (m*n) := ↑(m*u.2.val)
  have hxy : x*y=0 := by
    dsimp [x,y]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨u.1.val*u.2.val, by ring⟩
  have hpow : (x+y)^6 = x^6+y^6 := by
    linear_combination (6*x^4+15*x^3*y+20*x^2*y^2+15*x*y^3+6*y^4)*hxy
  have hj : joinRes u = x+y := Nat.cast_add ..
  rw [hj, hpow, mul_add, ZMod.stdAddChar.map_add_eq_mul]
  dsimp only [x,y]
  rw [char_factor, char_factor', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem sixthB_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a : ℕ) :
    sixthB (m*n) a = sixthB m (a*n^5)*sixthB n (a*m^5) := by
  simp only [sixthB_eq, Nat.cast_mul, mul_inv_rev]
  have hh := Fintype.sum_bijective _ (join_bij hc)
    (fun u => ZMod.stdAddChar ((a:ZMod (m*n))*(joinRes u)^6))
    (fun x : ZMod (m*n) => ZMod.stdAddChar ((a:ZMod (m*n))*x^6)) (fun _ => rfl)
  rw [← hh, Fintype.sum_prod_type]
  simp_rw [join_formula, ← Finset.mul_sum, ← Finset.sum_mul]
  push_cast; ring

section FieldGauss
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem sixth_fiber_bound (b : K) :
    (Finset.univ.filter (fun x : K => x^6=b)).card ≤ 6 := by
  classical
  have he : Finset.univ.filter (fun x : K => x^6=b) = (Polynomial.nthRoots 6 b).toFinset := by
    ext x; simp [Polynomial.mem_nthRoots (by decide : 0<6)]
  rw [he]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 b)

def transform (ψ : AddChar K ℂ) (w : K → ℝ) (a : K) : ℂ :=
  ∑ x : K, (w x : ℂ)*ψ (a*x)

private theorem prod_transform (ψ : AddChar K ℂ) (w : K → ℝ) (a : K) :
    transform ψ w a * (starRingEnd ℂ) (transform ψ w a) =
    ∑ x : K, ∑ y : K, (w x * w y : ℝ) * ψ (a*(x-y)) := by
  simp only [transform, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
    ← ψ.map_neg_eq_conj, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [mul_sub, sub_eq_add_neg, ψ.map_add_eq_mul]; ring

theorem finite_plancherel {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (w : K → ℝ) :
    ∑ a : K, ‖transform ψ w a‖^2 = Fintype.card K * ∑ x : K, w x^2 := by
  apply Complex.ofReal_inj.mp
  push_cast
  have hh (a : K) : ((‖transform ψ w a‖ : ℝ) : ℂ)^2 =
      ∑ x : K, ∑ y : K, (w x * w y : ℝ) * ψ (a*(x-y)) := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, prod_transform]
  simp_rw [hh]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : K, ∑ y : K, (w x*w y : ℝ) * ∑ a : K, ψ (a*(x-y)) := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [AddChar.sum_mulShift _ hψ, sub_eq_zero]
      simp [mul_ite, Finset.mul_sum, pow_two, mul_comm]

def count6 (z : K) : ℕ := (Finset.univ.filter (fun x : K => x^6=z)).card

private theorem count6_sum {A : Type*} [AddCommMonoid A] (f : K → A) :
    ∑ z : K, count6 z • f z = ∑ x : K, f (x^6) := by
  classical
  calc
    _ = ∑ z : K, ∑ x ∈ Finset.univ.filter (fun x : K => x^6=z), f (x^6) := by
      apply Finset.sum_congr rfl; intro z _
      rw [count6, ← Finset.sum_const]
      apply Finset.sum_congr rfl; intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

def weight6 (x : K) : ℝ := count6 x - 1

theorem weight6_energy : ∑ x : K, weight6 x ^ 2 ≤ 5 * ((Fintype.card K : ℝ)-1) := by
  classical
  have hzero : count6 (0 : K) = 1 := by
    have h : Finset.univ.filter (fun x : K => x^6=0) = {0} := by ext; simp
    rw [count6, h, Finset.card_singleton]
  have hcount : ∑ x : K, (count6 x : ℝ) = Fintype.card K := by
    simpa using (count6_sum (fun _ : K => (1 : ℝ)))
  calc
    _ ≤ ∑ x : K, (4*(count6 x : ℝ)+1-if x=0 then 5 else 0) := by
      apply Finset.sum_le_sum; intro x _
      by_cases hx : x=0
      · subst x; norm_num [weight6, hzero]
      · rw [if_neg hx, weight6]
        have hu : (count6 x : ℝ) ≤ 6 := by exact_mod_cast sixth_fiber_bound x
        have hn : (0 : ℝ) ≤ count6 x := by positivity
        nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
      simp; ring

def powSum6 (ψ : AddChar K ℂ) (a : K) : ℂ := ∑ x : K, ψ (a*x^6)

private theorem transform_weight6 {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (a : K) :
    transform ψ weight6 a = powSum6 ψ a - if a=0 then Fintype.card K else 0 := by
  simp only [transform, weight6, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
    Finset.sum_sub_distrib]
  congr 1
  · simpa [nsmul_eq_mul, powSum6] using count6_sum (fun x : K => ψ (a*x))
  · simpa only [mul_comm a] using AddChar.sum_mulShift a hψ

private theorem weight6_bilinear {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ∑ a : K, (weight6 a : ℂ)* transform ψ weight6 a = ((Fintype.card K : ℂ)-1) * powSum6 ψ 1 := by
  classical
  have hzero : count6 (0 : K) = 1 := by
    have h : Finset.univ.filter (fun x : K => x^6=0) = {0} := by ext; simp
    rw [count6, h, Finset.card_singleton]
  have h1 : ∑ a : K, powSum6 ψ a = Fintype.card K := by
    unfold powSum6; rw [Finset.sum_comm]
    have hinner (x : K) : ∑ a : K, ψ (a*x^6) = if x = 0 then (Fintype.card K : ℂ) else 0 := by
      have h := AddChar.sum_mulShift (x^6) hψ
      by_cases hx : x = 0
      · subst hx; simp
      · have hx6 : x^6 ≠ 0 := pow_ne_zero 6 hx
        simp only [if_neg hx, if_neg hx6, Nat.cast_zero] at h ⊢
        simpa only [mul_comm] using h
    simp_rw [hinner]; simp
  have h2 (x : K) (hx : x ≠ 0) : powSum6 ψ (x^6) = powSum6 ψ 1 := by
    simp only [powSum6, one_mul, ← mul_pow]
    exact Fintype.sum_bijective _ (mulLeft_bijective₀ x hx) _ _ (fun _ => rfl)
  have h3 : ∑ x : K, powSum6 ψ (x^6) =
      (Fintype.card K : ℂ) + ((Fintype.card K : ℂ)-1)*powSum6 ψ 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hz : powSum6 ψ ((0:K)^6) = Fintype.card K := by simp [powSum6]
    rw [hz]; congr 1
    change ∑ x ∈ Finset.univ.erase (0:K), powSum6 ψ (x^6) = _
    rw [Finset.sum_congr rfl (fun x hx => h2 x (Finset.mem_erase.mp hx).1), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance), Nat.cast_one]
  calc
    _ = (∑ a : K, (count6 a : ℂ)*powSum6 ψ a) - ∑ a : K, powSum6 ψ a := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [transform_weight6 hψ]
      by_cases ha : a=0
      · subst a; simp [weight6, hzero]
      · simp [ha, weight6, sub_mul]
    _ = _ := by
      have hc := count6_sum (powSum6 ψ)
      simp only [nsmul_eq_mul] at hc
      rw [hc, h1, h3]; ring

theorem sixth_gauss_bound {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ‖∑ x : K, ψ (x^6)‖ ≤ 5 * Real.sqrt (Fintype.card K) := by
  let E := ∑ a : K, weight6 a ^ 2
  have he : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsize : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hnorm : ((Fintype.card K : ℝ)-1)*‖powSum6 ψ 1‖ ≤ Real.sqrt (Fintype.card K)*E := by
    calc
      _ = ‖((Fintype.card K : ℂ)-1)*powSum6 ψ 1‖ := by
        rw [norm_mul]
        have hc : ((Fintype.card K : ℂ)-1) = (((Fintype.card K : ℝ)-1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ ∑ a : K, ‖weight6 a‖ * ‖transform ψ weight6 a‖ := by
        rw [← weight6_bilinear hψ]
        simpa only [norm_mul, Complex.norm_real] using
          (norm_sum_le (Finset.univ : Finset K) (fun a => (weight6 a : ℂ)*transform ψ weight6 a))
      _ ≤ Real.sqrt (∑ a : K, ‖weight6 a‖^2) *
            Real.sqrt (∑ a : K, ‖transform ψ weight6 a‖^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by
        simp_rw [Real.norm_eq_abs, sq_abs]
        rw [finite_plancherel hψ, Real.sqrt_mul (by positivity : 0≤(Fintype.card K : ℝ))]
        change E.sqrt * ((Fintype.card K : ℝ).sqrt * E.sqrt) = _
        rw [← mul_assoc, mul_comm E.sqrt, mul_assoc, Real.mul_self_sqrt he]
  have hb : E ≤ 5*((Fintype.card K : ℝ)-1) := weight6_energy
  have h := hnorm.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  have hf : ‖powSum6 ψ 1‖ ≤ 5*Real.sqrt (Fintype.card K) := by
    apply (le_of_mul_le_mul_left (a := (Fintype.card K : ℝ)-1) _ (by linarith))
    convert h using 1; ring
  simpa only [powSum6, one_mul] using hf

theorem sixth_quad_gauss_norm_sq {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (h2 : (2 : K) ≠ 0) :
    ‖∑ x : K, ψ (x^2)‖^2 = Fintype.card K := by
  apply Complex.ofReal_inj.mp
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_sum, ← ψ.map_neg_eq_conj, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x : K, ∑ y : K, ψ (x^2 - (x+y)^2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      have he := (Fintype.sum_equiv (Equiv.addRight x)
        (fun y => ψ (x^2) * ψ (-(y+x)^2)) (fun z => ψ (x^2) * ψ (-z^2)) (fun _ => rfl)).symm
      rw [he]
      apply Finset.sum_congr rfl; intro y _
      rw [← ψ.map_add_eq_mul]; congr 1; ring
    _ = ∑ y : K, ψ (-y^2) * ∑ x : K, ψ (x * (-2*y)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [← ψ.map_add_eq_mul]; congr 1; ring
    _ = _ := by
      have hneg2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
      simp_rw [AddChar.sum_mulShift _ hψ, mul_eq_zero, or_iff_right hneg2]
      simp

theorem sixth_gauss_mod3 {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    (h2 : (2 : K) ≠ 0) (hc : ¬3 ∣ Fintype.card K - 1) :
    ‖∑ x : K, ψ (x^6)‖ = Real.sqrt (Fintype.card K) := by
  have hcop : (Nat.card Kˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
    exact (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr hc).symm
  have hsur : Function.Surjective (fun x : K => x^3) := by
    intro x
    by_cases hx : x=0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨u, hu⟩ := hcop.pow_left_bijective.surjective (Units.mk0 x hx)
    exact ⟨u, by simpa using congrArg Units.val hu⟩
  have hb := Finite.surjective_iff_bijective.mp hsur
  have heq : ∑ x : K, ψ (x^6) = ∑ x : K, ψ (x^2) := by
    rw [show (fun x : K => ψ (x^6)) = (fun x : K => ψ ((x^3)^2)) by ext x; ring_nf]
    exact Fintype.sum_bijective _ hb _ _ (fun _ => rfl)
  rw [heq]
  have hsq := sixth_quad_gauss_norm_sq hψ h2
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

end FieldGauss

private theorem sixth_shift {R : Type*} [CommRing R] {h : R}
    (hh : 3*h^2 = 0) (h3 : h^3 = 0) (x : R) :
    (x+h)^6 = x^6 + 6*h*x^5 := by
  linear_combination (5*x^4)*hh + (20*x^3 + 15*x^2*h + 6*x*h^2 + h^3)*h3

private theorem slope_shift {R : Type*} [CommRing R] {h : R}
    (hh : 3*h^2 = 0) (h3 : h^3 = 0) (x : R) :
    6*h*(x+h)^5 = 6*h*x^5 := by
  linear_combination (10*x^4)*hh + (60*x^3 + 60*x^2*h + 30*x*h^2 + 6*h^3)*h3

theorem sixth_stationary_sum {q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hp : ψ.IsPrimitive) (h : ZMod q) (hh : 3*h^2 = 0) (h3 : h^3 = 0) :
    ∑ x : ZMod q, (if 6*h*x^5 ≠ 0 then ψ (x^6) else 0) = 0 := by
  classical
  have hconst (x : ZMod q) (k : ℕ) : (6*h*(x+(k:ZMod q)*h)^5) = 6*h*x^5 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, slope_shift hh h3, ih]
  have heval (x : ZMod q) (k : ℕ) : ψ ((x+(k:ZMod q)*h)^6) = ψ (x^6) * (ψ (6*h*x^5))^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, sixth_shift hh h3, hconst x k,
        ψ.map_add_eq_mul, ih, pow_succ]; ring
  have hvan (x : ZMod q) (hx : 6*h*x^5 ≠ 0) :
      ∑ k ∈ Finset.range q, (if 6*h*(x+(k:ZMod q)*h)^5 ≠ 0 then ψ ((x+(k:ZMod q)*h)^6) else 0) = 0 := by
    have hne : ψ (6*h*x^5) ≠ 1 := fun hone => hx ((hp.zmod_char_eq_one_iff q _).mp hone)
    have hpow : (ψ (6*h*x^5))^q = 1 := by
      rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ψ.map_zero_eq_one]
    calc
      _ = ∑ k ∈ Finset.range q, ψ (x^6) * (ψ (6*h*x^5))^k := by
        apply Finset.sum_congr rfl; intro k _
        rw [hconst x k, if_pos hx, heval x k]
      _ = ψ (x^6) * ∑ k ∈ Finset.range q, (ψ (6*h*x^5))^k := (Finset.mul_sum ..).symm
      _ = 0 := by rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]
  have hqpos : 0 < q := NeZero.pos q
  have hsum_eq : (q : ℂ) * ∑ x : ZMod q, (if 6*h*x^5 ≠ 0 then ψ (x^6) else 0) =
      ∑ k ∈ Finset.range q, ∑ x : ZMod q,
        (if 6*h*(x+(k:ZMod q)*h)^5 ≠ 0 then ψ ((x+(k:ZMod q)*h)^6) else 0) := by
    calc
      _ = ∑ _k ∈ Finset.range q, ∑ x : ZMod q, (if 6*h*x^5 ≠ 0 then ψ (x^6) else 0) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
        apply Finset.sum_congr rfl; intro k _
        exact (Fintype.sum_equiv (Equiv.addRight ((k:ZMod q)*h)) _ _ (fun _ => rfl)).symm
  rw [Finset.sum_comm] at hsum_eq
  have hrhs : ∑ x : ZMod q, ∑ k ∈ Finset.range q,
      (if 6*h*(x+(k:ZMod q)*h)^5 ≠ 0 then ψ ((x+(k:ZMod q)*h)^6) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    by_cases hx : 6*h*x^5 = 0
    · apply Finset.sum_eq_zero; intro k _
      simp [hconst x k, hx]
    · exact hvan x hx
  rw [hrhs] at hsum_eq
  exact (mul_eq_zero.mp hsum_eq).resolve_left (by exact_mod_cast hqpos.ne')

private theorem sum_on_multiples {p q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hp : ψ.IsPrimitive) (h : ZMod q) (hh : 3*h^2=0) (h3 : h^3=0)
    (hc : ∀ x : ZMod q, 6*h*x^5=0 ↔ p ∣ x.val) :
    ∑ x : ZMod q, ψ (x^6) = ∑ x : ZMod q, if p ∣ x.val then ψ (x^6) else 0 := by
  classical
  have hs := sixth_stationary_sum ψ hp h hh h3
  calc
    _ = (∑ x : ZMod q, if 6*h*x^5 ≠ 0 then ψ (x^6) else 0) +
        ∑ x : ZMod q, (if p ∣ x.val then ψ (x^6) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      by_cases hd : p ∣ x.val <;> simp [hc, hd]
    _ = _ := by rw [hs, zero_add]

theorem sixth_sum_prime_pow {p : ℕ} (hprime : p.Prime) (hp5 : 5 ≤ p) (j : ℕ)
    [NeZero (p^(j+2))] (ψ : AddChar (ZMod (p^(j+2))) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ x : ZMod (p^(j+2)), ψ (x^6) =
      ∑ x : ZMod (p^(j+2)), if p ∣ x.val then ψ (x^6) else 0 := by
  let h : ZMod (p^(j+2)) := ↑(p^(j+1))
  have hpow (b : ℕ) (hb : j+2 ≤ (j+1)*b) : h^b=0 := by
    dsimp [h]; rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]; exact pow_dvd_pow p hb
  apply sum_on_multiples ψ hψ h (by rw [hpow 2 (by omega), mul_zero]) (hpow 3 (by omega))
  intro x
  have val : 6*h*x^5 = (((p^(j+1)*(6*x.val^5) : ℕ)) : ZMod (p^(j+2))) := by
    dsimp [h]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [val, ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [show p^(j+2)=p^(j+1)*p by rw [pow_succ],
      Nat.mul_dvd_mul_iff_left (pow_pos hprime.pos _), hprime.dvd_mul]
  constructor
  · rintro (hd|hd)
    · have := Nat.le_of_dvd (by decide : 0<6) hd
      by_cases he : p = 5
      · subst he; norm_num at hd
      · have h6 : p = 6 := by omega
        subst h6; exact absurd hprime (by decide)
    · exact hprime.dvd_of_dvd_pow hd
  · exact fun hd => Or.inr (dvd_pow hd (by decide : 5≠0))

theorem sixth_sum_two_pow (j : ℕ) (ψ : AddChar (ZMod (2^(j+4))) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ x : ZMod (2^(j+4)), ψ (x^6) =
      ∑ x : ZMod (2^(j+4)), if 2 ∣ x.val then ψ (x^6) else 0 := by
  let h : ZMod (2^(j+4)) := ↑(2^(j+2) : ℕ)
  have hpow (b : ℕ) (hb : j+4 ≤ (j+2)*b) : h^b=0 := by
    dsimp [h]; rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]; exact pow_dvd_pow 2 hb
  apply sum_on_multiples ψ hψ h (by rw [hpow 2 (by omega), mul_zero]) (hpow 3 (by omega))
  intro x
  have val : 6*h*x^5 = (((2^(j+3)*(3*x.val^5) : ℕ)) : ZMod (2^(j+4))) := by
    dsimp [h]; push_cast; rw [ZMod.natCast_zmod_val, pow_succ (2 : ZMod (2^(j+4))) (j+2)]; ring
  rw [val, ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [show 2^(j+4)=2^(j+3)*2 by rw [pow_succ], Nat.mul_dvd_mul_iff_left (by positivity),
      Nat.prime_two.dvd_mul]
  constructor
  · rintro (hd|hd)
    · omega
    · exact Nat.prime_two.dvd_of_dvd_pow hd
  · exact fun hd => Or.inr (dvd_pow hd (by decide : 5≠0))

theorem sixth_sum_three_pow (j : ℕ) (ψ : AddChar (ZMod (3^(j+3))) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ x : ZMod (3^(j+3)), ψ (x^6) =
      ∑ x : ZMod (3^(j+3)), if 3 ∣ x.val then ψ (x^6) else 0 := by
  let h : ZMod (3^(j+3)) := ↑(3^(j+1) : ℕ)
  have hh : 3*h^2 = ((3^(1+(j+1)*2) : ℕ) : ZMod (3^(j+3))) := by
    dsimp [h]; push_cast; rw [pow_add (3 : ZMod (3^(j+3))) 1 ((j+1)*2), pow_mul, pow_one]
  have h3 : h^3 = ((3^((j+1)*3) : ℕ) : ZMod (3^(j+3))) := by
    dsimp [h]; push_cast; rw [pow_mul]
  apply sum_on_multiples ψ hψ h
    (hh.trans ((ZMod.natCast_eq_zero_iff ..).mpr (pow_dvd_pow 3 (by omega))))
    (h3.trans ((ZMod.natCast_eq_zero_iff ..).mpr (pow_dvd_pow 3 (by omega))))
  intro x
  have val : 6*h*x^5 = (((3^(j+2)*(2*x.val^5) : ℕ)) : ZMod (3^(j+3))) := by
    dsimp [h]; push_cast; rw [ZMod.natCast_zmod_val, pow_succ (3 : ZMod (3^(j+3))) (j+1)]; ring
  rw [val, ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [show 3^(j+3)=3^(j+2)*3 by rw [pow_succ], Nat.mul_dvd_mul_iff_left (by positivity),
      (by decide : Nat.Prime 3).dvd_mul]
  constructor
  · rintro (hd|hd)
    · omega
    · exact (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
  · exact fun hd => Or.inr (dvd_pow hd (by decide : 5≠0))

private theorem sum_multiples_as_range {p q m : ℕ} [NeZero q] (hp : 0 < p) (hq : q=p*m)
    (f : ZMod q → ℂ) :
    (∑ x : ZMod q, if p ∣ x.val then f x else 0) =
      ∑ y ∈ Finset.range m, f (↑(p*y)) := by
  classical
  rw [← Finset.sum_filter]
  have ht (y : ℕ) (hy : y ∈ Finset.range m) : p*y < q := by
    rw [hq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hy) hp
  have hv (x : ZMod q) (hx : x ∈ Finset.univ.filter (fun z : ZMod q => p ∣ z.val)) :
      ↑(p*(x.val/p)) = x := by
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2, ZMod.natCast_zmod_val]
  apply Finset.sum_nbij' (fun x : ZMod q => x.val/p) (fun y : ℕ => (↑(p*y) : ZMod q))
  · intro x hx
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [← hq, Nat.mul_comm m p] using x.val_lt)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt (ht y hy)]; exact dvd_mul_right p y⟩
  · exact hv
  · intro y hy
    rw [ZMod.val_natCast_of_lt (ht y hy), Nat.mul_div_cancel_left y hp]
  · intro x hx; rw [hv x hx]

theorem sixth_small_level {p t : ℕ} (hp : 0<p) (ht : t+1≤6) [NeZero (p^(t+1))]
    (ψ : AddChar (ZMod (p^(t+1))) ℂ)
    (hs : ∑ x : ZMod (p^(t+1)), ψ (x^6) =
      ∑ x : ZMod (p^(t+1)), if p ∣ x.val then ψ (x^6) else 0) :
    ∑ x : ZMod (p^(t+1)), ψ (x^6) = (p^t : ℕ) := by
  rw [hs, sum_multiples_as_range hp (pow_succ' p t)]
  have hzero (y : ℕ) : (↑(p*y) : ZMod (p^(t+1)))^6 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
    exact (pow_dvd_pow p ht).trans (dvd_mul_right _ _)
  have hterm (y : ℕ) : ψ ((↑(p*y) : ZMod (p^(t+1)))^6) = 1 := by
    rw [hzero y, ψ.map_zero_eq_one]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow]

private theorem sum_period_blocks (m k : ℕ) (f : ℕ → ℂ) (hf : Function.Periodic f m) :
    ∑ y ∈ Finset.range (k*m), f y = (k:ℂ) * ∑ y ∈ Finset.range m, f y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ y ∈ Finset.range m, f (k*m+y) = ∑ y ∈ Finset.range m, f y := by
      apply Finset.sum_congr rfl; intro y _
      rw [add_comm]; exact hf.nat_mul k y
    rw [hshift]; push_cast; ring

theorem sixth_large_level {p r : ℕ} (hp : 0<p) [NeZero (p^(r+6))] [NeZero (p^r)]
    (a : ℕ)
    (hs : ∑ x : ZMod (p^(r+6)), ZMod.stdAddChar ((a:ZMod (p^(r+6)))*x^6) =
      ∑ x : ZMod (p^(r+6)), if p ∣ x.val then ZMod.stdAddChar ((a:ZMod (p^(r+6)))*x^6) else 0) :
    ∑ x : ZMod (p^(r+6)), ZMod.stdAddChar ((a:ZMod (p^(r+6)))*x^6) =
      (p^5 : ℕ) * ∑ x : ZMod (p^r), ZMod.stdAddChar ((a:ZMod (p^r))*x^6) := by
  have hq : p^(r+6) = p*p^(r+5) := by rw [← pow_succ', show r+5+1=r+6 by omega]
  have hsplit : p^(r+5) = p^5*p^r := by rw [← pow_add, Nat.add_comm]
  rw [hs, sum_multiples_as_range hp hq, hsplit]
  let f : ℕ → ℂ := fun y => ZMod.stdAddChar ((a:ZMod (p^(r+6)))*(↑(p*y) : ZMod (p^(r+6)))^6)
  have hf_eq (y : ℕ) : f y = ZMod.stdAddChar ((a:ZMod (p^r))*(y:ZMod (p^r))^6) := by
    dsimp [f]; rw [char_at, char_at]; congr 1; push_cast
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [pow_add (p : ℂ) r 6]; field_simp
  have hper : Function.Periodic f (p^r) := by
    intro y; rw [hf_eq, hf_eq]
    have hcast : ((y + p^r : ℕ) : ZMod (p^r)) = (y : ZMod (p^r)) := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [hcast]
  rw [show (∑ y ∈ Finset.range (p^5*p^r), f y) = (p^5 : ℕ) * ∑ y ∈ Finset.range (p^r), f y from
    sum_period_blocks (p^r) (p^5) f hper]
  congr 1; rw [zmod_sum_range]
  apply Finset.sum_congr rfl; intro y _; exact hf_eq y

private theorem local_nonunits {p t a : ℕ} (hp : p.Prime) (ht : 2≤t)
    (ht2 : p=2 → 4≤t) (ht3 : p=3 → 3≤t) [NeZero (p^t)] (hc : a.Coprime (p^t)) :
    let ψ := ZMod.stdAddChar.mulShift (a : ZMod (p^t))
    ∑ x, ψ (x^6) = ∑ x : ZMod (p^t), if p ∣ x.val then ψ (x^6) else 0 := by
  by_cases h2 : p=2
  · subst p
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (ht2 rfl)
    have ht_eq : t = j+4 := by omega
    clear hj; subst t
    exact sixth_sum_two_pow j _ (shifted_primitive hc)
  · by_cases h3 : p=3
    · subst p
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (ht3 rfl)
      have ht_eq : t = j+3 := by omega
      clear hj; subst t
      exact sixth_sum_three_pow j _ (shifted_primitive hc)
    · have hp5 : 5 ≤ p := by
        have h2le := hp.two_le
        have : p ≠ 0 := by omega
        have : p ≠ 1 := hp.ne_one
        have : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ht
      have ht_eq : t = j+2 := by omega
      clear hj; subst t
      exact sixth_sum_prime_pow hp hp5 j _ (shifted_primitive hc)

theorem sixthB_small_level {p t a : ℕ} (hp : p.Prime) (ht : 2≤t) (ht' : t≤6)
    (ht2 : p=2 → 4≤t) (ht3 : p=3 → 3≤t) (hc : a.Coprime (p^t)) :
    sixthB (p^t) a = (p:ℂ)⁻¹ := by
  haveI : NeZero (p^t) := ⟨pow_ne_zero t hp.ne_zero⟩
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (by omega : 1≤t)
  have hu' : t = u+1 := by omega
  clear hu; subst t
  rw [sixthB_eq]
  have hs := local_nonunits hp ht ht2 ht3 hc
  have hsum := sixth_small_level hp.pos ht' (ZMod.stdAddChar.mulShift (a:ZMod (p^(u+1)))) hs
  simp only [AddChar.mulShift_apply] at hsum
  rw [hsum]
  push_cast
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_succ]; field_simp

theorem sixthB_raise {p r a : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hc : a.Coprime (p^(r+6))) :
    sixthB (p^(r+6)) a = (p:ℂ)⁻¹ * sixthB (p^r) a := by
  have : NeZero (p^(r+6)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [sixthB_eq, sixthB_eq]
  have hs := local_nonunits hp (by omega) (fun _ => by omega) (fun _ => by omega) hc
  simp only [AddChar.mulShift_apply] at hs
  rw [sixth_large_level hp.pos a hs]
  push_cast
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_add (p : ℂ) r 6]; field_simp

theorem sixthB_prime {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ‖sixthB p a‖ ≤ 5 * Real.sqrt p / p := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [sixthB_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have h := sixth_gauss_bound (shifted_primitive hc)
  simp only [AddChar.mulShift_apply, ZMod.card] at h
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem sixthB_prime_mod3 {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hc : a.Coprime p)
    (hnd : ¬3 ∣ p-1) : ‖sixthB p a‖ = Real.sqrt p / p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  rw [sixthB_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have h := sixth_gauss_mod3 (shifted_primitive hc) h2 (by simpa [ZMod.card] using hnd)
  simp only [AddChar.mulShift_apply, ZMod.card] at h
  rw [h, inv_mul_eq_div]

theorem sixthB_two_one {a : ℕ} (hc : a.Coprime 2) : sixthB 2 a = 0 := by
  have ha : a % 2 = 1 := by
    have hg := Nat.gcd_eq_one_iff.mp hc
    by_contra h
    have h0 : a % 2 = 0 := by omega
    have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero h0
    exact absurd (hg 2 h2 (dvd_refl 2)) (by decide)
  rw [sixthB_eq]
  have hsum : ∑ x : ZMod 2, ZMod.stdAddChar ((a:ZMod 2)*x^6) = 0 := by
    have h1 : (a : ZMod 2) = 1 := by
      have hm := ZMod.natCast_mod a 2
      rw [ha] at hm; simpa using hm.symm
    rw [h1]
    have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [h01, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have e0 : ZMod.stdAddChar (1 * (0 : ZMod 2)^6) = 1 := by simp
    have e1 : ZMod.stdAddChar (1 * (1 : ZMod 2)^6) = -1 := by
      rw [one_pow, one_mul, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from Nat.cast_one.symm,
        ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Nat.cast_one, Nat.cast_ofNat]
      rw [show (2 : ℂ) * Real.pi * Complex.I * 1 / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    rw [e0, e1]; ring
  rw [hsum, mul_zero]

/-! ### Exact rational Taylor enclosure for `cos(2π m / q)` and `sin(2π m / q)` -/

private theorem nonneg_of_hasDerivAt {F F' : ℝ → ℝ} (h0 : F 0 = 0)
    (hd : ∀ t, HasDerivAt F (F' t) t) (hpos : ∀ t, 0 ≤ t → 0 ≤ F' t) :
    ∀ t, 0 ≤ t → 0 ≤ F t := by
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        exact hpos t (le_of_lt (by simpa [interior_Ici] using ht)))
  intro t ht
  have := hmono (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) ht ht
  rwa [h0] at this

private theorem cos_taylor_lo (x : ℝ) (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_of_hasDerivAt (F := fun u => u - Real.sin u) (F' := fun u => 1 - Real.cos u) (by simp)
      (fun t => HasDerivAt.sub (hasDerivAt_id t) (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [Real.cos_le_one t])
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t^2/2) :=
    nonneg_of_hasDerivAt (F := fun u => Real.cos u - (1 - u^2/2)) (F' := fun u => u - Real.sin u) (by simp)
      (fun t => ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
      h1
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t^3/6) :=
    nonneg_of_hasDerivAt (F := fun u => Real.sin u - (u - u^3/6)) (F' := fun u => Real.cos u - (1 - u^2/2)) (by simp)
      (fun t => ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      h2
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t^2/2 + t^4/24) - Real.cos t :=
    nonneg_of_hasDerivAt (F := fun u => (1 - u^2/2 + u^4/24) - Real.cos u) (F' := fun u => Real.sin u - (u - u^3/6)) (by simp)
      (fun t => ((((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      h3
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t^3/6 + t^5/120) - Real.sin t :=
    nonneg_of_hasDerivAt (F := fun u => (u - u^3/6 + u^5/120) - Real.sin u) (F' := fun u => (1 - u^2/2 + u^4/24) - Real.cos u) (by simp)
      (fun t => ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring))
      h4
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t^2/2 + t^4/24 - t^6/720) :=
    nonneg_of_hasDerivAt (F := fun u => Real.cos u - (1 - u^2/2 + u^4/24 - u^6/720)) (F' := fun u => (u - u^3/6 + u^5/120) - Real.sin u) (by simp)
      (fun t => ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring))
      h5
  linarith [h6 x hx]

private theorem cos_taylor_hi (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 := by
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t^2/2 + t^4/24 - t^6/720) :=
    fun t ht => by linarith [cos_taylor_lo t ht]
  have h7 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t^3/6 + t^5/120 - t^7/5040) :=
    nonneg_of_hasDerivAt (F := fun u => Real.sin u - (u - u^3/6 + u^5/120 - u^7/5040)) (F' := fun u => Real.cos u - (1 - u^2/2 + u^4/24 - u^6/720)) (by simp)
      (fun t => ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring))
      h6
  have h8 : ∀ t, 0 ≤ t → 0 ≤ (1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320) - Real.cos t :=
    nonneg_of_hasDerivAt (F := fun u => (1 - u^2/2 + u^4/24 - u^6/720 + u^8/40320) - Real.cos u) (F' := fun u => Real.sin u - (u - u^3/6 + u^5/120 - u^7/5040)) (by simp)
      (fun t => (((((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320) |>.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      h7
  linarith [h8 x hx]

private def pLoInt (u d : ℤ) : ℤ :=
  let den := 720 * d^6
  (den - 360 * u^2 * d^4 + 30 * u^4 * d^2 - u^6) * 10000 / den

private def pHiInt (u d : ℤ) : ℤ :=
  let den := 40320 * d^8
  let num := (den - 20160 * u^2 * d^6 + 1680 * u^4 * d^4 - 56 * u^6 * d^2 + u^8) * 10000
  (num + den - 1) / den

private theorem pLoInt_le_cos (u d : ℕ) (hd : 0 < d) :
    (pLoInt u d : ℝ) / 10000 ≤ Real.cos ((u : ℝ) / d) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hden : (0:ℤ) < 720 * (d:ℤ)^6 := by positivity
  have hdiv : ((pLoInt u d : ℤ) : ℝ) * (720 * (d:ℝ)^6) ≤
      (720 * (d:ℝ)^6 - 360 * (u:ℝ)^2 * (d:ℝ)^4 + 30 * (u:ℝ)^4 * (d:ℝ)^2 - (u:ℝ)^6) * 10000 := by
    have hz : pLoInt u d * (720 * (d:ℤ)^6) ≤
        (720 * (d:ℤ)^6 - 360 * (u:ℤ)^2 * (d:ℤ)^4 + 30 * (u:ℤ)^4 * (d:ℤ)^2 - (u:ℤ)^6) * 10000 :=
      Int.ediv_mul_le _ hden.ne'
    have hr := (Int.cast_le (R := ℝ)).mpr hz
    push_cast at hr; exact hr
  have ht := cos_taylor_lo ((u:ℝ)/d) (by positivity)
  have heq : 1 - ((u:ℝ)/d)^2/2 + ((u:ℝ)/d)^4/24 - ((u:ℝ)/d)^6/720 =
      (720 * (d:ℝ)^6 - 360 * (u:ℝ)^2 * (d:ℝ)^4 + 30 * (u:ℝ)^4 * (d:ℝ)^2 - (u:ℝ)^6) / (720 * (d:ℝ)^6) := by
    field_simp; ring
  rw [heq] at ht
  have hdenR : (0:ℝ) < 720 * (d:ℝ)^6 := by positivity
  have h1 : (pLoInt u d : ℝ) / 10000 ≤
      (720 * (d:ℝ)^6 - 360 * (u:ℝ)^2 * (d:ℝ)^4 + 30 * (u:ℝ)^4 * (d:ℝ)^2 - (u:ℝ)^6) / (720 * (d:ℝ)^6) := by
    rw [div_le_div_iff₀ (by norm_num) hdenR]; linarith
  exact h1.trans ht

private theorem cos_le_pHiInt (u d : ℕ) (hd : 0 < d) :
    Real.cos ((u : ℝ) / d) ≤ (pHiInt u d : ℝ) / 10000 := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hden : (0:ℤ) < 40320 * (d:ℤ)^8 := by positivity
  let num : ℤ := (40320*(d:ℤ)^8 - 20160*(u:ℤ)^2*(d:ℤ)^6 + 1680*(u:ℤ)^4*(d:ℤ)^4 - 56*(u:ℤ)^6*(d:ℤ)^2 + (u:ℤ)^8) * 10000
  have hdiv : num ≤ pHiInt u d * (40320 * (d:ℤ)^8) := by
    change num ≤ ((num + 40320*(d:ℤ)^8 - 1) / (40320*(d:ℤ)^8)) * (40320*(d:ℤ)^8)
    have hrem := Int.emod_lt_of_pos (num + 40320*(d:ℤ)^8 - 1) hden
    have hdm := Int.mul_ediv_add_emod (num + 40320*(d:ℤ)^8 - 1) (40320*(d:ℤ)^8)
    linarith
  have hdivR : (num : ℝ) ≤ (pHiInt u d : ℝ) * (40320 * (d:ℝ)^8) := by exact_mod_cast hdiv
  have ht := cos_taylor_hi ((u:ℝ)/d) (by positivity)
  have heq : 1 - ((u:ℝ)/d)^2/2 + ((u:ℝ)/d)^4/24 - ((u:ℝ)/d)^6/720 + ((u:ℝ)/d)^8/40320 =
      (40320*(d:ℝ)^8 - 20160*(u:ℝ)^2*(d:ℝ)^6 + 1680*(u:ℝ)^4*(d:ℝ)^4 - 56*(u:ℝ)^6*(d:ℝ)^2 + (u:ℝ)^8) / (40320*(d:ℝ)^8) := by
    field_simp; ring
  rw [heq] at ht
  have hdenR : (0:ℝ) < 40320 * (d:ℝ)^8 := by positivity
  have h1 : (40320*(d:ℝ)^8 - 20160*(u:ℝ)^2*(d:ℝ)^6 + 1680*(u:ℝ)^4*(d:ℝ)^4 - 56*(u:ℝ)^6*(d:ℝ)^2 + (u:ℝ)^8) / (40320*(d:ℝ)^8) ≤
      (pHiInt u d : ℝ) / 10000 := by
    rw [div_le_div_iff₀ hdenR (by norm_num)]
    dsimp [num] at hdivR; push_cast at hdivR; linarith
  exact ht.trans h1

/-- Integer bounds `cosLo q m / 10000 ≤ cos(2π m / q) ≤ cosHi q m / 10000`. -/
def cosBounds (q m : ℕ) : ℤ × ℤ :=
  let u := (4 * m) % (4 * q)
  if u ≤ q then
    (pLoInt (u * 31416) (20000 * q), pHiInt (u * 31415) (20000 * q))
  else if u ≤ 2 * q then
    let r := 2 * q - u
    (-pHiInt (r * 31415) (20000 * q), -pLoInt (r * 31416) (20000 * q))
  else if u ≤ 3 * q then
    let r := u - 2 * q
    (-pHiInt (r * 31415) (20000 * q), -pLoInt (r * 31416) (20000 * q))
  else
    let r := 4 * q - u
    (pLoInt (r * 31416) (20000 * q), pHiInt (r * 31415) (20000 * q))

private theorem cos_quad_bound {r q : ℕ} (hq : 0 < q) (hr : r ≤ q) :
    (pLoInt (r * 31416) (20000 * q) : ℝ) / 10000 ≤ Real.cos (Real.pi * (r : ℝ) / (2 * q)) ∧
    Real.cos (Real.pi * (r : ℝ) / (2 * q)) ≤ (pHiInt (r * 31415) (20000 * q) : ℝ) / 10000 := by
  have hpi_lo : (31415 : ℝ) / 10000 ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hrR : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hrq : (r:ℝ) ≤ q := by exact_mod_cast hr
  have htheta_lo : ((r * 31415 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ) ≤ Real.pi * (r:ℝ) / (2 * q) := by
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpi_lo hrR]
  have htheta_hi : Real.pi * (r:ℝ) / (2 * q) ≤ ((r * 31416 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ) := by
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpi_hi hrR]
  have hhi_pi : ((r * 31416 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ) ≤ Real.pi := by
    push_cast; rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d4] : (3.1415:ℝ) ≤ Real.pi) hqR.le]
  have hmid_pi : Real.pi * (r:ℝ) / (2 * q) ≤ Real.pi := htheta_hi.trans hhi_pi
  have hlo_pi : ((r * 31415 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ) ≤ Real.pi := htheta_lo.trans hmid_pi
  have hlo0 : 0 ≤ ((r * 31415 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmid0 : 0 ≤ Real.pi * (r:ℝ) / (2 * q) := div_nonneg (mul_nonneg Real.pi_pos.le hrR) (by linarith)
  have hhi0 : 0 ≤ ((r * 31416 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor
  · have hstep : Real.cos (((r * 31416 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ)) ≤ Real.cos (Real.pi * (r:ℝ) / (2 * q)) :=
      Real.strictAntiOn_cos.antitoneOn (Set.mem_Icc.mpr ⟨hmid0, hmid_pi⟩) (Set.mem_Icc.mpr ⟨hhi0, hhi_pi⟩) htheta_hi
    exact (pLoInt_le_cos (r * 31416) (20000 * q) (by omega)).trans hstep
  · have hstep : Real.cos (Real.pi * (r:ℝ) / (2 * q)) ≤ Real.cos (((r * 31415 : ℕ) : ℝ) / ((20000 * q : ℕ) : ℝ)) :=
      Real.strictAntiOn_cos.antitoneOn (Set.mem_Icc.mpr ⟨hlo0, hlo_pi⟩) (Set.mem_Icc.mpr ⟨hmid0, hmid_pi⟩) htheta_lo
    exact hstep.trans (cos_le_pHiInt (r * 31415) (20000 * q) (by omega))

theorem cosBounds_sound {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ((cosBounds q m).1 : ℝ) / 10000 ≤ Real.cos (2 * Real.pi * (m : ℝ) / q) ∧
    Real.cos (2 * Real.pi * (m : ℝ) / q) ≤ ((cosBounds q m).2 : ℝ) / 10000 := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  let u := (4 * m) % (4 * q)
  have hu_lt : u < 4 * q := Nat.mod_lt _ (by omega)
  have heq_ang : Real.cos (2 * Real.pi * (m : ℝ) / q) = Real.cos (Real.pi * (u : ℝ) / (2 * q)) := by
    have hd := Nat.div_add_mod (4 * m) (4 * q)
    have hR : (4 * m : ℝ) = (4 * q : ℝ) * ((4 * m) / (4 * q) : ℕ) + (u : ℝ) := by
      exact_mod_cast hd.symm
    have harg : 2 * Real.pi * (m : ℝ) / q = Real.pi * (u : ℝ) / (2 * q) + ((4 * m) / (4 * q) : ℕ) * (2 * Real.pi) := by
      field_simp; linarith
    rw [harg, Real.cos_add_nat_mul_two_pi]
  rw [heq_ang]
  unfold cosBounds
  dsimp only
  split_ifs with h1 h2 h3
  · exact cos_quad_bound hq h1
  · have hb := cos_quad_bound hq (r := 2*q - u) (by omega)
    have ha : Real.pi * (u : ℝ) / (2 * q) = Real.pi - Real.pi * ((2*q - u : ℕ) : ℝ) / (2 * q) := by
      rw [Nat.cast_sub (by omega : u ≤ 2*q)]; push_cast; field_simp; ring
    rw [ha, Real.cos_pi_sub]
    push_cast; constructor <;> linarith [hb.1, hb.2]
  · have hb := cos_quad_bound hq (r := u - 2*q) (by omega)
    have ha : Real.pi * (u : ℝ) / (2 * q) = Real.pi * ((u - 2*q : ℕ) : ℝ) / (2 * q) + Real.pi := by
      rw [Nat.cast_sub (by omega : 2*q ≤ u)]; push_cast; field_simp; ring
    rw [ha, Real.cos_add_pi]
    push_cast; constructor <;> linarith [hb.1, hb.2]
  · have hb := cos_quad_bound hq (r := 4*q - u) (by omega)
    have ha : Real.pi * (u : ℝ) / (2 * q) = 2 * Real.pi - Real.pi * ((4*q - u : ℕ) : ℝ) / (2 * q) := by
      rw [Nat.cast_sub (by omega : u ≤ 4*q)]; push_cast; field_simp; ring
    rw [ha, Real.cos_two_pi_sub]
    exact hb

def sinBounds (q m : ℕ) : ℤ × ℤ := cosBounds (4 * q) ((4 * m + 3 * q) % (4 * q))

theorem sinBounds_sound {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ((sinBounds q m).1 : ℝ) / 10000 ≤ Real.sin (2 * Real.pi * (m : ℝ) / q) ∧
    Real.sin (2 * Real.pi * (m : ℝ) / q) ≤ ((sinBounds q m).2 : ℝ) / 10000 := by
  have hb := cosBounds_sound (q := 4 * q) (by omega) ((4 * m + 3 * q) % (4 * q))
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hd := Nat.div_add_mod (4 * m + 3 * q) (4 * q)
  have hR : (4 * m + 3 * q : ℝ) = (4 * q : ℝ) * ((4 * m + 3 * q) / (4 * q) : ℕ) + (((4 * m + 3 * q) % (4 * q) : ℕ) : ℝ) := by
    exact_mod_cast hd.symm
  have htrig : Real.cos (2 * Real.pi * (((4 * m + 3 * q) % (4 * q) : ℕ) : ℝ) / (4 * q)) =
      Real.sin (2 * Real.pi * (m : ℝ) / q) := by
    have harg2 : 2 * Real.pi * (((4 * m + 3 * q) % (4 * q) : ℕ) : ℝ) / (4 * q) +
        (((4 * m + 3 * q) / (4 * q) : ℕ) : ℝ) * (2 * Real.pi) =
        (2 * Real.pi * (m : ℝ) / q - Real.pi / 2) + 2 * Real.pi := by
      field_simp; linarith
    have hc1 := Real.cos_add_nat_mul_two_pi (2 * Real.pi * (((4 * m + 3 * q) % (4 * q) : ℕ) : ℝ) / (4 * q)) ((4 * m + 3 * q) / (4 * q))
    rw [← hc1, harg2, Real.cos_add_two_pi, Real.cos_sub_pi_div_two]
  rw [← htrig]; push_cast at hb; exact hb

def sixthBTable (q M : ℕ) : Prop :=
  ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    let rl := (Finset.range q).sum (fun x => (cosBounds q ((a * x^6) % q)).1)
    let rh := (Finset.range q).sum (fun x => (cosBounds q ((a * x^6) % q)).2)
    let il := (Finset.range q).sum (fun x => (sinBounds q ((a * x^6) % q)).1)
    let ih := (Finset.range q).sum (fun x => (sinBounds q ((a * x^6) % q)).2)
    let rm := max rl.natAbs rh.natAbs
    let im := max il.natAbs ih.natAbs
    rm^2 + im^2 ≤ (M * q * 10)^2

instance (q M : ℕ) : Decidable (sixthBTable q M) := by unfold sixthBTable; infer_instance

theorem sixthB_of_table {q a M : ℕ} (hq : 0 < q) (hc : a.Coprime q) (ht : sixthBTable q M) :
    ‖sixthB q a‖ ≤ (M : ℝ) / 1000 := by
  have ha_mod : (a % q).Coprime q := by
    have hg : (a % q).gcd q = q.gcd a := by
      rw [Nat.gcd_rec q a]
    rw [Nat.coprime_iff_gcd_eq_one, hg, Nat.gcd_comm]
    exact hc.gcd_eq_one
  have hmem : a % q ∈ (Finset.range q).filter (fun b => b.Coprime q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ha_mod⟩
  have htab := ht (a % q) hmem
  dsimp only at htab
  let s := ∑ x ∈ Finset.range q, Complex.exp (2*(Real.pi:ℂ)*Complex.I*((a*x^6 : ℕ):ℂ)/(q:ℂ))
  have hs_eq : sixthB q a = (q:ℂ)⁻¹ * s := rfl
  have hterm (x : ℕ) :
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((a*x^6 : ℕ):ℂ)/(q:ℂ)) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((((a % q)*x^6) % q : ℕ):ℂ)/(q:ℂ)) := by
    have hm1 : (a * x^6) % q = ((a % q) * x^6) % q := by
      simp [Nat.mul_mod]
    have hd := Nat.div_add_mod (a * x^6) q
    rw [hm1] at hd
    have hR : ((a*x^6 : ℕ):ℂ) = (q:ℂ)*((a*x^6)/q : ℕ) + ((((a % q)*x^6) % q : ℕ):ℂ) := by
      exact_mod_cast hd.symm
    have harg : 2*(Real.pi:ℂ)*Complex.I*((a*x^6 : ℕ):ℂ)/(q:ℂ) =
        2*(Real.pi:ℂ)*Complex.I*((((a % q)*x^6) % q : ℕ):ℂ)/(q:ℂ) + (((a*x^6)/q : ℕ):ℤ)*(2*Real.pi*Complex.I) := by
      have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [hR]
      simp only [Int.cast_natCast]
      field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hre_term (x : ℕ) :
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I*((((a % q)*x^6) % q : ℕ):ℂ)/(q:ℂ))).re =
      Real.cos (2 * Real.pi * ((((a % q)*x^6) % q : ℕ) : ℝ) / q) := by
    rw [show 2*(Real.pi:ℂ)*Complex.I*((((a % q)*x^6) % q : ℕ):ℂ)/(q:ℂ) =
        ((2*Real.pi*((((a % q)*x^6) % q : ℕ):ℝ)/q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im]
    ring
  have him_term (x : ℕ) :
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I*((((a % q)*x^6) % q : ℕ):ℂ)/(q:ℂ))).im =
      Real.sin (2 * Real.pi * ((((a % q)*x^6) % q : ℕ) : ℝ) / q) := by
    rw [show 2*(Real.pi:ℂ)*Complex.I*((((a % q)*x^6) % q : ℕ):ℂ)/(q:ℂ) =
        ((2*Real.pi*((((a % q)*x^6) % q : ℕ):ℝ)/q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
  have hre_lo : ((∑ x ∈ Finset.range q, (cosBounds q (((a%q)*x^6)%q)).1 : ℤ) : ℝ) / 10000 ≤ s.re := by
    simp only [s, Complex.re_sum, hterm, hre_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (cosBounds_sound hq _).1)
  have hre_hi : s.re ≤ ((∑ x ∈ Finset.range q, (cosBounds q (((a%q)*x^6)%q)).2 : ℤ) : ℝ) / 10000 := by
    simp only [s, Complex.re_sum, hterm, hre_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (cosBounds_sound hq _).2)
  have him_lo : ((∑ x ∈ Finset.range q, (sinBounds q (((a%q)*x^6)%q)).1 : ℤ) : ℝ) / 10000 ≤ s.im := by
    simp only [s, Complex.im_sum, hterm, him_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (sinBounds_sound hq _).1)
  have him_hi : s.im ≤ ((∑ x ∈ Finset.range q, (sinBounds q (((a%q)*x^6)%q)).2 : ℤ) : ℝ) / 10000 := by
    simp only [s, Complex.im_sum, hterm, him_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (sinBounds_sound hq _).2)
  have abs_bound (lo hi : ℤ) (v : ℝ) (h1 : (lo:ℝ)/10000 ≤ v) (h2 : v ≤ (hi:ℝ)/10000) :
      |v| ≤ ((max lo.natAbs hi.natAbs : ℕ) : ℝ) / 10000 := by
    rw [abs_le]
    have hlo : (lo.natAbs : ℝ) ≥ -(lo : ℝ) := by
      have hz : (-lo : ℤ) ≤ (lo.natAbs : ℤ) := by omega
      have hr : ((-lo : ℤ) : ℝ) ≤ ((lo.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hz
      simpa using hr
    have hhi : (hi.natAbs : ℝ) ≥ (hi : ℝ) := by
      have hz : hi ≤ (hi.natAbs : ℤ) := by omega
      have hr : (hi : ℝ) ≤ ((hi.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hz
      simpa using hr
    have hm1 : (lo.natAbs : ℝ) ≤ (max lo.natAbs hi.natAbs : ℕ) := by exact_mod_cast le_max_left _ _
    have hm2 : (hi.natAbs : ℝ) ≤ (max lo.natAbs hi.natAbs : ℕ) := by exact_mod_cast le_max_right _ _
    constructor <;> linarith
  let rl := ∑ x ∈ Finset.range q, (cosBounds q (((a%q)*x^6)%q)).1
  let rh := ∑ x ∈ Finset.range q, (cosBounds q (((a%q)*x^6)%q)).2
  let il := ∑ x ∈ Finset.range q, (sinBounds q (((a%q)*x^6)%q)).1
  let ih := ∑ x ∈ Finset.range q, (sinBounds q (((a%q)*x^6)%q)).2
  let rm := max rl.natAbs rh.natAbs
  let im := max il.natAbs ih.natAbs
  have hrm : |s.re| ≤ (rm : ℝ) / 10000 := abs_bound rl rh s.re hre_lo hre_hi
  have him : |s.im| ≤ (im : ℝ) / 10000 := abs_bound il ih s.im him_lo him_hi
  have hsq : s.re^2 + s.im^2 ≤ ((M * q * 10 : ℕ) : ℝ)^2 / 10000^2 := by
    have hr2 : s.re^2 ≤ ((rm : ℝ) / 10000)^2 := by
      rw [← sq_abs s.re]; exact pow_le_pow_left₀ (abs_nonneg _) hrm 2
    have hi2 : s.im^2 ≤ ((im : ℝ) / 10000)^2 := by
      rw [← sq_abs s.im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    have htabR : (rm : ℝ)^2 + (im : ℝ)^2 ≤ ((M * q * 10 : ℕ) : ℝ)^2 := by
      exact_mod_cast htab
    rw [div_pow] at hr2 hi2; linarith
  have hnorm_s : ‖s‖ ≤ (M : ℝ) * q / 1000 := by
    have hns : ‖s‖^2 = s.re^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hrhs : ((M * q * 10 : ℕ) : ℝ)^2 / 10000^2 = ((M : ℝ) * q / 1000)^2 := by push_cast; ring
    have hle : ‖s‖^2 ≤ ((M : ℝ) * q / 1000)^2 := by linarith [hns, hsq, hrhs]
    nlinarith [norm_nonneg s, show 0 ≤ (M:ℝ)*q/1000 by positivity]
  rw [hs_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  rw [inv_mul_eq_div, div_le_iff₀ hqR]
  linarith

end A252486Research

section CachedCosetTables

namespace A252486Research

theorem sixthB_mul_pow6 {q : ℕ} [NeZero q] (a u : ℕ) (hu : u.Coprime q) :
    sixthB q (a * u ^ 6) = sixthB q a := by
  simp only [sixthB_eq]
  congr 1
  have hunit : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hu
  have hbij : Function.Bijective (fun x : ZMod q => (u : ZMod q) * x) :=
    (hunit.unit.mulLeft).bijective
  refine Fintype.sum_bijective (fun x : ZMod q => (u : ZMod q) * x) hbij _ _ ?_
  intro x; congr 1; push_cast; ring

private theorem sixthB_mod_eq {q : ℕ} [NeZero q] (a : ℕ) :
    sixthB q (a % q) = sixthB q a := by
  simp only [sixthB_eq]
  congr 1; apply Finset.sum_congr rfl; intro x _
  congr 1; congr 1
  exact ZMod.natCast_mod a q

private def pow6Mod (x q : ℕ) : ℕ :=
  let x2 := (x * x) % q
  let x3 := (x2 * x) % q
  (x3 * x3) % q

private theorem pow6Mod_eq (x q : ℕ) : pow6Mod x q = x ^ 6 % q := by
  unfold pow6Mod; dsimp only
  simp [Nat.mul_mod, show x ^ 6 = (x * x * x) * (x * x * x) by ring]

def checkSixthBRep (q M r : ℕ) (cosTbl sinTbl : List (ℤ × ℤ)) : Bool :=
  let rl := (List.range q).foldl (fun s x => s + (cosTbl.getD ((r * pow6Mod x q) % q) (0, 0)).1) 0
  let rh := (List.range q).foldl (fun s x => s + (cosTbl.getD ((r * pow6Mod x q) % q) (0, 0)).2) 0
  let il := (List.range q).foldl (fun s x => s + (sinTbl.getD ((r * pow6Mod x q) % q) (0, 0)).1) 0
  let ih := (List.range q).foldl (fun s x => s + (sinTbl.getD ((r * pow6Mod x q) % q) (0, 0)).2) 0
  let rm := max rl.natAbs rh.natAbs
  let im := max il.natAbs ih.natAbs
  decide (rm ^ 2 + im ^ 2 ≤ (M * q * 10) ^ 2)

private theorem foldl_add_eq_sum (l : List ℕ) (f : ℕ → ℤ) (init : ℤ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private theorem list_range_sum_eq_finset (q : ℕ) (f : ℕ → ℤ) :
    ((List.range q).map f).sum = (Finset.range q).sum f := by
  induction q with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sixthB_of_rep_ok {q r M : ℕ} (hq : 0 < q)
    (cosTbl sinTbl : List (ℤ × ℤ))
    (hc : ∀ i < q, cosTbl.getD i (0, 0) = cosBounds q i)
    (hs : ∀ i < q, sinTbl.getD i (0, 0) = sinBounds q i)
    (hok : checkSixthBRep q M r cosTbl sinTbl = true) :
    ‖sixthB q r‖ ≤ (M : ℝ) / 1000 := by
  unfold checkSixthBRep at hok
  simp only [pow6Mod_eq, foldl_add_eq_sum, zero_add, decide_eq_true_eq, list_range_sum_eq_finset] at hok
  have hmod (x : ℕ) : (r * (x ^ 6 % q)) % q = (r * x ^ 6) % q := by simp [Nat.mul_mod]
  have hc' (x : ℕ) : cosTbl.getD ((r * (x ^ 6 % q)) % q) (0, 0) = cosBounds q ((r * x ^ 6) % q) := by
    rw [hmod]; exact hc _ (Nat.mod_lt _ hq)
  have hs' (x : ℕ) : sinTbl.getD ((r * (x ^ 6 % q)) % q) (0, 0) = sinBounds q ((r * x ^ 6) % q) := by
    rw [hmod]; exact hs _ (Nat.mod_lt _ hq)
  simp only [hc', hs'] at hok
  let s := ∑ x ∈ Finset.range q, Complex.exp (2*(Real.pi:ℂ)*Complex.I*((r*x^6 : ℕ):ℂ)/(q:ℂ))
  have hs_eq : sixthB q r = (q:ℂ)⁻¹ * s := rfl
  have hterm (x : ℕ) :
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((r*x^6 : ℕ):ℂ)/(q:ℂ)) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((r*x^6) % q : ℕ):ℂ)/(q:ℂ)) := by
    have hd := Nat.div_add_mod (r * x ^ 6) q
    have hR : ((r*x^6 : ℕ):ℂ) = (q:ℂ)*((r*x^6)/q : ℕ) + (((r*x^6) % q : ℕ):ℂ) := by
      exact_mod_cast hd.symm
    have harg : 2*(Real.pi:ℂ)*Complex.I*((r*x^6 : ℕ):ℂ)/(q:ℂ) =
        2*(Real.pi:ℂ)*Complex.I*(((r*x^6) % q : ℕ):ℂ)/(q:ℂ) + (((r*x^6)/q : ℕ):ℤ)*(2*Real.pi*Complex.I) := by
      have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [hR]; simp only [Int.cast_natCast]; field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hre_term (x : ℕ) :
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((r*x^6) % q : ℕ):ℂ)/(q:ℂ))).re =
      Real.cos (2 * Real.pi * (((r*x^6) % q : ℕ) : ℝ) / q) := by
    rw [show 2*(Real.pi:ℂ)*Complex.I*(((r*x^6) % q : ℕ):ℂ)/(q:ℂ) =
        ((2*Real.pi*(((r*x^6) % q : ℕ):ℝ)/q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im]; ring
  have him_term (x : ℕ) :
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((r*x^6) % q : ℕ):ℂ)/(q:ℂ))).im =
      Real.sin (2 * Real.pi * (((r*x^6) % q : ℕ) : ℝ) / q) := by
    rw [show 2*(Real.pi:ℂ)*Complex.I*(((r*x^6) % q : ℕ):ℂ)/(q:ℂ) =
        ((2*Real.pi*(((r*x^6) % q : ℕ):ℝ)/q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
  have hre_lo : ((∑ x ∈ Finset.range q, (cosBounds q ((r*x^6)%q)).1 : ℤ) : ℝ) / 10000 ≤ s.re := by
    simp only [s, Complex.re_sum, hterm, hre_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (cosBounds_sound hq _).1)
  have hre_hi : s.re ≤ ((∑ x ∈ Finset.range q, (cosBounds q ((r*x^6)%q)).2 : ℤ) : ℝ) / 10000 := by
    simp only [s, Complex.re_sum, hterm, hre_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (cosBounds_sound hq _).2)
  have him_lo : ((∑ x ∈ Finset.range q, (sinBounds q ((r*x^6)%q)).1 : ℤ) : ℝ) / 10000 ≤ s.im := by
    simp only [s, Complex.im_sum, hterm, him_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (sinBounds_sound hq _).1)
  have him_hi : s.im ≤ ((∑ x ∈ Finset.range q, (sinBounds q ((r*x^6)%q)).2 : ℤ) : ℝ) / 10000 := by
    simp only [s, Complex.im_sum, hterm, him_term, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => (sinBounds_sound hq _).2)
  have abs_bound (lo hi : ℤ) (v : ℝ) (h1 : (lo:ℝ)/10000 ≤ v) (h2 : v ≤ (hi:ℝ)/10000) :
      |v| ≤ ((max lo.natAbs hi.natAbs : ℕ) : ℝ) / 10000 := by
    rw [abs_le]
    have hlo : (lo.natAbs : ℝ) ≥ -(lo : ℝ) := by
      have hz : (-lo : ℤ) ≤ (lo.natAbs : ℤ) := by omega
      have hr : ((-lo : ℤ) : ℝ) ≤ ((lo.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hz
      simpa using hr
    have hhi : (hi.natAbs : ℝ) ≥ (hi : ℝ) := by
      have hz : hi ≤ (hi.natAbs : ℤ) := by omega
      have hr : (hi : ℝ) ≤ ((hi.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hz
      simpa using hr
    have hm1 : (lo.natAbs : ℝ) ≤ (max lo.natAbs hi.natAbs : ℕ) := by exact_mod_cast le_max_left _ _
    have hm2 : (hi.natAbs : ℝ) ≤ (max lo.natAbs hi.natAbs : ℕ) := by exact_mod_cast le_max_right _ _
    constructor <;> linarith
  let rl := ∑ x ∈ Finset.range q, (cosBounds q ((r*x^6)%q)).1
  let rh := ∑ x ∈ Finset.range q, (cosBounds q ((r*x^6)%q)).2
  let il := ∑ x ∈ Finset.range q, (sinBounds q ((r*x^6)%q)).1
  let ih := ∑ x ∈ Finset.range q, (sinBounds q ((r*x^6)%q)).2
  let rm := max rl.natAbs rh.natAbs
  let im := max il.natAbs ih.natAbs
  have hrm : |s.re| ≤ (rm : ℝ) / 10000 := abs_bound rl rh s.re hre_lo hre_hi
  have him : |s.im| ≤ (im : ℝ) / 10000 := abs_bound il ih s.im him_lo him_hi
  have hsq : s.re^2 + s.im^2 ≤ ((M * q * 10 : ℕ) : ℝ)^2 / 10000^2 := by
    have hr2 : s.re^2 ≤ ((rm : ℝ) / 10000)^2 := by
      rw [← sq_abs s.re]; exact pow_le_pow_left₀ (abs_nonneg _) hrm 2
    have hi2 : s.im^2 ≤ ((im : ℝ) / 10000)^2 := by
      rw [← sq_abs s.im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    have htabR : (rm : ℝ)^2 + (im : ℝ)^2 ≤ ((M * q * 10 : ℕ) : ℝ)^2 := by exact_mod_cast hok
    rw [div_pow] at hr2 hi2; linarith
  have hnorm_s : ‖s‖ ≤ (M : ℝ) * q / 1000 := by
    have hns : ‖s‖^2 = s.re^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hrhs : ((M * q * 10 : ℕ) : ℝ)^2 / 10000^2 = ((M : ℝ) * q / 1000)^2 := by push_cast; ring
    have hle : ‖s‖^2 ≤ ((M : ℝ) * q / 1000)^2 := by linarith [hns, hsq, hrhs]
    nlinarith [norm_nonneg s, show 0 ≤ (M:ℝ)*q/1000 by positivity]
  rw [hs_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  rw [inv_mul_eq_div, div_le_iff₀ hqR]; linarith

private theorem sixthB_of_cosets {q a M : ℕ} [NeZero q] (hc : a.Coprime q)
    (reps : List ℕ) (wits : List (ℕ × ℕ)) (cosTbl sinTbl : List (ℤ × ℤ))
    (hcos : (List.range q).all (fun i => decide (cosTbl.getD i (0, 0) = cosBounds q i)) = true)
    (hsin : (List.range q).all (fun i => decide (sinTbl.getD i (0, 0) = sinBounds q i)) = true)
    (hcov : (List.range q).all (fun b => !decide (b.Coprime q) ||
      (let p := wits.getD b (0, 0)
       reps.contains p.1 && decide (p.2.Coprime q ∧ (p.1 * pow6Mod p.2 q) % q = b))) = true)
    (hrep : reps.all (fun r => checkSixthBRep q M r cosTbl sinTbl) = true) :
    ‖sixthB q a‖ ≤ (M : ℝ) / 1000 := by
  have hq : 0 < q := NeZero.pos q
  have hcos' : ∀ i < q, cosTbl.getD i (0, 0) = cosBounds q i := fun i hi =>
    of_decide_eq_true (List.all_eq_true.mp hcos i (List.mem_range.mpr hi))
  have hsin' : ∀ i < q, sinTbl.getD i (0, 0) = sinBounds q i := fun i hi =>
    of_decide_eq_true (List.all_eq_true.mp hsin i (List.mem_range.mpr hi))
  have ha_mod_lt : a % q < q := Nat.mod_lt _ hq
  have ha_mod_c : (a % q).Coprime q := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hc
  have hcov' := List.all_eq_true.mp hcov (a % q) (List.mem_range.mpr ha_mod_lt)
  rw [decide_eq_true ha_mod_c] at hcov'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
    decide_eq_true_eq, pow6Mod_eq] at hcov'
  obtain ⟨hr_mem, hu_c, hru⟩ := hcov'
  have hmod_eq : ((wits.getD (a % q) (0, 0)).1 * (wits.getD (a % q) (0, 0)).2 ^ 6) % q = a % q := by
    rw [← Nat.mul_mod_mod]; exact hru
  rw [← sixthB_mod_eq a, ← hmod_eq, sixthB_mod_eq, sixthB_mul_pow6 _ _ hu_c]
  exact sixthB_of_rep_ok hq cosTbl sinTbl hcos' hsin' (List.all_eq_true.mp hrep _ hr_mem)

private def cosTbl_4 : List (ℤ × ℤ) := [(10000,10000),(-9,1),(-10000,-10000),(-1,9)]
private def sinTbl_4 : List (ℤ × ℤ) := [(-1,9),(10000,10000),(-9,1),(-10000,-10000)]
private def reps_4 : List ℕ := [1,3]
private def wits_4 : List (ℕ × ℕ) := [(0,0),(1,1),(0,0),(3,1)]
theorem sixthB_bound_4 {a : ℕ} (hc : a.Coprime 4) :
    ‖sixthB 4 a‖ ≤ (708 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_4 wits_4 cosTbl_4 sinTbl_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_8 : List (ℤ × ℤ) := [(10000,10000),(7071,7072),(-9,1),(-7072,-7071),(-10000,-10000),(-7072,-7071),(-1,9),(7071,7072)]
private def sinTbl_8 : List (ℤ × ℤ) := [(-1,9),(7071,7072),(10000,10000),(7071,7072),(-9,1),(-7072,-7071),(-10000,-10000),(-7072,-7071)]
private def reps_8 : List ℕ := [1,3,5,7]
private def wits_8 : List (ℕ × ℕ) := [(0,0),(1,1),(0,0),(3,1),(0,0),(5,1),(0,0),(7,1)]
theorem sixthB_bound_8 {a : ℕ} (hc : a.Coprime 8) :
    ‖sixthB 8 a‖ ≤ (925 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_8 wits_8 cosTbl_8 sinTbl_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_9 : List (ℤ × ℤ) := [(10000,10000),(7660,7661),(1732,1737),(-5001,-4999),(-9397,-9396),(-9397,-9396),(-5001,-4999),(1732,1737),(7660,7661)]
private def sinTbl_9 : List (ℤ × ℤ) := [(-1,9),(6427,6429),(9848,9849),(8660,8661),(3418,3421),(-3421,-3418),(-8661,-8660),(-9849,-9848),(-6429,-6427)]
private def reps_9 : List ℕ := [1,2,4,5,7,8]
private def wits_9 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(0,0),(4,1),(5,1),(0,0),(7,1),(8,1)]
theorem sixthB_bound_9 {a : ℕ} (hc : a.Coprime 9) :
    ‖sixthB 9 a‖ ≤ (947 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_9 wits_9 cosTbl_9 sinTbl_9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_7 : List (ℤ × ℤ) := [(10000,10000),(6234,6236),(-2226,-2222),(-9010,-9009),(-9010,-9009),(-2226,-2222),(6234,6236)]
private def sinTbl_7 : List (ℤ × ℤ) := [(-1,9),(7818,7819),(9749,9750),(4338,4340),(-4340,-4338),(-9750,-9749),(-7819,-7818)]
private def reps_7 : List ℕ := [1,2,3,4,5,6]
private def wits_7 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1)]
theorem sixthB_bound_7 {a : ℕ} (hc : a.Coprime 7) :
    ‖sixthB 7 a‖ ≤ (953 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_7 wits_7 cosTbl_7 sinTbl_7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_13 : List (ℤ × ℤ) := [(10000,10000),(8854,8855),(5680,5681),(1200,1206),(-3547,-3544),(-7486,-7485),(-9710,-9709),(-9710,-9709),(-7486,-7485),(-3547,-3544),(1200,1206),(5680,5681),(8854,8855)]
private def sinTbl_13 : List (ℤ × ℤ) := [(-1,9),(4646,4648),(8229,8230),(9927,9928),(9350,9351),(6631,6632),(2390,2394),(-2394,-2390),(-6632,-6631),(-9351,-9350),(-9928,-9927),(-8230,-8229),(-4648,-4646)]
private def reps_13 : List ℕ := [1,2,3,4,5,6]
private def wits_13 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(6,2),(5,2),(4,2),(3,2),(2,2),(1,2)]
theorem sixthB_bound_13 {a : ℕ} (hc : a.Coprime 13) :
    ‖sixthB 13 a‖ ≤ (895 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_13 wits_13 cosTbl_13 sinTbl_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_19 : List (ℤ × ℤ) := [(10000,10000),(9458,9459),(7891,7892),(5469,5470),(2452,2456),(-827,-819),(-4018,-4016),(-6773,-6772),(-8795,-8794),(-9864,-9863),(-9864,-9863),(-8795,-8794),(-6773,-6772),(-4018,-4016),(-827,-819),(2452,2456),(5469,5470),(7891,7892),(9458,9459)]
private def sinTbl_19 : List (ℤ × ℤ) := [(-1,9),(3245,3248),(6141,6143),(8371,8372),(9694,9695),(9965,9966),(9157,9158),(7357,7358),(4759,4760),(1642,1647),(-1647,-1642),(-4760,-4759),(-7358,-7357),(-9158,-9157),(-9966,-9965),(-9695,-9694),(-8372,-8371),(-6143,-6141),(-3248,-3245)]
private def reps_19 : List ℕ := [1,2,4,5,8,10]
private def wits_19 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(2,4),(4,1),(5,1),(4,4),(1,2),(8,1),(4,2),(10,1),(1,4),(8,4),(10,2),(2,2),(10,4),(5,2),(5,4),(8,2)]
theorem sixthB_bound_19 {a : ℕ} (hc : a.Coprime 19) :
    ‖sixthB 19 a‖ ≤ (718 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_19 wits_19 cosTbl_19 sinTbl_19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_31 : List (ℤ × ℤ) := [(10000,10000),(9795,9796),(9189,9190),(8207,8208),(6889,6890),(5289,5290),(3471,3474),(1510,1515),(-508,-499),(-2507,-2504),(-4405,-4403),(-6122,-6120),(-7588,-7587),(-8744,-8743),(-9542,-9541),(-9949,-9948),(-9949,-9948),(-9542,-9541),(-8744,-8743),(-7588,-7587),(-6122,-6120),(-4405,-4403),(-2507,-2504),(-508,-499),(1510,1515),(3471,3474),(5289,5290),(6889,6890),(8207,8208),(9189,9190),(9795,9796)]
private def sinTbl_31 : List (ℤ × ℤ) := [(-1,9),(2009,2014),(3942,3944),(5712,5713),(7247,7249),(8486,8487),(9377,9378),(9884,9885),(9987,9988),(9680,9681),(8978,8979),(7907,7908),(6513,6514),(4852,4854),(2991,2995),(1006,1013),(-1013,-1006),(-2995,-2991),(-4854,-4852),(-6514,-6513),(-7908,-7907),(-8979,-8978),(-9681,-9680),(-9988,-9987),(-9885,-9884),(-9378,-9377),(-8487,-8486),(-7249,-7247),(-5713,-5712),(-3944,-3942),(-2014,-2009)]
private def reps_31 : List ℕ := [1,3,5,7,11,15]
private def wits_31 : List (ℕ × ℕ) := [(0,0),(1,1),(1,2),(3,1),(1,4),(5,1),(3,2),(7,1),(1,8),(5,8),(5,2),(11,1),(3,4),(11,4),(7,2),(15,1),(1,3),(3,3),(5,3),(7,3),(5,4),(11,3),(11,2),(15,3),(3,8),(7,8),(11,8),(15,8),(7,4),(15,4),(15,2)]
theorem sixthB_bound_31 {a : ℕ} (hc : a.Coprime 31) :
    ‖sixthB 31 a‖ ≤ (543 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_31 wits_31 cosTbl_31 sinTbl_31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_37 : List (ℤ × ℤ) := [(10000,10000),(9856,9857),(9428,9429),(8730,8731),(7780,7781),(6606,6607),(5242,5244),(3727,3729),(2103,2108),(417,426),(-1271,-1265),(-2929,-2926),(-4503,-4501),(-5947,-5946),(-7220,-7219),(-8286,-8285),(-9113,-9112),(-9678,-9677),(-9964,-9963),(-9964,-9963),(-9678,-9677),(-9113,-9112),(-8286,-8285),(-7220,-7219),(-5947,-5946),(-4503,-4501),(-2929,-2926),(-1271,-1265),(417,426),(2103,2108),(3727,3729),(5242,5244),(6606,6607),(7780,7781),(8730,8731),(9428,9429),(9856,9857)]
private def sinTbl_37 : List (ℤ × ℤ) := [(-1,9),(1686,1691),(3330,3332),(4876,4878),(6282,6283),(7506,7507),(8515,8516),(9278,9279),(9775,9776),(9990,9991),(9919,9920),(9561,9562),(8929,8930),(8039,8041),(6919,6920),(5599,5600),(4118,4120),(2517,2521),(842,849),(-849,-842),(-2521,-2517),(-4120,-4118),(-5600,-5599),(-6920,-6919),(-8041,-8039),(-8930,-8929),(-9562,-9561),(-9920,-9919),(-9991,-9990),(-9776,-9775),(-9279,-9278),(-8516,-8515),(-7507,-7506),(-6283,-6282),(-4878,-4876),(-3332,-3330),(-1691,-1686)]
private def reps_37 : List ℕ := [1,2,3,5,6,9]
private def wits_37 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(3,3),(5,1),(6,1),(3,2),(6,3),(9,1),(1,9),(1,5),(9,3),(5,9),(6,2),(2,3),(9,9),(2,2),(5,5),(5,3),(2,9),(9,2),(2,5),(6,9),(5,2),(9,5),(1,3),(1,2),(9,6),(6,5),(3,9),(6,6),(5,6),(3,5),(3,6),(2,6),(1,6)]
theorem sixthB_bound_37 {a : ℕ} (hc : a.Coprime 37) :
    ‖sixthB 37 a‖ ≤ (684 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_37 wits_37 cosTbl_37 sinTbl_37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_43 : List (ℤ × ℤ) := [(10000,10000),(9893,9894),(9576,9577),(9054,9055),(8339,8341),(7447,7448),(6396,6397),(5209,5210),(3910,3912),(2527,2530),(1088,1095),(-366,-357),(-1817,-1812),(-3230,-3227),(-4573,-4571),(-5819,-5818),(-6941,-6940),(-7916,-7914),(-8721,-8720),(-9341,-9340),(-9761,-9760),(-9974,-9973),(-9974,-9973),(-9761,-9760),(-9341,-9340),(-8721,-8720),(-7916,-7914),(-6941,-6940),(-5819,-5818),(-4573,-4571),(-3230,-3227),(-1817,-1812),(-366,-357),(1088,1095),(2527,2530),(3910,3912),(5209,5210),(6396,6397),(7447,7448),(8339,8341),(9054,9055),(9576,9577),(9893,9894)]
private def sinTbl_43 : List (ℤ × ℤ) := [(-1,9),(1451,1457),(2879,2882),(4243,4245),(5517,5518),(6673,6674),(7686,7687),(8535,8537),(9203,9204),(9674,9675),(9940,9941),(9993,9994),(9833,9834),(9464,9465),(8893,8894),(8132,8134),(7198,7200),(6111,6112),(4893,4895),(3571,3573),(2171,2175),(723,731),(-731,-723),(-2175,-2171),(-3573,-3571),(-4895,-4893),(-6112,-6111),(-7200,-7198),(-8134,-8132),(-8894,-8893),(-9465,-9464),(-9834,-9833),(-9994,-9993),(-9941,-9940),(-9675,-9674),(-9204,-9203),(-8537,-8535),(-7687,-7686),(-6674,-6673),(-5518,-5517),(-4245,-4243),(-2882,-2879),(-1457,-1451)]
private def reps_43 : List ℕ := [1,2,3,6,7,9]
private def wits_43 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(1,9),(3,5),(6,1),(7,1),(2,9),(9,1),(6,5),(1,4),(3,9),(9,4),(9,10),(9,5),(1,5),(9,2),(7,2),(3,10),(3,2),(1,2),(2,4),(6,4),(6,9),(9,3),(7,5),(2,10),(7,9),(7,3),(7,10),(6,3),(2,5),(3,4),(7,4),(1,10),(9,9),(3,3),(6,10),(2,3),(6,2),(1,3),(2,2)]
theorem sixthB_bound_43 {a : ℕ} (hc : a.Coprime 43) :
    ‖sixthB 43 a‖ ≤ (497 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_43 wits_43 cosTbl_43 sinTbl_43
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_61 : List (ℤ × ℤ) := [(10000,10000),(9946,9948),(9788,9789),(9526,9527),(9163,9164),(8702,8703),(8150,8151),(7511,7512),(6792,6793),(6001,6003),(5147,5149),(4238,4240),(3284,3286),(2294,2298),(1279,1285),(249,259),(-773,-765),(-1794,-1789),(-2796,-2792),(-3768,-3766),(-4701,-4699),(-5583,-5582),(-6407,-6405),(-7162,-7161),(-7842,-7841),(-8438,-8437),(-8945,-8944),(-9358,-9357),(-9671,-9670),(-9881,-9880),(-9987,-9986),(-9987,-9986),(-9881,-9880),(-9671,-9670),(-9358,-9357),(-8945,-8944),(-8438,-8437),(-7842,-7841),(-7162,-7161),(-6407,-6405),(-5583,-5582),(-4701,-4699),(-3768,-3766),(-2796,-2792),(-1794,-1789),(-773,-765),(249,259),(1279,1285),(2294,2298),(3284,3286),(4238,4240),(5147,5149),(6001,6003),(6792,6793),(7511,7512),(8150,8151),(8702,8703),(9163,9164),(9526,9527),(9788,9789),(9946,9948)]
private def sinTbl_61 : List (ℤ × ℤ) := [(-1,9),(1022,1029),(2042,2046),(3039,3042),(4003,4005),(4925,4926),(5794,5795),(6601,6602),(7338,7340),(7998,7999),(8573,8574),(9057,9058),(9444,9445),(9732,9733),(9917,9918),(9996,9997),(9970,9971),(9837,9838),(9601,9602),(9263,9264),(8826,8827),(8296,8297),(7678,7679),(6979,6980),(6205,6207),(5366,5368),(4470,4472),(3526,3528),(2544,2548),(1534,1540),(507,516),(-516,-507),(-1540,-1534),(-2548,-2544),(-3528,-3526),(-4472,-4470),(-5368,-5366),(-6207,-6205),(-6980,-6979),(-7679,-7678),(-8297,-8296),(-8827,-8826),(-9264,-9263),(-9602,-9601),(-9838,-9837),(-9971,-9970),(-9997,-9996),(-9918,-9917),(-9733,-9732),(-9445,-9444),(-9058,-9057),(-8574,-8573),(-7999,-7998),(-7340,-7338),(-6602,-6601),(-5795,-5794),(-4926,-4925),(-4005,-4003),(-3042,-3039),(-2046,-2042),(-1029,-1022)]
private def reps_61 : List ℕ := [1,2,4,5,8,10]
private def wits_61 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(1,2),(4,1),(5,1),(2,2),(2,12),(8,1),(1,4),(10,1),(8,4),(4,2),(5,8),(4,12),(5,2),(5,6),(10,16),(2,4),(4,16),(1,16),(2,7),(5,7),(8,7),(8,2),(4,6),(10,8),(1,8),(8,12),(10,4),(10,2),(10,3),(10,6),(8,8),(1,12),(10,12),(4,4),(8,3),(8,16),(5,16),(2,16),(1,7),(4,7),(2,6),(10,7),(5,4),(5,3),(4,8),(5,12),(4,3),(8,6),(10,11),(1,6),(8,11),(2,8),(2,3),(5,11),(4,11),(1,3),(2,11),(1,11)]
theorem sixthB_bound_61 {a : ℕ} (hc : a.Coprime 61) :
    ‖sixthB 61 a‖ ≤ (485 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_61 wits_61 cosTbl_61 sinTbl_61
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_67 : List (ℤ × ℤ) := [(10000,10000),(9956,9957),(9824,9825),(9606,9607),(9304,9305),(8920,8921),(8458,8459),(7921,7922),(7315,7316),(6644,6645),(5915,5916),(5134,5136),(4307,4309),(3443,3446),(2548,2551),(1630,1635),(696,704),(-236,-226),(-1171,-1164),(-2095,-2091),(-3002,-2999),(-3882,-3880),(-4728,-4726),(-5532,-5531),(-6288,-6287),(-6988,-6987),(-7627,-7626),(-8200,-8198),(-8700,-8699),(-9123,-9122),(-9467,-9466),(-9727,-9726),(-9902,-9901),(-9990,-9989),(-9990,-9989),(-9902,-9901),(-9727,-9726),(-9467,-9466),(-9123,-9122),(-8700,-8699),(-8200,-8198),(-7627,-7626),(-6988,-6987),(-6288,-6287),(-5532,-5531),(-4728,-4726),(-3882,-3880),(-3002,-2999),(-2095,-2091),(-1171,-1164),(-236,-226),(696,704),(1630,1635),(2548,2551),(3443,3446),(4307,4309),(5134,5136),(5915,5916),(6644,6645),(7315,7316),(7921,7922),(8458,8459),(8920,8921),(9304,9305),(9606,9607),(9824,9825),(9956,9957)]
private def sinTbl_67 : List (ℤ × ℤ) := [(-1,9),(930,937),(1861,1866),(2774,2777),(3662,3665),(4518,4520),(5334,5335),(6102,6104),(6818,6819),(7473,7474),(8062,8063),(8581,8582),(9024,9025),(9387,9389),(9669,9670),(9865,9866),(9975,9976),(9997,9998),(9931,9932),(9778,9779),(9539,9540),(9216,9217),(8812,8813),(8330,8332),(7776,7777),(7153,7154),(6467,6468),(5724,5726),(4931,4933),(4095,4097),(3222,3225),(2320,2324),(1397,1403),(461,470),(-470,-461),(-1403,-1397),(-2324,-2320),(-3225,-3222),(-4097,-4095),(-4933,-4931),(-5726,-5724),(-6468,-6467),(-7154,-7153),(-7777,-7776),(-8332,-8330),(-8813,-8812),(-9217,-9216),(-9540,-9539),(-9779,-9778),(-9932,-9931),(-9998,-9997),(-9976,-9975),(-9866,-9865),(-9670,-9669),(-9389,-9387),(-9025,-9024),(-8582,-8581),(-8063,-8062),(-7474,-7473),(-6819,-6818),(-6104,-6102),(-5335,-5334),(-4520,-4518),(-3665,-3662),(-2777,-2774),(-1866,-1861),(-937,-930)]
private def reps_67 : List ℕ := [1,2,3,4,6,7]
private def wits_67 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(4,1),(3,6),(6,1),(7,1),(3,10),(1,4),(6,6),(7,3),(7,8),(2,8),(1,5),(1,17),(6,10),(6,5),(2,4),(6,3),(7,15),(4,15),(1,15),(6,17),(1,6),(1,10),(4,8),(3,4),(2,5),(4,6),(2,17),(7,5),(7,12),(4,10),(7,6),(4,3),(4,4),(6,12),(7,17),(6,8),(1,8),(7,10),(3,5),(3,3),(2,15),(3,17),(7,2),(4,12),(2,6),(6,2),(2,10),(2,3),(3,12),(3,8),(6,4),(4,2),(4,5),(2,12),(3,2),(1,3),(4,17),(2,2),(1,12),(7,4),(1,2),(6,15),(3,15)]
theorem sixthB_bound_67 {a : ℕ} (hc : a.Coprime 67) :
    ‖sixthB 67 a‖ ≤ (348 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_67 wits_67 cosTbl_67 sinTbl_67
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_73 : List (ℤ × ℤ) := [(10000,10000),(9962,9963),(9852,9853),(9668,9669),(9413,9414),(9088,9089),(8695,8696),(8239,8240),(7721,7722),(7146,7147),(6518,6520),(5842,5844),(5123,5124),(4365,4367),(3575,3578),(2759,2762),(1921,1925),(1068,1075),(207,216),(-646,-638),(-1502,-1496),(-2346,-2342),(-3173,-3170),(-3976,-3974),(-4750,-4749),(-5489,-5488),(-6187,-6186),(-6840,-6839),(-7442,-7441),(-7988,-7987),(-8476,-8475),(-8901,-8900),(-9260,-9259),(-9550,-9549),(-9770,-9769),(-9917,-9916),(-9991,-9990),(-9991,-9990),(-9917,-9916),(-9770,-9769),(-9550,-9549),(-9260,-9259),(-8901,-8900),(-8476,-8475),(-7988,-7987),(-7442,-7441),(-6840,-6839),(-6187,-6186),(-5489,-5488),(-4750,-4749),(-3976,-3974),(-3173,-3170),(-2346,-2342),(-1502,-1496),(-646,-638),(207,216),(1068,1075),(1921,1925),(2759,2762),(3575,3578),(4365,4367),(5123,5124),(5842,5844),(6518,6520),(7146,7147),(7721,7722),(8239,8240),(8695,8696),(9088,9089),(9413,9414),(9668,9669),(9852,9853),(9962,9963)]
private def sinTbl_73 : List (ℤ × ℤ) := [(-1,9),(853,861),(1709,1714),(2551,2554),(3373,3376),(4171,4173),(4937,4939),(5666,5668),(6354,6355),(6994,6995),(7583,7584),(8115,8116),(8587,8588),(8996,8997),(9338,9339),(9611,9612),(9813,9814),(9942,9943),(9997,9998),(9979,9980),(9886,9887),(9721,9722),(9483,9484),(9175,9176),(8800,8801),(8359,8360),(7856,7857),(7295,7296),(6680,6681),(6016,6017),(5307,5308),(4558,4560),(3776,3778),(2965,2968),(2132,2136),(1282,1289),(423,431),(-431,-423),(-1289,-1282),(-2136,-2132),(-2968,-2965),(-3778,-3776),(-4560,-4558),(-5308,-5307),(-6017,-6016),(-6681,-6680),(-7296,-7295),(-7857,-7856),(-8360,-8359),(-8801,-8800),(-9176,-9175),(-9484,-9483),(-9722,-9721),(-9887,-9886),(-9980,-9979),(-9998,-9997),(-9943,-9942),(-9814,-9813),(-9612,-9611),(-9339,-9338),(-8997,-8996),(-8588,-8587),(-8116,-8115),(-7584,-7583),(-6995,-6994),(-6355,-6354),(-5668,-5666),(-4939,-4937),(-4173,-4171),(-3376,-3373),(-2554,-2551),(-1714,-1709),(-861,-853)]
private def reps_73 : List ℕ := [1,2,4,5,7,13]
private def wits_73 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(1,5),(4,1),(5,1),(2,5),(7,1),(1,4),(1,6),(7,2),(5,7),(4,5),(13,1),(13,7),(5,5),(2,4),(7,12),(2,6),(2,7),(13,14),(7,5),(7,14),(4,14),(1,14),(2,13),(5,13),(1,21),(5,2),(13,2),(7,7),(13,4),(4,4),(5,12),(13,11),(4,21),(4,6),(4,2),(4,7),(13,5),(5,4),(4,12),(13,12),(7,21),(13,6),(5,6),(1,7),(5,14),(2,14),(1,13),(4,13),(7,13),(7,11),(13,13),(2,21),(2,2),(7,4),(2,12),(5,11),(13,21),(13,3),(4,11),(5,21),(7,6),(1,2),(1,12),(7,3),(2,11),(5,3),(4,3),(1,11),(2,3),(1,3)]
theorem sixthB_bound_73 {a : ℕ} (hc : a.Coprime 73) :
    ‖sixthB 73 a‖ ≤ (391 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_73 wits_73 cosTbl_73 sinTbl_73
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_79 : List (ℤ × ℤ) := [(10000,10000),(9968,9969),(9873,9874),(9716,9717),(9498,9499),(9219,9220),(8882,8883),(8489,8490),(8043,8044),(7545,7546),(7000,7001),(6410,6412),(5780,5782),(5114,5115),(4414,4416),(3687,3689),(2936,2939),(2167,2171),(1383,1388),(589,597),(-200,-190),(-994,-987),(-1781,-1776),(-2557,-2553),(-3317,-3314),(-4056,-4054),(-4769,-4768),(-5453,-5451),(-6101,-6100),(-6712,-6710),(-7279,-7278),(-7801,-7800),(-8274,-8273),(-8694,-8693),(-9059,-9058),(-9367,-9366),(-9616,-9615),(-9803,-9802),(-9929,-9928),(-9993,-9992),(-9993,-9992),(-9929,-9928),(-9803,-9802),(-9616,-9615),(-9367,-9366),(-9059,-9058),(-8694,-8693),(-8274,-8273),(-7801,-7800),(-7279,-7278),(-6712,-6710),(-6101,-6100),(-5453,-5451),(-4769,-4768),(-4056,-4054),(-3317,-3314),(-2557,-2553),(-1781,-1776),(-994,-987),(-200,-190),(589,597),(1383,1388),(2167,2171),(2936,2939),(3687,3689),(4414,4416),(5114,5115),(5780,5782),(6410,6412),(7000,7001),(7545,7546),(8043,8044),(8489,8490),(8882,8883),(9219,9220),(9498,9499),(9716,9717),(9873,9874),(9968,9969)]
private def sinTbl_79 : List (ℤ × ℤ) := [(-1,9),(788,796),(1580,1585),(2361,2364),(3126,3129),(3871,3874),(4592,4594),(5283,5285),(5941,5943),(6562,6563),(7140,7142),(7674,7675),(8159,8160),(8593,8594),(8972,8973),(9294,9295),(9558,9559),(9761,9762),(9903,9904),(9982,9983),(9998,9999),(9950,9951),(9840,9841),(9667,9668),(9434,9435),(9140,9141),(8789,8790),(8383,8384),(7923,7924),(7413,7414),(6856,6858),(6256,6258),(5617,5618),(4942,4943),(4235,4237),(3501,3504),(2745,2749),(1972,1976),(1185,1191),(390,399),(-399,-390),(-1191,-1185),(-1976,-1972),(-2749,-2745),(-3504,-3501),(-4237,-4235),(-4943,-4942),(-5618,-5617),(-6258,-6256),(-6858,-6856),(-7414,-7413),(-7924,-7923),(-8384,-8383),(-8790,-8789),(-9141,-9140),(-9435,-9434),(-9668,-9667),(-9841,-9840),(-9951,-9950),(-9999,-9998),(-9983,-9982),(-9904,-9903),(-9762,-9761),(-9559,-9558),(-9295,-9294),(-8973,-8972),(-8594,-8593),(-8160,-8159),(-7675,-7674),(-7142,-7140),(-6563,-6562),(-5943,-5941),(-5285,-5283),(-4594,-4592),(-3874,-3871),(-3129,-3126),(-2364,-2361),(-1585,-1580),(-796,-788)]
private def reps_79 : List ℕ := [1,2,3,4,6,12]
private def wits_79 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(4,1),(4,12),(6,1),(6,4),(1,9),(4,8),(1,15),(4,5),(12,1),(2,6),(12,4),(12,12),(2,9),(12,9),(1,3),(4,2),(2,15),(1,12),(1,8),(4,11),(3,9),(2,22),(4,6),(12,8),(3,5),(6,3),(3,15),(4,4),(4,9),(12,5),(3,2),(3,18),(2,3),(3,11),(1,18),(6,6),(4,15),(12,15),(2,12),(3,4),(2,8),(2,5),(1,6),(6,12),(6,9),(2,2),(4,22),(2,11),(1,22),(6,8),(3,3),(2,4),(6,5),(12,2),(12,3),(3,6),(6,15),(12,18),(1,5),(3,12),(1,2),(1,11),(3,8),(1,4),(6,2),(12,11),(6,18),(12,22),(4,3),(4,18),(6,11),(6,22),(2,18),(3,22),(12,6)]
theorem sixthB_bound_79 {a : ℕ} (hc : a.Coprime 79) :
    ‖sixthB 79 a‖ ≤ (346 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_79 wits_79 cosTbl_79 sinTbl_79
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_97 : List (ℤ × ℤ) := [(10000,10000),(9979,9980),(9916,9917),(9811,9812),(9666,9667),(9480,9481),(9254,9255),(8989,8990),(8687,8688),(8348,8349),(7974,7975),(7567,7568),(7128,7129),(6659,6660),(6162,6163),(5639,5640),(5092,5094),(4524,4526),(3937,3940),(3334,3336),(2716,2719),(2086,2091),(1448,1453),(802,810),(153,163),(-487,-478),(-1132,-1126),(-1773,-1768),(-2406,-2402),(-3029,-3026),(-3640,-3637),(-4235,-4233),(-4813,-4811),(-5370,-5368),(-5905,-5903),(-6415,-6413),(-6898,-6897),(-7352,-7351),(-7775,-7774),(-8166,-8165),(-8523,-8522),(-8844,-8842),(-9127,-9126),(-9373,-9372),(-9579,-9578),(-9745,-9744),(-9870,-9869),(-9953,-9952),(-9995,-9994),(-9995,-9994),(-9953,-9952),(-9870,-9869),(-9745,-9744),(-9579,-9578),(-9373,-9372),(-9127,-9126),(-8844,-8842),(-8523,-8522),(-8166,-8165),(-7775,-7774),(-7352,-7351),(-6898,-6897),(-6415,-6413),(-5905,-5903),(-5370,-5368),(-4813,-4811),(-4235,-4233),(-3640,-3637),(-3029,-3026),(-2406,-2402),(-1773,-1768),(-1132,-1126),(-487,-478),(153,163),(802,810),(1448,1453),(2086,2091),(2716,2719),(3334,3336),(3937,3940),(4524,4526),(5092,5094),(5639,5640),(6162,6163),(6659,6660),(7128,7129),(7567,7568),(7974,7975),(8348,8349),(8687,8688),(8989,8990),(9254,9255),(9480,9481),(9666,9667),(9811,9812),(9916,9917),(9979,9980)]
private def sinTbl_97 : List (ℤ × ℤ) := [(-1,9),(640,648),(1287,1293),(1927,1932),(2559,2563),(3180,3183),(3788,3790),(4379,4381),(4952,4954),(5504,5506),(6033,6035),(6537,6538),(7013,7014),(7460,7461),(7875,7876),(8258,8259),(8605,8606),(8917,8918),(9191,9192),(9427,9428),(9623,9624),(9779,9780),(9893,9894),(9967,9968),(9998,9999),(9988,9989),(9935,9936),(9841,9842),(9706,9707),(9530,9531),(9314,9315),(9059,9060),(8766,8767),(8436,8437),(8071,8072),(7671,7673),(7240,7241),(6779,6780),(6288,6290),(5772,5773),(5231,5233),(4668,4670),(4086,4088),(3486,3489),(2872,2875),(2245,2249),(1608,1613),(964,971),(316,325),(-325,-316),(-971,-964),(-1613,-1608),(-2249,-2245),(-2875,-2872),(-3489,-3486),(-4088,-4086),(-4670,-4668),(-5233,-5231),(-5773,-5772),(-6290,-6288),(-6780,-6779),(-7241,-7240),(-7673,-7671),(-8072,-8071),(-8437,-8436),(-8767,-8766),(-9060,-9059),(-9315,-9314),(-9531,-9530),(-9707,-9706),(-9842,-9841),(-9936,-9935),(-9989,-9988),(-9999,-9998),(-9968,-9967),(-9894,-9893),(-9780,-9779),(-9624,-9623),(-9428,-9427),(-9192,-9191),(-8918,-8917),(-8606,-8605),(-8259,-8258),(-7876,-7875),(-7461,-7460),(-7014,-7013),(-6538,-6537),(-6035,-6033),(-5506,-5504),(-4954,-4952),(-4381,-4379),(-3790,-3788),(-3183,-3180),(-2563,-2559),(-1932,-1927),(-1293,-1287),(-648,-640)]
private def reps_97 : List ℕ := [1,2,4,5,10,19]
private def wits_97 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(2,3),(4,1),(5,1),(4,3),(5,20),(1,5),(4,9),(10,1),(4,10),(1,15),(5,4),(10,20),(10,3),(2,5),(10,13),(1,23),(19,1),(19,18),(10,26),(1,4),(10,15),(2,15),(4,20),(10,4),(1,10),(19,10),(5,2),(19,4),(2,2),(4,5),(1,12),(19,15),(4,12),(2,23),(5,7),(5,10),(10,12),(5,5),(5,18),(19,13),(2,26),(2,4),(19,12),(19,20),(1,18),(4,15),(4,7),(1,3),(19,23),(19,2),(2,9),(2,10),(19,5),(5,3),(5,13),(10,2),(5,26),(5,15),(2,20),(4,2),(19,7),(1,2),(4,13),(2,12),(19,9),(5,12),(19,26),(1,26),(10,9),(4,23),(2,7),(10,7),(1,9),(10,10),(19,3),(19,6),(1,20),(10,5),(2,13),(10,18),(10,23),(5,9),(1,7),(4,26),(10,6),(4,4),(1,13),(5,23),(4,18),(5,6),(4,6),(2,18),(2,6),(1,6)]
theorem sixthB_bound_97 {a : ℕ} (hc : a.Coprime 97) :
    ‖sixthB 97 a‖ ≤ (419 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_97 wits_97 cosTbl_97 sinTbl_97
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_103 : List (ℤ × ℤ) := [(10000,10000),(9981,9982),(9925,9926),(9833,9834),(9703,9704),(9538,9539),(9337,9338),(9102,9103),(8832,8833),(8530,8531),(8196,8197),(7831,7833),(7438,7439),(7016,7018),(6569,6570),(6097,6098),(5602,5604),(5087,5089),(4552,4554),(4001,4003),(3434,3437),(2855,2858),(2265,2269),(1666,1671),(1060,1067),(450,458),(-154,-144),(-763,-755),(-1369,-1363),(-1971,-1966),(-2565,-2561),(-3149,-3146),(-3722,-3719),(-4281,-4279),(-4824,-4822),(-5349,-5347),(-5854,-5852),(-6337,-6336),(-6797,-6796),(-7232,-7230),(-7639,-7638),(-8018,-8017),(-8368,-8367),(-8686,-8685),(-8972,-8971),(-9225,-9224),(-9443,-9442),(-9626,-9625),(-9773,-9772),(-9884,-9883),(-9959,-9958),(-9996,-9995),(-9996,-9995),(-9959,-9958),(-9884,-9883),(-9773,-9772),(-9626,-9625),(-9443,-9442),(-9225,-9224),(-8972,-8971),(-8686,-8685),(-8368,-8367),(-8018,-8017),(-7639,-7638),(-7232,-7230),(-6797,-6796),(-6337,-6336),(-5854,-5852),(-5349,-5347),(-4824,-4822),(-4281,-4279),(-3722,-3719),(-3149,-3146),(-2565,-2561),(-1971,-1966),(-1369,-1363),(-763,-755),(-154,-144),(450,458),(1060,1067),(1666,1671),(2265,2269),(2855,2858),(3434,3437),(4001,4003),(4552,4554),(5087,5089),(5602,5604),(6097,6098),(6569,6570),(7016,7018),(7438,7439),(7831,7833),(8196,8197),(8530,8531),(8832,8833),(9102,9103),(9337,9338),(9538,9539),(9703,9704),(9833,9834),(9925,9926),(9981,9982)]
private def sinTbl_103 : List (ℤ × ℤ) := [(-1,9),(603,611),(1212,1218),(1816,1821),(2413,2417),(3001,3004),(3577,3580),(4140,4142),(4688,4690),(5218,5219),(5728,5730),(6217,6219),(6683,6684),(7124,7125),(7539,7540),(7925,7926),(8282,8283),(8608,8610),(8903,8904),(9164,9165),(9391,9392),(9583,9584),(9739,9740),(9859,9860),(9943,9944),(9989,9990),(9998,9999),(9970,9971),(9905,9906),(9804,9805),(9665,9666),(9491,9492),(9281,9283),(9037,9038),(8760,8761),(8449,8450),(8108,8109),(7736,7737),(7335,7336),(6907,6908),(6453,6454),(5975,5977),(5475,5477),(4955,4957),(4416,4418),(3861,3863),(3291,3293),(2708,2712),(2116,2120),(1515,1520),(908,915),(297,306),(-306,-297),(-915,-908),(-1520,-1515),(-2120,-2116),(-2712,-2708),(-3293,-3291),(-3863,-3861),(-4418,-4416),(-4957,-4955),(-5477,-5475),(-5977,-5975),(-6454,-6453),(-6908,-6907),(-7336,-7335),(-7737,-7736),(-8109,-8108),(-8450,-8449),(-8761,-8760),(-9038,-9037),(-9283,-9281),(-9492,-9491),(-9666,-9665),(-9805,-9804),(-9906,-9905),(-9971,-9970),(-9999,-9998),(-9990,-9989),(-9944,-9943),(-9860,-9859),(-9740,-9739),(-9584,-9583),(-9392,-9391),(-9165,-9164),(-8904,-8903),(-8610,-8608),(-8283,-8282),(-7926,-7925),(-7540,-7539),(-7125,-7124),(-6684,-6683),(-6219,-6217),(-5730,-5728),(-5219,-5218),(-4690,-4688),(-4142,-4140),(-3580,-3577),(-3004,-3001),(-2417,-2413),(-1821,-1816),(-1218,-1212),(-611,-603)]
private def reps_103 : List ℕ := [1,2,3,4,5,6]
private def wits_103 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(4,4),(1,3),(1,8),(3,5),(5,2),(5,7),(1,19),(1,12),(4,21),(2,3),(4,14),(2,8),(2,15),(6,5),(5,23),(3,10),(1,7),(3,3),(2,2),(2,19),(3,8),(2,12),(2,23),(1,14),(3,4),(4,3),(4,17),(1,17),(6,7),(4,8),(3,21),(4,15),(3,19),(5,3),(2,5),(3,12),(6,30),(6,10),(5,8),(2,7),(5,14),(6,3),(2,10),(4,2),(5,5),(4,19),(5,30),(6,8),(2,4),(4,12),(6,15),(4,23),(2,21),(2,14),(1,15),(6,4),(4,30),(1,2),(5,19),(1,23),(5,17),(2,17),(3,7),(5,12),(5,10),(1,5),(3,30),(6,21),(6,2),(1,10),(6,14),(6,19),(1,4),(3,15),(1,21),(4,5),(2,30),(6,12),(6,6),(5,4),(6,23),(5,6),(3,2),(3,14),(4,6),(4,7),(1,30),(3,6),(3,23),(5,21),(2,6),(4,10),(5,15),(1,6),(6,17),(3,17)]
theorem sixthB_bound_103 {a : ℕ} (hc : a.Coprime 103) :
    ‖sixthB 103 a‖ ≤ (300 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_103 wits_103 cosTbl_103 sinTbl_103
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def cosTbl_109 : List (ℤ × ℤ) := [(10000,10000),(9983,9984),(9933,9934),(9850,9851),(9735,9736),(9587,9588),(9407,9408),(9196,9197),(8955,8956),(8684,8685),(8384,8385),(8056,8057),(7701,7702),(7321,7322),(6916,6917),(6488,6490),(6039,6041),(5570,5571),(5082,5084),(4577,4579),(4057,4059),(3524,3526),(2978,2981),(2423,2426),(1859,1863),(1288,1294),(713,721),(135,145),(-433,-424),(-1008,-1001),(-1580,-1574),(-2146,-2142),(-2705,-2702),(-3255,-3252),(-3794,-3792),(-4321,-4319),(-4833,-4832),(-5330,-5328),(-5808,-5807),(-6268,-6266),(-6706,-6705),(-7122,-7121),(-7515,-7514),(-7883,-7882),(-8224,-8223),(-8538,-8537),(-8824,-8823),(-9080,-9079),(-9307,-9306),(-9502,-9501),(-9666,-9665),(-9798,-9797),(-9897,-9896),(-9963,-9962),(-9996,-9995),(-9996,-9995),(-9963,-9962),(-9897,-9896),(-9798,-9797),(-9666,-9665),(-9502,-9501),(-9307,-9306),(-9080,-9079),(-8824,-8823),(-8538,-8537),(-8224,-8223),(-7883,-7882),(-7515,-7514),(-7122,-7121),(-6706,-6705),(-6268,-6266),(-5808,-5807),(-5330,-5328),(-4833,-4832),(-4321,-4319),(-3794,-3792),(-3255,-3252),(-2705,-2702),(-2146,-2142),(-1580,-1574),(-1008,-1001),(-433,-424),(135,145),(713,721),(1288,1294),(1859,1863),(2423,2426),(2978,2981),(3524,3526),(4057,4059),(4577,4579),(5082,5084),(5570,5571),(6039,6041),(6488,6490),(6916,6917),(7321,7322),(7701,7702),(8056,8057),(8384,8385),(8684,8685),(8955,8956),(9196,9197),(9407,9408),(9587,9588),(9735,9736),(9850,9851),(9933,9934),(9983,9984)]
private def sinTbl_109 : List (ℤ × ℤ) := [(-1,9),(569,577),(1145,1151),(1717,1722),(2282,2286),(2840,2843),(3388,3391),(3925,3927),(4449,4451),(4957,4959),(5450,5451),(5924,5925),(6378,6379),(6811,6812),(7222,7223),(7608,7609),(7969,7971),(8304,8305),(8611,8612),(8890,8891),(9139,9140),(9357,9359),(9545,9546),(9701,9702),(9825,9826),(9916,9917),(9974,9975),(9998,9999),(9990,9991),(9949,9950),(9874,9875),(9767,9768),(9627,9628),(9455,9456),(9252,9253),(9018,9019),(8754,8755),(8461,8462),(8140,8141),(7792,7793),(7418,7419),(7019,7021),(6597,6599),(6153,6155),(5689,5691),(5206,5207),(4705,4707),(4189,4191),(3658,3661),(3116,3118),(2562,2566),(2000,2005),(1431,1437),(857,865),(280,289),(-289,-280),(-865,-857),(-1437,-1431),(-2005,-2000),(-2566,-2562),(-3118,-3116),(-3661,-3658),(-4191,-4189),(-4707,-4705),(-5207,-5206),(-5691,-5689),(-6155,-6153),(-6599,-6597),(-7021,-7019),(-7419,-7418),(-7793,-7792),(-8141,-8140),(-8462,-8461),(-8755,-8754),(-9019,-9018),(-9253,-9252),(-9456,-9455),(-9628,-9627),(-9768,-9767),(-9875,-9874),(-9950,-9949),(-9991,-9990),(-9999,-9998),(-9975,-9974),(-9917,-9916),(-9826,-9825),(-9702,-9701),(-9546,-9545),(-9359,-9357),(-9140,-9139),(-8891,-8890),(-8612,-8611),(-8305,-8304),(-7971,-7969),(-7609,-7608),(-7223,-7222),(-6812,-6811),(-6379,-6378),(-5925,-5924),(-5451,-5450),(-4959,-4957),(-4451,-4449),(-3927,-3925),(-3391,-3388),(-2843,-2840),(-2286,-2282),(-1722,-1717),(-1151,-1145),(-577,-569)]
private def reps_109 : List ℕ := [1,2,3,6,9,11]
private def wits_109 : List (ℕ × ℕ) := [(0,0),(1,1),(2,1),(3,1),(1,6),(3,5),(6,1),(3,3),(2,6),(9,1),(6,5),(11,1),(3,6),(6,11),(6,3),(9,5),(1,15),(2,4),(11,13),(2,2),(3,30),(9,3),(9,4),(2,9),(6,6),(9,25),(3,16),(1,25),(3,18),(3,23),(11,18),(9,2),(2,15),(2,13),(1,10),(9,15),(9,6),(11,30),(1,5),(11,4),(6,30),(2,3),(11,11),(1,30),(11,6),(1,16),(1,23),(11,10),(3,15),(9,9),(11,2),(6,4),(6,16),(6,25),(2,25),(2,18),(6,18),(6,2),(6,23),(11,16),(9,30),(3,11),(11,3),(1,4),(1,2),(11,20),(1,9),(11,15),(2,10),(6,9),(11,23),(1,13),(11,9),(9,20),(9,11),(1,3),(2,5),(2,11),(9,16),(11,25),(3,4),(3,25),(1,18),(3,2),(9,18),(6,20),(2,30),(9,23),(9,10),(3,9),(2,16),(11,5),(2,23),(1,11),(9,13),(6,10),(6,15),(3,20),(11,8),(6,13),(9,8),(2,20),(3,10),(6,8),(3,13),(1,20),(3,8),(2,8),(1,8)]
theorem sixthB_bound_109 {a : ℕ} (hc : a.Coprime 109) :
    ‖sixthB 109 a‖ ≤ (371 : ℝ) / 1000 :=
  sixthB_of_cosets hc reps_109 wits_109 cosTbl_109 sinTbl_109
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A252486Research
end CachedCosetTables

section EnvelopeAndSeries

namespace A252486Research

-- Exact bound for p = 3, t = 1 (not covered by hp5 : 5 ≤ p)
theorem sixthB_three_one {a : ℕ} (hc : a.Coprime 3) : ‖sixthB 3 a‖ ≤ 58 / 100 := by
  have ha : a % 3 = 1 ∨ a % 3 = 2 := by
    have hg := Nat.gcd_eq_one_iff.mp hc
    have hnd : ¬ 3 ∣ a := fun h => absurd (hg 3 h (dvd_refl 3)) (by decide)
    omega
  rw [sixthB_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : (∑ x : ZMod 3, ZMod.stdAddChar ((a : ZMod 3) * x ^ 6)) =
      1 + 2 * Complex.exp (2 * Real.pi * Complex.I * ((a % 3 : ℕ) : ℂ) / 3) := by
    have h012 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [h012]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
    have h1 : (1 : ZMod 3) ^ 6 = 1 := by decide
    have h2 : (2 : ZMod 3) ^ 6 = 1 := by decide
    have h0 : (0 : ZMod 3) ^ 6 = 0 := by decide
    rw [h0, h1, h2, mul_zero, mul_one, ZMod.stdAddChar.map_zero_eq_one]
    have ham : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod a 3).symm
    rw [ham, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    ring
  rw [hsum]
  have hnorm_sq : ∀ r : ℕ, r = 1 ∨ r = 2 →
      ‖(1 : ℂ) + 2 * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / 3)‖ ^ 2 = 3 := by
    intro r hr
    have harg : (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) / 3 =
        ((2 * Real.pi * (r : ℝ) / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, Complex.add_im, Complex.one_im,
      Complex.mul_im, Complex.cos_ofReal_im, Complex.mul_I_im, Complex.sin_ofReal_re]
    rcases hr with rfl | rfl
    · have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      have hs : Real.sin (2 * Real.pi / 3) ^ 2 = 3 / 4 := by
        have := Real.sin_sq_add_cos_sq (2 * Real.pi / 3); rw [hc] at this; linarith
      norm_num; rw [hc]; nlinarith [hs]
    · have hc : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
        rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_three]; ring
      have hs : Real.sin (2 * Real.pi * 2 / 3) ^ 2 = 3 / 4 := by
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * 2 / 3); rw [hc] at this; linarith
      norm_num; rw [hc]; nlinarith [hs]
  have hs := hnorm_sq (a % 3) ha
  have hle : ‖(1 : ℂ) + 2 * Complex.exp (2 * Real.pi * Complex.I * ((a % 3 : ℕ) : ℂ) / 3)‖ ≤ 3 * (58 / 100) := by
    nlinarith [norm_nonneg ((1 : ℂ) + 2 * Complex.exp (2 * Real.pi * Complex.I * ((a % 3 : ℕ) : ℂ) / 3))]
  norm_num; linarith

def primeLoss (p : ℕ) : ℕ :=
  if p = 2 then 6 else if p = 3 then 7 else if p = 7 then 6
  else if p = 13 then 7 else if p = 19 then 3 else if p = 37 then 4 else 1

def localLoss (n : ℕ) : ℕ :=
  (if 2 ∣ n then 6 else 1) * (if 3 ∣ n then 7 else 1) * (if 7 ∣ n then 6 else 1) *
  (if 13 ∣ n then 7 else 1) * (if 19 ∣ n then 3 else 1) * (if 37 ∣ n then 4 else 1)

def otherLoss (n : ℕ) : ℕ :=
  (if 19 ∣ n then 3 else 1) * (if 37 ∣ n then 4 else 1)

private theorem primeLoss_pos (p : ℕ) : 1 ≤ primeLoss p := by
  unfold primeLoss; split_ifs <;> decide

private theorem localLoss_bound (q : ℕ) : localLoss q ≤ 21168 := by
  unfold localLoss; split_ifs <;> decide

private theorem otherLoss_bound (q : ℕ) : otherLoss q ≤ 12 := by
  unfold otherLoss; split_ifs <;> decide

private theorem loss_coprime_factor {p m n : ℕ} (hp : p.Prime) (hc : m.Coprime n) (v : ℕ) :
    (if p ∣ m * n then v else 1) = (if p ∣ m then v else 1) * (if p ∣ n then v else 1) := by
  by_cases hm : p ∣ m
  · have hn : ¬ p ∣ n := fun hn => by
      have hd := Nat.dvd_gcd hm hn; rw [hc.gcd_eq_one] at hd; exact hp.not_dvd_one hd
    simp [hm, hn, dvd_mul_of_dvd_left hm n]
  · by_cases hn : p ∣ n
    · simp [hm, hn, dvd_mul_of_dvd_right hn m]
    · have hmn : ¬ p ∣ m * n := fun h => (hp.dvd_mul.mp h).elim hm hn
      simp [hm, hn, hmn]

private theorem localLoss_coprime {m n : ℕ} (h : m.Coprime n) :
    localLoss (m * n) = localLoss m * localLoss n := by
  unfold localLoss
  simp only [loss_coprime_factor (by decide : Nat.Prime 2) h,
    loss_coprime_factor (by decide : Nat.Prime 3) h,
    loss_coprime_factor (by decide : Nat.Prime 7) h,
    loss_coprime_factor (by decide : Nat.Prime 13) h,
    loss_coprime_factor (by decide : Nat.Prime 19) h,
    loss_coprime_factor (by decide : Nat.Prime 37) h]
  ring

private theorem otherLoss_coprime {m n : ℕ} (h : m.Coprime n) :
    otherLoss (m * n) = otherLoss m * otherLoss n := by
  unfold otherLoss
  simp only [loss_coprime_factor (by decide : Nat.Prime 19) h,
    loss_coprime_factor (by decide : Nat.Prime 37) h]
  ring

private theorem localLoss_power {p t : ℕ} (hp : p.Prime) (ht : 0 < t) :
    localLoss (p ^ t) = primeLoss p := by
  have hd (q : ℕ) (hq : q.Prime) : q ∣ p ^ t ↔ q = p := by
    rw [hq.prime.dvd_pow_iff_dvd ht.ne', Nat.prime_dvd_prime_iff_eq hq hp]
  unfold localLoss primeLoss
  simp only [hd 2 (by decide), hd 3 (by decide), hd 7 (by decide),
    hd 13 (by decide), hd 19 (by decide), hd 37 (by decide)]
  by_cases h2 : p = 2
  · subst p; norm_num
  by_cases h3 : p = 3
  · subst p; norm_num
  by_cases h7 : p = 7
  · subst p; norm_num
  by_cases h13 : p = 13
  · subst p; norm_num
  by_cases h19 : p = 19
  · subst p; norm_num
  by_cases h37 : p = 37
  · subst p; norm_num
  simp [Ne.symm h2, Ne.symm h3, Ne.symm h7, Ne.symm h13, Ne.symm h19, Ne.symm h37, h2, h3, h7, h13, h19, h37]

private theorem otherLoss_power {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hnot : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 13) :
    otherLoss (p ^ t) = primeLoss p := by
  have hd (q : ℕ) (hq : q.Prime) : q ∣ p ^ t ↔ q = p := by
    rw [hq.prime.dvd_pow_iff_dvd ht.ne', Nat.prime_dvd_prime_iff_eq hq hp]
  unfold otherLoss primeLoss
  simp only [hd 19 (by decide), hd 37 (by decide)]
  obtain ⟨h2, h3, h7, h13⟩ := hnot
  by_cases h19 : p = 19
  · subst p; norm_num
  by_cases h37 : p = 37
  · subst p; norm_num
  simp [Ne.symm h19, Ne.symm h37, h2, h3, h7, h13, h19, h37]

private theorem prime_lt127_cases {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h127 : p < 127) (hd : 3 ∣ p - 1) :
    p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 43 ∨
    p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 79 ∨ p = 97 ∨ p = 103 ∨ p = 109 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h3m : (p - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hm6 : p % 6 = 1 := by omega
  have hlist : (List.range 127).all (fun n => !decide (Nat.Prime n) || !decide (n % 6 = 1) ||
      decide (n = 7 ∨ n = 13 ∨ n = 19 ∨ n = 31 ∨ n = 37 ∨ n = 43 ∨
      n = 61 ∨ n = 67 ∨ n = 73 ∨ n = 79 ∨ n = 97 ∨ n = 103 ∨ n = 109)) = true := by decide +kernel
  have hres := List.all_eq_true.mp hlist p (List.mem_range.mpr h127)
  rw [decide_eq_true hp, decide_eq_true hm6] at hres
  simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq] using hres

private theorem prime_level_est {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ‖sixthB p a‖ ≤ 953 / 1000 ∧ (p : ℝ) * ‖sixthB p a‖ ^ 6 ≤ (primeLoss p : ℝ) := by
  by_cases h2 : p = 2
  · subst p; rw [sixthB_two_one hc, norm_zero]; norm_num [primeLoss]
  by_cases h3 : p = 3
  · subst p
    have hb := sixthB_three_one hc
    refine ⟨hb.trans (by norm_num), ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 6) (by norm_num)).trans
      (by norm_num [primeLoss])
  have h5 : 5 ≤ p := by
    have hge := hp.two_le
    by_contra hlt; interval_cases p <;> norm_num at hp <;> simp_all
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast h5
  by_cases hnd : ¬ 3 ∣ p - 1
  · have hb := sixthB_prime_mod3 hp h5 hc hnd
    have hsq : ‖sixthB p a‖ ^ 2 = 1 / (p : ℝ) := by
      rw [hb, div_pow, Real.sq_sqrt (by linarith)]; field_simp
    have hle : ‖sixthB p a‖ ≤ 953 / 1000 := by
      have hsq_le : ‖sixthB p a‖ ^ 2 ≤ (953 / 1000 : ℝ) ^ 2 := by
        rw [hsq, div_le_iff₀ (by linarith)]; nlinarith
      nlinarith [norm_nonneg (sixthB p a)]
    refine ⟨hle, ?_⟩
    have h6 : ‖sixthB p a‖ ^ 6 = (1 / (p : ℝ)) ^ 3 := by
      rw [show ‖sixthB p a‖ ^ 6 = (‖sixthB p a‖ ^ 2) ^ 3 by ring, hsq]
    rw [h6]
    have h1 : (p : ℝ) * (1 / (p : ℝ)) ^ 3 ≤ 1 := by
      rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
      calc (p : ℝ) = (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        _ = (p : ℝ) ^ 3 := by ring
    exact h1.trans (by exact_mod_cast primeLoss_pos p)
  push Not at hnd
  by_cases h127 : 127 ≤ p
  · have hb := sixthB_prime hp hc
    have hp127 : (127 : ℝ) ≤ p := by exact_mod_cast h127
    have hsq : ‖sixthB p a‖ ^ 2 ≤ 25 / (p : ℝ) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)] at this
      exact this.trans_eq (by field_simp; ring)
    have hle : ‖sixthB p a‖ ≤ 953 / 1000 := by
      have : ‖sixthB p a‖ ^ 2 ≤ (953 / 1000 : ℝ) ^ 2 :=
        hsq.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
      nlinarith [norm_nonneg (sixthB p a)]
    refine ⟨hle, ?_⟩
    have h6 : ‖sixthB p a‖ ^ 6 ≤ (25 / (p : ℝ)) ^ 3 := by
      rw [show ‖sixthB p a‖ ^ 6 = (‖sixthB p a‖ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 3
    have h1 : (p : ℝ) * (25 / (p : ℝ)) ^ 3 ≤ 1 := by
      rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
      calc (p : ℝ) * 25 ^ 3 ≤ (p : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        _ = (p : ℝ) ^ 3 := by ring
    exact (mul_le_mul_of_nonneg_left h6 (by linarith)).trans
      (h1.trans (by exact_mod_cast primeLoss_pos p))
  have hc' := prime_lt127_cases hp h5 (by omega) hnd
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | have hq := sixthB_bound_7 hc
    | have hq := sixthB_bound_13 hc
    | have hq := sixthB_bound_19 hc
    | have hq := sixthB_bound_31 hc
    | have hq := sixthB_bound_37 hc
    | have hq := sixthB_bound_43 hc
    | have hq := sixthB_bound_61 hc
    | have hq := sixthB_bound_67 hc
    | have hq := sixthB_bound_73 hc
    | have hq := sixthB_bound_79 hc
    | have hq := sixthB_bound_97 hc
    | have hq := sixthB_bound_103 hc
    | have hq := sixthB_bound_109 hc
  all_goals constructor
  all_goals first
    | exact hq.trans (by norm_num)
    | (apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 6) (by positivity)).trans
       norm_num [primeLoss])

private theorem prime_power_est {p : ℕ} (hp : p.Prime) (t : ℕ) (ht : 0 < t) (a : ℕ)
    (hc : a.Coprime (p ^ t)) :
    ‖sixthB (p ^ t) a‖ ≤ 953 / 1000 ∧
      (p ^ t : ℕ) * ‖sixthB (p ^ t) a‖ ^ 6 ≤ (primeLoss p : ℝ) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpP : (0 : ℝ) < p := by linarith
    by_cases h1 : t = 1
    · subst t; simpa using prime_level_est hp (by simpa using hc)
    by_cases h6 : t ≤ 6
    · by_cases ex22 : p = 2 ∧ t = 2
      · obtain ⟨rfl, rfl⟩ := ex22
        have hq := sixthB_bound_4 hc
        refine ⟨hq.trans (by norm_num), ?_⟩
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 6) (by norm_num)).trans
          (by norm_num [primeLoss])
      by_cases ex23 : p = 2 ∧ t = 3
      · obtain ⟨rfl, rfl⟩ := ex23
        have hq := sixthB_bound_8 hc
        refine ⟨hq.trans (by norm_num), ?_⟩
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 6) (by norm_num)).trans
          (by norm_num [primeLoss])
      by_cases ex32 : p = 3 ∧ t = 2
      · obtain ⟨rfl, rfl⟩ := ex32
        have hq := sixthB_bound_9 hc
        refine ⟨hq.trans (by norm_num), ?_⟩
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 6) (by norm_num)).trans
          (by norm_num [primeLoss])
      have hh := sixthB_small_level hp (by omega : 2 ≤ t) h6
        (fun he => by subst he; omega) (fun he => by subst he; omega) hc
      rw [hh, norm_inv, Complex.norm_natCast]
      constructor
      · rw [inv_eq_one_div, div_le_iff₀ hpP]; linarith
      · have hlt : (p : ℝ) ^ t ≤ (p : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) h6
        rw [Nat.cast_pow, inv_pow, ← div_eq_mul_inv]
        exact ((div_le_one (by positivity)).mpr hlt).trans (by exact_mod_cast primeLoss_pos p)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ t)
    have hr' : t = r + 6 := by omega
    have hrpos : 0 < r := by omega
    rw [hr'] at hc ⊢
    obtain ⟨hu, hv⟩ := ih r (by omega) hrpos a
      (hc.coprime_dvd_right (pow_dvd_pow p (by omega : r ≤ r + 6)))
    rw [sixthB_raise hp hrpos hc, norm_mul, norm_inv, Complex.norm_natCast]
    constructor
    · have hinv : (p : ℝ)⁻¹ ≤ 1 := by rw [inv_eq_one_div, div_le_one hpP]; linarith
      exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans (by simpa using hu)
    · convert hv using 1
      push_cast; rw [pow_add, mul_pow, inv_pow]; field_simp

theorem sixthB_envelope (q a : ℕ) (hq : 2 ≤ q) (hc : a.Coprime q) :
    ‖sixthB q a‖ ≤ 953 / 1000 ∧ (q : ℝ) * ‖sixthB q a‖ ^ 6 ≤ 21168 := by
  suffices allQ : ∀ q a : ℕ, 2 ≤ q → a.Coprime q →
      ‖sixthB q a‖ ≤ 953 / 1000 ∧ (q : ℝ) * ‖sixthB q a‖ ^ 6 ≤ (localLoss q : ℝ) by
    obtain ⟨h1, h2⟩ := allQ q a hq hc
    exact ⟨h1, h2.trans (by exact_mod_cast localLoss_bound q)⟩
  apply Nat.recOnPosPrimePosCoprime
  · intro p t hp ht a _ hc
    rw [localLoss_power hp ht]; exact prime_power_est hp t ht a hc
  · intro _ h; omega
  · intro _ h; omega
  · intro m n hm hn hc hmB hnB a _ ha
    letI : NeZero m := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    obtain ⟨hu, hv⟩ := hmB (a * n ^ 5) hm
      ((ha.coprime_dvd_right (dvd_mul_right m n)).mul_left (hc.symm.pow_left 5))
    obtain ⟨hu', hv'⟩ := hnB (a * m ^ 5) hn
      ((ha.coprime_dvd_right (dvd_mul_left n m)).mul_left (hc.pow_left 5))
    rw [sixthB_mul hc, norm_mul, localLoss_coprime hc]
    constructor
    · exact (mul_le_mul hu hu' (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · push_cast; rw [mul_pow, mul_mul_mul_comm]
      exact mul_le_mul hv hv' (by positivity) (by positivity)

private theorem prime_level_other {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p)
    (hnot : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 13) :
    ‖sixthB p a‖ ≤ 718 / 1000 ∧ (p : ℝ) * ‖sixthB p a‖ ^ 6 ≤ (primeLoss p : ℝ) := by
  obtain ⟨h2, h3, h7, h13⟩ := hnot
  have h5 : 5 ≤ p := by
    have hge := hp.two_le
    by_contra hlt; interval_cases p <;> norm_num at hp <;> simp_all
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast h5
  by_cases hnd : ¬ 3 ∣ p - 1
  · have hb := sixthB_prime_mod3 hp h5 hc hnd
    have hsq : ‖sixthB p a‖ ^ 2 = 1 / (p : ℝ) := by
      rw [hb, div_pow, Real.sq_sqrt (by linarith)]; field_simp
    have hle : ‖sixthB p a‖ ≤ 718 / 1000 := by
      have : ‖sixthB p a‖ ^ 2 ≤ (718 / 1000 : ℝ) ^ 2 := by
        rw [hsq, div_le_iff₀ (by linarith)]; nlinarith
      nlinarith [norm_nonneg (sixthB p a)]
    refine ⟨hle, ?_⟩
    have h6 : ‖sixthB p a‖ ^ 6 = (1 / (p : ℝ)) ^ 3 := by
      rw [show ‖sixthB p a‖ ^ 6 = (‖sixthB p a‖ ^ 2) ^ 3 by ring, hsq]
    rw [h6]
    have h1 : (p : ℝ) * (1 / (p : ℝ)) ^ 3 ≤ 1 := by
      rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
      calc (p : ℝ) = (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        _ = (p : ℝ) ^ 3 := by ring
    exact h1.trans (by exact_mod_cast primeLoss_pos p)
  push Not at hnd
  by_cases h127 : 127 ≤ p
  · have hb := sixthB_prime hp hc
    have hp127 : (127 : ℝ) ≤ p := by exact_mod_cast h127
    have hsq : ‖sixthB p a‖ ^ 2 ≤ 25 / (p : ℝ) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)] at this
      exact this.trans_eq (by field_simp; ring)
    have hle : ‖sixthB p a‖ ≤ 718 / 1000 := by
      have : ‖sixthB p a‖ ^ 2 ≤ (718 / 1000 : ℝ) ^ 2 :=
        hsq.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
      nlinarith [norm_nonneg (sixthB p a)]
    refine ⟨hle, (prime_level_est hp hc).2⟩
  have hc' := prime_lt127_cases hp h5 (by omega) hnd
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h7
  · exact absurd rfl h13
  all_goals first
    | have hq := sixthB_bound_19 hc
    | have hq := sixthB_bound_31 hc
    | have hq := sixthB_bound_37 hc
    | have hq := sixthB_bound_43 hc
    | have hq := sixthB_bound_61 hc
    | have hq := sixthB_bound_67 hc
    | have hq := sixthB_bound_73 hc
    | have hq := sixthB_bound_79 hc
    | have hq := sixthB_bound_97 hc
    | have hq := sixthB_bound_103 hc
    | have hq := sixthB_bound_109 hc
  all_goals exact ⟨hq.trans (by norm_num), (prime_level_est hp hc).2⟩

theorem sixthB_other_envelope (q a : ℕ) (hq : 2 ≤ q) (hcop : q.Coprime 546) (hc : a.Coprime q) :
    ‖sixthB q a‖ ≤ 718 / 1000 ∧ (q : ℝ) * ‖sixthB q a‖ ^ 6 ≤ 12 := by
  suffices allQ : ∀ q a : ℕ, 2 ≤ q → q.Coprime 546 → a.Coprime q →
      ‖sixthB q a‖ ≤ 718 / 1000 ∧ (q : ℝ) * ‖sixthB q a‖ ^ 6 ≤ (otherLoss q : ℝ) by
    obtain ⟨h1, h2⟩ := allQ q a hq hcop hc
    exact ⟨h1, h2.trans (by exact_mod_cast otherLoss_bound q)⟩
  apply Nat.recOnPosPrimePosCoprime
  · intro p t hp ht a _ hcop ha
    have hnot : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 13 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> subst he
      · have := hcop.coprime_dvd_left (dvd_pow_self 2 ht.ne')
        exact absurd (this.gcd_eq_one) (by decide)
      · have := hcop.coprime_dvd_left (dvd_pow_self 3 ht.ne')
        exact absurd (this.gcd_eq_one) (by decide)
      · have := hcop.coprime_dvd_left (dvd_pow_self 7 ht.ne')
        exact absurd (this.gcd_eq_one) (by decide)
      · have := hcop.coprime_dvd_left (dvd_pow_self 13 ht.ne')
        exact absurd (this.gcd_eq_one) (by decide)
    rw [otherLoss_power hp ht hnot]
    induction t using Nat.strong_induction_on generalizing a with
    | h t ih =>
      have hpR : (5 : ℝ) ≤ p := by
        have h2 := hp.two_le
        have : 5 ≤ p := by
          by_contra hlt
          interval_cases p
          · exact hnot.1 rfl
          · exact hnot.2.1 rfl
          · norm_num at hp
        exact_mod_cast this
      have hpP : (0 : ℝ) < p := by linarith
      by_cases h1 : t = 1
      · subst t; simpa using prime_level_other hp (by simpa using ha) hnot
      by_cases h6 : t ≤ 6
      · have hh := sixthB_small_level hp (by omega : 2 ≤ t) h6
          (fun he => absurd he hnot.1) (fun he => absurd he hnot.2.1) ha
        rw [hh, norm_inv, Complex.norm_natCast]
        refine ⟨by rw [inv_eq_one_div, div_le_iff₀ hpP]; linarith, ?_⟩
        have hlt : (p : ℝ) ^ t ≤ (p : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) h6
        rw [Nat.cast_pow, inv_pow, ← div_eq_mul_inv]
        exact ((div_le_one (by positivity)).mpr hlt).trans (by exact_mod_cast primeLoss_pos p)
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ t)
      have hr' : t = r + 6 := by omega
      have hrpos : 0 < r := by omega
      rw [hr'] at ha hcop ⊢
      have hrc : (p ^ r).Coprime 546 := hcop.coprime_dvd_left (pow_dvd_pow p (by omega : r ≤ r + 6))
      have hra : a.Coprime (p ^ r) := ha.coprime_dvd_right (pow_dvd_pow p (by omega : r ≤ r + 6))
      have hr2 : 2 ≤ p ^ r := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hrpos
      obtain ⟨hu, hv⟩ := ih r (by omega) hrpos a hr2 hrc hra
      rw [sixthB_raise hp hrpos ha, norm_mul, norm_inv, Complex.norm_natCast]
      refine ⟨(mul_le_mul_of_nonneg_right (by rw [inv_eq_one_div, div_le_one hpP]; linarith)
        (norm_nonneg _)).trans (by simpa using hu), ?_⟩
      convert hv using 1; push_cast; rw [pow_add, mul_pow, inv_pow]; field_simp
  · intro _ h; omega
  · intro _ h; omega
  · intro m n hm hn hc hmB hnB a _ hcop ha
    letI : NeZero m := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    obtain ⟨hu, hv⟩ := hmB (a * n ^ 5) hm (hcop.coprime_dvd_left (dvd_mul_right m n))
      ((ha.coprime_dvd_right (dvd_mul_right m n)).mul_left (hc.symm.pow_left 5))
    obtain ⟨hu', hv'⟩ := hnB (a * m ^ 5) hn (hcop.coprime_dvd_left (dvd_mul_left n m))
      ((ha.coprime_dvd_right (dvd_mul_left n m)).mul_left (hc.pow_left 5))
    rw [sixthB_mul hc, norm_mul, otherLoss_coprime hc]
    constructor
    · exact (mul_le_mul hu hu' (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · push_cast; rw [mul_pow, mul_mul_mul_comm]
      exact mul_le_mul hv hv' (by positivity) (by positivity)

-- Finite reciprocal-square tail
theorem sum_inv_square_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 2) ^ 2 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (1 : ℝ) / ((n : ℝ) + 2) ^ 2 ≤ 1 / (n + 1) - 1 / (n + 2) := by
      field_simp; nlinarith
    push_cast; rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]; linarith

private theorem inv_sq_finset (S : Finset ℕ) (hs : ∀ q ∈ S, 2 ≤ q) :
    ∑ q ∈ S, (1 : ℝ) / q ^ 2 ≤ 1 := by
  let K := S.sup id + 1
  have hsub : S ⊆ Finset.Ico 2 K := fun q hq =>
    Finset.mem_Ico.mpr ⟨hs q hq, Nat.lt_succ_of_le (Finset.le_sup (f := id) hq)⟩
  calc
    _ ≤ ∑ q ∈ Finset.Ico 2 K, (1 : ℝ) / q ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ 1 := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      simp_rw [add_comm (2 : ℝ)]
      exact (sum_inv_square_two _).trans (sub_le_self _ (by positivity))

def reducedNums (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun a => a.Coprime q)

noncomputable def numeratorNorm (q s : ℕ) : ℝ :=
  ∑ a ∈ reducedNums q, ‖sixthB q a‖ ^ s

theorem numeratorNorm_nonneg (q s : ℕ) : 0 ≤ numeratorNorm q s := by
  unfold numeratorNorm; positivity

theorem numeratorNorm_one (s : ℕ) : numeratorNorm 1 s = 1 := by
  simp [numeratorNorm, reducedNums, sixthB_one]

private theorem reduce_numerators {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hf : ∀ a ∈ reducedNums q, (q : ℝ) * f a ≤ h) : ∑ a ∈ reducedNums q, f a ≤ h := by
  apply le_of_mul_le_mul_left (a := (q : ℝ)) _ (by exact_mod_cast hq)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _a ∈ reducedNums q, h := Finset.sum_le_sum hf
    _ ≤ (q : ℝ) * h := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hh
      have hh : (reducedNums q).card ≤ q :=
        (Finset.card_filter_le (Finset.range q) _).trans_eq (Finset.card_range q)
      exact_mod_cast hh

-- Tail bound for b = 32: q^2 * numeratorNorm q 32 ≤ 2^72 / q^2
theorem numeratorNorm_32_weighted {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) ^ 2 * numeratorNorm q 32 ≤ (2 : ℝ) ^ 72 / q ^ 2 := by
  unfold numeratorNorm
  rw [Finset.mul_sum]
  apply reduce_numerators (by omega) _ _ (by positivity)
  intro a ha
  obtain ⟨h1, h2⟩ := sixthB_envelope q a hq (Finset.mem_filter.mp ha).2
  have hb0 := norm_nonneg (sixthB q a)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h5 := pow_le_pow_left₀ (mul_nonneg hqr.le (pow_nonneg hb0 _)) h2 5
  have hsq : ‖sixthB q a‖ ^ 2 ≤ 1 := by nlinarith [h1]
  apply (le_div_iff₀ (sq_pos_of_pos hqr)).mpr
  calc
    ((q : ℝ) * ((q : ℝ) ^ 2 * ‖sixthB q a‖ ^ 32)) * (q : ℝ) ^ 2
        = ((q : ℝ) * ‖sixthB q a‖ ^ 6) ^ 5 * ‖sixthB q a‖ ^ 2 := by ring
    _ ≤ (21168 : ℝ) ^ 5 * 1 := mul_le_mul h5 hsq (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ 72 := by norm_num

theorem series_weighted_32 (S : Finset ℕ) (hs : ∀ q ∈ S, 2 ≤ q) :
    ∑ q ∈ S, (q : ℝ) ^ 2 * numeratorNorm q 32 ≤ 2 ^ 72 := by
  calc
    _ ≤ ∑ q ∈ S, ((2 : ℝ) ^ 72 * (1 / q ^ 2)) := Finset.sum_le_sum (fun q hq =>
        (numeratorNorm_32_weighted (hs q hq)).trans_eq (by ring))
    _ ≤ 2 ^ 72 := by rw [← Finset.mul_sum]; linarith [inv_sq_finset S hs]

theorem series_tail_32 (S : Finset ℕ) (Q : ℕ) (hQ : 0 < Q) (hs : ∀ q ∈ S, Q < q) :
    ∑ q ∈ S, numeratorNorm q 32 ≤ 2 ^ 72 / (Q : ℝ) ^ 2 := by
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast hQ) _)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ q ∈ S, (q : ℝ) ^ 2 * numeratorNorm q 32 := Finset.sum_le_sum (fun q hq => by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (numeratorNorm_nonneg ..)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hs q hq).le) _)
    _ ≤ _ := series_weighted_32 _ (by intro q hq; have := hs q hq; omega)

-- Sub-multiplicativity of numeratorNorm via CRT (injective map, no surjectivity needed!)
theorem numeratorNorm_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (s : ℕ) :
    numeratorNorm (m * n) s ≤ numeratorNorm m s * numeratorNorm n s := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (m * n) := ⟨(mul_pos hm hn).ne'⟩
  let f : ℕ → ℕ × ℕ := fun a => ((a * n ^ 5) % m, (a * m ^ 5) % n)
  have hmaps : ∀ a ∈ reducedNums (m * n), f a ∈ reducedNums m ×ˢ reducedNums n := by
    intro a ha
    obtain ⟨_, hca⟩ := Finset.mem_filter.mp ha
    have hcm : (a * n ^ 5).Coprime m :=
      (hca.coprime_dvd_right (dvd_mul_right m n)).mul_left (hc.symm.pow_left 5)
    have hcn : (a * m ^ 5).Coprime n :=
      (hca.coprime_dvd_right (dvd_mul_left n m)).mul_left (hc.pow_left 5)
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), by
        rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), by
        rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcn⟩
  have hinj : Set.InjOn f (reducedNums (m * n)) := by
    intro a ha b hb hab
    have hlt_a : a < m * n := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hlt_b : b < m * n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h1 : (a * n ^ 5) % m = (b * n ^ 5) % m := congrArg Prod.fst hab
    have h2 : (a * m ^ 5) % n = (b * m ^ 5) % n := congrArg Prod.snd hab
    have hm' : a ≡ b [MOD m] := Nat.ModEq.cancel_right_of_coprime (hc.pow_right 5) h1
    have hn' : a ≡ b [MOD n] := Nat.ModEq.cancel_right_of_coprime (hc.symm.pow_right 5) h2
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm', hn'⟩).eq_of_lt_of_lt hlt_a hlt_b
  unfold numeratorNorm
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  calc
    ∑ a ∈ reducedNums (m * n), ‖sixthB (m * n) a‖ ^ s
        = ∑ a ∈ reducedNums (m * n), ‖sixthB m (f a).1‖ ^ s * ‖sixthB n (f a).2‖ ^ s := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sixthB_mul hc, norm_mul, mul_pow]
          dsimp [f]
          rw [sixthB_mod_eq, sixthB_mod_eq]
    _ = ∑ p ∈ (reducedNums (m * n)).image f, ‖sixthB m p.1‖ ^ s * ‖sixthB n p.2‖ ^ s :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => ‖sixthB m p.1‖ ^ s * ‖sixthB n p.2‖ ^ s) hinj).symm
    _ ≤ ∑ p ∈ reducedNums m ×ˢ reducedNums n, ‖sixthB m p.1‖ ^ s * ‖sixthB n p.2‖ ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)

-- Raising lemma for numeratorNorm
private theorem card_reducedNums_le (q : ℕ) : (reducedNums q).card ≤ q :=
  (Finset.card_filter_le (Finset.range q) _).trans_eq (Finset.card_range q)

private theorem card_reducedNums_pow_le {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    ((reducedNums (p ^ t)).card : ℝ) ≤ (p : ℝ) ^ t - (p : ℝ) ^ (t - 1) := by
  have hsub : reducedNums (p ^ t) ⊆ (Finset.range (p ^ t)).filter (fun a => ¬ p ∣ a) := by
    intro a ha
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨hr, fun hd => ?_⟩
    have hpd := Nat.dvd_gcd hd (dvd_pow_self p (by omega : t ≠ 0))
    rw [hc.gcd_eq_one] at hpd; exact hp.not_dvd_one hpd
  have hcard : ((Finset.range (p ^ t)).filter (fun a => p ∣ a)).card = p ^ (t - 1) := by
    have heq : (Finset.range (p ^ t)).filter (fun a => p ∣ a) =
        (Finset.range (p ^ (t - 1))).image (fun k => p * k) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨ha, k, rfl⟩
        refine ⟨k, ?_, rfl⟩
        have hpt : p ^ t = p * p ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel ht]
        rw [hpt] at ha; exact Nat.lt_of_mul_lt_mul_left ha
      · rintro ⟨k, hk, rfl⟩
        refine ⟨?_, dvd_mul_right p k⟩
        have hpt : p ^ t = p * p ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel ht]
        rw [hpt]; exact Nat.mul_lt_mul_of_pos_left hk hp.pos
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.card_range]
  have htot : ((Finset.range (p ^ t)).filter (fun a => ¬ p ∣ a)).card = p ^ t - p ^ (t - 1) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ t)) (p := fun a => p ∣ a)
    rw [Finset.card_range, hcard] at hadd
    omega
  have hle : (reducedNums (p ^ t)).card ≤ p ^ t - p ^ (t - 1) :=
    (Finset.card_le_card hsub).trans_eq htot
  have hpow : p ^ (t - 1) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
  calc ((reducedNums (p ^ t)).card : ℝ)
      ≤ ((p ^ t - p ^ (t - 1) : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (p : ℝ) ^ t - (p : ℝ) ^ (t - 1) := by rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow]

private theorem numeratorNorm_pow_le {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ a, a.Coprime (p ^ t) → ‖sixthB (p ^ t) a‖ ≤ c) (s : ℕ) :
    numeratorNorm (p ^ t) s ≤ ((p : ℝ) ^ t - (p : ℝ) ^ (t - 1)) * c ^ s := by
  unfold numeratorNorm
  calc
    _ ≤ ∑ _a ∈ reducedNums (p ^ t), c ^ s := Finset.sum_le_sum fun a ha =>
          pow_le_pow_left₀ (norm_nonneg _) (hb a (Finset.mem_filter.mp ha).2) s
    _ = ((reducedNums (p ^ t)).card : ℝ) * c ^ s := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_reducedNums_pow_le hp ht) (pow_nonneg hc s)

private theorem numeratorNorm_raise_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (s : ℕ) :
    numeratorNorm (p ^ (r + 6)) s ≤ (p : ℝ) ^ 6 / (p : ℝ) ^ s * numeratorNorm (p ^ r) s := by
  unfold numeratorNorm
  have hpos_r : 0 < p ^ r := pow_pos hp.pos r
  have hpart : ∀ b ∈ reducedNums (p ^ r),
      ∑ a ∈ (reducedNums (p ^ (r + 6))).filter (fun a => a % p ^ r = b),
        ‖sixthB (p ^ (r + 6)) a‖ ^ s ≤ (p : ℝ) ^ 6 / (p : ℝ) ^ s * ‖sixthB (p ^ r) b‖ ^ s := by
    intro b _
    have hcard : ((reducedNums (p ^ (r + 6))).filter (fun a => a % p ^ r = b)).card ≤ p ^ 6 := by
      have hsub : (reducedNums (p ^ (r + 6))).filter (fun a => a % p ^ r = b) ⊆
          (Finset.range (p ^ 6)).image (fun k => b + p ^ r * k) := by
        intro a ha
        obtain ⟨hmem, hmod⟩ := Finset.mem_filter.mp ha
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        refine Finset.mem_image.mpr ⟨a / p ^ r, Finset.mem_range.mpr ?_, ?_⟩
        · rw [pow_add] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        · rw [← hmod, Nat.mod_add_div]
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans_eq (Finset.card_range _))
    calc
      _ ≤ ∑ _a ∈ (reducedNums (p ^ (r + 6))).filter (fun a => a % p ^ r = b),
            ((p : ℝ)⁻¹ * ‖sixthB (p ^ r) b‖) ^ s := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨hmem, hmod⟩ := Finset.mem_filter.mp ha
          have hc := (Finset.mem_filter.mp hmem).2
          rw [sixthB_raise hp hr hc, norm_mul, norm_inv, Complex.norm_natCast]
          haveI : NeZero (p ^ r) := ⟨hpos_r.ne'⟩
          rw [← hmod, sixthB_mod_eq]
      _ = (((reducedNums (p ^ (r + 6))).filter (fun a => a % p ^ r = b)).card : ℝ) *
            ((p : ℝ)⁻¹ ^ s * ‖sixthB (p ^ r) b‖ ^ s) := by simp [mul_pow]
      _ ≤ (p : ℝ) ^ 6 * ((p : ℝ)⁻¹ ^ s * ‖sixthB (p ^ r) b‖ ^ s) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = _ := by rw [inv_pow, div_eq_mul_inv]; ring
  calc
    ∑ a ∈ reducedNums (p ^ (r + 6)), ‖sixthB (p ^ (r + 6)) a‖ ^ s
        = ∑ b ∈ reducedNums (p ^ r), ∑ a ∈ (reducedNums (p ^ (r + 6))).filter (fun a => a % p ^ r = b),
            ‖sixthB (p ^ (r + 6)) a‖ ^ s := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => a % p ^ r)]
          intro a ha
          obtain ⟨_, hc⟩ := Finset.mem_filter.mp ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hpos_r), ?_⟩
          have hcr := hc.coprime_dvd_right (pow_dvd_pow p (by omega : r ≤ r + 6))
          rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcr
    _ ≤ ∑ b ∈ reducedNums (p ^ r), (p : ℝ) ^ 6 / (p : ℝ) ^ s * ‖sixthB (p ^ r) b‖ ^ s :=
          Finset.sum_le_sum hpart
    _ = _ := by rw [← Finset.mul_sum]

private theorem sum_prime_powers_le {p s : ℕ} (hp : p.Prime) (hs : 32 ≤ s) (B : ℝ) (hB : 0 ≤ B)
    (hbase : ∑ t ∈ Finset.Icc 1 6, numeratorNorm (p ^ t) s ≤ B) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, numeratorNorm (p ^ t) s ≤ (101 / 100 : ℝ) * B := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hfac : (p : ℝ) ^ 6 / (p : ℝ) ^ s ≤ 1 / 101 := by
    have hs' : (p : ℝ) ^ 32 ≤ (p : ℝ) ^ s := pow_le_pow_right₀ (by linarith) hs
    have h1 : (p : ℝ) ^ 6 / (p : ℝ) ^ s ≤ (p : ℝ) ^ 6 / (p : ℝ) ^ 32 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs'
    have h2 : (p : ℝ) ^ 6 / (p : ℝ) ^ 32 = 1 / (p : ℝ) ^ 26 := by
      rw [show (p : ℝ) ^ 32 = (p : ℝ) ^ 6 * (p : ℝ) ^ 26 by rw [← pow_add]]
      field_simp
    have h3 : (101 : ℝ) ≤ (p : ℝ) ^ 26 := by
      calc (101 : ℝ) ≤ 2 ^ 26 := by norm_num
        _ ≤ (p : ℝ) ^ 26 := pow_le_pow_left₀ (by norm_num) hpR 26
    exact h1.trans (h2.le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3))
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    have hsplit : ∑ t ∈ Finset.Icc 1 (n + 1), numeratorNorm (p ^ t) s ≤
        B + (1 / 101 : ℝ) * ∑ r ∈ Finset.Icc 1 n, numeratorNorm (p ^ r) s := by
      by_cases h6 : n + 1 ≤ 6
      · have hsub : Finset.Icc 1 (n + 1) ⊆ Finset.Icc 1 6 := Finset.Icc_subset_Icc_right h6
        have hs1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => numeratorNorm_nonneg ..)).trans hbase
        have hs2 : 0 ≤ (1 / 101 : ℝ) * ∑ r ∈ Finset.Icc 1 n, numeratorNorm (p ^ r) s :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => numeratorNorm_nonneg ..)
        linarith
      · have hle6 : 6 ≤ n + 1 := by omega
        have hu : Finset.Icc 1 (n + 1) = Finset.Icc 1 6 ∪ Finset.Icc 7 (n + 1) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdis : Disjoint (Finset.Icc 1 6) (Finset.Icc 7 (n + 1)) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hu, Finset.sum_union hdis]
        apply add_le_add hbase
        have hbij : ∑ t ∈ Finset.Icc 7 (n + 1), numeratorNorm (p ^ t) s =
            ∑ r ∈ Finset.Icc 1 (n - 5), numeratorNorm (p ^ (r + 6)) s := by
          refine Finset.sum_nbij (fun t => t - 6) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
          · intro a ha b hb hab
            have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
            have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
            dsimp only at hab; omega
          · intro r hr
            refine ⟨r + 6, ?_, by dsimp only; omega⟩
            exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
              by have := (Finset.mem_Icc.mp hr).2; omega⟩
          · intro t ht; simp only [Finset.mem_Icc] at ht; congr 2; omega
        rw [hbij]
        calc
          _ ≤ ∑ r ∈ Finset.Icc 1 (n - 5), (1 / 101 : ℝ) * numeratorNorm (p ^ r) s :=
              Finset.sum_le_sum fun r hr => by
                have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
                exact (numeratorNorm_raise_le hp hr1 s).trans
                  (mul_le_mul_of_nonneg_right hfac (numeratorNorm_nonneg ..))
          _ = (1 / 101 : ℝ) * ∑ r ∈ Finset.Icc 1 (n - 5), numeratorNorm (p ^ r) s := by rw [← Finset.mul_sum]
          _ ≤ (1 / 101 : ℝ) * ∑ r ∈ Finset.Icc 1 n, numeratorNorm (p ^ r) s :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
                  (fun _ _ _ => numeratorNorm_nonneg ..)) (by norm_num)
    linarith

private theorem special_sum_2 (s : ℕ) (hs : s = 32 ∨ s = 64) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, numeratorNorm (2 ^ t) s ≤ if s = 64 then 28 / 1000 else 5 / 10 := by
  have hs32 : 32 ≤ s := by rcases hs with rfl | rfl <;> omega
  have h1 : numeratorNorm (2 ^ 1) s = 0 := by
    unfold numeratorNorm
    refine Finset.sum_eq_zero fun a ha => ?_
    have hc := (Finset.mem_filter.mp ha).2
    rw [pow_one, sixthB_two_one hc, norm_zero, zero_pow (by omega)]
  have h2 : numeratorNorm (2 ^ 2) s ≤ 2 * (708 / 1000 : ℝ) ^ s := by
    have := numeratorNorm_pow_le (p := 2) (t := 2) (by decide) (by decide) (by norm_num)
      (fun a hc => sixthB_bound_4 hc) s
    norm_num at this ⊢; exact this
  have h3 : numeratorNorm (2 ^ 3) s ≤ 4 * (925 / 1000 : ℝ) ^ s := by
    have := numeratorNorm_pow_le (p := 2) (t := 3) (by decide) (by decide) (by norm_num)
      (fun a hc => sixthB_bound_8 hc) s
    norm_num at this ⊢; exact this
  have h46 (t : ℕ) (ht4 : 4 ≤ t) (ht6 : t ≤ 6) :
      numeratorNorm (2 ^ t) s ≤ ((2 : ℝ) ^ t - (2 : ℝ) ^ (t - 1)) * (1 / 2 : ℝ) ^ s :=
    numeratorNorm_pow_le (by decide) (by omega) (by norm_num) (fun a hc => by
      rw [sixthB_small_level (by decide) (by omega) ht6 (fun _ => ht4) (fun h => by omega) hc,
        norm_inv, Complex.norm_natCast]; norm_num) s
  have hbase : ∑ t ∈ Finset.Icc 1 6, numeratorNorm (2 ^ t) s ≤
      2 * (708 / 1000 : ℝ) ^ s + 4 * (925 / 1000 : ℝ) ^ s + 56 * (1 / 2 : ℝ) ^ s := by
    have he : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [he]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have s4 := h46 4 (by omega) (by omega)
    have s5 := h46 5 (by omega) (by omega)
    have s6 := h46 6 (by omega) (by omega)
    norm_num at s4 s5 s6 h1 h2 h3 ⊢
    linarith [h1, h2, h3, s4, s5, s6]
  have htot := sum_prime_powers_le (p := 2) (by decide) hs32 _ (by positivity) hbase n
  rcases hs with rfl | rfl <;> exact htot.trans (by norm_num)

private theorem special_sum_3 (s : ℕ) (hs : s = 32 ∨ s = 64) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, numeratorNorm (3 ^ t) s ≤ if s = 64 then 186 / 1000 else 12 / 10 := by
  have hs32 : 32 ≤ s := by rcases hs with rfl | rfl <;> omega
  have h1 : numeratorNorm (3 ^ 1) s ≤ 2 * (58 / 100 : ℝ) ^ s := by
    have := numeratorNorm_pow_le (p := 3) (t := 1) (by decide) (by decide) (by norm_num)
      (fun a hc => sixthB_three_one hc) s
    norm_num at this ⊢; exact this
  have h2 : numeratorNorm (3 ^ 2) s ≤ 6 * (947 / 1000 : ℝ) ^ s := by
    have := numeratorNorm_pow_le (p := 3) (t := 2) (by decide) (by decide) (by norm_num)
      (fun a hc => sixthB_bound_9 hc) s
    norm_num at this ⊢; exact this
  have h36 (t : ℕ) (ht3 : 3 ≤ t) (ht6 : t ≤ 6) :
      numeratorNorm (3 ^ t) s ≤ ((3 : ℝ) ^ t - (3 : ℝ) ^ (t - 1)) * (1 / 3 : ℝ) ^ s :=
    numeratorNorm_pow_le (by decide) (by omega) (by norm_num) (fun a hc => by
      rw [sixthB_small_level (by decide) (by omega) ht6 (fun h => by omega) (fun _ => ht3) hc,
        norm_inv, Complex.norm_natCast]; norm_num) s
  have hbase : ∑ t ∈ Finset.Icc 1 6, numeratorNorm (3 ^ t) s ≤
      2 * (58 / 100 : ℝ) ^ s + 6 * (947 / 1000 : ℝ) ^ s + 720 * (1 / 3 : ℝ) ^ s := by
    have he : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [he]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have s3 := h36 3 (by omega) (by omega)
    have s4 := h36 4 (by omega) (by omega)
    have s5 := h36 5 (by omega) (by omega)
    have s6 := h36 6 (by omega) (by omega)
    norm_num at s3 s4 s5 s6
    linarith [h1, h2, s3, s4, s5, s6]
  have htot := sum_prime_powers_le (p := 3) (by decide) hs32 _ (by positivity) hbase n
  rcases hs with rfl | rfl <;> exact htot.trans (by norm_num)

private theorem special_sum_7 (s : ℕ) (hs : s = 32 ∨ s = 64) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, numeratorNorm (7 ^ t) s ≤ if s = 64 then 280 / 1000 else 14 / 10 := by
  have hs32 : 32 ≤ s := by rcases hs with rfl | rfl <;> omega
  have h1 : numeratorNorm (7 ^ 1) s ≤ 6 * (953 / 1000 : ℝ) ^ s := by
    have := numeratorNorm_pow_le (p := 7) (t := 1) (by decide) (by decide) (by norm_num)
      (fun a hc => sixthB_bound_7 hc) s
    norm_num at this ⊢; exact this
  have h26 (t : ℕ) (ht2 : 2 ≤ t) (ht6 : t ≤ 6) :
      numeratorNorm (7 ^ t) s ≤ ((7 : ℝ) ^ t - (7 : ℝ) ^ (t - 1)) * (1 / 7 : ℝ) ^ s :=
    numeratorNorm_pow_le (by decide) (by omega) (by norm_num) (fun a hc => by
      rw [sixthB_small_level (by decide) ht2 ht6 (fun h => by omega) (fun h => by omega) hc,
        norm_inv, Complex.norm_natCast]; norm_num) s
  have hbase : ∑ t ∈ Finset.Icc 1 6, numeratorNorm (7 ^ t) s ≤
      6 * (953 / 1000 : ℝ) ^ s + 117642 * (1 / 7 : ℝ) ^ s := by
    have he : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [he]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have s2 := h26 2 (by omega) (by omega)
    have s3 := h26 3 (by omega) (by omega)
    have s4 := h26 4 (by omega) (by omega)
    have s5 := h26 5 (by omega) (by omega)
    have s6 := h26 6 (by omega) (by omega)
    norm_num at s2 s3 s4 s5 s6
    linarith [h1, s2, s3, s4, s5, s6]
  have htot := sum_prime_powers_le (p := 7) (by decide) hs32 _ (by positivity) hbase n
  rcases hs with rfl | rfl <;> exact htot.trans (by norm_num)

private theorem special_sum_13 (s : ℕ) (hs : s = 32 ∨ s = 64) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, numeratorNorm (13 ^ t) s ≤ if s = 64 then 11 / 1000 else 4 / 10 := by
  have hs32 : 32 ≤ s := by rcases hs with rfl | rfl <;> omega
  have h1 : numeratorNorm (13 ^ 1) s ≤ 12 * (895 / 1000 : ℝ) ^ s := by
    have := numeratorNorm_pow_le (p := 13) (t := 1) (by decide) (by decide) (by norm_num)
      (fun a hc => sixthB_bound_13 hc) s
    norm_num at this ⊢; exact this
  have h26 (t : ℕ) (ht2 : 2 ≤ t) (ht6 : t ≤ 6) :
      numeratorNorm (13 ^ t) s ≤ ((13 : ℝ) ^ t - (13 : ℝ) ^ (t - 1)) * (1 / 13 : ℝ) ^ s :=
    numeratorNorm_pow_le (by decide) (by omega) (by norm_num) (fun a hc => by
      rw [sixthB_small_level (by decide) ht2 ht6 (fun h => by omega) (fun h => by omega) hc,
        norm_inv, Complex.norm_natCast]; norm_num) s
  have hbase : ∑ t ∈ Finset.Icc 1 6, numeratorNorm (13 ^ t) s ≤
      12 * (895 / 1000 : ℝ) ^ s + 4826796 * (1 / 13 : ℝ) ^ s := by
    have he : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [he]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have s2 := h26 2 (by omega) (by omega)
    have s3 := h26 3 (by omega) (by omega)
    have s4 := h26 4 (by omega) (by omega)
    have s5 := h26 5 (by omega) (by omega)
    have s6 := h26 6 (by omega) (by omega)
    norm_num at s2 s3 s4 s5 s6
    linarith [h1, s2, s3, s4, s5, s6]
  have htot := sum_prime_powers_le (p := 13) (by decide) hs32 _ (by positivity) hbase n
  rcases hs with rfl | rfl <;> exact htot.trans (by norm_num)

private theorem factor_546 (q : ℕ) (hq : 0 < q) :
    ∃ a b c d r, q = 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * r ∧ r.Coprime 546 ∧ 0 < r := by
  have peel (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
      ∃ k m, n = p ^ k * m ∧ m.Coprime p ∧ 0 < m := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hd : p ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm : 0 < m := Nat.pos_of_mul_pos_left hn
        obtain ⟨k, r, hr, hcr, hrp⟩ := ih m (lt_mul_of_one_lt_left hm hp.one_lt) hm
        refine ⟨k + 1, r, by rw [hr, pow_succ']; ring, hcr, hrp⟩
      · exact ⟨0, n, by simp, (hp.coprime_iff_not_dvd.mpr hd).symm, hn⟩
  obtain ⟨a, m1, h1, hc2, hm1⟩ := peel 2 (by decide) q hq
  obtain ⟨b, m2, h2, hc3, hm2⟩ := peel 3 (by decide) m1 hm1
  obtain ⟨c, m3, h3, hc7, hm3⟩ := peel 7 (by decide) m2 hm2
  obtain ⟨d, r, h4, hc13, hr⟩ := peel 13 (by decide) m3 hm3
  have hdvd3 : r ∣ m2 := by rw [h3, h4]; exact dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hdvd2 : r ∣ m1 := dvd_trans hdvd3 (by rw [h2]; exact dvd_mul_left _ _)
  have hcr2 : r.Coprime 2 := hc2.coprime_dvd_left hdvd2
  have hcr3 : r.Coprime 3 := hc3.coprime_dvd_left hdvd3
  have hcr7 : r.Coprime 7 := hc7.coprime_dvd_left (by rw [h4]; exact dvd_mul_left _ _)
  have hcop : r.Coprime 546 := by
    rw [show (546 : ℕ) = 2 * 3 * 7 * 13 by norm_num]
    exact ((hcr2.mul_right hcr3).mul_right hcr7).mul_right hc13
  exact ⟨a, b, c, d, r, by rw [h1, h2, h3, h4]; ring, hcop, hr⟩

private theorem numeratorNorm_other_sum (S : Finset ℕ) (hcop : ∀ r ∈ S, r.Coprime 546)
    (hpos : ∀ r ∈ S, 0 < r) (s : ℕ) (hs : s = 32 ∨ s = 64) :
    ∑ r ∈ S, numeratorNorm r s ≤ if s = 64 then 1 + 1 / 1000 else 1 + 18 := by
  have h2 : ∀ r ∈ S.erase 1, 2 ≤ r := fun r hr => by
    obtain ⟨hn, hmem⟩ := Finset.mem_erase.mp hr; have := hpos r hmem; omega
  have htail : ∑ r ∈ S.erase 1, numeratorNorm r s ≤ if s = 64 then 1 / 1000 else 18 := by
    have hpt : ∀ r ∈ S.erase 1, numeratorNorm r s ≤
        (if s = 64 then (1 / 1000 : ℝ) else 18) * (1 / (r : ℝ) ^ 2) := by
      intro r hr
      have hr2 := h2 r hr
      have hrc := hcop r (Finset.mem_erase.mp hr).2
      have hrr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      unfold numeratorNorm
      rw [← mul_one_div]
      apply reduce_numerators (by omega) _ _ (by positivity)
      intro a ha
      obtain ⟨h1, h6⟩ := sixthB_other_envelope r a hr2 hrc (Finset.mem_filter.mp ha).2
      have hb0 := norm_nonneg (sixthB r a)
      have h3 := pow_le_pow_left₀ (mul_nonneg hrr.le (pow_nonneg hb0 _)) h6 3
      rcases hs with rfl | rfl
      · norm_num
        apply (le_div_iff₀ (sq_pos_of_pos hrr)).mpr
        have h14 := pow_le_pow_left₀ hb0 h1 14
        calc
          (r : ℝ) * ‖sixthB r a‖ ^ 32 * (r : ℝ) ^ 2 = ((r : ℝ) * ‖sixthB r a‖ ^ 6) ^ 3 * ‖sixthB r a‖ ^ 14 := by ring
          _ ≤ 12 ^ 3 * (718 / 1000 : ℝ) ^ 14 := mul_le_mul h3 h14 (by positivity) (by positivity)
          _ ≤ 18 := by norm_num
      · norm_num
        apply (le_div_iff₀ (sq_pos_of_pos hrr)).mpr
        have h46 := pow_le_pow_left₀ hb0 h1 46
        calc
          (r : ℝ) * ‖sixthB r a‖ ^ 64 * (r : ℝ) ^ 2 = ((r : ℝ) * ‖sixthB r a‖ ^ 6) ^ 3 * ‖sixthB r a‖ ^ 46 := by ring
          _ ≤ 12 ^ 3 * (718 / 1000 : ℝ) ^ 46 := mul_le_mul h3 h46 (by positivity) (by positivity)
          _ ≤ 1 / 1000 := by norm_num
    calc
      _ ≤ ∑ r ∈ S.erase 1, (if s = 64 then (1 / 1000 : ℝ) else 18) * (1 / (r : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ = (if s = 64 then (1 / 1000 : ℝ) else 18) * ∑ r ∈ S.erase 1, (1 / (r : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (if s = 64 then (1 / 1000 : ℝ) else 18) * 1 :=
          mul_le_mul_of_nonneg_left (inv_sq_finset _ h2) (by split_ifs <;> norm_num)
      _ = _ := mul_one _
  by_cases h1 : 1 ∈ S
  · rw [← Finset.add_sum_erase _ _ h1, numeratorNorm_one]
    rcases hs with rfl | rfl <;> norm_num at htail ⊢ <;> linarith
  · rw [Finset.erase_eq_of_notMem h1] at htail
    rcases hs with rfl | rfl <;> norm_num at htail ⊢ <;> linarith

private theorem sum_numeratorNorm_euler (S : Finset ℕ) (hpos : ∀ q ∈ S, 0 < q)
    (s : ℕ) (hs : s = 32 ∨ s = 64) :
    ∑ q ∈ S, numeratorNorm q s ≤
      if s = 64 then 1 + 2 / 3 else 2 ^ 9 := by
  let K := S.sup id + 1
  let I := Finset.range K
  let R := (Finset.Icc 1 K).filter (fun r => r.Coprime 546)
  let g : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun t => 2 ^ t.1 * 3 ^ t.2.1 * 7 ^ t.2.2.1 * 13 ^ t.2.2.2.1 * t.2.2.2.2
  have hsub : S ⊆ (I ×ˢ I ×ˢ I ×ˢ I ×ˢ R).image g := by
    intro q hq
    have hlt : q < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) hq)
    obtain ⟨a, b, c, d, r, rfl, hrc, hrp⟩ := factor_546 q (hpos q hq)
    have hba : a < K := (Nat.lt_two_pow_self).trans_le (calc
      2 ^ a ≤ 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * r := by
        have : 1 ≤ 3 ^ b * 7 ^ c * 13 ^ d * r :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by positivity)) hrp
        calc 2 ^ a = 2 ^ a * 1 := (mul_one _).symm
          _ ≤ 2 ^ a * (3 ^ b * 7 ^ c * 13 ^ d * r) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      _ ≤ S.sup id := Finset.le_sup (f := id) hq) |> (fun h => Nat.lt_succ_of_le h.le)
    have hbb : b < K := by
      have : b < 3 ^ b := Nat.lt_pow_self (by decide)
      have hle : 3 ^ b ≤ 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * r := by
        have : 1 ≤ 2 ^ a * 7 ^ c * 13 ^ d * r :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by positivity)) hrp
        calc 3 ^ b = 3 ^ b * 1 := (mul_one _).symm
          _ ≤ 3 ^ b * (2 ^ a * 7 ^ c * 13 ^ d * r) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      omega
    have hbc : c < K := by
      have : c < 7 ^ c := Nat.lt_pow_self (by decide)
      have hle : 7 ^ c ≤ 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * r := by
        have : 1 ≤ 2 ^ a * 3 ^ b * 13 ^ d * r :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by positivity)) hrp
        calc 7 ^ c = 7 ^ c * 1 := (mul_one _).symm
          _ ≤ 7 ^ c * (2 ^ a * 3 ^ b * 13 ^ d * r) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      omega
    have hbd : d < K := by
      have : d < 13 ^ d := Nat.lt_pow_self (by decide)
      have hle : 13 ^ d ≤ 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * r := by
        have : 1 ≤ 2 ^ a * 3 ^ b * 7 ^ c * r :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by positivity)) hrp
        calc 13 ^ d = 13 ^ d * 1 := (mul_one _).symm
          _ ≤ 13 ^ d * (2 ^ a * 3 ^ b * 7 ^ c * r) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      omega
    have hbr : r ≤ K := by
      have hle : r ≤ 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * r :=
        Nat.le_mul_of_pos_left r (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by positivity)) (by positivity))
      omega
    refine Finset.mem_image.mpr ⟨(a, b, c, d, r), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc, I, R]
    exact ⟨hba, hbb, hbc, hbd, ⟨hrp, hbr⟩, hrc⟩
  have hprod_le : ∀ a b c d r, r.Coprime 546 → 0 < r →
      numeratorNorm (2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * r) s ≤
      numeratorNorm (2 ^ a) s * numeratorNorm (3 ^ b) s * numeratorNorm (7 ^ c) s *
        numeratorNorm (13 ^ d) s * numeratorNorm r s := by
    intro a b c d r hrc hrp
    have hc23 : (2 ^ a).Coprime (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
    have hc7 : (2 ^ a * 3 ^ b).Coprime (7 ^ c) :=
      ((by decide : Nat.Coprime 2 7).pow a c).mul_left ((by decide : Nat.Coprime 3 7).pow b c)
    have hc13 : (2 ^ a * 3 ^ b * 7 ^ c).Coprime (13 ^ d) :=
      (((by decide : Nat.Coprime 2 13).pow a d).mul_left ((by decide : Nat.Coprime 3 13).pow b d)).mul_left
        ((by decide : Nat.Coprime 7 13).pow c d)
    have hcr : (2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d).Coprime r := by
      have h2r : (2 ^ a).Coprime r := (hrc.symm.coprime_dvd_left (by decide : 2 ∣ 546)).pow_left a
      have h3r : (3 ^ b).Coprime r := (hrc.symm.coprime_dvd_left (by decide : 3 ∣ 546)).pow_left b
      have h7r : (7 ^ c).Coprime r := (hrc.symm.coprime_dvd_left (by decide : 7 ∣ 546)).pow_left c
      have h13r : (13 ^ d).Coprime r := (hrc.symm.coprime_dvd_left (by decide : 13 ∣ 546)).pow_left d
      exact ((h2r.mul_left h3r).mul_left h7r).mul_left h13r
    have s1 := numeratorNorm_mul_le (by positivity) hrp hcr s
    have s2 := numeratorNorm_mul_le (by positivity) (by positivity) hc13 s
    have s3 := numeratorNorm_mul_le (by positivity) (by positivity) hc7 s
    have s4 := numeratorNorm_mul_le (by positivity) (by positivity) hc23 s
    calc
      _ ≤ numeratorNorm (2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d) s * numeratorNorm r s := s1
      _ ≤ (numeratorNorm (2 ^ a * 3 ^ b * 7 ^ c) s * numeratorNorm (13 ^ d) s) * numeratorNorm r s :=
          mul_le_mul_of_nonneg_right s2 (numeratorNorm_nonneg ..)
      _ ≤ ((numeratorNorm (2 ^ a * 3 ^ b) s * numeratorNorm (7 ^ c) s) * numeratorNorm (13 ^ d) s) * numeratorNorm r s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s3 (numeratorNorm_nonneg ..)) (numeratorNorm_nonneg ..)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s4 (numeratorNorm_nonneg ..)) (numeratorNorm_nonneg ..))
          (numeratorNorm_nonneg ..)
  have hsum_I (p : ℕ) : ∑ k ∈ I, numeratorNorm (p ^ k) s ≤
      1 + ∑ k ∈ Finset.Icc 1 K, numeratorNorm (p ^ k) s := by
    by_cases hK : K = 0
    · simp [I, hK]
    · have h0 : 0 ∈ I := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0, pow_zero, numeratorNorm_one]
      apply add_le_add le_rfl
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => numeratorNorm_nonneg ..)
      intro k hk
      obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_range.mp hlt).le⟩
  have h2_le := (hsum_I 2).trans (add_le_add le_rfl (special_sum_2 s hs K))
  have h3_le := (hsum_I 3).trans (add_le_add le_rfl (special_sum_3 s hs K))
  have h7_le := (hsum_I 7).trans (add_le_add le_rfl (special_sum_7 s hs K))
  have h13_le := (hsum_I 13).trans (add_le_add le_rfl (special_sum_13 s hs K))
  have hr_le := numeratorNorm_other_sum R
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1) s hs
  have hmain : ∑ q ∈ S, numeratorNorm q s ≤
      (∑ a ∈ I, numeratorNorm (2 ^ a) s) * (∑ b ∈ I, numeratorNorm (3 ^ b) s) *
      (∑ c ∈ I, numeratorNorm (7 ^ c) s) * (∑ d ∈ I, numeratorNorm (13 ^ d) s) *
      (∑ r ∈ R, numeratorNorm r s) := by
    calc
      _ ≤ ∑ q ∈ (I ×ˢ I ×ˢ I ×ˢ I ×ˢ R).image g, numeratorNorm q s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => numeratorNorm_nonneg ..)
      _ ≤ ∑ t ∈ I ×ˢ I ×ˢ I ×ˢ I ×ˢ R, numeratorNorm (g t) s :=
          Finset.sum_image_le_of_nonneg (fun _ _ => numeratorNorm_nonneg ..)
      _ ≤ ∑ t ∈ I ×ˢ I ×ˢ I ×ˢ I ×ˢ R,
            numeratorNorm (2 ^ t.1) s * numeratorNorm (3 ^ t.2.1) s * numeratorNorm (7 ^ t.2.2.1) s *
            numeratorNorm (13 ^ t.2.2.2.1) s * numeratorNorm t.2.2.2.2 s :=
          Finset.sum_le_sum fun t ht => by
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, R] at ht
            exact hprod_le t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ht.2.2.2.2.2 ht.2.2.2.2.1.1
      _ = _ := by
          simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  have n2 : 0 ≤ ∑ a ∈ I, numeratorNorm (2 ^ a) s := Finset.sum_nonneg fun _ _ => numeratorNorm_nonneg ..
  have n3 : 0 ≤ ∑ b ∈ I, numeratorNorm (3 ^ b) s := Finset.sum_nonneg fun _ _ => numeratorNorm_nonneg ..
  have n7 : 0 ≤ ∑ c ∈ I, numeratorNorm (7 ^ c) s := Finset.sum_nonneg fun _ _ => numeratorNorm_nonneg ..
  have n13 : 0 ≤ ∑ d ∈ I, numeratorNorm (13 ^ d) s := Finset.sum_nonneg fun _ _ => numeratorNorm_nonneg ..
  have nr : 0 ≤ ∑ r ∈ R, numeratorNorm r s := Finset.sum_nonneg fun _ _ => numeratorNorm_nonneg ..
  apply hmain.trans
  rcases hs with rfl | rfl
  · norm_num at h2_le h3_le h7_le h13_le hr_le
    have m1 := mul_le_mul h2_le h3_le n3 (by norm_num)
    have m2 := mul_le_mul m1 h7_le n7 (by norm_num)
    have m3 := mul_le_mul m2 h13_le n13 (by norm_num)
    have m4 := mul_le_mul m3 hr_le nr (by norm_num)
    exact m4.trans (by norm_num)
  · norm_num at h2_le h3_le h7_le h13_le hr_le
    have m1 := mul_le_mul h2_le h3_le n3 (by norm_num)
    have m2 := mul_le_mul m1 h7_le n7 (by norm_num)
    have m3 := mul_le_mul m2 h13_le n13 (by norm_num)
    have m4 := mul_le_mul m3 hr_le nr (by norm_num)
    exact m4.trans (by norm_num)

theorem series_total_32 (S : Finset ℕ) (hs : ∀ q ∈ S, 0 < q) :
    ∑ q ∈ S, numeratorNorm q 32 ≤ 2 ^ 9 := by
  have h := sum_numeratorNorm_euler S hs 32 (Or.inl rfl)
  norm_num at h ⊢; exact h

theorem series_error_64 (S : Finset ℕ) (hs : ∀ q ∈ S, 2 ≤ q) :
    ∑ q ∈ S, numeratorNorm q 64 ≤ 2 / 3 := by
  have h1 : (1 : ℕ) ∉ S := fun h => by have := hs 1 h; omega
  have htot := sum_numeratorNorm_euler (insert 1 S)
    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | h; omega; have := hs q h; omega)
    64 (Or.inr rfl)
  rw [Finset.sum_insert h1, numeratorNorm_one] at htot
  simp only [↓reduceIte] at htot
  linarith

theorem truncated_series_near_one (S : Finset ℕ) (h1 : 1 ∈ S) (hs : ∀ q ∈ S, 0 < q)
    (phase : ℕ → ℕ → ℂ) (hp : ∀ q a, ‖phase q a‖ ≤ 1) (hp1 : phase 1 0 = 1) :
    ‖(∑ q ∈ S, ∑ a ∈ reducedNums q, sixthB q a ^ 64 * phase q a) - 1‖ ≤ 2 / 3 := by
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [show reducedNums 1 = {0} by decide, Finset.sum_singleton, sixthB_one, one_pow, hp1,
    mul_one, add_sub_cancel_left]
  calc
    _ ≤ ∑ q ∈ S.erase 1, ‖∑ a ∈ reducedNums q, sixthB q a ^ 64 * phase q a‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S.erase 1, numeratorNorm q 64 := Finset.sum_le_sum fun q _ => by
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hp q a)
    _ ≤ _ := series_error_64 _ (fun q hq => by
      obtain ⟨hn, hq⟩ := Finset.mem_erase.mp hq; have := hs q hq; omega)

end A252486Research
end EnvelopeAndSeries

/-!
# OEIS A252486 — Pillar C: Circle Method Port Template (DRAFT — needs tactic/constant verification)
Source: proofs/oeis-a252487.lean (merged on main; Credit: @JohannesDav)
Source: statements/oeis-a252486.lean (Credit: @Rickxscz)

Verified Pass 3 Parameters (0 failures for all e >= 7730, up to e = 10^6):
- Split: 64 = 32 broad + 2 * 16 diminishing (`Fin 32 ⊕ (Fin 16 × Fin 2)`)
- Widths: `widthExp e 0 = e - 5`, `widthExp e (i+1) = 5 * widthExp e i / 6 - 3`, `w_15 >= 482`
- Threshold: `e = P.log2 >= 7730` (overlaps `PillarA_Tight.lean` `W_63 >= 2^38700`, `n <= 2^7739`!)
- Minor arc: `H = 2^(7*e/8)`, `A = 2^(e/1000+10)`, `B = 2^(13*e/32)`, `t = 2^(13*e/32 - 48)`
- Major core: `Q = 2^105`, `T = 2^45`, `‖B - 1‖ <= 2/3` (`‖B‖ >= 1/3`)
- Outer error: `<= 2^(-68)` (note: `noise_bound` needs `H^8 <= P^7`, giving `4*51^32/P`!)
- Core error: `<= 2^(-65)`, `core_mass_norm > 2^(-43)`, `major_norm_lower > 2^(-45)`
- Minor integral: `<= 2^(-100)` (`minor_slack = +236 bits` at `e = 7730`)
-/

section

open MeasureTheory Set Finset
open scoped Interval BigOperators

namespace A252486Research

/-- Abel's inequality for bounded discrepancy and local variation. -/
theorem abel_discrepancy (n : ℕ) (g w : ℕ → ℂ) (D : ℝ)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hD : ∀ k ≤ n, ‖∑ j ∈ range k, w j‖ ≤ D)
    (hd : ∀ k < n-1, ‖g (k+1)-g k‖ ≤ B k) :
    ‖∑ i ∈ range n, g i*w i‖ ≤ D*(‖g (n-1)‖ + ∑ k ∈ range n, B k) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD n le_rfl)
  have hab := sum_range_by_parts g w n
  simp only [smul_eq_mul] at hab
  rw [hab]
  calc
    _ ≤ ‖g (n-1)*(∑ i ∈ range n, w i)‖ +
        ‖∑ i ∈ range (n-1), (g (i+1)-g i)*(∑ j ∈ range (i+1), w j)‖ := norm_sub_le _ _
    _ ≤ ‖g (n-1)‖*D + ∑ i ∈ range (n-1), B i*D := by
      apply add_le_add
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD n le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul]
        exact mul_le_mul (hd i hi') (hD _ (by omega)) (norm_nonneg _) (hB i)
    _ ≤ ‖g (n-1)‖*D + ∑ i ∈ range n, B i*D := by
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.sub_le          n 1)) (fun i _ _ => mul_nonneg (hB i) hD0))
    _ = _ := by rw [← sum_mul]; ring

/-- Quadrature for a weighted exponential sum. B i bounds variation on the ith
unit subinterval. D bounds the discrepancy of the weights from the mean c
on every initial segment. -/
theorem interval_discrepancy (n : ℕ) (a : ℝ) (f : ℝ → ℂ) (w : ℕ → ℂ)
    (c : ℂ) (D : ℝ) (B : ℕ → ℝ)
    (hB : ∀ i, 0 ≤ B i)
    (hD : ∀ k ≤ n, ‖∑ j ∈ range k, (w j - c)‖ ≤ D)
    (hf : Continuous f)
    (hv : ∀ i < n, ∀ x ∈ Icc (a+i) (a+i+1), ‖f (a+i)-f x‖ ≤ B i) :
    ‖(∑ i ∈ range n, f (a+i)*w i) - c*(∫ x in a..a+n, f x)‖ ≤
      D*‖f (a+(n-1 : ℕ))‖ + (D+‖c‖)*(∑ i ∈ range n, B i) := by
  have disc := abel_discrepancy n (fun i => f (a+i)) (fun j => w j-c) D B hB hD (by
    intro k hk
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← add_assoc, norm_sub_rev]
    exact hv k (by omega) _ ⟨by linarith, le_rfl⟩)
  have quad : ‖(∑ i ∈ range n, f (a+i))-(∫ x in a..a+n, f x)‖ ≤ ∑ i ∈ range n, B i := by
    have combine := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := fun i : ℕ => a+i) (n:=n) (fun k _ => hf.intervalIntegrable (a+k) (a+(k+1:ℕ)))
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ, ← add_assoc] at combine
    rw [← combine, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    have iz : f (a+i) = ∫ _ in (a+(i:ℝ))..(a+i+1), f (a+i) := by
      simp [intervalIntegral.integral_const]
    rw [iz, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => f (a+i)-f x) (a:=a+i) (b:=a+i+1) (C:=B i) (by
        intro x hx
        rw [uIoc_of_le (by linarith)] at hx
        exact hv i (mem_range.mp hi) x ⟨hx.1.le, hx.2⟩)
    simpa using h
  have hid : (∑ i ∈ range n, f (a+i)*w i)-c*(∫ x in a..a+n, f x) =
      (∑ i ∈ range n, f (a+i)*(w i-c)) +
        c*((∑ i ∈ range n, f (a+i))-(∫ x in a..a+n, f x)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [hid]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ D*(‖f (a+(n-1:ℕ))‖+∑ i ∈ range n, B i) + ‖c‖*(∑ i ∈ range n, B i) := by
      rw [norm_mul]; exact add_le_add disc (mul_le_mul_of_nonneg_left quad (norm_nonneg _))
    _ = _ := by ring


theorem periodic_prefix_bound (q : ℕ) (hq : 0 < q)
    (w : ℕ → ℂ) (hw : Function.Periodic                 w q) (c : ℂ)
    (hc : ∑ i ∈ range q, (w i-c) = 0)
    (h1 : ∀ i, ‖w i‖ ≤ 1) (hc1 : ‖c‖ ≤ 1) (k : ℕ) :
    ‖∑ i ∈ range k, (w i-c)‖ ≤ 2*q := by
  let G (j : ℕ) : ℂ := ∑ i ∈ range j, (w i-c)
  have hp : Function.Periodic                 G q := by
    intro j
    dsimp [G]
    rw [Nat.add_comm            j q, sum_range_add, hc, zero_add]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm            q i, hw i]
  change ‖G k‖ ≤ _
  rw [← hp.map_mod_nat k]
  calc
    _ ≤ ∑ i ∈ range (k%q), ‖w i-c‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (k%q), (2:ℝ) := by
      apply sum_le_sum; intro i _
      exact (norm_sub_le _ _).trans (by linarith [h1 i])
    _ ≤ 2*(q:ℝ) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hh : ((k%q : ℕ):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt          k hq).le
      linarith

private theorem unit_chord (u v : ℝ) :
    ‖Complex.exp           (Complex.I*u)-Complex.exp           (Complex.I*v)‖ ≤ |u-v| := by
  have h : Complex.exp           (Complex.I*u)-Complex.exp           (Complex.I*v) =
      Complex.exp           (Complex.I*v)*(Complex.exp           (Complex.I*(u-v:ℝ))-1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le                                    

/-- Complete-sum approximation for a sixth-power phase on an arbitrary interval
with nonnegative endpoints, written with the angular frequency θ in radians. -/
theorem sixth_periodic_approx (q n : ℕ) (hq : 0<q) (a θ : ℝ) (ha : 0 ≤ a)
    (w : ℕ → ℂ) (hw : Function.Periodic                 w q) (c : ℂ)
    (hc : ∑ i ∈ range q, (w i-c) = 0)
    (h1 : ∀ i, ‖w i‖ ≤ 1) (hc1 : ‖c‖ ≤ 1) :
    ‖(∑ i ∈ range n, Complex.exp           (Complex.I*(θ*(a+i)^6 : ℝ))*w i) -
      c*(∫ x in a..a+n, Complex.exp           (Complex.I*(θ*x^6 : ℝ)))‖ ≤
      2*q + (2*q+1)*|θ| *((a+n)^6-a^6) := by
  let B (i:ℕ) : ℝ := |θ| *((a+i+1)^6-(a+i)^6)
  have hB (i : ℕ) : 0 ≤ B i := by
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity : 0 ≤ a+i) (by linarith : a+i ≤ a+i+1) 6))
  have hvar (i:ℕ) (_hi : i<n) (x : ℝ) (hx : x ∈ Icc (a+i) (a+i+1)) :
      ‖Complex.exp           (Complex.I*(θ*(a+i)^6 : ℝ)) -
       Complex.exp           (Complex.I*(θ*x^6 : ℝ))‖ ≤ B i := by
    apply (unit_chord _ _).trans
    have h0 : 0 ≤ a+i := by positivity
    have hpow : (a+i)^6 ≤ x^6 := by gcongr; exact hx.1
    have hx0 : 0 ≤ x := h0.trans hx.1
    have hu : x^6 ≤ (a+i+1)^6 := by gcongr; exact hx.2
    rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr hpow)]
    dsimp [B]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); linarith
  have hs (k : ℕ) : ∑ i ∈ range k, B i = |θ| *((a+k)^6-a^6) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; dsimp [B]; push_cast; ring
  have hh := interval_discrepancy n a (fun x => Complex.exp           (Complex.I*(θ*x^6 : ℝ)))
    w c (2*q) B hB (fun k _ => periodic_prefix_bound q hq w hw c hc h1 hc1 k)
    (by fun_prop) hvar
  rw [Complex.norm_exp_I_mul_ofReal, mul_one, hs] at hh
  apply hh.trans
  have hn : 0 ≤ |θ| *((a+n)^6-a^6) := by rw [← hs]; exact sum_nonneg fun i _ => hB i
  calc
    _ ≤ 2*q + (2*q+1)*(|θ| *((a+n)^6-a^6)) := by gcongr
    _ = _ := by ring



/-- The complete normalized sum of a periodic weight. -/
noncomputable def cycleMean (q : ℕ) (v : ℕ → ℂ) : ℂ :=
  (∑ i ∈ range q, v i) / q

theorem shifted_cycle_sum (q a : ℕ) (v : ℕ → ℂ) (hv : Function.Periodic                 v q) :
    ∑ i ∈ range q, v (a+i) = ∑ i ∈ range q, v i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have same := sum_range_succ' (fun j => v (a+j)) q
    rw [sum_range_succ, hv a] at same
    have align (i : ℕ) : a+(i+1)=a+1+i := by omega
    calc
      ∑ i ∈ range q, v (a+1+i) = ∑ i ∈ range q, v (a+(i+1)) :=
        sum_congr rfl fun i _ => congrArg v (align i).symm
      _ = ∑ i ∈ range q, v (a+i) := by
        apply add_right_cancel (b := v a)
        simpa only [Nat.add_zero] using same.symm
      _ = _ := ih

/-- The right-hand complete sum has no dependence on the starting point of the interval. -/
theorem complete_weight_approx (q a n : ℕ) (hq : 0<q) (θ : ℝ)
    (v : ℕ → ℂ) (hv : Function.Periodic                 v q) (h1 : ∀ i, ‖v i‖ ≤ 1) :
    ‖(∑ i ∈ range n, Complex.exp           (Complex.I*(θ*((a:ℝ)+i)^6 : ℝ))*v (a+i)) -
      cycleMean q v*(∫ x in (a:ℝ)..a+n, Complex.exp           (Complex.I*(θ*x^6 : ℝ)))‖ ≤
      2*q + (2*q+1)*|θ| *(((a:ℝ)+n)^6-(a:ℝ)^6) := by
  apply sixth_periodic_approx q n hq (a:ℝ) θ (by positivity) (fun i => v (a+i)) _ (cycleMean q v)
  · simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, shifted_cycle_sum q a v hv,
      cycleMean]
    have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp <;> simp
  · exact fun i => h1 _
  · rw [cycleMean, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mpr
    calc
      _ ≤ ∑ i ∈ range q, ‖v i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range q, 1 := sum_le_sum fun i _ => h1 i
      _ = _ := by simp
  · intro i
    exact (congrArg v (by omega : a+(i+q)=(a+i)+q)).trans (hv _)



/-- Seventh-power phase with frequency in cycles per unit. -/
noncomputable def phase6 (α x : ℝ) : ℂ := Complex.exp           (Complex.I*(2*Real.pi*α*x^6 : ℝ))

theorem rational_period (r : ℤ) (q : ℕ) (hq : 0<q) :
    Function.Periodic                 (fun i : ℕ => phase6 (r/q) i) q := by
  intro i
  let d : ℕ := 6*i^5+15*i^4*q+20*i^3*q^2+15*i^2*q^3+6*i*q^4+q^5
  have hz : ((i:ℝ)+q)^6 = (i:ℝ)^6+q*d := by dsimp [d]; push_cast; ring
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  dsimp only [phase6]
  rw [Nat.cast_add, hz]
  have he : Complex.I*((2*Real.pi*((r:ℝ)/q)*((i:ℝ)^6+q*d):ℝ):ℂ) =
      Complex.I*((2*Real.pi*((r:ℝ)/q)*(i:ℝ)^6:ℝ):ℂ) +
        ((r*(d:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast; field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

noncomputable def completeSixth (q : ℕ) (r : ℤ) : ℂ :=
  cycleMean q fun i => phase6 ((r:ℝ)/q) i

/-- Explicit major arc approximation for an actual shifted Weyl sum, in cycles. -/
theorem weyl_approx (q a n : ℕ) (r : ℤ) (β : ℝ) (hq : 0<q) :
    ‖(∑ i ∈ range n, phase6 (r/q+β) (a+i)) -
      completeSixth q r * (∫ x in (a:ℝ)..a+n, phase6 β x)‖ ≤
      2*q+(2*q+1)*|2*Real.pi*β| *(((a:ℝ)+n)^6-(a:ℝ)^6) := by
  have h := complete_weight_approx q a n hq (2*Real.pi*β)
    (fun i => phase6 (r/q) i) (rational_period r q hq)
    (fun i => (Complex.norm_exp_I_mul_ofReal                             _).le)
  convert h using 3
  apply sum_congr rfl
  intro i _
  dsimp [phase6]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring
  rfl


end A252486Research

end

section

open MeasureTheory Set
open scoped Interval

namespace A252486Research

noncomputable def sixthPhase (θ x : ℝ) : ℂ := Complex.exp           (Complex.I*(θ*x^6 : ℝ))

private theorem phase_deriv (θ x : ℝ) : HasDerivAt (sixthPhase θ)
    ((Complex.I*(6*θ:ℝ))*(x:ℂ)^5 * sixthPhase θ x) x := by
  have hf := (((hasDerivAt_pow 6 x).const_mul θ).ofReal_comp.const_mul Complex.I).cexp
  apply hf.congr_deriv
  dsimp [sixthPhase]; push_cast; ring

private theorem weight_deriv (x : ℝ) (hx : 0<x) :
    HasDerivAt (fun y : ℝ => 1/y^5) (-5/x^6) x := by
  have h := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_pow 5 x) (by positivity)
  apply h.congr_deriv
  norm_num; field_simp <;> ring

theorem sixth_tail (θ h : ℝ) (hp : 0<h) (h1 : h≤1) :
    (6*|θ|) * ‖∫ x in h..1, sixthPhase θ x‖ ≤ 2/h^5 := by
  let F := sixthPhase θ
  let C : ℂ := Complex.I*(6*θ:ℝ)
  let U (x : ℝ) : ℝ := 1/x^5
  let V (x : ℝ) : ℝ := -5/x^6
  have hpos (x : ℝ) (hx : x ∈ [[h,1]]) : 0<x := by
    rw [uIcc_of_le h1] at hx
    exact hp.trans_le hx.1
  have wder (x : ℝ) (hx : x ∈ [[h,1]]) : HasDerivAt U (V x) x :=
    weight_deriv x (hpos x hx)
  have vi : ContinuousOn V [[h,1]] := by
    apply continuousOn_const.div (continuous_id.pow 6).continuousOn
    intro x hx; exact pow_ne_zero _ (hpos x hx).ne'
  have fnorm (x : ℝ) : ‖F x‖=1 := Complex.norm_exp_I_mul_ofReal                             _
  have fi : Continuous F := by change Continuous (fun x : ℝ => Complex.exp           (Complex.I*(θ*x^6:ℝ))); fun_prop
  have di : Continuous (fun x : ℝ => C*(x:ℂ)^5*F x) := by fun_prop
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => (wder x hx).ofReal_comp) (fun x _ => phase_deriv θ x)
    (Complex.continuous_ofReal.comp_continuousOn                         vi).intervalIntegrable
    (di.intervalIntegrable h 1)
  have lhs : C*(∫ x in h..1, F x) =
      ∫ x in h..1, (U x:ℂ)*(C*(x:ℂ)^5*F x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hn : (x:ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    dsimp only
    simp [U]; field_simp <;> ring
  have err : ‖∫ x in h..1, (V x:ℂ)*F x‖ ≤ U h-U 1 := by
    apply (intervalIntegral.norm_integral_le_integral_norm h1).trans
    have hv : ∫ x in h..1, ‖(V x:ℂ)*F x‖ = ∫ x in h..1, -(V x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fnorm, mul_one]
      apply abs_of_nonpos
      dsimp [V]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (hpos x hx).le _)
    rw [hv, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt wder
      vi.intervalIntegrable]; linarith
  have hu (x : ℝ) (hx : 0 < x) : ‖(U x:ℂ)*F x‖ = U x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fnorm, mul_one]
    dsimp [U]; rw [abs_of_nonneg (by positivity)]
  have hv : ‖C * ∫ x in h..1, F x‖ ≤ U 1+U h+(U h-U 1) := by
    change (∫ (x : ℝ) in h..1, ↑(U x) * (C * ↑x ^ 5 * F x)) = _ at ip
    rw [lhs, ip]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (by rw [hu 1 one_pos, hu h hp])) err)
  have cn : ‖C‖=6*|θ| := by simp [C,abs_mul]
  rw [norm_mul, cn] at hv
  dsimp [U] at hv
  change 6*|θ| * ‖∫ x in h..1, F x‖ ≤ _
  linarith [show 2/h^5=1/h^5+1/h^5 by ring]



theorem sixth_integral_split (θ h : ℝ) (hp : 0<h) (h1 : h≤1) (scale : 1 ≤ |θ| *h^6) :
    ‖∫ x in (0:ℝ)..1, sixthPhase θ x‖ ≤ 2*h := by
  have fi : Continuous (sixthPhase θ) := by
    change Continuous (fun x : ℝ => Complex.exp           (Complex.I*(θ*x^6:ℝ))); fun_prop
  have head : ‖∫ x in (0:ℝ)..h, sixthPhase θ x‖ ≤ h := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=h) (C:=1) (f:=sixthPhase θ)
      (fun x _ => (Complex.norm_exp_I_mul_ofReal                             (θ*x^6)).le)
    simpa [abs_of_pos hp] using H
  have ht := sixth_tail θ h hp h1
  have tpos : 0 < |θ| := by
    rcases (abs_nonneg θ).eq_or_lt with hz | hz
    · rw [← hz, zero_mul] at scale; linarith
    · exact hz
  have tail : ‖∫ x in h..1, sixthPhase θ x‖ ≤ h := by
    apply le_of_mul_le_mul_left (a := 6*|θ|) _ (by positivity)
    apply ht.trans
    apply (div_le_iff₀ (by positivity : 0<h^5)).mpr
    nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (fi.intervalIntegrable (0:ℝ) h)
    (fi.intervalIntegrable h 1)]
  exact (norm_add_le _ _).trans (by linarith)

theorem sixth_integral_decay (t : ℝ) (ht : 1 ≤ |t|) :
    ‖∫ x in (0:ℝ)..1, sixthPhase (2*Real.pi*t) x‖ ≤ 2*|t| ^ (-(6:ℝ)⁻¹) := by
  have ht0 : 0 < |t| := by linarith
  apply sixth_integral_split
  · positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos                                    ht (by norm_num)
  · have he : (|t| ^ (-(6:ℝ)⁻¹)) ^ 6 = |t|⁻¹ := by
      rw [← Real.rpow_mul_natCast                     ht0.le]
      norm_num [Real.rpow_neg             ht0.le]
    rw [he, abs_mul, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one, abs_of_pos (by positivity)]
    linarith [Real.pi_gt_three]



noncomputable def broadIntegral (t : ℝ) : ℂ := ∫ x in (0:ℝ)..1, sixthPhase (2*Real.pi*t) x

theorem broad_continuous : Continuous broadIntegral := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ × ℝ => Complex.exp           (Complex.I*(2*Real.pi*p.1*p.2^6:ℝ)))
  fun_prop

/-- Both tails, integrated over the positive frequency variable after reflection. -/
theorem broad_tail_moment_int (T : ℝ) (hT : 1 ≤ T) :
    IntegrableOn (fun u => ‖broadIntegral u‖^32 + ‖broadIntegral (-u)‖^32) (Ioi T) ∧
    ∫ u in Ioi T, (‖broadIntegral u‖^32 + ‖broadIntegral (-u)‖^32) ≤
      (2:ℝ)^32 * T^(-(13:ℝ)/3) := by
  have tp : 0 < T := by linarith
  let g (x : ℝ) := 2*(2:ℝ)^32*x^(-(16:ℝ)/3)
  let f (x : ℝ) := ‖broadIntegral x‖^32+‖broadIntegral (-x)‖^32
  have bound (x:ℝ) (hx : x ∈ Ioi T) : f x ≤ g x := by
    have h : 1 ≤ x := hT.trans (le_of_lt hx)
    have hpos : 0 ≤ x := by linarith
    have plus := sixth_integral_decay x (by rwa [abs_of_nonneg hpos])
    have minus := sixth_integral_decay (-x) (by rwa [abs_neg, abs_of_nonneg hpos])
    rw [abs_of_nonneg hpos] at plus
    rw [abs_neg, abs_of_nonneg hpos] at minus
    change ‖broadIntegral x‖ ≤ _ at plus
    change ‖broadIntegral (-x)‖ ≤ _ at minus
    have z : (2*x^(-(6:ℝ)⁻¹))^32 = (2:ℝ)^32*x^(-(16:ℝ)/3) := by
      rw [mul_pow, ← Real.rpow_mul_natCast                     hpos]; norm_num
    dsimp [f,g]
    have hp := pow_le_pow_left₀ (norm_nonneg _) plus 32
    have hm := pow_le_pow_left₀ (norm_nonneg _) minus 32
    rw [z] at hp hm; linarith
  have hg : IntegrableOn g (Ioi T) := (integrableOn_Ioi_rpow_of_lt
      (by norm_num : -(16:ℝ)/3 < -1) tp).const_mul _
  have fc : Continuous f := broad_continuous.norm.pow 32 |>.add
    ((broad_continuous.comp continuous_neg).norm.pow 32)
  have hf : IntegrableOn f (Ioi T) := hg.mono' fc.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f x by dsimp [f]; positivity)]
    exact bound x hx)
  refine ⟨hf,?_⟩
  change (∫ x in Ioi T, f x) ≤ _
  apply (setIntegral_mono_on hf hg measurableSet_Ioi bound).trans
  dsimp [g]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) tp]
  have ex : -(16:ℝ)/3+1 = -(13:ℝ)/3 := by norm_num
  rw [ex]
  have pos := Real.rpow_nonneg                tp.le (-(13:ℝ)/3)
  linarith

theorem broad_tail_moment (T : ℝ) (hT : 1 ≤ T) :
    ∫ u in Ioi T, (‖broadIntegral u‖^32 + ‖broadIntegral (-u)‖^32) ≤
        (2:ℝ)^32 * T^(-(13:ℝ)/3) := (broad_tail_moment_int T hT).2


end A252486Research

end

section

open MeasureTheory Finset AddCircle

namespace A252486Research

private theorem phase6_eq_fourier (α : ℝ) (x : ℕ) :
    phase6 α x = fourier ((x:ℤ)^6) (α : AddCircle (1:ℝ)) := by
  rw [fourier_coe_apply]
  dsimp [phase6]; congr 1; push_cast; ring

theorem completeSixth_norm (q : ℕ) (r : ℤ) (hq : 0<q) :
    ‖completeSixth q r‖ ≤ 1 := by
  rw [completeSixth, cycleMean, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mpr
  calc
    _ ≤ ∑ i ∈ range q, ‖phase6 (r/q) i‖ := norm_sum_le _ _
    _ = _ := by simp only [show ∀ i : ℕ, ‖phase6 (r/q) i‖ = 1 from fun _ =>
                             Complex.norm_exp_I_mul_ofReal                             _, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]

private theorem scaled_integral (P t : ℝ) (hP : 0<P) :
    ∫ x in (0:ℝ)..P, phase6 (t/P^6) x = (P:ℂ)*broadIntegral t := by
  have hc := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (phase6 (t/P^6)) P
  simp only [mul_zero, mul_one] at hc
  rw [← hc, Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [phase6,broadIntegral,sixthPhase]
  congr 1; push_cast
  have hp' : (P:ℂ)≠0 := by exact_mod_cast hP.ne'
  field_simp

/-- Unit-scale estimate for the 32 broad Weyl sums in the major arc integral. -/
theorem broad_weyl_approx (P q : ℕ) (r : ℤ) (t : ℝ) (hq : 0<q) (hp : 0<P) :
    ‖(∑ x ∈ Ico 1 P, fourier ((x:ℤ)^6) (((r:ℝ)/q+t/(P:ℝ)^6 : ℝ) : AddCircle (1:ℝ))) /
        (P:ℂ) - completeSixth q r * broadIntegral t‖ ≤
      (1+2*q+(2*q+1)*(2*Real.pi)*|t|)/(P:ℝ) := by
  let α : ℝ := r/q+t/(P:ℝ)^6
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  have hc : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := weyl_approx q 0 P r (t/(P:ℝ)^6) hq
  simp only [Nat.cast_zero, zero_add, zero_pow (by decide : 6 ≠ 0), sub_zero] at h
  rw [scaled_integral (P:ℝ) t hp'] at h
  have normerr : |2*Real.pi*(t/(P:ℝ)^6)| *(P:ℝ)^6 = (2*Real.pi)*|t| := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0<2*Real.pi),
        abs_of_pos (by positivity : 0<(P:ℝ)^6)]
    field_simp
  rw [mul_assoc (2*(q:ℝ)+1), normerr] at h
  simp_rw [← phase6_eq_fourier]
  change ‖(∑ x ∈ Ico 1 P, phase6 α x)/(P:ℂ) - _‖ ≤ _
  have ho : phase6 α 0 = 1 := by simp [phase6]
  rw [Finset.sum_Ico_eq_sub                     _ hp, sum_range_one, Nat.cast_zero, ho]
  let U := ∑ x ∈ range P, phase6 α x
  let V := completeSixth q r * broadIntegral t
  change ‖(U-1)/(P:ℂ)-V‖ ≤ _
  have id : (U-1)/(P:ℂ)-V = (U-(completeSixth q r*((P:ℂ)*broadIntegral t))-1)/(P:ℂ) := by
    dsimp [V]; field_simp; ring
  rw [id, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hp'.le
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  have h' : ‖U-completeSixth q r*((P:ℂ)*broadIntegral t)‖ ≤
      2*q + (2*q+1)*(2*Real.pi)*|t| := by simpa only [U, α, mul_assoc, Complex.ofReal_natCast] using h
  linarith



theorem completeSixth_eq (q r : ℕ) : completeSixth q (r:ℤ) = sixthB q r := by
  unfold completeSixth cycleMean sixthB
  rw [div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp [phase6]
  congr 1; push_cast; ring

noncomputable def smallIntegral (P X : ℕ) (t : ℝ) : ℂ :=
  (∫ x in (X:ℝ)..2*X, phase6 (t/(P:ℝ)^6) x) / (X:ℂ)

theorem small_weyl_approx (P X q : ℕ) (r : ℤ) (t : ℝ) (hq : 0<q) (hx : 0<X) (hXP : 2*X≤P) :
    ‖(∑ x ∈ Ico X (2*X), fourier ((x:ℤ)^6) (((r:ℝ)/q+t/(P:ℝ)^6 : ℝ) : AddCircle (1:ℝ))) /
        (X:ℂ) - completeSixth q r * smallIntegral P X t‖ ≤
      (2*q+(2*q+1)*(2*Real.pi)*|t|)/(X:ℝ) := by
  let α : ℝ := r/q+t/(P:ℝ)^6
  have hp' : 0 < (P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hX : 2*(X:ℝ) ≤ P := by exact_mod_cast hXP
  have h := weyl_approx q X X r (t/(P:ℝ)^6) hq
  rw [← two_mul (X:ℝ)] at h
  have normerr : |2*Real.pi*(t/(P:ℝ)^6)| *((2*(X:ℝ))^6-(X:ℝ)^6) ≤ (2*Real.pi)*|t| := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0<2*Real.pi),
        abs_of_pos (by positivity : 0<(P:ℝ)^6)]
    have hpow := pow_le_pow_left₀ (by positivity : 0≤2*(X:ℝ)) hX 6
    calc
      _ ≤ (2*Real.pi*(|t| /(P:ℝ)^6))*(P:ℝ)^6 := by gcongr; linarith [show 0 ≤ (X:ℝ)^6 by positivity]
      _ = _ := by field_simp
  simp_rw [← phase6_eq_fourier]
  rw [Finset.sum_Ico_eq_sum_range, smallIntegral, ← mul_div_assoc, ← sub_div, norm_div,
      Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hx'.le
  have hw : 2*X-X=X := by omega
  rw [hw]
  simp only [Nat.cast_add]
  apply h.trans
  rw [mul_assoc (2*(q:ℝ)+1), mul_assoc (2*(q:ℝ)+1)]
  gcongr


end A252486Research

section

namespace A252486Research
open OMA.S_oeis_a252486

theorem at_two : a 2 = 64 := by
  have hne : {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧ ∑ i, (f i)^6 = 2^6}.Nonempty :=
    ⟨64, fun _ => 1, by simp, by simp⟩
  obtain ⟨f,hf,hs⟩ := Nat.sInf_mem hne
  have h : ∀ i, f i = 1 := fun i => by have := hf i; omega
  simpa [h, a] using hs

theorem bound_from_list {n : ℕ} (l : List ℕ) (hl : l.length ≤ 64)
    (hb : ∀ b ∈ l, 0 < b ∧ b < n) (hs : (l.map (· ^ 6)).sum = n^6) :
    a n ≤ a 2 := by
  rw [at_two]
  apply le_trans (Nat.sInf_le           (m:=l.length) (s:={k : ℕ | ∃ f : Fin k → ℕ,
    (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i)^6 = n^6}) ?_) hl
  refine ⟨l.get, fun i => hb _ (l.get_mem i), ?_⟩
  change (∑ i, ((· ^ 6) ∘ l.get) i) = n^6
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  exact hs

theorem catalogue_from_remainder {n : ℕ} (hn : 2 ≤ n) (h : WithPowers 63 (n^6-1)) :
    a n ≤ a 2 := by
  obtain ⟨l,hl,hb,hs⟩ := h
  have hn7 : 0 < n^6 := pow_pos (by omega) _
  apply bound_from_list (1::l)
  · simpa using Nat.succ_le_succ hl
  · intro b hmem
    rcases List.mem_cons.mp             hmem with rfl | hm
    · omega
    · refine ⟨hb b hm, ?_⟩
      have hp : b^6 ≤ (l.map (· ^ 6)).sum := List.le_sum_of_mem                  (List.mem_map.mpr            ⟨b,hm,rfl⟩)
      by_contra! bad
      have := Nat.pow_le_pow_left                   bad 6
      omega
  · simp [hs]; omega

end A252486Research

namespace A252486Research
open OMA.S_oeis_a252486

theorem catalogue_finite_range (n : ℕ) (hn : 2 ≤ n) (hbound : n ≤ 2^7730) :
    a n ≤ a 2 := by
  by_cases hsmall : n ≤ 20
  · exact catalogue_from_remainder hn (small_powers n hn hsmall)
  have hcov : WithPowers 63 (n^6 - (n-1)^6) := by
    by_cases hmid : n ≤ 27
    · exact mid_powers n (by omega) hmid
    have hbase : Covered WithPowers 17 71059581 10000000 :=
      fun m hm hm' => finite_seed m hm (by omega)
    have hlarge := ascend_certificate_tight WithPowers (fun _ _ h => more_slots h)
      (fun _ _ _ hb h => by simpa only [Nat.add_comm] using append_power h hb) 71059581 hbase
    have hd : n^6 - (n-1)^6 ≤ 2^38690 := by
      have step : n^6 ≤ (n-1)^6 + 6 * n^5 := by
        have heq : n = (n-1) + 1 := by omega
        calc n^6 = ((n-1)+1)^6 := by rw [← heq]
          _ ≤ (n-1)^6 + 6 * ((n-1)+1)^5 := by ring_nf; omega
          _ = (n-1)^6 + 6 * n^5 := by rw [← heq]
      have h5 : n^5 ≤ (2^7730)^5 := Nat.pow_le_pow_left hbound 5
      have h6 : 6 * (2^7730)^5 ≤ 2^38690 := by
        calc 6 * (2^7730)^5 ≤ 8 * (2^7730)^5 := by omega
          _ = 2^(5*7730+3) := by rw [pow_add, ← pow_mul]; ring_nf
          _ ≤ 2^38690 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlo : 71059581 ≤ n^6 - (n-1)^6 := by
      have hstep : (n-1)^6 + 6 * (n-1)^5 ≤ n^6 := by
        have heq : n = (n-1) + 1 := by omega
        calc (n-1)^6 + 6 * (n-1)^5 ≤ ((n-1)+1)^6 := by ring_nf; omega
          _ = n^6 := by rw [← heq]
      have h5 : 27^5 ≤ (n-1)^5 := Nat.pow_le_pow_left (by omega) 5
      omega
    exact hlarge _ hlo (hd.trans (Nat.le_add_left _ _))
  obtain ⟨l, hl, hb, hs⟩ := hcov
  have hle : (n-1)^6 ≤ n^6 := Nat.pow_le_pow_left (by omega) 6
  apply bound_from_list ((n-1) :: l)
  · simpa using Nat.succ_le_succ hl
  · intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · omega
    · refine ⟨hb b hm, ?_⟩
      have hp : b^6 ≤ (l.map (· ^ 6)).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨b, hm, rfl⟩)
      rw [hs] at hp
      by_contra! bad
      have hbig : n^6 ≤ b^6 := Nat.pow_le_pow_left bad 6
      have hpos : 0 < (n-1)^6 := pow_pos (by omega) 6
      omega
  · simp [hs]; omega

end A252486Research

end

section

open MeasureTheory AddCircle
open scoped BigOperators

namespace A252486Research

private theorem fourier_sum_frequency {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) (t : AddCircle (1 : ℝ)) :
    fourier (∑ i ∈ s, f i) t = ∏ i ∈ s, fourier (f i) t := by
  classical
  induction s using Finset.induction_on                   with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert                 hi, Finset.prod_insert                  hi, fourier_add, ih]

set_option maxHeartbeats 800000 in
/-- Orthogonality gives the number of representations for arbitrary, possibly
different, ranges of each sixth-power summand. -/
theorem sixth_power_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Finset ℕ) (N : ℤ) :
    fourierCoeff (T := 1)
        (fun t => ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^6) t) N =
      (((Fintype.piFinset                R).filter (fun x => (∑ i, (x i : ℤ)^6) = N)).card : ℂ) := by
  classical
  let freq (x : ι → ℕ) : ℤ := ∑ i, (x i : ℤ)^6
  have expand : (fun t : AddCircle (1 : ℝ) => ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^6) t) =
      ∑ x ∈ Fintype.piFinset                R, (fourier (freq x) : AddCircle (1 : ℝ) → ℂ) := by
    funext t
    rw [Finset.prod_univ_sum]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr                rfl fun x _ => (fourier_sum_frequency Finset.univ (fun i => (x i : ℤ)^6) _).symm
  rw [expand, fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff_fourier, Pi.single_apply]
    simp [freq, eq_comm]
  · intro x _
    exact (fourier (freq x)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The interval-integral form used for splitting the circle into major and minor arcs. -/
theorem sixth_power_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Finset ℕ) (N : ℤ) :
    (∫ u in (0 : ℝ)..1, fourier (-N) (u : AddCircle (1 : ℝ)) *
        ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^6) (u : AddCircle (1 : ℝ))) =
      (((Fintype.piFinset                R).filter (fun x => (∑ i, (x i : ℤ)^6) = N)).card : ℂ) := by
  have h := sixth_power_coefficient R N
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa only [div_one, one_smul, zero_add, smul_eq_mul] using h


end A252486Research

end

section

open MeasureTheory AddCircle
open scoped BigOperators

namespace A252486Research
open OMA.S_oeis_a252486

/-- Positive Fourier count for any 64 admissible ranges suffices for the catalogue bound. -/
theorem bound_from_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (size : Fintype.card            ι = 64) (n : ℕ) (R : ι → Finset ℕ)
    (hr : ∀ i b, b ∈ R i → 0 < b ∧ b < n)
    (hpos : 0 < (∫ u in (0 : ℝ)..1, fourier (-(n : ℤ)^6) (u : AddCircle (1 : ℝ)) *
      ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^6) (u : AddCircle (1 : ℝ))).re) :
    a n ≤ a 2 := by
  rw [sixth_power_integral R ((n : ℤ)^6)] at hpos
  simp only [Complex.natCast_re, Nat.cast_pos, Finset.card_pos] at hpos
  obtain ⟨f,hf⟩ := hpos
  obtain ⟨hR,hs⟩ := Finset.mem_filter.mp                 hf
  have hRn := Fintype.mem_piFinset.mp                    hR
  let e : Fin 64 ≃ ι := (Fintype.equivFinOfCardEq                        size).symm
  rw [at_two]
  apply Nat.sInf_le           (m:=64)
  refine ⟨fun j => f (e j), fun j => hr _ _ (hRn _), ?_⟩
  have hNat : ∑ i, (f i)^6 = n^6 := by exact_mod_cast hs
  exact (e.sum_comp (fun i => (f i)^6)).trans hNat

end A252486Research

end

section

namespace A252486Research

/-- Binary exponents of the successively shorter intervals, indexed from zero. -/
def widthExp (e : ℕ) : ℕ → ℕ
  | 0 => e-5
  | i+1 => 5 * widthExp e i / 6 - 3

def dyadicWidth (P i : ℕ) : ℕ :=
  let e := widthExp P.log2 i
  if e = 0 then 0 else 2^e

theorem binary_step (P i : ℕ) :
    (8*dyadicWidth P (i+1))^6 ≤ (dyadicWidth P i)^5 := by
  let e := widthExp P.log2 i
  let f := 5*e/6-3
  change (8*(if f = 0 then 0 else 2^f))^6 ≤ (if e = 0 then 0 else 2^e)^5
  by_cases hz : f = 0
  · simp [hz]
  have he : e ≠ 0 := by intro h; simp [f,h] at hz
  rw [if_neg hz, if_neg he]
  have hpow (x y : ℕ) (h : (3+y)*6 ≤ x*5) :
      (8*2^y)^6 ≤ (2^x)^5 := by
    change (2^3*2^y)^6 ≤ (2^x)^5
    rw [← pow_add, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right                    (by decide) h
  apply hpow
  dsimp [f] at *
  omega

private theorem widthExp_mono (i : ℕ) : Monotone fun e => widthExp e i := by
  induction i with
  | zero => intro e f h; simp [widthExp]; omega
  | succ i ih =>
    intro e f h
    have h' := ih h
    simp only [widthExp]
    dsimp only at h'
    omega

private theorem widthExp_antitone (e : ℕ) : Antitone (widthExp e) := by
  apply antitone_nat_of_succ_le
  intro i
  simp only [widthExp]
  omega

theorem binary_lower {P i : ℕ} (hP : 2^7730 ≤ P) (hi : i < 16) :
    2^482 ≤ dyadicWidth P i := by
  have hp : P ≠ 0 := by
    intro h
    have h' : 0 < (2:ℕ)^7730 := pow_pos (by decide) _
    omega
  have he := (Nat.le_log2           hp).mpr hP
  have hx := (widthExp_mono 15) he
  have hy := widthExp_antitone P.log2 (show i ≤ 15 by omega)
  have hc : widthExp 7730 15 = 482 := by decide +kernel
  change widthExp 7730 15 ≤ widthExp P.log2 15 at hx
  rw [hc] at hx
  have hz : 482 ≤ widthExp P.log2 i := hx.trans hy
  unfold dyadicWidth
  rw [if_neg (by omega)]
  exact Nat.pow_le_pow_right                    (by decide) hz

end A252486Research

namespace A252486Research

private theorem exp_upper (e i : ℕ) : 6^i * widthExp e i ≤ 5^i * e := by
  induction i with
  | zero => simp [widthExp]
  | succ i ih =>
    have step : 6 * widthExp e (i+1) ≤ 5 * widthExp e i := by
      simp only [widthExp]; omega
    calc
      6^(i+1) * widthExp e (i+1) = 6^i * (6 * widthExp e (i+1)) := by ring
      _ ≤ 6^i * (5 * widthExp e i) := Nat.mul_le_mul_left                   _ step
      _ = 5 * (6^i * widthExp e i) := by ring
      _ ≤ 5 * (5^i * e) := Nat.mul_le_mul_left                   _ ih
      _ = 5^(i+1) * e := by ring

private theorem telescope_exp (e k : ℕ) :
    6 * widthExp e 0 ≤ (∑ i ∈ Finset.range            k, widthExp e i) + 6 * widthExp e k + 23*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : 5 * widthExp e k ≤ 6 * widthExp e (k+1) + 23 := by
      simp only [widthExp]; omega
    rw [Finset.sum_range_succ]
    omega

theorem total_binary_exponent (e : ℕ) :
    567 * e ≤ 100 * (∑ i ∈ Finset.range            16, widthExp e i) + 40000 := by
  have h := exp_upper e 16
  have h' := telescope_exp e 16
  rw [show widthExp e 0 = e-5 from rfl] at h'
  norm_num1 at h
  omega

end A252486Research

namespace A252486Research

theorem binary_size_upper (P i : ℕ) : 32 * dyadicWidth P i ≤ P := by
  let e := P.log2
  have hi := widthExp_antitone e (Nat.zero_le           i)
  change widthExp e i ≤ e-5 at hi
  change 32*(if widthExp e i = 0 then 0 else 2^widthExp e i) ≤ P
  split_ifs with h
  · simp
  have he : widthExp e i+5 ≤ e := by omega
  have hp : P ≠ 0 := by
    rintro rfl
    change widthExp 0 i + 5 ≤ 0 at he
    omega
  calc
    32 * 2^widthExp e i = 2^(widthExp e i + 5) := by rw [pow_add]; omega
    _ ≤ 2^e := Nat.pow_le_pow_right                    (by decide) he
    _ ≤ P := Nat.log2_self_le                hp

end A252486Research

end

section

open MeasureTheory AddCircle
open scoped BigOperators

namespace A252486Research
open OMA.S_oeis_a252486

abbrev RangeIndex := Fin 32 ⊕ (Fin 16 × Fin 2)

def rangeSet (P : ℕ) : RangeIndex → Finset ℕ
  | .inl _ => Finset.Ico          1 P
  | .inr (i,_) => Finset.Ico          (dyadicWidth P i.val) (2 * dyadicWidth P i.val)

noncomputable def representationIntegral (P : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..1, fourier (-(P : ℤ)^6) (u : AddCircle (1 : ℝ)) *
    ∏ i, ∑ x ∈ rangeSet P i, fourier ((x : ℤ)^6) (u : AddCircle (1 : ℝ))

set_option maxHeartbeats 800000 in
theorem catalogue_from_positive_integrals
    (positive : ∀ P : ℕ, 2^7730 ≤ P → 0 < (representationIntegral P).re) :
    ∀ n : ℕ, 2 ≤ n → a n ≤ a 2 := by
  intro n hn
  by_cases h : n ≤ 2^7730
  · exact catalogue_finite_range _ hn h
  have hp : 2^7730 ≤ n := (Nat.le_of_lt            (Nat.lt_of_not_ge                h))
  refine bound_from_integral (ι:=RangeIndex) (by simp [RangeIndex]) n (rangeSet n) ?_ (positive n hp)
  intro i b hb
  cases i with
  | inl j => exact Finset.mem_Ico.mp              hb
  | inr j =>
    rcases j with ⟨j,k⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp              hb
    have hu := binary_size_upper n j.val
    have hl := binary_lower hp j.isLt
    have hz : 0 < (2 : ℕ)^482 := pow_pos (by decide) _
    exact ⟨hz.trans_le (hl.trans lo), by omega⟩

end A252486Research

end

section

open MeasureTheory Finset AddCircle
open scoped BigOperators

namespace A252486Research

def slotWidth (P : ℕ) : RangeIndex → ℕ
  | .inl _ => P
  | .inr (i,_) => dyadicWidth P i

noncomputable def slotSum (P : ℕ) (i : RangeIndex) (α : ℝ) : ℂ :=
  (∑ x ∈ rangeSet P i, fourier ((x:ℤ)^6) (α:AddCircle (1:ℝ)))/(slotWidth P i : ℂ)

noncomputable def slotIntegral (P : ℕ) (t : ℝ) : RangeIndex → ℂ
  | .inl _ => broadIntegral t
  | .inr (i,_) => smallIntegral P (dyadicWidth P i) t

private theorem slot_width_bounds {P : ℕ} (hp : 2^7730 ≤ P) (i : RangeIndex) :
    2^482 ≤ slotWidth P i ∧ slotWidth P i ≤ P := by
  cases i with
  | inl _ =>
    exact ⟨(Nat.pow_le_pow_right                    (by decide) (by decide : 482≤7730)).trans hp, le_rfl⟩
  | inr j =>
    rcases j with ⟨j,k⟩
    have hi := binary_size_upper P j.val
    exact ⟨binary_lower hp j.isLt, by change dyadicWidth P _ ≤ P; omega⟩

theorem slot_sum_norm (P : ℕ) (i : RangeIndex) (α : ℝ) : ‖slotSum P i α‖ ≤ 1 := by
  by_cases hz : slotWidth P i = 0
  · simp [slotSum,hz]
  have hcard : (rangeSet P i).card ≤ slotWidth P i := by
    cases i with
    | inl _ => simp [rangeSet, slotWidth, Nat.card_Ico]
    | inr j =>
      rcases j with ⟨j,k⟩
      simp only [rangeSet,slotWidth,Nat.card_Ico]; omega
  rw [slotSum, norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero                  hz : 0 < (slotWidth P i:ℝ))).mpr
  calc
    _ ≤ ∑ x ∈ rangeSet P i, ‖fourier ((x:ℤ)^6) (α:AddCircle (1:ℝ))‖ := norm_sum_le _ _
    _ = ((rangeSet P i).card:ℝ) := by
      have hnorm (x : ℕ) : ‖fourier ((x:ℤ)^6) (α:AddCircle (1:ℝ))‖=1 := Circle.norm_coe _
      simp only [hnorm,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by simpa using (show ((rangeSet P i).card:ℝ) ≤ slotWidth P i by exact_mod_cast hcard)

theorem slot_integral_norm (P : ℕ) (t : ℝ) (i : RangeIndex) : ‖slotIntegral P t i‖ ≤ 1 := by
  cases i with
  | inl _ =>
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1)
      (fun (x:ℝ) _ => (Complex.norm_exp_I_mul_ofReal                             (2*Real.pi*t*x^6)).le)).trans
    norm_num
  | inr j =>
    rcases j with ⟨j,k⟩
    let X := dyadicWidth P j
    change ‖(∫ x in (X:ℝ)..2*X, phase6 (t/(P:ℝ)^6) x)/(X:ℂ)‖ ≤ _
    by_cases hz : X=0
    · simp [hz]
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero                  hz : 0<(X:ℝ))).mpr
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1)
      (fun (x:ℝ) _ => (Complex.norm_exp_I_mul_ofReal                             (2*Real.pi*(t/(P:ℝ)^6)*x^6)).le)).trans
    rw [show 2*(X:ℝ)-(X:ℝ)=X by ring,abs_of_nonneg (Nat.cast_nonneg               X)]

theorem slot_weyl_approx {P : ℕ} (hp : 2^7730 ≤ P) (q a : ℕ) (hq : 0<q)
    (t : ℝ) (i : RangeIndex) :
    ‖slotSum P i ((a:ℝ)/q+t/(P:ℝ)^6)-sixthB q a*slotIntegral P t i‖ ≤
        ((q:ℝ)*(3+24*|t|))/(slotWidth P i:ℝ) := by
  rw [← completeSixth_eq]
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpi : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have numerator : 1+2*(q:ℝ)+(2*q+1)*(2*Real.pi)*|t| ≤ q*(3+24*|t|) := by
    have u1 : 2*(q:ℝ)+1 ≤ 3*q := by linarith
    have u2 := mul_le_mul u1 hpi (by positivity : 0≤2*Real.pi) (by positivity : 0≤3*(q:ℝ))
    nlinarith [mul_le_mul_of_nonneg_right u2 (abs_nonneg t)]
  cases i with
  | inl _ =>
    have ppos : 0<P := (pow_pos (by decide) _).trans_le hp
    exact (broad_weyl_approx P q a t hq ppos).trans (div_le_div_of_nonneg_right numerator (by positivity))
  | inr j =>
    rcases j with ⟨j,k⟩
    have x0 : 0<dyadicWidth P j := (pow_pos (by decide) _).trans_le (binary_lower hp j.isLt)
    have hXP := binary_size_upper P j.val
    apply (small_weyl_approx P (dyadicWidth P j) q a t hq x0 (by omega)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

private theorem prod_lipschitz {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (E : ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (he : ∀ i ∈ s, ‖f i-g i‖ ≤ E) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ s.card*E := by
  classical
  induction s using Finset.induction_on                   with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj,card_insert_of_notMem hj, Nat.cast_add_one]
    have F := hf j (mem_insert_self _ _)
    have H := he j (mem_insert_self _ _)
    have G : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]; apply prod_le_one (fun i _ => norm_nonneg _)
      exact fun i hi => hg i (mem_insert_of_mem hi)
    have L := ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hg i (mem_insert_of_mem hi))
      (fun i hi => he i (mem_insert_of_mem hi))
    rw [show f j*(∏ i ∈ s, f i)-g j*(∏ i ∈ s, g i) =
      f j*((∏ i ∈ s, f i)-(∏ i ∈ s, g i))+(f j-g j)*(∏ i ∈ s,g i) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hL := mul_le_mul_of_nonneg_right F (norm_nonneg ((∏ i ∈ s,f i)-(∏ i ∈ s,g i)))
    have hG := mul_le_mul_of_nonneg_left G (norm_nonneg (f j-g j))
    linarith

/-- Core approximation for the entire normalized product on its rational arc. -/
theorem core_product_approx {P : ℕ} (hp : 2^7730≤P) (q a : ℕ) (hq : 0<q) (t : ℝ) :
    ‖(∏ i, slotSum P i ((a:ℝ)/q+t/(P:ℝ)^6))-
      (sixthB q a)^64*(∏ i, slotIntegral P t i)‖ ≤
      64*((q:ℝ)*(3+24*|t|)/(2:ℝ)^482) := by
  have hcard : Fintype.card            RangeIndex = 64 := by simp [RangeIndex]
  have hsum := prod_lipschitz (univ : Finset RangeIndex)
    (fun i => slotSum P i ((a:ℝ)/q+t/(P:ℝ)^6)) (fun i => sixthB q a*slotIntegral P t i)
    ((q:ℝ)*(3+24*|t|)/(2:ℝ)^482) (fun i _ => slot_sum_norm _ _ _) (by
      intro i _
      rw [norm_mul, ← completeSixth_eq]
      exact mul_le_one₀ (completeSixth_norm q a hq) (norm_nonneg _) (slot_integral_norm P t i)) (by
      intro i _
      apply (slot_weyl_approx hp q a hq t i).trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (slot_width_bounds hp i).1)
  simpa only [prod_mul_distrib, prod_const, card_univ,hcard,Nat.cast_ofNat] using hsum



private theorem power32_split {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (a+b)^32 ≤ 2^32*(a^32+b^32) := by
  rcases le_total a b with h|h
  · calc
      (a+b)^32 ≤ (2*b)^32 := by gcongr; linarith
      _ = 2^32*b^32 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
  · calc
      (a+b)^32 ≤ (2*a)^32 := by gcongr; linarith
      _ = 2^32*a^32 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb _)) (by positivity)

/-- Away from the core, the 32 broad factors alone give integrable decay. -/
theorem outer_product_bound {P : ℕ} (hp : 2^7730≤P) (q a : ℕ) (hq : 0<q) (t : ℝ) :
    ‖∏ i, slotSum P i ((a:ℝ)/q+t/(P:ℝ)^6)‖ ≤ 2^32 *
      (‖sixthB q a‖^32 * ‖broadIntegral t‖^32 +
        (((q:ℝ)*(3+24*|t|))/(P:ℝ))^32) := by
  let α : ℝ := (a:ℝ)/q+t/(P:ℝ)^6
  let A := slotSum P (.inl 0) α
  let B := sixthB q a*broadIntegral t
  let E := ((q:ℝ)*(3+24*|t|))/(P:ℝ)
  have e0 : 0≤E := by dsimp [E]; positivity
  have H : ‖A-B‖≤E := slot_weyl_approx hp q a hq t (.inl 0)
  have H' : ‖A‖≤‖B‖+E := by
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h; linarith
  have K := power32_split (norm_nonneg B) e0
  rw [← mul_pow, ← norm_mul]
  change ‖∏ i, slotSum P i α‖ ≤ 2^32*(‖B‖^32+E^32)
  apply le_trans _ ((pow_le_pow_left₀ (norm_nonneg A) H' 32).trans K)
  rw [Fintype.prod_sum_type, norm_mul]
  have U : (∏ i : Fin 32, slotSum P (.inl i) α) = A^32 := by
    change (∏ _i : Fin 32, A) = A^32
    simp
  rw [U, norm_pow]
  have V : ‖∏ i : Fin 16 × Fin 2, slotSum P (.inr i) α‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one (fun i _ => norm_nonneg _) (fun i _ => slot_sum_norm _ _ _)
  simpa using mul_le_mul_of_nonneg_left V (pow_nonneg (norm_nonneg A) 32)


end A252486Research

end

section

open MeasureTheory Finset AddCircle Set
open scoped BigOperators

namespace A252486Research

noncomputable def charE (u : ℝ) : ℂ := Complex.exp           (Complex.I*(2*Real.pi*u : ℝ))
noncomputable def normalizedIntegrand (P : ℕ) (α : ℝ) : ℂ :=
  charE (-(P:ℝ)^6*α) * ∏ i, slotSum P i α
noncomputable def archFactor (P : ℕ) (t : ℝ) : ℂ :=
  charE (-t) * ∏ i, slotIntegral P t i
noncomputable def arithFactor (P q a : ℕ) : ℂ :=
  charE (-(P:ℝ)^6*(a:ℝ)/q) * (sixthB q a)^64

theorem normalized_continuous (P : ℕ) : Continuous (normalizedIntegrand P) := by
  unfold normalizedIntegrand slotSum charE
  apply Continuous.mul (by fun_prop)
  apply continuous_finsetProd
  intro i _
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  simp only [fourier_coe_apply]
  fun_prop

theorem arch_continuous (P : ℕ) : Continuous (archFactor P) := by
  unfold archFactor charE
  apply Continuous.mul (by fun_prop)
  apply continuous_finsetProd
  intro i _
  cases i with
  | inl i =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => Complex.exp           (Complex.I*(2*Real.pi*p.1*p.2^6:ℝ)))
    fun_prop
  | inr j =>
    rcases j with ⟨j,k⟩
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => Complex.exp           (Complex.I*(2*Real.pi*(p.1/(P:ℝ)^6)*p.2^6:ℝ)))
    fun_prop

theorem core_point_error {P : ℕ} (hp : 2^7730≤P) (q a : ℕ) (hq : 0<q) (t : ℝ) :
    ‖normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^6)-arithFactor P q a*archFactor P t‖ ≤
      64*((q:ℝ)*(3+24*|t|)/(2:ℝ)^482) := by
  have hp0 : 0 < P := (pow_pos (by decide) _).trans_le hp
  have hp' : (P:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have he : charE (-(P:ℝ)^6*((a:ℝ)/q+t/(P:ℝ)^6)) =
      charE (-(P:ℝ)^6*a/q)*charE (-t) := by
    unfold charE
    rw [← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  rw [normalizedIntegrand, he, arithFactor, archFactor]
  rw [show ∀ z u A B C : ℂ, z*u*A-(z*B)*(u*C)=(z*u)*(A-B*C) by intros; ring]
  rw [norm_mul,norm_mul,show ∀ u, ‖charE u‖=1 from fun u => Complex.norm_exp_I_mul_ofReal                             _,
    show ∀ u, ‖charE u‖=1 from fun u => Complex.norm_exp_I_mul_ofReal                             _,one_mul,one_mul]
  exact core_product_approx hp q a hq t

/-- Integrate the approximation on one core rectangle in scaled coordinates. -/
theorem core_arc_error {P : ℕ} (hp : 2^7730≤P) (q a : ℕ) (hq : 0<q) (T : ℝ) (hT : 0≤T) :
    ‖(∫ t in -T..T, normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^6)) -
      arithFactor P q a*(∫ t in -T..T, archFactor P t)‖ ≤
        64*((q:ℝ)*(3+24*T)/(2:ℝ)^482)*(2*T) := by
  rw [← intervalIntegral.integral_const_mul]
  have ifn : IntervalIntegrable (fun t:ℝ => normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^6)) volume (-T) T :=
    ((normalized_continuous P).comp (by fun_prop : Continuous
      (fun t : ℝ => (a:ℝ)/q+t/(P:ℝ)^6))).intervalIntegrable _ _
  have ign : IntervalIntegrable (fun t:ℝ => arithFactor P q a*archFactor P t) volume (-T) T :=
    ((arch_continuous P).const_mul _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub ifn ign]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t : ℝ =>
    normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^6)-arithFactor P q a*archFactor P t)
    (a := -T) (b:=T) (C:= 64*((q:ℝ)*(3+24*T)/(2:ℝ)^482)) (by
      intro t ht
      rw [uIoc_of_le (by linarith)] at ht
      apply (core_point_error hp q a hq t).trans
      have hh := abs_le.mpr ⟨ht.1.le,ht.2⟩
      gcongr)
  simpa only [sub_neg_eq_add, ← two_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hT)] using h



/-- Admissible reduced centers of denominator at most Q on one period. -/
def centers (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc          1 Q) ×ˢ (Finset.range            Q)).filter fun p => p.2 < p.1 ∧ p.2.Coprime p.1

theorem centers_card (Q : ℕ) : (centers Q).card ≤ Q^2 := by
  exact (card_filter_le _ _).trans (by simp [Nat.card_Icc,pow_two])

noncomputable def coreMass (P Q : ℕ) (T : ℝ) : ℂ := ∑ p ∈ centers Q,
    ∫ t in -T..T, normalizedIntegrand P ((p.2:ℝ)/p.1+t/(P:ℝ)^6)

theorem core_mass_error {P : ℕ} (hp : 2^7730≤P) (Q : ℕ) (T : ℝ) (hT : 0≤T) :
    ‖coreMass P Q T -
      (∑ p ∈ centers Q, arithFactor P p.1 p.2)*(∫ t in -T..T, archFactor P t)‖ ≤
      (Q:ℝ)^2*(64*((Q:ℝ)*(3+24*T)/(2:ℝ)^482)*(2*T)) := by
  rw [coreMass, sum_mul, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  let E : ℝ := 64*((Q:ℝ)*(3+24*T)/(2:ℝ)^482)*(2*T)
  have he : 0≤E := by dsimp [E]; positivity
  calc
    _ ≤ ∑ _p ∈ centers Q, E := by
      apply sum_le_sum; intro p h
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp              (Finset.mem_product.mp                  (Finset.mem_filter.mp                 h).1).1
      have H := core_arc_error hp p.1 p.2 lo T hT
      apply H.trans
      dsimp [E]; gcongr
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast centers_card Q) he

/-- Number of summands before division by the powers of the interval lengths. -/
noncomputable def slotVolume (P : ℕ) : ℝ := ∏ i, (slotWidth P i:ℝ)

theorem slot_volume_pos {P : ℕ} (hp : 2^7730≤P) : 0 < slotVolume P := by
  apply Finset.prod_pos              
  intro i _
  cases i with
  | inl j => exact_mod_cast (pow_pos (by decide) _).trans_le hp
  | inr j =>
    rcases j with ⟨j,k⟩
    exact_mod_cast (pow_pos (by decide) _).trans_le (binary_lower hp j.isLt)

set_option maxHeartbeats 800000 in
/-- Recover the unnormalized catalogue integral on any shifted unit interval. -/
theorem shifted_representation_integral {P : ℕ} (hp : 2^7730≤P) (s : ℝ) :
    representationIntegral P = (slotVolume P:ℂ) * ∫ u in s..s+1, normalizedIntegrand P u := by
  let c := fun t : AddCircle (1:ℝ) => ∏ i, ∑ x ∈ rangeSet P i, fourier ((x:ℤ)^6) t
  have shift (d : ℝ) := fourierCoeff_eq_intervalIntegral c ((P:ℤ)^6) d
  have h := (shift 0).symm.trans (shift s)
  simp only [div_one, one_smul,zero_add,smul_eq_mul] at h
  change (∫ t in (0:ℝ)..1, fourier (-(P:ℤ)^6) (t:AddCircle (1:ℝ))*c t) = _
  rw [h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  change fourier (-(P:ℤ)^6) (u:AddCircle (1:ℝ))*(∏ i, _) = _
  have ch : fourier (-(P:ℤ)^6) (u:AddCircle (1:ℝ)) = charE (-(P:ℝ)^6*u) := by
    rw [fourier_coe_apply]; dsimp [charE]; congr 1; push_cast; ring
  unfold normalizedIntegrand slotSum slotVolume
  dsimp only
  rw [Complex.ofReal_prod, Finset.prod_div_distrib, ch]
  push_cast
  have nonzero : (∏ i, (slotWidth P i : ℂ)) ≠ 0 := by
    have z := Complex.ofReal_ne_zero.mpr (slot_volume_pos hp).ne'
    simpa only [slotVolume, Complex.ofReal_prod, Complex.ofReal_natCast] using z
  field_simp


end A252486Research

end

section

open MeasureTheory Set

namespace A252486Research

/-- A last sixth power can hit a target anywhere in [1/4,1] with a controlled width. -/
theorem sixth_window (A z : ℝ) (hA : 1 ≤ A) (hz : z ∈ Icc (1/4 : ℝ) 1) :
    ∃ l r : ℝ, 0 ≤ l ∧ r ≤ 1 ∧ r-l = 1/(7*A) ∧
      ∀ x ∈ Icc l r, |z-x^6| ≤ 1/A := by
  have hz0 : 0 ≤ z := by linarith [hz.1]
  let r := z ^ (1/6 : ℝ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg                hz0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one                hz0 hz.2 (by norm_num)
  have hr7 : r^6=z := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul             hz0]
    norm_num
  have hzr : z ≤ r := by
    calc
      z = r^6 := hr7.symm
      _ ≤ r^1 := pow_le_pow_of_le_one hr0 hr1 (by decide)
      _ = r := pow_one _
  have hA0 : 0 < A := by linarith
  have hw : 1/(7*A) ≤ 1/4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  refine ⟨r-1/(7*A), r, by linarith [hz.1], hr1, by ring, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith [hx.1,hz.1]
  have hx1 : x ≤ 1 := hx.2.trans hr1
  rw [← hr7, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx0 hx.2 6))]
  have hfac : r^6-x^6=(r-x)*((∑ i ∈ Finset.range            6, r^(5-i)*x^i)) := by
    simp [Finset.sum_range_succ]; ring
  rw [hfac]
  have hsum : (∑ i ∈ Finset.range            6, r^(5-i)*x^i) ≤ 7 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range            6, (1:ℝ) := Finset.sum_le_sum                 (fun i _ => mul_le_one₀
        (pow_le_one₀ hr0 hr1) (pow_nonneg hx0 _) (pow_le_one₀ hx0 hx1))
      _ = 6 := by simp
      _ ≤ 7 := by norm_num
  calc
    _ ≤ (r-x)*7 := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hx.2)
    _ ≤ (1/(7*A))*7 := by apply mul_le_mul_of_nonneg_right _ (by norm_num); linarith [hx.1]
    _ = 1/A := by field_simp

end A252486Research

namespace A252486Research

theorem gaussian_last_coordinate (A z : ℝ) (hA : 1 ≤ A) (hz : z ∈ Icc (1/4 : ℝ) 1) :
    Real.exp        (-Real.pi)/7 ≤
      ∫ x in (0 : ℝ)..1, A*Real.exp        (-Real.pi*(A*(z-x^6))^2) := by
  obtain ⟨l,r,hl,hr,hlen,hclose⟩ := sixth_window A z hA hz
  have hA0 : 0 < A := by linarith
  have hlr : l ≤ r := by
    have hw : 0 < 1/(7*A) := by positivity
    linarith
  let f := fun x : ℝ => A*Real.exp        (-Real.pi*(A*(z-x^6))^2)
  have cf : Continuous f := by dsimp [f]; fun_prop
  calc
    _ = (r-l)*(A*Real.exp        (-Real.pi)) := by rw [hlen]; field_simp
    _ = ∫ _x in l..r, (A*Real.exp        (-Real.pi)) := by simp [smul_eq_mul]; ring
    _ ≤ ∫ x in l..r, f x := by
      apply intervalIntegral.integral_mono_on hlr intervalIntegrable_const (cf.intervalIntegrable ..)
      intro x hx
      have hc := hclose x hx
      have hsq : (A*(z-x^6))^2 ≤ 1 := by
        have h : |A*(z-x^6)| ≤ 1 := by
          rw [abs_mul, abs_of_pos hA0]
          calc
            _ ≤ A*(1/A) := mul_le_mul_of_nonneg_left hc hA0.le
            _ = 1 := by field_simp
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      apply mul_le_mul_of_nonneg_left _ hA0.le
      apply Real.exp_le_exp.mpr              
      nlinarith [Real.pi_pos]
    _ ≤ ∫ x in (0:ℝ)..1, f x := intervalIntegral.integral_mono_interval hl hlr hr
      (Filter.Eventually.of_forall                           (fun x => by dsimp [f]; positivity)) (cf.intervalIntegrable ..)

end A252486Research

end

section

open MeasureTheory Set
open scoped unitInterval BigOperators

namespace A252486Research

abbrev SmallIndex := Fin 16 × Fin 2
abbrev BoxPoint := (Fin 31 → I) × (SmallIndex → I)

private noncomputable def halfUnit : I := ⟨1/2,by constructor <;> norm_num⟩
private noncomputable def corner : Set BoxPoint :=
  (univ.pi (fun _ : Fin 31 => Iic halfUnit)) ×ˢ univ

private theorem corner_measurable : MeasurableSet corner :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Iic)).prod MeasurableSet.univ

private theorem corner_volume : (volume : Measure BoxPoint).real corner = (1/2:ℝ)^31 := by
  rw [measureReal_def]
  change ((volume.prod volume) ((Set.univ.pi fun _ : Fin 31 => Iic halfUnit) ×ˢ Set.univ)).toReal = _
  rw [Measure.prod_prod, measure_univ, mul_one]
  change ((Measure.pi fun _ : Fin 31 => (volume : Measure I)) (univ.pi fun _ => Iic halfUnit)).toReal = _
  rw [Measure.pi_pi]
  simp [halfUnit]

noncomputable def residual (c : SmallIndex → ℝ) (w : BoxPoint) : ℝ :=
  1 - ∑ i, ((w.1 i : I):ℝ)^6 - ∑ j, (c j*(1+((w.2 j : I):ℝ)))^6

private theorem residual_corner (c : SmallIndex → ℝ) (hc : ∀ j, c j ∈ Icc 0 (2/32 : ℝ))
    {w : BoxPoint} (hw : w ∈ corner) : residual c w ∈ Icc (1/4:ℝ) 1 := by
  have h₁ : ∀ i, ((w.1 i : I):ℝ) ≤ 1/2 := fun i => hw.1 i (mem_univ _)
  have h₂ : ∀ j, c j*(1+((w.2 j : I):ℝ)) ∈ Icc 0 (1/8:ℝ) := by
    intro j
    have h := hc j
    have hh := (w.2 j).property
    constructor
    · exact mul_nonneg h.1 (by linarith [hh.1])
    · calc
        _ ≤ (2/32:ℝ)*2 := mul_le_mul h.2 (by linarith [hh.2]) (by linarith [hh.1]) (by norm_num)
        _ = _ := by norm_num
  have h₃ := Finset.sum_le_sum                 (s:=Finset.univ) fun i _ => pow_le_pow_left₀ (w.1 i).property.1 (h₁ i) 6
  have h₄ := Finset.sum_le_sum                 (s:=Finset.univ) fun j _ => pow_le_pow_left₀ (h₂ j).1 (h₂ j).2 6
  norm_num at h₃ h₄
  dsimp [residual]
  constructor
  · linarith
  · have ha : 0 ≤ ∑ i, ((w.1 i : I):ℝ)^6 := Finset.sum_nonneg                 fun i _ => pow_nonneg (w.1 i).property.1 _
    have hb : 0 ≤ ∑ j, (c j*(1+((w.2 j : I):ℝ)))^6 :=
      Finset.sum_nonneg                 fun j _ => pow_nonneg (h₂ j).1 _
    linarith

end A252486Research

namespace A252486Research

theorem gaussian_box_mass (c : SmallIndex → ℝ) (hc : ∀ j, c j ∈ Icc 0 (2/32:ℝ))
    (A : ℝ) (hA : 1 ≤ A) :
    (1/2:ℝ)^31 * (Real.exp        (-Real.pi)/7) ≤ ∫ w : BoxPoint, ∫ x in (0:ℝ)..1,
      A*Real.exp        (-Real.pi*(A*(residual c w-x^6))^2) := by
  let f := fun w : BoxPoint => ∫ x in (0:ℝ)..1,
    A*Real.exp        (-Real.pi*(A*(residual c w-x^6))^2)
  have hf : Continuous f := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry,residual]
    fun_prop
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₀ (w : BoxPoint) : 0 ≤ f w := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith) (Real.exp_pos            _).le)
  calc
    _ = (volume : Measure BoxPoint).real corner • (Real.exp        (-Real.pi)/7) := by
      rw [corner_volume, smul_eq_mul]
    _ ≤ ∫ w in corner, f w := setIntegral_ge_of_const_le corner_measurable (measure_ne_top _ _)
      (fun w hw => gaussian_last_coordinate _ _ hA (residual_corner c hc hw)) hi.integrableOn
    _ ≤ ∫ w, f w := setIntegral_le_integral hi (Filter.Eventually.of_forall                           h₀)

end A252486Research

end

section

open MeasureTheory

namespace A252486Research

noncomputable def phase (t x : ℝ) : ℂ :=
  Complex.exp           (Complex.I * (2 * Real.pi * x : ℝ) * t)

noncomputable def damp (A t : ℝ) : ℝ := Real.exp        (-Real.pi*(t/A)^2)

theorem gaussian_transform (A x : ℝ) (hA : 0 < A) :
    (∫ t : ℝ, phase t x * (damp A t : ℂ)) =
      (A * Real.exp        (-Real.pi*(A*x)^2) : ℝ) := by
  let g : ℝ → ℂ := fun u =>
    Complex.exp           (Complex.I * (2*Real.pi*(A*x) : ℝ) * u) *
      Complex.exp           (-(Real.pi : ℂ) * u^2)
  have eq (t : ℝ) : phase t x * (damp A t : ℂ) = g (t/A) := by
    dsimp [phase,damp,g]
    rw [Complex.ofReal_exp]
    push_cast
    congr 2 <;> field_simp [Complex.ofReal_ne_zero.mpr hA.ne'] <;> ring
  simp_rw [eq]
  rw [Measure.integral_comp_div, abs_of_pos hA]
  change A • (∫ u : ℝ, Complex.exp           (Complex.I * ((2*Real.pi*(A*x) : ℝ):ℂ) * u) *
    Complex.exp           (-(Real.pi : ℂ)*u^2)) = _
  rw [fourierIntegral_gaussian (by simpa using Real.pi_pos),div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    Complex.one_cpow,one_mul, Complex.real_smul]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  field_simp
  ring

end A252486Research

namespace A252486Research

private theorem integrable_damp {A : ℝ} (hA : 0 < A) : Integrable (damp A) := by
  have h := integrable_exp_neg_mul_sq (b:=Real.pi/A^2) (by positivity)
  apply h.congr
  filter_upwards with t
  dsimp [damp]
  congr 1
  field_simp

/-- Integrate out the frequency variable of a Gaussian-damped characteristic function. -/
theorem gaussian_exchange {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) {A : ℝ} (hA : 0 < A) :
    (∫ t : ℝ, (∫ w, phase t (Z w) ∂μ) * (damp A t : ℂ)) =
      ∫ w, ((A*Real.exp        (-Real.pi*(A*Z w)^2) : ℝ) : ℂ) ∂μ := by
  let f : ℝ → Ω → ℂ := fun t w => phase t (Z w) * (damp A t : ℂ)
  have hmajor := (integrable_damp hA).comp_fst μ
  have hf : Integrable (Function.uncurry                f) (volume.prod μ) := by
    refine hmajor.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      dsimp [Function.uncurry,f,phase,damp]
      fun_prop
    · filter_upwards with p
      change ‖phase p.1 (Z p.2) * (damp A p.1 : ℂ)‖ ≤ damp A p.1
      have unit : ‖phase p.1 (Z p.2)‖ = 1 := by
        simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
      rw [norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (show 0 < damp A p.1 from Real.exp_pos            _)]
  simp_rw [← integral_mul_const]
  change (∫ t, ∫ w, f t w ∂μ) = _
  rw [integral_integral_swap hf]
  exact integral_congr_ae (Filter.Eventually.of_forall                           fun w => gaussian_transform A (Z w) hA)

end A252486Research

end

section

open MeasureTheory Set
open scoped unitInterval BigOperators

namespace A252486Research

theorem phase_add (t a b : ℝ) : phase t (a+b) = phase t a * phase t b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_sum {ι : Type*} (t : ℝ) (s : Finset ι) (f : ι → ℝ) :
    phase t (∑ i ∈ s, f i) = ∏ i ∈ s, phase t (f i) := by
  classical
  induction s using Finset.induction_on                   with
  | empty => simp [phase]
  | insert a s h ih => simp [Finset.sum_insert                 h, Finset.prod_insert                  h, phase_add, ih]

private theorem unit_interval_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ u : I, f (u:ℝ)) = ∫ u in (0:ℝ)..1, f u := by
  rw [integral_subtype measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num)]
  exact integral_Icc_eq_integral_Ioc

noncomputable def boxFrequency (c : SmallIndex → ℝ) (t : ℝ) : ℂ :=
  phase t (-1) * (∫ u in (0:ℝ)..1, phase t (u^6))^32 *
    ∏ j, ∫ u in (0:ℝ)..1, phase t ((c j*(1+u))^6)

theorem box_characteristic (c : SmallIndex → ℝ) (t : ℝ) :
    (∫ p : BoxPoint × I, phase t (((p.2:I):ℝ)^6 - residual c p.1)) = boxFrequency c t := by
  let B := fun u : I => phase t ((u:ℝ)^6)
  let S := fun j (u:I) => phase t ((c j*(1+(u:ℝ)))^6)
  have split (p : BoxPoint × I) :
      phase t (((p.2:I):ℝ)^6 - residual c p.1) = phase t (-1) *
        (((∏ i, B (p.1.1 i)) * (∏ j, S j (p.1.2 j))) * B p.2) := by
    have eq : ((p.2:I):ℝ)^6-residual c p.1 = -1 +
      (((∑ i, ((p.1.1 i : I):ℝ)^6) + ∑ j, (c j*(1+((p.1.2 j:I):ℝ)))^6) +
        ((p.2:I):ℝ)^6) := by unfold residual; ring
    rw [eq]
    simp only [phase_add,phase_sum,B,S]
  simp_rw [split]
  rw [integral_const_mul]
  erw [integral_prod_mul (μ:=volume) (ν:=volume)
    (fun w : BoxPoint => (∏ i, B (w.1 i)) * (∏ j, S j (w.2 j))) B,
    integral_prod_mul (μ:=volume) (ν:=volume) (fun w : Fin 31 → I => ∏ i, B (w i))
      (fun w : SmallIndex → I => ∏ j, S j (w j)),
    integral_fintype_prod_volume_eq_prod,integral_fintype_prod_volume_eq_prod]
  have hb : (∫ u : I, B u) = ∫ u in (0:ℝ)..1, phase t (u^6) :=
    unit_interval_integral (fun u => phase t (u^6))
  have hs (j : SmallIndex) : (∫ u : I, S j u) = ∫ u in (0:ℝ)..1, phase t ((c j*(1+u))^6) :=
    unit_interval_integral (fun u => phase t ((c j*(1+u))^6))
  simp only [hb,hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold boxFrequency
  ring

end A252486Research

namespace A252486Research

theorem damped_frequency_lower (c : SmallIndex → ℝ) (hc : ∀ j, c j ∈ Icc 0 (2/32:ℝ))
    (A : ℝ) (hA : 1 ≤ A) :
    (1/2:ℝ)^31*(Real.exp        (-Real.pi)/7) ≤
      (∫ t : ℝ, boxFrequency c t * (damp A t : ℂ)).re := by
  let Z := fun p : BoxPoint × I => ((p.2:I):ℝ)^6 - residual c p.1
  have hZ : Continuous Z := by dsimp [Z,residual]; fun_prop
  have h := gaussian_exchange (volume : Measure (BoxPoint × I)) Z hZ.measurable (show 0<A by linarith)
  simp_rw [← box_characteristic]
  rw [h]
  erw [integral_ofReal (𝕜 := ℂ),Complex.ofReal_re]
  let f := fun p : BoxPoint × I => A*Real.exp        (-Real.pi*(A*Z p)^2)
  have cf : Continuous f := by dsimp only [f]; fun_prop
  have fi : Integrable f := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change _ ≤ ∫ p, f p
  erw [integral_prod _ fi]
  apply (gaussian_box_mass c hc A hA).trans_eq
  apply integral_congr_ae
  filter_upwards with w
  dsimp [f,Z]
  have he (x:ℝ) : (A*(x^6-residual c w))^2 = (A*(residual c w-x^6))^2 := by ring
  simp_rw [he]
  exact (unit_interval_integral _).symm

end A252486Research

end

section

open MeasureTheory Set

namespace A252486Research

private theorem broad_unit (t : ℝ) : ‖broadIntegral t‖ ≤ 1 := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq
  · norm_num
  · intro x _
    change ‖Complex.exp           (Complex.I * ((2*Real.pi*t*x^6 : ℝ) : ℂ))‖ ≤ 1
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, le_refl]

set_option maxRecDepth 10000 in
theorem broad_cauchy_bound (t : ℝ) :
    (1+t^2)^2 * ‖broadIntegral t‖^32 ≤ 2^34 := by
  by_cases ht : 1 ≤ |t|
  · have h₁ := sixth_integral_decay t ht
    change ‖broadIntegral t‖ ≤ _ at h₁
    have hv := pow_le_pow_left₀ (norm_nonneg _) h₁ 32
    have hpos : 0 < |t| := by linarith
    rw [mul_pow, ← Real.rpow_mul_natCast                     hpos.le] at hv
    have hex : (-(6:ℝ)⁻¹)*32 ≤ -4 := by norm_num
    have hv' : ‖broadIntegral t‖^32 ≤ 2^32*(|t|^4)⁻¹ := by
      calc
        _ ≤ _ := hv
        _ ≤ 2^32*|t|^(-(4:ℝ)) := by gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_neg             hpos.le]; norm_num
    have hsq : 1 ≤ t^2 := by nlinarith [sq_abs t, sq_nonneg (|t|-1)]
    have hfac : (1+t^2)^2 ≤ 4*|t|^4 := by
      rw [show |t|^4 = (t^2)^2 by rw [←sq_abs t]; ring]
      nlinarith [sq_nonneg (t^2-1),mul_nonneg (sub_nonneg.mpr hsq) (by positivity : 0 ≤ t^2)]
    calc
      _ ≤ (4*|t|^4)*(2^32*(|t|^4)⁻¹) := mul_le_mul hfac hv' (by positivity) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero 4 hpos.ne'),mul_one]; norm_num
  · have hv := pow_le_one₀ (norm_nonneg _) (broad_unit t) (n:=32)
    have h₁ := abs_nonneg t
    have h₂ : t^2 ≤ 1 := by nlinarith [sq_abs t, mul_nonneg (by linarith : 0 ≤ 1-|t|) (by linarith : 0 ≤ 1+|t|)]
    calc
      _ ≤ (1+t^2)^2 * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (by positivity : 0 ≤ t^2)]
      _ ≤ _ := by norm_num

end A252486Research

namespace A252486Research

theorem gaussian_removal {H : ℝ → ℂ} (hH : Continuous H)
    (envelope : ∀ t, ‖H t‖ ≤ ‖broadIntegral t‖^32) {A : ℝ} (hA : 0 < A) :
    ‖(∫ t, H t) - ∫ t, H t * (damp A t : ℂ)‖ ≤ Real.pi^2*2^34/A^2 := by
  let K := fun t : ℝ => 2^34*(1+t^2)⁻¹
  have hK : Integrable K := integrable_inv_one_add_sq.const_mul _
  have control (t : ℝ) : (1+t^2)*‖H t‖ ≤ K t := by
    apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
    calc
      _ = (1+t^2)^2 * ‖H t‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (envelope t) (by positivity)).trans (broad_cauchy_bound t)
  have h₁ (t : ℝ) : ‖H t‖ ≤ K t := by
    exact (by nlinarith [mul_nonneg (sq_nonneg t) (norm_nonneg (H t))] : ‖H t‖ ≤ (1+t^2)*‖H t‖).trans (control t)
  have h₂ (t : ℝ) : 0 ≤ damp A t ∧ damp A t ≤ 1 := by
    refine ⟨(Real.exp_pos            _).le, Real.exp_le_one_iff.mpr                   ?_⟩
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le           (sq_nonneg (t/A))]
  have hi := hK.mono' hH.aestronglyMeasurable (Filter.Eventually.of_forall                           h₁)
  have hj : Integrable (fun t => H t * (damp A t : ℂ)) :=
    hK.mono' (by apply Continuous.aestronglyMeasurable; unfold damp; fun_prop) (by
      filter_upwards with t
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h₂ t).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h₂ t).2).trans (h₁ t))
  rw [← integral_sub hi hj]
  calc
    _ ≤ ∫ t, (Real.pi/A^2)*K t := by
      apply norm_integral_le_of_norm_le (hK.const_mul _)
      filter_upwards with t
      rw [← mul_one_sub, norm_mul]
      have hn : ‖(1:ℂ)-(damp A t:ℂ)‖ = 1-damp A t := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (h₂ t).2)]
      rw [hn]
      have hs : 1-damp A t ≤ Real.pi*(t/A)^2 := by
        have := Real.add_one_le_exp                   (-Real.pi*(t/A)^2)
        dsimp [damp]; linarith
      calc
        _ ≤ ‖H t‖ * (Real.pi*(t/A)^2) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
        _ = Real.pi/A^2*(t^2*‖H t‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [control t,norm_nonneg (H t)]) (by positivity)
    _ = _ := by simp only [K,integral_const_mul,integral_univ_inv_one_add_sq]; ring

end A252486Research

end

section

open MeasureTheory Set

namespace A252486Research

private theorem broad_phase_eq (t x : ℝ) :
    phase t (x^6) = sixthPhase (2*Real.pi*t) x := by
  unfold phase sixthPhase
  congr 1
  push_cast
  ring

private theorem phase_unit (t z : ℝ) : ‖phase t z‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem box_envelope (c : SmallIndex → ℝ) (t : ℝ) :
    ‖boxFrequency c t‖ ≤ ‖broadIntegral t‖^32 := by
  unfold boxFrequency broadIntegral
  simp_rw [broad_phase_eq]
  rw [norm_mul, norm_mul,phase_unit,one_mul,norm_pow,norm_prod]
  apply mul_le_of_le_one_right (by positivity)
  apply Finset.prod_le_one                  (fun _ _ => norm_nonneg _)
  intro j _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq
  · norm_num
  · intro u _
    rw [← broad_phase_eq, phase_unit]

private theorem box_continuous (c : SmallIndex → ℝ) : Continuous (boxFrequency c) := by
  unfold boxFrequency phase
  fun_prop

theorem box_integral_positive (c : SmallIndex → ℝ)
    (hc : ∀ j, c j ∈ Icc 0 (2/32:ℝ)) :
    (2:ℝ)^(-41:ℤ) < (∫ t : ℝ, boxFrequency c t).re := by
  let A : ℝ := 2^200
  have hA : 1 ≤ A := by dsimp [A]; norm_num
  have h₁ := damped_frequency_lower c hc A hA
  have h₂ := gaussian_removal (box_continuous c) (box_envelope c) (show 0<A by linarith [hA])
  have h₃ := Complex.abs_re_le_norm                      ((∫ t : ℝ, boxFrequency c t) - ∫ t : ℝ, boxFrequency c t * (damp A t : ℂ))
  rw [Complex.sub_re] at h₃
  have hπ : Real.exp        Real.pi < 81 := by
    calc
      _ < Real.exp        4 := Real.exp_lt_exp.mpr               Real.pi_lt_four              
      _ = (Real.exp        1)^4 := by simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul                1 4
      _ < 3^4 := pow_lt_pow_left₀ Real.exp_one_lt_three                     (Real.exp_pos            _).le (by decide)
      _ = _ := by norm_num
  have hneg : (1:ℝ)/81 < Real.exp        (-Real.pi) := by
    rw [Real.exp_neg, ←one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos            _) hπ
  have herr : Real.pi^2*2^34/A^2 < (2:ℝ)^(-54:ℤ) := by
    have hp : Real.pi^2 < 16 := calc
      _ < (4:ℝ)^2 := pow_lt_pow_left₀ Real.pi_lt_four               Real.pi_pos.le           (by decide)
      _ = _ := by norm_num
    calc
      _ ≤ 16*2^34/A^2 := by gcongr
      _ < _ := by norm_num [A]
  have hl : (2:ℝ)^(-41:ℤ) + (2:ℝ)^(-54:ℤ) < (1/2:ℝ)^31*(Real.exp        (-Real.pi)/7) := by
    calc
      _ < (1/2:ℝ)^31*((1/81)/7) := by norm_num
      _ ≤ _ := by gcongr
  have hdiff : -(Real.pi^2*2^34/A^2) ≤
      (∫ t : ℝ, boxFrequency c t).re - (∫ t : ℝ, boxFrequency c t * (damp A t : ℂ)).re :=
    (abs_le.mp (h₃.trans h₂)).1
  have hlo : (2:ℝ)^(-41:ℤ) + (2:ℝ)^(-54:ℤ) <
      (∫ t : ℝ, boxFrequency c t * (damp A t : ℂ)).re := hl.trans_le h₁
  have hstep : (∫ t : ℝ, boxFrequency c t * (damp A t : ℂ)).re - (2:ℝ)^(-54:ℤ) <
      (∫ t : ℝ, boxFrequency c t).re := by
    have : -(2:ℝ)^(-54:ℤ) <
        (∫ t : ℝ, boxFrequency c t).re - (∫ t : ℝ, boxFrequency c t * (damp A t : ℂ)).re :=
      (neg_lt_neg herr).trans_le hdiff
    linarith
  linarith

end A252486Research

end

section

open MeasureTheory Set
open scoped BigOperators

namespace A252486Research

private noncomputable def coeff (P : ℕ) (j : SmallIndex) : ℝ :=
  (dyadicWidth P j.1 : ℝ)/P

private theorem small_change (P X : ℕ) (hp : 0 < P) (hx : 0 < X) (t : ℝ) :
    smallIntegral P X t = ∫ u in (0:ℝ)..1, phase t (((X:ℝ)/P*(1+u))^6) := by
  have eq (u:ℝ) : phase t (((X:ℝ)/P*(1+u))^6) =
      phase6 (t/(P:ℝ)^6) ((X:ℝ)*u+X) := by
    unfold phase phase6
    congr 1
    push_cast
    have hp' : (P:ℂ)≠0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_add _ (by exact_mod_cast hx.ne' : (X:ℝ)≠0)]
  simp only [mul_zero,mul_one,zero_add]
  rw [show (X:ℝ)+X=2*X by ring, Complex.real_smul, Complex.ofReal_inv]
  dsimp [smallIntegral]
  ring

theorem arch_factor_positive {P : ℕ} (hp : 2^7730 ≤ P) :
    (2:ℝ)^(-41:ℤ) < (∫ t : ℝ, archFactor P t).re := by
  have hp' : 0 < P := (pow_pos (by decide) _).trans_le hp
  have hcoeff (j : SmallIndex) : coeff P j ∈ Icc 0 (2/32:ℝ) := by
    unfold coeff
    constructor
    · positivity
    · apply (div_le_div_iff₀ (by exact_mod_cast hp') (by norm_num)).mpr
      have h := binary_size_upper P j.1
      rw [mul_comm] at h
      exact_mod_cast (by omega : dyadicWidth P j.1 * 32 ≤ 2 * P)
  have heq (t : ℝ) : archFactor P t = boxFrequency (coeff P) t := by
    unfold archFactor boxFrequency
    rw [Fintype.prod_sum_type]
    simp only [slotIntegral,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hsign : charE (-t) = phase t (-1) := by unfold charE phase; congr 1; push_cast; ring
    have hb : broadIntegral t = ∫ u in (0:ℝ)..1, phase t (u^6) := by
      apply intervalIntegral.integral_congr
      intro u _
      unfold phase sixthPhase
      congr 1; push_cast; ring
    rw [hsign,hb,mul_assoc]
    congr 2
    apply Finset.prod_congr                 rfl
    intro j _
    exact small_change _ _ hp' ((pow_pos (by decide) _).trans_le (binary_lower hp j.1.isLt)) t
  simp_rw [heq]
  exact box_integral_positive _ hcoeff

end A252486Research

end

section

open MeasureTheory Set
open scoped BigOperators

namespace A252486Research

theorem frequency_tail {H : ℝ → ℂ} (hc : Continuous H)
    (he : ∀ t, ‖H t‖ ≤ ‖broadIntegral t‖^32) (T : ℝ) (hT : 0 < T) :
    ‖(∫ t, H t) - (∫ t in -T..T, H t)‖ ≤ 2^34*Real.pi/T^2 := by
  let K := fun t : ℝ => 2^34*(1+t^2)⁻¹
  let s := Ioc (-T) T
  have hK : Integrable K := integrable_inv_one_add_sq.const_mul _
  have control (t : ℝ) : (1+t^2)*‖H t‖ ≤ K t := by
    apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
    calc
      _ = (1+t^2)^2*‖H t‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (he t) (by positivity)).trans (broad_cauchy_bound t)
  have hi : Integrable H := hK.mono' hc.aestronglyMeasurable (by
    filter_upwards with t
    nlinarith [control t,mul_nonneg (sq_nonneg t) (norm_nonneg (H t))])
  rw [intervalIntegral.integral_of_le (by linarith)]
  have eq := integral_add_compl (f:=H) (s:=s) measurableSet_Ioc hi
  change ‖(∫ t, H t) - ∫ t in s, H t‖ ≤ _
  rw [← eq,add_sub_cancel_left]
  calc
    _ ≤ ∫ t in sᶜ, K t/T^2 := by
      apply norm_integral_le_of_norm_le ((hK.div_const _).integrableOn)
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.compl : MeasurableSet sᶜ)] with t ht
      apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
      have ht' : t ≤ -T ∨ T < t := by
        by_cases hl : t ≤ -T
        · exact Or.inl hl
        · exact Or.inr (lt_of_not_ge fun hu => ht ⟨lt_of_not_ge hl,hu⟩)
      have hsq : T^2 ≤ t^2 := by
        rcases ht' with h | h
        · nlinarith [mul_nonneg (show 0 ≤ -T-t by linarith) (show 0 ≤ T-t by linarith)]
        · exact pow_le_pow_left₀ hT.le h.le 2
      calc
        _ ≤ ‖H t‖*(1+t^2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = _ := mul_comm ..
        _ ≤ _ := control t
    _ ≤ ∫ t, K t/T^2 := setIntegral_le_integral (hK.div_const _) (Filter.Eventually.of_forall                           fun t =>
      by dsimp [K]; positivity)
    _ = _ := by simp [K,integral_div,integral_const_mul,integral_univ_inv_one_add_sq]

theorem arch_factor_truncated {P : ℕ} (hp : 2^7730 ≤ P) :
    (2:ℝ)^(-42:ℤ) < ‖∫ t in -(2^45 : ℝ)..2^45, archFactor P t‖ := by
  have he (t : ℝ) : ‖archFactor P t‖ ≤ ‖broadIntegral t‖^32 := by
    unfold archFactor
    rw [norm_mul,norm_prod,Fintype.prod_sum_type]
    simp only [slotIntegral,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hu : ‖charE (-t)‖ = 1 := by simp [charE,Complex.norm_exp,Complex.mul_re]
    rw [hu,one_mul]
    apply mul_le_of_le_one_right (by positivity)
    exact Finset.prod_le_one                  (fun _ _ => norm_nonneg _) (fun j _ => slot_integral_norm P t (.inr j))
  have h := frequency_tail (arch_continuous P) he ((2:ℝ)^45) (by positivity)
  have small : (2:ℝ)^34*Real.pi/((2:ℝ)^45)^2 < (2:ℝ)^(-43:ℤ) := by
    calc
      _ ≤ (2:ℝ)^34*4/((2:ℝ)^45)^2 := by gcongr; exact Real.pi_lt_four.le
      _ < _ := by norm_num
  have hreal := (arch_factor_positive hp).trans_le (Complex.re_le_norm                  _)
  have hnorm := norm_sub_norm_le (∫ t : ℝ, archFactor P t) (∫ t in -(2^45 : ℝ)..2^45, archFactor P t)
  have collect {a b d e f x : ℝ} (ha : f < a) (hs : d < e) (hn : a-b ≤ d) (hx : x+e < f) :
      x < b := by linarith
  exact collect hreal small (hnorm.trans h) (by norm_num)

end A252486Research

end

section

open Finset MeasureTheory
open scoped BigOperators

namespace A252486Research

theorem sum_centers_reduced {A : Type*} [AddCommMonoid A] (Q : ℕ) (f : ℕ → ℕ → A) :
    ∑ p ∈ centers Q, f p.1 p.2 = ∑ q ∈ Icc 1 Q, ∑ a ∈ reducedNums q, f q a := by
  unfold centers
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro q hq
  rw [← sum_filter]
  congr 1
  ext a
  simp only [reducedNums,mem_filter,mem_range]
  have h := (mem_Icc.mp hq).2
  omega

theorem arithFactor_close (P Q : ℕ) (hp : 0<Q) :
    ‖(∑ p ∈ centers Q, arithFactor P p.1 p.2)-1‖ ≤ 2/3 := by
  rw [sum_centers_reduced]
  have h := truncated_series_near_one (Icc 1 Q) (Finset.mem_Icc.mpr              ⟨by decide,hp⟩) (by intro q hq; exact (mem_Icc.mp hq).1)
    (fun q a => charE (-(P:ℝ)^6*(a:ℝ)/q)) (by intro q a; exact (Complex.norm_exp_I_mul_ofReal                             _).le)
    (by simp [charE])
  simpa only [arithFactor,mul_comm (charE _) ((sixthB _ _)^64)] using h

theorem arithFactor_norm_lower (P Q : ℕ) (hp : 0<Q) :
    1/3 ≤ ‖∑ p ∈ centers Q, arithFactor P p.1 p.2‖ := by
  have h := norm_sub_norm_le (1:ℂ) (∑ p ∈ centers Q, arithFactor P p.1 p.2)
  rw [norm_one,norm_sub_rev] at h
  linarith [arithFactor_close P Q hp]

set_option maxRecDepth 13184 in
set_option maxHeartbeats 1500000 in
theorem core_mass_accurate {P : ℕ} (hp : 2^7730 ≤ P) :
    ‖coreMass P (2^105) (2^45) -
      (∑ p ∈ centers (2^105), arithFactor P p.1 p.2)*
      (∫ t in -(2:ℝ)^45..2^45,archFactor P t)‖ ≤ (2:ℝ)^(-65:ℤ) := by
  apply (core_mass_error hp (2^105) (2^45) (by positivity)).trans
  have hq : ((2 ^ 105 : ℕ) : ℝ) = (2 : ℝ) ^ 105 := by norm_cast
  rw [hq]
  have h1 : (3 : ℝ) + 24 * (2 : ℝ)^45 ≤ (2 : ℝ)^5 * (2 : ℝ)^45 := by norm_num
  have h2 : ((2 : ℝ)^105)^2 * (64 * ((2 : ℝ)^105 * ((2 : ℝ)^5 * (2 : ℝ)^45) / (2 : ℝ)^482) * (2 * (2 : ℝ)^45)) =
      (2 : ℝ)^(-65 : ℤ) := by
    have num : ((2 : ℝ)^105)^2 * ((2 : ℝ)^6 * ((2 : ℝ)^105 * ((2 : ℝ)^5 * (2 : ℝ)^45)) * (2 * (2 : ℝ)^45)) =
        (2 : ℝ)^417 := by
      rw [show (2 : ℝ) * (2 : ℝ)^45 = (2 : ℝ)^1 * (2 : ℝ)^45 by ring]
      simp only [← pow_mul, ← pow_add]
    rw [show (64 : ℝ) = (2 : ℝ)^6 by norm_num,
        show ((2 : ℝ)^105)^2 * ((2 : ℝ)^6 * ((2 : ℝ)^105 * ((2 : ℝ)^5 * (2 : ℝ)^45) / (2 : ℝ)^482) * (2 * (2 : ℝ)^45)) =
          (2 : ℝ)^417 / (2 : ℝ)^482 by rw [← num]; ring,
        show (2 : ℝ)^482 = (2 : ℝ)^417 * (2 : ℝ)^65 by rw [← pow_add],
        zpow_neg]
    norm_cast
    field_simp
    push_cast
    rfl
  calc
    _ ≤ ((2 : ℝ)^105)^2 * (64 * ((2 : ℝ)^105 * ((2 : ℝ)^5 * (2 : ℝ)^45) / (2 : ℝ)^482) * (2 * (2 : ℝ)^45)) := by
      gcongr
    _ = (2 : ℝ)^(-65 : ℤ) := h2

theorem majorCut_bounds {P : ℕ} (hp : 2^7730≤P) :
    2^105*2^45 ≤ 2^(7*P.log2/8) ∧ (2^(7*P.log2/8))^8 ≤ P^7 := by
  have hpos : 0<P := (pow_pos (by decide) _).trans_le hp
  have he := (Nat.le_log2           hpos.ne').mpr hp
  constructor
  · rw [← pow_add]
    apply Nat.pow_le_pow_right                    (by decide)
    omega
  · rw [← pow_mul]
    calc 2^(7*P.log2/8*8) ≤ 2^(7*P.log2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^P.log2)^7 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ P^7 := Nat.pow_le_pow_left (Nat.log2_self_le hpos.ne') 7

private theorem noise_bound {P H : ℝ} (hH : 1≤H) (hP : H^8≤P^7) :
    4*H^3*(51*H/P)^32 ≤ 4*51^32/P := by
  have h0 : 0<H := zero_lt_one.trans_le hH
  have hP7 : 0<P^7 := (pow_pos h0 8).trans_le hP
  have p0 : 0<P := by
    by_contra! h
    have : P^7 ≤ 0 := (by decide : Odd 7).pow_nonpos_iff.mpr h
    linarith
  have hHP : H ≤ P := by
    have h8 : H^7 ≤ H^8 := pow_le_pow_right₀ hH (by decide)
    exact le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) p0.le (h8.trans hP)
  have h32 : H^32 ≤ P^28 := by
    have := pow_le_pow_left₀ (by positivity : 0≤H^8) hP 4
    linarith [show (H^8)^4 = H^32 by ring, show (P^7)^4 = P^28 by ring]
  have h3 : H^3 ≤ P^3 := pow_le_pow_left₀ h0.le hHP 3
  apply (le_div_iff₀ p0).mpr
  have eq : 4*H^3*(51*H/P)^32*P = 4*51^32*(H^3*H^32)/P^31 := by field_simp
  rw [eq, div_le_iff₀ (pow_pos p0 31)]
  calc 4*51^32*(H^3*H^32) ≤ 4*51^32*(P^3*P^28) := by gcongr
    _ = 4*51^32*P^31 := by ring

set_option maxRecDepth 13184 in
set_option maxHeartbeats 1500000 in
theorem outer_arithmetic {P H : ℝ} (hlo : (2:ℝ)^105*2^45≤H) (hP : H^8≤P^7) (hP0 : (2:ℝ)^300 ≤ P) :
    2^32*(2^33*(2^72/((2:ℝ)^105)^2) + 2^32*((2:ℝ)^45)^(-(13:ℝ)/3)*2^9 +
      4*H^3*(51*H/P)^32) ≤ (2:ℝ)^(-68:ℤ) := by
  have hh : (1:ℝ)≤H := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num) : (1:ℝ)≤2^105) (one_le_pow₀ (by norm_num))).trans hlo
  have herr := (noise_bound hh hP).trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hP0)
  have hT : ((2:ℝ)^45)^(-(13:ℝ)/3) = (2:ℝ)^(-195:ℤ) := by
    rw [show (2:ℝ)^45 = (2:ℝ)^(45:ℝ) by norm_cast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hT]
  have h51 : (51 : ℝ)^32 ≤ ((2 : ℝ)^6)^32 := pow_le_pow_left₀ (by norm_num) (by norm_num) 32
  have t1 : (2 : ℝ)^32 * (2^33 * (2^72 / ((2 : ℝ)^105)^2)) ≤ (2 : ℝ)^(-70 : ℤ) := by
    rw [zpow_neg]; field_simp; norm_cast
  have t2 : (2 : ℝ)^32 * (2^32 * (2 : ℝ)^(-195 : ℤ) * 2^9) ≤ (2 : ℝ)^(-70 : ℤ) := by
    rw [zpow_neg, zpow_neg]; field_simp; norm_cast
  have t3 : (2 : ℝ)^32 * (4 * (51 : ℝ)^32 / (2 : ℝ)^300) ≤ (2 : ℝ)^(-70 : ℤ) := by
    calc (2 : ℝ)^32 * (4 * (51 : ℝ)^32 / (2 : ℝ)^300)
        ≤ (2 : ℝ)^32 * (4 * ((2 : ℝ)^6)^32 / (2 : ℝ)^300) := by gcongr
      _ = (2 : ℝ)^(-74 : ℤ) := by
          have num : (2 : ℝ)^32 * ((2 : ℝ)^2 * (2 : ℝ)^(6 * 32)) = (2 : ℝ)^226 := by
            simp only [← pow_add]
          rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, ← pow_mul,
              show (2 : ℝ)^32 * ((2 : ℝ)^2 * (2 : ℝ)^(6 * 32) / (2 : ℝ)^300) =
                (2 : ℝ)^226 / (2 : ℝ)^300 by rw [← num]; ring,
              show (2 : ℝ)^300 = (2 : ℝ)^226 * (2 : ℝ)^74 by rw [← pow_add],
              zpow_neg]
          norm_cast
          field_simp
          push_cast
          ring
      _ ≤ (2 : ℝ)^(-70 : ℤ) := by
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide)
  calc
    _ ≤ (2 : ℝ)^32 * (2^33 * (2^72 / ((2 : ℝ)^105)^2) + 2^32 * (2 : ℝ)^(-195 : ℤ) * 2^9 +
        4 * (51 : ℝ)^32 / (2 : ℝ)^300) := by gcongr
    _ = (2 : ℝ)^32 * (2^33 * (2^72 / ((2 : ℝ)^105)^2)) +
        (2 : ℝ)^32 * (2^32 * (2 : ℝ)^(-195 : ℤ) * 2^9) +
        (2 : ℝ)^32 * (4 * (51 : ℝ)^32 / (2 : ℝ)^300) := by ring
    _ ≤ (2 : ℝ)^(-70 : ℤ) + (2 : ℝ)^(-70 : ℤ) + (2 : ℝ)^(-70 : ℤ) := by linarith
    _ ≤ (2 : ℝ)^(-68 : ℤ) := by norm_num

theorem core_mass_norm {P : ℕ} (hp : 2^7730 ≤ P) :
    (2:ℝ)^(-44:ℤ) < ‖coreMass P (2^105) (2^45)‖ := by
  have ha := arithFactor_norm_lower P (2^105) (by positivity)
  have hb := arch_factor_truncated hp
  have h := norm_sub_norm_le
    ((∑ p ∈ centers (2^105), arithFactor P p.1 p.2)*(∫ t in -(2:ℝ)^45..2^45,archFactor P t))
    (coreMass P (2^105) (2^45))
  rw [norm_mul,norm_sub_rev] at h
  have h₁ := (mul_le_mul ha hb.le (by positivity) (norm_nonneg _))
  have h₂ := core_mass_accurate hp
  have hx : (2:ℝ)^(-44:ℤ) + 2^(-65:ℤ) < 1/3*2^(-42:ℤ) := by norm_num
  exact (lt_of_add_lt_add_right (hx.trans_le (h₁.trans ((sub_le_iff_le_add.mp (h.trans h₂)).trans_eq (add_comm ..)))) )
end A252486Research

end

section

open MeasureTheory Set Finset

namespace A252486Research

noncomputable def arcCenter (p : ℕ × ℕ) : ℝ := (p.2:ℝ)/p.1
noncomputable def arcRadius (η : ℝ) (p : ℕ × ℕ) : ℝ := η/p.1
def majorArc (η : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  Set.Ioc (arcCenter p-arcRadius η p) (arcCenter p+arcRadius η p)
def majorSet (H : ℕ) (η : ℝ) : Set ℝ := ⋃ p ∈ centers H, majorArc η p
noncomputable def startPeriod (H : ℕ) : ℝ := -(1/(2*(H:ℝ)))

theorem center_info {H : ℕ} {p : ℕ × ℕ} (hp : p ∈ centers H) :
    0 < p.1 ∧ p.1 ≤ H ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp                 hp
  exact ⟨(mem_Icc.mp (mem_product.mp h1).1).1, (mem_Icc.mp (mem_product.mp h1).1).2,h2⟩

private theorem fractions_unique {a q b r : ℕ} (hq : 0<q) (aq : a.Coprime q)
    (br : b.Coprime r) (h : a*r=b*q) : q=r ∧ a=b := by
  have d1 : q ∣ r := aq.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _)
  have d2 : r ∣ q := br.symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm d1 d2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq h⟩

theorem center_separation {H : ℕ} {p p' : ℕ × ℕ} (hp : p∈centers H) (hp' : p'∈centers H)
    (hne : p≠p') :
    1 ≤ |arcCenter p-arcCenter p'| * (p.1:ℝ)*p'.1 := by
  obtain ⟨pq,_,_,pr⟩ := center_info hp
  obtain ⟨p'q,_,_,p'r⟩ := center_info hp'
  have neq : p.2*p'.1 ≠ p'.2*p.1 := by
    intro h
    obtain ⟨e1,e2⟩ := fractions_unique pq pr p'r h
    exact hne (Prod.ext e1 e2)
  have eqv : (arcCenter p-arcCenter p')*(p.1:ℝ)*p'.1 =
      (p.2*p'.1:ℕ)-(p'.2*p.1:ℕ) := by
    dsimp [arcCenter]; push_cast
    have h1 : (p.1:ℝ)≠0 := by exact_mod_cast pq.ne'
    have h2 : (p'.1:ℝ)≠0 := by exact_mod_cast p'q.ne'
    field_simp
  have hh := congrArg (fun x:ℝ => |x|) eqv
  simp only [abs_mul, Nat.abs_cast] at hh
  rw [hh]
  rcases lt_or_gt_of_ne neq with e|e
  · have step : ((p.2*p'.1:ℕ):ℝ)+1 ≤ (p'.2*p.1:ℕ) := by exact_mod_cast e
    rw [abs_of_nonpos (by linarith : ((p.2*p'.1:ℕ):ℝ)-(p'.2*p.1:ℕ)≤0)]
    linarith
  · have step : ((p'.2*p.1:ℕ):ℝ)+1 ≤ (p.2*p'.1:ℕ) := by exact_mod_cast e
    rw [abs_of_nonneg (by linarith : 0≤((p.2*p'.1:ℕ):ℝ)-(p'.2*p.1:ℕ))]
    linarith

theorem arcs_disjoint {H : ℕ} {η : ℝ} (hη : 0≤η) (hsize : 2*(H:ℝ)*η<1) :
    (centers H : Set (ℕ × ℕ)).PairwiseDisjoint (majorArc η) := by
  intro p hp z hz hpz
  obtain ⟨p0,pH,_,_⟩ := center_info hp
  obtain ⟨z0,zH,_,_⟩ := center_info hz
  change Disjoint (majorArc η p) (majorArc η z)
  rw [Set.disjoint_left]
  intro x hx hy
  have d := center_separation hp hz hpz
  have bound : |arcCenter p-arcCenter z| ≤ arcRadius η p+arcRadius η z :=
    abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have bnd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg               p.1)) (Nat.cast_nonneg               z.1)
  have hpr : (p.1:ℝ)≠0 := by exact_mod_cast p0.ne'
  have hzr : (z.1:ℝ)≠0 := by exact_mod_cast z0.ne'
  have ar : (arcRadius η p+arcRadius η z)*(p.1:ℝ)*z.1 = η*(p.1+z.1:ℝ) := by
    dsimp [arcRadius]; field_simp; ring
  rw [ar] at bnd
  have pl : (p.1:ℝ) ≤ H := by exact_mod_cast pH
  have zl : (z.1:ℝ) ≤ H := by exact_mod_cast zH
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add pl zl) hη]


theorem arc_in_period {H : ℕ} {η : ℝ} (hη : 0≤η) (hs : 2*(H:ℝ)*η<1)
    {p : ℕ×ℕ} (hp : p ∈ centers H) :
    majorArc η p ⊆ Set.Ioc (startPeriod H) (startPeriod H+1) := by
  obtain ⟨q0,qH,aq,_⟩ := center_info hp
  have qp : 0 < (p.1:ℝ) := by exact_mod_cast q0
  have Hp : 0 < (H:ℝ) := by exact_mod_cast q0.trans_le qH
  have hq : (1:ℝ) ≤ p.1 := by exact_mod_cast q0
  have overs : η ≤ 1/(2*(H:ℝ)) := by apply (le_div_iff₀ (by positivity)).mpr; nlinarith
  have rad : arcRadius η p ≤ 1/(2*(H:ℝ)) :=
    (div_le_self hη hq).trans overs
  have d : 1/(H:ℝ) ≤ 1/(p.1:ℝ) :=
    one_div_le_one_div_of_le qp (by exact_mod_cast qH)
  have base : arcCenter p ≤ 1-1/(p.1:ℝ) := by
    have hbound : (p.2:ℝ)+1 ≤ p.1 := by exact_mod_cast aq
    apply (div_le_iff₀ qp).mpr
    rw [sub_mul, div_mul_cancel₀ _ qp.ne']; linarith
  have ratio : 1/(H:ℝ)=2*(1/(2*(H:ℝ))) := by field_simp
  have z : 0≤arcCenter p := by dsimp [arcCenter]; positivity
  intro x hx
  dsimp only [startPeriod]
  constructor
  · linarith [hx.1]
  · linarith [hx.2]

theorem scaled_arc_integral (f : ℝ → ℂ) (L : ℝ) (hL : 0<L) {η : ℝ} (hη : 0≤η)
    (p : ℕ × ℕ) :
    (L:ℂ)*(∫ x in majorArc η p, f x) =
      ∫ t in -(L*arcRadius η p)..L*arcRadius η p, f (arcCenter p+t/L) := by
  have hr : 0≤arcRadius η p := div_nonneg hη (Nat.cast_nonneg               _)
  rw [majorArc, ← intervalIntegral.integral_of_le (by linarith : arcCenter p-arcRadius η p ≤
    arcCenter p+arcRadius η p)]
  have H := intervalIntegral.integral_comp_mul_add (a:=-(L*arcRadius η p)) (b:=L*arcRadius η p)
    f (inv_ne_zero hL.ne') (arcCenter p)
  have h1 : L⁻¹ * -(L*arcRadius η p) + arcCenter p = arcCenter p-arcRadius η p := by field_simp; ring
  have h2 : L⁻¹ * (L*arcRadius η p) + arcCenter p = arcCenter p+arcRadius η p := by field_simp; ring
  rw [h1,h2,inv_inv,Complex.real_smul] at H
  rw [← H]
  apply intervalIntegral.integral_congr
  intro t _; dsimp only; congr 1; rw [div_eq_inv_mul,add_comm]

theorem scaled_major_integral (f : ℝ → ℂ) (hf : Continuous f) (L : ℝ) (hL : 0<L)
    {H : ℕ} {η : ℝ} (hη : 0≤η) (hs : 2*(H:ℝ)*η<1) :
    (L:ℂ)*(∫ x in majorSet H η, f x) = ∑ p ∈ centers H,
      ∫ t in -(L*arcRadius η p)..L*arcRadius η p, f (arcCenter p+t/L) := by
  rw [majorSet, integral_biUnion_finset (μ:=volume) (s:=majorArc η) (centers H) (fun _ _ => measurableSet_Ioc)
    (arcs_disjoint hη hs) (fun p _ => (hf.intervalIntegrable _ _).1), mul_sum]
  exact sum_congr rfl fun p _ => scaled_arc_integral f L hL hη p


end A252486Research

end

section

open MeasureTheory Set Finset

namespace A252486Research

def minorSet (H : ℕ) (η : ℝ) : Set ℝ :=
  Ioc (startPeriod H) (startPeriod H+1) \ majorSet H η

theorem measurable_majorSet (H : ℕ) (η : ℝ) : MeasurableSet (majorSet H η) := by
  exact (centers H).finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_Ioc)

theorem measurable_minorSet (H : ℕ) (η : ℝ) : MeasurableSet (minorSet H η) :=
  measurableSet_Ioc.diff (measurable_majorSet _ _)

/-- A reduced rational with a small approximation error lies on a registered arc,
including at the ends of the shifted fundamental period. -/
theorem minor_separated {H : ℕ} (hH : 0 < H) {δ : ℝ} (hd : 0 < δ)
    (hsmall : δ < 1/(2*(H:ℝ))) {α : ℝ} (hα : α ∈ minorSet H (2*δ))
    (r : ℚ) (hq : r.den ≤ H) : δ < |(r.den:ℝ)*α-(r.num:ℝ)| := by
  by_contra! he
  have qpos : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have Hpos : 0 < (H : ℝ) := by exact_mod_cast hH
  have hq' : (r.den:ℝ) ≤ H := by exact_mod_cast hq
  have qone : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.den_pos
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  obtain ⟨ht,hn⟩ := hα
  obtain ⟨ha,hb⟩ := ht
  change -(1/(2*(H:ℝ))) < α at ha
  change α ≤ -(1/(2*(H:ℝ)))+1 at hb
  have smallhalf : 1/(2*(H:ℝ)) ≤ 1/2 := by gcongr; linarith
  have halfq : (r.den:ℝ)*(1/(2*(H:ℝ))) ≤ 1/2 := by
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have qfrac : 1/(2*(H:ℝ)) ≤ (r.den:ℝ)*(1/(2*(H:ℝ))) := by
    exact le_mul_of_one_le_left (by positivity) qone
  obtain ⟨hlo,hhi⟩ := abs_le.mp he
  have num0 : 0 ≤ r.num := by
    by_contra! hh
    have hh' : (r.num:ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    nlinarith [mul_lt_mul_of_pos_left ha qpos]
  have numq : (r.num:ℝ) < r.den := by nlinarith [mul_le_mul_of_nonneg_left hb qpos.le]
  let a := r.num.natAbs
  have acast : (a:ℤ) = r.num := (Int.eq_natAbs_of_nonneg num0).symm
  have areal : (a:ℝ) = r.num := by exact_mod_cast acast
  have aq : a < r.den := by exact_mod_cast (areal.trans_lt numq)
  have mem : (r.den,a) ∈ centers H := by
    refine Finset.mem_filter.mpr                 ⟨Finset.mem_product.mpr                  ⟨Finset.mem_Icc.mpr              ⟨r.den_pos,hq⟩,
      Finset.mem_range.mpr                (aq.trans_le hq)⟩,aq,r.reduced⟩
  apply hn
  refine Set.mem_iUnion.mpr              ⟨(r.den,a), Set.mem_iUnion.mpr              ⟨mem,?_⟩⟩
  change (a:ℝ)/r.den-2*δ/r.den < α ∧ α ≤ (a:ℝ)/r.den+2*δ/r.den
  rw [← sub_div, ← add_div,div_lt_iff₀ qpos,le_div_iff₀ qpos,areal]
  constructor <;> nlinarith

end A252486Research

namespace A252486Research

theorem period_split {H : ℕ} {η : ℝ} (hη : 0 ≤ η) (hs : 2*(H:ℝ)*η < 1)
    (P : ℕ) :
    (∫ u in startPeriod H..startPeriod H+1, normalizedIntegrand P u) =
      (∫ u in majorSet H η, normalizedIntegrand P u) +
        ∫ u in minorSet H η, normalizedIntegrand P u := by
  have sub : majorSet H η ⊆ Ioc (startPeriod H) (startPeriod H+1) := by
    intro x hx
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp              hx
    obtain ⟨hmem,ha⟩ := Set.mem_iUnion.mp              hp
    exact arc_in_period hη hs hmem ha
  rw [intervalIntegral.integral_of_le (by linarith),minorSet,
    setIntegral_sdiff (measurable_majorSet H η)
      ((normalized_continuous P).intervalIntegrable _ _).1 sub]
  abel

end A252486Research

end

section

open MeasureTheory

namespace A252486Research

/-- Both the Dirichlet error and twice that error give separated arcs in the chosen period. -/
theorem final_arc_parameters {P : ℕ} (hp : 2^7730 ≤ P) :
    let H : ℕ := 2^(7*P.log2/8)
    let δ : ℝ := (H:ℝ)/(P:ℝ)^6
    0 < H ∧ 0 < δ ∧ δ < 1/(2*(H:ℝ)) ∧ 2*(H:ℝ)*(2*δ)<1 := by
  dsimp only
  let H : ℕ := 2^(7*P.log2/8)
  have hH : 0 < H := pow_pos (by decide) _
  have hP₀ : 8 ≤ P := (Nat.pow_le_pow_right                    (by decide : 0<2) (by decide : 3≤7730)).trans hp
  have hP : 8 ≤ (P:ℝ) := by exact_mod_cast hP₀
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have h₂ : (H:ℝ)^8 ≤ (P:ℝ)^7 := by exact_mod_cast (majorCut_bounds hp).2
  have hHP : (H:ℝ) ≤ (P:ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by linarith) ((pow_le_pow_right₀ (by exact_mod_cast hH : (1:ℝ) ≤ H) (by decide : 7 ≤ 8)).trans h₂)
  have h₇ : 4*(H:ℝ)^2 < (P:ℝ)^6 := by
    have hH2 : (H:ℝ)^2 ≤ (P:ℝ)^2 := pow_le_pow_left₀ hH'.le hHP 2
    have h6 : 4*(P:ℝ)^2 < (P:ℝ)^6 := by
      have hp4 : 4 < (P:ℝ)^4 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hP 4
        linarith
      nlinarith [mul_lt_mul_of_pos_right hp4 (pow_pos (by linarith : (0:ℝ) < P) 2)]
    linarith
  change 0 < H ∧ 0 < (H:ℝ)/(P:ℝ)^6 ∧ _ ∧ _
  refine ⟨hH, by positivity, ?_, ?_⟩
  · change (H:ℝ)/(P:ℝ)^6 < 1/(2*(H:ℝ))
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (H:ℝ)]
  · change 2*(H:ℝ)*(2*((H:ℝ)/(P:ℝ)^6))<1
    rw [←mul_div_assoc,←mul_div_assoc,div_lt_one (by positivity)]
    nlinarith

end A252486Research

end

section

open MeasureTheory Finset AddCircle Set
open scoped BigOperators

namespace A252486Research

noncomputable def broadPair (t : ℝ) := ‖broadIntegral t‖^32+‖broadIntegral (-t)‖^32
private theorem broadPair_cont : Continuous broadPair :=
  (broad_continuous.norm.pow 32).add ((broad_continuous.comp continuous_neg).norm.pow 32)

private theorem broadPair_le_two (t : ℝ) : broadPair t ≤ 2 := by
  have H (u : ℝ) := slot_integral_norm 1 u (.inl 0)
  change ‖broadIntegral _‖^32 + ‖broadIntegral _‖^32 ≤ _
  have h1 := pow_le_one₀ (norm_nonneg (broadIntegral t)) (H t) (n:=32)
  have h2 := pow_le_one₀ (norm_nonneg (broadIntegral (-t))) (H (-t)) (n:=32)
  linarith

theorem finite_broad_tail {T U : ℝ} (ht : 1≤T) (hu : T≤U) :
    (∫ t in T..U, broadPair t) ≤ 2^32*T^(-(13:ℝ)/3) := by
  have pair := broad_tail_moment_int T ht
  rw [intervalIntegral.integral_of_le hu]
  calc
    _ ≤ ∫ t in Ioi T, broadPair t := setIntegral_mono_set pair.1
      (Filter.Eventually.of_forall                           (fun x => by dsimp [broadPair]; positivity))
      (Filter.Eventually.of_forall                           (fun _ hx => hx.1))
    _ ≤ _ := pair.2

theorem finite_broad_all {U : ℝ} (hu : 0≤U) :
    (∫ t in (0:ℝ)..U, broadPair t) ≤ 2^33 := by
  have hi (y : ℝ) (hy : 0≤y) : (∫ t in (0:ℝ)..y, broadPair t) ≤ 2*y := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..y, (2:ℝ) := intervalIntegral.integral_mono_on hy
        (broadPair_cont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => broadPair_le_two x)
      _ = _ := by simp [mul_comm]
  by_cases hU : U≤1
  · linarith [hi U hu, show (2:ℝ)≤2^33 by norm_num]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (broadPair_cont.intervalIntegrable 0 1)
      (broadPair_cont.intervalIntegrable 1 U)]
    have K := finite_broad_tail (T:=1) le_rfl (le_of_not_ge hU)
    rw [Real.one_rpow, mul_one] at K
    linarith [hi 1 one_pos.le, show (2:ℝ)+2^32≤2^33 by norm_num]

noncomputable def arcSlice (P q a : ℕ) (U : ℝ) : ℂ :=
    ∫ t in -U..U, normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^6)

private theorem arc_slice_adjust (f : ℝ → ℂ) (hf : Continuous f) (l u : ℝ) :
    (∫ t in -u..u, f t)-(∫ t in -l..l, f t) = ∫ t in l..u, f t+f (-t) := by
  have hfneg : IntervalIntegrable (fun t => f (-t)) volume l u := (hf.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) hfneg,
    intervalIntegral.integral_comp_neg]
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable (-u) (-l))
    (hf.intervalIntegrable (-l) l)
  have h' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable (-u) l)
    (hf.intervalIntegrable l u)
  rw [← h', ← h]; abel

/-- Shell bound with real bound Z on q|t| and H on q. -/
theorem outer_shell {P : ℕ} (hp : 2^7730≤P) (q a : ℕ) (hq : 0<q)
    {l u H Z : ℝ} (hl : 0≤l) (hu : l≤u) (hH : (q:ℝ)≤H) (hZ : (q:ℝ)*u≤Z) :
    ‖arcSlice P q a u-arcSlice P q a l‖ ≤
      2^32*(‖sixthB q a‖^32*(∫ t in l..u, broadPair t) +
        2*(u-l)*((3*H+24*Z)/P)^32) := by
  let s (t:ℝ) := normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^6)
  have sc : Continuous s := (normalized_continuous P).comp (by fun_prop)
  let E := ((3*H+24*Z)/P)^32
  let B := ‖sixthB q a‖^32
  let g (t:ℝ) := (2:ℝ)^32*(B*broadPair t+2*E)
  have gc : Continuous g := by exact (((broadPair_cont.const_mul B).add continuous_const).const_mul _)
  have ht (t:ℝ) (tz : |t|≤u) : ‖s t‖ ≤ 2^32*(B*‖broadIntegral t‖^32+E) := by
    have H0 := outer_product_bound hp q a hq t
    change ‖charE _ * _‖ ≤ _
    rw [norm_mul,show ∀ x, ‖charE x‖ = 1 from fun x => Complex.norm_exp_I_mul_ofReal                             _,one_mul]
    apply H0.trans
    dsimp [B,E]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left tz (Nat.cast_nonneg               q)]
  change ‖(∫ t in -u..u, s t)-(∫ t in -l..l, s t)‖ ≤ _
  rw [arc_slice_adjust s sc]
  apply (intervalIntegral.norm_integral_le_integral_norm hu).trans
  have Hmono : (∫ t in l..u, ‖s t+s (-t)‖) ≤ ∫ t in l..u, g t :=
    intervalIntegral.integral_mono_on hu ((sc.add (sc.comp continuous_neg)).norm.intervalIntegrable _ _)
      (gc.intervalIntegrable _ _) (by
        intro t h
        have hpos : 0≤t := hl.trans h.1
        have h1 := ht t (by simpa only [abs_of_nonneg hpos] using h.2)
        have h2 := ht (-t) (by simpa only [abs_neg,abs_of_nonneg hpos] using h.2)
        apply (norm_add_le _ _).trans
        dsimp [g,broadPair]; linarith)
  apply Hmono.trans
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((broadPair_cont.const_mul B).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  apply le_of_eq; ring


end A252486Research

end

section

open MeasureTheory Finset
open scoped BigOperators

namespace A252486Research

private theorem centers_cut {H Q : ℕ} (hQ : Q≤H) :
    (centers H).filter (fun p => p.1≤Q) = centers Q := by
  ext p
  simp only [centers, mem_filter, mem_product, mem_Icc, mem_range]
  omega

private theorem centers_sum (H : ℕ) (f : ℕ→ℕ→ℝ) :
    ∑ p ∈ centers H, f p.1 p.2 = ∑ q ∈ Icc 1 H, ∑ a ∈ reducedNums q, f q a := by
  rw [centers,sum_filter,sum_product]
  apply sum_congr rfl
  intro q hq
  have qH := (mem_Icc.mp hq).2
  rw [reducedNums,sum_filter]
  calc
    _ = ∑ a ∈ range q, (if a<q ∧ a.Coprime q then f q a else 0) := by
      symm
      apply sum_subset (range_mono qH)
      intro i _ hi
      simp only [mem_range] at hi
      simp [hi]
    _ = _ := sum_congr rfl fun i hi => by simp [(mem_range.mp hi)]

private theorem weighted_centers {H : ℕ} (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hs : S = (Icc 1 H).filter p) :
    ∑ x ∈ centers H, (if p x.1 then ‖sixthB x.1 x.2‖^32 else 0) =
      ∑ q ∈ S, numeratorNorm q 32 := by
  rw [hs, sum_filter]
  change (∑ x ∈ centers H, (fun q a => if p q then ‖sixthB q a‖^32 else 0) x.1 x.2) = _
  rw [centers_sum H (fun q a => if p q then ‖sixthB q a‖^32 else 0)]
  apply sum_congr rfl; intro q _
  by_cases h : p q <;> simp [h,numeratorNorm]

private theorem center_shell_error {P H Q : ℕ} (hp : 2^7730≤P) (T : ℝ)
    (hT : 1≤T) (hQT : (Q:ℝ)*T ≤ 2*H) {p : ℕ×ℕ} (hc : p∈centers H) :
    ‖arcSlice P p.1 p.2 (2*(H:ℝ)/p.1) -
        (if p.1≤Q then arcSlice P p.1 p.2 T else 0)‖ ≤
      (2:ℝ)^32*(2^33*(if Q<p.1 then ‖sixthB p.1 p.2‖^32 else 0) +
        (2^32*T^(-(13:ℝ)/3))*‖sixthB p.1 p.2‖^32 +
        4*H*(51*(H:ℝ)/P)^32) := by
  obtain ⟨qpos,qH,_,_⟩ := center_info hc
  have q0 : 0 < (p.1:ℝ) := by exact_mod_cast qpos
  have q1 : 1 ≤ (p.1:ℝ) := by exact_mod_cast qpos
  have hull : (p.1:ℝ) ≤ H := by exact_mod_cast qH
  let u : ℝ := 2*H/p.1
  have hz : (p.1:ℝ)*u ≤ 2*(H:ℝ) := by dsimp [u]; apply le_of_eq; field_simp
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have uH : u≤2*H := div_le_self (by positivity) q1
  have he : (3*(H:ℝ)+24*(2*H:ℝ)) = 51*H := by ring
  have b0 := pow_nonneg (norm_nonneg (sixthB p.1 p.2)) 32
  have e0 : 0 ≤ (51*(H:ℝ)/P)^32 := pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg               H)) (Nat.cast_nonneg               P)) _
  have k0 : 0 ≤ (2:ℝ)^32 * T^(-(13:ℝ)/3) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Real.rpow_nonneg                (by linarith only [hT]) _)
  by_cases cs : p.1≤Q
  · have hu : T≤u := by
      apply (le_div_iff₀ q0).mpr
      have hq : (p.1:ℝ)≤Q := by exact_mod_cast cs
      nlinarith [mul_le_mul_of_nonneg_left hq (by linarith : 0≤T)]
    have K := outer_shell hp p.1 p.2 qpos (by linarith : 0≤T) hu hull hz
    have B := finite_broad_tail hT hu
    rw [he] at K
    simp only [if_pos cs,if_neg (Nat.not_lt.mpr cs),mul_zero,zero_add]
    apply K.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm _ (‖sixthB p.1 p.2‖ ^ 32)]
    exact add_le_add (mul_le_mul_of_nonneg_left B b0) (mul_le_mul_of_nonneg_right (by linarith only [uH,hT]) e0)
  · have K := outer_shell hp p.1 p.2 qpos (l:=0) le_rfl u0 hull hz
    rw [he] at K
    simp only [if_neg cs,if_pos (Nat.lt_of_not_ge                cs),sub_zero]
    have ze : arcSlice P p.1 p.2 0 = 0 := by simp [arcSlice]
    rw [ze, sub_zero,sub_zero] at K
    apply K.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have B := mul_le_mul_of_nonneg_left (finite_broad_all u0) (pow_nonneg (norm_nonneg (sixthB p.1 p.2)) 32)
    have E := mul_le_mul_of_nonneg_right (by linarith : 2*u≤4*H)
      (pow_nonneg (by positivity : (0:ℝ)≤51*H/P) 32)
    have J := mul_nonneg k0 b0
    rw [mul_comm (‖sixthB p.1 p.2‖^32) ((2:ℝ)^33)] at B
    linarith only [B,E,J]


/-- Summing all major-arc shells after rescaling each arc to the t-coordinate. -/
theorem pruned_slices {P H Q : ℕ} (hp : 2^7730≤P) (T : ℝ)
    (hT : 1≤T) (hQT : (Q:ℝ)*T ≤ 2*H) (qh : Q≤H) (q0 : 0<Q) :
    ‖(∑ p ∈ centers H, arcSlice P p.1 p.2 (2*(H:ℝ)/p.1)) - coreMass P Q T‖ ≤
      (2:ℝ)^32*(2^33*(2^72/(Q:ℝ)^2) +
        (2^32*T^(-(13:ℝ)/3))*2^9 +
        4*(H:ℝ)^3*(51*(H:ℝ)/P)^32) := by
  rw [coreMass, ← centers_cut qh, sum_filter]
  change ‖(∑ p ∈ centers H, arcSlice P p.1 p.2 _) -
      (∑ p ∈ centers H, if p.1≤Q then arcSlice P p.1 p.2 T else 0)‖ ≤ _
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun p hp' => center_shell_error hp T hT hQT hp').trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have tail : (∑ x ∈ centers H, (if Q < x.1 then ‖sixthB x.1 x.2‖^32 else 0)) ≤
      2^72/(Q:ℝ)^2 := by
    rw [weighted_centers ((Icc 1 H).filter fun q => Q<q) (fun q => Q<q) rfl]
    exact series_tail_32 _ Q q0 fun _ h => (mem_filter.mp h).2
  have total : (∑ p ∈ centers H, ‖sixthB p.1 p.2‖^32) ≤ (2:ℝ)^9 := by
    rw [centers_sum H (fun q a => ‖sixthB q a‖^32)]
    exact series_total_32 _ fun _ h => (mem_Icc.mp h).1
  have sz : ((centers H).card:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast centers_card H
  have t0 : 0≤T^(-(13:ℝ)/3) := Real.rpow_nonneg                (by linarith only [hT]) _
  apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left tail (by norm_num))
    (mul_le_mul_of_nonneg_left total (mul_nonneg (by norm_num) t0)))
  let E := (51*(H:ℝ)/P)^32
  have e0 : 0≤E := pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg               H)) (Nat.cast_nonneg               P)) _
  change 4*(H:ℝ)*(((centers H).card:ℝ)*E) ≤ 4*(H:ℝ)^3*E
  calc
    _ ≤ 4*(H:ℝ)*((H:ℝ)^2*E) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right sz e0) (mul_nonneg (by norm_num) (Nat.cast_nonneg               H))
    _ = _ := by ring

theorem scaled_major_pruning {P H Q : ℕ} (hp : 2^7730≤P) (T : ℝ)
    (hT : 1≤T) (hQT : (Q:ℝ)*T ≤ 2*H) (qh : Q≤H) (q0 : 0<Q)
    (hs : 2*(H:ℝ)*(2*(H:ℝ)/(P:ℝ)^6)<1) :
    ‖((P:ℂ)^6)*(∫ α in majorSet H (2*H/(P:ℝ)^6), normalizedIntegrand P α) -
        coreMass P Q T‖ ≤ (2:ℝ)^32*(2^33*(2^72/(Q:ℝ)^2) +
          (2^32*T^(-(13:ℝ)/3))*2^9 + 4*(H:ℝ)^3*(51*(H:ℝ)/P)^32) := by
  have hpN := (pow_pos (by decide) _).trans_le hp
  have hpR : 0 < (P:ℝ)^6 := pow_pos (by exact_mod_cast hpN) _
  have eta : 0 ≤ 2*(H:ℝ)/(P:ℝ)^6 := by positivity
  have scaled := scaled_major_integral (normalizedIntegrand P) (normalized_continuous P)
    ((P:ℝ)^6) hpR eta hs
  push_cast at scaled
  rw [scaled]
  have replace : ∀ p ∈ centers H,
      (P:ℝ)^6*arcRadius (2*H/(P:ℝ)^6) p = 2*H/p.1 := by
    intro p h
    have pq : (p.1:ℝ) ≠ 0 := by exact_mod_cast (center_info h).1.ne'
    dsimp [arcRadius]; field_simp
  convert pruned_slices hp T hT hQT qh q0 using 3
  apply sum_congr rfl
  intro p h
  rw [replace p h]; rfl


end A252486Research

end

section

open MeasureTheory

namespace A252486Research

theorem major_window_size {P H : ℕ} (hp : 2≤P) (hh : H^8≤P^7) :
    2*(H:ℝ)*(2*(H:ℝ)/(P:ℝ)^6)<1 := by
  have h : (2:ℝ) ≤ P := by exact_mod_cast hp
  have pp : 0<(P:ℝ) := by linarith
  have hr : (H:ℝ)^8 ≤ (P:ℝ)^7 := by exact_mod_cast hh
  have hHP : (H:ℝ) ≤ P := by
    have h1 : (1:ℝ) ≤ P := by linarith
    by_cases hH1 : (H:ℝ) ≤ 1
    · linarith
    · push_neg at hH1
      exact le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) pp.le ((pow_le_pow_right₀ hH1.le (by decide : 7 ≤ 8)).trans hr)
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (pow_pos pp _)).mpr
  have h2 : (H:ℝ)^2 ≤ (P:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHP 2
  have h4 : (4:ℝ) < (P:ℝ)^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4
    linarith
  nlinarith [mul_lt_mul_of_pos_right h4 (pow_pos pp 2), h2]

set_option maxRecDepth 8192 in
theorem major_accurate {P : ℕ} (hp : 2^7730≤P) :
    let H := 2^(7*P.log2/8)
    ‖(P:ℂ)^6*(∫ α in majorSet H (2*H/(P:ℝ)^6), normalizedIntegrand P α) -
      coreMass P (2^105) (2^45)‖ ≤ (2:ℝ)^(-68:ℤ) := by
  let H := 2^(7*P.log2/8)
  change ‖(P:ℂ)^6*(∫ α in majorSet H (2*H/(P:ℝ)^6), normalizedIntegrand P α) - _‖ ≤ _
  let Q : ℕ := 2^105
  let T := (2:ℝ)^45
  have q0 : 0<Q := pow_pos (by decide) _
  have t0 : 1≤T := one_le_pow₀ (by norm_num)
  obtain ⟨hlo,hhi⟩ := majorCut_bounds hp
  have lo : (2:ℝ)^105*(2:ℝ)^45 ≤ H := by exact_mod_cast hlo
  have h2 : (H:ℝ)^8 ≤ (P:ℝ)^7 := by exact_mod_cast hhi
  have hqt : (Q:ℝ)*T ≤ 2*H := by
    have : (Q:ℝ)*T = (2:ℝ)^105*(2:ℝ)^45 := by norm_num [Q, T]
    rw [this]; linarith only [lo, show (0:ℝ)≤H from Nat.cast_nonneg H]
  have hqh : Q≤H := (Nat.le_mul_of_pos_right Q (by decide : 0 < 2^45)).trans hlo
  have p2 : 2 ≤ P := (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 1≤7730)).trans hp
  have hP0 : (2:ℝ)^300 ≤ P := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 300≤7730)).trans hp
  have win := major_window_size p2 hhi
  have X := scaled_major_pruning hp T t0 hqt hqh q0 win
  exact X.trans (by simpa only [Q, T, Nat.cast_pow, Nat.cast_ofNat] using outer_arithmetic lo h2 hP0)

set_option maxRecDepth 8192 in
theorem major_norm_lower {P : ℕ} (hp : 2^7730≤P) :
    let H := 2^(7*P.log2/8)
    (2:ℝ)^(-45:ℤ) < ‖(P:ℂ)^6*(∫ α in majorSet H (2*H/(P:ℝ)^6), normalizedIntegrand P α)‖ := by
  intro H
  have lower (M C : ℂ) (hm : ‖M-C‖ ≤ (2:ℝ)^(-68:ℤ)) (hc : (2:ℝ)^(-44:ℤ) < ‖C‖) :
      (2:ℝ)^(-45:ℤ) < ‖M‖ := by
    have t := norm_sub_norm_le C M
    rw [norm_sub_rev] at t
    linarith only [hm,hc,t, show (2:ℝ)^(-45:ℤ)+2^(-68:ℤ)≤2^(-44:ℤ) by norm_num]
  exact lower _ (coreMass P (2^105) (2^45)) (major_accurate (P:=P) hp) (core_mass_norm (P:=P) hp)

/-- The main-term form expected by the major/minor recombination theorem. -/
theorem major_main_error {P : ℕ} (hp : 2^7730≤P) :
    let H := 2^(7*P.log2/8)
    ‖(((P:ℝ)^6:ℝ):ℂ)*(∫ α in majorSet H (2*((H:ℝ)/(P:ℝ)^6)), normalizedIntegrand P α) -
      (∑ p ∈ centers (2^105), arithFactor P p.1 p.2)*
        (∫ t in -(2:ℝ)^45..2^45,archFactor P t)‖ ≤ (2:ℝ)^(-64:ℤ) := by
  intro H
  have e := major_accurate (P:=P) hp
  have c := core_mass_accurate (P:=P) hp
  rw [← mul_div_assoc]
  push_cast
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coreMass P (2^105) (2^45)) _).trans
    ((add_le_add e c).trans (by norm_num))


end A252486Research

end

section

namespace A252486Research

/-- Outside arcs of radius K/(qP^6), Dirichlet supplies a reduced rational
with denominator in the interval needed by the normalized Weyl estimate. -/
theorem minor_dirichlet (P K : ℕ) (α : ℝ) (hK : 0<K) (hKP : K ≤ P^6)
    (outside : ∀ r : ℚ, r.den < K → K/(P:ℝ)^6 < |r.den*α-r.num|) :
    ∃ r : ℚ, K ≤ r.den ∧ r.den*K ≤ 2*P^6 ∧
        IsCoprime (r.den:ℤ) r.num ∧ |r.den*α-r.num| ≤ 1/(r.den:ℝ) := by
  let Q := P^6/K
  have hQ : 0<Q := Nat.div_pos hKP hK
  obtain ⟨r,close,den⟩ := Real.exists_rat_abs_sub_le_and_den_le                                     α hQ
  have hr := r.pos
  have qr : (0:ℝ)<r.den := by exact_mod_cast hr
  have kk : (0:ℝ)<K := by exact_mod_cast hK
  have pp : (0:ℝ)<(P:ℝ)^6 := by exact_mod_cast hK.trans_le hKP
  have qrp : (0:ℝ)<(Q:ℝ)+1 := by positivity
  have dist : |r.den*α-r.num| ≤ 1/((Q:ℝ)+1) := calc
    _ = (r.den:ℝ)*|α-(r:ℝ)| := by
      rw [←abs_of_pos qr,←abs_mul]
      congr 1
      rw [Rat.cast_def]
      field_simp
      rw [abs_of_pos qr,mul_comm]
    _ ≤ (r.den:ℝ)*(1/(((Q:ℝ)+1)*r.den)) := mul_le_mul_of_nonneg_left close qr.le
    _ = _ := by field_simp
  have err : 1/((Q:ℝ)+1) ≤ K/(P:ℝ)^6 := by
    apply (div_le_div_iff₀ qrp pp).mpr
    have hd : P^6 ≤ K*(Q+1) := by
      have h := Nat.mod_add_div               (P^6) K
      have hl := Nat.mod_lt          (P^6) hK
      dsimp [Q]
      rw [Nat.mul_add,mul_one]
      omega
    exact_mod_cast (by simpa using hd : 1*P^6 ≤ K*(Q+1))
  have qlo : K≤r.den := by
    by_contra! h
    exact (outside r h).not_ge (dist.trans err)
  refine ⟨r,qlo,?_,?_,?_⟩
  · have hd := (Nat.mul_le_mul_right                    K den).trans (Nat.div_mul_le_self                   (P^6) K)
    omega
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced.symm)
  · apply dist.trans
    apply one_div_le_one_div_of_le qr
    exact_mod_cast (show r.den ≤ Q+1 by omega)

end A252486Research

end

section

namespace A252486Research

/-- Domain common to an interval and its shift. -/
def shiftDom (s : Finset ℤ) (h : ℤ) := s.filter (fun x => x+h ∈ s)

/-- Multiplicative difference of a complex phase. -/
noncomputable def shiftPhase (f : ℤ → ℂ) (h x : ℤ) := f (x+h) * (starRingEnd ℂ) (f x)

theorem correlation_identity {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    (∑ x ∈ s, f x) * (starRingEnd ℂ) (∑ x ∈ s, f x) =
      ∑ h ∈ H, ∑ x ∈ shiftDom s h, shiftPhase f h x := by
  classical
  have row (x : ℤ) (hx : x ∈ s) :
      (∑ h ∈ H with x+h ∈ s, shiftPhase f h x) = ∑ y ∈ s, f y * (starRingEnd ℂ) (f x) := by
    apply Finset.sum_bij'               (fun h _ => x+h) (fun y _ => y-x)
    · intro h hh
      exact (Finset.mem_filter.mp                 hh).2
    · intro y hy
      exact Finset.mem_filter.mpr                 ⟨cover x hx y hy, by simpa using hy⟩
    · intro h _
      omega
    · intro y _
      omega
    · intro h _
      rfl
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, f y * (starRingEnd ℂ) (f x) := by
      rw [map_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
    _ = ∑ x ∈ s, ∑ h ∈ H, if x+h ∈ s then shiftPhase f h x else 0 := by
      apply Finset.sum_congr                rfl
      intro x hx
      rw [← row x hx, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [shiftDom, Finset.sum_filter]

theorem single_weyl_difference {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^2 ≤ ∑ h ∈ H, ‖∑ x ∈ shiftDom s h, shiftPhase f h x‖ := by
  have h := congrArg norm (correlation_identity f cover)
  rw [norm_mul, RCLike.norm_conj, ← sq] at h
  rw [h]
  exact norm_sum_le _ _

/-- Positive sum over all ordered shift choices, evaluated by recursion. -/
noncomputable def diffNorm (H : Finset ℤ) : ℕ → Finset ℤ → (ℤ → ℂ) → ℝ
  | 0, s, f => ‖∑ x ∈ s, f x‖
  | j+1, s, f => ∑ h ∈ H, diffNorm H j (shiftDom s h) (shiftPhase f h)

private theorem sum_pow_twoPow {ι : Type*} (H : Finset ι) (v : ι → ℝ) (r : ℕ) :
    (∑ i ∈ H, v i)^(2^r) ≤ (H.card:ℝ)^(2^r-1) * ∑ i ∈ H, (v i)^(2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : 0 < 2^r := by positivity
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq                              H (fun _ => (1:ℝ)) (fun i => (v i)^(2^r))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cauchy
    by_cases hz : r = 0
    · subst r
      simpa using cauchy
    have hex : Even (2^r) := Even.pow_of_ne_zero (by decide : Even 2) hz
    have hm : 0 ≤ (∑ i ∈ H, v i)^(2^r) := hex.pow_nonneg _
    have hexp : 2^(r+1)-1 = (2^r-1)*2+1 := by rw [pow_succ]; omega
    calc
      _ = ((∑ i ∈ H, v i)^(2^r))^2 := by rw [pow_succ, pow_mul]
      _ ≤ ((H.card:ℝ)^(2^r-1) * ∑ i ∈ H, (v i)^(2^r))^2 := by gcongr
      _ = (H.card:ℝ)^((2^r-1)*2) * (∑ i ∈ H, (v i)^(2^r))^2 := by rw [mul_pow, pow_mul]
      _ ≤ (H.card:ℝ)^((2^r-1)*2) * ((H.card:ℝ) * ∑ i ∈ H, ((v i)^(2^r))^2) :=
        mul_le_mul_of_nonneg_left cauchy (by positivity)
      _ = _ := by rw [hexp, pow_succ, mul_assoc]; simp only [pow_succ (2:ℕ) r, pow_mul]

/-- The shift-count exponent obtained by successive Cauchy–Schwarz bounds. -/
def weylExponent : ℕ → ℕ
  | 0 => 0
  | r+1 => 2^r-1+weylExponent r

theorem iterated_weyl_difference {s H : Finset ℤ} (r : ℕ) (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^(2^r) ≤ (H.card:ℝ)^(weylExponent r) * diffNorm H r s f := by
  induction r generalizing s f with
  | zero => simp [weylExponent, diffNorm]
  | succ r ih =>
    let v (h : ℤ) := ‖∑ x ∈ shiftDom s h, shiftPhase f h x‖
    have hv := single_weyl_difference f cover
    have inner (h : ℤ) : (v h)^(2^r) ≤ (H.card:ℝ)^(weylExponent r) *
        diffNorm H r (shiftDom s h) (shiftPhase f h) := by
      apply ih
      intro x hx y hy
      exact cover x (Finset.mem_filter.mp                 hx).1 y (Finset.mem_filter.mp                 hy).1
    calc
      _ = (‖∑ x ∈ s, f x‖^2)^(2^r) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (∑ h ∈ H, v h)^(2^r) := pow_le_pow_left₀ (by positivity) hv _
      _ ≤ _ := sum_pow_twoPow H v r
      _ ≤ (H.card:ℝ)^(2^r-1) * ∑ h ∈ H, (H.card:ℝ)^(weylExponent r) *
            diffNorm H r (shiftDom s h) (shiftPhase f h) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum                 fun h _ => inner h
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← pow_add]; rfl

/-- Six Weyl differences for a degree-seven phase, before the final
geometric-progression estimate. This holds for arbitrary complex weights. -/
theorem fifth_weyl_difference {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^32 ≤ (H.card:ℝ)^26 * diffNorm H 5 s f := by
  simpa [weylExponent] using iterated_weyl_difference 5 f cover

open Polynomial

/-- Additive difference of an integer polynomial with step h. -/
noncomputable def polynomialDiff (h : ℤ) (p : ℤ[X]) : ℤ[X] := taylor h p - p

theorem polynomialDiff_eval (h x : ℤ) (p : ℤ[X]) :
    (polynomialDiff h p).eval x = p.eval (x+h) - p.eval x := by
  simp [polynomialDiff, taylor_eval]

/-- Differencing a polynomial of degree at most d+1 lowers the degree bound
by one and multiplies the old top coefficient by (d+1)h. Zero shifts are allowed. -/
theorem polynomialDiff_top (p : ℤ[X]) (h : ℤ) (d : ℕ) (hd : p.natDegree ≤ d+1) :
    (polynomialDiff h p).natDegree ≤ d ∧
    (polynomialDiff h p).coeff d = (d+1:ℕ) * h * p.coeff (d+1) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [polynomialDiff, coeff_sub]
    by_cases he : n = p.natDegree
    · subst n
      simp
    · have hp : p.natDegree < n := by omega
      simp [coeff_eq_zero_of_natDegree_lt hp,
        coeff_eq_zero_of_natDegree_lt (show (taylor h p).natDegree < n by simpa using hp)]
  · have small : (hasseDeriv d p).natDegree ≤ 1 := by
      have := natDegree_hasseDeriv_le p d
      omega
    have linear := eq_X_add_C_of_natDegree_le_one small
    rw [polynomialDiff, coeff_sub, taylor_coeff]
    conv_lhs => lhs; rw [linear, eval_add, eval_mul, eval_C, eval_X, eval_C]
    simp [hasseDeriv_coeff, Nat.add_comm, Nat.choose_succ_self_right]
    ring

noncomputable def iteratedPolynomialDiff (p : ℤ[X]) (steps : List ℤ) : ℤ[X] :=
  steps.foldl (fun q h => polynomialDiff h q) p

theorem iteratedPolynomialDiff_top (p : ℤ[X]) (steps : List ℤ) (d : ℕ)
    (hd : p.natDegree ≤ d+steps.length) :
    (iteratedPolynomialDiff p steps).natDegree ≤ d ∧
    (iteratedPolynomialDiff p steps).coeff d =
      ((d+1).ascFactorial steps.length : ℕ) * steps.prod * p.coeff (d+steps.length) := by
  induction steps generalizing p with
  | nil => simpa [iteratedPolynomialDiff] using hd
  | cons h t ih =>
    have bound : p.natDegree ≤ (d+t.length)+1 := by simpa [Nat.add_assoc] using hd
    obtain ⟨hdeg,hcoeff⟩ := polynomialDiff_top p h (d+t.length) bound
    obtain ⟨deg,coeff⟩ := ih (polynomialDiff h p) hdeg
    refine ⟨deg,?_⟩
    change (iteratedPolynomialDiff (polynomialDiff h p) t).coeff d = _
    rw [coeff,hcoeff,List.length_cons,List.prod_cons,Nat.ascFactorial_succ]
    rw [show d + (t.length + 1) = (d+t.length)+1 by omega]
    push_cast
    ring

theorem fifth_polynomial_phase (steps : List ℤ) (nsteps : steps.length = 5) :
    ∃ c : ℤ, ∀ x : ℤ, (iteratedPolynomialDiff (X^6) steps).eval x =
      720 * steps.prod * x + c := by
  have hd : (X^6 : ℤ[X]).natDegree ≤ 1+steps.length := by simp [nsteps]
  obtain ⟨deg,coeff⟩ := iteratedPolynomialDiff_top (X^6) steps 1 hd
  have lin := eq_X_add_C_of_natDegree_le_one deg
  refine ⟨(iteratedPolynomialDiff (X^6) steps).coeff 0, fun x => ?_⟩
  conv_lhs => rw [lin, eval_add, eval_mul, eval_C, eval_X, eval_C, coeff]
  norm_num [nsteps, Nat.ascFactorial]

theorem shiftPhase_fourier (p : ℤ[X]) (θ : AddCircle (1:ℝ)) (h x : ℤ) :
    shiftPhase (fun y => fourier (p.eval y) θ) h x =
      fourier ((polynomialDiff h p).eval x) θ := by
  rw [polynomialDiff_eval, sub_eq_add_neg, fourier_add, fourier_neg]
  rfl

theorem shiftDom_Ico (a b h : ℤ) :
    shiftDom (Finset.Ico          a b) h = Finset.Ico          (max a (a-h)) (min b (b-h)) := by
  ext x
  simp [shiftDom]
  omega

private theorem fourier_nat_mul (m : ℤ) (θ : AddCircle (1:ℝ)) (j : ℕ) :
    fourier (m*(j:ℤ)) θ = (fourier m θ)^j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.cast_succ, mul_add, mul_one, fourier_add, ih, pow_succ]

private theorem linearPhase_sum (a b m c : ℤ) (θ : AddCircle (1:ℝ)) :
    ∑ x ∈ Finset.Ico          a b, fourier (m*x+c) θ =
      fourier (m*a+c) θ * ∑ j ∈ Finset.range            ((b-a).toNat), (fourier m θ)^j := by
  rw [Finset.mul_sum]
  apply Finset.sum_bij'               (fun x _ => (x-a).toNat) (fun j _ => a+(j:ℤ))
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ico]
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    omega
  · intro j _
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    rw [← fourier_nat_mul, ← fourier_add, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring

/-- The capped geometric-progression bound at frequency m, including the
resonant case where the fourier character equals 1. -/
noncomputable def geometricCap (P : ℕ) (θ : AddCircle (1:ℝ)) (m : ℤ) : ℝ :=
  if fourier m θ = 1 then P else min (P:ℝ) (2 / ‖fourier m θ - 1‖)

theorem linearPhase_bound (a b m c : ℤ) (P : ℕ) (hP : (b-a).toNat ≤ P)
    (θ : AddCircle (1:ℝ)) :
    ‖∑ x ∈ Finset.Ico          a b, fourier (m*x+c) θ‖ ≤ geometricCap P θ m := by
  rw [linearPhase_sum, norm_mul, fourier_apply (n := m*a+c), Circle.norm_coe, one_mul]
  let z := fourier m θ
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  let k := (b-a).toNat
  have hsize : ‖∑ j ∈ Finset.range            k, z^j‖ ≤ (P:ℝ) := calc
    _ ≤ ∑ j ∈ Finset.range            k, ‖z^j‖ := norm_sum_le _ _
    _ = (k:ℝ) := by simp [norm_pow,hz]
    _ ≤ _ := by exact_mod_cast hP
  change ‖∑ j ∈ Finset.range            k, z^j‖ ≤ if z=1 then (P:ℝ) else min (P:ℝ) (2/‖z-1‖)
  by_cases h1 : z=1
  · rw [if_pos h1]
    exact hsize
  · rw [if_neg h1]
    refine le_min hsize ((le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h1))).mpr ?_)
    rw [← norm_mul, geom_sum_mul]
    have ht := norm_sub_le (z^k) 1
    norm_num [norm_pow,hz] at ht
    exact ht

/-- The sum of a weight over all ordered lists of r shifts in H. -/
noncomputable def shiftSum (H : Finset ℤ) : ℕ → (List ℤ → ℝ) → ℝ
  | 0, w => w []
  | r+1, w => ∑ h ∈ H, shiftSum H r (fun tail => w (h::tail))

private theorem diffNorm_polynomial_bound (P : ℕ) (H : Finset ℤ) (θ : AddCircle (1:ℝ))
    (r : ℕ) (p : ℤ[X]) (a b : ℤ) (hP : (b-a).toNat ≤ P) (m : List ℤ → ℤ)
    (hlin : ∀ t : List ℤ, t.length = r → ∃ c : ℤ, ∀ x : ℤ,
      (iteratedPolynomialDiff p t).eval x = m t*x+c) :
    diffNorm H r (Finset.Ico          a b) (fun x => fourier (p.eval x) θ) ≤
      shiftSum H r (fun t => geometricCap P θ (m t)) := by
  induction r generalizing p a b m with
  | zero =>
    obtain ⟨c,hc⟩ := hlin [] rfl
    change ‖∑ x ∈ Finset.Ico          a b, fourier (p.eval x) θ‖ ≤ geometricCap P θ (m [])
    change ∀ x : ℤ, p.eval x = m []*x+c at hc
    simp_rw [hc]
    exact linearPhase_bound _ _ _ _ _ hP _
  | succ r ih =>
    change (∑ h ∈ H, _) ≤ ∑ h ∈ H, _
    apply Finset.sum_le_sum                
    intro h _
    rw [shiftDom_Ico]
    have heq : shiftPhase (fun y => fourier (p.eval y) θ) h =
        fun x => fourier ((polynomialDiff h p).eval x) θ := funext (shiftPhase_fourier p θ h)
    rw [heq]
    refine ih _ _ _ ?_ (fun t => m (h::t)) ?_
    · omega
    · intro t ht
      exact hlin (h::t) (by simp [ht])

set_option maxHeartbeats 800000 in
/-- Explicit fifth-difference Weyl inequality for ordinary sixth-power sums.
The terminal weight has frequency 720 times the product of the six shifts. -/
theorem sixth_power_weyl (P : ℕ) (θ : AddCircle (1:ℝ)) (a b : ℤ)
    (hP : (b-a).toNat ≤ P) :
    ‖∑ x ∈ Finset.Ico          a b, fourier (x^6) θ‖^32 ≤
      (2*(P:ℝ))^26 * shiftSum (Finset.Ioo          (-(P:ℤ)) (P:ℤ)) 5
        (fun t => geometricCap P θ (720*t.prod)) := by
  let H := Finset.Ioo          (-(P:ℤ)) (P:ℤ)
  let f := fun x : ℤ => fourier (x^6) θ
  have cover : ∀ x ∈ Finset.Ico          a b, ∀ y ∈ Finset.Ico          a b, y-x ∈ H := by
    intro x hx y hy
    simp only [Finset.mem_Ico] at hx hy
    simp only [H,Finset.mem_Ioo]
    omega
  have hD := diffNorm_polynomial_bound P H θ 5 (X^6) a b hP
    (fun t => 720*t.prod) fifth_polynomial_phase
  have hcard : (H.card:ℝ) ≤ 2*(P:ℝ) := by
    have hc : H.card ≤ 2*P := by simp only [H,Int.card_Ioo]; omega
    exact_mod_cast hc
  have hnn (r : ℕ) (s : Finset ℤ) (g : ℤ → ℂ) : 0 ≤ diffNorm H r s g := by
    induction r generalizing s g with
    | zero => exact norm_nonneg _
    | succ r ih => exact Finset.sum_nonneg                 fun h _ => ih _ _
  apply (fifth_weyl_difference f cover).trans
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hcard 26) _ (hnn ..) (by positivity)
  simpa [f] using hD

/-- Distance of a real phase to the nearest integer. -/
noncomputable def nearestDist (x : ℝ) : ℝ := |x - (round x : ℤ)|

theorem chord_ge_nearest (m : ℤ) (α : ℝ) :
    4 * nearestDist ((m:ℝ)*α) ≤ ‖fourier m (α : AddCircle (1:ℝ)) - 1‖ := by
  let x := (m:ℝ)*α
  let k := round x
  let t := x-(k:ℝ)
  have hsmall : |t| ≤ 1/2 := abs_sub_round x
  have arg : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le]
  have sine := Real.mul_abs_le_abs_sin                       arg
  rw [abs_mul,abs_of_pos Real.pi_pos] at sine
  have hpi : 2/Real.pi*(Real.pi*|t|) = 2*|t| := by field_simp
  rw [hpi] at sine
  have hphase : fourier m (α : AddCircle (1:ℝ)) =
      Complex.exp           (Complex.I * (((2 * Real.pi * t : ℝ)) : ℂ)) := by
    rw [fourier_coe_apply]
    have hper := Complex.exp_int_mul_two_pi_mul_I                                k
    calc
      _ = Complex.exp           (Complex.I * (((2*Real.pi*t:ℝ)):ℂ) +
            (k:ℂ) * (2*(Real.pi:ℂ)*Complex.I)) := by
        congr 1
        dsimp [t,x]
        push_cast
        ring
      _ = _ := by rw [Complex.exp_add, hper, mul_one]
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one, show 2*Real.pi*t/2 = Real.pi*t by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|t| ≤ _
  linarith

/-- The weight arising in spacing estimates. At an integral phase the
untruncated reciprocal is represented by the cap itself. -/
noncomputable def spacingCap (P : ℕ) (x : ℝ) : ℝ :=
  if nearestDist x = 0 then P else min (P:ℝ) (1/(2*nearestDist x))

theorem geometricCap_le_spacingCap (P : ℕ) (α : ℝ) (m : ℤ) :
    geometricCap P (α : AddCircle (1:ℝ)) m ≤ spacingCap P ((m:ℝ)*α) := by
  have h := chord_ge_nearest m α
  by_cases hd : nearestDist ((m:ℝ)*α) = 0
  · simp only [spacingCap, hd, if_true, geometricCap]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hp : 0 < nearestDist ((m:ℝ)*α) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
  have hz : fourier m (α : AddCircle (1:ℝ)) ≠ 1 := by
    intro eq
    rw [eq, sub_self,norm_zero] at h
    linarith
  simp only [spacingCap,hd,if_false,geometricCap,hz]
  apply min_le_min_left
  have normpos : 0 < ‖fourier m (α : AddCircle (1:ℝ))-1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  apply (div_le_div_iff₀ normpos (by positivity)).mpr
  linarith

end A252486Research

end

section

namespace A252486Research

private theorem split_divisor {k : ℕ} (b : Fin k → ℕ) (d : ℕ) (hd : d ∣ ∏ j, b j) :
    ∃ v : Fin k → ℕ, (∀ j, v j ∣ b j) ∧ ∏ j, v j = d := by
  induction k generalizing d with
  | zero =>
    have : d = 1 := Nat.eq_one_of_dvd_one                     (by simpa using hd)
    exact ⟨fun _ => 1, fun _ => one_dvd _, by simpa using this.symm⟩
  | succ k ih =>
    rw [Fin.prod_univ_succ] at hd
    obtain ⟨u,w,hu,hw,hdw⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨v,hv,hprod⟩ := ih (fun j => b j.succ) w hw
    refine ⟨Fin.cons u v, ?_, ?_⟩
    · exact fun j => Fin.cases hu (fun i => hv i) j
    · simpa [Fin.prod_univ_succ,hprod] using hdw.symm

/-- A common factor matrix refines any two ordered factorizations of a positive
integer. Its row and column products recover the two original tuples. -/
theorem factor_matrix {r k : ℕ} (a : Fin r → ℕ) (b : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (heq : ∏ i, a i = ∏ j, b j) :
    ∃ M : Fin r → Fin k → ℕ, (∀ i j, 0 < M i j) ∧
      (∀ i, ∏ j, M i j = a i) ∧ ∀ j, ∏ i, M i j = b j := by
  induction r generalizing b with
  | zero =>
    have hprod : ∏ j, b j = 1 := by simpa using heq.symm
    refine ⟨fun _ _ => 1, fun _ _ => Nat.zero_lt_one, fun i => i.elim0, fun j => ?_⟩
    have hd : b j ∣ ∏ i, b i := Finset.dvd_prod_of_mem                      b (Finset.mem_univ               j)
    rw [hprod] at hd
    simp [Nat.eq_one_of_dvd_one                     hd]
  | succ r ih =>
    rw [Fin.prod_univ_succ] at heq
    have hdiv : a 0 ∣ ∏ j, b j := ⟨_,heq.symm⟩
    obtain ⟨v,hv,hvprod⟩ := split_divisor b _ hdiv
    choose w hw using hv
    have hvpos (j : Fin k) : 0 < v j := by
      have := hb j
      rw [hw j] at this
      exact Nat.pos_of_mul_pos_right this
    have hwpos (j : Fin k) : 0 < w j := by
      have := hb j
      rw [hw j] at this
      exact Nat.pos_of_mul_pos_left this
    have hrem : ∏ i : Fin r, a i.succ = ∏ j, w j := by
      simp_rw [hw] at heq
      rw [Finset.prod_mul_distrib,hvprod] at heq
      exact Nat.eq_of_mul_eq_mul_left (ha 0) heq
    obtain ⟨M,hpos,hrow,hcol⟩ := ih (fun i => a i.succ) w (fun i => ha i.succ) hwpos hrem
    refine ⟨Fin.cons v M, fun i => Fin.cases hvpos hpos i, fun i => Fin.cases hvprod hrow i, fun j => ?_⟩
    simpa [Fin.prod_univ_succ,hcol] using (hw j).symm

/-- The box of positive k-tuples with every coordinate bounded by X. -/
def factorBox (k X : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset                fun _ => Finset.Icc          1 X

/-- The tuples in the box whose product is precisely m. -/
def factorFiber (k X m : ℕ) : Finset (Fin k → ℕ) :=
  (factorBox k X).filter fun a => ∏ i, a i = m

private theorem mem_factorFiber {k X m : ℕ} {a : Fin k → ℕ} :
    a ∈ factorFiber k X m ↔ (∀ i, 0 < a i ∧ a i ≤ X) ∧ ∏ i, a i = m := by
  simp [factorFiber,factorBox,Fintype.mem_piFinset, Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

/-- The square of the number of k-factor tuples is bounded by the number
of k²-factor tuples. Each tuple pair has an encoding whose row and column
products give a left inverse, so an arbitrary choice of factor matrix suffices. -/
theorem factorFiber_square_le (k X m : ℕ) (hm : m ≤ X) :
    (factorFiber k X m).card^2 ≤ (factorFiber (k*k) X m).card := by
  classical
  let A := ↥(factorFiber k X m)
  let B := ↥(factorFiber (k*k) X m)
  have enc (u : A × A) : ∃ w : B,
      (∀ i : Fin k, ∏ j : Fin k, w.val (finProdFinEquiv (i,j)) = u.1.val i) ∧
       ∀ j : Fin k, ∏ i : Fin k, w.val (finProdFinEquiv (i,j)) = u.2.val j := by
    have ax := mem_factorFiber.mp u.1.prop
    have bx := mem_factorFiber.mp u.2.prop
    obtain ⟨M,hpos,hr,hc⟩ := factor_matrix u.1.val u.2.val
      (fun i => (ax.1 i).1) (fun i => (bx.1 i).1) (ax.2.trans bx.2.symm)
    let g : Fin k × Fin k → ℕ := fun ij => M ij.1 ij.2
    let w : Fin (k*k) → ℕ := fun t => g (finProdFinEquiv.symm t)
    have hprod : ∏ t, w t = m := calc
      _ = ∏ ij, g ij := finProdFinEquiv.symm.prod_comp g
      _ = ∏ i, ∏ j, M i j := Fintype.prod_prod_type                      g
      _ = m := by simp_rw [hr]; exact ax.2
    have wp (t) : 0 < w t := hpos _ _
    have mp : 0 < m := hprod ▸ Finset.prod_pos               (fun t _ => wp t)
    have hw : w ∈ factorFiber (k*k) X m := by
      refine mem_factorFiber.mpr ⟨fun t => ⟨wp t, ?_⟩,hprod⟩
      have ht : w t ∣ ∏ i, w i := Finset.dvd_prod_of_mem                      w (Finset.mem_univ               t)
      rw [hprod] at ht
      exact (Nat.le_of_dvd             mp ht).trans hm
    exact ⟨⟨w,hw⟩,by simpa only [w,Equiv.symm_apply_apply,g] using hr,
      by simpa only [w,Equiv.symm_apply_apply,g] using hc⟩
  choose pack row col using enc
  have hinj : Function.Injective                  pack := by
    intro u v h
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · rw [← row u i, h, row v i]
    · rw [← col u i, h, col v i]
  simpa [A,B,sq] using Fintype.card_le_of_injective                            pack hinj

/-- Positive tuples whose product is at most X. -/
def factorHyperbola (k X : ℕ) : Finset (Fin k → ℕ) :=
  (factorBox k X).filter fun v => ∏ i, v i ≤ X

/-- The positive hyperbola count from partitioning the last k coordinates
by their binary lengths. For a fixed vector of lengths, there are at most X tuples. -/
theorem factorHyperbola_card (k X : ℕ) :
    (factorHyperbola (k+1) X).card ≤ X*(X.log2+1)^k := by
  classical
  let S := factorHyperbola (k+1) X
  let tag (u : Fin (k+1) → ℕ) := fun j : Fin k => (u j.succ).log2
  let T := Fintype.piFinset                fun _ : Fin k => Finset.range            (X.log2+1)
  have prop {u : Fin (k+1) → ℕ} (hu : u ∈ S) :
      (∀ i, 0 < u i ∧ u i ≤ X) ∧ ∏ i, u i ≤ X := by
    simpa [S,factorHyperbola,factorBox,Fintype.mem_piFinset,
      Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using hu
  have maps : ∀ u ∈ S, tag u ∈ T := by
    intro u hu
    apply Fintype.mem_piFinset.mpr                   
    intro j
    rw [Finset.mem_range]
    have hj := (prop hu).1 j.succ
    have hx : X ≠ 0 := by omega
    have hjne : u j.succ ≠ 0 := by omega
    have hsmall := (Nat.le_log2           hjne).mp (le_rfl : (u j.succ).log2 ≤ _)
    exact Nat.lt_succ_of_le                 ((Nat.le_log2           hx).mpr (hsmall.trans hj.2))
  have fiber (b : Fin k → ℕ) (_hb : b ∈ T) : (S.filter (fun u => tag u = b)).card ≤ X := by
    let w (j : Fin k) := 2^(b j)
    let W := ∏ j, w j
    let bins : Fin (k+1) → Finset ℕ := Fin.cons (Finset.Icc          1 (X/W))
      (fun j => Finset.Ico          (w j) (2*w j))
    have sub : S.filter (fun u => tag u=b) ⊆ Fintype.piFinset                bins := by
      intro u hu
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp                 hu
      have hu := prop mem
      have L (j : Fin k) : w j ≤ u j.succ ∧ u j.succ < 2*w j := by
        have tagj : (u j.succ).log2 = b j := congrFun eq j
        have hp := (hu.1 j.succ).1.ne'
        have low := (Nat.le_log2           hp).mp tagj.ge
        have high := (Nat.log2_lt           hp).mp (Nat.lt_succ_of_le                 tagj.le)
        exact ⟨low,by simpa [w,pow_succ,mul_comm] using high⟩
      apply Fintype.mem_piFinset.mpr                   
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change u 0 ∈ Finset.Icc          1 (X/W)
        apply Finset.mem_Icc.mpr             
        refine ⟨(hu.1 0).1, (Nat.le_div_iff_mul_le ?_).mpr ?_⟩
        · exact Finset.prod_pos               fun _ _ => pow_pos (by decide) _
        · have hW : W ≤ ∏ j : Fin k, u j.succ := Finset.prod_le_prod'                    (fun j _ => (L j).1)
          have ht := hu.2
          rw [Fin.prod_univ_succ] at ht
          exact (Nat.mul_le_mul_left                   (u 0) hW).trans ht
      · exact Finset.mem_Ico.mpr              (L j)
    calc
      _ ≤ (Fintype.piFinset                bins).card := Finset.card_le_card                   sub
      _ = (X/W)*W := by
        rw [Fintype.card_piFinset,Fin.prod_univ_succ]
        simp [bins,Nat.card_Icc,Nat.card_Ico,W,two_mul]
      _ ≤ X := Nat.div_mul_le_self                   X W
  have bound := Finset.card_le_mul_card_image_of_maps_to                                        maps X fiber
  simpa [T,S,Fintype.card_piFinset] using bound

theorem fifth_divisor_second_moment (X : ℕ) :
    ∑ m ∈ Finset.Icc          1 X, (factorFiber 5 X m).card^2 ≤ X*(X.log2+1)^24 := by
  classical
  have eq : (factorHyperbola 25 X).card = ∑ m ∈ Finset.Icc          1 X, (factorFiber 25 X m).card := by
    let val (u : Fin 25 → ℕ) := ∏ i, u i
    have maps : Set.MapsTo val (factorHyperbola 25 X : Set (Fin 25 → ℕ)) (Finset.Icc          1 X : Set ℕ) := by
      intro u hu
      have h := Finset.mem_filter.mp                 hu
      apply Finset.mem_Icc.mpr             
      refine ⟨?_,h.2⟩
      change 0 < ∏ i, u i
      apply Finset.prod_pos              
      intro i _
      exact (Finset.mem_Icc.mp              (Fintype.mem_piFinset.mp                    h.1 i)).1
    rw [Finset.card_eq_sum_card_fiberwise                                 maps]
    apply Finset.sum_congr                rfl
    intro m hm
    congr 1
    ext u
    simp only [factorFiber,factorHyperbola,Finset.mem_filter,val]
    have := (Finset.mem_Icc.mp              hm).2
    aesop
  calc
    _ ≤ ∑ m ∈ Finset.Icc          1 X, (factorFiber 25 X m).card := by
      apply Finset.sum_le_sum                
      intro m hm
      exact factorFiber_square_le 5 X m (Finset.mem_Icc.mp              hm).2
    _ = _ := eq.symm
    _ ≤ _ := factorHyperbola_card 24 X

end A252486Research

end

section

namespace A252486Research

private theorem shiftSum_prod_eq (r : ℕ) (H : Finset ℤ) (w : ℤ → ℝ) :
    shiftSum H r (fun t => w t.prod) =
      ∑ u ∈ Fintype.piFinset                (fun _ : Fin r => H), w (∏ i, u i) := by
  classical
  induction r generalizing w with
  | zero => simp [shiftSum,Fintype.piFinset]
  | succ r ih =>
    change ∑ v ∈ H, shiftSum H r (fun t => w (v*t.prod)) = _
    have he (v : ℤ) : shiftSum H r (fun t => w (v*t.prod)) =
        ∑ u ∈ Fintype.piFinset                (fun _ : Fin r => H), w (v*∏ i, u i) := ih (fun z => w (v*z))
    simp_rw [he]
    rw [← Finset.sum_product']
    let join (p : ℤ × (Fin r → ℤ)) : Fin (r+1) → ℤ := Fin.cons p.1 p.2
    let split (f : Fin (r+1) → ℤ) : ℤ × (Fin r → ℤ) := (f 0,fun i => f i.succ)
    apply Finset.sum_bij'               (fun p _ => join p) (fun f _ => split f)
    · intro p hp
      obtain ⟨hv,ht⟩ := Finset.mem_product.mp                  hp
      exact Fintype.mem_piFinset.mpr                    (fun i => Fin.cases hv (Fintype.mem_piFinset.mp                    ht) i)
    · intro f hf
      have h := Fintype.mem_piFinset.mp                    hf
      exact Finset.mem_product.mpr                  ⟨h 0,Fintype.mem_piFinset.mpr                    (fun i => h i.succ)⟩
    · intro p _
      simp [split,join]
    · intro f _
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · intro p _
      simp [join,Fin.prod_univ_succ]

private noncomputable def signedBox (k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset                fun _ => Finset.Ioo          (-(P:ℤ)) (P:ℤ)

private def absProd {k : ℕ} (u : Fin k → ℤ) := ∏ i, (u i).natAbs

private theorem zeroShift_count (k P : ℕ) (hP : 0 < P) :
    ((signedBox k P).filter (fun u => absProd u=0)).card ≤ k*(2*P)^(k-1) := by
  classical
  let S := signedBox k P
  let H := Finset.Ioo          (-(P:ℤ)) (P:ℤ)
  let Z (i : Fin k) := S.filter (fun u => u i=0)
  have cover : S.filter (fun u => absProd u=0) ⊆ Finset.univ.biUnion           Z := by
    intro u hu
    obtain ⟨hs,hz⟩ := Finset.mem_filter.mp                 hu
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp                       hz
    apply Finset.mem_biUnion.mpr                 
    exact ⟨i,Finset.mem_univ               _,Finset.mem_filter.mpr                 ⟨hs,by simpa using hi⟩⟩
  have h0 : (0:ℤ) ∈ H := by simp [H]; omega
  have hc : H.card ≤ 2*P := by simp only [H,Int.card_Ioo]; omega
  calc
    _ ≤ (Finset.univ.biUnion           Z).card := Finset.card_le_card                   cover
    _ ≤ ∑ i : Fin k, (Z i).card := Finset.card_biUnion_le                     
    _ ≤ ∑ _i : Fin k, (2*P)^(k-1) := by
      apply Finset.sum_le_sum                
      intro i _
      have heq := Fintype.card_filter_piFinset_const_eq_of_mem                                            H i h0
      simpa [Z,S,signedBox,H] using heq.trans_le (pow_le_pow_left' hc _)
    _ = _ := by simp

private theorem signed_fiber_count (k P X m : ℕ) (hm : 0 < m) (hmX : m ≤ X) :
    ((signedBox k P).filter (fun u => absProd u=m)).card ≤
      2^k * (factorFiber k X m).card := by
  classical
  let A := ↥((signedBox k P).filter (fun u => absProd u=m))
  have mem (u : A) : (fun i => (u.val i).natAbs) ∈ factorFiber k X m := by
    have hp : absProd u.val = m := (Finset.mem_filter.mp                 u.prop).2
    apply Finset.mem_filter.mpr                
    refine ⟨Fintype.mem_piFinset.mpr                    (fun i => ?_),hp⟩
    have dvd : (u.val i).natAbs ∣ m := by
      exact (Finset.dvd_prod_of_mem                      (fun j => (u.val j).natAbs) (Finset.mem_univ               i)).trans (dvd_of_eq hp)
    exact Finset.mem_Icc.mpr              ⟨Nat.pos_of_dvd_of_pos dvd hm,(Nat.le_of_dvd             hm dvd).trans hmX⟩
  let pack (u : A) : (Fin k → Bool) × ↥(factorFiber k X m) :=
    (fun i => decide (0 ≤ u.val i),⟨_,mem u⟩)
  have inj : Function.Injective                  pack := by
    intro u v h
    apply Subtype.ext
    funext i
    have hc : decide (0 ≤ u.val i) = decide (0 ≤ v.val i) := congrFun (congrArg Prod.fst h) i
    have hlen : (u.val i).natAbs = (v.val i).natAbs :=
      congrFun (congrArg Subtype.val (congrArg Prod.snd h)) i
    by_cases hu : 0 ≤ u.val i <;> by_cases hv : 0 ≤ v.val i <;>
      simp [hu,hv] at hc <;> omega
  simpa [A] using Fintype.card_le_of_injective                            pack inj

private theorem signed_sum_bound (k P : ℕ) (hP : 0 < P) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ u ∈ signedBox k P, w (absProd u) ≤
      ((k*(2*P)^(k-1):ℕ):ℝ)*w 0 +
      (2:ℝ)^k * ∑ m ∈ Finset.Icc          1 (P^k), ((factorFiber k (P^k) m).card:ℝ)*w m := by
  classical
  let S := signedBox k P
  let X := P^k
  have maps : ∀ u ∈ S, absProd u ∈ Finset.Icc          0 X := by
    intro u hu
    apply Finset.mem_Icc.mpr             
    refine ⟨Nat.zero_le           _,?_⟩
    calc
      _ ≤ ∏ _i : Fin k, P := by
        apply Finset.prod_le_prod'                   
        intro i _
        have hi := Finset.mem_Ioo.mp              (Fintype.mem_piFinset.mp                    hu i)
        omega
      _ = _ := by simp [X]
  let count (m : ℕ) := (S.filter (fun u => absProd u = m)).card
  have heq : ∑ u ∈ S, w (absProd u) = ∑ m ∈ Finset.Icc          0 X, (count m:ℝ)* w m := by
    rw [← Finset.sum_fiberwise_of_maps_to                               maps (fun u => w (absProd u))]
    apply Finset.sum_congr                rfl
    intro m _
    trans ∑ _u ∈ S.filter (fun u => absProd u=m), w m
    · apply Finset.sum_congr                rfl
      intro u hu
      rw [(Finset.mem_filter.mp                 hu).2]
    · simp [count]
  have hI : Finset.Icc          0 X = insert 0 (Finset.Icc          1 X) := by ext m; simp; omega
  rw [heq, hI, Finset.sum_insert                 (by simp), Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (hw 0)
    exact_mod_cast zeroShift_count k P hP
  · apply Finset.sum_le_sum                
    intro m hm
    have hmem := Finset.mem_Icc.mp              hm
    have bound := signed_fiber_count k P X m hmem.1 hmem.2
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw m)
    exact_mod_cast bound

private theorem geometricCap_neg (P : ℕ) (θ : AddCircle (1:ℝ)) (m : ℤ) :
    geometricCap P θ (-m) = geometricCap P θ m := by
  rw [geometricCap,geometricCap,fourier_neg]
  have h (z : ℂ) : ‖(starRingEnd ℂ) z - 1‖ = ‖z-1‖ := by
    simpa only [map_sub,map_one] using RCLike.norm_conj (z-1)
  rw [h]
  have hc (z : ℂ) : (starRingEnd ℂ) z = 1 ↔ z=1 := by
    constructor
    · intro he
      simpa using congrArg (starRingEnd ℂ) he
    · rintro rfl
      exact map_one _
  by_cases hz : fourier m θ = 1
  · rw [if_pos ((hc _).mpr hz), if_pos hz]
  · rw [if_neg (fun he => hz ((hc _).mp he)), if_neg hz]

theorem spacingCap_nonneg (P : ℕ) (x : ℝ) : 0 ≤ spacingCap P x := by
  have hd : 0 ≤ nearestDist x := abs_nonneg _
  unfold spacingCap
  split_ifs <;> positivity

theorem spacingCap_le_cap (P : ℕ) (x : ℝ) : spacingCap P x ≤ P := by
  unfold spacingCap
  split_ifs
  · rfl
  · apply min_le_left

/-- The actual Weyl sum bound after collecting zero and nonzero shifts,
with d₆ and nearest-integer weights on ordinary positive integers. -/
theorem sixth_power_weyl_grouped (P : ℕ) (hP : 0 < P) (α : ℝ) (a b : ℤ)
    (hlen : (b-a).toNat ≤ P) :
    ‖∑ x ∈ Finset.Ico          a b, fourier (x^6) (α : AddCircle (1:ℝ))‖^32 ≤
      (2*(P:ℝ))^26 * (5*(2*(P:ℝ))^4*P +
        32*∑ m ∈ Finset.Icc          1 (P^5), ((factorFiber 5 (P^5) m).card:ℝ) *
          spacingCap P ((720*m:ℕ)*α)) := by
  apply (sixth_power_weyl P (α : AddCircle (1:ℝ)) a b hlen).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let w := fun m : ℕ => spacingCap P ((720*m:ℕ)*α)
  let S := signedBox 5 P
  have sum_bound := signed_sum_bound 5 P hP w (fun m => spacingCap_nonneg _ _)
  have w0 : w 0 = P := by simp [w,spacingCap,nearestDist]
  rw [shiftSum_prod_eq 5 _ (fun z => geometricCap P (α:AddCircle (1:ℝ)) (720*z))]
  calc
    _ ≤ ∑ u ∈ S, w (absProd u) := by
      apply Finset.sum_le_sum                
      intro u _
      let z := ∏ i, u i
      have hz : z.natAbs = absProd u := map_prod Int.natAbsHom u Finset.univ          
      have hnat : (absProd u:ℤ) = |z| := by rw [← hz,Int.natCast_natAbs]
      have hg : geometricCap P (α:AddCircle (1:ℝ)) (720*z) =
          geometricCap P (α:AddCircle (1:ℝ)) (720*(absProd u:ℤ)) := by
        rw [hnat]
        rcases le_or_gt 0 z with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, geometricCap_neg]
      apply hg.trans_le
      simpa only [w,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
        geometricCap_le_spacingCap P α (720*(absProd u:ℤ))
    _ ≤ _ := by
      rw [w0] at sum_bound
      norm_num [w] at sum_bound ⊢
      exact sum_bound

/-- Cauchy-Schwarz and the divisor moment remove multiplicities, leaving only
one ordinary spacing sum. -/
theorem weighted_divisor_cauchy (Y P : ℕ) (α : ℝ) :
    (∑ m ∈ Finset.Icc          1 Y, ((factorFiber 5 Y m).card:ℝ) *
       spacingCap P ((720*m:ℕ)*α))^2 ≤
     ((Y:ℝ)*((Y.log2:ℝ)+1)^24) *
       ((P:ℝ)* ∑ z ∈ Finset.Icc          1 (720*Y), spacingCap P (z*α)) := by
  classical
  let s := Finset.Icc          1 Y
  let B (m : ℕ) := spacingCap P ((m:ℝ)*α)
  have elem (m : ℕ) : B m^2 ≤ P*B m := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (spacingCap_le_cap _ _) (spacingCap_nonneg _ _)
  have push : ∑ m ∈ s, B (720*m) ≤ ∑ z ∈ Finset.Icc          1 (720*Y), B z := by
    let g (x:ℕ) := 720*x
    have inj : Set.InjOn         g (s:Set ℕ) := by intro x _ y _ h; dsimp [g] at h; omega
    have sub : s.image g ⊆ Finset.Icc          1 (720*Y) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp                hz
      have := Finset.mem_Icc.mp              hx
      apply Finset.mem_Icc.mpr             
      dsimp [g]
      omega
    rw [← Finset.sum_image                inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg                                     sub (fun z _ _ => spacingCap_nonneg _ _)
  have bd : ∑ m ∈ s, ((factorFiber 5 Y m).card:ℝ)^2 ≤ (Y:ℝ)*((Y.log2:ℝ)+1)^24 := by
    exact_mod_cast fifth_divisor_second_moment Y
  have be : ∑ m ∈ s, B (720*m)^2 ≤ P * ∑ z ∈ Finset.Icc          1 (720*Y), B z := calc
    _ ≤ ∑ m ∈ s, (P:ℝ)*B (720*m) := Finset.sum_le_sum                 fun m _ => elem _
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left push (by positivity)
  exact (Finset.sum_mul_sq_le_sq_mul_sq                              s (fun m => ((factorFiber 5 Y m).card:ℝ))
    (fun m => B (720*m))).trans (mul_le_mul bd be (Finset.sum_nonneg                 fun _ _ => sq_nonneg _) (by positivity))

end A252486Research

end

section

namespace A252486Research

private noncomputable def spacingResidual (α : ℝ) (m : ℕ) : ℝ :=
  m*α - (round (m*α) : ℤ)

private noncomputable def slot (q : ℕ) (α : ℝ) (m : ℕ) : ℕ :=
  ⌊2*(q:ℝ)*|spacingResidual α m|⌋₊

private theorem block_gap {q m n : ℕ} (hq : 0 < q) (hb : (2*m)/q = (2*n)/q) :
    |(m:ℝ)-n| < (q:ℝ)/2 := by
  have hm := Nat.mod_add_div               (2*m) q
  have hn := Nat.mod_add_div               (2*n) q
  have hm' := Nat.mod_lt          (2*m) hq
  have hn' := Nat.mod_lt          (2*n) hq
  rw [hb] at hm
  have h1 : (2:ℤ)*m < 2*n+q := by omega
  have h2 : (2:ℤ)*n < 2*m+q := by omega
  have r1 : (2:ℝ)*m < 2*n+q := by exact_mod_cast h1
  have r2 : (2:ℝ)*n < 2*m+q := by exact_mod_cast h2
  rw [abs_lt]
  constructor <;> linarith

private theorem slot_gap {q m n : ℕ} (α : ℝ) (hq : 0<q)
    (hs : (0 ≤ spacingResidual α m) ↔ 0 ≤ spacingResidual α n)
    (hc : slot q α m = slot q α n) :
    (q:ℝ)*|spacingResidual α m - spacingResidual α n| < 1/2 := by
  have qm := Nat.floor_le            (show 0 ≤ 2*(q:ℝ)*|spacingResidual α m| by positivity)
  have qn := Nat.floor_le            (show 0 ≤ 2*(q:ℝ)*|spacingResidual α n| by positivity)
  have m1 := Nat.lt_floor_add_one                    (2*(q:ℝ)*|spacingResidual α m|)
  have n1 := Nat.lt_floor_add_one                    (2*(q:ℝ)*|spacingResidual α n|)
  change (slot q α m:ℝ) ≤ _ at qm
  change (slot q α n:ℝ) ≤ _ at qn
  change _ < (slot q α m:ℝ)+1 at m1
  change _ < (slot q α n:ℝ)+1 at n1
  rw [hc] at qm m1
  have eq : |spacingResidual α m - spacingResidual α n| = abs (|spacingResidual α m| - |spacingResidual α n|) := by
    by_cases h : 0 ≤ spacingResidual α m
    · rw [abs_of_nonneg h,abs_of_nonneg (hs.mp h)]
    · rw [abs_of_neg (lt_of_not_ge h),abs_of_neg (lt_of_not_ge (mt hs.mpr h)),neg_sub_neg,abs_sub_comm]
  rw [eq, ← abs_of_nonneg (show 0 ≤ (q:ℝ) by positivity), ← abs_mul, abs_lt, mul_sub]
  constructor <;> linarith

/-- A short block, a sign of the signed nearest-integer error, and a subinterval
index distinguish every summation index when α is approximated by a/q. -/
private theorem phase_tag_injective {a : ℤ} {q : ℕ} {α : ℝ} (hq : 0<q)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ)) {m n : ℕ}
    (hb : (2*m)/q = (2*n)/q) (hs : (0 ≤ spacingResidual α m) ↔ 0 ≤ spacingResidual α n)
    (hc : slot q α m = slot q α n) : m=n := by
  let d : ℤ := (m:ℤ)-n
  let k : ℤ := round (m*α) - round (n*α)
  let z : ℤ := a*d-q*k
  have qr : (0:ℝ) < q := by exact_mod_cast hq
  have db : |(d:ℝ)| < q/2 := by simpa [d] using block_gap hq hb
  have small : |(z:ℝ)| < 1 := calc
    _ = |(q:ℝ)*(spacingResidual α m - spacingResidual α n) - (q*α-a)*d| := by
      congr 1
      dsimp [z,d,k,spacingResidual]
      push_cast
      ring
    _ ≤ |(q:ℝ)*(spacingResidual α m - spacingResidual α n)| + |(q*α-a)*d| := abs_sub _ _
    _ < 1 := by
      rw [abs_mul,abs_mul,abs_of_pos qr]
      have h1 := slot_gap α hq hs hc
      have h2 := mul_le_mul_of_nonneg_right approx (abs_nonneg (d:ℝ))
      have h3 : 1/(q:ℝ)*|(d:ℝ)| < 1/2 := by
        rw [one_div,inv_mul_eq_div,(div_lt_iff₀ qr)]
        linarith
      linarith
  have z0 : z=0 := by
    have hz : |z| < 1 := by exact_mod_cast small
    rw [abs_lt] at hz
    omega
  have vz : (q:ℤ) ∣ a*d := ⟨k,sub_eq_zero.mp z0⟩
  have hdvd := cop.dvd_of_dvd_mul_left vz
  have absd : d.natAbs < (q:ℤ).natAbs := by
    have h1 : |d| < (q:ℤ) := by exact_mod_cast (show |(d:ℝ)| < q by linarith)
    simpa only [Int.natAbs_natCast, ← Int.natCast_natAbs, Nat.cast_lt] using h1
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd absd
  dsimp [d] at this
  omega

/-- Explicit spacing bound for the ordinary unweighted sum of truncations.
The integer q need only be positive. -/
theorem rational_spacing (P X q : ℕ) (a : ℤ) (α : ℝ) (hq : 0 < q)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ)) :
    ∑ m ∈ Finset.Icc          1 X, spacingCap P (m*α) ≤
      4*((X:ℝ)/q+1)*(P+q*(1+Real.log        q)) := by
  classical
  let S := Finset.Icc          1 X
  let blocks := (2*X)/q+1
  let T := Finset.range            blocks ×ˢ ((Finset.univ           : Finset Bool) ×ˢ Finset.Icc          0 q)
  let tag (m:ℕ) : ℕ × Bool × ℕ :=
    ((2*m)/q,decide (0 ≤ spacingResidual α m),slot q α m)
  let W (j : ℕ) : ℝ := if j=0 then P else (q:ℝ)/j
  have qr : (0:ℝ) < q := by exact_mod_cast hq
  have nw (j : ℕ) : 0 ≤ W j := by dsimp [W]; split_ifs <;> positivity
  have maps : ∀ m ∈ S, tag m ∈ T := by
    intro m hm
    have hmx := (Finset.mem_Icc.mp              hm).2
    apply Finset.mem_product.mpr                 
    refine ⟨Finset.mem_range.mpr                (Nat.lt_succ_of_le                 (Nat.div_le_div_right (by omega))),?_⟩
    apply Finset.mem_product.mpr                 
    refine ⟨Finset.mem_univ               _,Finset.mem_Icc.mpr              ⟨Nat.zero_le           _,?_⟩⟩
    have sm : |spacingResidual α m| ≤ 1/2 := abs_sub_round _
    have bound : 2*(q:ℝ)*|spacingResidual α m| ≤ q := by
      nlinarith [mul_le_mul_of_nonneg_left sm qr.le]
    simpa [slot,tag] using Nat.floor_mono bound
  have inj : Set.InjOn         tag (S : Set ℕ) := by
    intro m _ n _ h
    apply phase_tag_injective hq cop approx (congrArg Prod.fst h) _ (congrArg (fun p => p.2.2) h)
    have hc : decide (0 ≤ spacingResidual α m) = decide (0 ≤ spacingResidual α n) := congrArg (fun p => p.2.1) h
    by_cases hm : 0 ≤ spacingResidual α m <;> by_cases hn : 0 ≤ spacingResidual α n <;> simp_all only [decide_true,decide_false,iff_self,Bool.false_eq_true,Bool.true_eq_false]
  have term (m:ℕ) : spacingCap P (m*α) ≤ W (slot q α m) := by
    have hdnn : 0 ≤ nearestDist (m*α) := abs_nonneg _
    have flo := Nat.floor_le            (show 0 ≤ 2*(q:ℝ)*|spacingResidual α m| by positivity)
    change (slot q α m:ℝ) ≤ 2*(q:ℝ)*nearestDist (m*α) at flo
    by_cases h0 : slot q α m = 0
    · simp only [W,h0,if_true,spacingCap]
      split_ifs <;> first | exact le_rfl | exact min_le_left _ _
    · have hslot : (0:ℝ)<slot q α m := by exact_mod_cast Nat.pos_of_ne_zero                  h0
      have hd : 0 < nearestDist (m*α) := by
        by_contra! h
        have := le_antisymm h hdnn
        rw [this, mul_zero] at flo
        linarith
      simp only [W,h0,if_false,spacingCap,hd.ne']
      apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ (by positivity) hslot).mpr
      linarith
  have cells : ∑ j ∈ Finset.Icc          0 q, W j ≤ P+q*(1+Real.log        q) := by
    have hI : Finset.Icc          0 q = insert 0 (Finset.Icc          1 q) := by ext i; simp; omega
    rw [hI,Finset.sum_insert                 (by simp)]
    change (if (0:ℕ)=0 then (P:ℝ) else _) + _ ≤ _
    simp only [if_true,add_le_add_iff_left]
    have frac : ∑ j ∈ Finset.Icc          1 q, W j = (q:ℝ) * (harmonic q:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum,Finset.mul_sum]
      apply Finset.sum_congr                rfl
      intro j hj
      have hjp := (Finset.mem_Icc.mp              hj).1
      simp [W,show j ≠ 0 by omega,div_eq_mul_inv]
    rw [frac]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) qr.le
  have count : (blocks:ℝ) ≤ 2*(X:ℝ)/q+1 := by
    have h := Nat.div_mul_le_self                   (2*X) q
    have hn : ((2*X/q:ℕ):ℝ) * ↑q ≤ 2*(X:ℝ) := by exact_mod_cast h
    simpa [blocks] using add_le_add_right ((le_div_iff₀ qr).mpr hn) 1
  have non : 0 ≤ (P:ℝ)+q*(1+Real.log        q) := by
    have hlog := Real.log_nonneg               (show 1 ≤ (q:ℝ) by exact_mod_cast hq)
    positivity
  calc
    _ ≤ ∑ m ∈ S, W (tag m).2.2 := Finset.sum_le_sum                 fun m _ => term m
    _ = ∑ t ∈ S.image tag, W t.2.2 := (Finset.sum_image                (f := fun t : ℕ × Bool × ℕ => W t.2.2) inj).symm
    _ ≤ ∑ t ∈ T, W t.2.2 := Finset.sum_le_sum_of_subset_of_nonneg                                    
      (Finset.image_subset_iff.mpr                       maps) (fun t _ _ => nw _)
    _ = (blocks:ℝ)*2*∑ j ∈ Finset.Icc          0 q, W j := by
      simp [T,Finset.sum_product, mul_assoc,two_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ cells (Finset.sum_nonneg                 fun _ _ => nw _) (by positivity)
      rw [mul_div_assoc] at count
      linarith

end A252486Research

end

section

namespace A252486Research

/-- Dyadic margin for every logarithmic and absolute constant in the bound. -/
private theorem minor_margins (e : ℕ) (he : 7730 ≤ e) :
    6*(e+1)+10 ≤ 2^(e/1000+10) ∧
    2^16*(2^(e/1000+10))^25*(2^(13*e/32))^2 ≤ 2^(7*e/8) ∧
    2^(13*e/32) ≤ 2^e := by
  have hlin : ∀ k : ℕ, 6 ≤ k → 6*(k+1) ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hpow := hlin (e/1000) (by omega)
  have base : 2^(e/1000+10) = 1024 * 2^(e/1000) := by
    rw [pow_add]; ring
  refine ⟨by omega,?_,?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem approx_algebra (p q K A : ℝ) (hp : 1 ≤ p) (hA : 1 ≤ A) (hK : 0<K)
    (hkq : K≤q) (hkp : K≤p) (hbig : q*K≤2*p^6) :
    4*(720*p^5/q+1)*(p+q*A)*K ≤ 65536*p^6*A := by
  have qpos := lt_of_lt_of_le hK hkq
  have pp : p ≤ p^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 6)
  have kq : K/q ≤ 1 := (div_le_one qpos).mpr hkq
  have c1 : 720*p^6*(K/q) ≤ 720*p^6*A := by gcongr; exact kq.trans hA
  have c2 : 720*p^5*A*K ≤ 720*p^6*A := calc
    _ ≤ 720*p^5*A*p := by gcongr
    _ = _ := by ring
  have c3 : p*K ≤ p^6*A := calc
    _ ≤ p*p := by gcongr
    _ = p^2 := by ring
    _ ≤ p^6 := pow_le_pow_right₀ hp (by decide)
    _ ≤ p^6*A := le_mul_of_one_le_right (by positivity) hA
  have c4 : q*A*K ≤ 2*p^6*A := by
    rw [mul_right_comm]; gcongr
  have eq : 4*(720*p^5/q+1)*(p+q*A)*K =
      4*(720*p^6*(K/q) + 720*p^5*A*K + p*K + q*A*K) := by
    field_simp
    ring
  rw [eq]
  nlinarith [show 0 ≤ p^6*A by positivity]

private theorem divisor_weight_small (p A B K D : ℝ) (hp : 1 ≤ p) (_hA : 1 ≤ A)
    (hB : 0 < B) (hK : 0 < K) (hD : 0 ≤ D)
    (budget : 65536*A^25*B^2 ≤ K)
    (bound : D^2*K ≤ 65536*p^12*A^25) : D*B ≤ p^6 := by
  have h1 := mul_le_mul_of_nonneg_right bound (sq_nonneg B)
  have h2 := mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ p^12)
  have h3 : (D*B)^2 * K ≤ (p^6)^2 * K := by nlinarith only [h1,h2]
  have h4 := (mul_le_mul_iff_left₀ hK).mp h3
  exact (sq_le_sq₀ (mul_nonneg hD hB.le) (by positivity)).mp h4

private theorem enlarge_spacing (t c p q l A : ℝ) (h : t ≤ c*(p+q*l))
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hl : l ≤ A) : t ≤ c*(p+q*A) :=
  h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl hq) p) hc)


private theorem spacing_normalize (P q K A : ℕ) (a : ℤ) (α : ℝ)
    (qpos : 0<q) (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ))
    (hP : (1:ℝ)≤P) (hA : (1:ℝ)≤A) (hK : (0:ℝ)<K)
    (hkq' : (K:ℝ)≤q) (hkp' : (K:ℝ)≤P) (hqhi' : (q:ℝ)*K ≤ 2*(P:ℝ)^6)
    (hlog : 1+Real.log        q ≤ (A:ℝ)) :
    (∑ z ∈ Finset.Icc          1 (720*P^5 : ℕ), spacingCap P ((z:ℝ)*α)) * K ≤ 65536*(P:ℝ)^6*A := by
  have castX : ((720*P^5:ℕ):ℝ) = 720*(P:ℝ)^5 := by push_cast; ring
  have ht := rational_spacing P (720*P^5) q a α qpos cop approx
  rw [castX] at ht
  have nonc : (0:ℝ) ≤ 4*(720*(P:ℝ)^5/q+1) := by positivity
  have hnext := enlarge_spacing _ (4*(720*(P:ℝ)^5/q+1)) P q (1+Real.log        q) A
    ht nonc (Nat.cast_nonneg               _) hlog
  exact (mul_le_mul_of_nonneg_right hnext hK.le).trans
    (approx_algebra P q K A hP hA hK hkq' hkp' hqhi')

private theorem combine_cauchy (p A t k d L : ℝ) (hp : 0≤p) (hA : 0≤A) (ht : 0≤t)
    (hk : 0≤k) (hl : 0≤L) (hla : L≤A) (bound : d^2 ≤ p^5*L^24*(p*t))
    (ts : t*k ≤ 65536*p^6*A) : d^2*k ≤ 65536*p^12*A^25 := calc
  _ ≤ (p^5*L^24*(p*t))*k := mul_le_mul_of_nonneg_right bound hk
  _ ≤ (p^5*A^24*(p*t))*k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hla 24) (by positivity))
    (mul_nonneg hp ht)) hk
  _ = p^6*A^24*(t*k) := by ring
  _ ≤ p^6*A^24*(65536*p^6*A) := mul_le_mul_of_nonneg_left ts (by positivity)
  _ = _ := by ring

set_option maxRecDepth 10000 in
private theorem finish_point (p b t d F : ℝ) (hp : 0≤p) (hb : 0≤b) (hbscale : b=t*2^48)
    (hbp : b≤p) (dB : d*b ≤ p^6) (f : F ≤ (2*p)^26*(5*(2*p)^4*p+32*d)) :
    F*t ≤ p^32 := by
  have hFB := mul_le_mul_of_nonneg_right f hb
  have h1 := mul_le_mul_of_nonneg_left hbp (pow_nonneg hp 31)
  have h2 := mul_le_mul_of_nonneg_left dB (pow_nonneg hp 26)
  calc
    _ = (F*b)/2^48 := by rw [hbscale]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hFB.trans (by
      nlinarith only [h1,h2,pow_nonneg hp 32]))

set_option maxHeartbeats 2500000 in
/-- Dyadic form of the pointwise minor-arc saving. K is chosen below the
Dirichlet major-arc cutoff, with room for simple integer floor estimates. -/
theorem minor_weyl_pointwise (P q : ℕ) (a : ℤ) (α : ℝ) (lo hi : ℤ)
    (hlarge : 7730 ≤ P.log2) (hlen : (hi-lo).toNat ≤ P)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ))
    (qlo : 2^(7*P.log2/8) ≤ q) (qhi : q*2^(7*P.log2/8) ≤ 2*P^6) :
    ‖∑ x ∈ Finset.Ico          lo hi, fourier (x^6) (α : AddCircle (1:ℝ))‖^32 *
      (2:ℝ)^(13*P.log2/32-48) ≤ (P:ℝ)^32 := by
  let e := P.log2
  let A : ℕ := 2^(e/1000+10)
  let B : ℕ := 2^(13*e/32)
  let K : ℕ := 2^(7*e/8)
  have he : 7730 ≤ e := hlarge
  have pp : 0<P := by
    by_contra! hp
    have pz : P=0 := by omega
    rw [pz] at hlarge
    exact (by decide : ¬ 7730 ≤ Nat.log2 0) hlarge
  have eLo : 2^e ≤ P := (Nat.le_log2           pp.ne').mp le_rfl
  have eHi : P < 2^(e+1) := (Nat.log2_lt           pp.ne').mp (Nat.lt_succ_self                _)
  have kpos : 0<K := pow_pos (by decide) _
  have apos : 0<A := pow_pos (by decide) _
  have bpos : 0<B := pow_pos (by decide) _
  have hkq : K≤q := qlo
  have hkp : K≤P := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7*e/8 ≤ e)).trans eLo
  have qpos := kpos.trans_le hkq
  obtain ⟨size,budget,hbe⟩ := minor_margins e he
  have hbp : B≤P := hbe.trans eLo
  have bd : (P^5).log2+1 ≤ A := by
    have hhi : P^5 < 2^((e+1)*5) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left eHi (by decide : 5 ≠ 0)
    have hlog := (Nat.log2_lt (pow_ne_zero 5 pp.ne')).mpr hhi
    dsimp [A]; omega
  have qbound : q ≤ 2*P^6 := by
    have hh : q ≤ q*K := Nat.le_mul_of_pos_right                       q kpos
    exact hh.trans qhi
  have qbin : q ≤ 2^(6*(e+1)+1) := calc
    _ ≤ 2*P^6 := qbound
    _ ≤ 2*(2^(e+1))^6 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left eHi.le 6)
    _ = _ := by rw [← pow_mul, pow_succ, Nat.mul_comm (e+1) 6, Nat.mul_comm]
  have hlog : 1+Real.log        q ≤ (A:ℝ) := by
    have qb : (q:ℝ) ≤ (2:ℝ)^(6*(e+1)+1) := by exact_mod_cast qbin
    have h := Real.log_le_log               (by exact_mod_cast qpos) qb
    rw [Real.log_pow] at h
    have h2 : Real.log        2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos                          (by norm_num : (0:ℝ)<2)]
    have hs : 6*(e+1)+2 ≤ A := by dsimp [A]; omega
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤((6*(e+1)+1:ℕ):ℝ))
    exact le_trans (by exact_mod_cast (show (1:ℝ)+Real.log        q ≤ ((6*(e+1)+2:ℕ):ℝ) by
      push_cast at h hmul ⊢; linarith)) (by exact_mod_cast hs)
  let D : ℝ := ∑ m ∈ Finset.Icc          1 (P^5), ((factorFiber 5 (P^5) m).card:ℝ) *
        spacingCap P ((720*m:ℕ)*α)
  let T : ℝ := ∑ z ∈ Finset.Icc          1 (720*P^5 : ℕ), spacingCap P ((z:ℝ)*α)
  have dpos : 0≤D := by
    dsimp only [D]
    apply Finset.sum_nonneg                
    intro m _
    exact mul_nonneg (Nat.cast_nonneg               _) (spacingCap_nonneg _ _)
  have tpos : 0≤T := by
    dsimp only [T]
    apply Finset.sum_nonneg                
    intro z _
    exact spacingCap_nonneg _ _
  have hK : (0:ℝ)<K := by exact_mod_cast kpos
  have hP : (1:ℝ)≤P := by exact_mod_cast pp
  have hA : (1:ℝ)≤A := by exact_mod_cast apos
  have hkq' : (K:ℝ)≤q := by exact_mod_cast hkq
  have hkp' : (K:ℝ)≤P := by exact_mod_cast hkp
  have hqhi' : (q:ℝ)*K ≤ 2*(P:ℝ)^6 := by exact_mod_cast qhi
  have ts : T * K ≤ 65536*(P:ℝ)^6*A :=
    spacing_normalize P q K A a α qpos cop approx hP hA hK hkq' hkp' hqhi' hlog
  have ds : D^2*K ≤ 65536*(P:ℝ)^12*A^25 := by
    have h := weighted_divisor_cauchy (P^5) P α
    change D^2 ≤ ((P^5:ℕ):ℝ)*(((P^5).log2:ℝ)+1)^24*((P:ℝ)*T) at h
    push_cast at h
    have hbl : ((P^5).log2:ℝ)+1 ≤ A := by exact_mod_cast bd
    exact combine_cauchy P A T K D (((P^5).log2:ℝ)+1) (Nat.cast_nonneg               _) (Nat.cast_nonneg               _)
      tpos hK.le (add_nonneg (Nat.cast_nonneg               _) zero_le_one) hbl h ts
  have hbu : 65536*(A:ℝ)^25*(B:ℝ)^2 ≤ K := by exact_mod_cast budget
  have dB := divisor_weight_small P A B K D hP hA (Nat.cast_pos.mpr            bpos) hK dpos hbu ds
  have f := sixth_power_weyl_grouped P pp α lo hi hlen
  change _ ≤ (2*(P:ℝ))^26*(5*(2*(P:ℝ))^4*P+32*D) at f
  have hbp' : (B:ℝ) ≤ P := Nat.cast_le.mpr hbp
  have bscale : (B:ℝ) = (2:ℝ)^(13*e/32-48)*2^48 := by
    change ((2^(13*e/32):ℕ):ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show 13*e/32-48+48 = 13*e/32 by omega]
  exact finish_point P B ((2:ℝ)^(13*e/32-48)) D _ (Nat.cast_nonneg               _) (Nat.cast_nonneg               _)
    bscale hbp' dB f

end A252486Research

end

section

namespace A252486Research

/-- Consecutive sixth powers on a range starting at X are more than X^6 apart. -/
private theorem sixth_gap {X x y : ℕ} (hx : X ≤ x) (hxy : x < y) :
    x^6 + X^5 < y^6 := by
  have hpow : X^5 ≤ x^5 := Nat.pow_le_pow_left hx 5
  have hstep : (x+1)^6 ≤ y^6 := Nat.pow_le_pow_left hxy 6
  calc
    x^6 + X^5 ≤ x^6 + x^5 := by omega
    _ < (x+1)^6 := by
      ring_nf
      omega
    _ ≤ y^6 := hstep

/-- The defining inequality (8 X_{i+1})^6 ≤ X_i^5 makes the ranges decreasing. -/
theorem diminishing_antitone (X : ℕ → ℕ)
    (step : ∀ i, (8 * X (i+1))^6 ≤ X i ^ 5) : Antitone X := by
  apply antitone_nat_of_succ_le
  intro i
  by_contra! h
  have hp : (X i + 1)^6 ≤ (8 * X (i+1))^6 :=
    Nat.pow_le_pow_left (by omega) 6
  have hs := step i
  have hg := sixth_gap (X := X i) (x := X i) (y := X i + 1) (by omega) (by omega)
  omega

/-- A sum of up to 16 sixth powers from later ranges cannot bridge the gap
between distinct sixth powers in the leading range. -/
private theorem later_sum {n s : ℕ} (hn : n ≤ 16) {X : ℕ → ℕ} (hX : Antitone X)
    (step : ∀ i, (8 * X (i+1))^6 ≤ X i ^ 5)
    (x : Fin n → ℕ) (bounds : ∀ i, x i ≤ 2 * X (s+1+i.val)) :
    ∑ i, (x i)^6 ≤ X s ^ 5 := by
  calc
    ∑ i, (x i)^6 ≤ ∑ _i : Fin n, (2 * X (s+1))^6 := by
      apply Finset.sum_le_sum
      intro i _
      apply Nat.pow_le_pow_left
      exact (bounds i).trans (Nat.mul_le_mul_left 2 (hX (by omega)))
    _ = n * (2 * X (s+1))^6 := by simp
    _ ≤ 16 * (2 * X (s+1))^6 := Nat.mul_le_mul_right _ hn
    _ ≤ (8 * X (s+1))^6 := by
      rw [mul_pow, mul_pow]
      norm_num
      omega
    _ ≤ X s ^ 5 := step s

/-- Ordered tuples from any consecutive block of at most 16 diminishing
ranges are uniquely determined by the sum of their sixth powers. -/
theorem diminishing_unique {X : ℕ → ℕ} (step : ∀ i, (8 * X (i+1))^6 ≤ X i ^ 5)
    {n : ℕ} (hn : n ≤ 16) (s : ℕ) (x y : Fin n → ℕ)
    (hx : ∀ i, X (s+i.val) ≤ x i ∧ x i < 2 * X (s+i.val))
    (hy : ∀ i, X (s+i.val) ≤ y i ∧ y i < 2 * X (s+i.val))
    (hsum : ∑ i, (x i)^6 = ∑ i, (y i)^6) : x = y := by
  induction n generalizing s with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hX := diminishing_antitone X step
    have tx := later_sum (s := s) (by omega : n ≤ 16) hX step (fun i => x i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hx i.succ).2.le)
    have ty := later_sum (s := s) (by omega : n ≤ 16) hX step (fun i => y i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hy i.succ).2.le)
    have hx0 : X s ≤ x 0 := by simpa using (hx 0).1
    have hy0 : X s ≤ y 0 := by simpa using (hy 0).1
    have first : x 0 = y 0 := by
      rcases lt_trichotomy (x 0) (y 0) with lt | eq | gt
      · have := sixth_gap hx0 lt
        omega
      · exact eq
      · have := sixth_gap hy0 gt
        omega
    rw [first] at hsum
    have tails := ih (by omega) (s+1) (fun i => x i.succ) (fun i => y i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy i.succ)
      (Nat.add_left_cancel hsum)
    funext i
    exact Fin.cases first (fun j => congrFun tails j) i

/-- Shifting the coordinate u_i ∈ [0,X_i) gives the sum on [X_i,2X_i). -/
def diminishingSum (X : ℕ → ℕ) (n s : ℕ) (u : (i : Fin n) → Fin (X (s+i.val))) : ℕ :=
  ∑ i, (X (s+i.val) + (u i).val)^6

theorem diminishingSum_injective {X : ℕ → ℕ}
    (step : ∀ i, (8 * X (i+1))^6 ≤ X i ^ 5)
    (n : ℕ) (hn : n ≤ 16) (s : ℕ) : Function.Injective (diminishingSum X n s) := by
  intro a b hab
  have bounds (u : (i : Fin n) → Fin (X (s+i.val))) (i : Fin n) :
      X (s+i.val) ≤ X (s+i.val) + (u i).val ∧
      X (s+i.val) + (u i).val < 2 * X (s+i.val) := by
    have := (u i).isLt
    omega
  have eq := diminishing_unique step hn s _ _ (bounds a) (bounds b) hab
  funext i
  exact Fin.ext (Nat.add_left_cancel                   (congrFun eq i))

/-- On integer ranges, the exact number of equal-sum tuple pairs is the
product of the lengths. This is the discrete count in the mean-value estimate. -/
theorem diminishing_collision_count {X : ℕ → ℕ}
    (step : ∀ i, (8 * X (i+1))^6 ≤ X i ^ 5)
    (n : ℕ) (hn : n ≤ 16) (s : ℕ) :
    Fintype.card            {p : ((i : Fin n) → Fin (X (s+i.val))) ×
                       ((i : Fin n) → Fin (X (s+i.val))) //
        diminishingSum X n s p.1 = diminishingSum X n s p.2} =
        ∏ i : Fin n, X (s+i.val) := by
  classical
  have inj := diminishingSum_injective step n hn s
  let e : {p : ((i : Fin n) → Fin (X (s+i.val))) ×
               ((i : Fin n) → Fin (X (s+i.val))) //
        diminishingSum X n s p.1 = diminishingSum X n s p.2} ≃
        ((i : Fin n) → Fin (X (s+i.val))) :=
    { toFun := fun p => p.val.1
      invFun := fun v => ⟨(v,v), rfl⟩
      left_inv := fun ⟨⟨a,b⟩, h⟩ => by
        have hab : a = b := inj h
        subst b
        rfl
      right_inv := fun _ => rfl }
  simpa [Fintype.card_pi] using Fintype.card_congr                  e

open MeasureTheory AddCircle

/-- Parseval for a finite sum of distinct integer frequencies on the unit circle. -/
private theorem fourier_sum_mean {ι : Type*} [Fintype ι] (k : ι → ℤ) (hk : Function.Injective                  k) :
    ∫ θ : AddCircle (1 : ℝ), ‖∑ u, fourier (k u) θ‖ ^ 2 ∂haarAddCircle =
      (Fintype.card            ι : ℝ) := by
  classical
  have ho := (orthonormal_fourier (T := (1 : ℝ))).comp k hk
  have h := ho.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) Finset.univ          
  let F : C(AddCircle (1 : ℝ), ℂ) := ∑ u, fourier (k u)
  have hi := MeasureTheory.ContinuousMap.inner_toLp haarAddCircle F F
  simp only [F, map_sum] at hi
  simp only [one_smul, Function.comp_apply, fourierLp, map_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  have hh := hi.symm.trans h
  apply Complex.ofReal_injective                       
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hh
  have move := (integral_ofReal (𝕜 := ℂ) (μ := (haarAddCircle : Measure (AddCircle (1:ℝ))))
    (f := fun θ : AddCircle (1:ℝ) => ‖∑ u, fourier (k u) θ‖ ^ 2)).symm
  exact move.trans (by simpa using hh)

private theorem fourier_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℤ) (θ : AddCircle (1 : ℝ)) :
    fourier (∑ i ∈ t, f i) θ = ∏ i ∈ t, fourier (f i) θ := by
  classical
  induction t using Finset.induction_on                   with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert                 ha, Finset.prod_insert                  ha, fourier_add, ih]

/-- Exact squared norm integral of the product of all diminishing-range Weyl sums. -/
theorem diminishing_mean_value {X : ℕ → ℕ} (step : ∀ i, (8 * X (i+1))^6 ≤ X i ^ 5)
    (n : ℕ) (hn : n ≤ 16) (s : ℕ) :
    ∫ θ : AddCircle (1 : ℝ),
      ‖∏ i : Fin n, ∑ j : Fin (X (s+i.val)),
         fourier (((X (s+i.val) + j.val)^6 : ℕ) : ℤ) θ‖^2 ∂haarAddCircle =
        ((∏ i : Fin n, X (s+i.val) : ℕ) : ℝ) := by
  classical
  have hk : Function.Injective                  (fun u => (diminishingSum X n s u : ℤ)) :=
    Nat.cast_injective.comp (diminishingSum_injective step n hn s)
  have eq (θ : AddCircle (1 : ℝ)) :
      (∏ i : Fin n, ∑ j : Fin (X (s+i.val)),
         fourier (((X (s+i.val) + j.val)^6 : ℕ) : ℤ) θ) =
      ∑ u, fourier (diminishingSum X n s u : ℤ) θ := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr                rfl
    intro u _
    simp only [diminishingSum, Nat.cast_sum]
    exact (fourier_finset_sum _ _ _).symm
  simp_rw [eq]
  simpa [Fintype.card_pi] using fourier_sum_mean _ hk

end A252486Research

end

section

open MeasureTheory AddCircle
namespace A252486Research

noncomputable def minorBroad (P : ℕ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∑ x ∈ Finset.Ico          1 P, fourier ((x:ℤ)^6) θ

noncomputable def minorSmall (P : ℕ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∏ i : Fin 16, ∑ x ∈ Finset.Ico          (dyadicWidth P i) (2*dyadicWidth P i),
    fourier ((x:ℤ)^6) θ

def minorMass (P : ℕ) : ℕ := ∏ i : Fin 16, dyadicWidth P i

theorem minorSmall_continuous (P : ℕ) : Continuous (minorSmall P) := by
  unfold minorSmall
  exact continuous_finsetProd _ fun i _ => continuous_finsetSum _ fun x _ => (fourier _).continuous

theorem minorMass_pos (P : ℕ) (hp : 2^7730 ≤ P) : 0 < minorMass P :=
  Finset.prod_pos               fun i _ => (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le (binary_lower hp i.isLt)

private theorem interval_sum_fin (X : ℕ) (θ : AddCircle (1:ℝ)) :
    (∑ x ∈ Finset.Ico          X (2*X), fourier ((x:ℤ)^6) θ) =
     ∑ j : Fin X, fourier (((X+j.val)^6:ℕ):ℤ) θ := by
  classical
  refine Finset.sum_bij'               (fun x h => (⟨x-X, by have := Finset.mem_Ico.mp              h; omega⟩ : Fin X))
    (fun j _ => X+j.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro j _
    apply Finset.mem_Ico.mpr             
    have := j.isLt
    omega
  · intro x hx
    have := Finset.mem_Ico.mp              hx
    simp; omega
  · intro j _
    apply Fin.ext
    simp
  · intro x hx
    have := Finset.mem_Ico.mp              hx
    simp only
    rw [show X + (x-X) = x by omega]
    simp

theorem minorSmall_mean (P : ℕ) (b : ℝ) :
    ∫ α in Set.Ioc b (b+1), ‖minorSmall P (α:AddCircle (1:ℝ))‖^2 =
      (minorMass P:ℝ) := by
  have h := diminishing_mean_value (binary_step P) 16 (by decide) 0
  rw [AddCircle.integral_haarAddCircle] at h
  simp only [zero_add,inv_one,one_smul] at h
  have eq (θ : AddCircle (1:ℝ)) :
      minorSmall P θ = ∏ i : Fin 16, ∑ j : Fin (dyadicWidth P i.val),
          fourier (((dyadicWidth P i.val+j.val)^6 : ℕ):ℤ) θ := by
    unfold minorSmall
    apply Finset.prod_congr                 rfl
    intro i _
    exact interval_sum_fin _ θ
  have move := AddCircle.integral_preimage (1:ℝ) b (fun θ => ‖minorSmall P θ‖^2)
  rw [move]
  simp_rw [eq]
  convert! h using 1

private theorem mass_exponents (e : ℕ) (he : 7730 ≤ e) :
    100 +(e+1)*6 ≤ 13*e/32-48 + ∑ i ∈ Finset.range 16, widthExp e i := by
  have h := total_binary_exponent e
  omega

set_option maxHeartbeats 800000 in
theorem minorMass_budget (P : ℕ) (hp : 2^7730 ≤ P) :
    2^100*P^6 ≤ 2^(13*P.log2/32-48)*minorMass P := by
  let e := P.log2
  have pp : 0<P := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le hp
  have he : 7730 ≤ e := (Nat.le_log2           pp.ne').mpr hp
  have eHi : P < 2^(e+1) := (Nat.log2_lt           pp.ne').mp (Nat.lt_succ_self                _)
  have W (i : Fin 16) : dyadicWidth P i = 2^(widthExp e i) := by
    have hpos : 0 < dyadicWidth P i := (pow_pos (by decide : 0<(2:ℕ)) 482).trans_le (binary_lower hp i.isLt)
    change (if widthExp e i = 0 then 0 else 2^(widthExp e i)) = _
    by_cases h : widthExp e i=0
    · have z : dyadicWidth P i=0 := if_pos h
      exact False.elim (hpos.ne' z)
    · exact if_neg h
  have mass : minorMass P = 2^(∑ i ∈ Finset.range 16, widthExp e i) := by
    unfold minorMass
    simp_rw [W]
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range]
  rw [mass,← pow_add]
  calc
    _ ≤ 2^100 * (2^(e+1))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left eHi.le _)
    _ = 2^(100+(e+1)*6) := by rw [← pow_mul, pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      exact mass_exponents e he

theorem norm_normalized_minor (P : ℕ) (α : ℝ) :
    ‖normalizedIntegrand P α‖ =
      (‖minorBroad P (α:AddCircle (1:ℝ))‖^32/(P:ℝ)^32) *
      (‖minorSmall P (α:AddCircle (1:ℝ))‖^2/(minorMass P:ℝ)^2) := by
  let θ : AddCircle (1:ℝ) := α
  let J (i : Fin 16) := ∑ x ∈ Finset.Ico          (dyadicWidth P i) (2*dyadicWidth P i), fourier ((x:ℤ)^6) θ
  rw [normalizedIntegrand,norm_mul,show ‖charE (-(P:ℝ)^6*α)‖ = 1 from Complex.norm_exp_I_mul_ofReal                             _,one_mul,
      Fintype.prod_sum_type,Fintype.prod_prod_type,norm_mul]
  congr 1
  · change ‖∏ _j : Fin 32, minorBroad P θ / (P:ℂ)‖ = _
    simp [θ]
  · change ‖∏ i : Fin 16, ∏ _j : Fin 2, J i / (dyadicWidth P i:ℂ)‖ = _
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow,Finset.prod_div_distrib]
    rw [norm_pow,norm_div]
    change _ = ‖∏ i, J i‖^2 / (minorMass P:ℝ)^2
    rw [div_pow]
    congr 2
    change ‖∏ i : Fin 16, (dyadicWidth P i : ℂ)‖ = ((∏ i : Fin 16, dyadicWidth P i : ℕ):ℝ)
    rw [← Nat.cast_prod,Complex.norm_natCast]

end A252486Research

end

section

open MeasureTheory AddCircle
namespace A252486Research

private theorem broad_eq_integer (P : ℕ) (α : ℝ) :
    minorBroad P (α:AddCircle (1:ℝ)) =
      ∑ x ∈ Finset.Ico          (1:ℤ) (P:ℤ), fourier (x^6) (α:AddCircle (1:ℝ)) := by
  classical
  unfold minorBroad
  refine Finset.sum_bij'               (fun x _ => (x:ℤ)) (fun z _ => z.toNat) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := Finset.mem_Ico.mp              hx
    apply Finset.mem_Ico.mpr             
    omega
  · intro z hz
    have := Finset.mem_Ico.mp              hz
    apply Finset.mem_Ico.mpr             
    omega
  · intro x _
    simp
  · intro z hz
    have := Finset.mem_Ico.mp              hz
    omega
  · intro x _
    rfl

theorem minor_broad_saving {P : ℕ} (hp : 2^7730 ≤ P) (α : ℝ)
    (outside : ∀ r : ℚ, r.den ≤ 2^(7*P.log2/8) →
      (2:ℝ)^(7*P.log2/8)/(P:ℝ)^6 < |r.den*α-r.num|) :
    ‖minorBroad P (α:AddCircle (1:ℝ))‖^32*(2:ℝ)^(13*P.log2/32-48) ≤ (P:ℝ)^32 := by
  let K : ℕ := 2^(7*P.log2/8)
  have pp := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le hp
  have floor := (Nat.le_log2           pp.ne').mpr hp
  have hk : K ≤ P := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7*P.log2/8 ≤ P.log2)).trans
    (Nat.log2_self_le pp.ne')
  have hkp : K ≤ P^6 := hk.trans (by simpa using Nat.pow_le_pow_right pp (by decide : 1 ≤ 6))
  obtain ⟨r,lo,hi,cop,close⟩ := minor_dirichlet P K α (pow_pos (by decide) _) hkp
    (fun r hr => by simpa [K] using outside r hr.le)
  rw [broad_eq_integer]
  have len : ((P:ℤ)-1).toNat ≤ P := by clear hp floor; omega
  exact minor_weyl_pointwise P r.den r.num α 1 P ((by decide : 7730 ≤ 7730).trans floor) len cop close lo hi

/-- The minor contribution on any measurable part of one complete period. -/
theorem normalized_minor_integral {P : ℕ} (hp : 2^7730 ≤ P)
    (b : ℝ) (E : Set ℝ) (hE : MeasurableSet E) (sub : E ⊆ Set.Ioc b (b+1))
    (outside : ∀ α ∈ E, ∀ r : ℚ, r.den ≤ 2^(7*P.log2/8) →
      (2:ℝ)^(7*P.log2/8)/(P:ℝ)^6 < |r.den*α-r.num|) :
    ‖∫ α in E, normalizedIntegrand P α‖ ≤ (2:ℝ)⁻¹^100/(P:ℝ)^6 := by
  let S (α:ℝ) := ‖minorSmall P (α:AddCircle (1:ℝ))‖^2
  let M : ℝ := minorMass P
  let K : ℝ := 2^(13*P.log2/32-48)
  let C := 1/(K*M^2)
  have pp := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le hp
  have pr : (0:ℝ)<P := by exact_mod_cast pp
  have mp : 0<M := Nat.cast_pos.mpr            (minorMass_pos P hp)
  have kp : 0<K := pow_pos (by norm_num) _
  have cn : 0 ≤ C := one_div_nonneg.mpr (mul_nonneg kp.le (sq_nonneg M))
  have sc : Continuous S := by
    exact ((minorSmall_continuous P).comp (AddCircle.continuous_mk' (1:ℝ))).norm.pow _
  have inside : E ⊆ Set.Icc b (b+1) := sub.trans Set.Ioc_subset_Icc_self                      
  have point (α : ℝ) (hx : α ∈ E) :
      ‖normalizedIntegrand P α‖ ≤ C*S α := by
    have hs := minor_broad_saving hp α (outside α hx)
    rw [norm_normalized_minor]
    have hb : ‖minorBroad P (α:AddCircle (1:ℝ))‖^32/(P:ℝ)^32 ≤ 1/K := by
      apply (div_le_div_iff₀ (pow_pos pr _) kp).mpr
      simpa [K] using hs
    change _ * (S α / M^2) ≤ _
    calc
      _ ≤ (1/K)*(S α / M^2) := mul_le_mul_of_nonneg_right hb (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by dsimp [C]; ring
  have sfull : ∫ α in Set.Ioc b (b+1), S α = M := minorSmall_mean P b
  have smass : ∫ α in E, S α ≤ M := calc
    _ ≤ ∫ α in Set.Ioc b (b+1), S α := setIntegral_mono_set
      (sc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall                           fun x => sq_nonneg _)
      sub.eventuallyLE
    _ = M := sfull
  calc
    _ ≤ ∫ α in E, ‖normalizedIntegrand P α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in E, C*S α := setIntegral_mono_on
      ((normalized_continuous P).norm.integrableOn_Icc.mono_set inside)
      ((continuous_const.mul sc).integrableOn_Icc.mono_set inside) hE point
    _ = C * ∫ α in E, S α := integral_const_mul ..
    _ ≤ C*M := mul_le_mul_of_nonneg_left smass cn
    _ = 1/(K*M) := by dsimp [C]; field_simp
    _ ≤ _ := by
      have hb := minorMass_budget P hp
      have hsmall : (2:ℝ)^100*(P:ℝ)^6 ≤ K*M := by
        change _ ≤ (2:ℝ)^(13*P.log2/32-48)*(minorMass P:ℝ)
        exact_mod_cast hb
      rw [inv_pow, ← one_div, div_div]
      exact one_div_le_one_div_of_le (by positivity) hsmall

end A252486Research

end

section

open MeasureTheory Finset Set AddCircle

namespace A252486Research

theorem catalogue_from_nonvanishing (h : ∀ P : ℕ, 2^7730 ≤ P →
    ∃ s : ℝ, (∫ t in s..s+1, normalizedIntegrand P t) ≠ 0) :
    ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a252486.a n ≤ OMA.S_oeis_a252486.a 2 := by
  apply catalogue_from_positive_integrals
  intro P hP
  obtain ⟨s,hs⟩ := h P hP
  have hn : representationIntegral P ≠ 0 := by
    rw [shifted_representation_integral hP s]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (slot_volume_pos hP).ne') hs
  have count := sixth_power_integral (rangeSet P) ((P:ℤ)^6)
  change representationIntegral P = _ at count
  rw [count] at hn ⊢
  simp only [Complex.natCast_re, Nat.cast_pos]
  exact Nat.pos_of_ne_zero                  (fun h => hn (by rw [h]; simp))

/-- The two error bounds imply nonvanishing even for a complex main term. -/
theorem nonzero_of_main_term {R B J : ℂ} (hB : ‖B-1‖ ≤ 2/3)
    (hJ : (2:ℝ)^(-41:ℤ) < ‖J‖) (hE : ‖R-B*J‖ ≤ (2:ℝ)^(-54:ℤ)) : R ≠ 0 := by
  intro h
  rw [h,zero_sub,norm_neg,norm_mul] at hE
  have hb : (1/3:ℝ) ≤ ‖B‖ := by
    have h' := norm_sub_norm_le (1:ℂ) B
    rw [norm_one,norm_sub_rev] at h'
    linarith
  have hbig := mul_lt_mul_of_pos_left hJ (by norm_num : 0 < (1/3:ℝ))
  have hlarge := mul_le_mul_of_nonneg_right hb (norm_nonneg J)
  have hnum : (2:ℝ)^(-54:ℤ) ≤ (1/3:ℝ)*2^(-41:ℤ) := by norm_num
  exact (not_lt_of_ge hnum) (hbig.trans_le (hlarge.trans hE))

end A252486Research

end

section

open MeasureTheory Set
open A252486Research

theorem OMA.solution : type_of% @OMA.S_oeis_a252486.main := by
  apply catalogue_from_nonvanishing
  intro P hp
  let H : ℕ := 2^(7*P.log2/8)
  let δ : ℝ := (H:ℝ)/(P:ℝ)^6
  let η : ℝ := 2*δ
  obtain ⟨hH,hd,hs,hdis⟩ := final_arc_parameters hp
  have hP : 0 < P := (pow_pos (by decide) _).trans_le hp
  let s := startPeriod H
  let E := minorSet H η
  have hm := normalized_minor_integral hp s E (measurable_minorSet _ _)
    (fun _ h => h.1) (fun α hα r hq => by
      have h := minor_separated hH hd hs (show α ∈ minorSet H (2*δ) from hα) r hq
      simpa only [δ,H,Nat.cast_pow,Nat.cast_ofNat] using h)
  have hη : η = 2*(H:ℝ)/(P:ℝ)^6 := by dsimp [η,δ]; ring
  let M := ∫ u in majorSet H η, normalizedIntegrand P u
  let m := ∫ u in E, normalizedIntegrand P u
  have hM : (2:ℝ)^(-45:ℤ) < ‖(P:ℂ)^6*M‖ := by
    dsimp only [M]; rw [hη]; exact major_norm_lower hp
  have hsmall : ‖(P:ℂ)^6*m‖ ≤ ((2:ℝ)⁻¹)^100 := by
    rw [norm_mul,norm_pow,Complex.norm_natCast,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hm
  refine ⟨s, ?_⟩
  rw [period_split (by change (0:ℝ)≤2*δ; positivity) hdis]
  change M+m ≠ 0
  intro hz
  have he : M = -m := eq_neg_of_add_eq_zero_left hz
  rw [he,mul_neg,norm_neg] at hM
  have hn : ((2:ℝ)⁻¹)^100 ≤ (2:ℝ)^(-45:ℤ) := by norm_num
  exact (not_lt_of_ge (hsmall.trans hn)) hM

end

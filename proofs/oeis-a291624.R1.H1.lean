import OMAReductions.R_oeis_a291624_R1

namespace OMA.A291624H1

def PMASK : ℕ := 159085582874019712269820766380
def PPRIM : ℕ := 2305567963945518424753102147331756070

def isP (p : ℕ) : Bool :=
  if p ≤ 100 then (PMASK >>> p) &&& 1 == 1
  else decide (p < 10201) && (Nat.gcd p PPRIM == 1)

theorem mask_spec : ∀ p < 101, ((PMASK >>> p) &&& 1 = 1 ↔ (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

theorem prim_spec : ∀ r < 101, (PMASK >>> r) &&& 1 = 1 → PPRIM % r = 0 := by
  decide +kernel

theorem small_prime_iff (p : ℕ) (hp : p ≤ 100) : (PMASK >>> p) &&& 1 = 1 ↔ p.Prime := by
  rw [mask_spec p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

theorem isP_prime (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  split_ifs at h with hp
  · exact (small_prime_iff p hp).mp (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hr := Nat.minFac_prime (by omega : p ≠ 1)
    have hr100 : p.minFac ≤ 100 := by
      by_contra hc
      have := Nat.pow_le_pow_left (show 101 ≤ p.minFac by omega) 2
      omega
    have hrP : p.minFac ∣ PPRIM :=
      Nat.dvd_of_mod_eq_zero (prim_spec _ (by omega) ((small_prime_iff _ hr100).mpr hr))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
    rw [h.2] at hd
    exact hr.one_lt.ne' (Nat.dvd_one.mp hd)

def DATA : ℕ := 0x88061798c130a01000008882188402800c1000008842079c80715020000079c6248dc06148a00000780676116180c040000078827701218088100000784e0309e38048000000389a718a0180c4000000784a48006110a010000048da28082171c8000000591618042061c080000069c2638dc030d0c000006812161520704860000078863704e07000700000680e57848030dc00000078c2278c40704c2000006a02169c80700c1000007882128dc0708450000078420601215114300000688277002520dc000000684e030da2708810000038d6618dc07048000000684a46202170c400000028da25152000dc0000005812170821704020000018d2a70420604860000068025604e0515020000018da26888141143000004952068480604c20000068c2268c40600c10000068061600a360845000006882131161518c100000684204152060c040000049c265202151c80000004812151c62604800000058426580c160c400000039520600615048600000498a3504e060402000004a02160420211070000049c6231520504c2000000916158480500c10000058c2258c4041c4400000484e04202141c80000005882158402011430000058420215205088100000398a3480c150480000001952039c8050c400000039c6211520318c10000009520015205040200000488635042031c8000000384e048480115020000048c2248c4001502000002a02129c80218c10000048821304e0408810000048420220214048000000198a340c2240c4000000284e019c80300c10000019c624082111c80000000a0214042001c800000038c2238c4030c0400000184e030863308810000038821104e0304800000038420004e030c40000002886330061104c200000180a328480100c10000028c2230420208810000028061000a32048000000288211888120c40000002842018480108810000018c2218c401048000000180612042010c40000001882108c4000c400000018420108211040200000088211042000402000000842000420

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    let u := data &&& 1048575
    let x := u &&& 31
    let y := (u >>> 5) &&& 31
    let z := (u >>> 10) &&& 31
    let w := (u >>> 15) &&& 31
    let p := x + 2 * y + 5 * z
    (if n % 4 == 0 then true
     else (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n) && isP p && isP (p - 2) && isP (p + 4)) &&
    checkAll c (n + 1) (data >>> 20)

theorem checkAll_ok : checkAll 299 2 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ m, n ≤ m → m < n + c → ¬ 4 ∣ m →
      ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧
        (x + 2 * y + 5 * z).Prime ∧ (x + 2 * y + 5 * z - 2).Prime ∧ (x + 2 * y + 5 * z + 4).Prime := by
  intro c
  induction c with
  | zero => intro n data _ m h1 h2; omega
  | succ c ih =>
    intro n data hc m h1 h2 hnd
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · have hne : n % 4 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      have hneb : (n % 4 == 0) = false := beq_false_of_ne hne
      have hc1 := hc.1
      rw [hneb] at hc1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc1
      set u := data &&& 1048575
      exact ⟨u &&& 31, (u >>> 5) &&& 31, (u >>> 10) &&& 31, (u >>> 15) &&& 31,
        hc1.1.1.1, isP_prime _ hc1.1.1.2, isP_prime _ hc1.1.2, isP_prime _ hc1.2⟩
    · exact ih (n + 1) (data >>> 20) hc.2 m (by omega) (by omega) hnd

end OMA.A291624H1

theorem OMA.solution : OMA.R_oeis_a291624_R1.H1 := by
  intro n hle h1 hnd
  exact OMA.A291624H1.checkAll_sound 299 2 OMA.A291624H1.DATA OMA.A291624H1.checkAll_ok n (by omega) (by omega) hnd

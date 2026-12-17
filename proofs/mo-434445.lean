import OMAStatements.S_mo_434445

namespace OMA.P_mo_434445

open OMA.S_mo_434445

section FastEval

def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

lemma powModFuel_eq (m : ℕ) :
    ∀ fuel a e, e < 2 ^ fuel → ((powModFuel fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, a, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel, ZMod.natCast_mod]
  | fuel + 1, a, e, he => by
    unfold powModFuel
    split_ifs with he0 hpar
    · subst he0; simp [ZMod.natCast_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by omega
      have ih := powModFuel_eq m fuel a (e / 2) hhalf
      have he2 : 2 * (e / 2) = e := by omega
      calc
        ((powModFuel fuel a (e / 2) m * powModFuel fuel a (e / 2) m % m : ℕ) : ZMod m)
            = ((powModFuel fuel a (e / 2) m : ℕ) : ZMod m) *
                ((powModFuel fuel a (e / 2) m : ℕ) : ZMod m) := by
              rw [ZMod.natCast_mod, Nat.cast_mul]
        _ = (a : ZMod m) ^ (e / 2) * (a : ZMod m) ^ (e / 2) := by rw [ih]
        _ = (a : ZMod m) ^ (2 * (e / 2)) := by rw [two_mul, pow_add]
        _ = (a : ZMod m) ^ e := by rw [he2]
    · have hhalf : e / 2 < 2 ^ fuel := by omega
      have ih := powModFuel_eq m fuel a (e / 2) hhalf
      have he2 : 2 * (e / 2) + 1 = e := by omega
      calc
        (((powModFuel fuel a (e / 2) m * powModFuel fuel a (e / 2) m % m * (a % m) % m : ℕ) : ZMod m))
            = (((powModFuel fuel a (e / 2) m * powModFuel fuel a (e / 2) m % m : ℕ) : ZMod m)) *
                ((a % m : ℕ) : ZMod m) := by
              rw [ZMod.natCast_mod, Nat.cast_mul]
        _ = ((powModFuel fuel a (e / 2) m : ℕ) : ZMod m) *
              ((powModFuel fuel a (e / 2) m : ℕ) : ZMod m) * (a : ZMod m) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod]
        _ = (a : ZMod m) ^ (e / 2) * (a : ZMod m) ^ (e / 2) * (a : ZMod m) := by rw [ih]
        _ = (a : ZMod m) ^ (2 * (e / 2) + 1) := by rw [two_mul, pow_add, pow_add, pow_one]
        _ = (a : ZMod m) ^ e := by rw [he2]

def mask13 : ℕ := 5658
def mask733 : ℕ := 31211451892423835667537085686448897969395798485287840399390548019584991087515870321343773204886214089512795957400326195114216677552426872452574178448833421196823686498737397845170332686645915928959609563132675994522703386

def fastChiNat (n : ℕ) : ℕ :=
  let r13 := n % 13
  let r733 := n % 733
  if r13 == 0 || r733 == 0 then 1
  else if Nat.testBit mask13 r13 == Nat.testBit mask733 r733 then 2 else 0

def fastChiInt (n : ℕ) : ℤ := (fastChiNat n : ℤ) - 1

lemma fastChiInt_periodic (n : ℕ) : fastChiInt (n + 9529) = fastChiInt n := by
  have h13 : (n + 9529) % 13 = n % 13 := by omega
  have h733 : (n + 9529) % 733 = n % 733 := by omega
  simp [fastChiInt, fastChiNat, h13, h733]

lemma fastChiInt_mod (n : ℕ) : fastChiInt (n % 9529) = fastChiInt n := by
  have h13 : (n % 9529) % 13 = n % 13 := Nat.mod_mod_of_dvd n (by decide : 13 ∣ 9529)
  have h733 : (n % 9529) % 733 = n % 733 := Nat.mod_mod_of_dvd n (by decide : 733 ∣ 9529)
  simp [fastChiInt, fastChiNat, h13, h733]

lemma fastChiNat_le (n : ℕ) : fastChiNat n ≤ 2 := by
  unfold fastChiNat
  dsimp only
  split_ifs <;> omega

lemma fastChiInt_bounds (n : ℕ) : -1 ≤ fastChiInt n ∧ fastChiInt n ≤ 1 := by
  have h := fastChiNat_le n
  unfold fastChiInt
  omega

def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, k => f k
  | d + 1, k => allTree f d k && allTree f d (k + 2 ^ d)

lemma allTree_spec (f : ℕ → Bool) :
    ∀ d offset, allTree f d offset = true → ∀ k < 2 ^ d, f (offset + k) = true
  | 0, offset, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simpa [allTree] using h
  | d + 1, offset, h, k, hk => by
    unfold allTree at h
    rw [Bool.and_eq_true] at h
    by_cases hk2 : k < 2 ^ d
    · exact allTree_spec f d offset h.1 k hk2
    · have hk' : k - 2 ^ d < 2 ^ d := by
        rw [pow_succ'] at hk; omega
      have hres := allTree_spec f d (offset + 2 ^ d) h.2 (k - 2 ^ d) hk'
      have heq : offset + 2 ^ d + (k - 2 ^ d) = offset + k := by omega
      rwa [heq] at hres

def check13 (k : ℕ) : Bool :=
  if 13 ≤ k then true else
    (if k = 0 then (0 : ℤ) else if powModFuel 5 k 6 13 = 1 then 1 else -1) ==
      (if k = 0 then 0 else if Nat.testBit mask13 k then 1 else -1)

def check733 (k : ℕ) : Bool :=
  if 733 ≤ k then true else
    (if k = 0 then (0 : ℤ) else if powModFuel 10 k 366 733 = 1 then 1 else -1) ==
      (if k = 0 then 0 else if Nat.testBit mask733 k then 1 else -1)

lemma h13_true : allTree check13 4 0 = true := rfl
lemma h733_true : allTree check733 10 0 = true := rfl

lemma check13_val (k : ℕ) (hk : k < 13) :
    (if k = 0 then (0 : ℤ) else if Nat.testBit mask13 k then 1 else -1) =
      (if k = 0 then 0 else if powModFuel 5 k 6 13 = 1 then 1 else -1) := by
  have hc := allTree_spec check13 4 0 h13_true k (by omega)
  simp only [Nat.zero_add, check13, show ¬ (13 ≤ k) by omega, ↓reduceIte, beq_iff_eq] at hc
  exact hc.symm

lemma check733_val (k : ℕ) (hk : k < 733) :
    (if k = 0 then (0 : ℤ) else if Nat.testBit mask733 k then 1 else -1) =
      (if k = 0 then 0 else if powModFuel 10 k 366 733 = 1 then 1 else -1) := by
  have hc := allTree_spec check733 10 0 h733_true k (by omega)
  simp only [Nat.zero_add, check733, show ¬ (733 ≤ k) by omega, ↓reduceIte, beq_iff_eq] at hc
  exact hc.symm

lemma quadraticChar_zmod_eq_powMod (p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (fuel : ℕ) (hf : p / 2 < 2 ^ fuel) (k : ℕ) :
    quadraticChar (ZMod p) (k : ZMod p) =
      if k % p = 0 then 0 else if powModFuel fuel (k % p) (p / 2) p = 1 then 1 else -1 := by
  have hk_cast : (k : ZMod p) = ((k % p : ℕ) : ZMod p) := by
    rw [ZMod.natCast_mod]
  by_cases hdiv : k % p = 0
  · have h0 : ¬ IsUnit (0 : ZMod p) := not_isUnit_zero
    rw [hk_cast, hdiv, Nat.cast_zero, MulChar.map_nonunit _ h0, if_pos rfl]
  · rw [if_neg hdiv]
    have hnz : (k : ZMod p) ≠ 0 := by
      rw [hk_cast]
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact hdiv (Nat.eq_zero_of_dvd_of_lt h0 (Nat.mod_lt k (Fact.out : p.Prime).pos))
    have hsq : quadraticChar (ZMod p) (k : ZMod p) ^ 2 = 1 :=
      quadraticChar_sq_one hnz
    have hcases : quadraticChar (ZMod p) (k : ZMod p) = 1 ∨
        quadraticChar (ZMod p) (k : ZMod p) = -1 := sq_eq_one_iff.mp hsq
    have hleg : (legendreSym p (k : ℤ) : ZMod p) = (k : ZMod p) ^ (p / 2) := by
      simpa using legendreSym.eq_pow p (k : ℤ)
    have hleg_eq : legendreSym p (k : ℤ) = quadraticChar (ZMod p) (k : ZMod p) := by
      simp [legendreSym]
    rw [hleg_eq] at hleg
    have hpow := powModFuel_eq p fuel (k % p) (p / 2) hf
    rw [← hk_cast] at hpow
    have hpow_eq : ((quadraticChar (ZMod p) (k : ZMod p) : ℤ) : ZMod p) =
        ((powModFuel fuel (k % p) (p / 2) p : ℕ) : ZMod p) := hleg.trans hpow.symm
    have h1ne_neg1 : (1 : ZMod p) ≠ (-1 : ZMod p) := by
      intro heq
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by
        have : (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := congrArg (· + 1) heq
        simpa [one_add_one_eq_two] using this
      rw [ZMod.natCast_eq_zero_iff] at h20
      have hle := Nat.le_of_dvd (by decide) h20
      omega
    split_ifs with h1
    · rw [h1, Nat.cast_one] at hpow_eq
      rcases hcases with hc | hc
      · exact hc
      · exfalso; rw [hc, Int.cast_neg, Int.cast_one] at hpow_eq; exact h1ne_neg1 hpow_eq.symm
    · have hnot1 : ((powModFuel fuel (k % p) (p / 2) p : ℕ) : ZMod p) ≠ 1 := by
        intro h
        have hlt : powModFuel fuel (k % p) (p / 2) p < p := by
          cases fuel with
          | zero => exfalso; have := Fact.out (p := p.Prime); omega
          | succ f =>
            unfold powModFuel
            split_ifs
            · exact Nat.mod_lt _ (Fact.out : p.Prime).pos
            · exact Nat.mod_lt _ (Fact.out : p.Prime).pos
            · exact Nat.mod_lt _ (Fact.out : p.Prime).pos
        have hm := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one] at hm
        exact h1 hm
      rcases hcases with hc | hc
      · exfalso; rw [hc, Int.cast_one] at hpow_eq; exact hnot1 hpow_eq.symm
      · exact hc

lemma fastChiInt_eq_quad [Fact (Nat.Prime 13)] [Fact (Nat.Prime 733)] (n : ℕ) :
    fastChiInt n =
      quadraticChar (ZMod 13) (n : ZMod 13) *
        quadraticChar (ZMod 733) (n : ZMod 733) := by
  have hq13 := quadraticChar_zmod_eq_powMod 13 (by decide) 5 (by decide) n
  have hq733 := quadraticChar_zmod_eq_powMod 733 (by decide) 10 (by decide) n
  have hv13 := check13_val (n % 13) (Nat.mod_lt n (by decide))
  have hv733 := check733_val (n % 733) (Nat.mod_lt n (by decide))
  rw [hq13, hq733]
  unfold fastChiInt fastChiNat
  by_cases h13 : n % 13 = 0 <;> by_cases h733 : n % 733 = 0
  · simp [h13, h733]
  · simp [h13, h733]
  · simp [h13, h733]
  · have hb0 : (n % 13 == 0 || n % 733 == 0) = false := by simp [h13, h733]
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg h13, if_neg h733]
    simp only [h13, ↓reduceIte] at hv13
    simp only [h733, ↓reduceIte] at hv733
    change _ = (if powModFuel 5 (n % 13) 6 13 = 1 then 1 else -1) *
      (if powModFuel 10 (n % 733) 366 733 = 1 then 1 else -1)
    rw [← hv13, ← hv733]
    by_cases b13 : Nat.testBit mask13 (n % 13) = true <;>
      by_cases b733 : Nat.testBit mask733 (n % 733) = true <;>
      simp [b13, b733]

end FastEval

section LoopInvariants

structure LoopSt where
  cur : ℕ
  s1p : ℕ
  s2 : ℕ
  accP : ℕ
  accN : ℕ
  ok : Bool
  deriving DecidableEq

def stepOne (st : LoopSt) : LoopSt :=
  let n := st.cur + 1
  if n ≤ 9529 then
    let c := fastChiNat n
    let s1p' := st.s1p + c - 1
    let ok1 := st.ok && (st.s1p + c ≥ 1) && (s1p' ≤ 106) && (st.s2 + s1p' ≥ 53)
    let s2' := st.s2 + s1p' - 53
    let q := 100000000 / n
    let accP' := if c == 2 then st.accP + q else st.accP
    let accN' := if c == 0 then st.accN + q else st.accN
    ⟨n, s1p', s2', accP', accN', ok1⟩
  else st

def stepLeaf : ℕ → LoopSt → LoopSt
  | 0, st => st
  | m + 1, st => stepLeaf m (stepOne st)

def iter {α : Type*} (f : α → α) : ℕ → α → α
  | 0, a => a
  | n + 1, a => f (iter f n a)

set_option maxRecDepth 8192 in
theorem hchunks :
    iter (stepLeaf 300) 32 ⟨0, 53, 0, 0, 0, true⟩ =
      ⟨9529, 53, 0, 656694133, 261621920, true⟩ := by
  have c0 : stepLeaf 300 ⟨0, 53, 0, 0, 0, true⟩ = ⟨300, 102, 11805, 499241410, 100299527, true⟩ := rfl
  have c1 : stepLeaf 300 ⟨300, 102, 11805, 499241410, 100299527, true⟩ = ⟨600, 101, 25339, 530892541, 132630521, true⟩ := rfl
  have c2 : stepLeaf 300 ⟨600, 101, 25339, 530892541, 132630521, true⟩ = ⟨900, 99, 37748, 549255497, 151558492, true⟩ := rfl
  have c3 : stepLeaf 300 ⟨900, 99, 37748, 549255497, 151558492, true⟩ = ⟨1200, 96, 48824, 562284374, 165084743, true⟩ := rfl
  have c4 : stepLeaf 300 ⟨1200, 96, 48824, 562284374, 165084743, true⟩ = ⟨1500, 92, 60124, 572371953, 175526695, true⟩ := rfl
  have c5 : stepLeaf 300 ⟨1500, 92, 60124, 572371953, 175526695, true⟩ = ⟨1800, 87, 68722, 580590905, 184137304, true⟩ := rfl
  have c6 : stepLeaf 300 ⟨1800, 87, 68722, 580590905, 184137304, true⟩ = ⟨2100, 72, 78153, 587338764, 191618609, true⟩ := rfl
  have c7 : stepLeaf 300 ⟨2100, 72, 78153, 587338764, 191618609, true⟩ = ⟨2400, 86, 85371, 593785429, 197452306, true⟩ := rfl
  have c8 : stepLeaf 300 ⟨2400, 86, 85371, 593785429, 197452306, true⟩ = ⟨2700, 71, 91708, 598917140, 203192748, true⟩ := rfl
  have c9 : stepLeaf 300 ⟨2700, 71, 91708, 598917140, 203192748, true⟩ = ⟨3000, 73, 98805, 603806888, 207994359, true⟩ := rfl
  have c10 : stepLeaf 300 ⟨3000, 73, 98805, 603806888, 207994359, true⟩ = ⟨3300, 72, 103108, 608181723, 212417248, true⟩ := rfl
  have c11 : stepLeaf 300 ⟨3300, 72, 103108, 608181723, 212417248, true⟩ = ⟨3600, 73, 107502, 612205918, 216424746, true⟩ := rfl
  have c12 : stepLeaf 300 ⟨3600, 73, 107502, 612205918, 216424746, true⟩ = ⟨3900, 66, 110030, 615771676, 220194491, true⟩ := rfl
  have c13 : stepLeaf 300 ⟨3900, 66, 110030, 615771676, 220194491, true⟩ = ⟨4200, 59, 112359, 619104891, 223703697, true⟩ := rfl
  have c14 : stepLeaf 300 ⟨4200, 59, 112359, 619104891, 223703697, true⟩ = ⟨4500, 63, 114150, 622322959, 226832914, true⟩ := rfl
  have c15 : stepLeaf 300 ⟨4500, 63, 114150, 622322959, 226832914, true⟩ = ⟨4800, 64, 113331, 625303911, 229810613, true⟩ := rfl
  have c16 : stepLeaf 300 ⟨4800, 64, 113331, 625303911, 229810613, true⟩ = ⟨5100, 47, 113867, 627930368, 232781376, true⟩ := rfl
  have c17 : stepLeaf 300 ⟨5100, 47, 113867, 627930368, 232781376, true⟩ = ⟨5400, 43, 111918, 630521870, 235447497, true⟩ := rfl
  have c18 : stepLeaf 300 ⟨5400, 43, 111918, 630521870, 235447497, true⟩ = ⟨5700, 42, 109260, 633009522, 237951498, true⟩ := rfl
  have c19 : stepLeaf 300 ⟨5700, 42, 109260, 633009522, 237951498, true⟩ = ⟨6000, 36, 106464, 635319560, 240359930, true⟩ := rfl
  have c20 : stepLeaf 300 ⟨6000, 36, 106464, 635319560, 240359930, true⟩ = ⟨6300, 31, 101616, 637532411, 242651442, true⟩ := rfl
  have c21 : stepLeaf 300 ⟨6300, 31, 101616, 637532411, 242651442, true⟩ = ⟨6600, 33, 97443, 639690273, 244773157, true⟩ := rfl
  have c22 : stepLeaf 300 ⟨6600, 33, 97443, 639690273, 244773157, true⟩ = ⟨6900, 34, 90559, 641748407, 246818789, true⟩ := rfl
  have c23 : stepLeaf 300 ⟨6900, 34, 90559, 641748407, 246818789, true⟩ = ⟨7200, 33, 83600, 643704740, 248791503, true⟩ := rfl
  have c24 : stepLeaf 300 ⟨7200, 33, 83600, 643704740, 248791503, true⟩ = ⟨7500, 23, 76223, 645514295, 250736912, true⟩ := rfl
  have c25 : stepLeaf 300 ⟨7500, 23, 76223, 645514295, 250736912, true⟩ = ⟨7800, 27, 66339, 647343138, 252516002, true⟩ := rfl
  have c26 : stepLeaf 300 ⟨7800, 27, 66339, 647343138, 252516002, true⟩ = ⟨8100, 15, 57256, 649004160, 254327112, true⟩ := rfl
  have c27 : stepLeaf 300 ⟨8100, 15, 57256, 649004160, 254327112, true⟩ = ⟨8400, 14, 45912, 650677133, 256011895, true⟩ := rfl
  have c28 : stepLeaf 300 ⟨8400, 14, 45912, 650677133, 256011895, true⟩ = ⟨8700, 15, 34877, 652303287, 257625626, true⟩ := rfl
  have c29 : stepLeaf 300 ⟨8700, 15, 34877, 652303287, 257625626, true⟩ = ⟨9000, 17, 22246, 653872934, 259174612, true⟩ := rfl
  have c30 : stepLeaf 300 ⟨9000, 17, 22246, 653872934, 259174612, true⟩ = ⟨9300, 4, 8365, 655314882, 260759991, true⟩ := rfl
  have c31 : stepLeaf 300 ⟨9300, 4, 8365, 655314882, 260759991, true⟩ = ⟨9529, 53, 0, 656694133, 261621920, true⟩ := rfl
  simp only [iter, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]

def S1 (m : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 m, fastChiInt n
def S2 (m : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 m, S1 n
def sumScaled (m : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 m, fastChiInt n * ((100000000 / n : ℕ) : ℤ)

lemma S1_zero : S1 0 = 0 := by simp [S1]
lemma S2_zero : S2 0 = 0 := by simp [S2]

lemma S1_succ (m : ℕ) : S1 (m + 1) = S1 m + fastChiInt (m + 1) := by
  simp [S1, Finset.sum_Icc_succ_top]

lemma S2_succ (m : ℕ) : S2 (m + 1) = S2 m + S1 (m + 1) := by
  simp [S2, Finset.sum_Icc_succ_top]

lemma sumScaled_succ (m : ℕ) :
    sumScaled (m + 1) = sumScaled m + fastChiInt (m + 1) * ((100000000 / (m + 1) : ℕ) : ℤ) := by
  simp [sumScaled, Finset.sum_Icc_succ_top]

def LoopInv (k : ℕ) (st : LoopSt) : Prop :=
  st.cur = k ∧ k ≤ 9529 ∧
  (st.ok = true →
    (st.s1p : ℤ) = S1 k + 53 ∧
    (st.s2 : ℤ) = S2 k ∧
    (st.accP : ℤ) - (st.accN : ℤ) = sumScaled k ∧
    ∀ m ≤ k, 0 ≤ S2 m ∧ -53 ≤ S1 m ∧ S1 m ≤ 53)

lemma loopInv_stepOne (k : ℕ) (st : LoopSt) (hinv : LoopInv k st) :
    LoopInv (min (k + 1) 9529) (stepOne st) := by
  rcases hinv with ⟨hcur, hle, hrest⟩
  unfold stepOne
  dsimp only
  rw [hcur]
  by_cases hlt : k + 1 ≤ 9529
  · rw [if_pos hlt]
    have hmin : min (k + 1) 9529 = k + 1 := Nat.min_eq_left hlt
    rw [hmin]
    refine ⟨rfl, hlt, ?_⟩
    intro hok1
    dsimp only at hok1 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
    rcases hok1 with ⟨⟨⟨hok, hge1⟩, hle106⟩, hge53⟩
    rcases hrest hok with ⟨hs1p, hs2, hacc, hall⟩
    have hc_cases : fastChiNat (k + 1) = 0 ∨ fastChiNat (k + 1) = 1 ∨ fastChiNat (k + 1) = 2 := by
      have := fastChiNat_le (k + 1)
      omega
    have hs1_eq : ((st.s1p + fastChiNat (k + 1) - 1 : ℕ) : ℤ) = S1 (k + 1) + 53 := by
      rw [S1_succ, fastChiInt]
      omega
    have hs2_eq : ((st.s2 + (st.s1p + fastChiNat (k + 1) - 1) - 53 : ℕ) : ℤ) = S2 (k + 1) := by
      rw [S2_succ]
      omega
    have hacc_eq : ((if (fastChiNat (k + 1) == 2) = true then st.accP + 100000000 / (k + 1) else st.accP : ℕ) : ℤ) -
        ((if (fastChiNat (k + 1) == 0) = true then st.accN + 100000000 / (k + 1) else st.accN : ℕ) : ℤ) =
        sumScaled (k + 1) := by
      rw [sumScaled_succ, fastChiInt]
      rcases hc_cases with hc | hc | hc <;> simp [hc] <;> omega
    refine ⟨hs1_eq, hs2_eq, hacc_eq, ?_⟩
    intro m hm
    by_cases hm_eq : m = k + 1
    · subst hm_eq
      omega
    · exact hall m (by omega)
  · rw [if_neg hlt]
    have hk_eq : k = 9529 := by omega
    subst hk_eq
    have hmin : min (9529 + 1) 9529 = 9529 := by decide
    rw [hmin]
    exact ⟨hcur, le_rfl, hrest⟩

lemma loopInv_stepLeaf : ∀ m k st, LoopInv k st → LoopInv (min (k + m) 9529) (stepLeaf m st)
  | 0, k, st, h => by
    have hk : k ≤ 9529 := h.2.1
    simpa [stepLeaf, Nat.add_zero, Nat.min_eq_left hk] using h
  | m + 1, k, st, h => by
    have h1 := loopInv_stepOne k st h
    have h2 := loopInv_stepLeaf m (min (k + 1) 9529) (stepOne st) h1
    have hmin : min (min (k + 1) 9529 + m) 9529 = min (k + (m + 1)) 9529 := by omega
    rwa [hmin] at h2

lemma loopInv_repeat :
    ∀ j, LoopInv (min (j * 300) 9529) (iter (stepLeaf 300) j ⟨0, 53, 0, 0, 0, true⟩)
  | 0 => by
    refine ⟨rfl, by omega, ?_⟩
    intro _
    dsimp [iter]
    refine ⟨by simp [S1_zero], by simp [S2_zero], by simp [sumScaled], ?_⟩
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [S1_zero, S2_zero]
  | j + 1 => by
    have ih := loopInv_repeat j
    have h1 := loopInv_stepLeaf 300 (min (j * 300) 9529) _ ih
    have hmin : min (min (j * 300) 9529 + 300) 9529 = min ((j + 1) * 300) 9529 := by omega
    dsimp [iter]
    rwa [← hmin]

lemma period_invariants :
    S1 9529 = 0 ∧ S2 9529 = 0 ∧ sumScaled 9529 = 395072213 ∧
    (∀ m ≤ 9529, 0 ≤ S2 m ∧ -53 ≤ S1 m ∧ S1 m ≤ 53) := by
  have hinv := loopInv_repeat 32
  rw [hchunks] at hinv
  have hmin : min (32 * 300) 9529 = 9529 := by decide
  rw [hmin] at hinv
  rcases hinv with ⟨_, _, hok⟩
  rcases hok rfl with ⟨hs1, hs2, hacc, hall⟩
  dsimp only at hs1 hs2 hacc
  refine ⟨by omega, by omega, ?_, hall⟩
  have hval : (656694133 : ℤ) - (261621920 : ℤ) = 395072213 := by norm_num
  omega

lemma S1_9529 : S1 9529 = 0 := period_invariants.1
lemma S2_9529 : S2 9529 = 0 := period_invariants.2.1
lemma sumScaled_9529 : sumScaled 9529 = 395072213 := period_invariants.2.2.1

lemma S1_periodic (n : ℕ) : S1 (n + 9529) = S1 n := by
  have h : ∀ m, S1 (9529 + m) = S1 m := by
    intro m
    induction m with
    | zero => simpa [S1_zero] using S1_9529
    | succ k ih =>
      rw [← Nat.add_assoc, S1_succ (9529 + k), ih, S1_succ k,
        show 9529 + k + 1 = (k + 1) + 9529 by omega, fastChiInt_periodic]
  rw [Nat.add_comm]
  exact h n

lemma S1_mod (n : ℕ) : S1 n = S1 (n % 9529) := by
  have hdiv : n = 9529 * (n / 9529) + n % 9529 := (Nat.div_add_mod n 9529).symm
  conv_lhs => rw [hdiv]
  induction (n / 9529) with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_assoc, add_comm 9529 (n % 9529), ← add_assoc, S1_periodic, ih]

lemma S2_periodic (n : ℕ) : S2 (n + 9529) = S2 n := by
  have h : ∀ m, S2 (9529 + m) = S2 m := by
    intro m
    induction m with
    | zero => simpa [S2_zero] using S2_9529
    | succ k ih =>
      rw [← Nat.add_assoc, S2_succ (9529 + k), ih, S2_succ k,
        show 9529 + k + 1 = (k + 1) + 9529 by omega, S1_periodic (k + 1)]
  rw [Nat.add_comm]
  exact h n

lemma S2_mod (n : ℕ) : S2 n = S2 (n % 9529) := by
  have hdiv : n = 9529 * (n / 9529) + n % 9529 := (Nat.div_add_mod n 9529).symm
  conv_lhs => rw [hdiv]
  induction (n / 9529) with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_assoc, add_comm 9529 (n % 9529), ← add_assoc, S2_periodic, ih]

lemma S1_abs_le (n : ℕ) : |(S1 n : ℝ)| ≤ 53 := by
  rw [S1_mod n]
  have hb := period_invariants.2.2.2 (n % 9529) (Nat.mod_lt n (by decide)).le
  rw [abs_le]
  exact ⟨by exact_mod_cast hb.2.1, by exact_mod_cast hb.2.2⟩

lemma S2_nonneg (n : ℕ) : (0 : ℝ) ≤ (S2 n : ℝ) := by
  rw [S2_mod n]
  have hb := period_invariants.2.2.2 (n % 9529) (Nat.mod_lt n (by decide)).le
  exact_mod_cast hb.1

end LoopInvariants

section CharAndPell

lemma nine529_gt_one : 1 < 9529 := by norm_num

lemma nine529_squarefree : Squarefree 9529 := by
  rw [show (9529 : ℕ) = 13 * 733 by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, (by norm_num : Nat.Prime 13).squarefree,
    (by norm_num : Nat.Prime 733).squarefree⟩

lemma nine529_pell :
    (379465748318930788550239559708334138106032 : ℤ) ^ 2 -
      (9529 : ℤ) * (3887307693334796135921404100418383757565 : ℤ) ^ 2 = -1 := by
  norm_num

lemma fundDisc_9529 : fundDisc 9529 = 9529 := by decide

lemma primeFactors_9529 : (9529 : ℕ).primeFactors = {13, 733} := by
  rw [show (9529 : ℕ) = 13 * 733 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (by norm_num : Nat.Prime 13).primeFactors,
    (by norm_num : Nat.Prime 733).primeFactors]
  rfl

lemma kroneckerInt_9529_apply (n : ℕ) :
    kroneckerInt 9529 (n : ZMod (fundDisc 9529)) = fastChiInt n := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 733) := ⟨by norm_num⟩
  let F : ℕ → DirichletCharacter ℤ (fundDisc 9529) := fun p =>
    if hp : p.Prime ∧ p ∣ fundDisc 9529 then oddPrimeChar p (fundDisc 9529) hp.1 hp.2 else 1
  have hodd :
      (∏ p ∈ (9529 : ℕ).primeFactors.attach,
        oddPrimeChar p.1 (fundDisc 9529) (Nat.prime_of_mem_primeFactors p.2)
          (by
            have hpd : p.1 ∣ 9529 := Nat.dvd_of_mem_primeFactors p.2
            simpa [fundDisc_9529] using hpd)) =
      F 13 * F 733 := by
    have heq :
        (∏ p ∈ (9529 : ℕ).primeFactors.attach,
          oddPrimeChar p.1 (fundDisc 9529) (Nat.prime_of_mem_primeFactors p.2)
            (by
              have hpd : p.1 ∣ 9529 := Nat.dvd_of_mem_primeFactors p.2
              simpa [fundDisc_9529] using hpd)) =
        ∏ p ∈ (9529 : ℕ).primeFactors.attach, F p.1 := by
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hdvd : p.1 ∣ fundDisc 9529 := by
        have hpd : p.1 ∣ 9529 := Nat.dvd_of_mem_primeFactors p.2
        simpa [fundDisc_9529] using hpd
      simp [F, hp, hdvd]
    rw [heq, Finset.prod_attach (9529 : ℕ).primeFactors F, primeFactors_9529,
      Finset.prod_pair (by decide : (13 : ℕ) ≠ 733)]
  have hsplit : kroneckerInt 9529 = F 13 * F 733 := by
    unfold kroneckerInt
    dsimp only
    rw [hodd, dif_neg (by decide : (9529 : ℕ) ≠ 0), dif_pos (by decide : 9529 % 4 = 1), mul_one]
  rw [hsplit, MulChar.mul_apply]
  have hdvd13 : 13 ∣ fundDisc 9529 := by rw [fundDisc_9529]; decide
  have hdvd733 : 733 ∣ fundDisc 9529 := by rw [fundDisc_9529]; decide
  have hF13 : F 13 = DirichletCharacter.changeLevel hdvd13 (quadraticChar (ZMod 13)) := by
    simp [F, Fact.out, hdvd13, oddPrimeChar]
  have hF733 : F 733 = DirichletCharacter.changeLevel hdvd733 (quadraticChar (ZMod 733)) := by
    simp [F, Fact.out, hdvd733, oddPrimeChar]
  rw [hF13, hF733, fastChiInt_eq_quad]
  by_cases hcop : Nat.Coprime n (fundDisc 9529)
  · let u : (ZMod (fundDisc 9529))ˣ := ZMod.unitOfCoprime n hcop
    have hu : (u : ZMod (fundDisc 9529)) = (n : ZMod (fundDisc 9529)) :=
      ZMod.coe_unitOfCoprime n hcop
    rw [← hu]
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hdvd13 u,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hdvd733 u,
      hu, ZMod.cast_natCast hdvd13 n, ZMod.cast_natCast hdvd733 n]
  · have hnonunit : ¬ IsUnit (n : ZMod (fundDisc 9529)) := by
      rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnonunit, MulChar.map_nonunit _ hnonunit, zero_mul]
    have hcop9 : ¬ Nat.Coprime n (13 * 733) := by
      simpa [fundDisc_9529, show (9529 : ℕ) = 13 * 733 by norm_num] using hcop
    have hnot : ¬ Nat.Coprime n 13 ∨ ¬ Nat.Coprime n 733 := by
      by_contra h
      push Not at h
      exact hcop9 (h.1.mul_right h.2)
    rcases hnot with h13 | h733
    · have hd13 : 13 ∣ n := by
        by_contra hnd
        exact h13 ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 13)).mpr hnd).symm
      have h0 : (n : ZMod 13) = 0 := (ZMod.natCast_eq_zero_iff n 13).mpr hd13
      have hnu13 : ¬ IsUnit (0 : ZMod 13) := not_isUnit_zero
      rw [h0, MulChar.map_nonunit _ hnu13, zero_mul]
    · have hd733 : 733 ∣ n := by
        by_contra hnd
        exact h733 ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 733)).mpr hnd).symm
      have h0 : (n : ZMod 733) = 0 := (ZMod.natCast_eq_zero_iff n 733).mpr hd733
      have hnu733 : ¬ IsUnit (0 : ZMod 733) := not_isUnit_zero
      rw [h0, MulChar.map_nonunit _ hnu733, mul_zero]

lemma kroneckerChar_9529_apply (n : ℕ) :
    kroneckerChar 9529 (n : ZMod (fundDisc 9529)) = ((fastChiInt n : ℤ) : ℂ) := by
  rw [kroneckerChar, MulChar.ringHomComp_apply, kroneckerInt_9529_apply]
  rfl

lemma kroneckerChar_9529_ne_one : kroneckerChar 9529 ≠ 1 := by
  intro heq
  have h19 := congrArg (fun χ : DirichletCharacter ℂ (fundDisc 9529) =>
    χ ((19 : ℕ) : ZMod (fundDisc 9529))) heq
  rw [kroneckerChar_9529_apply 19] at h19
  have hu : IsUnit ((19 : ℕ) : ZMod (fundDisc 9529)) := by
    rw [ZMod.isUnit_iff_coprime, fundDisc_9529]
    decide
  rw [MulChar.one_apply hu] at h19
  have hval : fastChiInt 19 = -1 := by decide
  rw [hval] at h19
  norm_num at h19

end CharAndPell

section AbelAndLFunction

lemma abel_summation (f F g : ℕ → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b + 1)
    (hF : ∀ n, a ≤ n → f n = F n - F (n - 1)) :
    ∑ n ∈ Finset.Icc a b, f n * g n =
      if a ≤ b then
        F b * g b - F (a - 1) * g a +
          ∑ n ∈ Finset.Icc a (b - 1), F n * (g n - g (n + 1))
      else 0 := by
  induction b with
  | zero =>
    have hnot : ¬ a ≤ 0 := by omega
    rw [Finset.Icc_eq_empty hnot, Finset.sum_empty, if_neg hnot]
  | succ k ih =>
    by_cases hak : a ≤ k
    · have ihk := ih (by omega)
      rw [if_pos hak] at ihk
      rw [if_pos (by omega : a ≤ k + 1)]
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ihk]
      simp only [Nat.add_sub_cancel]
      rw [show Finset.Icc a k = Finset.Icc a ((k - 1) + 1) by congr 1; omega,
        Finset.sum_Icc_succ_top (by omega : a ≤ (k - 1) + 1),
        show k - 1 + 1 = k by omega, hF (k + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      ring
    · have ha_eq : a = k + 1 ∨ a = k + 2 := by omega
      rcases ha_eq with ha1 | ha2
      · subst ha1
        simp only [le_refl, ↓reduceIte, Nat.add_sub_cancel, Finset.Icc_self,
          Finset.sum_singleton]
        have hnot2 : ¬ k + 1 ≤ k := by omega
        rw [Finset.Icc_eq_empty (by omega : ¬ k + 1 ≤ k), Finset.sum_empty, add_zero]
        rw [hF (k + 1) le_rfl]
        simp only [Nat.add_sub_cancel]
        ring
      · subst ha2
        have hnot : ¬ k + 2 ≤ k + 1 := by omega
        simp [hnot]

lemma rpow_neg_diff_nonneg (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : 1 ≤ n) :
    (0 : ℝ) ≤ (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  have hle : ((n + 1 : ℕ) : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) := by
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast hn
    · exact_mod_cast Nat.le_succ n
    · linarith
  linarith

lemma rpow_neg_second_diff_nonneg (s : ℝ) (hs : 0 < s) (n : ℕ) (hn : 1 ≤ n) :
    (0 : ℝ) ≤ ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) -
      (((n + 1 : ℕ) : ℝ) ^ (-s) - ((n + 2 : ℕ) : ℝ) ^ (-s)) := by
  let f : ℝ → ℝ := fun t => t ^ (-s)
  let f' : ℝ → ℝ := fun t => -s * t ^ (-s - 1)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    have hd := (hasDerivAt_id x).rpow_const (Or.inl hx.ne') (p := -s)
    simpa [f, f', mul_comm] using hd
  have hslope : ∀ m : ℕ, 1 ≤ m →
      ∃ c ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1), ((m + 1 : ℕ) : ℝ) ^ (-s) - (m : ℝ) ^ (-s) = f' c := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hcont : ContinuousOn f (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun x hx =>
      (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) hcont
      (fun x hx => hderiv x (by linarith [hx.1]))
    refine ⟨c, hc, ?_⟩
    have hdiv : (m : ℝ) + 1 - m = 1 := by ring
    have heq : f ((m + 1 : ℕ) : ℝ) = f ((m : ℝ) + 1) := by push_cast; rfl
    rw [show ((m + 1 : ℕ) : ℝ) ^ (-s) - (m : ℝ) ^ (-s) = f ((m + 1 : ℕ) : ℝ) - f m from rfl,
      heq, hmv, hdiv, div_one]
  obtain ⟨c₁, hc₁, hs1⟩ := hslope n hn
  obtain ⟨c₂, hc₂, hs2⟩ := hslope (n + 1) (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc₁_pos : 0 < c₁ := by linarith [hc₁.1]
  have hc₁_lt_c₂ : c₁ < c₂ := by
    have hn1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    linarith [hc₁.2, hc₂.1]
  have hpow : c₂ ^ (-s - 1) ≤ c₁ ^ (-s - 1) := by
    apply Real.rpow_le_rpow_of_nonpos hc₁_pos hc₁_lt_c₂.le
    linarith
  have hf'_le : f' c₁ ≤ f' c₂ := by
    dsimp [f']
    nlinarith
  linarith

lemma lfunction_real_ge_partial_9529 (s : ℝ) (hs : 1 < s) :
    ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * (n : ℝ) ^ (-s) ≤
      ((kroneckerChar 9529).LFunction (s : ℂ)).re := by
  have hs_re : (1 : ℝ) < (s : ℂ).re := by simpa using hs
  have hL : (kroneckerChar 9529).LFunction (s : ℂ) =
      LSeries (fun n => kroneckerChar 9529 (n : ZMod (fundDisc 9529))) (s : ℂ) :=
    DirichletCharacter.LFunction_eq_LSeries _ hs_re
  have hsum : LSeriesSummable (fun n => kroneckerChar 9529 (n : ZMod (fundDisc 9529))) (s : ℂ) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs_re
  have hhas_c : HasSum (LSeries.term (fun n => kroneckerChar 9529 (n : ZMod (fundDisc 9529))) (s : ℂ))
      ((kroneckerChar 9529).LFunction (s : ℂ)) := by
    rw [hL]
    exact hsum.hasSum
  have hhas_r := Complex.reCLM.hasSum hhas_c
  have htend_range : Filter.Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.Icc 1 M, (fastChiInt n : ℝ) * (n : ℝ) ^ (-s))
      Filter.atTop (nhds ((kroneckerChar 9529).LFunction (s : ℂ)).re) := by
    have ht := hhas_r.tendsto_sum_nat
    have ht' := ht.comp (Filter.tendsto_add_atTop_nat 1)
    have ht'' : Filter.Tendsto (fun n => ∑ i ∈ Finset.range (n + 1),
        (LSeries.term (fun n => kroneckerChar 9529 (n : ZMod (fundDisc 9529))) (s : ℂ) i).re)
        Filter.atTop (nhds ((kroneckerChar 9529).LFunction (s : ℂ)).re) := by
      simpa [Function.comp_def, Complex.reCLM_apply] using ht'
    convert ht'' using 1
    ext M
    rw [Finset.sum_range_succ']
    have h0 : (LSeries.term (fun n => kroneckerChar 9529 (n : ZMod (fundDisc 9529))) (s : ℂ) 0).re = 0 := by
      simp [LSeries.term_def]
    rw [h0, add_zero]
    rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_comm 1 k]
    have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [LSeries.term_def, if_neg hk1, kroneckerChar_9529_apply]
    have hcpow : ((k + 1 : ℕ) : ℂ) ^ (s : ℂ) = (((((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ)) := by
      have hcast : ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
      rw [hcast, ← Complex.ofReal_cpow (Nat.cast_nonneg (k + 1)) s]
    rw [hcpow]
    have hdiv : ((fastChiInt (k + 1) : ℤ) : ℂ) / (((((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ)) =
        ((((fastChiInt (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hdiv, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg (k + 1)), div_eq_mul_inv]
  let u : ℕ → ℝ := fun n => (n : ℝ) ^ (-s)
  let w : ℕ → ℝ := fun n => u n - u (n + 1)
  have hlower : ∀ M : ℕ, 9531 ≤ M →
      ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * u n + (S1 M : ℝ) * u M ≤
        ∑ n ∈ Finset.Icc 1 M, (fastChiInt n : ℝ) * u n := by
    intro M hM
    have hsplit : ∑ n ∈ Finset.Icc 1 M, (fastChiInt n : ℝ) * u n =
        ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * u n +
          ∑ n ∈ Finset.Icc 9530 M, (fastChiInt n : ℝ) * u n := by
      rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl,
        show Finset.Icc 1 9529 = Finset.Ico 1 9530 from rfl,
        show Finset.Icc 9530 M = Finset.Ico 9530 (M + 1) from rfl]
      exact (Finset.sum_Ico_consecutive (fun n => (fastChiInt n : ℝ) * u n)
        (by decide : 1 ≤ 9530) (by omega : 9530 ≤ M + 1)).symm
    rw [hsplit]
    have hS1 : ∀ n, 9530 ≤ n → (fastChiInt n : ℝ) = (S1 n : ℝ) - (S1 (n - 1) : ℝ) := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [S1_succ]
      simp only [Nat.succ_sub_one, Int.cast_add]
      ring
    have hab1 := abel_summation (fun n => (fastChiInt n : ℝ)) (fun n => (S1 n : ℝ)) u 9530 M
      (by decide) (by omega) hS1
    rw [if_pos (by omega : 9530 ≤ M)] at hab1
    have hS1_9529_r : (S1 9529 : ℝ) = 0 := by exact_mod_cast S1_9529
    simp only [show 9530 - 1 = 9529 by decide, hS1_9529_r, zero_mul, sub_zero] at hab1
    have hS2 : ∀ n, 9530 ≤ n → (S1 n : ℝ) = (S2 n : ℝ) - (S2 (n - 1) : ℝ) := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [S2_succ]
      simp only [Nat.succ_sub_one, Int.cast_add]
      ring
    have hab2 := abel_summation (fun n => (S1 n : ℝ)) (fun n => (S2 n : ℝ)) w 9530 (M - 1)
      (by decide) (by omega) hS2
    rw [if_pos (by omega : 9530 ≤ M - 1)] at hab2
    have hS2_9529_r : (S2 9529 : ℝ) = 0 := by exact_mod_cast S2_9529
    simp only [show 9530 - 1 = 9529 by decide, hS2_9529_r, zero_mul, sub_zero] at hab2
    have hw_nonneg : 0 ≤ (S2 (M - 1) : ℝ) * w (M - 1) := by
      apply mul_nonneg (S2_nonneg (M - 1))
      exact rpow_neg_diff_nonneg s (by linarith) (M - 1) (by omega)
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 9530 (M - 1 - 1), (S2 n : ℝ) * (w n - w (n + 1)) := by
      apply Finset.sum_nonneg
      intro n hn
      have hn1 : 1 ≤ n := by
        rw [Finset.mem_Icc] at hn; omega
      exact mul_nonneg (S2_nonneg n) (rpow_neg_second_diff_nonneg s (by linarith) n hn1)
    have h_mid : ∑ n ∈ Finset.Icc 9530 (M - 1), (S1 n : ℝ) * (u n - u (n + 1)) =
        ∑ n ∈ Finset.Icc 9530 (M - 1), (S1 n : ℝ) * w n := rfl
    linarith
  have hS1u_tend : Filter.Tendsto (fun M : ℕ => (S1 M : ℝ) * u M) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (53 : ℝ))
    rw [Filter.eventually_atTop]
    refine ⟨1, fun M hM => ?_⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hu_le : |u M| ≤ (M : ℝ)⁻¹ := by
      have hu_nn : 0 ≤ u M := Real.rpow_nonneg (Nat.cast_nonneg M) _
      rw [abs_of_nonneg hu_nn]
      calc u M = (M : ℝ) ^ (-s) := rfl
        _ ≤ (M : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
        _ = (M : ℝ)⁻¹ := Real.rpow_neg_one (M : ℝ)
    simpa [mul_inv_rev] using mul_le_mul (S1_abs_le M) hu_le (abs_nonneg _) (by norm_num)
  have htail_tend : Filter.Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * u n + (S1 M : ℝ) * u M)
      Filter.atTop (nhds (∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * u n)) := by
    simpa using tendsto_const_nhds.add hS1u_tend
  exact le_of_tendsto_of_tendsto htail_tend htend_range
    (Filter.eventually_atTop.mpr ⟨9531, hlower⟩)

lemma lfunction_one_ge_partial_9529 :
    ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * (n : ℝ)⁻¹ ≤
      ((kroneckerChar 9529).LFunction 1).re := by
  have hcont_L : ContinuousAt (fun s : ℝ => ((kroneckerChar 9529).LFunction (s : ℂ)).re) 1 := by
    have hL_c : ContinuousAt (kroneckerChar 9529).LFunction ((1 : ℝ) : ℂ) := by
      simpa using (DirichletCharacter.differentiableAt_LFunction (kroneckerChar 9529) 1
        (Or.inr kroneckerChar_9529_ne_one)).continuousAt
    exact (Complex.continuous_re.continuousAt.comp hL_c).comp
      (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
  have hcont_sum : ContinuousAt (fun s : ℝ =>
      ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * (n : ℝ) ^ (-s)) 1 := by
    refine tendsto_finsetSum _ fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      rw [Finset.mem_Icc] at hn
      exact_mod_cast (by omega : 0 < n)
    exact (continuousAt_const.mul
      (continuousAt_const.rpow continuousAt_neg (Or.inl hn_pos.ne'))).tendsto
  have hs_ev : ∀ᶠ s : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
      ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * (n : ℝ) ^ (-s) ≤
        ((kroneckerChar 9529).LFunction (s : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact lfunction_real_ge_partial_9529 s hs
  have hle := le_of_tendsto_of_tendsto hcont_sum.continuousWithinAt hcont_L.continuousWithinAt hs_ev
  simpa [Real.rpow_neg_one] using hle

lemma partial_9529_lower_bound :
    (395062684 / 100000000 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 9529, (fastChiInt n : ℝ) * (n : ℝ)⁻¹ := by
  let S : ℝ := (sumScaled 9529 : ℝ) / 100000000
  have hS_eq : S = 395072213 / 100000000 := by
    dsimp [S]
    rw [sumScaled_9529]
    norm_num
  have herr : ∑ n ∈ Finset.Icc 1 9529,
      ((fastChiInt n : ℝ) * ((100000000 / n : ℕ) : ℝ) / 100000000 -
        (fastChiInt n : ℝ) * (n : ℝ)⁻¹) ≤ 9529 / 100000000 := by
    calc ∑ n ∈ Finset.Icc 1 9529,
          ((fastChiInt n : ℝ) * ((100000000 / n : ℕ) : ℝ) / 100000000 -
            (fastChiInt n : ℝ) * (n : ℝ)⁻¹)
        ≤ ∑ n ∈ Finset.Icc 1 9529, (1 / 100000000 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn.1
          have hdiv_le : ((100000000 / n : ℕ) : ℝ) / 100000000 ≤ (n : ℝ)⁻¹ := by
            rw [div_le_iff₀ (by norm_num), le_inv_mul_iff₀ hn_pos, mul_comm]
            have hm : (100000000 / n) * n ≤ 100000000 := Nat.div_mul_le_self 100000000 n
            exact_mod_cast hm
          have hinv_le : (n : ℝ)⁻¹ - ((100000000 / n : ℕ) : ℝ) / 100000000 ≤ 1 / 100000000 := by
            have hlt : 100000000 < (100000000 / n + 1) * n := by
              have := Nat.lt_div_mul_add (a := 100000000) hn.1
              linarith
            have hlt_r : (100000000 : ℝ) < (((100000000 / n : ℕ) : ℝ) + 1) * n := by exact_mod_cast hlt
            rw [sub_le_iff_le_add]
            have hstep : (n : ℝ)⁻¹ ≤ ((100000000 / n : ℕ) : ℝ) / 100000000 + 1 / 100000000 := by
              rw [← add_div, le_div_iff₀ (by norm_num), inv_mul_eq_div, div_le_iff₀ hn_pos]
              linarith
            linarith [hstep]
          have habs : |(n : ℝ)⁻¹ - ((100000000 / n : ℕ) : ℝ) / 100000000| ≤ 1 / 100000000 := by
            rw [abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
            exact hinv_le
          have hchi := fastChiInt_bounds n
          have hchi_abs : |(fastChiInt n : ℝ)| ≤ 1 := by
            rw [abs_le]; exact ⟨by exact_mod_cast hchi.1, by exact_mod_cast hchi.2⟩
          calc (fastChiInt n : ℝ) * ((100000000 / n : ℕ) : ℝ) / 100000000 -
                (fastChiInt n : ℝ) * (n : ℝ)⁻¹
              = -(fastChiInt n : ℝ) * ((n : ℝ)⁻¹ - ((100000000 / n : ℕ) : ℝ) / 100000000) := by ring
            _ ≤ |-(fastChiInt n : ℝ) * ((n : ℝ)⁻¹ - ((100000000 / n : ℕ) : ℝ) / 100000000)| :=
                le_abs_self _
            _ = |(fastChiInt n : ℝ)| * |(n : ℝ)⁻¹ - ((100000000 / n : ℕ) : ℝ) / 100000000| := by
                rw [abs_mul, abs_neg]
            _ ≤ 1 * (1 / 100000000) :=
                mul_le_mul hchi_abs habs (abs_nonneg _) (by norm_num)
            _ = 1 / 100000000 := one_mul _
      _ = 9529 / 100000000 := by simp [Nat.card_Icc]; norm_num
  have hS_cast : ∀ m : ℕ, (sumScaled m : ℝ) =
      ∑ n ∈ Finset.Icc 1 m, (fastChiInt n : ℝ) * ((100000000 / n : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp [sumScaled]
    | succ k ih =>
      rw [sumScaled_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        Int.cast_add, ih, Int.cast_mul, Int.cast_natCast]
  have hS_sum : S = ∑ n ∈ Finset.Icc 1 9529,
      (fastChiInt n : ℝ) * ((100000000 / n : ℕ) : ℝ) / 100000000 := by
    dsimp [S]
    rw [hS_cast 9529, Finset.sum_div]
  rw [Finset.sum_sub_distrib, ← hS_sum, hS_eq] at herr
  linarith

end AbelAndLFunction

section TranscendentalBounds

lemma log_one_add_div_one_sub (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.log (1 + u) - Real.log (1 - u) := by
  let φ : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt φ (1 / (1 + x) - (-1) / (1 - x) - 2) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd2 : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2
    have hd3 : HasDerivAt (fun t => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    exact (hd1.sub hd2).sub hd3
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / 2)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv φ x := by
    intro x hx
    have hx' := interior_subset hx
    rw [(hderiv x hx').deriv]
    have hpos : 0 < (1 + x) * (1 - x) := mul_pos (by linarith [hx'.1]) (by linarith [hx'.2])
    have heq : 1 / (1 + x) - (-1) / (1 - x) - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      field_simp [show 1 + x ≠ 0 by linarith [hx'.1], show 1 - x ≠ 0 by linarith [hx'.2]]
      ring
    rw [heq]
    exact div_nonneg (by positivity) hpos.le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont hdiff hnonneg
  have h0u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have h0 : φ 0 = 0 := by simp [φ]
  dsimp [φ] at h0u
  linarith

lemma harmonic_half_succ_le (n : ℕ) (hn : 1 ≤ n) :
    (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) + 1 / 2) ≤
      (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := by
  let u : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog := log_one_add_div_one_sub u hu0 hu1
  have h2u : 2 * u = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    dsimp [u]; push_cast; field_simp
  have h1pu : 1 + u = ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1) := by
    dsimp [u]; field_simp; ring
  have h1mu : 1 - u = ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
    dsimp [u]; field_simp; ring
  have hdiff : Real.log (1 + u) - Real.log (1 - u) =
      Real.log ((n + 1 : ℕ) + 1 / 2) - Real.log ((n : ℝ) + 1 / 2) := by
    rw [h1pu, h1mu, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    have heq : ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 := by push_cast; ring
    rw [heq]; ring
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  linarith

lemma eulerMascheroni_le_harmonic20 :
    Real.eulerMascheroniConstant ≤ (harmonic 20 : ℝ) - Real.log (41 / 2) := by
  let d : ℕ → ℝ := fun n => (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)
  have htend_log : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1 / 2) - Real.log n)
      Filter.atTop (nhds 0) := by
    have hdiv : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log ((n : ℝ) + 1 / 2) - Real.log n = Real.log (1 + 1 / (2 * (n : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← Real.log_div (by positivity) hn_pos.ne']
      congr 1
      field_simp
    have ht1 : Filter.Tendsto (fun n : ℕ => 1 + 1 / (2 * (n : ℝ))) Filter.atTop (nhds 1) := by
      have ht_inv : Filter.Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) Filter.atTop (nhds 0) := by
        simpa [one_div, mul_inv, mul_comm] using
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ))
      simpa using tendsto_const_nhds.add ht_inv
    have ht_log := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ht1
    rw [Real.log_one] at ht_log
    exact ht_log.congr' (hdiv.mono fun _ h => h.symm)
  have htend_d : Filter.Tendsto d Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have hsub := Real.tendsto_harmonic_sub_log.sub htend_log
    simpa [d, sub_sub_sub_cancel_right] using hsub
  have htend_20 := htend_d.comp (Filter.tendsto_add_atTop_nat 20)
  have hanti : Antitone (fun k => d (k + 20)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    exact harmonic_half_succ_le (k + 20) (by omega)
  have hle : Real.eulerMascheroniConstant ≤ d (0 + 20) :=
    le_of_tendsto htend_20 (Filter.Eventually.of_forall fun k => hanti (Nat.zero_le k))
  have h20 : d (0 + 20) = (harmonic 20 : ℝ) - Real.log (41 / 2) := by
    dsimp [d]
    norm_num
  exact hle.trans_eq h20

lemma harmonic20_val : harmonic 20 = 55835135 / 15519504 := by
  simp only [harmonic_succ, harmonic_zero]
  norm_num

lemma exp_eulerMascheroni_lt : Real.exp Real.eulerMascheroniConstant < 178125 / 100000 := by
  have hle := eulerMascheroni_le_harmonic20
  have hexp_le : Real.exp Real.eulerMascheroniConstant ≤
      Real.exp ((harmonic 20 : ℝ) - Real.log (41 / 2)) := Real.exp_le_exp.mpr hle
  rw [Real.exp_sub, Real.exp_log (by norm_num)] at hexp_le
  have hH : (harmonic 20 : ℝ) = 55835135 / 15519504 := by
    rw [harmonic20_val]; norm_num
  rw [hH] at hexp_le
  let x : ℝ := (55835135 / 15519504 : ℝ) / 4
  have hx0 : 0 ≤ x := by dsimp [x]; norm_num
  have hx1 : x ≤ 1 := by dsimp [x]; norm_num
  have hxb := Real.exp_bound' hx0 hx1 (n := 10) (by decide)
  have hq : Real.exp x ≤ 24582137 / 10000000 := by
    refine hxb.trans ?_
    dsimp [x]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h4 : Real.exp (55835135 / 15519504 : ℝ) = (Real.exp x) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [x]
    ring
  rw [h4] at hexp_le
  have hpow4 : (Real.exp x) ^ 4 ≤ (24582137 / 10000000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos x).le hq 4
  calc Real.exp Real.eulerMascheroniConstant
      ≤ (Real.exp x) ^ 4 / (41 / 2) := hexp_le
    _ ≤ (24582137 / 10000000 : ℝ) ^ 4 / (41 / 2) := by
        exact div_le_div_of_nonneg_right hpow4 (by norm_num)
    _ < 178125 / 100000 := by norm_num

lemma log_log_9529_lt : Real.log (Real.log (fundDisc 9529 : ℝ)) < 22151 / 10000 := by
  rw [fundDisc_9529]
  let y : ℝ := (91622 / 10000 : ℝ) / 16
  have hy0 : 0 ≤ y := by dsimp [y]; norm_num
  have hy_sum := Real.sum_le_exp_of_nonneg hy0 12
  have hy_num : (9529 : ℝ) < (∑ i ∈ Finset.range 12, y ^ i / ↑i.factorial) ^ 16 := by
    dsimp [y]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hy_exp : (9529 : ℝ) < Real.exp (91622 / 10000 : ℝ) := by
    have hexp_pow : (∑ i ∈ Finset.range 12, y ^ i / ↑i.factorial) ^ 16 ≤ (Real.exp y) ^ 16 :=
      pow_le_pow_left₀ (by positivity) hy_sum 16
    have hmul : (Real.exp y) ^ 16 = Real.exp (91622 / 10000 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1; dsimp [y]; ring
    linarith
  have hlog1 : Real.log (9529 : ℝ) < 91622 / 10000 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hy_exp
  have hlog1_pos : 0 < Real.log (9529 : ℝ) := Real.log_pos (by norm_num)
  let z : ℝ := (22151 / 10000 : ℝ) / 4
  have hz0 : 0 ≤ z := by dsimp [z]; norm_num
  have hz_sum := Real.sum_le_exp_of_nonneg hz0 12
  have hz_num : (91622 / 10000 : ℝ) < (∑ i ∈ Finset.range 12, z ^ i / ↑i.factorial) ^ 4 := by
    dsimp [z]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hz_exp : (91622 / 10000 : ℝ) < Real.exp (22151 / 10000 : ℝ) := by
    have hexp_pow : (∑ i ∈ Finset.range 12, z ^ i / ↑i.factorial) ^ 4 ≤ (Real.exp z) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hz_sum 4
    have hmul : (Real.exp z) ^ 4 = Real.exp (22151 / 10000 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1; dsimp [z]; ring
    linarith
  have hlog2 : Real.log (91622 / 10000 : ℝ) < 22151 / 10000 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hz_exp
  exact (Real.log_lt_log hlog1_pos hlog1).trans hlog2

end TranscendentalBounds

theorem solution_proof : type_of% @OMA.S_mo_434445.main := by
  refine ⟨9529, nine529_gt_one, nine529_squarefree, ?_, ?_⟩
  · exact ⟨379465748318930788550239559708334138106032,
      3887307693334796135921404100418383757565, nine529_pell⟩
  · have h_eg := exp_eulerMascheroni_lt
    have h_ll := log_log_9529_lt
    have h_ll_nn : 0 ≤ Real.log (Real.log (fundDisc 9529 : ℝ)) := by
      apply Real.log_nonneg
      rw [fundDisc_9529, Real.le_log_iff_exp_le (by norm_num)]
      have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h2 : (3 : ℝ) ≤ ((9529 : ℕ) : ℝ) := by norm_num
      exact h1.trans h2
    have hprod : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (fundDisc 9529 : ℝ)) <
        (178125 / 100000 : ℝ) * (22151 / 10000) := by
      have h1 : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (fundDisc 9529 : ℝ)) ≤
          Real.exp Real.eulerMascheroniConstant * (22151 / 10000) :=
        mul_le_mul_of_nonneg_left h_ll.le (Real.exp_pos _).le
      have h2 : Real.exp Real.eulerMascheroniConstant * (22151 / 10000) <
          (178125 / 100000 : ℝ) * (22151 / 10000) :=
        mul_lt_mul_of_pos_right h_eg (by norm_num)
      linarith
    have hnum : (178125 / 100000 : ℝ) * (22151 / 10000) < 395062684 / 100000000 := by norm_num
    have hL := partial_9529_lower_bound.trans lfunction_one_ge_partial_9529
    linarith

end OMA.P_mo_434445

theorem OMA.solution : type_of% @OMA.S_mo_434445.main :=
  OMA.P_mo_434445.solution_proof

import OMAStatements.S_mo_251029
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

open OMA.S_mo_251029

namespace OMA_mo_251029

private lemma natSum_eq_zero (n : Nat) (f : Nat → Nat) (hf : ∀ j < n, f j = 0) :
    natSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), hf k (Nat.lt_succ_self k)]

private lemma natSum_single (n a : Nat) (f : Nat → Nat) (ha : a < n)
    (hf : ∀ j < n, j ≠ a → f j = 0) :
    natSum n f = f a := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [natSum]
    by_cases hka : k = a
    · subst hka
      rw [natSum_eq_zero k f (fun j hj => hf j (Nat.lt_succ_of_lt hj) (by omega)), Nat.zero_add]
    · rw [ih (by omega) (fun j hj hja => hf j (Nat.lt_succ_of_lt hj) hja),
        hf k (Nat.lt_succ_self k) hka, Nat.add_zero]

private lemma natSum_pair (n a b : Nat) (f : Nat → Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hf : ∀ j < n, j ≠ a → j ≠ b → f j = 0) :
    natSum n f = f a + f b := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [natSum]
    by_cases hka : k = a
    · subst hka
      rw [natSum_single k b f (by omega) (fun j hj hjb => hf j (Nat.lt_succ_of_lt hj) (by omega) hjb),
        Nat.add_comm]
    · by_cases hkb : k = b
      · subst hkb
        rw [natSum_single k a f (by omega) (fun j hj hja => hf j (Nat.lt_succ_of_lt hj) hja (by omega))]
      · rw [ih (by omega) (by omega) (fun j hj hja hjb => hf j (Nat.lt_succ_of_lt hj) hja hjb),
          hf k (Nat.lt_succ_self k) hka hkb, Nat.add_zero]

private lemma part1 (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    steenrodU p 2 = p - 1 ∧
    steenrodU p (p + 1) = p - 2 ∧
    steenrodU p (p + 1) ≠ 0 ∧
    steenrodU p (2 * p) = p - 1 ∧
    (∀ d : Nat, d ≠ 2 → d ≠ p + 1 → d ≠ 2 * p → steenrodU p d = 0) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hT : ∀ j, steenrodT p j = if j = 1 ∨ j = p then 1 else 0 := by
    intro j
    unfold steenrodT
    split_ifs <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- d = 2
    unfold steenrodU polyScaleMod polyMulMod
    have hsum : natSum 3 (fun j => steenrodT p j * steenrodT p (2 - j)) = 1 := by
      rw [natSum_single 3 1 _ (by omega)]
      · simp [hT]
      · intro j hj hne
        simp only [hT]
        have : ¬ (j = 1 ∨ j = p) ∨ ¬ (2 - j = 1 ∨ 2 - j = p) := by omega
        rcases this with h | h <;> simp [h]
    rw [hsum, h1p, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
  · -- d = p + 1
    unfold steenrodU polyScaleMod polyMulMod
    have hsum : natSum (p + 1 + 1) (fun j => steenrodT p j * steenrodT p (p + 1 - j)) = 2 := by
      rw [natSum_pair (p + 1 + 1) 1 p _ (by omega) (by omega) (by omega)]
      · simp [hT]
      · intro j hj h1 h2
        simp only [hT]
        have : ¬ (j = 1 ∨ j = p) := by omega
        simp [this]
    rw [hsum, show 2 % p = 2 from Nat.mod_eq_of_lt (by omega)]
    have hmod : (p - 1) * 2 = p + (p - 2) := by omega
    rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · -- steenrodU p (p + 1) ≠ 0
    unfold steenrodU polyScaleMod polyMulMod
    have hsum : natSum (p + 1 + 1) (fun j => steenrodT p j * steenrodT p (p + 1 - j)) = 2 := by
      rw [natSum_pair (p + 1 + 1) 1 p _ (by omega) (by omega) (by omega)]
      · simp [hT]
      · intro j hj h1 h2
        simp only [hT]
        have : ¬ (j = 1 ∨ j = p) := by omega
        simp [this]
    rw [hsum, show 2 % p = 2 from Nat.mod_eq_of_lt (by omega)]
    have hmod : (p - 1) * 2 = p + (p - 2) := by omega
    rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · -- d = 2 * p
    unfold steenrodU polyScaleMod polyMulMod
    have hsum : natSum (2 * p + 1) (fun j => steenrodT p j * steenrodT p (2 * p - j)) = 1 := by
      rw [natSum_single (2 * p + 1) p _ (by omega)]
      · simp [hT, show 2 * p - p = p by omega]
      · intro j hj hne
        simp only [hT]
        have : ¬ (j = 1 ∨ j = p) ∨ ¬ (2 * p - j = 1 ∨ 2 * p - j = p) := by omega
        rcases this with h | h <;> simp [h]
    rw [hsum, h1p, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
  · -- other d
    intro d hd2 hdp1 hd2p
    unfold steenrodU polyScaleMod polyMulMod
    have hsum : natSum (d + 1) (fun j => steenrodT p j * steenrodT p (d - j)) = 0 := by
      apply natSum_eq_zero
      intro j hj
      simp only [hT]
      have : ¬ (j = 1 ∨ j = p) ∨ ¬ (d - j = 1 ∨ d - j = p) := by omega
      rcases this with h | h <;> simp [h]
    rw [hsum]; simp

private lemma part2 :
    steenrodU 2 2 = 1 ∧ steenrodU 2 4 = 1 ∧
    (∀ d : Nat, d ≠ 2 → d ≠ 4 → steenrodU 2 d = 0) ∧
    (∀ k : Int, (k * k - k) % 2 = 0) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro d hd2 hd4
    by_cases hd3 : d = 3
    · subst hd3; decide
    · unfold steenrodU polyScaleMod polyMulMod
      have hsum : natSum (d + 1) (fun j => steenrodT 2 j * steenrodT 2 (d - j)) = 0 := by
        apply natSum_eq_zero
        intro j hj
        unfold steenrodT
        have : (j ≠ 1 ∧ j ≠ 2) ∨ (d - j ≠ 1 ∧ d - j ≠ 2) := by omega
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      rw [hsum]
  · intro k
    have h2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h2 with h | h
    · have hk : k = 2 * (k / 2) := by omega
      rw [hk]
      have : 2 * (k / 2) * (2 * (k / 2)) - 2 * (k / 2) = 2 * (2 * (k / 2) * (k / 2) - k / 2) := by ring
      rw [this]; omega
    · have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk]
      have : (2 * (k / 2) + 1) * (2 * (k / 2) + 1) - (2 * (k / 2) + 1) =
          2 * (2 * (k / 2) * (k / 2) + k / 2) := by ring
      rw [this]; omega

private lemma part3 (k : Int)
    (hk : ∀ p : Nat, IsPrime p → p % 2 = 1 →
      ∃ (M : ModFp p) (x1 x2 : M.Carrier),
        PairLinIndep M x1 x2 ∧
        M.smul (intModNat k p) x1 =
          M.smul ((steenrodU p (p + 1) * (intModNat k p) ^ ((p + 1) / 2)) % p) x2) :
    k = 0 ∧ ∀ m : Nat, 1 ≤ m → k ^ m = 0 := by
  have hk0 : k = 0 := by
    by_contra hne
    rcases Nat.exists_infinite_primes (k.natAbs + 3) with ⟨p, hpge, hpprime⟩
    have hpIs : IsPrime p := ⟨hpprime.two_le, fun d hd => hpprime.eq_one_or_self_of_dvd d hd⟩
    have hpodd : p % 2 = 1 := by
      rcases hpprime.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    rcases hk p hpIs hpodd with ⟨M, x1, x2, hindep, hsmul⟩
    have hmod0 : intModNat k p % p = 0 := (hindep _ _ hsmul).1
    have hrem0 : k % (p : Int) = 0 := by
      unfold intModNat at hmod0
      have hpos : (0 : Int) < (p : Int) := by omega
      have hlt : k % (p : Int) < (p : Int) := Int.emod_lt_of_pos k hpos
      have hnonneg : 0 ≤ k % (p : Int) := Int.emod_nonneg k (by omega)
      have hmod0' : (k % (p : Int)).toNat = 0 := by
        rw [Nat.mod_eq_of_lt (by omega)] at hmod0
        exact hmod0
      omega
    have hdvd : p ∣ k.natAbs := by
      have : (p : Int) ∣ k := Int.dvd_of_emod_eq_zero hrem0
      exact Int.natCast_dvd.mp this
    have hpos_abs : 0 < k.natAbs := Int.natAbs_pos.mpr hne
    have hle : p ≤ k.natAbs := Nat.le_of_dvd hpos_abs hdvd
    omega
  refine ⟨hk0, fun m hm => ?_⟩
  subst hk0
  exact zero_pow (by omega)

private lemma ratPow_inv_mul (q qInv : RatPair)
    (hinv : qInv.num * q.num = (qInv.den : Int) * (q.den : Int)) (m : Nat) :
    (ratPow qInv m).num * (ratPow q m).num = ((ratPow qInv m).den : Int) * ((ratPow q m).den : Int) := by
  induction m with
  | zero => simp [ratPow]
  | succ m ih =>
    simp only [ratPow, ratMul, Int.natCast_mul]
    calc (ratPow qInv m).num * qInv.num * ((ratPow q m).num * q.num)
        = ((ratPow qInv m).num * (ratPow q m).num) * (qInv.num * q.num) := by ring
      _ = ((ratPow qInv m).den : Int) * ((ratPow q m).den : Int) * ((qInv.den : Int) * (q.den : Int)) := by
          rw [ih, hinv]
      _ = ((ratPow qInv m).den : Int) * (qInv.den : Int) * (((ratPow q m).den : Int) * (q.den : Int)) := by ring

private lemma part4 (q : RatPair) (hq : q.num ≠ 0) :
    ∃ qInv : RatPair,
      ∀ (m : Nat) (c : RatPair),
        ratEq (ratMul (ratPow qInv m) (ratMul (ratPow q m) c)) c ∧
        ratEq (ratMul (ratPow q m) (ratMul (ratPow qInv m) c)) c := by
  let qInv : RatPair :=
    if 0 < q.num then ⟨(q.den : Int), q.num.natAbs, Int.natAbs_pos.mpr hq⟩
    else ⟨-(q.den : Int), q.num.natAbs, Int.natAbs_pos.mpr hq⟩
  have hinv : qInv.num * q.num = (qInv.den : Int) * (q.den : Int) := by
    dsimp only [qInv]
    split_ifs with hpos
    · have habs : (q.num.natAbs : Int) = q.num := Int.natAbs_of_nonneg (by omega)
      rw [habs]; ring
    · have habs : (q.num.natAbs : Int) = -q.num := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [habs]; ring
  refine ⟨qInv, fun m c => ?_⟩
  have hm := ratPow_inv_mul q qInv hinv m
  constructor
  · unfold ratEq ratMul
    simp only [Int.natCast_mul]
    calc (ratPow qInv m).num * ((ratPow q m).num * c.num) * (c.den : Int)
        = ((ratPow qInv m).num * (ratPow q m).num) * (c.num * (c.den : Int)) := by ring
      _ = ((ratPow qInv m).den : Int) * ((ratPow q m).den : Int) * (c.num * (c.den : Int)) := by rw [hm]
      _ = c.num * (((ratPow qInv m).den : Int) * (((ratPow q m).den : Int) * (c.den : Int))) := by ring
  · unfold ratEq ratMul
    simp only [Int.natCast_mul]
    calc (ratPow q m).num * ((ratPow qInv m).num * c.num) * (c.den : Int)
        = ((ratPow qInv m).num * (ratPow q m).num) * (c.num * (c.den : Int)) := by ring
      _ = ((ratPow qInv m).den : Int) * ((ratPow q m).den : Int) * (c.num * (c.den : Int)) := by rw [hm]
      _ = c.num * (((ratPow q m).den : Int) * (((ratPow qInv m).den : Int) * (c.den : Int))) := by ring

end OMA_mo_251029

theorem OMA.solution : type_of% @OMA.S_mo_251029.main :=
  ⟨OMA_mo_251029.part1, OMA_mo_251029.part2, OMA_mo_251029.part3, OMA_mo_251029.part4⟩

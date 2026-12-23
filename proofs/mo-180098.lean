import OMAStatements.S_mo_180098
import Mathlib
open OMA.S_mo_180098
namespace Quantum

abbrev build {R : Type} {z o : R} {a m : R → R → R} {b : R → R}
    (h : IsCommRing R z o a m b) : CommRing R :=
  letI : Zero R := ⟨z⟩
  letI : One R := ⟨o⟩
  letI : Add R := ⟨a⟩
  letI : Mul R := ⟨m⟩
  letI : Neg R := ⟨b⟩
  CommRing.ofMinimalAxioms (R := R) h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

section
variable {R : Type} [CommRing R] (q t : R)

abbrev Q := qInt 0 1 (· + ·) (· * ·) q t

lemma pw (n : ℕ) : rPow 1 (· * ·) q n = q ^ n := by
  induction n <;> simp [rPow, *, pow_succ']

lemma rev (n : ℕ) : Q t q n = Q q t n := by
  induction n using Nat.twoStepInduction <;> unfold Q at * <;>
    simp [qInt, *, add_comm]

lemma sg (n : ℕ) : rSign (1 : R) Neg.neg n = (-1 : R)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [rSign]
  | one => simp [rSign]
  | more n ih _ => rw [pow_add, ← ih]; simp [rSign]

lemma flipQ (n : ℕ) : Q (-q) (-t) (n+1) = (-1 : R)^n * Q q t (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q, qInt]
  | one => simp [Q, qInt, pw, add_comm]
  | more n ih _ =>
    unfold Q at *
    rw [qInt, qInt, ih]
    simp only [pw, neg_eq_neg_one_mul q, neg_eq_neg_one_mul t, mul_pow]
    ring

lemma tel (h : q*t = 1) (n : ℕ) :
    (q + -t) * Q q t n = rPow 1 (· * ·) q n + -rPow 1 (· * ·) t n := by
  simp only [pw]
  induction n using Nat.twoStepInduction with
  | zero => simp [Q,qInt]
  | one => simp [Q,qInt]
  | more n ih _ =>
    unfold Q at *
    rw [qInt, mul_add, ih, pw, pw]
    linear_combination (t^n - q^n) * h

lemma prodflip {n : ℕ} (f : Fin n → ℕ) (g : Fin n → R) :
    finProd 1 (· * ·) (fun i => (-1:R)^(f i) * g i) =
    (-1:R)^(natSum f) * finProd 1 (· * ·) g := by
  induction n with
  | zero => simp [finProd,natSum]
  | succ n ih =>
    rw [finProd, finProd, natSum, pow_add]
    have e := ih (fun i => f i.succ) (fun i => g i.succ)
    simp only [Fin.succ] at e
    rw [e]
    ring

lemma wf {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, 0 < f i) :
    finProd 1 (· * ·) (fun i => Q (-q) (-t) (f i)) =
    (-1:R)^(natSum (fun i => f i - 1)) * finProd 1 (· * ·) (fun i => Q q t (f i)) := by
  rw [← prodflip]
  apply congrArg (finProd 1 (· * ·))
  funext i
  simpa [Nat.sub_add_cancel (hf i)] using flipQ q t (f i - 1)

lemma ns {n : ℕ} (l p : Fin n → ℕ) (hp : ∀ i, 0 < p i) :
    natSum (fun i => l i + p i - 1) = natSum l + natSum (fun i => p i - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    have e := ih (fun i => l i.succ) (fun i => p i.succ) (fun i => hp i.succ)
    have u := hp ⟨0, Nat.zero_lt_succ n⟩
    simp only [Fin.succ] at *
    omega

lemma positive (P : R → Prop) (h : IsPosCone R 0 1 (· + ·) (· * ·) Neg.neg P)
    (a : P q) (b : P t) {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, 0 < f i) :
    P (finProd 1 (· * ·) (fun i => Q q t (f i))) := by
  have powP (x : R) (hx : P x) (m : ℕ) : P (rPow 1 (· * ·) x m) := by
    induction m with
    | zero => exact h.1
    | succ m ih => exact h.2.2.1 _ _ hx ih
  have qp (m : ℕ) : 0 < m → P (Q q t m) := by
    induction m using Nat.twoStepInduction with
    | zero => omega
    | one => exact fun _ => h.1
    | more m ih _ =>
      intro _
      unfold Q
      rw [qInt]
      have e := h.2.1 _ _ (powP q a (m+1)) (powP t b (m+1))
      by_cases hm : m = 0
      · subst m
        simpa [qInt] using e
      exact h.2.1 _ _ e (ih (by omega))
  induction n with
  | zero => exact h.1
  | succ n ih =>
    rw [finProd]
    exact h.2.2.1 _ _ (qp _ (hf 0)) (ih (fun i => f i.succ) (fun i => hf i.succ))
end

lemma isum {n : ℕ} (f : Fin n → ℤ) : intSum f = ∑ i, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, Fin.sum_univ_succ, ih]; rfl

open boolBilin
lemma rx {n : ℕ} (f g : Fin n → Bool) :
    rowSum (fun i => xor (f i) (g i)) = xor (rowSum f) (rowSum g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rowSum]
    have e := ih (fun i => f i.succ) (fun i => g i.succ)
    simp only [Fin.succ] at e
    rw [e]
    simp [Bool.xor_left_comm]

lemma parity (x y : ℤ) : ((x+y)%2 != 0) = xor (x%2 != 0) (y%2 != 0) := by
  simp only [bne_eq]
  grind

variable {r : ℕ} (M : Fin r → Fin r → Bool) (x y z : Fin r → ℤ)

lemma bl : boolBilin M (fun i => x i + y i) z = xor (boolBilin M x z) (boolBilin M y z) := by
  unfold boolBilin
  rw [← rx]
  apply congrArg rowSum
  funext i
  rw [← rx]
  apply congrArg rowSum
  funext j
  rw [parity]
  generalize M i j = a, (x i % 2 != 0) = b, (y i % 2 != 0) = c, (z j % 2 != 0) = d
  decide +revert

lemma br : boolBilin M x (fun i => y i + z i) = xor (boolBilin M x y) (boolBilin M x z) := by
  unfold boolBilin
  rw [← rx]
  apply congrArg rowSum
  funext i
  rw [← rx]
  apply congrArg rowSum
  funext j
  rw [parity]
  generalize (M i j && (x i % 2 != 0)) = a, (y j % 2 != 0) = b, (z j % 2 != 0) = c
  decide +revert

lemma bs {R : Type} [CommRing R] (a b : Bool) :
    bSign (1:R) Neg.neg a * bSign 1 Neg.neg b = bSign 1 Neg.neg (xor a b) := by
  cases a <;> cases b <;> simp [bSign]

lemma serre (a k d : ℤ) : (d*k*(1-a-k)-d*a*k)%2 = 0 := by
  rw [show d*k*(1-a-k)-d*a*k = d*(k*(1-k))-2*(d*a*k) by ring]
  have e : k*(1-k)%2 = 0 := by
    rw [Int.mul_emod]
    have h : (1-k)%2 = 1-k%2 := by omega
    rw [h]
    rcases show k%2 = 0 ∨ k%2 = 1 by omega with h|h <;> simp [h]
  rw [Int.sub_emod, Int.mul_emod d, e]
  simp

def pick {n : ℕ} (k : ℕ) (j : Fin n) : ℤ := if j.val + 1 = k then 1 else 0

def atK {n : ℕ} (c : Fin n → ℕ) (k : ℕ) : ℤ :=
  if h : 0 < k ∧ k ≤ n then c ⟨k-1, by omega⟩ else 0

lemma getK {n : ℕ} (c : Fin n → ℕ) (k : ℕ) :
    (∑ j, pick k j * (c j : ℤ)) = atK c k := by
  unfold atK
  split
  next h =>
    rw [Finset.sum_eq_single (⟨k-1, by omega⟩ : Fin n)]
    · simp [pick, Nat.sub_add_cancel h.1]
    · intro j _ ne
      have : j.val ≠ k-1 := fun e => ne (Fin.ext e)
      simp [pick, show j.val + 1 ≠ k by omega]
    · simp
  next h =>
    exact Finset.sum_eq_zero fun j _ => by simp [pick, show j.val + 1 ≠ k by omega]

lemma half (n : ℕ) : 2 * (↑(n*(n+1)/2) : ℤ) = (n:ℤ)*(n+1) := by
  have e : n*(n+1)%2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    rcases show n%2=0 ∨ n%2=1 by omega with h|h <;> simp [h]
  exact_mod_cast (show 2*(n*(n+1)/2) = n*(n+1) by omega)

lemma halfD (n : ℕ) (hn : 1 ≤ n) : 2 * (↑(n*(n-1)/2) : ℤ) = (n:ℤ)*(n-1) := by
  have h := half (n-1)
  rw [Nat.sub_add_cancel hn, Nat.mul_comm, Nat.cast_sub hn] at h
  simp only [Nat.cast_one] at h
  linear_combination h

lemma valA {n : ℕ} (k : ℕ) (hk : k ≤ n+1) :
    atK (twoRhoA n) k = (k:ℤ)*(n+1-k) := by
  unfold atK twoRhoA
  dsimp only
  split
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    push_cast [Nat.cast_sub (by omega : k-1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  · rcases show k = 0 ∨ k = n+1 by omega with h|h <;> simp [h]

lemma valB {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    atK (twoRhoB n) k = (k:ℤ)*(2*n-k) := by
  unfold atK twoRhoB
  dsimp only
  split
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    push_cast [Nat.cast_sub (by omega : k-1 ≤ 2*n-1), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub (by omega : 1 ≤ 2*n)]
    ring
  · simp [show k = 0 by omega]

lemma valC {n : ℕ} (k : ℕ) (hk : k < n) :
    atK (twoRhoC n) k = (k:ℤ)*(2*n+1-k) := by
  unfold atK twoRhoC
  dsimp only
  split
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ k), if_neg (by omega)]
    push_cast [Nat.cast_sub (by omega : k-1 ≤ 2*n), Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  · simp [show k = 0 by omega]

lemma valD {n : ℕ} (k : ℕ) (hk : k+1 < n) :
    atK (twoRhoD n) k = (k:ℤ)*(2*n-1-k) := by
  unfold atK twoRhoD
  dsimp only
  split
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ k), if_neg (by omega)]
    push_cast [Nat.cast_sub (by omega : k-1 ≤ 2*n-2), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub (by omega : 2 ≤ 2*n)]
    ring
  · simp [show k = 0 by omega]

lemma regular {n : ℕ} (a : Fin n → ℤ) (c : Fin n → ℕ) (i : Fin n) (u : ℤ)
    (ha : ∀ j, a j = 2 * pick (i.val+1) j - pick i.val j - pick (i.val+2) j)
    (hc : ∀ k, k ≤ i.val+2 → atK c k = (k:ℤ)*(u-k)) :
    intSum (fun j => a j * (c j : ℤ)) = 2 := by
  simp only [isum, ha, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, getK]
  rw [hc _ (by omega), hc _ (by omega), hc _ (by omega)]
  push_cast
  ring

lemma rhoA (n : ℕ) : IsTwoRhoCoeffs (cartanA n) (twoRhoA n) := by
  intro i
  apply regular (cartanA n i) _ i ((n:ℤ)+1)
  · intro j
    unfold cartanA pick
    split_ifs <;> omega
  · exact fun k hk => valA k (by omega)

lemma rhoB (n : ℕ) (hn : 2 ≤ n) : IsTwoRhoCoeffs (cartanB n) (twoRhoB n) := by
  intro i
  by_cases h : i.val+1 = n
  · have e : ∀ j, cartanB n i j = 2 * pick n j - 2 * pick (n-1) j := by
      intro j
      unfold cartanB pick
      split_ifs <;> omega
    simp only [isum, e, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, getK]
    rw [valB _ (by omega), valB _ (by omega), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  apply regular (cartanB n i) _ i (2*n)
  · intro j
    unfold cartanB pick
    split_ifs <;> omega
  · exact fun k hk => valB k (by omega)

lemma rhoC (n : ℕ) (hn : 2 ≤ n) : IsTwoRhoCoeffs (cartanC n) (twoRhoC n) := by
  intro i
  have t : 2 * atK (twoRhoC n) n = (n:ℤ)*(n+1) := by
    simpa [atK, twoRhoC, show 0 < n by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)] using half n
  by_cases h : i.val+1 = n
  · have e : ∀ j, cartanC n i j = 2 * pick n j - pick (n-1) j := by
      intro j
      unfold cartanC pick
      split_ifs <;> omega
    simp only [isum, e, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, getK]
    rw [t, valC _ (by omega), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  by_cases g : i.val+2 = n
  · have e : ∀ j, cartanC n i j = 2 * pick (n-1) j - pick (n-2) j - 2 * pick n j := by
      intro j
      unfold cartanC pick
      split_ifs <;> omega
    simp only [isum, e, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, getK]
    rw [t, valC _ (by omega), valC _ (by omega), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn]
    push_cast
    ring
  apply regular (cartanC n i) _ i (2*n+1)
  · intro j
    unfold cartanC pick
    split_ifs <;> omega
  · exact fun k hk => valC k (by omega)

set_option maxHeartbeats 1500000 in
lemma rhoD (n : ℕ) (hn : 4 ≤ n) : IsTwoRhoCoeffs (cartanD n) (twoRhoD n) := by
  intro i
  have t (k : ℕ) (hk : k+1 ≥ n) (hl : k ≤ n) :
      2 * atK (twoRhoD n) k = (n:ℤ)*(n-1) := by
    unfold atK twoRhoD
    dsimp only
    rw [dif_pos (by omega), if_pos (by omega)]
    exact halfD n (by omega)
  by_cases h : i.val+2 ≥ n
  · have e : ∀ j, cartanD n i j = 2 * pick (i.val+1) j - pick (n-2) j := by
      intro j
      unfold cartanD pick
      split_ifs <;> omega
    simp only [isum, e, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, getK]
    rw [t _ (by omega) (by omega), valD _ (by omega), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  by_cases g : i.val+3 = n
  · have e : ∀ j, cartanD n i j =
        2 * pick (n-2) j - pick (n-3) j - pick (n-1) j - pick n j := by
      intro j
      unfold cartanD pick
      split_ifs <;> omega
    simp only [isum, e, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, getK]
    rw [valD _ (by omega), valD _ (by omega), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)]
    simp only [Nat.cast_ofNat]
    have a := t (n-1) (by omega) (by omega)
    have b := t n (by omega) (by omega)
    linarith
  apply regular (cartanD n i) _ i (2*n-1)
  · intro j
    unfold cartanD pick
    split_ifs <;> omega
  · exact fun k hk => valD k (by omega)

lemma pe (a b : ℕ) (h : a%2=0 ∨ b%2=0) : a*b%2=0 := by
  rw [Nat.mul_mod]
  rcases h with h|h <;> simp [h]

lemma pd (n : ℕ) (hn : 4 ≤ n) : n*(n-1)/2%2 = 0 ↔ n%4 = 0 ∨ n%4 = 1 := by
  have e := Nat.mul_mod n (n-1) 4
  have h : n%4 < 4 := Nat.mod_lt _ (by decide)
  have g : (n-1)%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a : n%4 <;> interval_cases b : (n-1)%4 <;> omega

lemma rank (x y : Fin 2 → ℤ) :
    boolBilin rank2TwistMat x y = ((x 0 % 2 != 0) && (y 1 % 2 != 0)) := by
  simp [boolBilin, boolBilin.rowSum, rank2TwistMat]

end Quantum
open Quantum
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_180098.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R z o a m b q t h ht
    let ringR := build h
    exact ⟨rev q t, fun n => (flipQ q t n).trans (congrArg (· * Q q t (n+1)) (sg n).symm),
      tel q t ht⟩
  · intro R z o a m b q t n l p h _ hp
    let ringR := build h
    constructor
    · exact congrArg (finProd 1 (· * ·)) (funext fun i => rev q t (l i + p i))
    · change finProd 1 (· * ·) (fun i => Q (-q) (-t) (l i + p i)) *
        finProd 1 (· * ·) (fun i => Q q t (p i)) =
        rSign 1 Neg.neg (natSum l) * (finProd 1 (· * ·) (fun i => Q q t (l i + p i)) *
          finProd 1 (· * ·) (fun i => Q (-q) (-t) (p i)))
      rw [wf q t _ (fun i => Nat.add_pos_right (l i) (hp i)), wf q t p hp, ns l p hp, sg, pow_add]
      ring
  · intro R z o a m b P q t n l p h H _ u v hp
    let ringR := build h
    have hl := positive q t P H u v (fun i => l i + p i) (fun i => Nat.add_pos_right (l i) (hp i))
    have hd := positive q t P H u v p hp
    refine ⟨hl, hd, fun odd => ?_⟩
    change P (-(finProd 1 (· * ·) (fun i => Q (-q) (-t) (l i + p i)) *
        finProd 1 (· * ·) (fun i => Q (-q) (-t) (p i))))
    have e : (-1:R)^natSum l = -1 := by rw [← sg]; simp [rSign, odd]
    rw [wf q t _ (fun i => Nat.add_pos_right (l i) (hp i)), wf q t p hp, ns l p hp, pow_add, e,
      mul_mul_mul_comm, mul_assoc (-1:R), ← sq, ← pow_mul, mul_comm _ 2, pow_mul]
    simpa using (show P (finProd 1 (· * ·) (fun i => Q q t (l i + p i)) *
        finProd 1 (· * ·) (fun i => Q q t (p i))) from H.2.2.1 _ _ hl hd)
  · intro R z o a m b r A d c h H C
    refine ⟨fun i j k => serre _ _ _, fun i => by simp [dynkinTau], ?_, ?_, fun _ _ => rfl, ?_⟩
    · intro i j ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · simpa [dynkinTau, show i.val < j.val from lt, show ¬j.val < i.val by omega,
          h.2.2.2.2.2.1 o] using h.2.2.2.2.2.2.1 (rSignInt o b ((d i : ℤ) * A i j))
      · simp [dynkinTau, show j.val < i.val from lt, show ¬i.val < j.val by omega,
          H.2.2.2 j i, h.2.2.2.2.2.2.1]
    · intro i
      simp [sigmaSign, weightRootPair, simpleRootCoord, H.2.1, rSignInt]
    · intro k
      have e : twoRhoPair d c (simpleRootCoord A k) =
          (d k : ℤ) * intSum (fun j => A k j * (c j : ℤ)) := by
        rw [twoRhoPair, isum, isum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold simpleRootCoord
        rw [mul_assoc, H.2.2.2 j k]
        ring
      rw [e, C k]
      simp
  · intro R z o a m b r A d M h
    let ringR := build h
    have e (u v : Bool) : m (bSign o b u) (bSign o b v) = bSign o b (xor u v) :=
      bs (R := R) u v
    refine ⟨?_, ?_, ?_⟩
    · intro x y w
      rw [bl, br, e, e]
      simp [Bool.xor_comm]
    · intro x
      have negp (k : ℤ) : -k % 2 = k % 2 := by omega
      simp only [boolBilin, negp]
    · intro T x y i
      have s : sigmaSign o b d i y = bSign o b (weightRootPair d y i % 2 != 0) := by
        simp [sigmaSign, bSign, rSignInt]; split <;> split <;> first | rfl | omega
      rw [s, ← T.1 y i, bl, bl, e, e, e]
      generalize boolBilin M x y = u, boolBilin M (simpleRootCoord A i) y = v,
        boolBilin M x (simpleRootCoord A i) = w, boolBilin M y (simpleRootCoord A i) = p
      cases u <;> cases v <;> cases w <;> cases p <;> rfl
  · intro n hn
    refine ⟨?_, rhoA n, ?_⟩
    · unfold IsCartanDatum cartanA symmA
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> (try split_ifs) <;> norm_num <;> omega
    · constructor
      · intro H
        simpa [twoRhoA, symmA] using H ⟨0, hn⟩
      · intro h j
        simp only [twoRhoA, symmA, mul_one]
        apply pe
        omega
  · intro n hn
    refine ⟨?_, rhoB n hn, ?_⟩
    · unfold IsCartanDatum cartanB symmB
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> (try split_ifs) <;> norm_num <;> omega
    · constructor
      · intro H
        have e := H ⟨n-1, by omega⟩
        simp only [twoRhoB, symmB, Nat.sub_add_cancel (by omega : 1 ≤ n), if_true,
          mul_one, show 2*n-1-(n-1)=n by omega, Nat.mul_mod n n] at e
        rcases show n%2=0 ∨ n%2=1 by omega with h|h
        · exact h
        · simp [h] at e
      · intro h j
        unfold twoRhoB symmB
        split
        · rw [mul_one]
          apply pe
          omega
        · simp
  · intro n hn
    refine ⟨?_, rhoC n hn, ?_⟩
    · unfold IsCartanDatum cartanC symmC
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> (try split_ifs) <;> norm_num <;> omega
    · intro j
      unfold twoRhoC symmC
      split
      · simp
      · rw [mul_one]
        apply pe
        omega
  · intro n hn
    refine ⟨?_, rhoD n hn, ?_⟩
    · unfold IsCartanDatum cartanD symmD
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> (try split_ifs) <;> norm_num <;> omega
    · rw [← pd n hn]
      constructor
      · intro H
        simpa [twoRhoD, symmD, show n-1+2 ≥ n by omega] using H ⟨n-1, by omega⟩
      · intro h j
        simp only [twoRhoD, symmD, mul_one]
        split
        · exact h
        · apply pe
          omega
  all_goals
    first
    | (unfold IsCartanDatum IsTwoRhoCoeffs IsPivotalNegQInvariant; decide)
    | skip
  refine ⟨?_, ?_, ?_, by unfold IsPivotalNegQInvariant; decide⟩
  all_goals
    constructor
    · intro mu i
      fin_cases i <;>
        norm_num [rank, simpleRootCoord, weightRootPair, cartanA, cartanB, cartanG2,
          symmA, symmB, symmG2, Int.mul_emod]
    · decide

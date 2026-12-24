import OMAReductions.R_arxiv_2610_36179_R1

/-!
# Proof of `OMA.R_arxiv_2610_36179_R1.H1`

We prove finite search stability for skew-symmetric 4×4 quiver matrices at heights `h ≤ 7`:
if `height B ≤ h`, `height (mutate B k) = h + 1`, and `mutate B k` reaches an acyclic
quiver while staying inside `height ≤ h + 1 ≤ 8`, then `B` reaches an acyclic quiver in
fewer than `(2 * h + 1) ^ 6` steps while staying inside `height ≤ h`.

## Strategy
1. We encode skew-symmetric 4×4 matrices of height `≤ 8` into an offset-128 `Nat` 6-tuple `Q6`
   and store the 4,645 canonical `S₄ × {±1}`-representatives of cyclic matrices in `Reach(8)`
   at mutation distance `≥ 2` from acyclic in a balanced binary search tree `s2Tree`, together
   with a height-nonincreasing descent step and strictly decreasing rank `≤ 10`.
2. Kernel-reduced checks (`rfl`) verify that:
   - Every node in `s2Tree` is closed under all 4 mutations staying in height `≤ 8` (into
     distance `≤ 1` or `s2Tree`) and admits a height-nonincreasing mutation decreasing rank.
   - Every height-`≤ 8` neighbor of every distance-1 matrix (normalized via acyclicity and
     symmetry to `mutate A 1` for upper-nonnegative `A`, with `a = 1, k' = 0` handled
     algebraically since `mutate (mutate (mutate A 1) 0) 1` is always acyclic) stays in
     `Good := DistLe1 ∨ InS2`.
3. Backward induction along any path in `height ≤ 8` from `mutate B k` to an acyclic matrix
   places `B` in `Good`. Using Tang's Lemma 4.1 (`acyclic_mutate_height_le`) for `DistLe1`
   and strong induction on the certified rank for `InS2`, `B` reaches an acyclic quiver in
   at most `17 < (2 * h + 1) ^ 6` (for `h ≥ 1`, and `0` steps for `h = 0`) mutations without
   ever exceeding `height B`.
-/

namespace OMA.QuiverH1

open OMA.S_arxiv_2610_36179

private structure Q6 where
  u0 : ℕ
  u1 : ℕ
  u2 : ℕ
  u3 : ℕ
  u4 : ℕ
  u5 : ℕ
  deriving DecidableEq

private def negU (u : ℕ) : ℕ := 256 - u

private def absU (u : ℕ) : ℕ :=
  match Nat.ble 128 u with
  | true => u - 128
  | false => 128 - u

private def max2 (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

private def min2 (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

private def heightQ (q : Q6) : ℕ :=
  max2 (max2 (absU q.u0) (absU q.u1))
    (max2 (max2 (absU q.u2) (absU q.u3)) (max2 (absU q.u4) (absU q.u5)))

private def inBox8 (q : Q6) : Bool :=
  Nat.ble 120 q.u0 && Nat.ble q.u0 136 &&
  Nat.ble 120 q.u1 && Nat.ble q.u1 136 &&
  Nat.ble 120 q.u2 && Nat.ble q.u2 136 &&
  Nat.ble 120 q.u3 && Nat.ble q.u3 136 &&
  Nat.ble 120 q.u4 && Nat.ble q.u4 136 &&
  Nat.ble 120 q.u5 && Nat.ble q.u5 136

private def mutE (ij ik kj : ℕ) : ℕ :=
  ij + (ik - 128) * (kj - 128) - (128 - ik) * (128 - kj)

private def mutQ (q : Q6) (k : ℕ) : Q6 :=
  match k with
  | 0 =>
    let n0 := negU q.u0
    let n1 := negU q.u1
    ⟨n0, n1, negU q.u2, mutE q.u3 n0 q.u1, mutE q.u4 n0 q.u2, mutE q.u5 n1 q.u2⟩
  | 1 =>
    let n3 := negU q.u3
    ⟨negU q.u0, mutE q.u1 q.u0 q.u3, mutE q.u2 q.u0 q.u4, n3, negU q.u4, mutE q.u5 n3 q.u4⟩
  | 2 =>
    let n3 := negU q.u3
    ⟨mutE q.u0 q.u1 n3, negU q.u1, mutE q.u2 q.u1 q.u5, n3, mutE q.u4 q.u3 q.u5, negU q.u5⟩
  | _ =>
    let n4 := negU q.u4
    let n5 := negU q.u5
    ⟨mutE q.u0 q.u2 n4, mutE q.u1 q.u2 n5, negU q.u2, mutE q.u3 q.u4 n5, n4, n5⟩

private def no3 (a b c : ℕ) : Bool :=
  !((Nat.blt 128 a && Nat.blt 128 c && Nat.blt b 128) ||
    (Nat.blt a 128 && Nat.blt c 128 && Nat.blt 128 b))

private def isAcycQ (q : Q6) : Bool :=
  (Nat.ble 128 q.u0 && Nat.ble 128 q.u1 && Nat.ble 128 q.u2 && no3 q.u3 q.u4 q.u5) ||
  (Nat.ble q.u0 128 && Nat.ble 128 q.u3 && Nat.ble 128 q.u4 && no3 q.u1 q.u2 q.u5) ||
  (Nat.ble q.u1 128 && Nat.ble q.u3 128 && Nat.ble 128 q.u5 && no3 q.u0 q.u2 q.u4) ||
  (Nat.ble q.u2 128 && Nat.ble q.u4 128 && Nat.ble q.u5 128 && no3 q.u0 q.u1 q.u3)

private def isDistLe1Q (q : Q6) : Bool :=
  isAcycQ q || isAcycQ (mutQ q 0) || isAcycQ (mutQ q 1) || isAcycQ (mutQ q 2) || isAcycQ (mutQ q 3)

private def getU (q : Q6) (i j : ℕ) : ℕ :=
  match i, j with
  | 0, 1 => q.u0
  | 0, 2 => q.u1
  | 0, 3 => q.u2
  | 1, 2 => q.u3
  | 1, 3 => q.u4
  | 2, 3 => q.u5
  | 1, 0 => negU q.u0
  | 2, 0 => negU q.u1
  | 3, 0 => negU q.u2
  | 2, 1 => negU q.u3
  | 3, 1 => negU q.u4
  | 3, 2 => negU q.u5
  | _, _ => 128

private def packQ (q : Q6) : ℕ :=
  ((q.u0 - 120) <<< 25) + ((q.u1 - 120) <<< 20) + ((q.u2 - 120) <<< 15) +
  ((q.u3 - 120) <<< 10) + ((q.u4 - 120) <<< 5) + (q.u5 - 120)

private def unpackKey (k : ℕ) : Q6 :=
  ⟨((k >>> 25) &&& 31) + 120,
   ((k >>> 20) &&& 31) + 120,
   ((k >>> 15) &&& 31) + 120,
   ((k >>> 10) &&& 31) + 120,
   ((k >>> 5) &&& 31) + 120,
   (k &&& 31) + 120⟩

private def symKey (q : Q6) (p0 p1 p2 p3 : ℕ) (flip : Bool) : ℕ :=
  let g (i j : ℕ) : ℕ := match flip with | true => negU (getU q i j) | false => getU q i j
  packQ ⟨g p0 p1, g p0 p2, g p0 p3, g p1 p2, g p1 p3, g p2 p3⟩

private def tryEdge (q : Q6) (H uVal u v w z best : ℕ) : ℕ :=
  match Nat.beq (absU uVal) H with
  | false => best
  | true =>
    let f1 := Nat.blt 128 uVal
    let f2 := !f1
    let b1 := min2 best (symKey q u v w z f1)
    let b2 := min2 b1 (symKey q u v z w f1)
    let b3 := min2 b2 (symKey q v u w z f2)
    min2 b3 (symKey q v u z w f2)

private def fastCanonKey (q : Q6) : ℕ :=
  let H := heightQ q
  match Nat.beq H 0 with
  | true => packQ q
  | false =>
    let b0 := tryEdge q H q.u0 0 1 2 3 2000000000
    let b1 := tryEdge q H q.u1 0 2 1 3 b0
    let b2 := tryEdge q H q.u2 0 3 1 2 b1
    let b3 := tryEdge q H q.u3 1 2 0 3 b2
    let b4 := tryEdge q H q.u4 1 3 0 2 b3
    tryEdge q H q.u5 2 3 0 1 b4

private inductive QTree
  | E : QTree
  | L : ℕ → QTree
  | N : ℕ → QTree → QTree → QTree

open QTree

private def lookup (k : ℕ) : QTree → ℕ
  | E => 0
  | L kv => match Nat.beq k (kv >>> 6) with | true => kv &&& 63 | false => 0
  | N kv l r =>
    let key := kv >>> 6
    match Nat.beq k key with
    | true => kv &&& 63
    | false =>
      match Nat.blt k key with
      | true => lookup k l
      | false => lookup k r

private def inS2OrLe1 (t : QTree) (q : Q6) : Bool :=
  match inBox8 q with
  | false => true
  | true =>
    match isDistLe1Q q with
    | true => true
    | false => Nat.blt 0 (lookup (fastCanonKey q) t)

private def inS2OrLe1Fast (t : QTree) (q : Q6) : Bool :=
  match isDistLe1Q q with
  | true => true
  | false => Nat.blt 0 (lookup (fastCanonKey q) t)

private def checkNode (t : QTree) (kv : ℕ) : Bool :=
  let key := kv >>> 6
  let val := kv &&& 63
  let rank := val >>> 2
  let step := val &&& 3
  let q := unpackKey key
  inS2OrLe1 t (mutQ q 0) && inS2OrLe1 t (mutQ q 1) &&
  inS2OrLe1 t (mutQ q 2) && inS2OrLe1 t (mutQ q 3) &&
  let v := mutQ q step
  Nat.ble (heightQ v) (heightQ q) &&
  (match isDistLe1Q v with
   | true => true
   | false =>
     let rv := lookup (fastCanonKey v) t
     Nat.blt 0 rv && Nat.blt (rv >>> 2) rank)

private def checkTree (t : QTree) : QTree → Bool
  | E => true
  | L kv => checkNode t kv
  | N kv l r => checkNode t kv && checkTree t l && checkTree t r

private def loopNat : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n + 1, f => f (n + 1) && loopNat n f

private def checkAcycK0A (t : QTree) (a : ℕ) : Bool :=
  loopNat 8 fun d =>
    match Nat.ble (a * d) 8 with
    | false => true
    | true =>
      loopNat (8 - a * d) fun b =>
        match Nat.ble (a * (b + a * d)) (d + 8) with
        | false => true
        | true =>
          loopNat 8 fun e =>
            match Nat.beq d 0 && Nat.beq e 0 with
            | true => true
            | false =>
              match Nat.ble (a * e) 8 with
              | false => true
              | true =>
                loopNat (8 - a * e) fun c =>
                  match Nat.ble (a * (c + a * e)) (e + 8) with
                  | false => true
                  | true =>
                    loopNat 8 fun f =>
                      inS2OrLe1Fast t ⟨128 + a, 128 - (b + a * d), 128 - (c + a * e),
                        128 + a * (b + a * d) - d, 128 + a * (c + a * e) - e, 128 + f⟩

private def checkAcycK0All (t : QTree) : Bool :=
  checkAcycK0A t 2 && checkAcycK0A t 3 && checkAcycK0A t 4 && checkAcycK0A t 5 &&
  checkAcycK0A t 6 && checkAcycK0A t 7 && checkAcycK0A t 8

private def checkAcycK2AD (t : QTree) (a d : ℕ) : Bool :=
  match Nat.ble (a * d) 8 with
  | false => true
  | true =>
    loopNat (8 - a * d) fun b =>
      let bd := b + a * d
      match Nat.ble (bd * d) (a + 8) with
      | false => true
      | true =>
        loopNat 8 fun e =>
          match Nat.beq d 0 && Nat.beq e 0 with
          | true => true
          | false =>
            match Nat.ble (a * e) 8 with
            | false => true
            | true =>
              loopNat (8 - a * e) fun c =>
                let ce := c + a * e
                let fMax := match Nat.beq bd 0 with | true => 8 | false => (8 - ce) / bd
                loopNat fMax fun f =>
                  inS2OrLe1Fast t ⟨128 + bd * d - a, 128 - bd, 128 + ce + bd * f,
                    128 + d, 128 - e, 128 - f⟩

private def checkAcycK2A (t : QTree) (a : ℕ) : Bool :=
  loopNat 8 fun d => checkAcycK2AD t a d

private def checkAcycK3AE (t : QTree) (a e : ℕ) : Bool :=
  match Nat.ble (a * e) 8 with
  | false => true
  | true =>
    loopNat (8 - a * e) fun c =>
      let ce := c + a * e
      match Nat.ble (ce * e) (a + 8) with
      | false => true
      | true =>
        loopNat 8 fun d =>
          match Nat.beq d 0 && Nat.beq e 0 with
          | true => true
          | false =>
            match Nat.ble (a * d) 8 with
            | false => true
            | true =>
              let fMax := match Nat.beq e 0 with | true => 8 | false => (8 - d) / e
              loopNat (8 - a * d) fun b =>
                loopNat fMax fun f =>
                  inS2OrLe1Fast t ⟨128 + ce * e - a, 128 + b + a * d, 128 - ce,
                    128 - d - e * f, 128 + e, 128 - f⟩

private def checkAcycK3A (t : QTree) (a : ℕ) : Bool :=
  loopNat 8 fun e => checkAcycK3AE t a e

-- ============================================================================
-- Section 1: Basic QuiverMatrix / Q6 bridge lemmas
-- ============================================================================

private abbrev Skew (B : QuiverMatrix) : Prop := ∀ i j, B i j = -B j i

private lemma mutate_skew' {B : QuiverMatrix} (hs : Skew B) (k : Fin 4) : Skew (mutate B k) := by
  intro i j
  by_cases hi : i = k
  · simp [mutate, hi, hs k j]
  by_cases hj : j = k
  · simp [mutate, hi, hj, hs i k]
  simp only [mutate, hi, hj, or_false, ↓reduceIte]
  rw [hs i j, hs i k, hs k j]
  simp only [neg_neg]
  ring

private lemma mutate_invol' (B : QuiverMatrix) (k : Fin 4) : mutate (mutate B k) k = B := by
  ext i j
  by_cases hi : i = k
  · simp [mutate, hi]
  by_cases hj : j = k
  · simp [mutate, hi, hj]
  simp only [mutate, hi, hj, or_false, ↓reduceIte, or_true, neg_neg]
  ring

private lemma runMutations_skew {B : QuiverMatrix} (hs : Skew B) (w : List (Fin 4)) :
    Skew (runMutations B w) := by
  induction w generalizing B with
  | nil => exact hs
  | cons a l ih => exact ih (mutate_skew' hs a)

private lemma height_le_iff' {B : QuiverMatrix} {h : ℕ} :
    height B ≤ h ↔ ∀ i j, (B i j).natAbs ≤ h := by
  simp only [height, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩

private lemma le_height' (B : QuiverMatrix) (i j : Fin 4) : (B i j).natAbs ≤ height B :=
  Finset.le_sup (f := fun p : Fin 4 × Fin 4 => (B p.1 p.2).natAbs) (Finset.mem_univ (i, j))

private lemma height_mutate_le_72 {B : QuiverMatrix} (h8 : height B ≤ 8) (k : Fin 4) :
    height (mutate B k) ≤ 72 := by
  rw [height_le_iff'] at h8 ⊢
  intro i j
  unfold mutate
  split_ifs
  · have := h8 i j; omega
  · have h1 := h8 i j
    have h2 := h8 i k
    have h3 := h8 k j
    have hm1 : 0 ≤ max (B i k) 0 * max (B k j) 0 := mul_nonneg (le_max_right _ 0) (le_max_right _ 0)
    have hm2 : max (B i k) 0 * max (B k j) 0 ≤ 64 := by
      have ha : max (B i k) 0 ≤ 8 := by omega
      have hb : max (B k j) 0 ≤ 8 := by omega
      exact (mul_le_mul ha hb (le_max_right _ 0) (by norm_num)).trans (by norm_num)
    have hm3 : 0 ≤ max (-B i k) 0 * max (-B k j) 0 := mul_nonneg (le_max_right _ 0) (le_max_right _ 0)
    have hm4 : max (-B i k) 0 * max (-B k j) 0 ≤ 64 := by
      have ha : max (-B i k) 0 ≤ 8 := by omega
      have hb : max (-B k j) 0 ≤ 8 := by omega
      exact (mul_le_mul ha hb (le_max_right _ 0) (by norm_num)).trans (by norm_num)
    omega

private def toQ6 (B : QuiverMatrix) : Q6 :=
  ⟨(B 0 1 + 128).toNat, (B 0 2 + 128).toNat, (B 0 3 + 128).toNat,
   (B 1 2 + 128).toNat, (B 1 3 + 128).toNat, (B 2 3 + 128).toNat⟩

private lemma absU_spec {x : ℤ} (hx : x.natAbs ≤ 128) : absU (x + 128).toNat = x.natAbs := by
  unfold absU
  cases h : Nat.ble 128 (x + 128).toNat
  · have hlt : ¬ 128 ≤ (x + 128).toNat := fun hle => by
      have := Nat.ble_eq.mpr hle; rw [this] at h; exact Bool.noConfusion h
    dsimp only; omega
  · have hle : 128 ≤ (x + 128).toNat := Nat.ble_eq.mp h
    dsimp only; omega

private lemma max2_eq (a b : ℕ) : max2 a b = max a b := by
  unfold max2
  cases h : Nat.ble a b
  · have hlt : ¬ a ≤ b := fun hle => by
      have := Nat.ble_eq.mpr hle; rw [this] at h; exact Bool.noConfusion h
    dsimp only; omega
  · have hle : a ≤ b := Nat.ble_eq.mp h
    dsimp only; omega

private lemma min2_eq (a b : ℕ) : min2 a b = min a b := by
  unfold min2
  cases h : Nat.ble a b
  · have hlt : ¬ a ≤ b := fun hle => by
      have := Nat.ble_eq.mpr hle; rw [this] at h; exact Bool.noConfusion h
    dsimp only; omega
  · have hle : a ≤ b := Nat.ble_eq.mp h
    dsimp only; omega

private lemma heightQ_toQ6 {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 128) :
    heightQ (toQ6 B) = height B := by
  have hbd := height_le_iff'.mp hb
  have hdiag : ∀ i : Fin 4, B i i = 0 := fun i => by have := hs i i; omega
  have hsym : ∀ i j : Fin 4, (B i j).natAbs = (B j i).natAbs := fun i j => by
    rw [hs i j, Int.natAbs_neg]
  unfold heightQ toQ6
  simp only [max2_eq, absU_spec (hbd 0 1), absU_spec (hbd 0 2), absU_spec (hbd 0 3),
    absU_spec (hbd 1 2), absU_spec (hbd 1 3), absU_spec (hbd 2 3)]
  apply le_antisymm
  · exact max_le (max_le (le_height' B 0 1) (le_height' B 0 2))
      (max_le (max_le (le_height' B 0 3) (le_height' B 1 2))
        (max_le (le_height' B 1 3) (le_height' B 2 3)))
  · rw [height_le_iff']
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hdiag 0]; exact Nat.zero_le _
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [hsym 1 0]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · rw [hdiag 1]; exact Nat.zero_le _
    · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [hsym 2 0]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · rw [hsym 2 1]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [hdiag 2]; exact Nat.zero_le _
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [hsym 3 0]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [hsym 3 1]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [hsym 3 2]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [hdiag 3]; exact Nat.zero_le _

private lemma inBox8_toQ6_iff {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 128) :
    inBox8 (toQ6 B) = true ↔ height B ≤ 8 := by
  have hbd := height_le_iff'.mp hb
  have hdiag : ∀ i : Fin 4, B i i = 0 := fun i => by have := hs i i; omega
  unfold inBox8 toQ6
  simp only [Bool.and_eq_true, Nat.ble_eq]
  rw [height_le_iff']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0l, h0u⟩, h1l⟩, h1u⟩, h2l⟩, h2u⟩, h3l⟩, h3u⟩, h4l⟩, h4u⟩, h5l⟩, h5u⟩ i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hdiag 0]; omega
    · omega
    · omega
    · omega
    · rw [hs 1 0]; omega
    · rw [hdiag 1]; omega
    · omega
    · omega
    · rw [hs 2 0]; omega
    · rw [hs 2 1]; omega
    · rw [hdiag 2]; omega
    · omega
    · rw [hs 3 0]; omega
    · rw [hs 3 1]; omega
    · rw [hs 3 2]; omega
    · rw [hdiag 3]; omega
  · intro h
    have := h 0 1; have := h 0 2; have := h 0 3; have := h 1 2; have := h 1 3; have := h 2 3
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

private lemma negU_spec {x : ℤ} (hx : x.natAbs ≤ 128) :
    negU (x + 128).toNat = (-x + 128).toNat := by
  unfold negU; omega

private lemma mutE_spec {x y z : ℤ} (hx : x.natAbs ≤ 8) (hy : y.natAbs ≤ 8) (hz : z.natAbs ≤ 8) :
    mutE (x + 128).toNat (y + 128).toNat (z + 128).toNat =
      (x + max y 0 * max z 0 - max (-y) 0 * max (-z) 0 + 128).toNat := by
  unfold mutE
  by_cases hy0 : 0 ≤ y <;> by_cases hz0 : 0 ≤ z
  · have h1 : (y + 128).toNat - 128 = y.toNat := by omega
    have h2 : (z + 128).toNat - 128 = z.toNat := by omega
    have h3 : 128 - (y + 128).toNat = 0 := by omega
    have h4 : 128 - (z + 128).toNat = 0 := by omega
    rw [h1, h2, h3, h4, mul_zero, Nat.sub_zero, max_eq_left hy0, max_eq_left hz0,
      max_eq_right (by omega : -y ≤ 0), max_eq_right (by omega : -z ≤ 0), mul_zero, sub_zero]
    have hpy : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy0
    have hpz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    have hprod_nn : 0 ≤ y * z := mul_nonneg hy0 hz0
    have hcast : (((x + 128).toNat + y.toNat * z.toNat : ℕ) : ℤ) = x + y * z + 128 := by
      push_cast; rw [hpy, hpz, Int.toNat_of_nonneg (by omega : 0 ≤ x + 128)]; ring
    have hto : (x + y * z + 128).toNat = (x + 128).toNat + y.toNat * z.toNat := by
      rw [← hcast, Int.toNat_natCast]
    exact hto.symm
  · have h1 : (y + 128).toNat - 128 = y.toNat := by omega
    have h2 : (z + 128).toNat - 128 = 0 := by omega
    have h3 : 128 - (y + 128).toNat = 0 := by omega
    rw [h1, h2, h3, mul_zero, zero_mul, Nat.add_zero, Nat.sub_zero,
      max_eq_right (by omega : z ≤ 0), mul_zero, max_eq_right (by omega : -y ≤ 0), zero_mul]
    simp
  · have h1 : (y + 128).toNat - 128 = 0 := by omega
    have h2 : 128 - (z + 128).toNat = 0 := by omega
    rw [h1, h2, zero_mul, mul_zero, Nat.add_zero, Nat.sub_zero,
      max_eq_right (by omega : y ≤ 0), zero_mul, max_eq_right (by omega : -z ≤ 0), mul_zero]
    simp
  · have h1 : (y + 128).toNat - 128 = 0 := by omega
    have h2 : (z + 128).toNat - 128 = 0 := by omega
    have h3 : 128 - (y + 128).toNat = (-y).toNat := by omega
    have h4 : 128 - (z + 128).toNat = (-z).toNat := by omega
    rw [h1, h2, h3, h4, mul_zero, Nat.add_zero,
      max_eq_right (by omega : y ≤ 0), max_eq_right (by omega : z ≤ 0), mul_zero, add_zero,
      max_eq_left (by omega : 0 ≤ -y), max_eq_left (by omega : 0 ≤ -z)]
    have hny : ((-y).toNat : ℤ) = -y := Int.toNat_of_nonneg (by omega)
    have hnz : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hprod_le : (-y).toNat * (-z).toNat ≤ 64 :=
      (Nat.mul_le_mul (by omega : (-y).toNat ≤ 8) (by omega : (-z).toNat ≤ 8)).trans (by decide)
    have hle : (-y).toNat * (-z).toNat ≤ (x + 128).toNat := by omega
    have hcast : (((x + 128).toNat - (-y).toNat * (-z).toNat : ℕ) : ℤ) = x - (-y) * (-z) + 128 := by
      rw [Nat.cast_sub hle, Nat.cast_mul, hny, hnz, Int.toNat_of_nonneg (by omega : 0 ≤ x + 128)]; ring
    have hto : (x - (-y) * (-z) + 128).toNat = (x + 128).toNat - (-y).toNat * (-z).toNat := by
      rw [← hcast, Int.toNat_natCast]
    exact hto.symm

private lemma mutQ_toQ6 {B : QuiverMatrix} (hs : Skew B) (h8 : height B ≤ 8) (k : Fin 4) :
    mutQ (toQ6 B) k.val = toQ6 (mutate B k) := by
  have hbd := height_le_iff'.mp h8
  have hbd128 : ∀ i j, (B i j).natAbs ≤ 128 := fun i j => (hbd i j).trans (by decide)
  have hneg : ∀ i j, negU (B i j + 128).toNat = (B j i + 128).toNat := fun i j => by
    rw [negU_spec (hbd128 i j), hs j i]
  rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · change Q6.mk _ _ _ _ _ _ = toQ6 (mutate B 0); unfold toQ6 mutate; congr 1
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 0 1)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 0 2)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 0 3)
    · rw [if_neg (by decide), hneg 0 1]; exact mutE_spec (hbd 1 2) (hbd 1 0) (hbd 0 2)
    · rw [if_neg (by decide), hneg 0 1]; exact mutE_spec (hbd 1 3) (hbd 1 0) (hbd 0 3)
    · rw [if_neg (by decide), hneg 0 2]; exact mutE_spec (hbd 2 3) (hbd 2 0) (hbd 0 3)
  · change Q6.mk _ _ _ _ _ _ = toQ6 (mutate B 1); unfold toQ6 mutate; congr 1
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 0 1)
    · rw [if_neg (by decide)]; exact mutE_spec (hbd 0 2) (hbd 0 1) (hbd 1 2)
    · rw [if_neg (by decide)]; exact mutE_spec (hbd 0 3) (hbd 0 1) (hbd 1 3)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 1 2)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 1 3)
    · rw [if_neg (by decide), hneg 1 2]; exact mutE_spec (hbd 2 3) (hbd 2 1) (hbd 1 3)
  · change Q6.mk _ _ _ _ _ _ = toQ6 (mutate B 2); unfold toQ6 mutate; congr 1
    · rw [if_neg (by decide), hneg 1 2]; exact mutE_spec (hbd 0 1) (hbd 0 2) (hbd 2 1)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 0 2)
    · rw [if_neg (by decide)]; exact mutE_spec (hbd 0 3) (hbd 0 2) (hbd 2 3)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 1 2)
    · rw [if_neg (by decide)]; exact mutE_spec (hbd 1 3) (hbd 1 2) (hbd 2 3)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 2 3)
  · change Q6.mk _ _ _ _ _ _ = toQ6 (mutate B 3); unfold toQ6 mutate; congr 1
    · rw [if_neg (by decide), hneg 1 3]; exact mutE_spec (hbd 0 1) (hbd 0 3) (hbd 3 1)
    · rw [if_neg (by decide), hneg 2 3]; exact mutE_spec (hbd 0 2) (hbd 0 3) (hbd 3 2)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 0 3)
    · rw [if_neg (by decide), hneg 2 3]; exact mutE_spec (hbd 1 2) (hbd 1 3) (hbd 3 2)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 1 3)
    · rw [if_pos (by decide)]; exact negU_spec (hbd128 2 3)

-- ============================================================================
-- Section 2: Acyclicity & Lemma 4.1
-- ============================================================================

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

private noncomputable def mkPerm4 (p0 p1 p2 p3 : Fin 4) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![p0, p1, p2, p3] (Finite.injective_iff_bijective.mp fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all)

private lemma acyclic_of_order {B : QuiverMatrix} (hs : Skew B)
    (p0 p1 p2 p3 : Fin 4)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (e01 : 0 ≤ B p0 p1) (e02 : 0 ≤ B p0 p2) (e03 : 0 ≤ B p0 p3)
    (e12 : 0 ≤ B p1 p2) (e13 : 0 ≤ B p1 p3) (e23 : 0 ≤ B p2 p3) : Acyclic B := by
  let σ := mkPerm4 p0 p1 p2 p3 h01 h02 h03 h12 h13 h23
  refine ⟨σ.symm, fun i j hij => ?_⟩
  obtain ⟨a, rfl⟩ := σ.surjective i
  obtain ⟨b, rfl⟩ := σ.surjective j
  simp only [Equiv.symm_apply_apply]
  have hp0 : σ 0 = p0 := rfl
  have hp1 : σ 1 = p1 := rfl
  have hp2 : σ 2 = p2 := rfl
  have hp3 : σ 3 = p3 := rfl
  have hdiag : ∀ x, B x x = 0 := fun x => by have := hs x x; omega
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hp0, hp1, hp2, hp3] at hij ⊢
  all_goals first
    | decide
    | (rw [hdiag] at hij; omega)
    | (rw [hs] at hij; omega)

private lemma acyclic_of_source_no3 {B : QuiverMatrix} (hs : Skew B)
    (s a b c : Fin 4)
    (hsa : s ≠ a) (hsb : s ≠ b) (hsc : s ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : 0 ≤ B s a) (e2 : 0 ≤ B s b) (e3 : 0 ≤ B s c)
    (hno1 : ¬ (0 < B a b ∧ 0 < B b c ∧ B a c < 0))
    (hno2 : ¬ (B a b < 0 ∧ B b c < 0 ∧ 0 < B a c)) : Acyclic B := by
  have hba : B b a = -B a b := hs b a
  have hca : B c a = -B a c := hs c a
  have hcb : B c b = -B b c := hs c b
  by_cases h1 : 0 ≤ B a b <;> by_cases h2 : 0 ≤ B b c <;> by_cases h3 : 0 ≤ B a c
  · exact acyclic_of_order hs s a b c hsa hsb hsc hab hac hbc e1 e2 e3 h1 h3 h2
  · have h_eq : B a b = 0 ∨ B b c = 0 := by omega
    rcases h_eq with h0 | h0
    · exact acyclic_of_order hs s b c a hsb hsc hsa hbc hab.symm hac.symm e2 e3 e1 h2 (by omega) (by omega)
    · exact acyclic_of_order hs s c a b hsc hsa hsb hac.symm hbc.symm hab e3 e1 e2 (by omega) (by omega) h1
  · exact acyclic_of_order hs s a c b hsa hsc hsb hac hab hbc.symm e1 e3 e2 h3 h1 (by omega)
  · exact acyclic_of_order hs s c a b hsc hsa hsb hac.symm hbc.symm hab e3 e1 e2 (by omega) (by omega) h1
  · exact acyclic_of_order hs s b a c hsb hsa hsc hab.symm hbc hac e2 e1 e3 (by omega) h2 h3
  · exact acyclic_of_order hs s b c a hsb hsc hsa hbc hab.symm hac.symm e2 e3 e1 h2 (by omega) (by omega)
  · by_cases h30 : B a c = 0
    · exact acyclic_of_order hs s c b a hsc hsb hsa hbc.symm hac.symm hab.symm e3 e2 e1
        (by omega) (by omega) (by omega)
    · exfalso; exact hno2 ⟨by omega, by omega, by omega⟩
  · exact acyclic_of_order hs s c b a hsc hsb hsa hbc.symm hac.symm hab.symm e3 e2 e1 (by omega) (by omega) (by omega)

private lemma no3_spec {x y z : ℤ}
    (h : no3 (x + 128).toNat (y + 128).toNat (z + 128).toNat = true) :
    ¬ (0 < x ∧ 0 < z ∧ y < 0) ∧ ¬ (x < 0 ∧ z < 0 ∧ 0 < y) := by
  unfold no3 at h
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  constructor
  · rintro ⟨h1, h2, h3⟩
    have c1 : Nat.blt 128 (x + 128).toNat = true := Nat.blt_eq.mpr (by omega)
    have c2 : Nat.blt 128 (z + 128).toNat = true := Nat.blt_eq.mpr (by omega)
    have c3 : Nat.blt (y + 128).toNat 128 = true := Nat.blt_eq.mpr (by omega)
    rw [c1, c2, c3] at h; simp at h
  · rintro ⟨h1, h2, h3⟩
    have c1 : Nat.blt (x + 128).toNat 128 = true := Nat.blt_eq.mpr (by omega)
    have c2 : Nat.blt (z + 128).toNat 128 = true := Nat.blt_eq.mpr (by omega)
    have c3 : Nat.blt 128 (y + 128).toNat = true := Nat.blt_eq.mpr (by omega)
    rw [c1, c2, c3] at h; simp at h

private lemma isAcycQ_sound {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 80)
    (h : isAcycQ (toQ6 B) = true) : Acyclic B := by
  have hbd := height_le_iff'.mp hb
  unfold isAcycQ toQ6 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with (((⟨⟨⟨h1, h2⟩, h3⟩, hno⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, hno⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, hno⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, hno⟩)
  · obtain ⟨n1, n2⟩ := no3_spec hno
    exact acyclic_of_source_no3 hs 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) n1 n2
  · obtain ⟨n1, n2⟩ := no3_spec hno
    exact acyclic_of_source_no3 hs 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs 1 0]; omega) (by omega) (by omega) n1 n2
  · obtain ⟨n1, n2⟩ := no3_spec hno
    exact acyclic_of_source_no3 hs 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs 2 0]; omega) (by rw [hs 2 1]; omega) (by omega) n1 n2
  · obtain ⟨n1, n2⟩ := no3_spec hno
    exact acyclic_of_source_no3 hs 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs 3 0]; omega) (by rw [hs 3 1]; omega) (by rw [hs 3 2]; omega) n1 n2

private def DistLe1 (B : QuiverMatrix) : Prop :=
  Acyclic B ∨ ∃ k : Fin 4, Acyclic (mutate B k)

private lemma isDistLe1Q_sound {B : QuiverMatrix} (hs : Skew B) (h8 : height B ≤ 8)
    (h : isDistLe1Q (toQ6 B) = true) : DistLe1 B := by
  unfold isDistLe1Q at h
  simp only [Bool.or_eq_true] at h
  have h72 : ∀ k : Fin 4, height (mutate B k) ≤ 80 := fun k => (height_mutate_le_72 h8 k).trans (by decide)
  rcases h with (((h0 | h1) | h2) | h3) | h4
  · exact Or.inl (isAcycQ_sound hs (h8.trans (by decide)) h0)
  · rw [show (0 : ℕ) = (0 : Fin 4).val from rfl, mutQ_toQ6 hs h8 0] at h1
    exact Or.inr ⟨0, isAcycQ_sound (mutate_skew' hs 0) (h72 0) h1⟩
  · rw [show (1 : ℕ) = (1 : Fin 4).val from rfl, mutQ_toQ6 hs h8 1] at h2
    exact Or.inr ⟨1, isAcycQ_sound (mutate_skew' hs 1) (h72 1) h2⟩
  · rw [show (2 : ℕ) = (2 : Fin 4).val from rfl, mutQ_toQ6 hs h8 2] at h3
    exact Or.inr ⟨2, isAcycQ_sound (mutate_skew' hs 2) (h72 2) h3⟩
  · rw [show (3 : ℕ) = (3 : Fin 4).val from rfl, mutQ_toQ6 hs h8 3] at h4
    exact Or.inr ⟨3, isAcycQ_sound (mutate_skew' hs 3) (h72 3) h4⟩

/-- Lemma 4.1 (Tang): mutating an acyclic quiver never decreases any entry magnitude. -/
private lemma acyclic_mutate_height_le {A : QuiverMatrix} (hs : Skew A) (ha : Acyclic A) (k : Fin 4) :
    height A ≤ height (mutate A k) := by
  obtain ⟨rank, hrank⟩ := ha
  rw [height_le_iff']
  intro i j
  have hle : (A i j).natAbs ≤ (mutate A k i j).natAbs := by
    unfold mutate
    split_ifs
    · rw [Int.natAbs_neg]
    · by_cases h1 : 0 < A i k ∧ 0 < A k j
      · have hlt : rank i < rank j := (hrank i k h1.1).trans (hrank k j h1.2)
        have hij : 0 ≤ A i j := by
          by_contra hneg
          have hji : 0 < A j i := by rw [hs j i]; omega
          exact lt_asymm hlt (hrank j i hji)
        have hpos : 0 < max (A i k) 0 * max (A k j) 0 := by
          rw [max_eq_left h1.1.le, max_eq_left h1.2.le]; exact mul_pos h1.1 h1.2
        have hzero : max (-A i k) 0 * max (-A k j) 0 = 0 := by
          rw [max_eq_right (by omega : -A i k ≤ 0), zero_mul]
        rw [hzero, sub_zero]; omega
      · by_cases h2 : A i k < 0 ∧ A k j < 0
        · have hki : 0 < A k i := by rw [hs k i]; omega
          have hjk : 0 < A j k := by rw [hs j k]; omega
          have hlt : rank j < rank i := (hrank j k hjk).trans (hrank k i hki)
          have hij : A i j ≤ 0 := by
            by_contra hpos
            exact lt_asymm hlt (hrank i j (by omega))
          have hzero : max (A i k) 0 * max (A k j) 0 = 0 := by
            rw [max_eq_right h2.1.le, zero_mul]
          have hpos : 0 < max (-A i k) 0 * max (-A k j) 0 := by
            rw [max_eq_left (by omega : 0 ≤ -A i k), max_eq_left (by omega : 0 ≤ -A k j)]
            exact mul_pos (by omega) (by omega)
          rw [hzero, add_zero]; omega
        · have hz1 : max (A i k) 0 * max (A k j) 0 = 0 := by
            by_cases ha1 : 0 < A i k
            · have hb1 : A k j ≤ 0 := by omega
              rw [max_eq_right hb1, mul_zero]
            · rw [max_eq_right (by omega : A i k ≤ 0), zero_mul]
          have hz2 : max (-A i k) 0 * max (-A k j) 0 = 0 := by
            by_cases ha2 : A i k < 0
            · have hb2 : 0 ≤ A k j := by omega
              rw [max_eq_right (by omega : -A k j ≤ 0), mul_zero]
            · rw [max_eq_right (by omega : -A i k ≤ 0), zero_mul]
          rw [hz1, hz2, add_zero, sub_zero]
  exact hle.trans (le_height' (mutate A k) i j)

-- ============================================================================
-- Section 3: Symmetries (S_4 x {+-1}) & fastCanonKey_sym
-- ============================================================================

private def applySym (π : Equiv.Perm (Fin 4)) (flip : Bool) (B : QuiverMatrix) : QuiverMatrix :=
  fun i j => if flip then -(B (π i) (π j)) else B (π i) (π j)

private lemma applySym_skew (π : Equiv.Perm (Fin 4)) (flip : Bool) {B : QuiverMatrix} (hs : Skew B) :
    Skew (applySym π flip B) := by
  intro i j; unfold applySym; cases flip <;> simp [hs (π i) (π j)]

private lemma applySym_height (π : Equiv.Perm (Fin 4)) (flip : Bool) (B : QuiverMatrix) :
    height (applySym π flip B) = height B := by
  apply le_antisymm
  · rw [height_le_iff']; intro i j
    unfold applySym; cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]
    all_goals exact le_height' B (π i) (π j)
  · rw [height_le_iff']; intro i j
    have h := le_height' (applySym π flip B) (π.symm i) (π.symm j)
    unfold applySym at h
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply, Int.natAbs_neg] at h
    all_goals exact h

private def revFin4 : Equiv.Perm (Fin 4) where
  toFun := ![3, 2, 1, 0]
  invFun := ![3, 2, 1, 0]
  left_inv := by decide
  right_inv := by decide

private lemma applySym_acyclic (π : Equiv.Perm (Fin 4)) (flip : Bool) {B : QuiverMatrix} (hs : Skew B) :
    Acyclic (applySym π flip B) ↔ Acyclic B := by
  have fwd : ∀ (σ : Equiv.Perm (Fin 4)) (fl : Bool) (M : QuiverMatrix),
      Skew M → Acyclic M → Acyclic (applySym σ fl M) := by
    rintro σ fl M hM ⟨rank, hrank⟩
    cases fl
    · refine ⟨σ.trans rank, fun i j hij => ?_⟩
      exact hrank (σ i) (σ j) hij
    · refine ⟨(σ.trans rank).trans revFin4, fun i j hij => ?_⟩
      simp only [applySym, ↓reduceIte] at hij
      have hpos : 0 < M (σ j) (σ i) := by rw [hM (σ j) (σ i)]; omega
      have hlt : rank (σ j) < rank (σ i) := hrank (σ j) (σ i) hpos
      have : ∀ a b : Fin 4, a < b → revFin4 b < revFin4 a := by decide
      exact this _ _ hlt
  constructor
  · intro h
    have hback := fwd π.symm flip (applySym π flip B) (applySym_skew π flip hs) h
    have heq : applySym π.symm flip (applySym π flip B) = B := by
      ext i j; unfold applySym; cases flip <;> simp
    rwa [heq] at hback
  · exact fwd π flip B hs

private lemma applySym_mutate (π : Equiv.Perm (Fin 4)) (flip : Bool) (B : QuiverMatrix) (k : Fin 4) :
    applySym π flip (mutate B k) = mutate (applySym π flip B) (π.symm k) := by
  ext i j
  unfold applySym mutate
  have heq1 : (π i = k ∨ π j = k) ↔ (i = π.symm k ∨ j = π.symm k) := by
    simp [Equiv.eq_symm_apply]
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
    by_cases h : π i = k ∨ π j = k
    · rw [if_pos h, if_pos (heq1.mp h)]
    · rw [if_neg h, if_neg (mt heq1.mpr h)]
  · simp only [↓reduceIte, Equiv.apply_symm_apply]
    by_cases h : π i = k ∨ π j = k
    · rw [if_pos h, if_pos (heq1.mp h)]
    · rw [if_neg h, if_neg (mt heq1.mpr h)]
      simp only [neg_neg]
      ring

private lemma applySym_runMutations (π : Equiv.Perm (Fin 4)) (flip : Bool)
    (B : QuiverMatrix) (w : List (Fin 4)) :
    applySym π flip (runMutations B w) = runMutations (applySym π flip B) (w.map π.symm) := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    change applySym π flip (runMutations (mutate B k) w) =
      runMutations (mutate (applySym π flip B) (π.symm k)) (w.map π.symm)
    rw [ih (mutate B k), applySym_mutate]

private lemma applySym_comp (σ π : Equiv.Perm (Fin 4)) (f2 f1 : Bool) (B : QuiverMatrix) :
    applySym σ f2 (applySym π f1 B) = applySym (σ.trans π) (f1 ^^ f2) B := by
  ext i j; unfold applySym; cases f1 <;> cases f2 <;> simp

private lemma applySym_inv (π : Equiv.Perm (Fin 4)) (flip : Bool) (B : QuiverMatrix) :
    applySym π.symm flip (applySym π flip B) = B := by
  ext i j; unfold applySym; cases flip <;> simp

private lemma packQ_lt {q : Q6} (h : inBox8 q = true) : packQ q < 2000000000 := by
  unfold inBox8 at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0l, h0u⟩, h1l⟩, h1u⟩, h2l⟩, h2u⟩, h3l⟩, h3u⟩, h4l⟩, h4u⟩, h5l⟩, h5u⟩ := h
  unfold packQ
  simp only [Nat.shiftLeft_eq]
  omega

private lemma unpackKey_packQ {q : Q6} (h : inBox8 q = true) : unpackKey (packQ q) = q := by
  unfold inBox8 at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0l, h0u⟩, h1l⟩, h1u⟩, h2l⟩, h2u⟩, h3l⟩, h3u⟩, h4l⟩, h4u⟩, h5l⟩, h5u⟩ := h
  cases q with | mk u0 u1 u2 u3 u4 u5 =>
  dsimp only at h0l h0u h1l h1u h2l h2u h3l h3u h4l h4u h5l h5u
  unfold unpackKey packQ
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod (n := 5)]
  congr 1 <;> omega

private lemma getU_toQ6 {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 128) (i j : Fin 4) :
    getU (toQ6 B) i.val j.val = (B i j + 128).toNat := by
  have hbd := height_le_iff'.mp hb
  have hdiag : ∀ x : Fin 4, B x x = 0 := fun x => by have := hs x x; omega
  have hneg : ∀ x y : Fin 4, negU (B x y + 128).toNat = (B y x + 128).toNat := fun x y => by
    rw [negU_spec (hbd x y), hs y x]
  fin_cases i <;> fin_cases j <;>
    (dsimp only [Fin.val_mk]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; dsimp only [getU, toQ6])
  · rw [hdiag 0]; rfl
  · rfl
  · rfl
  · rfl
  · exact hneg 0 1
  · rw [hdiag 1]; rfl
  · rfl
  · rfl
  · exact hneg 0 2
  · exact hneg 1 2
  · rw [hdiag 2]; rfl
  · rfl
  · exact hneg 0 3
  · exact hneg 1 3
  · exact hneg 2 3
  · rw [hdiag 3]; rfl

private lemma symKey_eq {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 8)
    (p0 p1 p2 p3 : Fin 4)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (flip : Bool) :
    symKey (toQ6 B) p0.val p1.val p2.val p3.val flip =
      packQ (toQ6 (applySym (mkPerm4 p0 p1 p2 p3 h01 h02 h03 h12 h13 h23) flip B)) := by
  have hbd := height_le_iff'.mp hb
  have h128 : ∀ i j, (B i j).natAbs ≤ 128 := fun i j => (hbd i j).trans (by decide)
  let σ := mkPerm4 p0 p1 p2 p3 h01 h02 h03 h12 h13 h23
  have hp0 : σ 0 = p0 := rfl
  have hp1 : σ 1 = p1 := rfl
  have hp2 : σ 2 = p2 := rfl
  have hp3 : σ 3 = p3 := rfl
  change symKey (toQ6 B) p0.val p1.val p2.val p3.val flip = packQ (toQ6 (applySym σ flip B))
  cases flip
  · unfold symKey applySym
    simp only [Bool.false_eq_true, ↓reduceIte, getU_toQ6 hs (hb.trans (by decide))]
    simp only [toQ6, hp0, hp1, hp2, hp3]
  · unfold symKey applySym
    simp only [↓reduceIte, getU_toQ6 hs (hb.trans (by decide)), negU_spec (h128 _ _)]
    simp only [toQ6, hp0, hp1, hp2, hp3]

private def IsSymKey (B : QuiverMatrix) (k : ℕ) : Prop :=
  ∃ (π : Equiv.Perm (Fin 4)) (flip : Bool), k = packQ (toQ6 (applySym π flip B))

private lemma tryEdge_spec {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 8)
    (H uVal : ℕ) (u v w z : Fin 4)
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (best : ℕ) (hbest : best = 2000000000 ∨ IsSymKey B best) :
    (tryEdge (toQ6 B) H uVal u.val v.val w.val z.val best = 2000000000 ∨
      IsSymKey B (tryEdge (toQ6 B) H uVal u.val v.val w.val z.val best)) ∧
    (absU uVal = H → IsSymKey B (tryEdge (toQ6 B) H uVal u.val v.val w.val z.val best)) ∧
    (IsSymKey B best → IsSymKey B (tryEdge (toQ6 B) H uVal u.val v.val w.val z.val best)) := by
  have mkS : ∀ (a b c d : Fin 4) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
      (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) (fl : Bool),
      IsSymKey B (symKey (toQ6 B) a.val b.val c.val d.val fl) ∧
      symKey (toQ6 B) a.val b.val c.val d.val fl < 2000000000 := by
    intro a b c d h1 h2 h3 h4 h5 h6 fl
    have heq := symKey_eq hs hb a b c d h1 h2 h3 h4 h5 h6 fl
    refine ⟨⟨_, fl, heq⟩, ?_⟩
    rw [heq]
    apply packQ_lt
    rw [inBox8_toQ6_iff (applySym_skew _ _ hs) ((applySym_height _ _ B).symm ▸ hb.trans (by decide))]
    rw [applySym_height]; exact hb
  have minStep : ∀ {x y : ℕ}, (x = 2000000000 ∨ IsSymKey B x) → IsSymKey B y → y < 2000000000 →
      IsSymKey B (min2 x y) := by
    intro x y hx hy hylt
    rw [min2_eq]
    rcases hx with rfl | hx'
    · rw [min_eq_right hylt.le]; exact hy
    · rcases le_total x y with hle | hle
      · rw [min_eq_left hle]; exact hx'
      · rw [min_eq_right hle]; exact hy
  unfold tryEdge
  cases heqH : Nat.beq (absU uVal) H
  · dsimp only
    exact ⟨hbest, fun h => by
      have : Nat.beq (absU uVal) H = true := Nat.beq_eq.mpr h
      rw [this] at heqH; exact Bool.noConfusion heqH, fun hb' => hb'⟩
  · dsimp only
    set f1 := Nat.blt 128 uVal
    have s1 := mkS u v w z huv huw huz hvw hvz hwz f1
    have s2 := mkS u v z w huv huz huw hvz hvw hwz.symm f1
    have s3 := mkS v u w z huv.symm hvw hvz huw huz hwz (!f1)
    have s4 := mkS v u z w huv.symm hvz hvw huz huw hwz.symm (!f1)
    have r1 : IsSymKey B (min2 best (symKey (toQ6 B) u.val v.val w.val z.val f1)) :=
      minStep hbest s1.1 s1.2
    have r2 : IsSymKey B (min2 _ (symKey (toQ6 B) u.val v.val z.val w.val f1)) :=
      minStep (Or.inr r1) s2.1 s2.2
    have r3 : IsSymKey B (min2 _ (symKey (toQ6 B) v.val u.val w.val z.val (!f1))) :=
      minStep (Or.inr r2) s3.1 s3.2
    have r4 : IsSymKey B (min2 _ (symKey (toQ6 B) v.val u.val z.val w.val (!f1))) :=
      minStep (Or.inr r3) s4.1 s4.2
    exact ⟨Or.inr r4, fun _ => r4, fun _ => r4⟩

private lemma fastCanonKey_sym {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 8) :
    IsSymKey B (fastCanonKey (toQ6 B)) := by
  unfold fastCanonKey
  dsimp only
  set H := heightQ (toQ6 B)
  cases hH0 : Nat.beq H 0
  · dsimp only
    have e0 := tryEdge_spec hs hb H (toQ6 B).u0 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2000000000 (Or.inl rfl)
    have e1 := tryEdge_spec hs hb H (toQ6 B).u1 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ e0.1
    have e2 := tryEdge_spec hs hb H (toQ6 B).u2 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ e1.1
    have e3 := tryEdge_spec hs hb H (toQ6 B).u3 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ e2.1
    have e4 := tryEdge_spec hs hb H (toQ6 B).u4 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ e3.1
    have e5 := tryEdge_spec hs hb H (toQ6 B).u5 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ e4.1
    have hmax : absU (toQ6 B).u0 = H ∨ absU (toQ6 B).u1 = H ∨ absU (toQ6 B).u2 = H ∨ absU (toQ6 B).u3 = H ∨ absU (toQ6 B).u4 = H ∨ absU (toQ6 B).u5 = H := by
      have : H = max (max (absU (toQ6 B).u0) (absU (toQ6 B).u1))
          (max (max (absU (toQ6 B).u2) (absU (toQ6 B).u3)) (max (absU (toQ6 B).u4) (absU (toQ6 B).u5))) := by
        simp only [H, heightQ, max2_eq]
      omega
    rcases hmax with h | h | h | h | h | h
    · exact e5.2.2 (e4.2.2 (e3.2.2 (e2.2.2 (e1.2.2 (e0.2.1 h)))))
    · exact e5.2.2 (e4.2.2 (e3.2.2 (e2.2.2 (e1.2.1 h))))
    · exact e5.2.2 (e4.2.2 (e3.2.2 (e2.2.1 h)))
    · exact e5.2.2 (e4.2.2 (e3.2.1 h))
    · exact e5.2.2 (e4.2.1 h)
    · exact e5.2.1 h
  · dsimp only
    refine ⟨1, false, ?_⟩
    have : applySym 1 false B = B := by ext i j; rfl
    rw [this]

-- ============================================================================
-- Section 4: Tree lookup soundness, Dist1 closure, Descent, Main
-- ============================================================================

private lemma loopNat_sound {n : ℕ} {f : ℕ → Bool} (h : loopNat n f = true) {i : ℕ} (hi : i ≤ n) :
    f i = true := by
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact h
  | succ n ih =>
    simp only [loopNat, Bool.and_eq_true] at h
    by_cases heq : i = n + 1
    · subst heq; exact h.1
    · exact ih h.2 (by omega)

private lemma lookup_sound {t sub : QTree} (hok : checkTree t sub = true) {k : ℕ}
    (hpos : 0 < lookup k sub) :
    ∃ kv : ℕ, kv >>> 6 = k ∧ kv &&& 63 = lookup k sub ∧ checkNode t kv = true := by
  induction sub with
  | E => simp [lookup] at hpos
  | L kv =>
    simp only [checkTree] at hok
    simp only [lookup] at hpos ⊢
    cases heq : Nat.beq k (kv >>> 6)
    · rw [heq] at hpos; simp at hpos
    · exact ⟨kv, (Nat.beq_eq.mp heq).symm, rfl, hok⟩
  | N kv l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at hok
    simp only [lookup] at hpos ⊢
    cases heq : Nat.beq k (kv >>> 6)
    · rw [heq] at hpos
      dsimp only at hpos ⊢
      cases hlt : Nat.blt k (kv >>> 6)
      · rw [hlt] at hpos; exact ihr hok.2 hpos
      · rw [hlt] at hpos; exact ihl hok.1.2 hpos
    · exact ⟨kv, (Nat.beq_eq.mp heq).symm, rfl, hok.1.1⟩

private def InS2 (t : QTree) (B : QuiverMatrix) : Prop :=
  ∃ (π : Equiv.Perm (Fin 4)) (flip : Bool),
    0 < lookup (packQ (toQ6 (applySym π flip B))) t

private def Good (t : QTree) (B : QuiverMatrix) : Prop :=
  DistLe1 B ∨ InS2 t B

private lemma good_sym {t : QTree} (π : Equiv.Perm (Fin 4)) (flip : Bool)
    {B : QuiverMatrix} (hs : Skew B) :
    Good t (applySym π flip B) ↔ Good t B := by
  have hDist : ∀ (σ : Equiv.Perm (Fin 4)) (fl : Bool) (M : QuiverMatrix),
      Skew M → DistLe1 M → DistLe1 (applySym σ fl M) := by
    rintro σ fl M hM (ha | ⟨k, hk⟩)
    · exact Or.inl ((applySym_acyclic σ fl hM).mpr ha)
    · refine Or.inr ⟨σ.symm k, ?_⟩
      rw [← applySym_mutate]
      exact (applySym_acyclic σ fl (mutate_skew' hM k)).mpr hk
  have hS2 : ∀ (σ : Equiv.Perm (Fin 4)) (fl : Bool) (M : QuiverMatrix),
      InS2 t M → InS2 t (applySym σ fl M) := by
    rintro σ fl M ⟨τ, fl2, hpos⟩
    refine ⟨τ.trans σ.symm, fl ^^ fl2, ?_⟩
    have : applySym (τ.trans σ.symm) (fl ^^ fl2) (applySym σ fl M) = applySym τ fl2 M := by
      rw [applySym_comp]
      ext i j; unfold applySym
      cases fl <;> cases fl2 <;> simp
    rwa [this]
  constructor
  · rintro (hd | hs2)
    · left
      have := hDist π.symm flip _ (applySym_skew π flip hs) hd
      rwa [applySym_inv] at this
    · right
      have := hS2 π.symm flip _ hs2
      rwa [applySym_inv] at this
  · rintro (hd | hs2)
    · exact Or.inl (hDist π flip B hs hd)
    · exact Or.inr (hS2 π flip B hs2)

private lemma inS2OrLe1Fast_sound {t : QTree} {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 8)
    (h : inS2OrLe1Fast t (toQ6 B) = true) : Good t B := by
  unfold inS2OrLe1Fast at h
  cases hd : isDistLe1Q (toQ6 B)
  · rw [hd] at h
    dsimp only at h
    have hpos : 0 < lookup (fastCanonKey (toQ6 B)) t := Nat.blt_eq.mp h
    obtain ⟨π, flip, heq⟩ := fastCanonKey_sym hs hb
    rw [heq] at hpos
    exact Or.inr ⟨π, flip, hpos⟩
  · exact Or.inl (isDistLe1Q_sound hs hb hd)

private lemma inS2OrLe1_sound {t : QTree} {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 8)
    (h : inS2OrLe1 t (toQ6 B) = true) : Good t B := by
  unfold inS2OrLe1 at h
  have hbox : inBox8 (toQ6 B) = true := (inBox8_toQ6_iff hs (hb.trans (by decide))).mpr hb
  rw [hbox] at h
  exact inS2OrLe1Fast_sound hs hb h

private lemma checkAcycK0A_of_all {t : QTree} (h : checkAcycK0All t = true)
    {a : ℕ} (h2 : 2 ≤ a) (h8 : a ≤ 8) : checkAcycK0A t a = true := by
  unfold checkAcycK0All at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨k2, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := h
  have hc : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
  · exact k8

private lemma dist1_closed_k0_a1 {X : QuiverMatrix} (hXs : Skew X)
    {b c d e f : ℕ}
    (hX01 : X 0 1 = -1) (hX02 : X 0 2 = (b : ℤ) + (d : ℤ))
    (hX03 : X 0 3 = (c : ℤ) + (e : ℤ))
    (hX12 : X 1 2 = -(d : ℤ)) (hX13 : X 1 3 = -(e : ℤ)) (hX23 : X 2 3 = (f : ℤ)) :
    Acyclic (mutate (mutate X 0) 1) := by
  set Y := mutate X 0
  have hYs : Skew Y := mutate_skew' hXs 0
  have hY01 : Y 0 1 = 1 := by simp [Y, mutate, hX01]
  have hY02 : Y 0 2 = -((b : ℤ) + (d : ℤ)) := by simp [Y, mutate, hX02]
  have hY03 : Y 0 3 = -((c : ℤ) + (e : ℤ)) := by simp [Y, mutate, hX03]
  have hY12 : Y 1 2 = (b : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX12, hX02]
    have h10 : X 1 0 = 1 := by rw [hXs 1 0, hX01]; ring
    rw [h10, max_eq_left (by norm_num : (0 : ℤ) ≤ 1),
      max_eq_left (by omega : (0 : ℤ) ≤ (b : ℤ) + (d : ℤ)),
      max_eq_right (by norm_num : (-1 : ℤ) ≤ 0), zero_mul, sub_zero]; ring
  have hY13 : Y 1 3 = (c : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX13, hX03]
    have h10 : X 1 0 = 1 := by rw [hXs 1 0, hX01]; ring
    rw [h10, max_eq_left (by norm_num : (0 : ℤ) ≤ 1),
      max_eq_left (by omega : (0 : ℤ) ≤ (c : ℤ) + (e : ℤ)),
      max_eq_right (by norm_num : (-1 : ℤ) ≤ 0), zero_mul, sub_zero]; ring
  have hY23 : Y 2 3 = (f : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX23, hX03]
    have h20 : X 2 0 = -((b : ℤ) + (d : ℤ)) := by rw [hXs 2 0, hX02]
    rw [h20, max_eq_right (by omega : -((b : ℤ) + (d : ℤ)) ≤ 0), zero_mul, add_zero,
      max_eq_right (by omega : -((c : ℤ) + (e : ℤ)) ≤ 0), mul_zero, sub_zero]
  refine acyclic_of_order (mutate_skew' hYs 1) 2 3 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hY23, hY13]
    have h21 : Y 2 1 = -(b : ℤ) := by rw [hYs 2 1, hY12]
    rw [h21, max_eq_right (by omega : -(b : ℤ) ≤ 0), zero_mul, add_zero,
      max_eq_right (by omega : -(c : ℤ) ≤ 0), mul_zero, sub_zero]; omega
  · simp only [mutate, Fin.isValue, or_true, ↓reduceIte]
    rw [hYs 2 1, hY12]; omega
  · simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte]
    have h20 : Y 2 0 = (b : ℤ) + (d : ℤ) := by rw [hYs 2 0, hY02]; ring
    have h21 : Y 2 1 = -(b : ℤ) := by rw [hYs 2 1, hY12]
    have h10 : Y 1 0 = -1 := by rw [hYs 1 0, hY01]
    rw [h20, h21, h10, max_eq_right (by omega : -(b : ℤ) ≤ 0), zero_mul, add_zero]
    simp only [neg_neg]
    rw [max_eq_left (by omega : (0 : ℤ) ≤ b), max_eq_left (by omega : (0 : ℤ) ≤ 1)]; omega
  · simp only [mutate, Fin.isValue, or_true, ↓reduceIte]
    rw [hYs 3 1, hY13]; omega
  · simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte]
    have h30 : Y 3 0 = (c : ℤ) + (e : ℤ) := by rw [hYs 3 0, hY03]; ring
    have h31 : Y 3 1 = -(c : ℤ) := by rw [hYs 3 1, hY13]
    have h10 : Y 1 0 = -1 := by rw [hYs 1 0, hY01]
    rw [h30, h31, h10, max_eq_right (by omega : -(c : ℤ) ≤ 0), zero_mul, add_zero]
    simp only [neg_neg]
    rw [max_eq_left (by omega : (0 : ℤ) ≤ c), max_eq_left (by omega : (0 : ℤ) ≤ 1)]; omega
  · simp only [mutate, Fin.isValue, true_or, ↓reduceIte]
    rw [hYs 1 0, hY01]; norm_num

private lemma dist1_closed_k0 {t : QTree}
    (hK0 : checkAcycK0All t = true)
    {X : QuiverMatrix} (hXs : Skew X)
    {a b c d e f : ℕ} (ha8 : a ≤ 8) (hd8 : d ≤ 8) (he8 : e ≤ 8) (hf8 : f ≤ 8)
    (ha_nz : a ≠ 0) (hde_nz : ¬ (d = 0 ∧ e = 0))
    (hbd_le8 : b + a * d ≤ 8) (hce_le8 : c + a * e ≤ 8)
    (hX01 : X 0 1 = -(a : ℤ)) (hX02 : X 0 2 = (b : ℤ) + (a : ℤ) * (d : ℤ))
    (hX03 : X 0 3 = (c : ℤ) + (a : ℤ) * (e : ℤ))
    (hX12 : X 1 2 = -(d : ℤ)) (hX13 : X 1 3 = -(e : ℤ)) (hX23 : X 2 3 = (f : ℤ))
    (hYh : height (mutate X 0) ≤ 8) :
    Good t (mutate X 0) := by
  by_cases ha1 : a = 1
  · subst ha1
    refine Or.inl (Or.inr ⟨1, dist1_closed_k0_a1 hXs (by simpa using hX01) (by simpa using hX02)
      (by simpa using hX03) hX12 hX13 hX23⟩)
  set Y := mutate X 0
  have hYs : Skew Y := mutate_skew' hXs 0
  have hYbd := height_le_iff'.mp hYh
  have hY01 : Y 0 1 = (a : ℤ) := by simp [Y, mutate, hX01]
  have hY02 : Y 0 2 = -((b : ℤ) + (a : ℤ) * (d : ℤ)) := by simp [Y, mutate, hX02]
  have hY03 : Y 0 3 = -((c : ℤ) + (a : ℤ) * (e : ℤ)) := by simp [Y, mutate, hX03]
  have hY12 : Y 1 2 = -(d : ℤ) + (a : ℤ) * ((b : ℤ) + (a : ℤ) * (d : ℤ)) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX12, hX02]
    have h10 : X 1 0 = (a : ℤ) := by rw [hXs 1 0, hX01]; ring
    rw [h10, max_eq_left (by omega : (0 : ℤ) ≤ a),
      max_eq_left (by positivity : (0 : ℤ) ≤ (b : ℤ) + (a : ℤ) * (d : ℤ)),
      max_eq_right (by omega : -(a : ℤ) ≤ 0), zero_mul, sub_zero]
  have hY13 : Y 1 3 = -(e : ℤ) + (a : ℤ) * ((c : ℤ) + (a : ℤ) * (e : ℤ)) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX13, hX03]
    have h10 : X 1 0 = (a : ℤ) := by rw [hXs 1 0, hX01]; ring
    rw [h10, max_eq_left (by omega : (0 : ℤ) ≤ a),
      max_eq_left (by positivity : (0 : ℤ) ≤ (c : ℤ) + (a : ℤ) * (e : ℤ)),
      max_eq_right (by omega : -(a : ℤ) ≤ 0), zero_mul, sub_zero]
  have hY23 : Y 2 3 = (f : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX23, hX03]
    have h20 : X 2 0 = -((b : ℤ) + (a : ℤ) * (d : ℤ)) := by rw [hXs 2 0, hX02]
    rw [h20, max_eq_right (neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (b : ℤ) + (a : ℤ) * (d : ℤ))), zero_mul, add_zero,
      max_eq_right (neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (c : ℤ) + (a : ℤ) * (e : ℤ))), mul_zero, sub_zero]
  have hK0a : checkAcycK0A t a = true := checkAcycK0A_of_all hK0 (by omega) ha8
  have h1 := loopNat_sound hK0a hd8
  have had8 : a * d ≤ 8 := by omega
  rw [Nat.ble_eq.mpr had8] at h1
  have h2 := loopNat_sound h1 (show b ≤ 8 - a * d by omega)
  set p1 := a * (b + a * d)
  have hp1 : (p1 : ℤ) = (a : ℤ) * ((b : ℤ) + (a : ℤ) * (d : ℤ)) := by push_cast [p1]; ring
  have habd : p1 ≤ d + 8 := by
    have := hYbd 1 2; rw [hY12, ← hp1] at this; omega
  rw [Nat.ble_eq.mpr habd] at h2
  have h3 := loopNat_sound h2 he8
  have hde_f : (Nat.beq d 0 && Nat.beq e 0) = false := by
    cases hd0' : Nat.beq d 0
    · rfl
    · cases he0' : Nat.beq e 0
      · rfl
      · exfalso; exact hde_nz ⟨Nat.beq_eq.mp hd0', Nat.beq_eq.mp he0'⟩
  rw [hde_f] at h3
  have hae8 : a * e ≤ 8 := by omega
  rw [Nat.ble_eq.mpr hae8] at h3
  have h4 := loopNat_sound h3 (show c ≤ 8 - a * e by omega)
  set p2 := a * (c + a * e)
  have hp2 : (p2 : ℤ) = (a : ℤ) * ((c : ℤ) + (a : ℤ) * (e : ℤ)) := by push_cast [p2]; ring
  have hace : p2 ≤ e + 8 := by
    have := hYbd 1 3; rw [hY13, ← hp2] at this; omega
  rw [Nat.ble_eq.mpr hace] at h4
  have h5 := loopNat_sound h4 hf8
  set bd := b + a * d
  set ce := c + a * e
  have hbd_c : (bd : ℤ) = (b : ℤ) + (a : ℤ) * (d : ℤ) := by push_cast [bd]; ring
  have hce_c : (ce : ℤ) = (c : ℤ) + (a : ℤ) * (e : ℤ) := by push_cast [ce]; ring
  have hQ : toQ6 Y = ⟨128 + a, 128 - bd, 128 - ce, 128 + p1 - d, 128 + p2 - e, 128 + f⟩ := by
    unfold toQ6
    rw [hY01, hY02, hY03, hY12, hY13, hY23, ← hp1, ← hp2, ← hbd_c, ← hce_c]
    congr 1 <;> omega
  rw [← hQ] at h5
  exact inS2OrLe1Fast_sound hYs hYh h5

private lemma dist1_closed_k2 {t : QTree}
    (hK2 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK2A t a = true)
    {X : QuiverMatrix} (hXs : Skew X)
    {a b c d e f : ℕ} (ha8 : a ≤ 8) (hd8 : d ≤ 8) (he8 : e ≤ 8) (hf8 : f ≤ 8)
    (ha_nz : a ≠ 0) (hde_nz : ¬ (d = 0 ∧ e = 0))
    (hbd_le8 : b + a * d ≤ 8) (hce_le8 : c + a * e ≤ 8)
    (hX01 : X 0 1 = -(a : ℤ)) (hX02 : X 0 2 = (b : ℤ) + (a : ℤ) * (d : ℤ))
    (hX03 : X 0 3 = (c : ℤ) + (a : ℤ) * (e : ℤ))
    (hX12 : X 1 2 = -(d : ℤ)) (hX13 : X 1 3 = -(e : ℤ)) (hX23 : X 2 3 = (f : ℤ))
    (hYh : height (mutate X 2) ≤ 8) :
    Good t (mutate X 2) := by
  set Y := mutate X 2
  have hYs : Skew Y := mutate_skew' hXs 2
  have hYbd := height_le_iff'.mp hYh
  have hY01 : Y 0 1 = -(a : ℤ) + ((b : ℤ) + (a : ℤ) * (d : ℤ)) * (d : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX01, hX02]
    have h21 : X 2 1 = (d : ℤ) := by rw [hXs 2 1, hX12]; ring
    rw [h21, max_eq_left (by positivity : (0 : ℤ) ≤ (b : ℤ) + (a : ℤ) * (d : ℤ)),
      max_eq_left (by omega : (0 : ℤ) ≤ d),
      max_eq_right (neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (b : ℤ) + (a : ℤ) * (d : ℤ))), zero_mul, sub_zero]
  have hY02 : Y 0 2 = -((b : ℤ) + (a : ℤ) * (d : ℤ)) := by simp [Y, mutate, hX02]
  have hY03 : Y 0 3 = (c : ℤ) + (a : ℤ) * (e : ℤ) + ((b : ℤ) + (a : ℤ) * (d : ℤ)) * (f : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX03, hX02, hX23]
    rw [max_eq_left (by positivity : (0 : ℤ) ≤ (b : ℤ) + (a : ℤ) * (d : ℤ)),
      max_eq_left (by omega : (0 : ℤ) ≤ f),
      max_eq_right (neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (b : ℤ) + (a : ℤ) * (d : ℤ))), zero_mul, sub_zero]
  have hY12 : Y 1 2 = (d : ℤ) := by simp [Y, mutate, hX12]
  have hY13 : Y 1 3 = -(e : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX13, hX12, hX23]
    rw [max_eq_right (by omega : -(d : ℤ) ≤ 0), zero_mul, add_zero,
      max_eq_right (by omega : -(f : ℤ) ≤ 0), mul_zero, sub_zero]
  have hY23 : Y 2 3 = -(f : ℤ) := by simp [Y, mutate, hX23]
  have h1 := loopNat_sound (hK2 a (by omega) ha8) hd8
  unfold checkAcycK2AD at h1
  rw [Nat.ble_eq.mpr (show a * d ≤ 8 by omega)] at h1
  have h2 := loopNat_sound h1 (show b ≤ 8 - a * d by omega)
  set bd := b + a * d
  set bdd := bd * d
  have hbd_c : (bd : ℤ) = (b : ℤ) + (a : ℤ) * (d : ℤ) := by push_cast [bd]; ring
  have hbdd_c : (bdd : ℤ) = ((b : ℤ) + (a : ℤ) * (d : ℤ)) * (d : ℤ) := by push_cast [bdd, bd]; ring
  have hbdd : bdd ≤ a + 8 := by
    have := hYbd 0 1; rw [hY01, ← hbdd_c] at this; omega
  dsimp only at h2
  rw [Nat.ble_eq.mpr hbdd] at h2
  have h3 := loopNat_sound h2 he8
  have hde_f : (Nat.beq d 0 && Nat.beq e 0) = false := by
    cases hd0' : Nat.beq d 0
    · rfl
    · cases he0' : Nat.beq e 0
      · rfl
      · exfalso; exact hde_nz ⟨Nat.beq_eq.mp hd0', Nat.beq_eq.mp he0'⟩
  rw [hde_f, Nat.ble_eq.mpr (show a * e ≤ 8 by omega)] at h3
  have h4 := loopNat_sound h3 (show c ≤ 8 - a * e by omega)
  set ce := c + a * e
  set bdf := bd * f
  have hce_c : (ce : ℤ) = (c : ℤ) + (a : ℤ) * (e : ℤ) := by push_cast [ce]; ring
  have hbdf_c : (bdf : ℤ) = ((b : ℤ) + (a : ℤ) * (d : ℤ)) * (f : ℤ) := by push_cast [bdf, bd]; ring
  have hcef : ce + bdf ≤ 8 := by
    have := hYbd 0 3; rw [hY03, ← hce_c, ← hbdf_c] at this; omega
  have hf_le : f ≤ match Nat.beq bd 0 with | true => 8 | false => (8 - ce) / bd := by
    cases hbd0 : Nat.beq bd 0
    · dsimp only
      have hpos : 0 < bd := by
        have : bd ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at hbd0; exact Bool.noConfusion hbd0
        omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; change bdf ≤ 8 - ce; omega)
    · exact hf8
  have h5 := loopNat_sound h4 hf_le
  have hQ : toQ6 Y = ⟨128 + bdd - a, 128 - bd, 128 + ce + bdf, 128 + d, 128 - e, 128 - f⟩ := by
    unfold toQ6; rw [hY01, hY02, hY03, hY12, hY13, hY23, ← hbdd_c, ← hbdf_c, ← hbd_c, ← hce_c]
    congr 1 <;> omega
  rw [← hQ] at h5
  exact inS2OrLe1Fast_sound hYs hYh h5

private lemma dist1_closed_k3 {t : QTree}
    (hK3 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK3A t a = true)
    {X : QuiverMatrix} (hXs : Skew X)
    {a b c d e f : ℕ} (ha8 : a ≤ 8) (hd8 : d ≤ 8) (he8 : e ≤ 8) (hf8 : f ≤ 8)
    (ha_nz : a ≠ 0) (hde_nz : ¬ (d = 0 ∧ e = 0))
    (hbd_le8 : b + a * d ≤ 8) (hce_le8 : c + a * e ≤ 8)
    (hX01 : X 0 1 = -(a : ℤ)) (hX02 : X 0 2 = (b : ℤ) + (a : ℤ) * (d : ℤ))
    (hX03 : X 0 3 = (c : ℤ) + (a : ℤ) * (e : ℤ))
    (hX12 : X 1 2 = -(d : ℤ)) (hX13 : X 1 3 = -(e : ℤ)) (hX23 : X 2 3 = (f : ℤ))
    (hYh : height (mutate X 3) ≤ 8) :
    Good t (mutate X 3) := by
  set Y := mutate X 3
  have hYs : Skew Y := mutate_skew' hXs 3
  have hYbd := height_le_iff'.mp hYh
  have hY01 : Y 0 1 = -(a : ℤ) + ((c : ℤ) + (a : ℤ) * (e : ℤ)) * (e : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX01, hX03]
    have h31 : X 3 1 = (e : ℤ) := by rw [hXs 3 1, hX13]; ring
    rw [h31, max_eq_left (by positivity : (0 : ℤ) ≤ (c : ℤ) + (a : ℤ) * (e : ℤ)),
      max_eq_left (by omega : (0 : ℤ) ≤ e),
      max_eq_right (neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (c : ℤ) + (a : ℤ) * (e : ℤ))), zero_mul, sub_zero]
  have hY02 : Y 0 2 = (b : ℤ) + (a : ℤ) * (d : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX02, hX03]
    have h32 : X 3 2 = -(f : ℤ) := by rw [hXs 3 2, hX23]
    rw [h32, max_eq_right (by omega : -(f : ℤ) ≤ 0), mul_zero, add_zero,
      max_eq_right (neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (c : ℤ) + (a : ℤ) * (e : ℤ))), zero_mul, sub_zero]
  have hY03 : Y 0 3 = -((c : ℤ) + (a : ℤ) * (e : ℤ)) := by simp [Y, mutate, hX03]
  have hY12 : Y 1 2 = -(d : ℤ) - (e : ℤ) * (f : ℤ) := by
    simp only [Y, mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, hX12, hX13]
    have h32 : X 3 2 = -(f : ℤ) := by rw [hXs 3 2, hX23]
    rw [h32, max_eq_right (by omega : -(e : ℤ) ≤ 0), zero_mul, add_zero]
    simp only [neg_neg]
    rw [max_eq_left (by omega : (0 : ℤ) ≤ e), max_eq_left (by omega : (0 : ℤ) ≤ f)]
  have hY13 : Y 1 3 = (e : ℤ) := by simp [Y, mutate, hX13]
  have hY23 : Y 2 3 = -(f : ℤ) := by simp [Y, mutate, hX23]
  have h1 := loopNat_sound (hK3 a (by omega) ha8) he8
  unfold checkAcycK3AE at h1
  rw [Nat.ble_eq.mpr (show a * e ≤ 8 by omega)] at h1
  have h2 := loopNat_sound h1 (show c ≤ 8 - a * e by omega)
  set ce := c + a * e
  set cee := ce * e
  have hce_c : (ce : ℤ) = (c : ℤ) + (a : ℤ) * (e : ℤ) := by push_cast [ce]; ring
  have hcee_c : (cee : ℤ) = ((c : ℤ) + (a : ℤ) * (e : ℤ)) * (e : ℤ) := by push_cast [cee, ce]; ring
  have hcee : cee ≤ a + 8 := by
    have := hYbd 0 1; rw [hY01, ← hcee_c] at this; omega
  dsimp only at h2
  rw [Nat.ble_eq.mpr hcee] at h2
  have h3 := loopNat_sound h2 hd8
  have hde_f : (Nat.beq d 0 && Nat.beq e 0) = false := by
    cases hd0' : Nat.beq d 0
    · rfl
    · cases he0' : Nat.beq e 0
      · rfl
      · exfalso; exact hde_nz ⟨Nat.beq_eq.mp hd0', Nat.beq_eq.mp he0'⟩
  rw [hde_f, Nat.ble_eq.mpr (show a * d ≤ 8 by omega)] at h3
  have h4 := loopNat_sound h3 (show b ≤ 8 - a * d by omega)
  set ef := e * f
  set ad := a * d
  have hef_c : (ef : ℤ) = (e : ℤ) * (f : ℤ) := by push_cast [ef]; ring
  have had_c : (ad : ℤ) = (a : ℤ) * (d : ℤ) := by push_cast [ad]; ring
  have hdef : d + ef ≤ 8 := by
    have := hYbd 1 2; rw [hY12, ← hef_c] at this; omega
  have hf_le : f ≤ match Nat.beq e 0 with | true => 8 | false => (8 - d) / e := by
    cases he0' : Nat.beq e 0
    · dsimp only
      have hpos : 0 < e := by
        have : e ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at he0'; exact Bool.noConfusion he0'
        omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; change ef ≤ 8 - d; omega)
    · exact hf8
  have h5 := loopNat_sound h4 hf_le
  have hQ : toQ6 Y = ⟨128 + cee - a, 128 + b + ad, 128 - ce, 128 - d - ef, 128 + e, 128 - f⟩ := by
    unfold toQ6; rw [hY01, hY02, hY03, hY12, hY13, hY23, ← hcee_c, ← had_c, ← hce_c, ← hef_c]
    congr 1 <;> omega
  rw [← hQ] at h5
  exact inS2OrLe1Fast_sound hYs hYh h5

private lemma dist1_closed {t : QTree}
    (hK0 : checkAcycK0All t = true)
    (hK2 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK2A t a = true)
    (hK3 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK3A t a = true)
    {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 8)
    {j k : Fin 4} (hj : Acyclic (mutate B j)) (hk : height (mutate B k) ≤ 8) :
    Good t (mutate B k) := by
  set A := mutate B j
  have hAs : Skew A := mutate_skew' hs j
  have hAh : height A ≤ 8 := (acyclic_mutate_height_le hAs hj j).trans (by
    change height (mutate (mutate B j) j) ≤ 8; rw [mutate_invol']; exact hb)
  obtain ⟨rank, hrank⟩ := hj
  let π₁ := rank.symm
  let A₁ := applySym π₁ false A
  have hA₁s : Skew A₁ := applySym_skew π₁ false hAs
  have hA₁nonneg : ∀ x y : Fin 4, x < y → 0 ≤ A₁ x y := by
    intro x y hxy
    by_contra hneg
    have hpos : 0 < A (rank.symm y) (rank.symm x) := by
      have : A₁ x y = A (rank.symm x) (rank.symm y) := rfl
      rw [hAs (rank.symm y) (rank.symm x)]; omega
    have := hrank (rank.symm y) (rank.symm x) hpos
    simp only [Equiv.apply_symm_apply] at this
    exact lt_asymm hxy this
  have hB_eq : mutate A j = B := mutate_invol' B j
  have hX₁ : applySym π₁ false B = mutate A₁ (rank j) := by
    rw [← hB_eq, applySym_mutate]; rfl
  have finish_acyc : Acyclic B → Good t (mutate B k) := fun hB =>
    Or.inl (Or.inr ⟨k, by rw [mutate_invol']; exact hB⟩)
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have norm1 : (Acyclic B) ∨ ∃ (π : Equiv.Perm (Fin 4)) (flip : Bool),
      let A' := applySym π flip A
      (∀ x y : Fin 4, x < y → 0 ≤ A' x y) ∧ applySym π flip B = mutate A' 1 := by
    rcases hfin4 (rank j) with h | h | h | h
    · left
      rw [← applySym_acyclic π₁ false hs, hX₁, h]
      refine acyclic_of_order (mutate_skew' hA₁s 0) 1 2 3 0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, or_true, ↓reduceIte]
        have := hA₁nonneg 0 1 (by decide); have := hA₁nonneg 0 2 (by decide)
        have := hA₁nonneg 0 3 (by decide); have := hA₁nonneg 1 2 (by decide)
        have := hA₁nonneg 1 3 (by decide); have := hA₁nonneg 2 3 (by decide)
        have := hA₁s 1 0; have := hA₁s 2 0; have := hA₁s 3 0
        try (rw [max_eq_right (by omega : A₁ _ 0 ≤ 0), zero_mul, add_zero,
          max_eq_right (by omega : -A₁ 0 _ ≤ 0), mul_zero, sub_zero])
        omega
    · right
      exact ⟨π₁, false, hA₁nonneg, by rw [hX₁, h]⟩
    · right
      refine ⟨revFin4.trans π₁, true, ?_, ?_⟩
      · intro x y hxy
        have hlt : revFin4 y < revFin4 x := by
          have : ∀ a b : Fin 4, a < b → revFin4 b < revFin4 a := by decide
          exact this x y hxy
        have := hA₁nonneg (revFin4 y) (revFin4 x) hlt
        change 0 ≤ -(A (π₁ (revFin4 x)) (π₁ (revFin4 y)))
        have : A₁ (revFin4 y) (revFin4 x) = A (π₁ (revFin4 y)) (π₁ (revFin4 x)) := rfl
        rw [hAs (π₁ (revFin4 x)) (π₁ (revFin4 y))]; omega
      · change applySym (revFin4.trans π₁) (false ^^ true) B = mutate (applySym (revFin4.trans π₁) (false ^^ true) A) 1
        rw [← applySym_comp revFin4 π₁ true false B]
        rw [hX₁, h, applySym_mutate]
        have hrev2 : revFin4.symm 2 = 1 := by decide
        rw [hrev2, applySym_comp]
    · left
      rw [← applySym_acyclic π₁ false hs, hX₁, h]
      refine acyclic_of_order (mutate_skew' hA₁s 3) 3 0 1 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, true_or, ↓reduceIte]
        have := hA₁nonneg 0 1 (by decide); have := hA₁nonneg 0 2 (by decide)
        have := hA₁nonneg 0 3 (by decide); have := hA₁nonneg 1 2 (by decide)
        have := hA₁nonneg 1 3 (by decide); have := hA₁nonneg 2 3 (by decide)
        have := hA₁s 3 0; have := hA₁s 3 1; have := hA₁s 3 2
        try (rw [max_eq_right (by omega : A₁ 3 _ ≤ 0), mul_zero, add_zero,
          max_eq_right (by omega : -A₁ _ 3 ≤ 0), zero_mul, sub_zero])
        omega
  rcases norm1 with hB | ⟨π, flip, hnn, hXeq⟩
  · exact finish_acyc hB
  set A' := applySym π flip A
  set X := applySym π flip B
  have hA's : Skew A' := applySym_skew π flip hAs
  have hA'h : height A' ≤ 8 := by rw [applySym_height]; exact hAh
  have hXs : Skew X := applySym_skew π flip hs
  have hXh : height X ≤ 8 := by rw [applySym_height]; exact hb
  have hA'bd := height_le_iff'.mp hA'h
  have hXbd := height_le_iff'.mp hXh
  set a := (A' 0 1).toNat
  set b := (A' 0 2).toNat
  set c := (A' 0 3).toNat
  set d := (A' 1 2).toNat
  set e := (A' 1 3).toNat
  set f := (A' 2 3).toNat
  have ha0 : (a : ℤ) = A' 0 1 := Int.toNat_of_nonneg (hnn 0 1 (by decide))
  have hb0 : (b : ℤ) = A' 0 2 := Int.toNat_of_nonneg (hnn 0 2 (by decide))
  have hc0 : (c : ℤ) = A' 0 3 := Int.toNat_of_nonneg (hnn 0 3 (by decide))
  have hd0 : (d : ℤ) = A' 1 2 := Int.toNat_of_nonneg (hnn 1 2 (by decide))
  have he0 : (e : ℤ) = A' 1 3 := Int.toNat_of_nonneg (hnn 1 3 (by decide))
  have hf0 : (f : ℤ) = A' 2 3 := Int.toNat_of_nonneg (hnn 2 3 (by decide))
  have ha8 : a ≤ 8 := by have := hA'bd 0 1; omega
  have hd8 : d ≤ 8 := by have := hA'bd 1 2; omega
  have he8 : e ≤ 8 := by have := hA'bd 1 3; omega
  have hf8 : f ≤ 8 := by have := hA'bd 2 3; omega
  have hX01 : X 0 1 = -(a : ℤ) := by rw [hXeq]; simp [mutate, ha0]
  have hX02 : X 0 2 = (b : ℤ) + (a : ℤ) * (d : ℤ) := by
    rw [hXeq]; simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, ← ha0, ← hb0, ← hd0]
    rw [max_eq_left (by omega : (0 : ℤ) ≤ a), max_eq_left (by omega : (0 : ℤ) ≤ d),
      max_eq_right (by omega : -(a : ℤ) ≤ 0), zero_mul, sub_zero]
  have hX03 : X 0 3 = (c : ℤ) + (a : ℤ) * (e : ℤ) := by
    rw [hXeq]; simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, ← ha0, ← hc0, ← he0]
    rw [max_eq_left (by omega : (0 : ℤ) ≤ a), max_eq_left (by omega : (0 : ℤ) ≤ e),
      max_eq_right (by omega : -(a : ℤ) ≤ 0), zero_mul, sub_zero]
  have hX12 : X 1 2 = -(d : ℤ) := by rw [hXeq]; simp [mutate, hd0]
  have hX13 : X 1 3 = -(e : ℤ) := by rw [hXeq]; simp [mutate, he0]
  have hX23 : X 2 3 = (f : ℤ) := by
    rw [hXeq]; simp only [mutate, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, ← hf0]
    have h21 : A' 2 1 = -(d : ℤ) := by rw [hA's 2 1, hd0]
    rw [h21, ← he0, max_eq_right (by omega : -(d : ℤ) ≤ 0), zero_mul, add_zero,
      max_eq_right (by omega : -(e : ℤ) ≤ 0), mul_zero, sub_zero]
  have hbd_le8 : b + a * d ≤ 8 := by
    have h1 := hXbd 0 2
    have hc : ((b + a * d : ℕ) : ℤ) = (b : ℤ) + (a : ℤ) * (d : ℤ) := by push_cast; ring
    rw [hX02, ← hc] at h1; omega
  have hce_le8 : c + a * e ≤ 8 := by
    have h1 := hXbd 0 3
    have hc : ((c + a * e : ℕ) : ℤ) = (c : ℤ) + (a : ℤ) * (e : ℤ) := by push_cast; ring
    rw [hX03, ← hc] at h1; omega
  by_cases ha_zero : a = 0
  · apply finish_acyc
    rw [← applySym_acyclic π flip hs]
    change Acyclic X
    exact acyclic_of_order hXs 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hX02]; positivity) (by rw [hX03]; positivity) (by rw [hX01, ha_zero]; norm_num)
      (by rw [hX23]; positivity) (by rw [hXs 2 1, hX12]; omega) (by rw [hXs 3 1, hX13]; omega)
  by_cases hde_zero : d = 0 ∧ e = 0
  · apply finish_acyc
    rw [← applySym_acyclic π flip hs]
    change Acyclic X
    exact acyclic_of_order hXs 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hXs 1 0, hX01]; omega) (by rw [hX12, hde_zero.1]; norm_num) (by rw [hX13, hde_zero.2]; norm_num)
      (by rw [hX02]; positivity) (by rw [hX03]; positivity) (by rw [hX23]; positivity)
  rw [← good_sym π flip (mutate_skew' hs k), applySym_mutate]
  set k' := π.symm k
  have hYh : height (mutate X k') ≤ 8 := by
    have : mutate X k' = applySym π flip (mutate B k) := (applySym_mutate π flip B k).symm
    rw [this, applySym_height]; exact hk
  rcases hfin4 k' with hk' | hk' | hk' | hk'
  · rw [hk'] at hYh ⊢
    exact dist1_closed_k0 hK0 hXs ha8 hd8 he8 hf8 ha_zero hde_zero hbd_le8 hce_le8
      hX01 hX02 hX03 hX12 hX13 hX23 hYh
  · rw [hk']
    have hYeq : mutate X 1 = A' := by rw [hXeq, mutate_invol']
    exact Or.inl (Or.inl (hYeq ▸ (applySym_acyclic π flip hAs).mpr ⟨rank, hrank⟩))
  · rw [hk'] at hYh ⊢
    exact dist1_closed_k2 hK2 hXs ha8 hd8 he8 hf8 ha_zero hde_zero hbd_le8 hce_le8
      hX01 hX02 hX03 hX12 hX13 hX23 hYh
  · rw [hk'] at hYh ⊢
    exact dist1_closed_k3 hK3 hXs ha8 hd8 he8 hf8 ha_zero hde_zero hbd_le8 hce_le8
      hX01 hX02 hX03 hX12 hX13 hX23 hYh

private lemma good_closed {t : QTree}
    (hTreeOk : checkTree t t = true)
    (hK0 : checkAcycK0All t = true)
    (hK2 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK2A t a = true)
    (hK3 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK3A t a = true)
    {B : QuiverMatrix} (hs : Skew B) (hb : height B ≤ 8) (hg : Good t B)
    (k : Fin 4) (hk : height (mutate B k) ≤ 8) : Good t (mutate B k) := by
  rcases hg with (ha | ⟨j, hj⟩) | ⟨π, flip, hpos⟩
  · exact Or.inl (Or.inr ⟨k, by rw [mutate_invol']; exact ha⟩)
  · exact dist1_closed hK0 hK2 hK3 hs hb hj hk
  · set X := applySym π flip B
    have hXs : Skew X := applySym_skew π flip hs
    have hXh : height X ≤ 8 := by rw [applySym_height]; exact hb
    obtain ⟨kv, hkey, hval, hnode⟩ := lookup_sound hTreeOk hpos
    unfold checkNode at hnode
    simp only [Bool.and_eq_true] at hnode
    have hboxX : inBox8 (toQ6 X) = true := (inBox8_toQ6_iff hXs (hXh.trans (by decide))).mpr hXh
    have hunp : unpackKey (kv >>> 6) = toQ6 X := by rw [hkey, unpackKey_packQ hboxX]
    rw [hunp] at hnode
    obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, ⟨_, _⟩⟩ := hnode
    rw [← good_sym π flip (mutate_skew' hs k), applySym_mutate]
    set k' := π.symm k
    have hYk'h : height (mutate X k') ≤ 8 := by
      rw [← applySym_mutate, applySym_height]; exact hk
    have hchk : inS2OrLe1 t (mutQ (toQ6 X) k'.val) = true := by
      rcases fin4_cases k' with hk' | hk' | hk' | hk'
      · rw [hk']; exact hc0
      · rw [hk']; exact hc1
      · rw [hk']; exact hc2
      · rw [hk']; exact hc3
    rw [mutQ_toQ6 hXs hXh k'] at hchk
    exact inS2OrLe1_sound (mutate_skew' hXs k') hYk'h hchk

private lemma good_of_path {t : QTree}
    (hTreeOk : checkTree t t = true)
    (hK0 : checkAcycK0All t = true)
    (hK2 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK2A t a = true)
    (hK3 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK3A t a = true)
    {B : QuiverMatrix} (hs : Skew B) (u : List (Fin 4))
    (ha : Acyclic (runMutations B u))
    (hb : ∀ s ≤ u.length, height (runMutations B (u.take s)) ≤ 8) : Good t B := by
  induction u generalizing B with
  | nil => exact Or.inl (Or.inl ha)
  | cons k u ih =>
    have hB8 : height B ≤ 8 := by simpa [runMutations] using hb 0 (Nat.zero_le _)
    have hBk8 : height (mutate B k) ≤ 8 := by simpa [runMutations] using hb 1 (by simp)
    have hsub : ∀ s ≤ u.length, height (runMutations (mutate B k) (u.take s)) ≤ 8 := fun s hs' => by
      simpa only [List.take_succ_cons, runMutations, List.foldl_cons, Nat.succ_eq_add_one] using
        hb (s + 1) (by simp [hs'])
    have hgk : Good t (mutate B k) := ih (mutate_skew' hs k) ha hsub
    have hres := good_closed hTreeOk hK0 hK2 hK3 (mutate_skew' hs k) hBk8 hgk k
      (by rw [mutate_invol']; exact hB8)
    rwa [mutate_invol'] at hres

private lemma distLe1_descend {B : QuiverMatrix} (hs : Skew B) (hd : DistLe1 B) :
    ∃ v : List (Fin 4), v.length ≤ 1 ∧ Acyclic (runMutations B v) ∧
      ∀ s ≤ v.length, height (runMutations B (v.take s)) ≤ height B := by
  rcases hd with ha | ⟨k, hk⟩
  · exact ⟨[], by simp, ha, fun s _ => by simp [runMutations]⟩
  · refine ⟨[k], by simp, hk, fun s hs' => ?_⟩
    cases s with
    | zero => simp [runMutations]
    | succ s =>
      have hle := acyclic_mutate_height_le (mutate_skew' hs k) hk k
      rw [mutate_invol'] at hle
      simpa [runMutations] using hle

private lemma rank_descend {t : QTree} (hTreeOk : checkTree t t = true) :
    ∀ (r : ℕ) (B : QuiverMatrix), Skew B → height B ≤ 8 →
      (DistLe1 B ∨ ∃ (π : Equiv.Perm (Fin 4)) (flip : Bool),
        let rv := lookup (packQ (toQ6 (applySym π flip B))) t
        0 < rv ∧ rv >>> 2 ≤ r) →
      ∃ v : List (Fin 4), v.length ≤ r + 2 ∧ Acyclic (runMutations B v) ∧
        ∀ s ≤ v.length, height (runMutations B (v.take s)) ≤ height B := by
  intro r
  induction r with
  | zero =>
    intro B hs hb h
    rcases h with hd | ⟨π, flip, hpos, hr0⟩
    · obtain ⟨v, hl, ha, hbd⟩ := distLe1_descend hs hd
      exact ⟨v, by omega, ha, hbd⟩
    · set X := applySym π flip B
      have hXs : Skew X := applySym_skew π flip hs
      have hXh : height X ≤ 8 := by rw [applySym_height]; exact hb
      obtain ⟨kv, hkey, hval, hnode⟩ := lookup_sound hTreeOk hpos
      unfold checkNode at hnode
      simp only [Bool.and_eq_true] at hnode
      have hboxX : inBox8 (toQ6 X) = true := (inBox8_toQ6_iff hXs (hXh.trans (by decide))).mpr hXh
      have hunp : unpackKey (kv >>> 6) = toQ6 X := by rw [hkey, unpackKey_packQ hboxX]
      rw [hunp] at hnode
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨hcH, hdesc⟩⟩ := hnode
      have hstep_lt : (kv &&& 63) &&& 3 < 4 := by
        rw [Nat.and_two_pow_sub_one_eq_mod (n := 2)]; omega
      let stepFin : Fin 4 := ⟨(kv &&& 63) &&& 3, hstep_lt⟩
      have hstep_h : height (mutate X stepFin) ≤ height X := by
        have hble := Nat.ble_eq.mp hcH
        rw [mutQ_toQ6 hXs hXh stepFin,
          heightQ_toQ6 (mutate_skew' hXs stepFin) ((height_mutate_le_72 hXh stepFin).trans (by decide)),
          heightQ_toQ6 hXs (hXh.trans (by decide))] at hble
        exact hble
      cases hd : isDistLe1Q (mutQ (toQ6 X) stepFin.val)
      · rw [hd] at hdesc
        simp only [Bool.and_eq_true, Nat.blt_eq] at hdesc
        rw [hval] at hdesc
        omega
      · rw [mutQ_toQ6 hXs hXh stepFin] at hd
        have hle1 := isDistLe1Q_sound (mutate_skew' hXs stepFin) (hstep_h.trans hXh) hd
        obtain ⟨w, hwl, hwa, hwb⟩ := distLe1_descend (mutate_skew' hXs stepFin) hle1
        let vX := stepFin :: w
        let v := vX.map π
        have htr : applySym π.symm flip (runMutations X vX) = runMutations B v := by
          rw [applySym_runMutations, applySym_inv]; rfl
        refine ⟨v, by simp [v, vX]; omega, ?_, ?_⟩
        · rw [← htr]
          exact (applySym_acyclic π.symm flip (runMutations_skew hXs vX)).mpr hwa
        · intro s hs'
          have htake : applySym π.symm flip (runMutations X (vX.take s)) = runMutations B (v.take s) := by
            rw [applySym_runMutations, applySym_inv, List.map_take]; rfl
          rw [← htake, applySym_height, ← applySym_height π flip B]
          cases s with
          | zero => simp [runMutations, X]
          | succ s =>
            simp only [vX, List.take_succ_cons, runMutations, List.foldl_cons]
            exact (hwb s (by simp [v, vX] at hs'; omega)).trans hstep_h
  | succ r ih =>
    intro B hs hb h
    rcases h with hd | ⟨π, flip, hpos, hrr⟩
    · obtain ⟨v, hl, ha, hbd⟩ := distLe1_descend hs hd
      exact ⟨v, by omega, ha, hbd⟩
    · set X := applySym π flip B
      have hXs : Skew X := applySym_skew π flip hs
      have hXh : height X ≤ 8 := by rw [applySym_height]; exact hb
      obtain ⟨kv, hkey, hval, hnode⟩ := lookup_sound hTreeOk hpos
      unfold checkNode at hnode
      simp only [Bool.and_eq_true] at hnode
      have hboxX : inBox8 (toQ6 X) = true := (inBox8_toQ6_iff hXs (hXh.trans (by decide))).mpr hXh
      have hunp : unpackKey (kv >>> 6) = toQ6 X := by rw [hkey, unpackKey_packQ hboxX]
      rw [hunp] at hnode
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨hcH, hdesc⟩⟩ := hnode
      have hstep_lt : (kv &&& 63) &&& 3 < 4 := by
        rw [Nat.and_two_pow_sub_one_eq_mod (n := 2)]; omega
      let stepFin : Fin 4 := ⟨(kv &&& 63) &&& 3, hstep_lt⟩
      have hstep_h : height (mutate X stepFin) ≤ height X := by
        have hble := Nat.ble_eq.mp hcH
        rw [mutQ_toQ6 hXs hXh stepFin,
          heightQ_toQ6 (mutate_skew' hXs stepFin) ((height_mutate_le_72 hXh stepFin).trans (by decide)),
          heightQ_toQ6 hXs (hXh.trans (by decide))] at hble
        exact hble
      have hnext : DistLe1 (mutate X stepFin) ∨ ∃ (σ : Equiv.Perm (Fin 4)) (fl : Bool),
          let rv := lookup (packQ (toQ6 (applySym σ fl (mutate X stepFin)))) t
          0 < rv ∧ rv >>> 2 ≤ r := by
        cases hd : isDistLe1Q (mutQ (toQ6 X) stepFin.val)
        · rw [hd] at hdesc
          simp only [Bool.and_eq_true, Nat.blt_eq] at hdesc
          rw [mutQ_toQ6 hXs hXh stepFin] at hdesc
          obtain ⟨σ, fl, heq⟩ := fastCanonKey_sym (mutate_skew' hXs stepFin) (hstep_h.trans hXh)
          rw [heq] at hdesc
          rw [hval] at hdesc
          exact Or.inr ⟨σ, fl, hdesc.1, by omega⟩
        · rw [mutQ_toQ6 hXs hXh stepFin] at hd
          exact Or.inl (isDistLe1Q_sound (mutate_skew' hXs stepFin) (hstep_h.trans hXh) hd)
      obtain ⟨w, hwl, hwa, hwb⟩ := ih (mutate X stepFin) (mutate_skew' hXs stepFin) (hstep_h.trans hXh) hnext
      let vX := stepFin :: w
      let v := vX.map π
      have htr : applySym π.symm flip (runMutations X vX) = runMutations B v := by
        rw [applySym_runMutations, applySym_inv]; rfl
      refine ⟨v, by simp [v, vX]; omega, ?_, ?_⟩
      · rw [← htr]
        exact (applySym_acyclic π.symm flip (runMutations_skew hXs vX)).mpr hwa
      · intro s hs'
        have htake : applySym π.symm flip (runMutations X (vX.take s)) = runMutations B (v.take s) := by
          rw [applySym_runMutations, applySym_inv, List.map_take]; rfl
        rw [← htake, applySym_height, ← applySym_height π flip B]
        cases s with
        | zero => simp [runMutations, X]
        | succ s =>
          simp only [vX, List.take_succ_cons, runMutations, List.foldl_cons]
          exact (hwb s (by simp [v, vX] at hs'; omega)).trans hstep_h

private lemma main_of_cert {t : QTree}
    (hTreeOk : checkTree t t = true)
    (hK0 : checkAcycK0All t = true)
    (hK2 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK2A t a = true)
    (hK3 : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK3A t a = true) :
    OMA.R_arxiv_2610_36179_R1.H1 := by
  rintro h hh B hs hBh k hmut ⟨u, _, huA, huB⟩
  have h8 : height (mutate B k) ≤ 8 := by omega
  have hB8 : height B ≤ 8 := by omega
  have hg_mut : Good t (mutate B k) :=
    good_of_path hTreeOk hK0 hK2 hK3 (mutate_skew' hs k) u huA
      (fun s hs' => (huB s hs').trans (by omega))
  have hg_B : Good t B := by
    have := good_closed hTreeOk hK0 hK2 hK3 (mutate_skew' hs k) h8 hg_mut k
      (by rw [mutate_invol']; exact hB8)
    rwa [mutate_invol'] at this
  have hrank : DistLe1 B ∨ ∃ (π : Equiv.Perm (Fin 4)) (flip : Bool),
      let rv := lookup (packQ (toQ6 (applySym π flip B))) t
      0 < rv ∧ rv >>> 2 ≤ 15 := by
    rcases hg_B with hd | ⟨π, flip, hpos⟩
    · exact Or.inl hd
    · obtain ⟨kv, _, hval, _⟩ := lookup_sound hTreeOk hpos
      refine Or.inr ⟨π, flip, hpos, ?_⟩
      rw [← hval, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod (n := 6)]
      omega
  obtain ⟨v, hvl, hva, hvb⟩ := rank_descend hTreeOk 15 B hs hB8 hrank
  by_cases hh0 : h = 0
  · subst hh0
    have hB0 : ∀ i j, B i j = 0 := fun i j => by
      have := height_le_iff'.mp hBh i j; omega
    refine ⟨[], by norm_num, ⟨1, fun i j hij => by change 0 < B i j at hij; rw [hB0 i j] at hij; omega⟩,
      fun s _ => by simpa [runMutations] using hBh⟩
  · have hpow : 17 < (2 * h + 1) ^ 6 := by
      have h3 : 3 ≤ 2 * h + 1 := by omega
      have hle : 3 ^ 6 ≤ (2 * h + 1) ^ 6 := Nat.pow_le_pow_left h3 6
      omega
    exact ⟨v, by omega, hva, fun s hs' => (hvb s hs').trans hBh⟩

-- ============================================================================
-- Section 5: Verified finite closure & descent certificate (4,645 canonical nodes)
-- ============================================================================

private def t00000 : QTree := (N 23212363 (N 21240011 (N 21106783 (N 21039199 (N 20977931 (N 20977807 (N 20975759 (L 20973663) E) (L 20977867)) (N 20981963 (N 20979915 (L 20979855) E) (L 20984011))) (N 21045395 (N 21043403 (N 21043343 (L 21041295) E) (L 21043467)) (N 21047499 (L 21045451) (L 21104735)))) (N 21172367 (N 21110931 (N 21108939 (N 21108879 (L 21106831) E) (L 21109003)) (N 21113035 (L 21110987) (L 21170271))) (N 21178571 (N 21174539 (N 21174475 (L 21174415) E) (L 21176523)) (N 21237903 (L 21235807) (L 21239951))))) (N 21436619 (N 21307595 (N 21303439 (N 21244107 (N 21242059 (L 21240075) E) (L 21301343)) (N 21305547 (L 21305487) (L 21305611))) (N 21371147 (N 21371023 (N 21368975 (L 21366879) E) (L 21371083)) (N 21432415 (L 21373131) (L 21434511)))) (N 23083339 (N 21502155 (N 21497951 (N 21438667 (L 21436683) E) (L 21500047)) (N 23079243 (L 21502219) (L 23081291))) (N 23150923 (N 23146827 (N 23144779 (L 23085387) E) (L 23148875)) (N 23155019 (L 23152971) (L 23210315)))))) (N 27351435 (N 23415115 (N 23341387 (N 23275851 (N 23218507 (N 23216459 (L 23214411) E) (L 23220555)) (N 23281995 (N 23279947 (L 23277899) E) (L 23284043))) (N 23406923 (N 23347531 (N 23345483 (L 23343435) E) (L 23349579)) (N 23411019 (L 23408971) (L 23413067)))) (N 23603531 (N 23537995 (N 23476555 (N 23474507 (L 23472459) E) (L 23478603)) (N 23542091 (L 23540043) (L 23544139))) (N 25321867 (N 23603723 (N 23603659 (L 23603595) E) (L 25256331)) (N 25514379 (L 25385355) (L 27349387))))) (N 27736459 (N 27541899 (N 27419019 (N 27414923 (N 27412875 (L 27353483) E) (L 27416971)) (N 27480459 (L 27478411) (L 27482507))) (N 27611531 (N 27607435 (N 27545995 (L 27543947) E) (L 27609483)) (N 27672971 (L 27670927) (L 27675019)))) (N 29577615 (N 29450639 (N 27800075 (N 27800011 (L 27738507) E) (L 29448599)) (N 29514127 (L 29452687) (L 29516175))) (N 29706639 (N 29643151 (N 29581715 (L 29579663) E) (L 29645199)) (N 29770127 (L 29708687) (L 29772175)))))))
private def t00001 : QTree := (N 88224011 (N 86315016 (N 86061064 (N 85993480 (N 31994399 (N 31615391 (N 31551903 (L 29897231) E) (L 31678879)) (N 85989384 (N 85987336 (L 85985288) E) (L 85991432))) (N 86052872 (N 85999624 (N 85997576 (L 85995528) E) (L 86050824)) (N 86056968 (L 86054920) (L 86059016)))) (N 86183944 (N 86122504 (N 86118408 (N 86116360 (L 86063112) E) (L 86120456)) (N 86126600 (L 86124552) (L 86181896))) (N 86249480 (N 86190088 (N 86188040 (L 86185992) E) (L 86247432)) (N 86253576 (L 86251528) (L 86312968))))) (N 88150171 (N 88086795 (N 88082591 (N 86380552 (N 86378504 (L 86317064) E) (L 86444040)) (N 88084687 (L 88084635) (L 88086735))) (N 88092939 (N 88090835 (N 88088843 (L 88088783) E) (L 88090891)) (N 88097035 (L 88094987) (L 88148127)))) (N 88160523 (N 88154379 (N 88152331 (N 88152271 (L 88150223) E) (L 88154319)) (N 88156427 (L 88156371) (L 88158475))) (N 88217867 (N 88215759 (N 88215707 (L 88213663) E) (L 88217807)) (N 88219915 (L 88219855) (L 88221963)))))) (N 88545547 (N 88353035 (N 88287499 (N 88283343 (N 88281243 (N 88279199 (L 88226059) E) (L 88281295)) (N 88285391 (L 88283403) (L 88285451))) (N 88348879 (N 88346779 (N 88344735 (L 88289547) E) (L 88346831)) (N 88350927 (L 88348939) (L 88350987)))) (N 88475807 (N 88414415 (N 88412315 (N 88410271 (L 88355083) E) (L 88412367)) (N 88416523 (L 88414475) (L 88418571))) (N 88484107 (N 88480011 (N 88479951 (L 88477903) E) (L 88482059)) (N 88543439 (L 88541343) (L 88545487))))) (N 88807691 (N 88678667 (N 88613131 (N 88608975 (N 88606879 (L 88547595) E) (L 88611083)) (N 88674511 (L 88672415) (L 88676619))) (N 88744203 (N 88742155 (N 88740047 (L 88737951) E) (L 88742219)) (N 88805583 (L 88803487) (L 88805651)))) (N 88934559 (N 88871183 (N 88869023 (N 88809739 (L 88807755) E) (L 88871119)) (N 88873291 (L 88873227) (L 88875275))) (N 88940811 (N 88938763 (N 88936719 (L 88936655) E) (L 88938827)) (N 89002191 (L 89000095) (L 89002255)))))))
private def t00010 : QTree := (N 93205259 (N 91171211 (N 90843659 (N 89071883 (N 89067727 (N 89006347 (N 89004427 (L 89004363) E) (L 89065631)) (N 89069899 (N 89069835 (L 89067791) E) (L 89069963))) (N 90778059 (N 90712587 (N 90712523 (L 90712459) E) (L 90777995)) (N 90843531 (L 90778123) (L 90843595)))) (N 91040139 (N 90974603 (N 90909195 (N 90909131 (L 90909067) E) (L 90909259)) (N 90974731 (L 90974667) (L 90974795))) (N 91105739 (N 91040331 (N 91040267 (L 91040203) E) (L 91105675)) (N 91105867 (L 91105803) (L 91105931))))) (N 92553611 (N 92424587 (N 92361099 (N 92357003 (N 91171339 (L 91171275) E) (L 92359051)) (N 92365195 (L 92363147) (L 92422539))) (N 92490123 (N 92430731 (N 92428683 (L 92426635) E) (L 92488075)) (N 92494219 (L 92492171) (L 92551563)))) (N 92686731 (N 92621195 (N 92617099 (N 92557707 (L 92555659) E) (L 92619147)) (N 92682635 (L 92623243) (L 92684683))) (N 92813707 (N 92750219 (N 92748171 (L 92746127) E) (L 92811659)) (N 93008523 (L 92815755) (L 93139659)))))) (N 95302411 (N 94847375 (N 94591375 (N 94525839 (N 94464399 (N 94462351 (L 94460303) E) (L 94523791)) (N 94587287 (L 94527887) (L 94589327))) (N 94718351 (N 94656911 (N 94654863 (L 94652815) E) (L 94716307)) (N 94781839 (L 94720399) (L 94783887)))) (N 95105611 (N 94974475 (N 94912911 (N 94908939 (L 94908875) E) (L 94974411)) (N 95040075 (L 95040011) (L 95105547))) (N 95236747 (N 95171211 (N 95171147 (L 95105675) E) (L 95236683)) (N 95302283 (L 95236811) (L 95302347))))) (N 99103263 (N 97202767 (N 97006095 (N 96690587 (N 96627099 (L 96563611) E) (L 96754075)) (N 97071631 (L 97010075) (L 97137231))) (N 97333967 (N 97268431 (N 97268367 (L 97202831) E) (L 97333907)) (N 97399503 (L 97334035) (L 97399567)))) (N 100757962 (N 100749770 (N 100745674 (N 99496799 (L 99431199) E) (L 100747722)) (N 100753866 (L 100751818) (L 100755914))) (N 100819402 (N 100815306 (N 100813258 (L 100811210) E) (L 100817354)) (N 100876746 (L 100821450) (L 100878794)))))))
private def t00011 : QTree := (N 155263243 (N 153227336 (N 153098312 (N 101073354 (N 100946378 (N 100942282 (N 100884938 (L 100882890) E) (L 100944330)) (N 101009866 (N 101007818 (L 100948426) E) (L 101011914))) (N 101204382 (N 101138890 (N 101136847 (L 101075402) E) (L 101202379)) (N 153096264 (L 153096200) (L 153098248)))) (N 153161800 (N 153106504 (N 153102408 (N 153100360 (L 153100296) E) (L 153104456)) (N 153159752 (L 153108552) (L 153161736))) (N 153169992 (N 153165896 (N 153163848 (L 153163784) E) (L 153167944)) (N 153225288 (L 153172040) (L 153227272))))) (N 153423944 (N 153294920 (N 153235528 (N 153231432 (N 153229384 (L 153229320) E) (L 153233480)) (N 153292808 (L 153290824) (L 153292872))) (N 153358408 (N 153356360 (N 153299016 (L 153296968) E) (L 153358344)) (N 153362504 (L 153360456) (L 153421896)))) (N 155197707 (N 155193559 (N 153489480 (N 153487432 (L 153425992) E) (L 153552968)) (N 155195659 (L 155193615) (L 155195723))) (N 155259151 (N 155212107 (N 155201803 (L 155199755) E) (L 155259095)) (N 155261195 (L 155261143) (L 155261259)))))) (N 155654411 (N 155455759 (N 155330827 (N 155326679 (N 155324631 (N 155267343 (L 155265291) E) (L 155324687)) (N 155326795 (L 155326731) (L 155328779))) (N 155392331 (N 155390223 (N 155390167 (L 155332879) E) (L 155392267)) (N 155396363 (L 155394315) (L 155455703)))) (N 155525387 (N 155521239 (N 155459851 (N 155457867 (L 155457803) E) (L 155461899)) (N 155523339 (L 155521295) (L 155523403))) (N 155588939 (N 155586831 (N 155586775 (L 155527439) E) (L 155588875)) (N 155652311 (L 155590923) (L 155652367))))) (N 155853067 (N 155781343 (N 155717903 (N 155715807 (N 155656459 (L 155654475) E) (L 155717847)) (N 155720011 (L 155719947) (L 155721995))) (N 155846879 (N 155785547 (N 155785483 (L 155783439) E) (L 155787531)) (N 155851019 (L 155848975) (L 155851083)))) (N 155982091 (N 155918603 (N 155916555 (N 155914511 (L 155912415) E) (L 155916619)) (N 155980047 (L 155977951) (L 155980119))) (N 156045583 (N 155984139 (N 155982219 (L 155982155) E) (L 156043487)) (N 156047627 (L 156045651) (L 156047691)))))))
private def t00100 : QTree := (N 160117387 (N 158149003 (N 157755787 (N 157376907 (N 156113163 (N 156111119 (N 156109023 (L 156049675) E) (L 156111183)) (N 156115211 (N 156113291 (L 156113227) E) (L 157362571))) (N 157559179 (N 157493643 (N 157442443 (L 157428107) E) (L 157505931)) (N 157634955 (L 157624715) (L 157690251)))) (N 157952523 (N 157886923 (N 157821451 (N 157821387 (L 157821323) E) (L 157886859)) (N 157952395 (L 157886987) (L 157952459))) (N 158083467 (N 158018059 (N 158017995 (L 158017931) E) (L 158018123)) (N 158083595 (L 158083531) (L 158083659))))) (N 159601035 (N 159472011 (N 158214603 (N 158149195 (N 158149131 (L 158149067) E) (L 158214539)) (N 159467919 (L 158214667) (L 159469963))) (N 159537547 (N 159533451 (N 159476111 (L 159474059) E) (L 159535499)) (N 159596943 (L 159539595) (L 159598987)))) (N 159732107 (N 159668623 (N 159664523 (N 159662475 (L 159603083) E) (L 159666571)) (N 159728011 (L 159725971) (L 159730059))) (N 159859083 (N 159795595 (N 159793547 (L 159791499) E) (L 159857035)) (N 159922571 (L 159920523) (L 159924619)))))) (N 165761482 (N 162214539 (N 162017739 (N 161636759 (N 161573271 (N 161571223 (L 160248523) E) (L 161575323)) (N 161765783 (N 161702295 (L 161638807) E) (L 161829271))) (N 162148875 (N 162083279 (N 162021783 (L 162017803) E) (L 162083339)) (N 162214411 (L 162148939) (L 162214475)))) (N 164246095 (N 162345675 (N 162345547 (N 162280075 (L 162280011) E) (L 162345611)) (N 164114959 (L 164114899) (L 164180495))) (N 164442831 (N 164377231 (N 164311695 (L 164311631) E) (L 164377295)) (N 165757386 (L 164442899) (L 165759434))))) (N 165958090 (N 165831114 (N 165822922 (N 165767626 (N 165765578 (L 165763530) E) (L 165769674)) (N 165827018 (L 165824970) (L 165829066))) (N 165894602 (N 165890506 (N 165888458 (L 165833162) E) (L 165892554)) (N 165953994 (L 165896650) (L 165956042)))) (N 166212127 (N 166085066 (N 166021578 (N 166019530 (L 165960138) E) (L 166023626)) (N 166148555 (L 166087114) (L 166150602))) (N 167862730 (N 166540063 (N 166216090 (L 166214091) E) (L 167860682)) (N 167924170 (L 167864778) (L 167926218)))))))
private def t00101 : QTree := (N 222306635 (N 220276872 (N 168247754 (N 168061330 (N 167993802 (N 167989706 (N 167987658 (L 167930314) E) (L 167991754)) (N 168055242 (N 168053194 (L 168051146) E) (L 168057290))) (N 168182218 (N 168120778 (N 168118730 (L 168116682) E) (L 168124814)) (N 168188302 (L 168184266) (L 168245711)))) (N 220215432 (N 220209224 (N 220207176 (N 168313230 (L 168311243) E) (L 220207240)) (N 220211336 (L 220209288) (L 220213384))) (N 220270728 (N 220268680 (N 220268616 (L 220217480) E) (L 220270664)) (N 220272776 (L 220272712) (L 220274824))))) (N 220407944 (N 220340360 (N 220336200 (N 220334152 (N 220280968 (L 220278920) E) (L 220334216)) (N 220338248 (L 220336264) (L 220338312))) (N 220401736 (N 220399688 (N 220344456 (L 220342408) E) (L 220399752)) (N 220403848 (L 220401800) (L 220405896)))) (N 220532872 (N 220469384 (N 220467272 (N 220465288 (L 220465224) E) (L 220467336)) (N 220530760 (L 220471432) (L 220530824))) (N 220661896 (N 220596360 (N 220596296 (L 220534920) E) (L 220598408)) (N 222304587 (L 222304531) (L 222306579)))))) (N 222632267 (N 222439755 (N 222372171 (N 222368019 (N 222312779 (N 222310731 (L 222308683) E) (L 222314827)) (N 222370123 (L 222370067) (L 222372115))) (N 222435603 (N 222378315 (N 222376267 (L 222374219) E) (L 222433555)) (N 222437651 (L 222435659) (L 222437707)))) (N 222507339 (N 222501195 (N 222499091 (N 222443851 (L 222441803) E) (L 222501139)) (N 222503243 (L 222503195) (L 222505291))) (N 222570827 (N 222566731 (N 222566675 (L 222564627) E) (L 222568779)) (N 222630163 (L 222572875) (L 222632211))))) (N 222955807 (N 222763339 (N 222697803 (N 222695699 (N 222636363 (L 222634315) E) (L 222697747)) (N 222701899 (L 222699851) (L 222761235))) (N 222890275 (N 222828875 (N 222826771 (L 222765387) E) (L 222830923)) (N 222894411 (L 222892307) (L 222896459)))) (N 223025483 (N 222961995 (N 222959947 (N 222957903 (L 222957843) E) (L 222960011)) (N 223023379 (L 223021343) (L 223023439))) (N 223088975 (N 223086879 (N 223027531 (L 223025547) E) (L 223088915)) (N 223091083 (L 223091019) (L 223093067)))))))
private def t00110 : QTree := (N 229126603 (N 224866699 (N 224610699 (N 224485771 (N 223158603 (N 223156555 (N 223154511 (L 223154451) E) (L 223156619)) (N 224481675 (N 224479627 (L 224477579) E) (L 224483723))) (N 224549259 (N 224545163 (N 224543115 (L 224541071) E) (L 224547211)) (N 224606603 (L 224551307) (L 224608651)))) (N 224737675 (N 224674187 (N 224670095 (N 224614795 (L 224612747) E) (L 224672139)) (N 224678283 (L 224676235) (L 224735631))) (N 224803211 (N 224743819 (N 224741771 (L 224739723) E) (L 224801163)) (N 224807307 (L 224805259) (L 224864659))))) (N 225192523 (N 224995787 (N 224930315 (N 224930191 (N 224870795 (L 224868747) E) (L 224930251)) (N 224934283 (L 224932235) (L 224936331))) (N 225126923 (N 225061387 (N 225061323 (L 224995851) E) (L 225126859)) (N 225192395 (L 225126987) (L 225192459)))) (N 226711955 (N 226584979 (N 226580883 (N 225257995 (L 225257931) E) (L 226582931)) (N 226648467 (L 226646419) (L 226650519))) (N 226840979 (N 226775443 (N 226773395 (L 226714003) E) (L 226777491)) (N 227033491 (L 226904467) (L 227226251)))))) (N 231160267 (N 230840778 (N 230769098 (N 229323339 (N 229257739 (N 229192203 (L 229126667) E) (L 229257803)) (N 229388875 (L 229323403) (L 229388939))) (N 230779338 (N 230775242 (N 230773194 (L 230771146) E) (L 230777290)) (N 230836682 (L 230834634) (L 230838730)))) (N 230967754 (N 230904266 (N 230900170 (N 230844874 (L 230842826) E) (L 230902218)) (N 230908362 (L 230906314) (L 230965706))) (N 231035338 (N 231031242 (N 230971850 (L 230969802) E) (L 231033290)) (N 231096778 (L 231094731) (L 231098826))))) (N 233001418 (N 231486095 (N 231289359 (N 231225803 (N 231223823 (L 231162314) E) (L 231227798)) (N 231420503 (L 231354959) (L 231420559))) (N 232935882 (N 232874442 (N 232872394 (L 231486159) E) (L 232876490)) (N 232939978 (L 232937930) (L 232999370)))) (N 233132490 (N 233066954 (N 233062858 (N 233005514 (L 233003466) E) (L 233064906)) (N 233128394 (L 233069002) (L 233130442))) (N 233257423 (N 233195978 (N 233193930 (L 233136526) E) (L 233200014)) (N 233320991 (L 233259466) (L 233322955)))))))
private def t00111 : QTree := (N 289417551 (N 287443016 (N 287318152 (N 235291082 (N 235166154 (N 235102666 (N 235100618 (L 235037130) E) (L 235164106)) (N 235229642 (N 235227594 (L 235225550) E) (L 235233678))) (N 235356618 (N 235299210 (N 235297162 (L 235293130) E) (L 235354575)) (N 235420107 (L 235360650) (L 235422090)))) (N 287379528 (N 287326408 (N 287322312 (N 287320264 (L 287318216) E) (L 287324360)) (N 287377544 (L 287377480) (L 287377608))) (N 287383752 (N 287381640 (N 287379656 (L 287379592) E) (L 287381704)) (N 287387848 (L 287385800) (L 287389896))))) (N 287516872 (N 287451336 (N 287445192 (N 287445064 (N 287443144 (L 287443080) E) (L 287445128)) (N 287447240 (L 287447176) (L 287449288))) (N 287510664 (N 287508616 (N 287508552 (L 287453384) E) (L 287508680)) (N 287512776 (L 287510728) (L 287514824)))) (N 287639688 (N 287576264 (N 287574216 (N 287574152 (L 287574088) E) (L 287576200)) (N 287580360 (L 287578312) (L 287639624))) (N 287705288 (N 287643848 (N 287641800 (L 287639752) E) (L 287705224)) (N 287770824 (L 287707336) (L 289415503)))))) (N 289806731 (N 289610063 (N 289497483 (N 289479051 (N 289476943 (N 289421651 (L 289419599) E) (L 289478991)) (N 289483087 (L 289481039) (L 289485135))) (N 289548623 (N 289544587 (N 289544527 (L 289542479) E) (L 289546575)) (N 289563019 (L 289550671) (L 289608015)))) (N 289679695 (N 289673551 (N 289614159 (N 289612111 (L 289610123) E) (L 289626507)) (N 289675659 (L 289675599) (L 289677647))) (N 289745231 (N 289741195 (N 289741135 (L 289739087) E) (L 289743183)) (N 289804623 (L 289755531) (L 289806671))))) (N 290197839 (N 289939791 (N 289874255 (N 289872207 (N 289870159 (L 289808719) E) (L 289872267)) (N 289937743 (L 289935695) (L 289937803))) (N 290130271 (N 290066767 (N 290003339 (L 290001231) E) (L 290068875)) (N 290132371 (L 290132303) (L 290134411)))) (N 291654031 (N 291590543 (N 290200011 (N 290199947 (L 290197903) E) (L 291588495)) (N 291594639 (L 291592591) (L 291651987))) (N 291719567 (N 291660175 (N 291658127 (L 291656079) E) (L 291717519)) (N 291723663 (L 291721615) (L 291725715)))))))
private def t01000 : QTree := (N 298078666 (N 295913930 (N 292170251 (N 291916175 (N 291846543 (N 291787151 (N 291785103 (L 291783055) E) (L 291789199)) (N 291852687 (N 291850639 (L 291848591) E) (L 291914127))) (N 292045199 (N 292039115 (N 291979663 (L 291975567) E) (L 292039179)) (N 292104715 (L 292104651) (L 292170187)))) (N 295784906 (N 292301323 (N 292235851 (N 292235787 (L 292235723) E) (L 292301259)) (N 295780810 (L 294335115) (L 295782858))) (N 295850442 (N 295846346 (N 295789002 (L 295786954) E) (L 295848394)) (N 295854538 (L 295852490) (L 295911882))))) (N 296235531 (N 296042954 (N 295979466 (N 295920074 (N 295918026 (L 295915978) E) (L 295977418)) (N 295983562 (L 295981514) (L 296040907))) (N 296110538 (N 296106443 (N 296047050 (L 296045002) E) (L 296108490)) (N 296174026 (L 296171979) (L 296235471)))) (N 297886154 (N 296366667 (N 296301067 (N 296239506 (L 296237515) E) (L 296366603)) (N 296432267 (L 296432203) (L 297884106))) (N 298013130 (N 297951690 (N 297949642 (L 297947594) E) (L 298011082)) (N 298074570 (L 298015178) (L 298076618)))))) (N 302399946 (N 300177866 (N 298275210 (N 298205642 (N 298142154 (N 298140106 (L 298080714) E) (L 298144202)) (N 298269131 (N 298211722 (L 298207690) E) (L 298271178))) (N 298463823 (N 298336650 (N 298334667 (L 298332687) E) (L 298398223)) (N 300112330 (L 298529423) (L 300175818)))) (N 300372362 (N 300304842 (N 300241354 (N 300239306 (L 300237262) E) (L 300302794)) (N 300366287 (L 300308874) (L 300368330))) (N 302272970 (N 300433802 (N 300431819 (L 300429855) E) (L 302209482)) (N 302336458 (L 302275018) (L 302338506))))) (N 354490568 (N 354435336 (N 302528971 (N 302463439 (N 302406026 (L 302401994) E) (L 302465482)) (N 354431240 (L 354429192) (L 354433288))) (N 354486536 (N 354486408 (N 354486344 (L 354441547) E) (L 354486472)) (N 354488520 (L 354488456) (L 354488584)))) (N 354552072 (N 354498824 (N 354494728 (N 354492680 (L 354490632) E) (L 354496776)) (N 354551944 (L 354551880) (L 354552008))) (N 354556168 (N 354554120 (N 354554056 (L 354553992) E) (L 354556104)) (N 354560264 (L 354558216) (L 354562312)))))))
private def t01001 : QTree := (N 356854155 (N 356600203 (N 354748680 (N 354683016 (N 354619656 (N 354617608 (N 354617544 (L 354617480) E) (L 354619592)) (N 354625800 (N 354623752 (L 354621704) E) (L 354682952))) (N 354687240 (N 354685128 (N 354683144 (L 354683080) E) (L 354685192)) (N 354748552 (L 354689288) (L 354748616)))) (N 356530571 (N 354816264 (N 354814152 (N 354752776 (L 354750728) E) (L 354814216)) (N 356526475 (L 354879752) (L 356528523))) (N 356592011 (N 356587915 (N 356585871 (L 356532619) E) (L 356589963)) (N 356596107 (L 356594059) (L 356598155))))) (N 356727179 (N 356663691 (N 356655499 (N 356651407 (N 356604299 (L 356602251) E) (L 356653451)) (N 356659595 (L 356657547) (L 356661643))) (N 356718987 (N 356669835 (N 356667787 (L 356665739) E) (L 356716943)) (N 356723083 (L 356721035) (L 356725131)))) (N 356790667 (N 356782479 (N 356733323 (N 356731275 (L 356729227) E) (L 356735371)) (N 356786571 (L 356784523) (L 356788619))) (N 356800911 (N 356796811 (N 356794763 (L 356792715) E) (L 356798859)) (N 356850059 (L 356848015) (L 356852107)))))) (N 357243275 (N 356987275 (N 356919691 (N 356864395 (N 356860299 (N 356858251 (L 356856203) E) (L 356862347)) (N 356915595 (L 356913551) (L 356917643))) (N 356979087 (N 356925835 (N 356923787 (L 356921739) E) (L 356927883)) (N 356983179 (L 356981131) (L 356985227)))) (N 357056907 (N 357048715 (N 357044623 (N 356991371 (L 356989323) E) (L 357046667)) (N 357052811 (L 357050763) (L 357054859))) (N 357177739 (N 357114251 (N 357112203 (L 357110159) E) (L 357175695)) (N 357179787 (L 357177803) (L 357241231))))) (N 360792522 (N 359082443 (N 358820299 (N 358689227 (N 357245323 (L 357243339) E) (L 358754763)) (N 358951371 (L 358885835) (L 359016907))) (N 359279051 (N 359213515 (N 359148043 (L 359147979) E) (L 359213579)) (N 359344587 (L 359279115) (L 359344651)))) (N 360925642 (N 360860106 (N 360798666 (N 360796618 (L 360794570) E) (L 360858058)) (N 360864202 (L 360862154) (L 360923594))) (N 360991178 (N 360987083 (N 360929738 (L 360927690) E) (L 360989130)) (N 360995274 (L 360993226) (L 361052619)))))))
private def t01010 : QTree := (N 421597384 (N 365187530 (N 363088330 (N 361249227 (N 361122250 (N 361118155 (N 361058762 (L 361056714) E) (L 361120202)) (N 361185738 (N 361183691 (L 361181647) E) (L 361247179))) (N 363022794 (N 362959306 (N 362895818 (L 361251214) E) (L 362961354)) (N 363026890 (L 363024842) (L 363086282)))) (N 363282890 (N 363215311 (N 363153866 (N 363151818 (L 363090378) E) (L 363155914)) (N 363219402 (L 363217354) (L 363280843))) (N 363348362 (N 363344395 (N 363344339 (L 363286922) E) (L 363346379)) (N 363475471 (L 363409931) (L 363475531))))) (N 367477194 (N 365443531 (N 365316554 (N 365253066 (N 365251018 (L 365248974) E) (L 365314506)) (N 365380042 (L 365377999) (L 365441551))) (N 367350218 (N 367284682 (N 365572687 (L 365507095) E) (L 367348170)) (N 367413706 (L 367411658) (L 367475151)))) (N 369639754 (N 369510858 (N 369447370 (N 367540683 (L 367538719) E) (L 369508814)) (N 369574346 (L 369572310) (L 369637835))) (N 421595272 (N 421544264 (N 421542216 (L 421540168) E) (L 421595208)) (N 421595400 (L 421595336) (L 421595464)))))) (N 421794056 (N 421665096 (N 421660744 (N 421601608 (N 421599496 (N 421597512 (L 421597448) E) (L 421599560)) (N 421605704 (L 421603656) (L 421607752))) (N 421662920 (N 421660936 (N 421660872 (L 421660808) E) (L 421661000)) (N 421663048 (L 421662984) (L 421665032)))) (N 421728520 (N 421726344 (N 421671240 (N 421669192 (L 421667144) E) (L 421726280)) (N 421726472 (L 421726408) (L 421726536))) (N 421791880 (N 421732680 (N 421730632 (L 421728584) E) (L 421734728)) (N 421792008 (L 421791944) (L 421792072))))) (N 423958987 (N 421876107 (N 421857544 (N 421798216 (N 421796168 (L 421794120) E) (L 421857480)) (N 421859656 (L 421857608) (L 421861704))) (N 423696843 (N 421925192 (N 421923144 (L 421923080) E) (L 421988680)) (N 423827915 (L 423762379) (L 423893451)))) (N 425804234 (N 424219091 (N 424153555 (N 424090059 (L 424024523) E) (L 424155595)) (N 424284623 (L 424221131) (L 424286667))) (N 425873866 (N 425869770 (N 425808330 (L 425806282) E) (L 425871818)) (N 425935306 (L 425933259) (L 425937354)))))))
private def t01011 : QTree := (N 488704392 (N 428294602 (N 426256907 (N 426127819 (N 426062287 (N 426002890 (N 426000842 (L 425998795) E) (L 426004938)) (N 426068426 (N 426066378 (L 426064331) E) (L 426070474))) (N 426193355 (N 426133962 (N 426131914 (L 426129867) E) (L 426191323)) (N 426197450 (L 426195403) (L 426256847)))) (N 428097994 (N 426387979 (N 426262922 (N 426260939 (L 426258891) E) (L 426322443)) (N 428034506 (L 427971018) (L 428036554))) (N 428227019 (N 428163530 (N 428102090 (L 428100042) E) (L 428165578)) (N 428231114 (L 428229066) (L 428292555))))) (N 432552395 (N 430453259 (N 430326218 (N 430260686 (N 428358091 (L 428356043) E) (L 430262730)) (N 430389707 (L 430328266) (L 430391754))) (N 432425418 (N 432359882 (N 430518795 (L 430455243) E) (L 432423370)) (N 432488906 (L 432486863) (L 432550415)))) (N 436683210 (N 434647583 (N 434584022 (N 434522570 (L 434520526) E) (L 434586058)) (N 436619722 (L 434649547) (L 436681178))) (N 488704136 (N 488653192 (N 488651144 (L 436746699) E) (L 488704072)) (N 488704264 (L 488704200) (L 488704328)))))) (N 488900936 (N 488771976 (N 488716680 (N 488708488 (N 488706440 (N 488706376 (L 488706312) E) (L 488708424)) (N 488712584 (L 488710536) (L 488714632))) (N 488769864 (N 488769736 (N 488769672 (L 488769608) E) (L 488769800)) (N 488771848 (L 488769928) (L 488771912)))) (N 488835400 (N 488780168 (N 488776072 (N 488774024 (L 488773960) E) (L 488778120)) (N 488835272 (L 488835208) (L 488835336))) (N 488841608 (N 488837512 (N 488837448 (L 488835464) E) (L 488839560)) (N 488900808 (L 488843656) (L 488900872))))) (N 490877391 (N 488968584 (N 488907144 (N 488903048 (N 488902984 (L 488901000) E) (L 488905096)) (N 488966472 (L 488966408) (L 488966536))) (N 489097608 (N 489032072 (N 489032008 (L 488970632) E) (L 489034120)) (N 490815946 (L 490813903) (L 490817994)))) (N 491004367 (N 490942927 (N 490883530 (N 490881482 (L 490879435) E) (L 490940879)) (N 490947018 (L 490944971) (L 490949066))) (N 491014602 (N 491010507 (N 491008459 (L 491006415) E) (L 491012554)) (N 491069903 (L 491067859) (L 491071951)))))))
private def t01100 : QTree := (N 555813192 (N 493302219 (N 491209162 (N 491143626 (N 491133395 (N 491080138 (N 491078090 (L 491076043) E) (L 491131351)) (N 491139531 (N 491137483 (L 491135439) E) (L 491141579))) (N 491200975 (N 491196887 (N 491194855 (L 491145674) E) (L 491198927)) (N 491205067 (L 491203019) (L 491207115)))) (N 491330063 (N 491266507 (N 491264463 (N 491262419 (L 491260387) E) (L 491264527)) (N 491270603 (L 491268555) (L 491272651))) (N 493175242 (N 493111754 (N 493109706 (L 493046218) E) (L 493173199)) (N 493238731 (L 493177290) (L 493240778))))) (N 497564107 (N 495337930 (N 493369803 (N 493365771 (N 493306314 (L 493304267) E) (L 493367755)) (N 495272398 (L 493431307) (L 495335899))) (N 497435082 (N 495464907 (N 495403466 (L 495401419) E) (L 495466955)) (N 497500618 (L 497498575) (L 497562123)))) (N 501758411 (N 499661259 (N 499597770 (N 499595730 (L 499532238) E) (L 499659279)) (N 501694922 (L 501692890) (L 501756447))) (N 555812936 (N 503855563 (N 503792074 (L 503790058) E) (L 555762120)) (N 555813064 (L 555813000) (L 555813128)))))) (N 555946376 (N 555878792 (N 555819464 (N 555815368 (N 555815240 (N 555813320 (L 555813256) E) (L 555815304)) (N 555817416 (L 555817352) (L 555819404))) (N 555878536 (N 555825608 (N 555823560 (L 555821512) E) (L 555827658)) (N 555878664 (L 555878600) (L 555878728)))) (N 555887048 (N 555882888 (N 555880840 (N 555880776 (L 555878856) E) (L 555880904)) (N 555884940 (L 555882952) (L 555885000))) (N 555944200 (N 555893194 (N 555891147 (L 555889096) E) (L 555944136)) (N 555944328 (L 555944264) (L 555944392))))) (N 556020171 (N 556009736 (N 555952584 (N 555948488 (N 555948428 (L 555946440) E) (L 555950536)) (N 555956683 (L 555954635) (L 555958730))) (N 556011976 (N 556009928 (N 556009864 (L 556009800) E) (L 556011912)) (N 556016072 (L 556014024) (L 556018123)))) (N 556081611 (N 556075464 (N 556075336 (N 556024266 (L 556022219) E) (L 556075400)) (N 556077512 (L 556077452) (L 556079560))) (N 556140936 (N 556087755 (N 556085707 (L 556083659) E) (L 556089802)) (N 556143048 (L 556141000) (L 556145099)))))))
private def t01101 : QTree := (N 560284110 (N 558107167 (N 556278219 (N 556216779 (N 556206536 (N 556153291 (N 556151243 (L 556149195) E) (L 556155338)) (N 556212683 (N 556210635 (L 556208587) E) (L 556214731))) (N 556274123 (N 556272075 (N 556220874 (L 556218827) E) (L 556272203)) (N 556276171 (L 556274251) (L 556276299)))) (N 557914635 (N 556282443 (N 556280395 (N 556280267 (L 556278347) E) (L 556282315)) (N 557910559 (L 556284363) (L 557912591))) (N 558041631 (N 557980171 (N 557978127 (L 557976095) E) (L 557990358)) (N 558045707 (L 558043663) (L 558055886))))) (N 558305807 (N 558184907 (N 558172703 (N 558119375 (N 558111243 (L 558109199) E) (L 558121418)) (N 558176779 (L 558174735) (L 558182867))) (N 558248395 (N 558240271 (N 558238239 (L 558186954) E) (L 558242315)) (N 558252490 (L 558250443) (L 558303775)))) (N 558375499 (N 558369311 (N 558313931 (N 558311883 (L 558307851) E) (L 558315979)) (N 558373387 (L 558371343) (L 558375371))) (N 560081419 (N 558379467 (N 558377547 (L 558377419) E) (L 560015883)) (N 560212491 (L 560146955) (L 560278027)))))) (N 623260170 (N 622989836 (N 566704598 (N 560474635 (N 560409099 (N 560347602 (L 560343563) E) (L 560413131)) (N 564605455 (L 562510283) (L 564607442))) (N 622928396 (N 622924300 (N 622922252 (L 568801766) E) (L 622926348)) (N 622932492 (L 622930444) (L 622934538)))) (N 623063562 (N 623000074 (N 622995980 (N 622993932 (L 622991884) E) (L 622998026)) (N 623059468 (L 623057420) (L 623061514))) (N 623131146 (N 623127050 (N 623125002 (L 623065610) E) (L 623129098)) (N 623194634 (L 623192586) (L 623196682))))) (N 625420810 (N 625287702 (N 625162762 (N 625097226 (N 623327754 (L 623262218) E) (L 625160718)) (N 625226250 (L 625224210) (L 625228298))) (N 625355274 (N 625293834 (N 625291786 (L 625289742) E) (L 625353230)) (N 625359370 (L 625357322) (L 625418766)))) (N 2235635919 (N 627454474 (N 627325450 (N 627259914 (L 625422858) E) (L 627390986)) (N 692466186 (L 629422602) (L 2235633819))) (N 2235642123 (N 2235640015 (N 2235638027 (L 2235637967) E) (L 2235640075)) (N 2235646219 (L 2235644171) (L 2235699355)))))))
private def t01110 : QTree := (N 2242201999 (N 2236033291 (N 2235834575 (N 2235769039 (N 2235707659 (N 2235705551 (N 2235703563 (L 2235703503) E) (L 2235705611)) (N 2235766939 (N 2235764891 (L 2235709707) E) (L 2235766991))) (N 2235775243 (N 2235771147 (N 2235771091 (L 2235769099) E) (L 2235773195)) (N 2235832483 (L 2235830427) (L 2235832527)))) (N 2235904267 (N 2235898063 (N 2235838731 (N 2235836683 (L 2235834635) E) (L 2235895963)) (N 2235900171 (L 2235900111) (L 2235902219))) (N 2235967755 (N 2235965647 (N 2235963599 (L 2235961499) E) (L 2235965707)) (N 2236029135 (L 2236027035) (L 2236031243))))) (N 2240104843 (N 2239971723 (N 2239908235 (N 2236096779 (N 2236094671 (L 2236092571) E) (L 2239906187)) (N 2239912331 (L 2239910283) (L 2239914379))) (N 2240039307 (N 2239977867 (N 2239975819 (L 2239973771) E) (L 2240037259)) (N 2240100747 (L 2240041355) (L 2240102795)))) (N 2240295435 (N 2240231819 (N 2240168331 (N 2240166283 (L 2240106891) E) (L 2240170379)) (N 2240295311 (L 2240233867) (L 2240295371))) (N 2242075023 (N 2242011535 (N 2242009487 (L 2242007443) E) (L 2242072975)) (N 2242138511 (L 2242136463) (L 2242140559)))))) (N 2300975176 (N 2300713032 (N 2244489755 (N 2242392591 (N 2242267535 (N 2242265487 (L 2242204047) E) (L 2242331023)) (N 2244174235 (L 2244110747) (L 2244237723))) (N 2300653640 (N 2300649544 (N 2300647496 (L 2300645448) E) (L 2300651592)) (N 2300657736 (L 2300655688) (L 2300710984)))) (N 2300784712 (N 2300776520 (N 2300719176 (N 2300717128 (L 2300715080) E) (L 2300721224)) (N 2300780616 (L 2300778568) (L 2300782664))) (N 2300907592 (N 2300846152 (N 2300844104 (L 2300842056) E) (L 2300848200)) (N 2300911688 (L 2300909640) (L 2300973128))))) (N 2302875919 (N 2302808283 (N 2302746891 (N 2302744791 (N 2302742747 (L 2301038664) E) (L 2302744847)) (N 2302748939 (L 2302746955) (L 2302750987))) (N 2302814475 (N 2302812427 (N 2302810383 (L 2302810327) E) (L 2302812491)) (N 2302873819 (L 2302816523) (L 2302875863)))) (N 2302943563 (N 2302939355 (N 2302880011 (N 2302878027 (L 2302877963) E) (L 2302882063)) (N 2302941455 (L 2302941399) (L 2302943499))) (N 2303009035 (N 2303006935 (N 2303004891 (L 2302945547) E) (L 2303006991)) (N 2303011083 (L 2303009099) (L 2303070427)))))))
private def t01111 : QTree := (N 2307342731 (N 2303531343 (N 2303336715 (N 2303203599 (N 2303135963 (N 2303074635 (N 2303074571 (L 2303072527) E) (L 2303076619)) (N 2303140171 (N 2303140107 (L 2303138063) E) (L 2303201499))) (N 2303271179 (N 2303267035 (N 2303205707 (L 2303205643) E) (L 2303269135)) (N 2303332571 (L 2303271243) (L 2303334671)))) (N 2303463643 (N 2303400271 (N 2303398107 (N 2303336843 (L 2303336779) E) (L 2303400207)) (N 2303402315 (L 2303402251) (L 2303402379))) (N 2303467915 (N 2303467787 (N 2303465807 (L 2303465743) E) (L 2303467851)) (N 2303529179 (L 2303467979) (L 2303531279))))) (N 2307017103 (N 2303596947 (N 2303594715 (N 2303533451 (N 2303533387 (L 2303533323) E) (L 2303533515)) (N 2303596815 (L 2303594779) (L 2303596879))) (N 2303599115 (N 2303598987 (N 2303598923 (L 2303598859) E) (L 2303599051)) (N 2304989579 (L 2304926091) (L 2305118603)))) (N 2307150219 (N 2307084683 (N 2307023243 (N 2307021195 (L 2307019147) E) (L 2307082635)) (N 2307146127 (L 2307086731) (L 2307148171))) (N 2307275151 (N 2307213707 (N 2307211659 (L 2307152271) E) (L 2307215755)) (N 2307279243 (L 2307277195) (L 2307340683)))))) (N 2309829327 (N 2307732107 (N 2307535435 (N 2307469771 (N 2307406219 (N 2307404299 (L 2307404235) E) (L 2307408267)) (N 2307535307 (L 2307469835) (L 2307535371))) (N 2307666507 (N 2307601035 (N 2307600971 (L 2307600907) E) (L 2307666443)) (N 2307731979 (L 2307666571) (L 2307732043)))) (N 2309566991 (N 2309249431 (N 2309122455 (N 2309120407 (L 2307732171) E) (L 2309185943)) (N 2309501455 (L 2309312919) (L 2309505431))) (N 2309763667 (N 2309698127 (N 2309632591 (L 2309632527) E) (L 2309698191)) (N 2309763791 (L 2309763727) (L 2309829263))))) (N 2313443786 (N 2313316810 (N 2313308618 (N 2311926555 (N 2311860955 (L 2311598619) E) (L 2313306570)) (N 2313312714 (L 2313310666) (L 2313314762))) (N 2313380298 (N 2313376202 (N 2313374154 (L 2313372106) E) (L 2313378250)) (N 2313439690 (L 2313437642) (L 2313441738)))) (N 2313699738 (N 2313570762 (N 2313507274 (N 2313505226 (L 2313503178) E) (L 2313568714)) (N 2313634250 (L 2313632207) (L 2313697739))) (N 2367760520 (N 2367758408 (N 2367756424 (L 2367756360) E) (L 2367758472)) (N 2367764616 (L 2367762568) (L 2367766664)))))))
private def t10000 : QTree := (N 2370509135 (N 2369925451 (N 2368016520 (N 2367887496 (N 2367826056 (N 2367823944 (N 2367821960 (L 2367821896) E) (L 2367824008)) (N 2367885448 (N 2367830152 (L 2367828104) E) (L 2367887432))) (N 2367952968 (N 2367893640 (N 2367891592 (L 2367889544) E) (L 2367950984)) (N 2367955080 (L 2367953032) (L 2367957128)))) (N 2369857815 (N 2368147592 (N 2368082056 (N 2368020616 (L 2368018568) E) (L 2368084104)) (N 2369855763 (L 2369853715) (L 2369855819))) (N 2369919251 (N 2369861963 (N 2369859915 (L 2369857867) E) (L 2369864011)) (N 2369921355 (L 2369921299) (L 2369923403))))) (N 2370181395 (N 2370052371 (N 2369988939 (N 2369986835 (N 2369984787 (L 2369927499) E) (L 2369986891)) (N 2369993035 (L 2369990987) (L 2370050323))) (N 2370117907 (N 2370056523 (N 2370054475 (L 2370052427) E) (L 2370115859)) (N 2370120011 (L 2370117963) (L 2370122059)))) (N 2370375963 (N 2370251083 (N 2370246931 (N 2370185547 (L 2370183499) E) (L 2370249035)) (N 2370312467 (L 2370310427) (L 2370314571))) (N 2370443599 (N 2370380171 (N 2370380107 (L 2370378063) E) (L 2370441499)) (N 2370445707 (L 2370445643) (L 2370507035)))))) (N 2372286859 (N 2372030859 (N 2370638107 (N 2370574671 (N 2370511307 (N 2370511243 (L 2370511179) E) (L 2370572571)) (N 2370576779 (N 2370576715 (L 2370574739) E) (L 2370576843))) (N 2370642379 (N 2370642251 (N 2370640271 (L 2370640207) E) (L 2370642315)) (N 2372026763 (L 2370642443) (L 2372028811)))) (N 2372157835 (N 2372094347 (N 2372090255 (N 2372034955 (L 2372032907) E) (L 2372092299)) (N 2372098443 (L 2372096395) (L 2372155787))) (N 2372223371 (N 2372219279 (N 2372161931 (L 2372159883) E) (L 2372221323)) (N 2372227467 (L 2372225419) (L 2372284815))))) (N 2374388115 (N 2374130067 (N 2372354443 (N 2372350347 (N 2372290955 (L 2372288907) E) (L 2372352395)) (N 2372417931 (L 2372415883) (L 2372419979))) (N 2374197651 (N 2374193555 (N 2374134167 (L 2374132115) E) (L 2374195603)) (N 2374261139 (L 2374259091) (L 2374324627)))) (N 2374709835 (N 2374578699 (N 2374517139 (N 2374513163 (L 2374513099) E) (L 2374578635)) (N 2374644299 (L 2374644235) (L 2374709771))) (N 2376610259 (N 2374775371 (N 2374775307 (L 2374709899) E) (L 2374775435)) (N 2376675855 (L 2376610319) (L 2376741399)))))))
private def t10001 : QTree := (N 2435059912 (N 2380550602 (N 2378455498 (N 2378328522 (N 2378318282 (N 2376872591 (N 2376807055 (L 2376806991) E) (L 2376872655)) (N 2378324426 (N 2378322378 (L 2378320330) E) (L 2378326474))) (N 2378392010 (N 2378387914 (N 2378385866 (L 2378383818) E) (L 2378389962)) (N 2378451402 (L 2378449354) (L 2378453450)))) (N 2378709451 (N 2378582474 (N 2378518986 (N 2378516938 (L 2378514890) E) (L 2378580426)) (N 2378645962 (L 2378643915) (L 2378707483))) (N 2380485066 (N 2380421578 (N 2378969819 (L 2378711446) E) (L 2380423626)) (N 2380489162 (L 2380487114) (L 2380548554))))) (N 2434875592 (N 2380741071 (N 2380620174 (N 2380614090 (N 2380612042 (L 2380552650) E) (L 2380616138)) (N 2380679626 (L 2380677578) (L 2380683662))) (N 2434867400 (N 2380808590 (N 2380806603 (L 2380743114) E) (L 2434867336)) (N 2434871496 (L 2434869448) (L 2434873544)))) (N 2434939080 (N 2434932872 (N 2434930824 (N 2434928840 (L 2434928776) E) (L 2434930888)) (N 2434934984 (L 2434932936) (L 2434937032))) (N 2434998472 (N 2434996360 (N 2434994376 (L 2434994312) E) (L 2434996424)) (N 2435002568 (L 2435000520) (L 2435059848)))))) (N 2437226831 (N 2437028175 (N 2435190920 (N 2435125384 (N 2435064008 (N 2435061960 (L 2435061896) E) (L 2435066056)) (N 2435127496 (L 2435125448) (L 2435129544))) (N 2436964747 (N 2435256520 (N 2435193032 (L 2435190984) E) (L 2436964687)) (N 2436968783 (L 2436966735) (L 2436970835)))) (N 2437097807 (N 2437046667 (N 2437032271 (N 2437030283 (L 2437030223) E) (L 2437034319)) (N 2437095759 (L 2437093711) (L 2437095819))) (N 2437161355 (N 2437159247 (N 2437110155 (L 2437099855) E) (L 2437161295)) (N 2437165395 (L 2437163343) (L 2437224783))))) (N 2437552463 (N 2437357903 (N 2437292367 (N 2437239179 (N 2437228879 (L 2437226891) E) (L 2437290319)) (N 2437294415 (L 2437292427) (L 2437355855))) (N 2437484895 (N 2437423439 (N 2437421391 (L 2437357963) E) (L 2437423499)) (N 2437489035 (L 2437486927) (L 2437550427)))) (N 2437681499 (N 2437617999 (N 2437554635 (N 2437554571 (L 2437552527) E) (L 2437615963)) (N 2437620107 (L 2437618063) (L 2437620171))) (N 2437685771 (N 2437685643 (N 2437683599 (L 2437683535) E) (L 2437685707)) (N 2439139727 (L 2439137679) (L 2439141775)))))))
private def t10010 : QTree := (N 2445758858 (N 2443403722 (N 2441621963 (N 2439330195 (N 2439209363 (N 2439205263 (N 2439203215 (L 2439201171) E) (L 2439207311)) (N 2439270799 (N 2439268751 (L 2439266703) E) (L 2439272847))) (N 2439397775 (N 2439336335 (N 2439334287 (L 2439332239) E) (L 2439395727)) (N 2439463311 (L 2439399823) (L 2439528847)))) (N 2443329994 (N 2441753163 (N 2441687563 (N 2441687503 (L 2441622027) E) (L 2441753099)) (N 2441818699 (L 2441818635) (L 2441818763))) (N 2443395530 (N 2443336138 (N 2443334090 (L 2443332042) E) (L 2443338186)) (N 2443399626 (L 2443397578) (L 2443401674))))) (N 2443850319 (N 2443592138 (N 2443526602 (N 2443465162 (N 2443463114 (L 2443461066) E) (L 2443467210)) (N 2443530698 (L 2443528650) (L 2443590091))) (N 2443719183 (N 2443657674 (N 2443655627 (L 2443594186) E) (L 2443719131)) (N 2443723154 (L 2443721163) (L 2443784719)))) (N 2445564362 (N 2445496778 (N 2445433290 (N 2443915919 (L 2443915855) E) (L 2445435338)) (N 2445560266 (L 2445498826) (L 2445562314))) (N 2445691338 (N 2445627850 (N 2445625802 (L 2445623754) E) (L 2445689290)) (N 2445752783 (L 2445695370) (L 2445754826)))))) (N 2502105352 (N 2501980424 (N 2447786442 (N 2447659466 (N 2445820298 (N 2445818315 (L 2445816347) E) (L 2447595978)) (N 2447722954 (L 2447661514) (L 2447725002))) (N 2447856010 (N 2447849935 (N 2447792522 (L 2447788490) E) (L 2447851978)) (N 2447917450 (L 2447915467) (L 2501978376)))) (N 2502041800 (N 2502037768 (N 2502037640 (N 2501984520 (L 2501982472) E) (L 2502037704)) (N 2502039752 (L 2502039688) (L 2502039816))) (N 2502103176 (N 2502045960 (N 2502043912 (L 2502041864) E) (L 2502048008)) (N 2502103304 (L 2502103240) (L 2502105288))))) (N 2502301960 (N 2502172936 (N 2502168776 (N 2502111496 (N 2502109448 (L 2502107400) E) (L 2502168712)) (N 2502170824 (L 2502168840) (L 2502170888))) (N 2502236424 (N 2502234312 (N 2502234248 (L 2502174984) E) (L 2502234376)) (N 2502299848 (L 2502238472) (L 2502299912)))) (N 2504143243 (N 2504081803 (N 2504077707 (N 2504075659 (L 2502365448) E) (L 2504079755)) (N 2504139147 (L 2504137103) (L 2504141195))) (N 2504153483 (N 2504149387 (N 2504147339 (L 2504145291) E) (L 2504151435)) (N 2504204683 (L 2504202639) (L 2504206731)))))))
private def t10011 : QTree := (N 2508667339 (N 2504532363 (N 2504341899 (N 2504276363 (N 2504219019 (N 2504214923 (N 2504212875 (L 2504210827) E) (L 2504216971)) (N 2504272267 (N 2504270219 (L 2504268175) E) (L 2504274315))) (N 2504333711 (N 2504282507 (N 2504280459 (L 2504278411) E) (L 2504284559)) (N 2504337803 (L 2504335755) (L 2504339851)))) (N 2504409483 (N 2504401291 (N 2504348043 (N 2504345995 (L 2504343947) E) (L 2504399247)) (N 2504405387 (L 2504403339) (L 2504407435))) (N 2504470923 (N 2504466827 (N 2504464783 (L 2504411531) E) (L 2504468875)) (N 2504475019 (L 2504472971) (L 2504530319))))) (N 2508343754 (N 2504663435 (N 2504595855 (N 2504538507 (N 2504536459 (L 2504534411) E) (L 2504540555)) (N 2504597963 (L 2504597899) (L 2504661391))) (N 2504728971 (N 2504726927 (N 2504724891 (L 2504663499) E) (L 2504726995)) (N 2504729099 (L 2504729035) (L 2508341706)))) (N 2508476874 (N 2508411338 (N 2508407242 (N 2508347850 (L 2508345802) E) (L 2508409290)) (N 2508472778 (L 2508413386) (L 2508474826))) (N 2508542410 (N 2508538314 (N 2508536267 (L 2508478922) E) (L 2508540362)) (N 2508603850 (L 2508601803) (L 2508605898)))))) (N 2514833866 (N 2510703050 (N 2510445002 (N 2508734862 (N 2508730891 (N 2508730831 (L 2508669386) E) (L 2508732875)) (N 2508861963 (L 2508796427) (L 2508862027))) (N 2510635466 (N 2510571978 (N 2510510538 (L 2510508490) E) (L 2510574026)) (N 2510639562 (L 2510637514) (L 2510701002)))) (N 2512671178 (N 2510830027 (N 2510770570 (N 2510766538 (L 2510764491) E) (L 2510828047)) (N 2510893583 (L 2510832010) (L 2510959183))) (N 2512861647 (N 2512798154 (N 2512736714 (L 2512734666) E) (L 2512800202)) (N 2512925211 (L 2512863690) (L 2512927179))))) (N 2569152840 (N 2569146504 (N 2515024331 (N 2514958806 (N 2514897354 (L 2514895310) E) (L 2514960842)) (N 2569091400 (L 2569089352) (L 2569093448))) (N 2569148680 (N 2569146696 (N 2569146632 (L 2569146568) E) (L 2569148616)) (N 2569150728 (L 2569148744) (L 2569150792)))) (N 2569216328 (N 2569212168 (N 2569212040 (N 2569156936 (L 2569154888) E) (L 2569212104)) (N 2569214216 (L 2569212232) (L 2569214280))) (N 2569277704 (N 2569277576 (N 2569220424 (L 2569218376) E) (L 2569277640)) (N 2569279752 (L 2569277768) (L 2569279816)))))))
private def t10100 : QTree := (N 2579970514 (N 2573552074 (N 2571641291 (N 2569410888 (N 2569345352 (N 2569343240 (N 2569343176 (L 2569283912) E) (L 2569343304)) (N 2569408776 (N 2569359755 (L 2569347400) E) (L 2569408840))) (N 2571444683 (N 2571313611 (N 2571248075 (L 2569474376) E) (L 2571379147)) (N 2571575755 (L 2571510219) (L 2571639251)))) (N 2573418954 (N 2571772427 (N 2571770319 (N 2571706827 (L 2571704783) E) (L 2571772363)) (N 2573355466 (L 2573353418) (L 2573357514))) (N 2573486538 (N 2573482443 (N 2573423050 (L 2573421002) E) (L 2573484490)) (N 2573547979 (L 2573488586) (L 2573550026))))) (N 2575712714 (N 2573742539 (N 2573617610 (N 2573613515 (N 2573611471 (L 2573554122) E) (L 2573615562)) (N 2573679051 (L 2573677003) (L 2573681098))) (N 2575585738 (N 2575520202 (N 2573746570 (L 2573744587) E) (L 2575583690)) (N 2575649226 (L 2575647178) (L 2575710671)))) (N 2577809866 (N 2575839755 (N 2575778250 (N 2575776203 (L 2575714762) E) (L 2575839695)) (N 2575905291 (L 2575841739) (L 2577746378))) (N 2577938891 (N 2577875402 (N 2577873359 (L 2577811914) E) (L 2577936911)) (N 2579907022 (L 2578002451) (L 2579909066)))))) (N 2636388680 (N 2636259720 (N 2636255368 (N 2582067674 (N 2580036043 (N 2580034075 (L 2579972554) E) (L 2582006218)) (N 2636200328 (N 2582133195 (L 2582069706) E) (L 2636202376))) (N 2636257544 (N 2636255560 (N 2636255496 (L 2636255432) E) (L 2636255624)) (N 2636257672 (L 2636257608) (L 2636259656)))) (N 2636323144 (N 2636320968 (N 2636265864 (N 2636263816 (L 2636261768) E) (L 2636320904)) (N 2636321096 (L 2636321032) (L 2636321160))) (N 2636386504 (N 2636327304 (N 2636325256 (L 2636323208) E) (L 2636329352)) (N 2636386632 (L 2636386568) (L 2636386696))))) (N 2638430666 (N 2636517704 (N 2636452168 (N 2636392840 (N 2636390792 (L 2636388744) E) (L 2636452104)) (N 2636454280 (L 2636452232) (L 2636456328))) (N 2638365130 (N 2636583304 (N 2636519816 (L 2636517768) E) (L 2638363087)) (N 2638426575 (L 2638367178) (L 2638428619)))) (N 2638557643 (N 2638496202 (N 2638492111 (N 2638490063 (L 2638432714) E) (L 2638494155)) (N 2638553555 (L 2638498250) (L 2638555599))) (N 2638619087 (N 2638563786 (N 2638561738 (L 2638559691) E) (L 2638617047)) (N 2638623179 (L 2638621135) (L 2638625227)))))))
private def t10101 : QTree := (N 2703442378 (N 2647079382 (N 2640660938 (N 2638748115 (N 2638686667 (N 2638682579 (N 2638680547 (L 2638629322) E) (L 2638684623)) (N 2638692810 (N 2638690763 (L 2638688715) E) (L 2638746079))) (N 2638756299 (N 2638752203 (N 2638750223 (L 2638750159) E) (L 2638754251)) (N 2640595402 (L 2638815755) (L 2640658890)))) (N 2642885067 (N 2640789962 (N 2640785875 (N 2640724426 (L 2640722379) E) (L 2640787915)) (N 2640853451 (L 2640851403) (L 2642821578))) (N 2644982226 (N 2642950603 (N 2642948619 (L 2642887114) E) (L 2644918734)) (N 2645045775 (L 2644984266) (L 2645047755))))) (N 2703368648 (N 2703364296 (N 2649178570 (N 2647144907 (N 2647142939 (L 2647081418) E) (L 2649176550)) (N 2703311304 (L 2649242059) (L 2703364232))) (N 2703366472 (N 2703364488 (N 2703364424 (L 2703364360) E) (L 2703364552)) (N 2703366600 (L 2703366536) (L 2703368584)))) (N 2703430024 (N 2703376842 (N 2703372744 (N 2703370696 (L 2703370636) E) (L 2703374792)) (N 2703429896 (L 2703429832) (L 2703429960))) (N 2703434184 (N 2703432136 (N 2703432072 (L 2703430088) E) (L 2703434124)) (N 2703438280 (L 2703436232) (L 2703440331)))))) (N 2703704522 (N 2703567307 (N 2703503819 (N 2703497608 (N 2703495560 (N 2703495496 (L 2703495432) E) (L 2703495624)) (N 2703499720 (L 2703497672) (L 2703501768))) (N 2703561160 (N 2703561032 (N 2703507914 (L 2703505867) E) (L 2703561096)) (N 2703563208 (L 2703563148) (L 2703565256)))) (N 2703634891 (N 2703626696 (N 2703573450 (N 2703571403 (L 2703569355) E) (L 2703626632)) (N 2703630795 (L 2703628744) (L 2703632843))) (N 2703696331 (N 2703692232 (N 2703638986 (L 2703636939) E) (L 2703694283)) (N 2703700427 (L 2703698379) (L 2703702475))))) (N 2705539542 (N 2703765963 (N 2703761867 (N 2703759819 (N 2703757899 (L 2703757771) E) (L 2703759947)) (N 2703763915 (L 2703761995) (L 2703764043))) (N 2705465867 (N 2705461787 (N 2703768011 (L 2703766091) E) (L 2705463823)) (N 2705529359 (L 2705527323) (L 2705531403)))) (N 2705668559 (N 2705605070 (N 2705596939 (N 2705594895 (L 2705592859) E) (L 2705603035)) (N 2705660431 (L 2705658395) (L 2705662475))) (N 2705732047 (N 2705725967 (N 2705723931 (L 2705670602) E) (L 2705728011)) (N 2705736138 (L 2705734091) (L 2705789467)))))))
private def t10110 : QTree := (N 4450492747 (N 2772709902 (N 2770481676 (N 2707896779 (N 2705857039 (N 2705799627 (N 2705797579 (L 2705793547) E) (L 2705855003)) (N 2705861195 (N 2705861067 (L 2705859083) E) (L 2705863115))) (N 2770473484 (N 2712091094 (N 2709993938 (L 2709991951) E) (L 2714188258)) (N 2770477580 (L 2770475532) (L 2770479628)))) (N 2770612746 (N 2770547210 (N 2770543116 (N 2770541068 (L 2770483722) E) (L 2770545164)) (N 2770608652 (L 2770549258) (L 2770610698))) (N 2770743818 (N 2770678282 (N 2770676234 (L 2770614794) E) (L 2770680330)) (N 2770811402 (L 2770745866) (L 2772646410))))) (N 4450298123 (N 2772904458 (N 2772838926 (N 2772775434 (N 2772773394 (L 2772711946) E) (L 2772777482)) (N 2772843018 (L 2772840970) (L 2772902415))) (N 4450293975 (N 2774874634 (N 2774809098 (L 2772906506) E) (L 2839949838)) (N 4450296075 (L 4450296023) (L 4450296139)))) (N 4450425047 (N 4450361611 (N 4450359511 (N 4450302223 (L 4450300171) E) (L 4450361559)) (N 4450363659 (L 4450361675) (L 4450365707))) (N 4450431243 (N 4450427211 (N 4450427147 (L 4450427095) E) (L 4450429195)) (N 4450492631 (L 4450490583) (L 4450492683)))))) (N 4456985111 (N 4454570379 (N 4450623819 (N 4450558283 (N 4450556119 (N 4450496783 (L 4450494731) E) (L 4450558219)) (N 4450621655 (L 4450560267) (L 4450623755))) (N 4452473227 (N 4450689291 (N 4450687191 (L 4450625803) E) (L 4450689355)) (N 4454566283 (L 4452602251) (L 4454568331)))) (N 4454762891 (N 4454695307 (N 4454633867 (N 4454631819 (L 4454629775) E) (L 4454635919)) (N 4454699403 (L 4454697355) (L 4454760843))) (N 4456669591 (N 4454887883 (N 4454826379 (L 4454824331) E) (L 4454887947)) (N 4456733079 (L 4456731031) (L 4456796567))))) (N 4515506312 (N 4515375240 (N 4515313800 (N 4515309704 (N 4515307656 (L 4515305608) E) (L 4515311752)) (N 4515371144 (L 4515315848) (L 4515373192))) (N 4515440776 (N 4515436680 (N 4515379336 (L 4515377288) E) (L 4515438728)) (N 4515502216 (L 4515442824) (L 4515504264)))) (N 4517409099 (N 4517404947 (N 4515633288 (N 4515569800 (L 4515567752) E) (L 4517402903)) (N 4517406995 (L 4517405003) (L 4517407051))) (N 4517470539 (N 4517468439 (N 4517413195 (L 4517411147) E) (L 4517470483)) (N 4517472587 (L 4517472531) (L 4517474635)))))))
private def t10111 : QTree := (N 4521681299 (N 4518058263 (N 4517732627 (N 4517601611 (N 4517538123 (N 4517536075 (N 4517536019 (L 4517533975) E) (L 4517538071)) (N 4517599511 (N 4517542219 (L 4517540171) E) (L 4517601555))) (N 4517667147 (N 4517665047 (N 4517605707 (L 4517603659) E) (L 4517667091)) (N 4517671243 (L 4517669195) (L 4517730583)))) (N 4517865803 (N 4517798219 (N 4517796119 (N 4517734731 (L 4517732683) E) (L 4517798163)) (N 4517861655 (L 4517800267) (L 4517863755))) (N 4517992727 (N 4517929355 (N 4517929291 (L 4517927191) E) (L 4517931339)) (N 4517994891 (L 4517994827) (L 4517996875))))) (N 4519645579 (N 4518126031 (N 4518123799 (N 4518060427 (N 4518060363 (L 4518058335) E) (L 4518062411)) (N 4518125899 (L 4518123863) (L 4518125963))) (N 4519582091 (N 4519577995 (N 4519575947 (L 4518127947) E) (L 4519580043)) (N 4519641483 (L 4519639439) (L 4519643531)))) (N 4519833999 (N 4519768463 (N 4519709067 (N 4519707019 (L 4519704971) E) (L 4519711115)) (N 4519772555 (L 4519770507) (L 4519774603))) (N 4519903627 (N 4519899531 (N 4519838091 (L 4519836043) E) (L 4519901579)) (N 4521677203 (L 4520096395) (L 4521679251)))))) (N 4526127567 (N 4522259151 (N 4522062291 (N 4521871763 (N 4521808275 (N 4521744787 (L 4521742739) E) (L 4521869715)) (N 4521996811 (L 4521996747) (L 4522000787))) (N 4522193483 (N 4522127947 (N 4522127883 (L 4522062347) E) (L 4522193423)) (N 4522259019 (L 4522193547) (L 4522259083)))) (N 4525933002 (N 4525869514 (N 4524356311 (N 4524290711 (L 4524093975) E) (L 4525867466)) (N 4525873610 (L 4525871562) (L 4525875658))) (N 4526000586 (N 4525939146 (N 4525937098 (L 4525935050) E) (L 4525998538)) (N 4526064074 (L 4526002634) (L 4526066122))))) (N 4582547592 (N 4582422728 (N 4582416584 (N 4526195094 (N 4526193099 (L 4526129610) E) (L 4582416520)) (N 4582418632 (L 4582418568) (L 4582420680))) (N 4582484168 (N 4582482056 (N 4582480072 (L 4582424776) E) (L 4582482120)) (N 4582488264 (L 4582486216) (L 4582545608)))) (N 4582742216 (N 4582613192 (N 4582551752 (N 4582549704 (L 4582547656) E) (L 4582611144)) (N 4582676680 (L 4582615240) (L 4582678728))) (N 4584520015 (N 4584515919 (N 4584513931 (L 4584513871) E) (L 4584517967)) (N 4584579467 (L 4584579407) (L 4584581455)))))))
private def t11000 : QTree := (N 4591075786 (N 4586690959 (N 4584907147 (N 4584722827 (N 4584649039 (N 4584645003 (N 4584644943 (L 4584593803) E) (L 4584646991)) (N 4584712527 (N 4584710539 (L 4584710479) E) (L 4584714575))) (N 4584841611 (N 4584778063 (N 4584776075 (L 4584776015) E) (L 4584841551)) (N 4584905047 (L 4584843599) (L 4584907087)))) (N 4585103695 (N 4585036119 (N 4584972623 (N 4584970583 (L 4584909135) E) (L 4584972683)) (N 4585038219 (L 4585038159) (L 4585101655))) (N 4585169291 (N 4585167191 (N 4585103823 (L 4585103755) E) (L 4585169231)) (N 4586686863 (L 4585169355) (L 4586688911))))) (N 4589171211 (N 4586879375 (N 4586756495 (N 4586752399 (N 4586750351 (L 4586693011) E) (L 4586754447)) (N 4586817935 (L 4586815887) (L 4586819983))) (N 4587012495 (N 4586946959 (N 4586883471 (L 4586881423) E) (L 4587008399)) (N 4589105611 (L 4587205259) (L 4589105675)))) (N 4590885322 (N 4589302411 (N 4589302291 (N 4589236811 (L 4589236747) E) (L 4589302347)) (N 4590881226 (L 4590879178) (L 4590883274))) (N 4590950858 (N 4590946762 (N 4590944714 (L 4590887370) E) (L 4590948810)) (N 4591012298 (L 4591010250) (L 4591014346)))))) (N 4649654536 (N 4593236431 (N 4593043914 (N 4591204811 (N 4591141322 (N 4591139275 (L 4591077834) E) (L 4591202839)) (N 4592980426 (N 4591399575 (L 4591206802) E) (L 4592982474))) (N 4593111498 (N 4593107402 (N 4593048010 (L 4593045962) E) (L 4593109450)) (N 4593174986 (L 4593172938) (L 4593179018)))) (N 4649533704 (N 4649527496 (N 4593301963 (N 4593242506 (L 4593238474) E) (L 4593303946)) (N 4649529608 (L 4649527560) (L 4649531656))) (N 4649593096 (N 4649590984 (N 4649589000 (L 4649588936) E) (L 4649591048)) (N 4649597192 (L 4649595144) (L 4649654472))))) (N 4651690379 (N 4649785544 (N 4649720008 (N 4649658632 (N 4649656584 (L 4649656520) E) (L 4649660680)) (N 4649722120 (L 4649720072) (L 4649724168))) (N 4651626891 (N 4649851144 (N 4649787656 (L 4649785608) E) (L 4651624843)) (N 4651630987 (L 4651628939) (L 4651688331)))) (N 4651757963 (N 4651700619 (N 4651696523 (N 4651694475 (L 4651692427) E) (L 4651698571)) (N 4651753867 (L 4651702667) (L 4651755915))) (N 4651768207 (N 4651764107 (N 4651762059 (L 4651760011) E) (L 4651766155)) (N 4651821451 (L 4651819403) (L 4651823499)))))))
private def t11001 : QTree := (N 4660281802 (N 4655960522 (N 4652024203 (N 4651950475 (N 4651886987 (N 4651831691 (N 4651829643 (L 4651827595) E) (L 4651884939)) (N 4651893131 (N 4651891083 (L 4651889035) E) (L 4651895179))) (N 4652016011 (N 4651956619 (N 4651954571 (L 4651952523) E) (L 4651958667)) (N 4652020107 (L 4652018059) (L 4652022155)))) (N 4652212619 (N 4652147083 (N 4652083595 (N 4652081547 (L 4652079515) E) (L 4652145047)) (N 4652149131 (L 4652147147) (L 4652210583))) (N 4655894986 (N 4655890890 (N 4652214667 (L 4652212683) E) (L 4655892938)) (N 4655956426 (L 4655897034) (L 4655958474))))) (N 4657994186 (N 4656153034 (N 4656085451 (N 4656024010 (N 4656021962 (L 4655962570) E) (L 4656026058)) (N 4656089546 (L 4656087498) (L 4656150987))) (N 4656280075 (N 4656216523 (N 4656214539 (L 4656214483) E) (L 4656218510)) (N 4656345675 (L 4656345615) (L 4657992138)))) (N 4658250186 (N 4658123210 (N 4658119114 (N 4658057674 (L 4658055626) E) (L 4658121162)) (N 4658186698 (L 4658184650) (L 4658248143))) (N 4658442839 (N 4658313675 (N 4658311703 (L 4658254218) E) (L 4658315658)) (N 4660218314 (L 4660154826) (L 4660220362)))))) (N 4718993867 (N 4716763464 (N 4716697864 (N 4716638536 (N 4660347338 (N 4660345295 (L 4660283850) E) (L 4660410827)) (N 4716642632 (L 4716640584) (L 4716697800))) (N 4716704072 (N 4716699976 (N 4716699912 (L 4716697928) E) (L 4716702024)) (N 4716763336 (L 4716706120) (L 4716763400)))) (N 4716833096 (N 4716828872 (N 4716767560 (N 4716765512 (L 4716765448) E) (L 4716769608)) (N 4716829000 (L 4716828936) (L 4716831048))) (N 4716960072 (N 4716894536 (N 4716894472 (L 4716843403) E) (L 4716896584)) (N 4718862795 (L 4718797259) (L 4718928331))))) (N 4721160655 (N 4720970186 (N 4720902602 (N 4719190475 (N 4719124939 (L 4719059403) E) (L 4719256011)) (N 4720906698 (L 4720904650) (L 4720968138))) (N 4721037770 (N 4721033674 (N 4721031627 (L 4720972234) E) (L 4721035722)) (N 4721099210 (L 4721097163) (L 4721101258)))) (N 4723130826 (N 4721230218 (N 4721226187 (N 4721164746 (L 4721162699) E) (L 4721228235)) (N 4723067338 (L 4723003850) (L 4723069386))) (N 4723261898 (N 4723198410 (N 4723196362 (L 4723132874) E) (L 4723259851)) (N 4723325387 (L 4723323403) (L 4723388939)))))))
private def t11010 : QTree := (N 4788144586 (N 4784003464 (N 4783808904 (N 4727456202 (N 4725420567 (N 4725357007 (N 4725295562 (L 4725293514) E) (L 4725359050)) (N 4727392714 (N 4727390670 (L 4725422539) E) (L 4727454166))) (N 4783806728 (N 4783751560 (N 4783749512 (L 4727519691) E) (L 4783806664)) (N 4783806856 (L 4783806792) (L 4783808840)))) (N 4783874440 (N 4783872264 (N 4783815048 (N 4783813000 (L 4783810952) E) (L 4783872200)) (N 4783872392 (L 4783872328) (L 4783874376))) (N 4783937928 (N 4783937800 (N 4783878536 (L 4783876488) E) (L 4783937864)) (N 4783942024 (L 4783939976) (L 4784003400))))) (N 4786108875 (N 4785981898 (N 4785916362 (N 4785912271 (N 4784069000 (L 4784005512) E) (L 4785914314)) (N 4785977803 (L 4785975759) (L 4785979850))) (N 4786047434 (N 4786043339 (N 4786041295 (L 4786039247) E) (L 4786045386)) (N 4786104783 (L 4786102739) (L 4786106827)))) (N 4786231771 (N 4786170319 (N 4786166239 (N 4786112970 (L 4786110922) E) (L 4786168275)) (N 4786174411 (L 4786172363) (L 4786176458))) (N 4786239947 (N 4786235851 (N 4786233871 (L 4786233807) E) (L 4786237899)) (N 4788079050 (L 4786299407) (L 4788142538)))))) (N 4850981320 (N 4794565066 (N 4790370762 (N 4788335051 (N 4788271563 (N 4788208074 (L 4788206031) E) (L 4788273610)) (N 4790305226 (L 4788337099) (L 4790368719))) (N 4792467914 (N 4792402382 (N 4790434251 (L 4790432267) E) (L 4792465878)) (N 4792531403 (L 4792529431) (L 4794563042)))) (N 4850917832 (N 4850915656 (N 4850915528 (N 4850860488 (L 4794628555) E) (L 4850915592)) (N 4850915784 (L 4850915720) (L 4850917768))) (N 4850926026 (N 4850921928 (N 4850919880 (L 4850919820) E) (L 4850923976)) (N 4850981192 (L 4850981128) (L 4850981256))))) (N 4851114440 (N 4851046856 (N 4850989515 (N 4850985416 (N 4850983368 (L 4850983304) E) (L 4850987464)) (N 4851046728 (L 4850991562) (L 4851046792))) (N 4851055051 (N 4851050952 (N 4851048904 (L 4851048844) E) (L 4851053003)) (N 4851112328 (L 4851057098) (L 4851112392)))) (N 4851186123 (N 4851177928 (N 4851120587 (N 4851118539 (L 4851116491) E) (L 4851122634)) (N 4851182027 (L 4851179979) (L 4851184075))) (N 4851245643 (N 4851243595 (N 4851243467 (L 4851188170) E) (L 4851245515)) (N 4851247691 (L 4851247563) (L 4851249611)))))))
private def t11011 : QTree := (N 6665218379 (N 4918159882 (N 4853340695 (N 4853154250 (N 4853080587 (N 4853015051 (N 4853013015 (L 4851251659) E) (L 4853078551)) (N 4853146123 (N 4853144087 (L 4853088718) E) (L 4853152211))) (N 4853275159 (N 4853217739 (N 4853211659 (L 4853209623) E) (L 4853219786)) (N 4853281227 (L 4853277195) (L 4853283275)))) (N 4918024716 (N 4855380427 (N 4853344843 (N 4853344715 (L 4853342731) E) (L 4853346763)) (N 4857477586 (L 4857475599) (L 4859574750))) (N 4918092300 (N 4918030860 (N 4918028812 (L 4918026764) E) (L 4918032906)) (N 4918096394 (L 4918094348) (L 4918098442))))) (N 6664958283 (N 4920322578 (N 4918295050 (N 4918227466 (N 4918163978 (L 4918161930) E) (L 4918229514)) (N 4920259086 (L 4920195594) (L 4920261130))) (N 4922358282 (N 4920388110 (N 4920326666 (L 4920324618) E) (L 4920390154)) (N 6664956179 (L 6664954131) (L 6664956235)))) (N 6665087251 (N 6665021771 (N 6665019667 (N 6664962379 (L 6664960331) E) (L 6665021715)) (N 6665025867 (L 6665023819) (L 6665085203))) (N 6665152787 (N 6665091403 (N 6665089355 (L 6665087307) E) (L 6665150739)) (N 6665154891 (L 6665152843) (L 6665216275)))))) (N 6730100936 (N 6667383307 (N 6667192715 (N 6667127179 (N 6665283915 (N 6665281811 (L 6665220427) E) (L 6667125131)) (N 6667188623 (L 6667129227) (L 6667190667))) (N 6667319691 (N 6667256203 (N 6667254155 (L 6667194763) E) (L 6667258251)) (N 6667383187 (L 6667321739) (L 6667383243)))) (N 6729969864 (N 6669355411 (N 6669289875 (N 6669228435 (L 6669226387) E) (L 6669291923)) (N 6729965768 (L 6669480467) (L 6729967816))) (N 6730035400 (N 6730031304 (N 6729973960 (L 6729971912) E) (L 6730033352)) (N 6730096840 (L 6730037448) (L 6730098888))))) (N 6732206475 (N 6732128595 (N 6732065103 (N 6730227912 (N 6730164424 (L 6730162376) E) (L 6732063059)) (N 6732067151 (L 6732065163) (L 6732069199))) (N 6732194131 (N 6732132687 (N 6732130699 (L 6732130639) E) (L 6732134739)) (N 6732196235 (L 6732196175) (L 6732198223)))) (N 6732392783 (N 6732325203 (N 6732261771 (N 6732261711 (L 6732259667) E) (L 6732263759)) (N 6732327307 (L 6732327247) (L 6732390739))) (N 6732523915 (N 6732458379 (N 6732456275 (L 6732392843) E) (L 6732521811)) (N 6732587347 (L 6732523979) (L 6732587411)))))))
private def t11100 : QTree := (N 6799305099 (N 6738493898 (N 6734492171 (N 6734240143 (N 6732655051 (N 6732652947 (N 6732652883 (L 6732589515) E) (L 6732654987)) (N 6734236047 (N 6734234007 (L 6732655115) E) (L 6734238095))) (N 6734367119 (N 6734303631 (N 6734301583 (L 6734299535) E) (L 6734365071)) (N 6734430607 (L 6734428559) (L 6734492107)))) (N 6734688907 (N 6734623243 (N 6734557707 (N 6734557643 (L 6734496143) E) (L 6734623183)) (N 6734688779 (L 6734623307) (L 6734688843))) (N 6738428362 (N 6736786011 (N 6736720467 (L 6736589331) E) (L 6736786067)) (N 6738432458 (L 6738430410) (L 6738434506))))) (N 6797146376 (N 6797076680 (N 6738622927 (N 6738559434 (N 6738497994 (L 6738495946) E) (L 6738561482)) (N 6738688459 (L 6738624970) (L 6738690450))) (N 6797140232 (N 6797080840 (N 6797078792 (L 6797076744) E) (L 6797082888)) (N 6797142280 (L 6797142216) (L 6797144328)))) (N 6799178123 (N 6797273352 (N 6797209864 (N 6797207816 (L 6797205768) E) (L 6797271304)) (N 6799174027 (L 6797336840) (L 6799176075))) (N 6799245707 (N 6799241611 (N 6799239563 (L 6799180171) E) (L 6799243659)) (N 6799249803 (L 6799247755) (L 6799251855)))))) (N 6803440074 (N 6799505803 (N 6799376779 (N 6799315339 (N 6799311243 (N 6799309195 (L 6799307147) E) (L 6799313291)) (N 6799372683 (L 6799370635) (L 6799374731))) (N 6799442315 (N 6799438219 (N 6799436171 (L 6799378827) E) (L 6799440267)) (N 6799501707 (L 6799499667) (L 6799503755)))) (N 6799698315 (N 6799630739 (N 6799567243 (N 6799565203 (L 6799507851) E) (L 6799567307)) (N 6799632843 (L 6799632779) (L 6799696275))) (N 6801666511 (N 6801600971 (N 6799698443 (L 6799698379) E) (L 6801601035)) (N 6801732107 (L 6801666571) (L 6801732171))))) (N 6805606858 (N 6803634635 (N 6803507658 (N 6803446218 (N 6803444170 (L 6803442122) E) (L 6803505610)) (N 6803571146 (L 6803509706) (L 6803573194))) (N 6803763731 (N 6803700171 (N 6803698195 (L 6803636682) E) (L 6803702158)) (N 6805541322 (L 6803829331) (L 6805604810)))) (N 6864189768 (N 6805737866 (N 6805731791 (N 6805670346 (L 6805668298) E) (L 6805733834)) (N 6805799306 (L 6805797323) (L 6864187720))) (N 6864251208 (N 6864249160 (N 6864249096 (L 6864191816) E) (L 6864251144)) (N 6864255304 (L 6864253256) (L 6864314632)))))))
private def t11101 : QTree := (N 6933590479 (N 6870682058 (N 6868453834 (N 6866479563 (N 6864380232 (N 6864327051 (N 6864318792 (L 6864316744) E) (L 6864380168)) (N 6866348491 (N 6864445768 (L 6864382280) E) (L 6866414027))) (N 6866739667 (N 6866674135 (N 6866610635 (L 6866545099) E) (L 6866676171)) (N 6866741771 (L 6866741707) (L 6868451786)))) (N 6868648394 (N 6868580811 (N 6868519370 (N 6868517322 (L 6868455882) E) (L 6868521418)) (N 6868584906 (L 6868582858) (L 6868646347))) (N 6868775435 (N 6868711883 (N 6868709899 (L 6868709839) E) (L 6868713866)) (N 6870616522 (L 6870553034) (L 6870680010))))) (N 6931364232 (N 6872906187 (N 6872777166 (N 6870807059 (N 6870745546 (L 6870743503) E) (L 6870809035)) (N 6872840662 (L 6872779210) (L 6872842698))) (N 6931358088 (N 6931357960 (N 6931300744 (L 6931298696) E) (L 6931358024)) (N 6931360136 (L 6931360072) (L 6931362184)))) (N 6931554696 (N 6931427720 (N 6931423624 (N 6931423560 (L 6931423496) E) (L 6931425672)) (N 6931489160 (L 6931489096) (L 6931491208))) (N 6933526987 (N 6933465546 (N 6933463498 (L 6933461455) E) (L 6933524943)) (N 6933531082 (L 6933529034) (L 6933588435)))))) (N 6998471112 (N 6935757258 (N 6933717463 (N 6933653967 (N 6933596618 (N 6933594570 (L 6933592523) E) (L 6933651931)) (N 6933658059 (L 6933656011) (L 6933660106))) (N 6933785099 (N 6933721547 (N 6933719567 (L 6933719503) E) (L 6933723595)) (N 6935691722 (L 6935628234) (L 6935755211)))) (N 6939951562 (N 6937854410 (N 6937788878 (N 6935820747 (L 6935818763) E) (L 6937852370)) (N 6937917899 (L 6937915923) (L 6939949534))) (N 6998466952 (N 6998466824 (N 6998409672 (L 6940015051) E) (L 6998466888)) (N 6998469000 (L 6998467016) (L 6998469064))))) (N 6998665675 (N 6998538699 (N 6998532552 (N 6998532424 (N 6998475210 (L 6998473160) E) (L 6998532488)) (N 6998534600 (L 6998534540) (L 6998536648))) (N 6998602187 (N 6998598088 (N 6998598024 (L 6998540746) E) (L 6998600136)) (N 6998606282 (L 6998604235) (L 6998663624)))) (N 6998733387 (N 6998729291 (N 6998671818 (N 6998669771 (L 6998667723) E) (L 6998729163)) (N 6998731339 (L 6998731211) (L 6998733259))) (N 7000631819 (N 7000566283 (N 7000564243 (L 6998735307) E) (L 7000629779)) (N 7000695315 (L 7000637902) (L 7000697355)))))))
private def t11110 : QTree := (N 8946921867 (N 8879876431 (N 7065713162 (N 7004961242 (N 7000826387 (N 7000762891 (N 7000760851 (L 7000703434) E) (L 7000766923)) (N 7002862095 (N 7000830411 (L 7000828427) E) (L 7002864082))) (N 7065643532 (N 7065580044 (N 7065577996 (L 7065575948) E) (L 7065582090)) (N 7065647626 (L 7065645578) (L 7065711114)))) (N 8879618383 (N 7067871766 (N 7067808270 (N 7067744778 (L 7065778698) E) (L 7067810314)) (N 8879614287 (L 7067873802) (L 8879616335))) (N 8879745359 (N 8879683919 (N 8879681871 (L 8879679823) E) (L 8879690123)) (N 8879810895 (L 8879747407) (L 8879812943))))) (N 8944759048 (N 8881975823 (N 8881848719 (N 8881785231 (N 8881783187 (L 8879876495) E) (L 8881787279)) (N 8881912215 (L 8881850767) (L 8881914255))) (N 8944691464 (N 8944630024 (N 8944627976 (L 8944625928) E) (L 8944632072)) (N 8944695560 (L 8944693512) (L 8944757000)))) (N 8946794891 (N 8946729355 (N 8946725259 (N 8946723215 (L 8944822536) E) (L 8946727307)) (N 8946790795 (L 8946788751) (L 8946792843))) (N 8946858379 (N 8946854287 (N 8946798987 (L 8946796939) E) (L 8946856331)) (N 8946862475 (L 8946860427) (L 8946919823)))))) (N 9011810699 (N 8949215759 (N 8947116431 (N 8946989451 (N 8946985359 (N 8946925963 (L 8946923915) E) (L 8946987403)) (N 8947050895 (L 8946991499) (L 8947052939))) (N 8947184011 (N 8947181967 (N 8947118475 (L 8947116495) E) (L 8947182031)) (N 8949084687 (L 8949084623) (L 8949150223)))) (N 8951183819 (N 8951054794 (N 8950991306 (N 8950989258 (L 8949215823) E) (L 8950993354)) (N 8951118287 (L 8951056842) (L 8951120330))) (N 9011741000 (N 9011736904 (N 9011736840 (L 8951185806) E) (L 9011738952)) (N 9011802440 (L 9011800392) (L 9011804488))))) (N 9018100170 (N 9016005066 (N 9014159823 (N 9011931464 (N 9011867976 (L 9011865928) E) (L 9014094287)) (N 9016000970 (L 9014225359) (L 9016003018))) (N 9016193551 (N 9016129995 (N 9016068554 (L 9016066506) E) (L 9016132042)) (N 9016197514 (L 9016195531) (L 9016259087)))) (N 9078909320 (N 9018292683 (N 9018227151 (N 9018165706 (L 9018163658) E) (L 9018229194)) (N 9078849928 (L 9078847880) (L 9078909256))) (N 9078976904 (N 9078974792 (N 9078913416 (L 9078911368) E) (L 9078974856)) (N 9081010639 (L 9079040392) (L 9081012682)))))))
private def t11111 : QTree := (N 11094471179 (N 9146153419 (N 9085336026 (N 9081205195 (N 9081137623 (N 9081078218 (N 9081076171 (L 9081074127) E) (L 9081080266)) (N 9081143754 (N 9081141707 (L 9081139663) E) (L 9081203155))) (N 9083238863 (N 9083111882 (N 9081268755 (L 9081207243) E) (L 9083175370)) (N 9083302415 (L 9083240906) (L 9083304395)))) (N 9146022344 (N 9146018184 (N 9145958856 (N 9085401547 (L 9085338058) E) (L 9146018120)) (N 9146020236 (L 9146018248) (L 9146020296))) (N 9146087883 (N 9146083784 (N 9146083720 (L 9146024394) E) (L 9146085832)) (N 9146149320 (L 9146089930) (L 9146151371))))) (N 9213131274 (N 9148181007 (N 9146217035 (N 9146214987 (N 9146214859 (L 9146155466) E) (L 9146216907)) (N 9148115471 (L 9146218955) (L 9148121554))) (N 9148314059 (N 9148250571 (N 9148246543 (L 9148187082) E) (L 9148312079)) (N 9213127180 (L 9150347734) (L 9213129228)))) (N 11094339979 (N 9215357454 (N 9213262346 (N 9213196810 (L 9213194762) E) (L 9215293962)) (N 11094276491 (L 11094274443) (L 11094278539))) (N 11094407563 (N 11094346123 (N 11094344075 (L 11094342027) E) (L 11094405515)) (N 11094471051 (L 11094409611) (L 11094471115)))))) (N 11228754443 (N 11163613647 (N 11161514443 (N 11159351624 (N 11159290184 (N 11159288136 (L 11159286088) E) (L 11159294347)) (N 11159417160 (L 11159353672) (L 11161448907))) (N 11161711051 (N 11161645515 (N 11161580043 (L 11161579979) E) (L 11161645579)) (N 11163550154 (L 11161711115) (L 11163552202)))) (N 11228559823 (N 11226399112 (N 11163681162 (N 11163679179 (L 11163615690) E) (L 11226397064)) (N 11226462600 (L 11226460552) (L 11226526088))) (N 11228627402 (N 11228623315 (N 11228563914 (L 11228561866) E) (L 11228625355)) (N 11228688907 (L 11228688847) (L 11228690891))))) (N 11295732235 (N 11293573578 (N 11293508040 (N 11230724554 (N 11230722518 (L 11230659022) E) (L 11230788043)) (N 11293569480 (L 11293569416) (L 11293571528))) (N 11293700683 (N 11293639114 (N 11293637067 (L 11293635016) E) (L 11293700555)) (N 11295666699 (L 11293702603) (L 11295670734)))) (N 13376109007 (N 11360745994 (N 11360678412 (N 11295797771 (L 11295734226) E) (L 11360680458)) (N 13373948296 (L 13373946248) (L 13374011784))) (N 13441122762 (N 13441057224 (N 13376174539 (L 13376111050) E) (L 13441120712)) (N 13508229642 (L 13441186251) (L 15588606408)))))))

private def s2Tree : QTree := (N 2367819912 (N 291781015 (N 156047755 (N 89004299 (N 29835663 t00000 t00001) (N 100880842 t00010 t00011)) (N 223152415 (N 167928266 t00100 t00101) (N 233324942 t00110 t00111))) (N 491073995 (N 361054666 (N 354617416 t01000 t01001) (N 425939402 t01010 t01011)) (N 2235701455 (N 556147147 t01100 t01101) (N 2303072471 t01110 t01111)))) (N 4584583503 (N 2569281864 (N 2439143823 (N 2376741455 t10000 t10001) (N 2504208779 t10010 t10011)) (N 2705791503 (N 2638627274 t10100 t10101) (N 4517476683 t10110 t10111))) (N 6732589451 (N 4725230026 (N 4651825547 t11000 t11001) (N 4851249739 t11010 t11011)) (N 7000701391 (N 6864314696 t11100 t11101) (N 9081014730 t11110 t11111)))))

private theorem t00000_ok : checkTree s2Tree t00000 = true := rfl
private theorem t00001_ok : checkTree s2Tree t00001 = true := rfl
private theorem t00010_ok : checkTree s2Tree t00010 = true := rfl
private theorem t00011_ok : checkTree s2Tree t00011 = true := rfl
private theorem t00100_ok : checkTree s2Tree t00100 = true := rfl
private theorem t00101_ok : checkTree s2Tree t00101 = true := rfl
private theorem t00110_ok : checkTree s2Tree t00110 = true := rfl
private theorem t00111_ok : checkTree s2Tree t00111 = true := rfl
private theorem t01000_ok : checkTree s2Tree t01000 = true := rfl
private theorem t01001_ok : checkTree s2Tree t01001 = true := rfl
private theorem t01010_ok : checkTree s2Tree t01010 = true := rfl
private theorem t01011_ok : checkTree s2Tree t01011 = true := rfl
private theorem t01100_ok : checkTree s2Tree t01100 = true := rfl
private theorem t01101_ok : checkTree s2Tree t01101 = true := rfl
private theorem t01110_ok : checkTree s2Tree t01110 = true := rfl
private theorem t01111_ok : checkTree s2Tree t01111 = true := rfl
private theorem t10000_ok : checkTree s2Tree t10000 = true := rfl
private theorem t10001_ok : checkTree s2Tree t10001 = true := rfl
private theorem t10010_ok : checkTree s2Tree t10010 = true := rfl
private theorem t10011_ok : checkTree s2Tree t10011 = true := rfl
private theorem t10100_ok : checkTree s2Tree t10100 = true := rfl
private theorem t10101_ok : checkTree s2Tree t10101 = true := rfl
private theorem t10110_ok : checkTree s2Tree t10110 = true := rfl
private theorem t10111_ok : checkTree s2Tree t10111 = true := rfl
private theorem t11000_ok : checkTree s2Tree t11000 = true := rfl
private theorem t11001_ok : checkTree s2Tree t11001 = true := rfl
private theorem t11010_ok : checkTree s2Tree t11010 = true := rfl
private theorem t11011_ok : checkTree s2Tree t11011 = true := rfl
private theorem t11100_ok : checkTree s2Tree t11100 = true := rfl
private theorem t11101_ok : checkTree s2Tree t11101 = true := rfl
private theorem t11110_ok : checkTree s2Tree t11110 = true := rfl
private theorem t11111_ok : checkTree s2Tree t11111 = true := rfl

private theorem p0_ok : checkNode s2Tree 2367819912 = true := rfl
private theorem p1_ok : checkNode s2Tree 291781015 = true := rfl
private theorem p2_ok : checkNode s2Tree 156047755 = true := rfl
private theorem p3_ok : checkNode s2Tree 89004299 = true := rfl
private theorem p4_ok : checkNode s2Tree 29835663 = true := rfl
private theorem p5_ok : checkNode s2Tree 100880842 = true := rfl
private theorem p6_ok : checkNode s2Tree 223152415 = true := rfl
private theorem p7_ok : checkNode s2Tree 167928266 = true := rfl
private theorem p8_ok : checkNode s2Tree 233324942 = true := rfl
private theorem p9_ok : checkNode s2Tree 491073995 = true := rfl
private theorem p10_ok : checkNode s2Tree 361054666 = true := rfl
private theorem p11_ok : checkNode s2Tree 354617416 = true := rfl
private theorem p12_ok : checkNode s2Tree 425939402 = true := rfl
private theorem p13_ok : checkNode s2Tree 2235701455 = true := rfl
private theorem p14_ok : checkNode s2Tree 556147147 = true := rfl
private theorem p15_ok : checkNode s2Tree 2303072471 = true := rfl
private theorem p16_ok : checkNode s2Tree 4584583503 = true := rfl
private theorem p17_ok : checkNode s2Tree 2569281864 = true := rfl
private theorem p18_ok : checkNode s2Tree 2439143823 = true := rfl
private theorem p19_ok : checkNode s2Tree 2376741455 = true := rfl
private theorem p20_ok : checkNode s2Tree 2504208779 = true := rfl
private theorem p21_ok : checkNode s2Tree 2705791503 = true := rfl
private theorem p22_ok : checkNode s2Tree 2638627274 = true := rfl
private theorem p23_ok : checkNode s2Tree 4517476683 = true := rfl
private theorem p24_ok : checkNode s2Tree 6732589451 = true := rfl
private theorem p25_ok : checkNode s2Tree 4725230026 = true := rfl
private theorem p26_ok : checkNode s2Tree 4651825547 = true := rfl
private theorem p27_ok : checkNode s2Tree 4851249739 = true := rfl
private theorem p28_ok : checkNode s2Tree 7000701391 = true := rfl
private theorem p29_ok : checkNode s2Tree 6864314696 = true := rfl
private theorem p30_ok : checkNode s2Tree 9081014730 = true := rfl

private lemma checkTree_N {t : QTree} {kv : ℕ} {l r : QTree}
    (hk : checkNode t kv = true) (hl : checkTree t l = true) (hr : checkTree t r = true) :
    checkTree t (N kv l r) = true := by
  simp only [checkTree, hk, hl, hr, Bool.and_self]

private lemma loopNat_succ {n : ℕ} {f : ℕ → Bool}
    (h1 : f (n + 1) = true) (h2 : loopNat n f = true) : loopNat (n + 1) f = true := by
  simp only [loopNat, h1, h2, Bool.and_self]

private theorem s2Tree_ok : checkTree s2Tree s2Tree = true :=
  (checkTree_N p0_ok (checkTree_N p1_ok (checkTree_N p2_ok (checkTree_N p3_ok (checkTree_N p4_ok t00000_ok t00001_ok) (checkTree_N p5_ok t00010_ok t00011_ok)) (checkTree_N p6_ok (checkTree_N p7_ok t00100_ok t00101_ok) (checkTree_N p8_ok t00110_ok t00111_ok))) (checkTree_N p9_ok (checkTree_N p10_ok (checkTree_N p11_ok t01000_ok t01001_ok) (checkTree_N p12_ok t01010_ok t01011_ok)) (checkTree_N p13_ok (checkTree_N p14_ok t01100_ok t01101_ok) (checkTree_N p15_ok t01110_ok t01111_ok)))) (checkTree_N p16_ok (checkTree_N p17_ok (checkTree_N p18_ok (checkTree_N p19_ok t10000_ok t10001_ok) (checkTree_N p20_ok t10010_ok t10011_ok)) (checkTree_N p21_ok (checkTree_N p22_ok t10100_ok t10101_ok) (checkTree_N p23_ok t10110_ok t10111_ok))) (checkTree_N p24_ok (checkTree_N p25_ok (checkTree_N p26_ok t11000_ok t11001_ok) (checkTree_N p27_ok t11010_ok t11011_ok)) (checkTree_N p28_ok (checkTree_N p29_ok t11100_ok t11101_ok) (checkTree_N p30_ok t11110_ok t11111_ok)))))

private theorem acyc_k0_ok : checkAcycK0All s2Tree = true := rfl

private theorem acyc_k2_1_0_ok : checkAcycK2AD s2Tree 1 0 = true := rfl
private theorem acyc_k2_1_1_ok : checkAcycK2AD s2Tree 1 1 = true := rfl
private theorem acyc_k2_1_2_ok : checkAcycK2AD s2Tree 1 2 = true := rfl
private theorem acyc_k2_1_3_ok : checkAcycK2AD s2Tree 1 3 = true := rfl
private theorem acyc_k2_1_4_ok : checkAcycK2AD s2Tree 1 4 = true := rfl
private theorem acyc_k2_1_5_ok : checkAcycK2AD s2Tree 1 5 = true := rfl
private theorem acyc_k2_1_6_ok : checkAcycK2AD s2Tree 1 6 = true := rfl
private theorem acyc_k2_1_7_ok : checkAcycK2AD s2Tree 1 7 = true := rfl
private theorem acyc_k2_1_8_ok : checkAcycK2AD s2Tree 1 8 = true := rfl
private theorem acyc_k2_1_ok : checkAcycK2A s2Tree 1 = true :=
  (loopNat_succ acyc_k2_1_8_ok (loopNat_succ acyc_k2_1_7_ok (loopNat_succ acyc_k2_1_6_ok (loopNat_succ acyc_k2_1_5_ok (loopNat_succ acyc_k2_1_4_ok (loopNat_succ acyc_k2_1_3_ok (loopNat_succ acyc_k2_1_2_ok (loopNat_succ acyc_k2_1_1_ok acyc_k2_1_0_ok))))))))
private theorem acyc_k2_2_ok : checkAcycK2A s2Tree 2 = true := rfl
private theorem acyc_k2_3_ok : checkAcycK2A s2Tree 3 = true := rfl
private theorem acyc_k2_4_ok : checkAcycK2A s2Tree 4 = true := rfl
private theorem acyc_k2_5_ok : checkAcycK2A s2Tree 5 = true := rfl
private theorem acyc_k2_6_ok : checkAcycK2A s2Tree 6 = true := rfl
private theorem acyc_k2_7_ok : checkAcycK2A s2Tree 7 = true := rfl
private theorem acyc_k2_8_ok : checkAcycK2A s2Tree 8 = true := rfl

private theorem acyc_k2_all : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK2A s2Tree a = true := by
  intro a h1 h8
  have hc : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact acyc_k2_1_ok
  · exact acyc_k2_2_ok
  · exact acyc_k2_3_ok
  · exact acyc_k2_4_ok
  · exact acyc_k2_5_ok
  · exact acyc_k2_6_ok
  · exact acyc_k2_7_ok
  · exact acyc_k2_8_ok

private theorem acyc_k3_1_0_ok : checkAcycK3AE s2Tree 1 0 = true := rfl
private theorem acyc_k3_1_1_ok : checkAcycK3AE s2Tree 1 1 = true := rfl
private theorem acyc_k3_1_2_ok : checkAcycK3AE s2Tree 1 2 = true := rfl
private theorem acyc_k3_1_3_ok : checkAcycK3AE s2Tree 1 3 = true := rfl
private theorem acyc_k3_1_4_ok : checkAcycK3AE s2Tree 1 4 = true := rfl
private theorem acyc_k3_1_5_ok : checkAcycK3AE s2Tree 1 5 = true := rfl
private theorem acyc_k3_1_6_ok : checkAcycK3AE s2Tree 1 6 = true := rfl
private theorem acyc_k3_1_7_ok : checkAcycK3AE s2Tree 1 7 = true := rfl
private theorem acyc_k3_1_8_ok : checkAcycK3AE s2Tree 1 8 = true := rfl
private theorem acyc_k3_1_ok : checkAcycK3A s2Tree 1 = true :=
  (loopNat_succ acyc_k3_1_8_ok (loopNat_succ acyc_k3_1_7_ok (loopNat_succ acyc_k3_1_6_ok (loopNat_succ acyc_k3_1_5_ok (loopNat_succ acyc_k3_1_4_ok (loopNat_succ acyc_k3_1_3_ok (loopNat_succ acyc_k3_1_2_ok (loopNat_succ acyc_k3_1_1_ok acyc_k3_1_0_ok))))))))
private theorem acyc_k3_2_ok : checkAcycK3A s2Tree 2 = true := rfl
private theorem acyc_k3_3_ok : checkAcycK3A s2Tree 3 = true := rfl
private theorem acyc_k3_4_ok : checkAcycK3A s2Tree 4 = true := rfl
private theorem acyc_k3_5_ok : checkAcycK3A s2Tree 5 = true := rfl
private theorem acyc_k3_6_ok : checkAcycK3A s2Tree 6 = true := rfl
private theorem acyc_k3_7_ok : checkAcycK3A s2Tree 7 = true := rfl
private theorem acyc_k3_8_ok : checkAcycK3A s2Tree 8 = true := rfl

private theorem acyc_k3_all : ∀ a, 1 ≤ a → a ≤ 8 → checkAcycK3A s2Tree a = true := by
  intro a h1 h8
  have hc : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact acyc_k3_1_ok
  · exact acyc_k3_2_ok
  · exact acyc_k3_3_ok
  · exact acyc_k3_4_ok
  · exact acyc_k3_5_ok
  · exact acyc_k3_6_ok
  · exact acyc_k3_7_ok
  · exact acyc_k3_8_ok

theorem solution_aux : OMA.R_arxiv_2610_36179_R1.H1 :=
  main_of_cert s2Tree_ok acyc_k0_ok acyc_k2_all acyc_k3_all

end OMA.QuiverH1

theorem OMA.solution : OMA.R_arxiv_2610_36179_R1.H1 :=
  OMA.QuiverH1.solution_aux

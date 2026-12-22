import OMAReductions.R_oeis_a127081_R1_H2_R1

/-!
# The 144,855-point Leech lattice half-shell in dimension 24

We prove `OMA.R_oeis_a127081_R1_H2_R1.H1`: there exists an explicit family of `144855`
integer vectors `x : Fin 144855 -> Fin 24 -> Int` satisfying `0 <= x i 0 + x i 1`,
`sum_j (x i j)^2 = 32`, and `32 <= sum_l (x i l - x j l)^2` for all `i != j`.

Construction (adapting our verified extended binary Golay code and Leech lattice proof):
1. Construct the extended binary Golay code `G_24 = [I_12 | A]` and verify via kernel
   reduction that every codeword has weight divisible by `4`, every nonzero codeword has
   weight `>= 8`, and the `759` octads split by `(a 0, a 1)` as `(330, 176, 176, 77)`.
2. Define the Leech lattice `Lambda_24 <= Z^24`, prove subtraction closure, and prove
   every nonzero lattice vector has squared Euclidean norm `>= 32`.
3. Assemble the three disjoint minimal-vector shapes in the half-space `v 0 + v 1 >= 0`:
   Shape A (`72,160` vectors of type `(+-2)^8 0^16` on octads),
   Shape B (`1,015` vectors of type `(+-4)^2 0^22`),
   Shape C (`71,680` vectors of type `(+-3)^1 (+-1)^23`),
   totalling `72160 + 1015 + 71680 = 144855` distinct minimal Leech lattice vectors.
-/

namespace OMA.P_oeis_a127081_R1_H2_R1_H1

open Classical

private structure B12 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  deriving DecidableEq

private def B12.zero : B12 :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩

private def B12.ones : B12 :=
  ⟨true, true, true, true, true, true, true, true, true, true, true, true⟩

private def B12.xor (u v : B12) : B12 :=
  ⟨Bool.xor u.b0 v.b0, Bool.xor u.b1 v.b1, Bool.xor u.b2 v.b2, Bool.xor u.b3 v.b3,
   Bool.xor u.b4 v.b4, Bool.xor u.b5 v.b5, Bool.xor u.b6 v.b6, Bool.xor u.b7 v.b7,
   Bool.xor u.b8 v.b8, Bool.xor u.b9 v.b9, Bool.xor u.b10 v.b10, Bool.xor u.b11 v.b11⟩

private def B12.get (v : B12) (i : Fin 12) : Bool :=
  match i.val with
  | 0 => v.b0
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | 4 => v.b4
  | 5 => v.b5
  | 6 => v.b6
  | 7 => v.b7
  | 8 => v.b8
  | 9 => v.b9
  | 10 => v.b10
  | _ => v.b11

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def B12.wt (v : B12) : ℕ :=
  b2n v.b0 + b2n v.b1 + b2n v.b2 + b2n v.b3 + b2n v.b4 + b2n v.b5 +
  b2n v.b6 + b2n v.b7 + b2n v.b8 + b2n v.b9 + b2n v.b10 + b2n v.b11

private lemma B12.xor_zero_left (v : B12) : B12.zero.xor v = v := by
  cases v; simp [B12.zero, B12.xor]

private lemma B12.xor_zero_right (v : B12) : v.xor B12.zero = v := by
  cases v; simp [B12.zero, B12.xor]

private lemma B12.xor_comm (u v : B12) : u.xor v = v.xor u := by
  cases u; cases v; simp only [B12.xor, Bool.xor_comm]

private lemma B12.xor_assoc (u v w : B12) : (u.xor v).xor w = u.xor (v.xor w) := by
  cases u; cases v; cases w; simp only [B12.xor, Bool.xor_assoc]

private lemma B12.xor_self (v : B12) : v.xor v = B12.zero := by
  cases v; simp [B12.zero, B12.xor]

private lemma B12.get_xor (u v : B12) (i : Fin 12) :
    (u.xor v).get i = Bool.xor (u.get i) (v.get i) := by
  fin_cases i <;> rfl

private lemma B12.get_ones (i : Fin 12) : B12.ones.get i = true := by
  fin_cases i <;> rfl

private lemma B12.wt_eq_sum (v : B12) : v.wt = ∑ i : Fin 12, b2n (v.get i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [B12.wt, B12.get, Fin.val_succ, Fin.coe_ofNat_eq_mod]
  omega

private def golayRow : Fin 12 → B12
  | ⟨0, _⟩  => ⟨false, true, true, true, true, true, true, true, true, true, true, true⟩
  | ⟨1, _⟩  => ⟨true, true, false, true, false, false, false, true, true, true, false, true⟩
  | ⟨2, _⟩  => ⟨true, true, true, false, true, false, false, false, true, true, true, false⟩
  | ⟨3, _⟩  => ⟨true, false, true, true, false, true, false, false, false, true, true, true⟩
  | ⟨4, _⟩  => ⟨true, true, false, true, true, false, true, false, false, false, true, true⟩
  | ⟨5, _⟩  => ⟨true, true, true, false, true, true, false, true, false, false, false, true⟩
  | ⟨6, _⟩  => ⟨true, true, true, true, false, true, true, false, true, false, false, false⟩
  | ⟨7, _⟩  => ⟨true, false, true, true, true, false, true, true, false, true, false, false⟩
  | ⟨8, _⟩  => ⟨true, false, false, true, true, true, false, true, true, false, true, false⟩
  | ⟨9, _⟩  => ⟨true, false, false, false, true, true, true, false, true, true, false, true⟩
  | ⟨10, _⟩ => ⟨true, true, false, false, false, true, true, true, false, true, true, false⟩
  | _       => ⟨true, false, true, false, false, false, true, true, true, false, true, true⟩

private def foldRows : (k : ℕ) → k ≤ 12 → (Fin 12 → Bool) → B12 → B12
  | 0, _, _, r => r
  | k + 1, hk, a, r =>
    let r' := if a ⟨k, by omega⟩ then r.xor (golayRow ⟨k, by omega⟩) else r
    foldRows k (by omega) a r'

private lemma foldRows_xor (k : ℕ) (hk : k ≤ 12) (a b : Fin 12 → Bool) (r1 r2 : B12) :
    foldRows k hk (fun i => Bool.xor (a i) (b i)) (r1.xor r2) =
      (foldRows k hk a r1).xor (foldRows k hk b r2) := by
  induction k generalizing r1 r2 with
  | zero => rfl
  | succ k ih =>
    simp only [foldRows]
    have hstep :
        (if Bool.xor (a ⟨k, by omega⟩) (b ⟨k, by omega⟩) then
          (r1.xor r2).xor (golayRow ⟨k, by omega⟩)
        else r1.xor r2) =
        (if a ⟨k, by omega⟩ then r1.xor (golayRow ⟨k, by omega⟩) else r1).xor
          (if b ⟨k, by omega⟩ then r2.xor (golayRow ⟨k, by omega⟩) else r2) := by
      cases a ⟨k, by omega⟩ <;> cases b ⟨k, by omega⟩ <;> simp only [Bool.xor_false,
        Bool.false_xor, Bool.xor_self, ↓reduceIte, Bool.false_eq_true]
      · rw [B12.xor_assoc]
      · rw [B12.xor_assoc, B12.xor_comm r2 (golayRow ⟨k, by omega⟩), ← B12.xor_assoc]
      · rw [B12.xor_assoc, ← B12.xor_assoc (golayRow ⟨k, by omega⟩),
            B12.xor_comm (golayRow ⟨k, by omega⟩) r2, B12.xor_assoc r2,
            B12.xor_self, B12.xor_zero_right]
    rw [hstep]
    exact ih (by omega) _ _

private lemma foldRows_congr (k : ℕ) (hk : k ≤ 12) (a b : Fin 12 → Bool) (r : B12)
    (h : ∀ i : Fin 12, i.val < k → a i = b i) :
    foldRows k hk a r = foldRows k hk b r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [foldRows]
    rw [h ⟨k, by omega⟩ (Nat.lt_succ_self k)]
    exact ih (by omega) _ fun i hi => h i (by omega)

private lemma foldRows_step_comm (k : ℕ) (hk : k ≤ 12) (a : Fin 12 → Bool) (r s : B12) :
    foldRows k hk a (r.xor s) = (foldRows k hk a r).xor s := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [foldRows]
    cases a ⟨k, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) r
    · simp only [↓reduceIte]
      rw [B12.xor_assoc, B12.xor_comm s (golayRow ⟨k, by omega⟩), ← B12.xor_assoc]
      exact ih (by omega) (r.xor (golayRow ⟨k, by omega⟩))

private def golayParity (a : Fin 12 → Bool) : B12 :=
  foldRows 12 le_rfl a B12.zero

private def golay (a : Fin 12 → Bool) (k : Fin 24) : Bool :=
  if h : k.val < 12 then a ⟨k.val, h⟩
  else (golayParity a).get ⟨k.val - 12, by omega⟩

private lemma golay_xor (a b : Fin 12 → Bool) (k : Fin 24) :
    golay (fun i => Bool.xor (a i) (b i)) k = Bool.xor (golay a k) (golay b k) := by
  unfold golay
  split_ifs with h
  · rfl
  · have hp : golayParity (fun i => Bool.xor (a i) (b i)) =
        (golayParity a).xor (golayParity b) := by
      unfold golayParity
      have := foldRows_xor 12 le_rfl a b B12.zero B12.zero
      rwa [B12.xor_zero_left] at this
    rw [hp, B12.get_xor]

private lemma golayParity_ones : golayParity (fun _ => true) = B12.ones := by decide

private lemma golay_ones (k : Fin 24) : golay (fun _ => true) k = true := by
  unfold golay
  split_ifs with h
  · rfl
  · rw [golayParity_ones, B12.get_ones]

private lemma golayParity_zero : golayParity (fun _ => false) = B12.zero := by decide

private lemma golay_zero (k : Fin 24) : golay (fun _ => false) k = false := by
  unfold golay
  split_ifs with h
  · rfl
  · rw [golayParity_zero]
    fin_cases k <;> simp_all [B12.zero, B12.get]

private lemma golay_injective : Function.Injective golay := by
  intro a b hab
  funext i
  have h := congrFun hab ⟨i.val, by omega⟩
  simp only [golay, i.isLt, ↓reduceDIte] at h
  exact h

private def wtL : (k : ℕ) → k ≤ 12 → (Fin 12 → Bool) → ℕ
  | 0, _, _ => 0
  | k + 1, hk, a => b2n (a ⟨k, by omega⟩) + wtL k (by omega) a

private lemma wtL_congr (k : ℕ) (hk : k ≤ 12) (a b : Fin 12 → Bool)
    (h : ∀ i : Fin 12, i.val < k → a i = b i) :
    wtL k hk a = wtL k hk b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wtL]
    rw [h ⟨k, by omega⟩ (Nat.lt_succ_self k), ih (by omega) fun i hi => h i (by omega)]

private def wt24 (c : Fin 24 → Bool) : ℕ :=
  ∑ k : Fin 24, b2n (c k)

private lemma wtL_eq_sum (a : Fin 12 → Bool) :
    wtL 12 le_rfl a = ∑ i : Fin 12, b2n (a i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [wtL, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change b2n (a 11) + (b2n (a 10) + (b2n (a 9) + (b2n (a 8) + (b2n (a 7) + (b2n (a 6) +
    (b2n (a 5) + (b2n (a 4) + (b2n (a 3) + (b2n (a 2) + (b2n (a 1) + (b2n (a 0) + 0))))))))))) =
    b2n (a 0) + (b2n (a 1) + (b2n (a 2) + (b2n (a 3) + (b2n (a 4) + (b2n (a 5) +
    (b2n (a 6) + (b2n (a 7) + (b2n (a 8) + (b2n (a 9) + (b2n (a 10) + b2n (a 11)))))))))))
  omega

private lemma wt24_golay (a : Fin 12 → Bool) :
    wt24 (golay a) = wtL 12 le_rfl a + (golayParity a).wt := by
  rw [wt24, wtL_eq_sum, B12.wt_eq_sum]
  let e : Fin 12 ⊕ Fin 12 ≃ Fin 24 :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨j.val + 12, by omega⟩)
      invFun := fun k => if h : k.val < 12 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 12, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [i.isLt]
        | inr j =>
          have hnot : ¬ (j.val + 12 < 12) := by omega
          simp [hnot]
      right_inv := fun k => by
        by_cases h : k.val < 12
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin 12, b2n (golay a (e (Sum.inl i)))) = ∑ i : Fin 12, b2n (a i) :=
    Finset.sum_congr rfl fun i _ => by simp [e, golay, i.isLt]
  have h2 : (∑ j : Fin 12, b2n (golay a (e (Sum.inr j)))) = ∑ j : Fin 12, b2n ((golayParity a).get j) :=
    Finset.sum_congr rfl fun j _ => by
      have hnot : ¬ (j.val + 12 < 12) := by omega
      simp [e, golay, hnot]
  rw [h1, h2]

-- Kernel verification of Golay weights (4 | wt, min weight >= 8) and (a 0, a 1) octad counts

private def checkTree : (k : ℕ) → k ≤ 12 → ℕ → B12 → Bool
  | 0, _, wAcc, r =>
    let w := wAcc + r.wt
    (w % 4 == 0) && (wAcc == 0 || 8 <= w)
  | k + 1, hk, wAcc, r =>
    checkTree k (by omega) wAcc r &&
    checkTree k (by omega) (wAcc + 1) (r.xor (golayRow ⟨k, by omega⟩))

private lemma checkTree_kernel : checkTree 12 le_rfl 0 B12.zero = true := by
  decide +kernel

private lemma checkTree_sound (k : ℕ) (hk : k ≤ 12) (wAcc : ℕ) (r : B12)
    (h : checkTree k hk wAcc r = true) (a : Fin 12 → Bool) :
    let w := wAcc + wtL k hk a + (foldRows k hk a r).wt
    w % 4 = 0 ∧ (wAcc + wtL k hk a = 0 ∨ 8 ≤ w) := by
  induction k generalizing wAcc r with
  | zero =>
    simp only [checkTree, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simpa [wtL, foldRows] using h
  | succ k ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    simp only [wtL, foldRows]
    cases ha : a ⟨k, by omega⟩
    · simp only [b2n, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih (by omega) wAcc r h.1
    · simp only [b2n, ↓reduceIte]
      have hres := ih (by omega) (wAcc + 1) (r.xor (golayRow ⟨k, by omega⟩)) h.2
      have heq : wAcc + (1 + wtL k (by omega) a) = wAcc + 1 + wtL k (by omega) a := by omega
      rwa [heq]

private lemma golay_wt_mod4 (a : Fin 12 → Bool) : wt24 (golay a) % 4 = 0 := by
  have h := checkTree_sound 12 le_rfl 0 B12.zero checkTree_kernel a
  simpa [wt24_golay, golayParity] using h.1

private lemma golay_wt_ge_eight (a : Fin 12 → Bool) (hne : ∃ i, a i = true) :
    8 ≤ wt24 (golay a) := by
  have h := checkTree_sound 12 le_rfl 0 B12.zero checkTree_kernel a
  simp only [zero_add] at h
  rcases h.2 with hz | h8
  · exfalso
    obtain ⟨i, hi⟩ := hne
    rw [wtL_eq_sum] at hz
    have hle : b2n (a i) ≤ ∑ j : Fin 12, b2n (a j) :=
      Finset.single_le_sum (f := fun j => b2n (a j)) (fun j _ => Nat.zero_le (b2n (a j))) (Finset.mem_univ i)
    have h1 : b2n (a i) = 1 := by simp [hi, b2n]
    omega
  · simpa [wt24_golay, golayParity] using h8

-- Exact (a 0, a 1) octad counts and fiber counts over Fin 12 → Bool

private def tailZeroFrom2 (k : ℕ) (b0 b1 : Bool) : Finset (Fin 12 → Bool) :=
  Finset.univ.filter fun a => a 0 = b0 ∧ a 1 = b1 ∧ ∀ i : Fin 12, k ≤ i.val → a i = false

private lemma tailZeroFrom2_twelve (b0 b1 : Bool) :
    tailZeroFrom2 12 b0 b1 = Finset.univ.filter fun a => a 0 = b0 ∧ a 1 = b1 := by
  ext a
  simp only [tailZeroFrom2, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h0, h1, _⟩ => ⟨h0, h1⟩, fun ⟨h0, h1⟩ => ⟨h0, h1, fun i hi => absurd hi (by omega)⟩⟩

private lemma tailZeroFrom2_two (b0 b1 : Bool) :
    tailZeroFrom2 2 b0 b1 =
      {fun i : Fin 12 => if i.val = 0 then b0 else if i.val = 1 then b1 else false} := by
  ext a
  simp only [tailZeroFrom2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1, hrest⟩
    funext i
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0; subst this; simpa using h0
    · by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; simpa using h1
      · simp [hi0, hi1, hrest i (by omega)]
  · intro heq
    subst heq
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    simp [h0, h1]

private lemma sum_tailZeroFrom2_succ (k : ℕ) (hk2 : 2 ≤ k) (hk12 : k < 12) (b0 b1 : Bool)
    (F : (Fin 12 → Bool) → ℕ) :
    ∑ a ∈ tailZeroFrom2 (k + 1) b0 b1, F a =
      (∑ a ∈ tailZeroFrom2 k b0 b1, F a) +
      (∑ a ∈ tailZeroFrom2 k b0 b1, F (Function.update a ⟨k, hk12⟩ true)) := by
  let idx : Fin 12 := ⟨k, hk12⟩
  let S0 := tailZeroFrom2 k b0 b1
  let S1 := S0.image (fun a => Function.update a idx true)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro a ha0 ha1
    rw [Finset.mem_image] at ha1
    obtain ⟨a', _, rfl⟩ := ha1
    simp only [S0, tailZeroFrom2, Finset.mem_filter, Finset.mem_univ, true_and] at ha0
    have := ha0.2.2 idx le_rfl
    simp [idx] at this
  have hunion : tailZeroFrom2 (k + 1) b0 b1 = S0 ∪ S1 := by
    ext a
    simp only [S0, S1, tailZeroFrom2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro ⟨h0, h1, hrest⟩
      cases hak : a idx
      · left
        refine ⟨h0, h1, fun i hi => ?_⟩
        by_cases hik : i.val = k
        · have : i = idx := Fin.ext hik; rw [this, hak]
        · exact hrest i (by omega)
      · right
        refine ⟨Function.update a idx false, ⟨?_, ?_, ?_⟩, ?_⟩
        · have hne : (0 : Fin 12) ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
          simp [hne, h0]
        · have hne : (1 : Fin 12) ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
          simp [hne, h1]
        · intro i hi
          by_cases hik : i = idx
          · simp [hik]
          · have hv : i.val ≠ k := fun h => hik (Fin.ext h)
            simp [hik, hrest i (by omega)]
        · ext i
          by_cases hik : i = idx
          · subst hik; simp [hak]
          · simp [hik]
    · rintro (⟨h0, h1, hrest⟩ | ⟨a', ⟨h0, h1, hrest⟩, rfl⟩)
      · exact ⟨h0, h1, fun i hi => hrest i (by omega)⟩
      · have hne0 : (0 : Fin 12) ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
        have hne1 : (1 : Fin 12) ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
        refine ⟨by simp [hne0, h0], by simp [hne1, h1], fun i hi => ?_⟩
        have hnei : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
        simp [hnei, hrest i (by omega)]
  have hinj : Set.InjOn (fun a => Function.update a idx true) (S0 : Set (Fin 12 → Bool)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S0, tailZeroFrom2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    funext i
    by_cases hik : i = idx
    · subst hik; rw [ha.2.2 idx le_rfl, hb.2.2 idx le_rfl]
    · have := congrFun hab i; simpa [hik] using this
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj]

private lemma card_tailZeroFrom2 (k : ℕ) (hk2 : 2 ≤ k) (hk12 : k ≤ 12) (b0 b1 : Bool) :
    (tailZeroFrom2 k b0 b1).card = 2 ^ (k - 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      simp [tailZeroFrom2_two]
    · have hk2' : 2 ≤ k := by omega
      have hsum := sum_tailZeroFrom2_succ k hk2' (by omega) b0 b1 (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      rw [hsum, ih hk2' (by omega)]
      have heq : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [heq, pow_succ]
      omega

private lemma card_pair01 (b0 b1 : Bool) :
    (Finset.univ.filter fun a : Fin 12 → Bool => a 0 = b0 ∧ a 1 = b1).card = 1024 := by
  rw [← tailZeroFrom2_twelve, card_tailZeroFrom2 12 (by decide) le_rfl b0 b1]
  norm_num

private def countOctTail : (k : ℕ) → 2 ≤ k → k ≤ 12 → ℕ → B12 → ℕ
  | 0, hk, _, _, _ => absurd hk (by decide)
  | 1, hk, _, _, _ => absurd hk (by decide)
  | 2, _, _, wAcc, r => if wAcc + r.wt == 8 then 1 else 0
  | k + 3, _, hk12, wAcc, r =>
    countOctTail (k + 2) (by omega) (by omega) wAcc r +
    countOctTail (k + 2) (by omega) (by omega) (wAcc + 1) (r.xor (golayRow ⟨k + 2, by omega⟩))

private lemma countOctTail_succ (k : ℕ) (hk2 : 2 ≤ k) (hk12 : k + 1 ≤ 12) (wAcc : ℕ) (r : B12) :
    countOctTail (k + 1) (by omega) hk12 wAcc r =
      countOctTail k hk2 (by omega) wAcc r +
      countOctTail k hk2 (by omega) (wAcc + 1) (r.xor (golayRow ⟨k, by omega⟩)) := by
  rcases k with _ | _ | m
  · omega
  · omega
  · rfl

private lemma countOctTail_eq (k : ℕ) (hk2 : 2 ≤ k) (hk12 : k ≤ 12) (b0 b1 : Bool)
    (wAcc : ℕ) (r : B12) :
    (∑ a ∈ tailZeroFrom2 k b0 b1,
      if wAcc + wtL k hk12 a + (foldRows k hk12 a r).wt = 8 then 1 else 0) =
    countOctTail k hk2 hk12
      (wAcc + b2n b0 + b2n b1)
      ((if b1 then r.xor (golayRow ⟨1, by decide⟩) else r).xor
        (if b0 then golayRow ⟨0, by decide⟩ else B12.zero)) := by
  induction k generalizing wAcc r with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · rw [sum_tailZeroFrom2_succ k hk (by omega) b0 b1]
      have hleft :
          (∑ a ∈ tailZeroFrom2 k b0 b1,
            if wAcc + wtL (k + 1) hk12 a + (foldRows (k + 1) hk12 a r).wt = 8 then 1 else 0) =
          (∑ a ∈ tailZeroFrom2 k b0 b1,
            if wAcc + wtL k (by omega) a + (foldRows k (by omega) a r).wt = 8 then 1 else 0) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [tailZeroFrom2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hak : a ⟨k, by omega⟩ = false := ha.2.2 ⟨k, by omega⟩ le_rfl
        simp [wtL, foldRows, hak, b2n]
      have hright :
          (∑ a ∈ tailZeroFrom2 k b0 b1,
            if wAcc + wtL (k + 1) hk12 (Function.update a ⟨k, by omega⟩ true) +
                (foldRows (k + 1) hk12 (Function.update a ⟨k, by omega⟩ true) r).wt = 8
            then 1 else 0) =
          (∑ a ∈ tailZeroFrom2 k b0 b1,
            if (wAcc + 1) + wtL k (by omega) a +
                (foldRows k (by omega) a (r.xor (golayRow ⟨k, by omega⟩))).wt = 8
            then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [wtL, foldRows, Function.update_self, ↓reduceIte, b2n]
        have hwtc : wtL k (by omega) (Function.update a ⟨k, by omega⟩ true) =
            wtL k (by omega) a :=
          wtL_congr k (by omega) _ _ fun i hi => by
            have hne : i ≠ ⟨k, by omega⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hne]
        have hfc : foldRows k (by omega) (Function.update a ⟨k, by omega⟩ true)
              (r.xor (golayRow ⟨k, by omega⟩)) =
            foldRows k (by omega) a (r.xor (golayRow ⟨k, by omega⟩)) :=
          foldRows_congr k (by omega) _ _ _ fun i hi => by
            have hne : i ≠ ⟨k, by omega⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hne]
        rw [hwtc, hfc]
        have heq : wAcc + (1 + wtL k (by omega) a) = (wAcc + 1) + wtL k (by omega) a := by omega
        rw [heq]
      rw [hleft, hright, ih hk (by omega) wAcc r, ih hk (by omega) (wAcc + 1) (r.xor (golayRow ⟨k, by omega⟩))]
      rw [countOctTail_succ k hk hk12]
      congr 1
      have hw : wAcc + 1 + b2n b0 + b2n b1 = wAcc + b2n b0 + b2n b1 + 1 := by omega
      rw [hw]
      congr 1
      cases b0 <;> cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true, B12.xor_zero_right]
      · rw [B12.xor_assoc, B12.xor_comm (golayRow ⟨k, by omega⟩) (golayRow ⟨1, by decide⟩), ← B12.xor_assoc]
      · rw [B12.xor_assoc, B12.xor_comm (golayRow ⟨k, by omega⟩) (golayRow ⟨0, by decide⟩), ← B12.xor_assoc]
      · rw [B12.xor_assoc (r.xor (golayRow ⟨k, by omega⟩)),
            B12.xor_assoc r (golayRow ⟨k, by omega⟩),
            B12.xor_comm (golayRow ⟨k, by omega⟩) ((golayRow ⟨1, by decide⟩).xor (golayRow ⟨0, by decide⟩)),
            ← B12.xor_assoc r, ← B12.xor_assoc]
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [tailZeroFrom2_two, Finset.sum_singleton]
      dsimp only [countOctTail, wtL, foldRows]
      simp only [beq_iff_eq]
      have hw : wAcc + (b2n b1 + (b2n b0 + 0)) = wAcc + b2n b0 + b2n b1 := by omega
      cases b0 <;> cases b1 <;> simp [B12.xor_zero_right, b2n]

private lemma octad_count_00 :
    (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = false ∧ a 1 = false ∧ wt24 (golay a) = 8).card = 330 := by
  have h1 : (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = false ∧ a 1 = false ∧ wt24 (golay a) = 8).card =
      ∑ a ∈ tailZeroFrom2 12 false false,
        if 0 + wtL 12 le_rfl a + (foldRows 12 le_rfl a B12.zero).wt = 8 then 1 else 0 := by
    rw [tailZeroFrom2_twelve, Finset.card_filter]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h01 : a 0 = false ∧ a 1 = false
    · simp [h01, wt24_golay, golayParity]
    · have hnot : ¬ (a 0 = false ∧ a 1 = false ∧ wt24 (golay a) = 8) := fun ⟨h0, h1, _⟩ => h01 ⟨h0, h1⟩
      simp [h01, hnot]
  rw [h1, countOctTail_eq 12 (by decide) le_rfl false false 0 B12.zero]
  decide +kernel

private lemma octad_count_01 :
    (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = false ∧ a 1 = true ∧ wt24 (golay a) = 8).card = 176 := by
  have h1 : (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = false ∧ a 1 = true ∧ wt24 (golay a) = 8).card =
      ∑ a ∈ tailZeroFrom2 12 false true,
        if 0 + wtL 12 le_rfl a + (foldRows 12 le_rfl a B12.zero).wt = 8 then 1 else 0 := by
    rw [tailZeroFrom2_twelve, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h01 : a 0 = false ∧ a 1 = true
    · simp [h01, wt24_golay, golayParity]
    · have hnot : ¬ (a 0 = false ∧ a 1 = true ∧ wt24 (golay a) = 8) := fun ⟨h0, h1, _⟩ => h01 ⟨h0, h1⟩
      simp [h01, hnot]
  rw [h1, countOctTail_eq 12 (by decide) le_rfl false true 0 B12.zero]
  decide +kernel

private lemma octad_count_10 :
    (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = true ∧ a 1 = false ∧ wt24 (golay a) = 8).card = 176 := by
  have h1 : (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = true ∧ a 1 = false ∧ wt24 (golay a) = 8).card =
      ∑ a ∈ tailZeroFrom2 12 true false,
        if 0 + wtL 12 le_rfl a + (foldRows 12 le_rfl a B12.zero).wt = 8 then 1 else 0 := by
    rw [tailZeroFrom2_twelve, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h01 : a 0 = true ∧ a 1 = false
    · simp [h01, wt24_golay, golayParity]
    · have hnot : ¬ (a 0 = true ∧ a 1 = false ∧ wt24 (golay a) = 8) := fun ⟨h0, h1, _⟩ => h01 ⟨h0, h1⟩
      simp [h01, hnot]
  rw [h1, countOctTail_eq 12 (by decide) le_rfl true false 0 B12.zero]
  decide +kernel

private lemma octad_count_11 :
    (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = true ∧ a 1 = true ∧ wt24 (golay a) = 8).card = 77 := by
  have h1 : (Finset.univ.filter fun a : Fin 12 → Bool =>
      a 0 = true ∧ a 1 = true ∧ wt24 (golay a) = 8).card =
      ∑ a ∈ tailZeroFrom2 12 true true,
        if 0 + wtL 12 le_rfl a + (foldRows 12 le_rfl a B12.zero).wt = 8 then 1 else 0 := by
    rw [tailZeroFrom2_twelve, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h01 : a 0 = true ∧ a 1 = true
    · simp [h01, wt24_golay, golayParity]
    · have hnot : ¬ (a 0 = true ∧ a 1 = true ∧ wt24 (golay a) = 8) := fun ⟨h0, h1, _⟩ => h01 ⟨h0, h1⟩
      simp [h01, hnot]
  rw [h1, countOctTail_eq 12 (by decide) le_rfl true true 0 B12.zero]
  decide +kernel

-- Section 4: Leech lattice Λ_24, subtraction closure, and minimum norm^2 ≥ 32

private def InLeech (v : Fin 24 → ℤ) : Prop :=
  ∃ m : ℤ, (m = 0 ∨ m = 1) ∧
    (∀ k, v k % 2 = m) ∧
    (∃ a : Fin 12 → Bool, ∀ k, ((v k - m) / 2) % 2 = (b2n (golay a k) : ℤ)) ∧
    (∑ k : Fin 24, v k) % 8 = 4 * m

private lemma b2n_xor_mod2 (x y : Bool) :
    ((b2n (Bool.xor x y) : ℤ) - (b2n x : ℤ) - (b2n y : ℤ)) % 2 = 0 := by
  cases x <;> cases y <;> decide

private lemma inLeech_sub {v w : Fin 24 → ℤ} (hv : InLeech v) (hw : InLeech w) :
    InLeech (fun k => v k - w k) := by
  rcases hv with ⟨m1, hm1, hv2, ⟨a1, ha1⟩, hv8⟩
  rcases hw with ⟨m2, hm2, hw2, ⟨a2, ha2⟩, hw8⟩
  have hsum : ∑ k : Fin 24, (v k - w k) = (∑ k : Fin 24, v k) - ∑ k : Fin 24, w k := by
    rw [Finset.sum_sub_distrib]
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
  · refine ⟨0, Or.inl rfl, fun k => ?_, ⟨fun i => Bool.xor (a1 i) (a2 i), fun k => ?_⟩, ?_⟩
    · dsimp only; have := hv2 k; have := hw2 k; omega
    · dsimp only; have h1 := hv2 k; have h2 := hw2 k; have h3 := ha1 k; have h4 := ha2 k
      rw [golay_xor]
      cases hc1 : golay a1 k <;> cases hc2 : golay a2 k <;>
        simp [hc1, hc2, b2n] at h3 h4 ⊢ <;> omega
    · dsimp only; rw [hsum]; omega
  · refine ⟨1, Or.inr rfl, fun k => ?_,
      ⟨fun i => Bool.xor (Bool.xor (a1 i) (a2 i)) true, fun k => ?_⟩, ?_⟩
    · dsimp only; have := hv2 k; have := hw2 k; omega
    · dsimp only; have h1 := hv2 k; have h2 := hw2 k; have h3 := ha1 k; have h4 := ha2 k
      rw [golay_xor, golay_xor, golay_ones]
      cases hc1 : golay a1 k <;> cases hc2 : golay a2 k <;>
        simp [hc1, hc2, b2n] at h3 h4 ⊢ <;> omega
    · dsimp only; rw [hsum]; omega
  · refine ⟨1, Or.inr rfl, fun k => ?_, ⟨fun i => Bool.xor (a1 i) (a2 i), fun k => ?_⟩, ?_⟩
    · dsimp only; have := hv2 k; have := hw2 k; omega
    · dsimp only; have h1 := hv2 k; have h2 := hw2 k; have h3 := ha1 k; have h4 := ha2 k
      rw [golay_xor]
      cases hc1 : golay a1 k <;> cases hc2 : golay a2 k <;>
        simp [hc1, hc2, b2n] at h3 h4 ⊢ <;> omega
    · dsimp only; rw [hsum]; omega
  · refine ⟨0, Or.inl rfl, fun k => ?_, ⟨fun i => Bool.xor (a1 i) (a2 i), fun k => ?_⟩, ?_⟩
    · dsimp only; have := hv2 k; have := hw2 k; omega
    · dsimp only; have h1 := hv2 k; have h2 := hw2 k; have h3 := ha1 k; have h4 := ha2 k
      rw [golay_xor]
      cases hc1 : golay a1 k <;> cases hc2 : golay a2 k <;>
        simp [hc1, hc2, b2n] at h3 h4 ⊢ <;> omega
    · dsimp only; rw [hsum]; omega

private lemma inLeech_norm_sq_ge {d : Fin 24 → ℤ} (hd : InLeech d) (hne : d ≠ 0) :
    32 ≤ ∑ k : Fin 24, (d k) ^ 2 := by
  rcases hd with ⟨m, hm, hd2, ⟨a, ha⟩, hd8⟩
  rcases hm with rfl | rfl
  · -- Even case (m = 0)
    by_cases ha0 : ∃ i, a i = true
    · -- Nonzero Golay codeword: at least 8 coordinates are ≡ 2 (mod 4), hence d k ^ 2 ≥ 4
      have hw8 : 8 ≤ wt24 (golay a) := golay_wt_ge_eight a ha0
      have hterm : ∀ k : Fin 24, 4 * (b2n (golay a k) : ℤ) ≤ (d k) ^ 2 := by
        intro k
        cases hc : golay a k
        · simp [b2n]; positivity
        · have h1 := hd2 k
          have h2 := ha k
          rw [hc] at h2
          simp only [sub_zero, b2n, ↓reduceIte, Nat.cast_one] at h2
          have hdk : d k ≠ 0 := by omega
          have hge2 : 2 ≤ |d k| := by
            rcases le_or_gt 0 (d k) with h | h
            · rw [abs_of_nonneg h]; omega
            · rw [abs_of_neg h]; omega
          have : 4 ≤ |d k| ^ 2 := by nlinarith
          simpa [b2n, sq_abs] using this
      calc (32 : ℤ) ≤ 4 * (wt24 (golay a) : ℤ) := by omega
        _ = ∑ k : Fin 24, 4 * (b2n (golay a k) : ℤ) := by
          rw [wt24, Nat.cast_sum, Finset.mul_sum]
        _ ≤ ∑ k : Fin 24, (d k) ^ 2 := Finset.sum_le_sum fun k _ => hterm k
    · -- Zero Golay codeword: every coordinate is divisible by 4, sum of d k / 4 is even
      push Not at ha0
      have ha_eq : a = fun _ => false := funext fun i => Bool.eq_false_iff.mpr (ha0 i)
      subst ha_eq
      have hdiv4 : ∀ k : Fin 24, d k = 4 * (d k / 4) := by
        intro k
        have h1 := hd2 k
        have h2 := ha k
        rw [golay_zero] at h2
        simp only [sub_zero, b2n, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero] at h2
        omega
      let y : Fin 24 → ℤ := fun k => d k / 4
      have hyne : ∃ k0, y k0 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne; funext k; have hk := hall k; dsimp only [y] at hk; rw [hdiv4 k, hk, mul_zero]; rfl
      obtain ⟨k0, hk0⟩ := hyne
      by_cases hother : ∃ k1, k1 ≠ k0 ∧ y k1 ≠ 0
      · obtain ⟨k1, hne1, hk1⟩ := hother
        have h0 : 16 ≤ (d k0) ^ 2 := by
          have := Int.one_le_abs hk0; rw [hdiv4 k0]; nlinarith [sq_abs (y k0)]
        have h1 : 16 ≤ (d k1) ^ 2 := by
          have := Int.one_le_abs hk1; rw [hdiv4 k1]; nlinarith [sq_abs (y k1)]
        have hle : (d k0) ^ 2 + (d k1) ^ 2 ≤ ∑ k : Fin 24, (d k) ^ 2 := by
          calc (d k0) ^ 2 + (d k1) ^ 2
              = ∑ k ∈ ({k0, k1} : Finset (Fin 24)), (d k) ^ 2 := by rw [Finset.sum_pair hne1.symm]
            _ ≤ ∑ k : Fin 24, (d k) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        omega
      · push Not at hother
        have hsum : ∑ k : Fin 24, d k = d k0 :=
          Finset.sum_eq_single k0 (fun k _ hk => by
            have h0 := hother k hk; dsimp only [y] at h0; rw [hdiv4 k, h0, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h)
        rw [hsum, hdiv4 k0] at hd8
        have hy2 : 2 ≤ |y k0| := by
          dsimp only [y] at hk0 ⊢
          rcases le_or_gt 0 (d k0 / 4) with h | h
          · rw [abs_of_nonneg h]; omega
          · rw [abs_of_neg h]; omega
        have hsq : 64 ≤ (d k0) ^ 2 := by
          rw [hdiv4 k0]
          have : 4 ≤ |y k0| ^ 2 := by nlinarith
          rw [sq_abs] at this
          nlinarith
        have hle : (d k0) ^ 2 ≤ ∑ k : Fin 24, (d k) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (d j)) (Finset.mem_univ k0)
        omega
  · -- Odd case (m = 1): all d k are odd, so d k ^ 2 ≥ 1; cannot all have |d k| = 1
    have hge1 : ∀ k : Fin 24, 1 ≤ (d k) ^ 2 := by
      intro k
      have h1 := hd2 k
      have hne0 : d k ≠ 0 := by omega
      have := Int.one_le_abs hne0
      nlinarith [sq_abs (d k)]
    have hbig : ∃ k0 : Fin 24, 9 ≤ (d k0) ^ 2 := by
      by_contra hno
      push Not at hno
      have hall1 : ∀ k : Fin 24, d k = 1 - 2 * (b2n (golay a k) : ℤ) := by
        intro k
        have h1 := hd2 k
        have h2 := ha k
        have h3 := hno k
        have hbd : -2 ≤ d k ∧ d k ≤ 2 := by constructor <;> nlinarith
        cases hc : golay a k <;> rw [hc] at h2 <;> simp [b2n] at h2 ⊢ <;> omega
      have hsum : ∑ k : Fin 24, d k = 24 - 2 * (wt24 (golay a) : ℤ) := by
        calc ∑ k : Fin 24, d k
            = ∑ k : Fin 24, (1 - 2 * (b2n (golay a k) : ℤ)) :=
              Finset.sum_congr rfl fun k _ => hall1 k
          _ = (∑ _k : Fin 24, (1 : ℤ)) - ∑ k : Fin 24, 2 * (b2n (golay a k) : ℤ) := by
              rw [Finset.sum_sub_distrib]
          _ = 24 - 2 * (wt24 (golay a) : ℤ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
                  wt24, Nat.cast_sum]
              norm_num
      have hmod4 : wt24 (golay a) % 4 = 0 := golay_wt_mod4 a
      rw [hsum] at hd8
      omega
    obtain ⟨k0, hk0⟩ := hbig
    have hsplit : ∑ k : Fin 24, (d k) ^ 2 = (d k0) ^ 2 + ∑ k ∈ Finset.univ.erase k0, (d k) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun k => (d k) ^ 2) (Finset.mem_univ k0)).symm
    have hrest : 23 ≤ ∑ k ∈ Finset.univ.erase k0, (d k) ^ 2 := by
      calc (23 : ℤ) = ∑ _k ∈ Finset.univ.erase k0, (1 : ℤ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
                Finset.card_univ, Fintype.card_fin]
            norm_num
        _ ≤ ∑ k ∈ Finset.univ.erase k0, (d k) ^ 2 := Finset.sum_le_sum fun k _ => hge1 k
    omega

-- Section 5: Even-subset counting lemma and Shape A (72,160 vectors)

private lemma card_even_subsets {α : Type*} [DecidableEq α] (S : Finset α) (hS : 1 ≤ S.card) :
    (S.powerset.filter (fun T => Even T.card)).card = 2 ^ (S.card - 1) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S' := S.erase x
  have hcardS' : S'.card = S.card - 1 := Finset.card_erase_of_mem hx
  rw [← hcardS', ← Finset.card_powerset]
  symm
  refine Finset.card_bij
    (fun T _ => if Even T.card then T else insert x T) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have hnotx : x ∉ T := fun h => (Finset.notMem_erase x S) (hT h)
    have hsub : T ⊆ S := hT.trans (Finset.erase_subset x S)
    rw [Finset.mem_filter, Finset.mem_powerset]
    split_ifs with hev
    · exact ⟨hsub, hev⟩
    · refine ⟨Finset.insert_subset hx hsub, ?_⟩
      rw [Finset.card_insert_of_notMem hnotx]
      rw [Nat.not_even_iff_odd] at hev
      exact hev.add_one
  · intro T1 hT1 T2 hT2 heq
    rw [Finset.mem_powerset] at hT1 hT2
    have hnot1 : x ∉ T1 := fun h => (Finset.notMem_erase x S) (hT1 h)
    have hnot2 : x ∉ T2 := fun h => (Finset.notMem_erase x S) (hT2 h)
    have herase : ∀ T : Finset α, x ∉ T → (if Even T.card then T else insert x T).erase x = T := by
      intro T hnx
      split_ifs
      · exact Finset.erase_eq_of_notMem hnx
      · exact Finset.erase_insert hnx
    rw [← herase T1 hnot1, ← herase T2 hnot2, heq]
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powerset] at hU
    refine ⟨U.erase x, Finset.mem_powerset.mpr (Finset.erase_subset_erase x hU.1), ?_⟩
    by_cases hxU : x ∈ U
    · have hodd : ¬ Even (U.erase x).card := by
        rw [Finset.card_erase_of_mem hxU]
        obtain ⟨r, hr⟩ := hU.2
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hxU⟩
        intro ⟨s, hs⟩; omega
      simp [hodd, Finset.insert_erase hxU]
    · simp [Finset.erase_eq_of_notMem hxU, hU.2]

private def octadSupp (a : Fin 12 → Bool) : Finset (Fin 24) :=
  Finset.univ.filter fun k => golay a k = true

private lemma card_octadSupp (a : Fin 12 → Bool) : (octadSupp a).card = wt24 (golay a) := by
  rw [octadSupp, Finset.card_filter, wt24]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases golay a k <;> simp [b2n]

private def shapeAVec (a : Fin 12 → Bool) (T : Finset (Fin 24)) (k : Fin 24) : ℤ :=
  if golay a k then (if k ∈ T then -2 else 2) else 0

private abbrev ShapeAFiber (a : Fin 12 → Bool) :=
  {T : Finset (Fin 24) // T ⊆ octadSupp a ∧ Even T.card ∧
    0 ≤ shapeAVec a T 0 + shapeAVec a T 1}

private abbrev ShapeAIdx :=
  Σ a : {a : Fin 12 → Bool // wt24 (golay a) = 8}, ShapeAFiber a.1

private lemma shapeAFiber_card (a : Fin 12 → Bool) (h8 : wt24 (golay a) = 8) :
    Fintype.card (ShapeAFiber a) =
      if a 0 = false ∧ a 1 = false then 128
      else if a 0 = true ∧ a 1 = true then 96
      else 64 := by
  classical
  have hScard : (octadSupp a).card = 8 := by rw [card_octadSupp, h8]
  have hmem0 : (0 : Fin 24) ∈ octadSupp a ↔ a 0 = true := by
    rw [octadSupp, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  have hmem1 : (1 : Fin 24) ∈ octadSupp a ↔ a 1 = true := by
    rw [octadSupp, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  have hcard_eq : Fintype.card (ShapeAFiber a) =
      ((octadSupp a).powerset.filter fun T =>
        Even T.card ∧ 0 ≤ shapeAVec a T 0 + shapeAVec a T 1).card := by
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  rw [hcard_eq]
  cases ha0 : a 0 <;> cases ha1 : a 1
  · -- (false, false)
    have hcond : ∀ T, 0 ≤ shapeAVec a T 0 + shapeAVec a T 1 := by
      intro T; simp [shapeAVec, golay, ha0, ha1]
    have hfilt : ((octadSupp a).powerset.filter fun T =>
        Even T.card ∧ 0 ≤ shapeAVec a T 0 + shapeAVec a T 1) =
        (octadSupp a).powerset.filter fun T => Even T.card := by
      ext T; simp [hcond]
    rw [hfilt, card_even_subsets (octadSupp a) (by omega), hScard]
    norm_num
  · -- (false, true)
    have h1m : (1 : Fin 24) ∈ octadSupp a := hmem1.mpr ha1
    have hfilt : ((octadSupp a).powerset.filter fun T =>
        Even T.card ∧ 0 ≤ shapeAVec a T 0 + shapeAVec a T 1) =
        ((octadSupp a).erase 1).powerset.filter fun T => Even T.card := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      constructor
      · rintro ⟨hsub, hev, hnn⟩
        refine ⟨⟨hsub, ?_⟩, hev⟩
        intro h1T
        simp [shapeAVec, golay, ha0, ha1, h1T] at hnn
      · rintro ⟨⟨hsub, h1T⟩, hev⟩
        exact ⟨hsub, hev, by simp [shapeAVec, golay, ha0, ha1, h1T]⟩
    rw [hfilt, card_even_subsets ((octadSupp a).erase 1) (by rw [Finset.card_erase_of_mem h1m]; omega),
        Finset.card_erase_of_mem h1m, hScard]
    norm_num
  · -- (true, false)
    have h0m : (0 : Fin 24) ∈ octadSupp a := hmem0.mpr ha0
    have hfilt : ((octadSupp a).powerset.filter fun T =>
        Even T.card ∧ 0 ≤ shapeAVec a T 0 + shapeAVec a T 1) =
        ((octadSupp a).erase 0).powerset.filter fun T => Even T.card := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      constructor
      · rintro ⟨hsub, hev, hnn⟩
        refine ⟨⟨hsub, ?_⟩, hev⟩
        intro h0T
        simp [shapeAVec, golay, ha0, ha1, h0T] at hnn
      · rintro ⟨⟨hsub, h0T⟩, hev⟩
        exact ⟨hsub, hev, by simp [shapeAVec, golay, ha0, ha1, h0T]⟩
    rw [hfilt, card_even_subsets ((octadSupp a).erase 0) (by rw [Finset.card_erase_of_mem h0m]; omega),
        Finset.card_erase_of_mem h0m, hScard]
    norm_num
  · -- (true, true)
    have h0m : (0 : Fin 24) ∈ octadSupp a := hmem0.mpr ha0
    have h1m : (1 : Fin 24) ∈ octadSupp a := hmem1.mpr ha1
    let Aall := (octadSupp a).powerset.filter fun T => Even T.card
    let Abad := Aall.filter fun T => (0 : Fin 24) ∈ T ∧ (1 : Fin 24) ∈ T
    let Agood := Aall.filter fun T => ¬ ((0 : Fin 24) ∈ T ∧ (1 : Fin 24) ∈ T)
    have hgood_eq : ((octadSupp a).powerset.filter fun T =>
        Even T.card ∧ 0 ≤ shapeAVec a T 0 + shapeAVec a T 1) = Agood := by
      ext T
      simp only [Agood, Aall, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hev, hnn⟩
        refine ⟨⟨hsub, hev⟩, ?_⟩
        rintro ⟨h0T, h1T⟩
        simp [shapeAVec, golay, ha0, ha1, h0T, h1T] at hnn
      · rintro ⟨⟨hsub, hev⟩, hnot⟩
        refine ⟨hsub, hev, ?_⟩
        by_cases h0T : (0 : Fin 24) ∈ T <;> by_cases h1T : (1 : Fin 24) ∈ T
        · exact absurd ⟨h0T, h1T⟩ hnot
        · simp [shapeAVec, golay, ha0, ha1, h0T, h1T]
        · simp [shapeAVec, golay, ha0, ha1, h0T, h1T]
        · simp [shapeAVec, golay, ha0, ha1, h0T, h1T]
    have hpart : Agood.card + Abad.card = Aall.card := by
      have hdisj : Disjoint Agood Abad := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        simp only [Agood, Abad, Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      apply congrArg Finset.card
      ext T
      simp only [Agood, Abad, Finset.mem_union, Finset.mem_filter]
      by_cases h : (0 : Fin 24) ∈ T ∧ (1 : Fin 24) ∈ T <;> simp [h]
    have hAall : Aall.card = 128 := by
      rw [card_even_subsets (octadSupp a) (by omega), hScard]; norm_num
    let S01 := ((octadSupp a).erase 0).erase 1
    have h1m' : (1 : Fin 24) ∈ (octadSupp a).erase 0 :=
      Finset.mem_erase.mpr ⟨by decide, h1m⟩
    have hS01 : S01.card = 6 := by
      rw [Finset.card_erase_of_mem h1m', Finset.card_erase_of_mem h0m, hScard]
    have hAbad : Abad.card = 32 := by
      have hbij : Abad.card = (S01.powerset.filter fun U => Even U.card).card := by
        refine Finset.card_bij (fun T _ => (T.erase 0).erase 1) ?_ ?_ ?_
        · intro T hT
          simp only [Abad, Aall, Finset.mem_filter, Finset.mem_powerset] at hT
          rcases hT with ⟨⟨hsub, hev⟩, h0T, h1T⟩
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.erase_subset_erase 1 (Finset.erase_subset_erase 0 hsub), ?_⟩
          have h1T' : (1 : Fin 24) ∈ T.erase 0 := Finset.mem_erase.mpr ⟨by decide, h1T⟩
          rw [Finset.card_erase_of_mem h1T', Finset.card_erase_of_mem h0T]
          have h2le : 2 ≤ T.card := by
            have : ({0, 1} : Finset (Fin 24)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card this
            simpa using this
          obtain ⟨r, hr⟩ := hev
          exact ⟨r - 1, by omega⟩
        · intro T1 hT1 T2 hT2 heq
          simp only [Abad, Aall, Finset.mem_filter] at hT1 hT2
          have h1T1 : (1 : Fin 24) ∈ T1.erase 0 := Finset.mem_erase.mpr ⟨by decide, hT1.2.2⟩
          have h1T2 : (1 : Fin 24) ∈ T2.erase 0 := Finset.mem_erase.mpr ⟨by decide, hT2.2.2⟩
          have hstep : T1.erase 0 = T2.erase 0 := by
            rw [← Finset.insert_erase h1T1, ← Finset.insert_erase h1T2, heq]
          rw [← Finset.insert_erase hT1.2.1, ← Finset.insert_erase hT2.2.1, hstep]
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powerset] at hU
          have hnot1 : (1 : Fin 24) ∉ U := fun h => (Finset.notMem_erase 1 _) (hU.1 h)
          have hnot0 : (0 : Fin 24) ∉ U := fun h =>
            (Finset.notMem_erase 0 _) (Finset.erase_subset 1 _ (hU.1 h))
          have hnot0' : (0 : Fin 24) ∉ insert (1 : Fin 24) U := by
            simp [hnot0]
          refine ⟨insert 0 (insert 1 U), ?_, ?_⟩
          · simp only [Abad, Aall, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨⟨Finset.insert_subset h0m (Finset.insert_subset h1m
              (hU.1.trans ((Finset.erase_subset 1 _).trans (Finset.erase_subset 0 _)))), ?_⟩,
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            rw [Finset.card_insert_of_notMem hnot0', Finset.card_insert_of_notMem hnot1]
            obtain ⟨r, hr⟩ := hU.2
            exact ⟨r + 1, by omega⟩
          · rw [Finset.erase_insert hnot0', Finset.erase_insert hnot1]
      rw [hbij, card_even_subsets S01 (by omega), hS01]
      norm_num
    rw [hgood_eq]
    simp only [Bool.true_eq_false, and_self, ↓reduceIte]
    omega

private lemma card_ShapeAIdx : Fintype.card ShapeAIdx = 72160 := by
  classical
  rw [Fintype.card_sigma]
  have hsum : (∑ a : {a : Fin 12 → Bool // wt24 (golay a) = 8}, Fintype.card (ShapeAFiber a.1)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 12 → Bool => wt24 (golay a) = 8),
        (if a 0 = false ∧ a 1 = false then 128
         else if a 0 = true ∧ a 1 = true then 96
         else 64) := by
    symm
    rw [Finset.sum_subtype (Finset.univ.filter fun a : Fin 12 → Bool => wt24 (golay a) = 8)
      (p := fun a => wt24 (golay a) = 8)
      (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    refine Finset.sum_congr rfl fun a _ => (shapeAFiber_card a.1 a.2).symm
  rw [hsum]
  let S00 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = false ∧ a 1 = false ∧ wt24 (golay a) = 8
  let S01 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = false ∧ a 1 = true ∧ wt24 (golay a) = 8
  let S10 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = true ∧ a 1 = false ∧ wt24 (golay a) = 8
  let S11 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = true ∧ a 1 = true ∧ wt24 (golay a) = 8
  have hunion : (Finset.univ.filter fun a : Fin 12 → Bool => wt24 (golay a) = 8) =
      ((S00 ∪ S01) ∪ S10) ∪ S11 := by
    ext a
    simp only [S00, S01, S10, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a 0 <;> cases a 1 <;> simp
  have hd1 : Disjoint S00 S01 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [S00, S01, Finset.mem_filter] at h1 h2; simp_all
  have hd2 : Disjoint (S00 ∪ S01) S10 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [S00, S01, S10, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> simp_all
  have hd3 : Disjoint ((S00 ∪ S01) ∪ S10) S11 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [S00, S01, S10, S11, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> simp_all
  rw [hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have h00 : (∑ a ∈ S00, if a 0 = false ∧ a 1 = false then 128 else if a 0 = true ∧ a 1 = true then 96 else 64) = S00.card * 128 := by
    trans ∑ _a ∈ S00, 128
    · refine Finset.sum_congr rfl fun a ha => by simp only [S00, Finset.mem_filter] at ha; simp [ha.2.1, ha.2.2.1]
    · simp
  have h01 : (∑ a ∈ S01, if a 0 = false ∧ a 1 = false then 128 else if a 0 = true ∧ a 1 = true then 96 else 64) = S01.card * 64 := by
    trans ∑ _a ∈ S01, 64
    · refine Finset.sum_congr rfl fun a ha => by simp only [S01, Finset.mem_filter] at ha; simp [ha.2.1, ha.2.2.1]
    · simp
  have h10 : (∑ a ∈ S10, if a 0 = false ∧ a 1 = false then 128 else if a 0 = true ∧ a 1 = true then 96 else 64) = S10.card * 64 := by
    trans ∑ _a ∈ S10, 64
    · refine Finset.sum_congr rfl fun a ha => by simp only [S10, Finset.mem_filter] at ha; simp [ha.2.1, ha.2.2.1]
    · simp
  have h11 : (∑ a ∈ S11, if a 0 = false ∧ a 1 = false then 128 else if a 0 = true ∧ a 1 = true then 96 else 64) = S11.card * 96 := by
    trans ∑ _a ∈ S11, 96
    · refine Finset.sum_congr rfl fun a ha => by simp only [S11, Finset.mem_filter] at ha; simp [ha.2.1, ha.2.2.1]
    · simp
  rw [h00, h01, h10, h11, octad_count_00, octad_count_01, octad_count_10, octad_count_11]

private lemma shapeAVec_inLeech (p : ShapeAIdx) : InLeech (shapeAVec p.1.1 p.2.1) := by
  refine ⟨0, Or.inl rfl, fun k => ?_, ⟨p.1.1, fun k => ?_⟩, ?_⟩
  · unfold shapeAVec
    by_cases hg : golay p.1.1 k = true <;> by_cases hT : k ∈ p.2.1 <;> simp [hg, hT]
  · unfold shapeAVec
    cases hc : golay p.1.1 k
    · simp [b2n]
    · by_cases hT : k ∈ p.2.1 <;> simp [hT, b2n]
  · have hsum : ∑ k : Fin 24, shapeAVec p.1.1 p.2.1 k =
        2 * ((octadSupp p.1.1).card : ℤ) - 4 * (p.2.1.card : ℤ) := by
      have hterm : ∀ k : Fin 24, shapeAVec p.1.1 p.2.1 k =
          (if k ∈ octadSupp p.1.1 then (2 : ℤ) else 0) -
          (if k ∈ p.2.1 then (4 : ℤ) else 0) := by
        intro k
        unfold shapeAVec
        by_cases hT : k ∈ p.2.1
        · have hS : k ∈ octadSupp p.1.1 := p.2.2.1 hT
          have hg : golay p.1.1 k = true := (Finset.mem_filter.mp hS).2
          simp [hT, hS, hg]
        · by_cases hg : golay p.1.1 k = true
          · have hS : k ∈ octadSupp p.1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
            simp [hT, hS, hg]
          · have hS : k ∉ octadSupp p.1.1 := fun h => hg (Finset.mem_filter.mp h).2
            simp [hT, hS, hg]
      calc ∑ k : Fin 24, shapeAVec p.1.1 p.2.1 k
          = ∑ k : Fin 24, ((if k ∈ octadSupp p.1.1 then (2 : ℤ) else 0) -
              (if k ∈ p.2.1 then (4 : ℤ) else 0)) := Finset.sum_congr rfl fun k _ => hterm k
        _ = (∑ k : Fin 24, if k ∈ octadSupp p.1.1 then (2 : ℤ) else 0) -
            (∑ k : Fin 24, if k ∈ p.2.1 then (4 : ℤ) else 0) := by rw [Finset.sum_sub_distrib]
        _ = 2 * ((octadSupp p.1.1).card : ℤ) - 4 * (p.2.1.card : ℤ) := by
            simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            ring
    rw [hsum, card_octadSupp, p.1.2]
    obtain ⟨r, hr⟩ := p.2.2.2.1
    omega

private lemma shapeAVec_norm_sq (p : ShapeAIdx) :
    ∑ k : Fin 24, (shapeAVec p.1.1 p.2.1 k) ^ 2 = 32 := by
  have hterm : ∀ k : Fin 24, (shapeAVec p.1.1 p.2.1 k) ^ 2 =
      4 * (b2n (golay p.1.1 k) : ℤ) := by
    intro k
    unfold shapeAVec
    cases golay p.1.1 k
    · simp [b2n]
    · by_cases hT : k ∈ p.2.1 <;> simp [hT, b2n]
  calc ∑ k : Fin 24, (shapeAVec p.1.1 p.2.1 k) ^ 2
      = ∑ k : Fin 24, 4 * (b2n (golay p.1.1 k) : ℤ) := Finset.sum_congr rfl fun k _ => hterm k
    _ = 4 * (wt24 (golay p.1.1) : ℤ) := by rw [← Finset.mul_sum, wt24, Nat.cast_sum]
    _ = 32 := by rw [p.1.2]; norm_num

private lemma shapeAVec_injective : Function.Injective (fun p : ShapeAIdx => shapeAVec p.1.1 p.2.1) := by
  intro p q hpq
  have ha : p.1.1 = q.1.1 := by
    apply golay_injective
    funext k
    have hk := congrFun hpq k
    unfold shapeAVec at hk
    cases h1 : golay p.1.1 k <;> cases h2 : golay q.1.1 k
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hk
      split_ifs at hk <;> omega
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hk
      split_ifs at hk <;> omega
    · rfl
  rcases p with ⟨⟨ap, hap⟩, ⟨Tp, hTp⟩⟩
  rcases q with ⟨⟨aq, haq⟩, ⟨Tq, hTq⟩⟩
  simp only at ha
  subst ha
  have hT : Tp = Tq := by
    ext k
    have hk := congrFun hpq k
    unfold shapeAVec at hk
    by_cases h1 : k ∈ Tp <;> by_cases h2 : k ∈ Tq
    · simp [h1, h2]
    · have hg : golay ap k = true := (Finset.mem_filter.mp (hTp.1 h1)).2
      simp [h1, h2, hg] at hk
    · have hg : golay ap k = true := (Finset.mem_filter.mp (hTq.1 h2)).2
      simp [h1, h2, hg] at hk
    · simp [h1, h2]
  subst hT
  rfl

-- Section 6: Shape B (1,015 vectors)

private def shapeBHalfCond (p : (Fin 24 × Fin 24) × (Bool × Bool)) : Bool :=
  if p.1.1.val == 0 then
    if p.1.2.val == 1 then p.2.1 || p.2.2 else p.2.1
  else if p.1.1.val == 1 then p.2.1
  else true

private abbrev ShapeBIdx :=
  {p : (Fin 24 × Fin 24) × (Bool × Bool) // p.1.1 < p.1.2 ∧ shapeBHalfCond p = true}

private lemma card_ShapeBIdx : Fintype.card ShapeBIdx = 1015 := by decide +kernel

private def shapeBVec (p : ShapeBIdx) (k : Fin 24) : ℤ :=
  if k = p.1.1.1 then (if p.1.2.1 then 4 else -4)
  else if k = p.1.1.2 then (if p.1.2.2 then 4 else -4)
  else 0

private lemma shapeBVec_half (p : ShapeBIdx) : 0 ≤ shapeBVec p 0 + shapeBVec p 1 := by
  have hlt : p.1.1.1 < p.1.1.2 := p.2.1
  have hcond := p.2.2
  unfold shapeBHalfCond at hcond
  unfold shapeBVec
  by_cases h0 : p.1.1.1 = 0
  · rw [h0] at hlt hcond ⊢
    by_cases h1 : p.1.1.2 = 1
    · rw [h1] at hcond ⊢
      have hne10 : (1 : Fin 24) ≠ 0 := by decide
      simp only [Fin.val_zero, Fin.val_one, beq_self_eq_true, ↓reduceIte] at hcond
      rw [if_pos rfl, if_neg hne10, if_pos rfl]
      cases hb1 : p.1.2.1 <;> cases hb2 : p.1.2.2 <;> simp [hb1, hb2] at hcond ⊢
    · have hv1 : p.1.1.2.val ≠ 1 := fun h => h1 (Fin.ext h)
      have hne10 : (1 : Fin 24) ≠ 0 := by decide
      have hne12 : (1 : Fin 24) ≠ p.1.1.2 := fun h => h1 h.symm
      simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hv1] at hcond
      rw [if_pos rfl, if_neg hne10, if_neg hne12, hcond]
      norm_num
  · have hv0 : p.1.1.1.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hne01 : (0 : Fin 24) ≠ p.1.1.1 := fun h => h0 h.symm
    have hne02 : (0 : Fin 24) ≠ p.1.1.2 := by
      intro h; rw [← h] at hlt; exact Nat.not_lt_zero _ hlt
    by_cases h1 : p.1.1.1 = 1
    · rw [h1] at hcond ⊢
      simp only [Fin.val_one, beq_iff_eq, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hcond
      rw [if_neg (by decide : (0 : Fin 24) ≠ 1), if_neg hne02, if_pos rfl, hcond]
      norm_num
    · have hne11 : (1 : Fin 24) ≠ p.1.1.1 := fun h => h1 h.symm
      have hne12 : (1 : Fin 24) ≠ p.1.1.2 := by
        intro h; rw [← h] at hlt
        have : p.1.1.1.val < 1 := hlt
        omega
      rw [if_neg hne01, if_neg hne02, if_neg hne11, if_neg hne12]
      norm_num

private lemma shapeBVec_inLeech (p : ShapeBIdx) : InLeech (shapeBVec p) := by
  have hne : p.1.1.1 ≠ p.1.1.2 := ne_of_lt p.2.1
  refine ⟨0, Or.inl rfl, fun k => ?_, ⟨fun _ => false, fun k => ?_⟩, ?_⟩
  · unfold shapeBVec; split_ifs <;> decide
  · rw [golay_zero]; unfold shapeBVec; split_ifs <;> decide
  · have hsum : ∑ k : Fin 24, shapeBVec p k =
        (if p.1.2.1 then 4 else -4) + (if p.1.2.2 then 4 else -4) := by
      rw [Finset.sum_eq_add p.1.1.1 p.1.1.2 hne]
      · simp [shapeBVec, hne.symm]
      · rintro k _ ⟨hk1, hk2⟩; simp [shapeBVec, hk1, hk2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    cases p.1.2.1 <;> cases p.1.2.2 <;> decide

private lemma shapeBVec_norm_sq (p : ShapeBIdx) : ∑ k : Fin 24, (shapeBVec p k) ^ 2 = 32 := by
  have hne : p.1.1.1 ≠ p.1.1.2 := ne_of_lt p.2.1
  rw [Finset.sum_eq_add p.1.1.1 p.1.1.2 hne]
  · simp only [shapeBVec, ↓reduceIte, hne.symm]
    cases p.1.2.1 <;> cases p.1.2.2 <;> norm_num
  · rintro k _ ⟨hk1, hk2⟩; simp [shapeBVec, hk1, hk2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shapeBVec_injective : Function.Injective shapeBVec := by
  intro p q hpq
  have hsupp : ∀ r : ShapeBIdx, ∀ k, shapeBVec r k ≠ 0 ↔ k = r.1.1.1 ∨ k = r.1.1.2 := by
    intro r k
    unfold shapeBVec
    by_cases h1 : k = r.1.1.1
    · rw [if_pos h1]
      cases r.1.2.1 <;> simp [h1]
    · by_cases h2 : k = r.1.1.2
      · rw [if_neg h1, if_pos h2]
        cases r.1.2.2 <;> simp [h2]
      · rw [if_neg h1, if_neg h2]
        simp [h1, h2]
  have h1 : p.1.1.1 = q.1.1.1 ∨ p.1.1.1 = q.1.1.2 :=
    (hsupp q p.1.1.1).mp (by rw [← congrFun hpq p.1.1.1]; exact (hsupp p p.1.1.1).mpr (Or.inl rfl))
  have h2 : p.1.1.2 = q.1.1.1 ∨ p.1.1.2 = q.1.1.2 :=
    (hsupp q p.1.1.2).mp (by rw [← congrFun hpq p.1.1.2]; exact (hsupp p p.1.1.2).mpr (Or.inr rfl))
  have hpi : p.1.1.1 < p.1.1.2 := p.2.1
  have hqi : q.1.1.1 < q.1.1.2 := q.2.1
  have hij : p.1.1 = q.1.1 := by
    rcases p with ⟨⟨⟨p1, p2⟩, ⟨ps1, ps2⟩⟩, hp⟩
    rcases q with ⟨⟨⟨q1, q2⟩, ⟨qs1, qs2⟩⟩, hq⟩
    simp only at h1 h2 hpi hqi ⊢
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact absurd h2 (ne_of_gt hpi)
    · rw [h2]
    · exfalso; exact lt_asymm hpi (h2 ▸ hqi)
    · exact absurd h2 (ne_of_gt hpi)
  have hs1 : p.1.2.1 = q.1.2.1 := by
    have hv := congrFun hpq p.1.1.1
    have h1' : p.1.1.1 = q.1.1.1 := congrArg Prod.fst hij
    simp only [shapeBVec, ↓reduceIte, h1'] at hv
    cases hp1 : p.1.2.1 <;> cases hq1 : q.1.2.1 <;> simp [hp1, hq1] at hv ⊢
  have hs2 : p.1.2.2 = q.1.2.2 := by
    have hv := congrFun hpq p.1.1.2
    have h1' : p.1.1.1 = q.1.1.1 := congrArg Prod.fst hij
    have h2' : p.1.1.2 = q.1.1.2 := congrArg Prod.snd hij
    have hne : p.1.1.2 ≠ p.1.1.1 := ne_of_gt hpi
    have hne' : q.1.1.2 ≠ q.1.1.1 := ne_of_gt hqi
    unfold shapeBVec at hv
    rw [if_neg hne, if_pos rfl, h2', if_neg hne', if_pos rfl] at hv
    cases hp2 : p.1.2.2 <;> cases hq2 : q.1.2.2 <;> simp [hp2, hq2] at hv ⊢
  apply Subtype.ext
  exact Prod.ext hij (Prod.ext hs1 hs2)

-- Section 7: Shape C (71,680 vectors)

private def shapeCHalfCond (a : Fin 12 → Bool) (i : Fin 24) : Bool :=
  if i.val == 0 then a 0
  else if i.val == 1 then a 1
  else !(a 0 && a 1)

private abbrev ShapeCIdx :=
  {p : (Fin 12 → Bool) × Fin 24 // shapeCHalfCond p.1 p.2 = true}

private def shapeCVec (a : Fin 12 → Bool) (i : Fin 24) (k : Fin 24) : ℤ :=
  if k = i then (if golay a k then 3 else -3)
  else (if golay a k then -1 else 1)

private lemma shapeCVec_half (p : ShapeCIdx) :
    0 ≤ shapeCVec p.1.1 p.1.2 0 + shapeCVec p.1.1 p.1.2 1 := by
  have hcond := p.2
  have hg0 : golay p.1.1 0 = p.1.1 0 := rfl
  have hg1 : golay p.1.1 1 = p.1.1 1 := rfl
  unfold shapeCHalfCond at hcond
  unfold shapeCVec
  rw [hg0, hg1]
  by_cases h0 : p.1.2 = 0
  · rw [h0] at hcond ⊢
    have hne : (1 : Fin 24) ≠ 0 := by decide
    simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte] at hcond
    rw [if_pos rfl, if_neg hne, hcond]
    cases p.1.1 1 <;> norm_num
  · by_cases h1 : p.1.2 = 1
    · rw [h1] at hcond ⊢
      have hne : (0 : Fin 24) ≠ 1 := by decide
      simp only [Fin.val_one, beq_iff_eq, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hcond
      rw [if_neg hne, if_pos rfl, hcond]
      cases p.1.1 0 <;> norm_num
    · have hv0 : p.1.2.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hv1 : p.1.2.val ≠ 1 := fun h => h1 (Fin.ext h)
      have hne0 : (0 : Fin 24) ≠ p.1.2 := fun h => h0 h.symm
      have hne1 : (1 : Fin 24) ≠ p.1.2 := fun h => h1 h.symm
      simp only [beq_iff_eq, hv0, hv1, ↓reduceIte] at hcond
      rw [if_neg hne0, if_neg hne1]
      cases h0v : p.1.1 0 <;> cases h1v : p.1.1 1 <;> simp [h0v, h1v] at hcond ⊢

private lemma card_ShapeCIdx : Fintype.card ShapeCIdx = 71680 := by
  classical
  rw [Fintype.card_subtype]
  have hsum : (Finset.univ.filter fun p : (Fin 12 → Bool) × Fin 24 => shapeCHalfCond p.1 p.2 = true).card =
      ∑ i : Fin 24, (Finset.univ.filter fun a : Fin 12 → Bool => shapeCHalfCond a i = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  have hfiber : ∀ i : Fin 24,
      (Finset.univ.filter fun a : Fin 12 → Bool => shapeCHalfCond a i = true).card =
      if i.val = 0 then 2048 else if i.val = 1 then 2048 else 3072 := by
    intro i
    let S00 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = false ∧ a 1 = false
    let S01 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = false ∧ a 1 = true
    let S10 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = true ∧ a 1 = false
    let S11 := Finset.univ.filter fun a : Fin 12 → Bool => a 0 = true ∧ a 1 = true
    by_cases hi0 : i.val = 0
    · have heq : (Finset.univ.filter fun a : Fin 12 → Bool => shapeCHalfCond a i = true) = S10 ∪ S11 := by
        ext a; simp only [S10, S11, shapeCHalfCond, hi0, beq_self_eq_true, ↓reduceIte,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases a 0 <;> cases a 1 <;> simp
      have hd : Disjoint S10 S11 := by
        rw [Finset.disjoint_left]; intro a h1 h2; simp only [S10, S11, Finset.mem_filter] at h1 h2; simp_all
      rw [heq, Finset.card_union_of_disjoint hd, card_pair01, card_pair01]
      simp [hi0]
    · by_cases hi1 : i.val = 1
      · have heq : (Finset.univ.filter fun a : Fin 12 → Bool => shapeCHalfCond a i = true) = S01 ∪ S11 := by
          ext a; simp only [S01, S11, shapeCHalfCond, hi1, beq_iff_eq, ↓reduceIte,
            Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases a 0 <;> cases a 1 <;> simp
        have hd : Disjoint S01 S11 := by
          rw [Finset.disjoint_left]; intro a h1 h2; simp only [S01, S11, Finset.mem_filter] at h1 h2; simp_all
        rw [heq, Finset.card_union_of_disjoint hd, card_pair01, card_pair01]
        simp [hi1]
      · have heq : (Finset.univ.filter fun a : Fin 12 → Bool => shapeCHalfCond a i = true) = (S00 ∪ S01) ∪ S10 := by
          ext a; simp only [S00, S01, S10, shapeCHalfCond, hi0, hi1, beq_iff_eq, ↓reduceIte,
            Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases a 0 <;> cases a 1 <;> simp
        have hd1 : Disjoint S00 S01 := by
          rw [Finset.disjoint_left]; intro a h1 h2; simp only [S00, S01, Finset.mem_filter] at h1 h2; simp_all
        have hd2 : Disjoint (S00 ∪ S01) S10 := by
          rw [Finset.disjoint_left]; intro a h1 h2
          simp only [S00, S01, S10, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> simp_all
        rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            card_pair01, card_pair01, card_pair01]
        simp [hi0, hi1]
  have hsum2 : (∑ i : Fin 24, (Finset.univ.filter fun a : Fin 12 → Bool => shapeCHalfCond a i = true).card) =
      ∑ i : Fin 24, (if i.val = 0 then 2048 else if i.val = 1 then 2048 else 3072) :=
    Finset.sum_congr rfl fun i _ => hfiber i
  rw [hsum2]
  decide

private lemma shapeCVec_inLeech (p : ShapeCIdx) : InLeech (shapeCVec p.1.1 p.1.2) := by
  refine ⟨1, Or.inr rfl, fun k => ?_, ⟨p.1.1, fun k => ?_⟩, ?_⟩
  · unfold shapeCVec; split_ifs <;> norm_num
  · unfold shapeCVec
    by_cases hki : k = p.1.2 <;> cases golay p.1.1 k <;> simp [hki, b2n]
  · have hterm : ∀ k : Fin 24, shapeCVec p.1.1 p.1.2 k =
        (1 - 2 * (b2n (golay p.1.1 k) : ℤ)) +
        (if k = p.1.2 then (if golay p.1.1 p.1.2 then 4 else -4) else 0) := by
      intro k
      unfold shapeCVec
      by_cases hki : k = p.1.2
      · rw [hki]; cases golay p.1.1 p.1.2 <;> simp [b2n]
      · cases golay p.1.1 k <;> simp [hki, b2n]
    have hsum : ∑ k : Fin 24, shapeCVec p.1.1 p.1.2 k =
        (24 - 2 * (wt24 (golay p.1.1) : ℤ)) + (if golay p.1.1 p.1.2 then 4 else -4) := by
      calc ∑ k : Fin 24, shapeCVec p.1.1 p.1.2 k
          = ∑ k : Fin 24, ((1 - 2 * (b2n (golay p.1.1 k) : ℤ)) +
              (if k = p.1.2 then (if golay p.1.1 p.1.2 then 4 else -4) else 0)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = (∑ k : Fin 24, (1 - 2 * (b2n (golay p.1.1 k) : ℤ))) +
            (∑ k : Fin 24, if k = p.1.2 then (if golay p.1.1 p.1.2 then 4 else -4) else 0) := by
            rw [Finset.sum_add_distrib]
        _ = (24 - 2 * (wt24 (golay p.1.1) : ℤ)) + (if golay p.1.1 p.1.2 then 4 else -4) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                ← Finset.mul_sum, wt24, Nat.cast_sum, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
            ring
    rw [hsum]
    have hmod4 : wt24 (golay p.1.1) % 4 = 0 := golay_wt_mod4 p.1.1
    cases golay p.1.1 p.1.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private lemma shapeCVec_norm_sq (p : ShapeCIdx) :
    ∑ k : Fin 24, (shapeCVec p.1.1 p.1.2 k) ^ 2 = 32 := by
  have hterm : ∀ k : Fin 24, (shapeCVec p.1.1 p.1.2 k) ^ 2 =
      if k = p.1.2 then 9 else 1 := by
    intro k; unfold shapeCVec
    by_cases hki : k = p.1.2 <;> cases golay p.1.1 k <;> simp [hki]
  calc ∑ k : Fin 24, (shapeCVec p.1.1 p.1.2 k) ^ 2
      = ∑ k : Fin 24, (if k = p.1.2 then (9 : ℤ) else 1) := Finset.sum_congr rfl fun k _ => hterm k
    _ = 9 + ∑ _k ∈ Finset.univ.erase p.1.2, (1 : ℤ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1.2)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [(Finset.mem_erase.mp hk).1]
    _ = 32 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        norm_num

private lemma shapeCVec_injective : Function.Injective (fun p : ShapeCIdx => shapeCVec p.1.1 p.1.2) := by
  intro p q hpq
  have hi : p.1.2 = q.1.2 := by
    by_contra hne
    have hv := congrFun hpq p.1.2
    dsimp only at hv
    unfold shapeCVec at hv
    rw [if_pos rfl, if_neg hne] at hv
    cases h1 : golay p.1.1 p.1.2 <;> cases h2 : golay q.1.1 p.1.2 <;> simp [h1, h2] at hv
  have ha : p.1.1 = q.1.1 := by
    apply golay_injective
    funext k
    have hv := congrFun hpq k
    dsimp only at hv
    unfold shapeCVec at hv
    rw [← hi] at hv
    by_cases hki : k = p.1.2
    · subst hki
      cases h1 : golay p.1.1 p.1.2 <;> cases h2 : golay q.1.1 p.1.2 <;> simp [h1, h2] at hv ⊢
    · cases h1 : golay p.1.1 k <;> cases h2 : golay q.1.1 k <;> simp [hki, h1, h2] at hv ⊢
  apply Subtype.ext
  exact Prod.ext ha hi

-- Section 8: Combined 144,855-element Leech half-shell and dimension 24 lower bound

private abbrev LeechHalfIdx := ShapeAIdx ⊕ (ShapeBIdx ⊕ ShapeCIdx)

private lemma card_LeechHalfIdx : Fintype.card LeechHalfIdx = 144855 := by
  rw [Fintype.card_sum, Fintype.card_sum, card_ShapeAIdx, card_ShapeBIdx, card_ShapeCIdx]

private def leechVec : LeechHalfIdx → (Fin 24 → ℤ)
  | Sum.inl p => shapeAVec p.1.1 p.2.1
  | Sum.inr (Sum.inl p) => shapeBVec p
  | Sum.inr (Sum.inr p) => shapeCVec p.1.1 p.1.2

private lemma leechVec_inLeech (p : LeechHalfIdx) : InLeech (leechVec p) := by
  rcases p with p | (p | p)
  · exact shapeAVec_inLeech p
  · exact shapeBVec_inLeech p
  · exact shapeCVec_inLeech p

private lemma leechVec_norm_sq (p : LeechHalfIdx) : ∑ k : Fin 24, (leechVec p k) ^ 2 = 32 := by
  rcases p with p | (p | p)
  · exact shapeAVec_norm_sq p
  · exact shapeBVec_norm_sq p
  · exact shapeCVec_norm_sq p

private lemma leechVec_half (p : LeechHalfIdx) : 0 ≤ leechVec p 0 + leechVec p 1 := by
  rcases p with p | (p | p)
  · exact p.2.2.2.2
  · exact shapeBVec_half p
  · exact shapeCVec_half p

private lemma leechVec_injective : Function.Injective leechVec := by
  have hAC : ∀ (p : ShapeAIdx) (q : ShapeCIdx), shapeAVec p.1.1 p.2.1 ≠ shapeCVec q.1.1 q.1.2 := by
    intro p q h
    have h0 := congrFun h 0
    unfold shapeAVec shapeCVec at h0
    split_ifs at h0 <;> omega
  have hBC : ∀ (p : ShapeBIdx) (q : ShapeCIdx), shapeBVec p ≠ shapeCVec q.1.1 q.1.2 := by
    intro p q h
    have h0 := congrFun h 0
    unfold shapeBVec shapeCVec at h0
    split_ifs at h0 <;> omega
  have hAB : ∀ (p : ShapeAIdx) (q : ShapeBIdx), shapeAVec p.1.1 p.2.1 ≠ shapeBVec q := by
    intro p q h
    have hk := congrFun h q.1.1.1
    unfold shapeAVec shapeBVec at hk
    simp only [↓reduceIte] at hk
    split_ifs at hk <;> omega
  intro x y hxy
  rcases x with x | (x | x) <;> rcases y with y | (y | y)
  · exact congrArg Sum.inl (shapeAVec_injective hxy)
  · exact absurd hxy (hAB x y)
  · exact absurd hxy (hAC x y)
  · exact absurd hxy.symm (hAB y x)
  · exact congrArg (Sum.inr ∘ Sum.inl) (shapeBVec_injective hxy)
  · exact absurd hxy (hBC x y)
  · exact absurd hxy.symm (hAC y x)
  · exact absurd hxy.symm (hBC y x)
  · exact congrArg (Sum.inr ∘ Sum.inr) (shapeCVec_injective hxy)


private theorem halfShell_exists : OMA.R_oeis_a127081_R1_H2_R1.H1 := by
  let e : Fin 144855 ≃ LeechHalfIdx := (Fintype.equivFinOfCardEq card_LeechHalfIdx).symm
  refine ⟨fun i => leechVec (e i), fun i => ⟨leechVec_half (e i), leechVec_norm_sq (e i)⟩, ?_⟩
  intro i j hij
  let d : Fin 24 → ℤ := fun k => leechVec (e i) k - leechVec (e j) k
  have hdne : d ≠ 0 := by
    intro h0
    have heq : leechVec (e i) = leechVec (e j) :=
      funext fun k => sub_eq_zero.mp (congrFun h0 k)
    exact hij (e.injective (leechVec_injective heq))
  have hdL : InLeech d := inLeech_sub (leechVec_inLeech (e i)) (leechVec_inLeech (e j))
  exact inLeech_norm_sq_ge hdL hdne

end OMA.P_oeis_a127081_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a127081_R1_H2_R1.H1 :=
  OMA.P_oeis_a127081_R1_H2_R1_H1.halfShell_exists

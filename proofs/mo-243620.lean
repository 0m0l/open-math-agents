import OMAStatements.S_mo_243620
import Mathlib.Init

/-!
# Proof of MathOverflow 243620

Complete first-principles constructive proof of `OMA.S_mo_243620.main`
(zero `Classical.choice`, sole Mathlib import `Mathlib.Init`).
All auxiliary declarations are `private`.
-/

namespace OMA.P_mo_243620

open OMA.S_mo_243620

/-! ## Section 1: Abelian Group and Quotient Exactness Helpers -/

private lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

private lemma ab_neg_add (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
        G.add_neg, G.add_zero, G.add_neg]
  have h2 := congrArg (G.add (G.neg (G.add a b))) h1
  rw [← G.add_assoc, G.add_comm (G.neg (G.add a b)), G.add_neg, G.zero_add, G.add_zero] at h2
  exact h2.symm

private lemma ab_neg_neg (G : AbGroup) (a : G.carrier) : G.neg (G.neg a) = a := by
  have h1 : G.add (G.neg a) a = G.zero := by rw [G.add_comm, G.add_neg]
  have h2 := congrArg (G.add (G.neg (G.neg a))) h1
  rw [← G.add_assoc, G.add_comm (G.neg (G.neg a)), G.add_neg, G.zero_add, G.add_zero] at h2
  exact h2.symm

private lemma ab_sub_self (G : AbGroup) (a : G.carrier) : G.sub a a = G.zero :=
  G.add_neg a

private lemma ab_sub_zero (G : AbGroup) (a : G.carrier) : G.sub a G.zero = a := by
  unfold AbGroup.sub
  rw [ab_neg_zero, G.add_zero]

private lemma ab_neg_sub (G : AbGroup) (a b : G.carrier) :
    G.neg (G.sub a b) = G.sub b a := by
  unfold AbGroup.sub
  rw [ab_neg_add, ab_neg_neg, G.add_comm]

private lemma ab_sub_trans (G : AbGroup) (a b c : G.carrier) :
    G.add (G.sub a b) (G.sub b c) = G.sub a c := by
  unfold AbGroup.sub
  rw [G.add_assoc, ← G.add_assoc (G.neg b), G.add_comm (G.neg b) b, G.add_neg, G.zero_add]

private lemma ab_add_sub_comm (G : AbGroup) (a b c d : G.carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

/-- Constructive `Quot.exact` for any equivalence relation (uses `propext`, zero `Classical.choice`). -/
private lemma quot_exact_equiv {α : Type} {r : α -> α -> Prop}
    (hr_refl : ∀ x, r x x)
    (hr_symm : ∀ x y, r x y -> r y x)
    (hr_trans : ∀ x y z, r x y -> r y z -> r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r -> Prop :=
    Quot.lift (fun x => r a x) (fun x y hxy =>
      propext ⟨fun hax => hr_trans a x y hax hxy, fun hay => hr_trans a y x hay (hr_symm x y hxy)⟩)
  have ha : P (Quot.mk r a) := hr_refl a
  rw [h] at ha
  exact ha

/-! ## Section 2: General Base-Change Exact Sequence (`Part 1`) -/

private lemma h1RedRel_refl (W : TorsionFreeWindow) (x : Z1Red W) : H1RedRel W x x :=
  ⟨W.C1.zero, W.C0.zero, by rw [ab_sub_self, W.s1_zero, W.d0_zero, W.C1.zero_add]⟩

private lemma h1RedRel_symm (W : TorsionFreeWindow) (x y : Z1Red W) (h : H1RedRel W x y) :
    H1RedRel W y x := by
  rcases h with ⟨w, u, hwu⟩
  refine ⟨W.C1.neg w, W.C0.neg u, ?_⟩
  rw [← ab_neg_sub, hwu, ab_neg_add, W.s1_neg, W.d0_neg]

private lemma h1RedRel_trans (W : TorsionFreeWindow) (x y z : Z1Red W)
    (h1 : H1RedRel W x y) (h2 : H1RedRel W y z) : H1RedRel W x z := by
  rcases h1 with ⟨w1, u1, hw1⟩
  rcases h2 with ⟨w2, u2, hw2⟩
  refine ⟨W.C1.add w1 w2, W.C0.add u1 u2, ?_⟩
  rw [← ab_sub_trans W.C1 x.val y.val z.val, hw1, hw2, W.s1_add, W.d0_add, ab_add_sub_comm]

private lemma h2Rel_refl (W : TorsionFreeWindow) (x : Z2 W) : H2Rel W x x :=
  ⟨W.C1.zero, by rw [ab_sub_self, W.d1_zero]⟩

private lemma h2Rel_symm (W : TorsionFreeWindow) (x y : Z2 W) (h : H2Rel W x y) :
    H2Rel W y x := by
  rcases h with ⟨u, hu⟩
  refine ⟨W.C1.neg u, ?_⟩
  rw [← ab_neg_sub, hu, W.d1_neg]

private lemma h2Rel_trans (W : TorsionFreeWindow) (x y z : Z2 W)
    (h1 : H2Rel W x y) (h2 : H2Rel W y z) : H2Rel W x z := by
  rcases h1 with ⟨u1, hu1⟩
  rcases h2 with ⟨u2, hu2⟩
  refine ⟨W.C1.add u1 u2, ?_⟩
  rw [← ab_sub_trans W.C2 x.val y.val z.val, hu1, hu2, W.d1_add]

private lemma d1_sub (W : TorsionFreeWindow) (a b : W.C1.carrier) :
    W.d1 (W.C1.sub a b) = W.C2.sub (W.d1 a) (W.d1 b) := by
  unfold AbGroup.sub
  rw [W.d1_add, W.d1_neg]

private lemma s2_sub (W : TorsionFreeWindow) (a b : W.C2.carrier) :
    W.s2 (W.C2.sub a b) = W.C2.sub (W.s2 a) (W.s2 b) := by
  unfold AbGroup.sub
  rw [W.s2_add, W.s2_neg]

private lemma part1_beta_inj (W : TorsionFreeWindow) (a b : H1ModS W)
    (h : baseChangeMap W a = baseChangeMap W b) : a = b := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      have hrel : H1RedRel W (liftZ1ToRed W x) (liftZ1ToRed W y) :=
        quot_exact_equiv (h1RedRel_refl W) (h1RedRel_symm W) (h1RedRel_trans W) h
      rcases hrel with ⟨w, u, hwu⟩
      have hd1 : W.s2 (W.d1 w) = W.s2 W.C2.zero := by
        have hstep := congrArg W.d1 hwu
        dsimp [liftZ1ToRed] at hstep
        rw [d1_sub, x.property, y.property, ab_sub_self,
            W.d1_add, W.d1_s1, W.d1_d0, W.C2.add_zero] at hstep
        rw [W.s2_zero]
        exact hstep.symm
      have hw : W.d1 w = W.C2.zero := W.s2_inj _ _ hd1
      exact Quot.sound ⟨⟨w, hw⟩, u, hwu⟩

private lemma part1_conn_exists (W : TorsionFreeWindow) (c : H1Red W) :
    ∃ h : H2 W, ConnectingRel W c h := by
  induction c using Quot.ind with
  | _ x =>
    rcases x.property with ⟨y, hy⟩
    have hdy : W.d2 y = W.C3.zero := by
      apply W.s3_inj
      rw [← W.d2_s2, ← hy, W.d2_d1, W.s3_zero]
    exact ⟨Quot.mk (H2Rel W) ⟨y, hdy⟩, x, ⟨y, hdy⟩, rfl, rfl, hy⟩

private lemma part1_conn_unique (W : TorsionFreeWindow) (c : H1Red W) (h1 h2 : H2 W)
    (hc1 : ConnectingRel W c h1) (hc2 : ConnectingRel W c h2) : h1 = h2 := by
  rcases hc1 with ⟨x1, y1, rfl, rfl, hxy1⟩
  rcases hc2 with ⟨x2, y2, hx12, rfl, hxy2⟩
  have hrel : H1RedRel W x1 x2 :=
    quot_exact_equiv (h1RedRel_refl W) (h1RedRel_symm W) (h1RedRel_trans W) hx12
  rcases hrel with ⟨w, u, hwu⟩
  have hs2 : W.s2 (W.C2.sub y1.val y2.val) = W.s2 (W.d1 w) := by
    rw [s2_sub, ← hxy1, ← hxy2, ← d1_sub, hwu, W.d1_add, W.d1_s1, W.d1_d0, W.C2.add_zero]
  have hy12 : W.C2.sub y1.val y2.val = W.d1 w := W.s2_inj _ _ hs2
  exact Quot.sound ⟨w, hy12⟩

private lemma part1_exact (W : TorsionFreeWindow) (c : H1Red W) :
    (∃ a : H1ModS W, baseChangeMap W a = c) ↔ ConnectingRel W c (H2Zero W) := by
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quot.ind with
    | _ x =>
      exact ⟨liftZ1ToRed W x, ⟨W.C2.zero, W.d2_zero⟩, rfl, rfl,
             Eq.trans x.property (Eq.symm W.s2_zero)⟩
  · rintro ⟨x, y, rfl, hy0, hxy⟩
    have hrel : H2Rel W y ⟨W.C2.zero, W.d2_zero⟩ :=
      quot_exact_equiv (h2Rel_refl W) (h2Rel_symm W) (h2Rel_trans W) hy0.symm
    rcases hrel with ⟨u, hu⟩
    rw [ab_sub_zero] at hu
    let x' : W.C1.carrier := W.C1.sub x.val (W.s1 u)
    have hx' : W.d1 x' = W.C2.zero := by
      change W.d1 (W.C1.sub x.val (W.s1 u)) = W.C2.zero
      rw [d1_sub, hxy, W.d1_s1, hu, ab_sub_self]
    refine ⟨Quot.mk (H1ModSRel W) ⟨x', hx'⟩, ?_⟩
    apply Quot.sound
    refine ⟨W.C1.neg u, W.C0.zero, ?_⟩
    change W.C1.sub (W.C1.sub x.val (W.s1 u)) x.val = W.C1.add (W.s1 (W.C1.neg u)) (W.d0 W.C0.zero)
    rw [W.s1_neg, W.d0_zero, W.C1.add_zero]
    unfold AbGroup.sub
    rw [W.C1.add_comm x.val (W.C1.neg (W.s1 u)), W.C1.add_assoc, W.C1.add_neg, W.C1.add_zero]

private lemma part1_conn_surj (W : TorsionFreeWindow) (y : Z2 W) (hy : IsSTorsionZ2 W y) :
    ∃ c : H1Red W, ConnectingRel W c (Quot.mk (H2Rel W) y) := by
  rcases hy with ⟨x, hx⟩
  let xr : Z1Red W := ⟨x, ⟨y.val, hx.symm⟩⟩
  exact ⟨Quot.mk (H1RedRel W) xr, xr, y, rfl, rfl, hx.symm⟩

private lemma part1_surj_iff (W : TorsionFreeWindow) :
    (∀ c : H1Red W, ∃ a : H1ModS W, baseChangeMap W a = c) ↔ H2STorsionFree W := by
  constructor
  · intro hsurj y hy
    rcases part1_conn_surj W y hy with ⟨c, hcy⟩
    rcases hsurj c with ⟨a, rfl⟩
    have hc0 : ConnectingRel W (baseChangeMap W a) (H2Zero W) :=
      (part1_exact W (baseChangeMap W a)).mp ⟨a, rfl⟩
    have hy0 : Quot.mk (H2Rel W) y = H2Zero W :=
      part1_conn_unique W (baseChangeMap W a) _ _ hcy hc0
    have hrel : H2Rel W y ⟨W.C2.zero, W.d2_zero⟩ :=
      quot_exact_equiv (h2Rel_refl W) (h2Rel_symm W) (h2Rel_trans W) hy0
    rcases hrel with ⟨u, hu⟩
    rw [ab_sub_zero] at hu
    exact ⟨u, hu⟩
  · intro htf c
    rcases part1_conn_exists W c with ⟨h, hch⟩
    rcases hch with ⟨x, y, rfl, rfl, hxy⟩
    have hy_tor : IsSTorsionZ2 W y := ⟨x.val, hxy.symm⟩
    rcases htf y hy_tor with ⟨u, hu⟩
    have hy0 : Quot.mk (H2Rel W) y = H2Zero W := by
      apply Quot.sound
      exact ⟨u, by rw [ab_sub_zero]; exact hu⟩
    exact (part1_exact W (Quot.mk (H1RedRel W) x)).mpr ⟨x, y, rfl, hy0.symm, hxy⟩

/-! ## Section 3: CommRingData and `altSum` Algebra Helpers -/

private lemma cr_neg_zero {K : Type} (R : CommRingData K) : R.neg R.zero = R.zero := by
  have h := R.add_neg R.zero; rw [R.zero_add] at h; exact h

private lemma cr_neg_add {K : Type} (R : CommRingData K) (a b : K) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
        R.add_neg, R.add_zero, R.add_neg]
  have h2 := congrArg (R.add (R.neg (R.add a b))) h1
  rw [← R.add_assoc, R.add_comm (R.neg (R.add a b)), R.add_neg, R.zero_add, R.add_zero] at h2
  exact h2.symm

private lemma cr_neg_neg {K : Type} (R : CommRingData K) (a : K) : R.neg (R.neg a) = a := by
  have h1 : R.add (R.neg a) a = R.zero := by rw [R.add_comm, R.add_neg]
  have h2 := congrArg (R.add (R.neg (R.neg a))) h1
  rw [← R.add_assoc, R.add_comm (R.neg (R.neg a)), R.add_neg, R.zero_add, R.add_zero] at h2
  exact h2.symm

private lemma cr_add_sub_comm {K : Type} (R : CommRingData K) (a b c d : K) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b c, R.add_assoc c, ← R.add_assoc]

private lemma cr_sub_add_cancel {K : Type} (R : CommRingData K) (a b : K) :
    R.add (R.sub a b) b = a := by
  unfold CommRingData.sub
  rw [R.add_assoc, R.add_comm (R.neg b) b, R.add_neg, R.add_zero]

private lemma cr_sub_zero {K : Type} (R : CommRingData K) (a : K) : R.sub a R.zero = a := by
  unfold CommRingData.sub; rw [cr_neg_zero, R.add_zero]


private lemma cr_add_sub_eq_sub_add {K : Type} (R : CommRingData K) (a b c d : K) :
    R.add (R.sub a b) (R.sub c d) = R.sub (R.add a c) (R.add b d) := by
  unfold CommRingData.sub
  rw [cr_neg_add, cr_add_sub_comm]

private lemma cr_add_zero_eq {K : Type} (R : CommRingData K) (a b : K)
    (h : R.add a b = R.zero) : a = R.neg b := by
  have h1 := congrArg (fun t => R.add t (R.neg b)) h
  rw [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at h1
  exact h1

private lemma altSum_add {K : Type} (R : CommRingData K) (f g : Nat -> K) (n : Nat) :
    altSum R (fun r => R.add (f r) (g r)) n = R.add (altSum R f n) (altSum R g n) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold altSum
    split
    · rw [ih, cr_add_sub_comm]
    · rw [ih, cr_add_sub_eq_sub_add]

private lemma altSum_zero_tail {K : Type} (R : CommRingData K) (g : Nat -> K) (n : Nat)
    (h : ∀ r, 1 ≤ r -> r ≤ n -> g r = R.zero) :
    altSum R g n = g 0 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    have hprev := ih (fun r hr1 hr2 => h r hr1 (Nat.le_trans hr2 (Nat.le_succ n')))
    have hlast : g (n' + 1) = R.zero := h (n' + 1) (Nat.succ_pos n') (Nat.le_refl _)
    unfold altSum
    split
    · rw [hprev, hlast, R.add_zero]
    · rw [hprev, hlast, cr_sub_zero]

private lemma altSum_all_zero {K : Type} (R : CommRingData K) (g : Nat -> K) (n : Nat)
    (h : ∀ r, r ≤ n -> g r = R.zero) :
    altSum R g n = R.zero := by
  rw [altSum_zero_tail R g n (fun r _ hr => h r hr)]
  exact h 0 (Nat.zero_le n)

/-- Telescoping identity: `altSum (fun r => (if r = 0 then 0 else h (r - 1)) + h r) n`
equals `(-1)^n * h n`! Specifically, if `h n = 0`, the alternating sum is `0`. -/
private lemma altSum_telescope {K : Type} (R : CommRingData K) (h : Nat -> K) (n : Nat) :
    altSum R (fun r => R.add (match r with | 0 => R.zero | r' + 1 => h r') (h r)) n =
      if n % 2 = 0 then h n else R.neg (h n) := by
  induction n with
  | zero =>
    change R.add R.zero (h 0) = h 0
    exact R.zero_add (h 0)
  | succ n' ih =>
    unfold altSum
    rw [ih]
    split
    · rename_i heven
      have hodd : ¬ (n' % 2 = 0) := by omega
      rw [if_neg hodd]
      rw [← R.add_assoc, R.add_comm (R.neg (h n')) (h n'), R.add_neg, R.zero_add]
    · rename_i hodd
      have heven : n' % 2 = 0 := by omega
      rw [if_pos heven]
      unfold CommRingData.sub
      rw [cr_neg_add, ← R.add_assoc, R.add_neg, R.zero_add]

/-- Consequence of telescoping when `h n = 0` (used for `skewNormalForm` vanishing on `I`). -/
private lemma altSum_telescope_zero {K : Type} (R : CommRingData K) (h : Nat -> K) (n : Nat)
    (hn : h n = R.zero) :
    altSum R (fun r => R.add (match r with | 0 => R.zero | r' + 1 => h r') (h r)) n = R.zero := by
  rw [altSum_telescope, hn]
  split
  · rfl
  · exact cr_neg_zero R

private lemma altSum_congr {K : Type} (R : CommRingData K) (f g : Nat -> K) (n : Nat)
    (h : ∀ r, r ≤ n -> f r = g r) :
    altSum R f n = altSum R g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n' ih =>
    unfold altSum
    rw [ih (fun r hr => h r (Nat.le_trans hr (Nat.le_succ n'))), h (n' + 1) (Nat.le_refl _)]

/-- Adding `altSum` at `i` and `altSum` shifted by 1 at `i - 1` cancels everything except `g 0`! -/
private lemma altSum_shift_cancel {K : Type} (R : CommRingData K) (f : Nat -> Nat -> K)
    (i : Nat) (j : Nat) :
    R.add (altSum R (fun r => f (i + 1 - r) (j + r)) (i + 1))
          (altSum R (fun r => f (i - r) (j + 1 + r)) i) = f (i + 1) j := by
  -- Prove for general `m ≤ i` that `altSum (fun r => f (i+1-r) (j+r)) (m+1) + altSum (fun r => f (i-r) (j+1+r)) m = f (i+1) j`
  have hgen : ∀ m, m ≤ i ->
      R.add (altSum R (fun r => f (i + 1 - r) (j + r)) (m + 1))
            (altSum R (fun r => f (i - r) (j + 1 + r)) m) = f (i + 1) j := by
    intro m hm
    induction m with
    | zero =>
      change R.add (R.sub (f (i + 1) j) (f i (j + 1))) (f i (j + 1)) = f (i + 1) j
      exact cr_sub_add_cancel R _ _
    | succ m' ih =>
      have hprev := ih (Nat.le_trans (Nat.le_succ m') hm)
      have hsub_eq : i + 1 - (m' + 1 + 1) = i - (m' + 1) := by omega
      have hadd_eq : j + (m' + 1 + 1) = j + 1 + (m' + 1) := by omega
      unfold altSum
      split
      · rename_i heven
        have hodd : ¬ ((m' + 1) % 2 = 0) := by omega
        rw [if_neg hodd]
        rw [hsub_eq, hadd_eq]
        unfold CommRingData.sub
        rw [R.add_assoc, ← R.add_assoc (f (i - (m' + 1)) (j + 1 + (m' + 1))),
            R.add_comm (f (i - (m' + 1)) (j + 1 + (m' + 1))) (altSum R (fun r => f (i - r) (j + 1 + r)) m'),
            R.add_assoc (altSum R (fun r => f (i - r) (j + 1 + r)) m'),
            R.add_neg, R.add_zero]
        exact hprev
      · rename_i hodd
        have heven : (m' + 1) % 2 = 0 := by omega
        rw [if_pos heven]
        rw [hsub_eq, hadd_eq]
        unfold CommRingData.sub
        rw [R.add_assoc, ← R.add_assoc (R.neg (f (i - (m' + 1)) (j + 1 + (m' + 1)))),
            R.add_comm (R.neg (f (i - (m' + 1)) (j + 1 + (m' + 1)))) (altSum R (fun r => f (i - r) (j + 1 + r)) m'),
            R.add_assoc (altSum R (fun r => f (i - r) (j + 1 + r)) m'),
            R.add_comm (R.neg _) (f (i - (m' + 1)) (j + 1 + (m' + 1))),
            R.add_neg, R.add_zero]
        exact hprev
  exact hgen i (Nat.le_refl i)

/-! ## Section 4: Flatness of `E = A / I` over `K[t]` (`Part 2a`) -/

private lemma freeFiber_ext {K : Type} (R : CommRingData K) (a b : FreeFiber K R)
    (hu : a.eu = b.eu) (hy : a.ey = b.ey) (hz : a.ez = b.ez) : a = b := by
  cases a; cases b; simp only [FreeFiber.mk.injEq] at *; exact ⟨hu, hy, hz⟩

private lemma part2a_section_retract {K : Type} (R : CommRingData K) (b : FreeFiber K R) :
    skewNormalForm R (skewSection R b) = b := by
  apply freeFiber_ext
  · apply Subtype.ext; funext i
    change altSum R (fun r => (skewSection R b).val (i - r) (r + 1) 0 0) i = b.eu.val i
    rw [altSum_zero_tail R _ i (fun r hr1 _ => by
      cases r with
      | zero => cases hr1
      | succ r' => rfl)]
    rfl
  · funext k; apply Subtype.ext; funext i; rfl
  · funext l
    cases l with
    | zero => apply Subtype.ext; funext i; rfl
    | succ l' =>
      apply Subtype.ext; funext i
      change altSum R (fun r => (skewSection R b).val (i - r) r 0 (l' + 1)) i = (b.ez (l' + 1)).val i
      rw [altSum_zero_tail R _ i (fun r hr1 _ => by
        cases r with
        | zero => cases hr1
        | succ r' =>
          cases r' <;> rfl)]
      rfl

private lemma part2a_nf_mulT {K : Type} (R : CommRingData K) (f : Poly4 K R) :
    skewNormalForm R (Poly4.mulT R f) = FreeFiber.mulT R (skewNormalForm R f) := by
  apply freeFiber_ext
  · apply Subtype.ext; funext i
    cases i with
    | zero => rfl
    | succ i' =>
      change altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) (i' + 1) =
        altSum R (fun r => f.val (i' - r) (r + 1) 0 0) i'
      have hlast : (Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 2) 0 0 = R.zero := by
        rw [Nat.sub_self]; rfl
      have hcongr : altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) i' =
          altSum R (fun r => f.val (i' - r) (r + 1) 0 0) i' := by
        apply altSum_congr
        intro r hr
        have hsub : i' + 1 - r = (i' - r) + 1 := by omega
        rw [hsub]; rfl
      change (if (i' + 1) % 2 = 0 then
        R.add (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) i')
              ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 2) 0 0)
      else
        R.sub (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) i')
              ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 2) 0 0)) =
        altSum R (fun r => f.val (i' - r) (r + 1) 0 0) i'
      split
      · rw [hcongr, hlast, R.add_zero]
      · rw [hcongr, hlast, cr_sub_zero]
  · funext k; apply Subtype.ext; funext i; cases i <;> rfl
  · funext l
    cases l with
    | zero => apply Subtype.ext; funext i; cases i <;> rfl
    | succ l' =>
      apply Subtype.ext; funext i
      cases i with
      | zero => rfl
      | succ i' =>
        change altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) (i' + 1) =
          altSum R (fun r => f.val (i' - r) r 0 (l' + 1)) i'
        have hlast : (Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1) 0 (l' + 1) = R.zero := by
          rw [Nat.sub_self]; rfl
        have hcongr : altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) i' =
            altSum R (fun r => f.val (i' - r) r 0 (l' + 1)) i' := by
          apply altSum_congr
          intro r hr
          have hsub : i' + 1 - r = (i' - r) + 1 := by omega
          rw [hsub]; rfl
        change (if (i' + 1) % 2 = 0 then
          R.add (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) i')
                ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1) 0 (l' + 1))
        else
          R.sub (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) i')
                ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1) 0 (l' + 1))) =
          altSum R (fun r => f.val (i' - r) r 0 (l' + 1)) i'
        split
        · rw [hcongr, hlast, R.add_zero]
        · rw [hcongr, hlast, cr_sub_zero]

private lemma nf_vanish_skewD1 {K : Type} (R : CommRingData K) (v : Poly4Vec4 K R) :
    skewNormalForm R (skewD1 R v) = FreeFiber.zero R := by
  have h1_eu : ∀ i, altSum R (fun r => (Poly4.mulX R (Poly4.mulU R v.1)).val (i - r) (r + 1) 0 0) i = R.zero := by
    intro i
    let h : Nat -> K := fun r => if r < i then v.1.val (i - 1 - r) r 0 0 else R.zero
    have hcongr : altSum R (fun r => (Poly4.mulX R (Poly4.mulU R v.1)).val (i - r) (r + 1) 0 0) i =
        altSum R (fun r => R.add (match r with | 0 => R.zero | r' + 1 => h r') (h r)) i := by
      apply altSum_congr
      intro r hr
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.add, h]
      cases r with
      | zero =>
        cases i with
        | zero => rfl
        | succ i' =>
          have hlt : 0 < i' + 1 := Nat.succ_pos i'
          rw [if_pos hlt]
          rfl
      | succ r' =>
        dsimp only
        have hlt1 : r' < i := by omega
        rw [if_pos hlt1]
        have hsub1 : i - 1 - r' = i - (r' + 1) := by omega
        rw [hsub1]
        by_cases hlt2 : r' + 1 < i
        · rw [if_pos hlt2]
          have hsub2 : i - (r' + 1) = (i - 1 - (r' + 1)) + 1 := by omega
          rw [hsub2]
        · rw [if_neg hlt2]
          have heq : i - (r' + 1) = 0 := by omega
          rw [heq]
    rw [hcongr]
    exact altSum_telescope_zero R h i (by dsimp [h]; rw [if_neg (Nat.lt_irrefl i)])
  have h1_ez : ∀ l' i, altSum R (fun r => (Poly4.mulX R (Poly4.mulU R v.1)).val (i - r) r 0 (l' + 1)) i = R.zero := by
    intro l' i
    let h : Nat -> K := fun r =>
      if r = 0 then R.zero
      else if r < i then v.1.val (i - 1 - r) (r - 1) 0 (l' + 1)
      else R.zero
    have hcongr : altSum R (fun r => (Poly4.mulX R (Poly4.mulU R v.1)).val (i - r) r 0 (l' + 1)) i =
        altSum R (fun r => R.add (match r with | 0 => R.zero | r' + 1 => h r') (h r)) i := by
      apply altSum_congr
      intro r hr
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.add, h]
      cases r with
      | zero =>
        cases i with
        | zero => rfl
        | succ _ => rfl
      | succ r' =>
        cases r' with
        | zero =>
          cases i with
          | zero => cases hr
          | succ i' =>
            cases i' with
            | zero => rfl
            | succ i'' =>
              have hlt : 1 < i'' + 2 := by omega
              rw [if_neg (by omega), if_pos hlt]
              rfl
        | succ r'' =>
          dsimp only
          have hne1 : r'' + 1 ≠ 0 := by omega
          have hlt1 : r'' + 1 < i := by omega
          rw [if_neg hne1, if_pos hlt1]
          have hsub1 : i - 1 - (r'' + 1) = i - (r'' + 2) := by omega
          rw [hsub1]
          rw [if_neg (by omega)]
          by_cases hlt2 : r'' + 2 < i
          · rw [if_pos hlt2]
            have hsub2 : i - (r'' + 2) = (i - 1 - (r'' + 2)) + 1 := by omega
            rw [hsub2]; rfl
          · rw [if_neg hlt2]
            have heq : i - (r'' + 2) = 0 := by omega
            rw [heq]; rfl
    rw [hcongr]
    exact altSum_telescope_zero R h i (by
      dsimp [h]
      by_cases hi : i = 0
      · rw [if_pos hi]
      · rw [if_neg hi, if_neg (Nat.lt_irrefl i)])
  have h2_ez : ∀ l' i, altSum R (fun r => (Poly4.mulX R (Poly4.mulZ R v.2.1)).val (i - r) r 0 (l' + 1)) i = R.zero := by
    intro l' i
    let h : Nat -> K := fun r => if r < i then v.2.1.val (i - 1 - r) r 0 l' else R.zero
    have hcongr : altSum R (fun r => (Poly4.mulX R (Poly4.mulZ R v.2.1)).val (i - r) r 0 (l' + 1)) i =
        altSum R (fun r => R.add (match r with | 0 => R.zero | r' + 1 => h r') (h r)) i := by
      apply altSum_congr
      intro r hr
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.add, h]
      cases r with
      | zero =>
        cases i with
        | zero => rfl
        | succ i' =>
          have hlt : 0 < i' + 1 := Nat.succ_pos i'
          rw [if_pos hlt]; rfl
      | succ r' =>
        dsimp only
        have hlt1 : r' < i := by omega
        rw [if_pos hlt1]
        have hsub1 : i - 1 - r' = i - (r' + 1) := by omega
        rw [hsub1]
        by_cases hlt2 : r' + 1 < i
        · rw [if_pos hlt2]
          have hsub2 : i - (r' + 1) = (i - 1 - (r' + 1)) + 1 := by omega
          rw [hsub2]
        · rw [if_neg hlt2]
          have heq : i - (r' + 1) = 0 := by omega
          rw [heq]
    rw [hcongr]
    exact altSum_telescope_zero R h i (by dsimp [h]; rw [if_neg (Nat.lt_irrefl i)])
  apply freeFiber_ext
  · apply Subtype.ext; funext i
    change altSum R (fun r => (skewD1 R v).val (i - r) (r + 1) 0 0) i = R.zero
    have hcongr : altSum R (fun r => (skewD1 R v).val (i - r) (r + 1) 0 0) i =
        altSum R (fun r => (Poly4.mulX R (Poly4.mulU R v.1)).val (i - r) (r + 1) 0 0) i := by
      apply altSum_congr; intro r _
      dsimp [skewD1, Poly4.add, Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulY, Poly4.mulZ]
      have h0 : R.add R.zero R.zero = R.zero := R.zero_add R.zero
      cases (i - r) <;> rw [h0, R.add_zero, R.add_zero]
    rw [hcongr, h1_eu]
  · funext k; apply Subtype.ext; funext i
    change (skewD1 R v).val i 0 (k + 1) 0 = R.zero
    cases i <;> dsimp [skewD1, Poly4.add, Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulY, Poly4.mulZ] <;> simp only [R.zero_add]
  · funext l
    cases l with
    | zero =>
      apply Subtype.ext; funext i
      change (skewD1 R v).val i 0 0 0 = R.zero
      cases i <;> dsimp [skewD1, Poly4.add, Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulY, Poly4.mulZ] <;> simp only [R.zero_add]
    | succ l' =>
      apply Subtype.ext; funext i
      change altSum R (fun r => (skewD1 R v).val (i - r) r 0 (l' + 1)) i = R.zero
      have hcongr : altSum R (fun r => (skewD1 R v).val (i - r) r 0 (l' + 1)) i =
          altSum R (fun r => R.add ((Poly4.mulX R (Poly4.mulU R v.1)).val (i - r) r 0 (l' + 1))
                                   ((Poly4.mulX R (Poly4.mulZ R v.2.1)).val (i - r) r 0 (l' + 1))) i := by
        apply altSum_congr; intro r _
        dsimp [skewD1, Poly4.add, Poly4.mulY]
        rw [R.zero_add, R.add_zero]
      rw [hcongr, altSum_add, h1_ez, h2_ez, R.zero_add]

/-- Explicit decomposition `f - skewSection (skewNormalForm f) ∈ I`, proving `ker(Phi) ⊆ I`. -/
private lemma sub_section_nf_in_ideal {K : Type} (R : CommRingData K) (f : Poly4 K R)
    (hf0 : skewNormalForm R f = FreeFiber.zero R) : InSkewIdeal R f := by
  have heu0 : ∀ i, altSum R (fun r => f.val (i - r) (r + 1) 0 0) i = R.zero := by
    intro i; exact congrArg (fun b => b.eu.val i) hf0
  have hey0 : ∀ k i, f.val i 0 (k + 1) 0 = R.zero := by
    intro k i; exact congrArg (fun b => (b.ey k).val i) hf0
  have hez00 : ∀ i, f.val i 0 0 0 = R.zero := by
    intro i; exact congrArg (fun b => (b.ez 0).val i) hf0
  have hezS0 : ∀ l' i, altSum R (fun r => f.val (i - r) r 0 (l' + 1)) i = R.zero := by
    intro l' i; exact congrArg (fun b => (b.ez (l' + 1)).val i) hf0
  let v1 : Poly4 K R :=
    ⟨fun i j k l =>
      match k, l with
      | 0, 0 => altSum R (fun r => f.val (i - r) (j + 2 + r) 0 0) i
      | _, _ => R.zero, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N + N, fun i j k l h => ?_⟩
      cases k with
      | succ _ => rfl
      | zero =>
        cases l with
        | succ _ => rfl
        | zero =>
          apply altSum_all_zero
          intro r hr
          apply hf
          rcases h with h | h | h | h
          · by_cases hN : N ≤ j + 2 + r
            · exact Or.inr (Or.inl hN)
            · left; omega
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))⟩
  let v2 : Poly4 K R :=
    ⟨fun i j k l =>
      match k with
      | 0 => altSum R (fun r => f.val (i - r) (j + 1 + r) 0 (l + 1)) i
      | _ + 1 => R.zero, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N + N, fun i j k l h => ?_⟩
      cases k with
      | succ _ => rfl
      | zero =>
        apply altSum_all_zero
        intro r hr
        apply hf
        rcases h with h | h | h | h
        · by_cases hN : N ≤ j + 1 + r
          · exact Or.inr (Or.inl hN)
          · left; omega
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))⟩
  let v3 : Poly4 K R :=
    ⟨fun i j k l => f.val i (j + 1) (k + 1) l, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N, fun i j k l h => hf i (j + 1) (k + 1) l ?_⟩
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr h))⟩
  let v4 : Poly4 K R :=
    ⟨fun i j k l => match j with | 0 => f.val i 0 (k + 1) (l + 1) | _ + 1 => R.zero, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N, fun i j k l h => ?_⟩
      cases j with
      | succ _ => rfl
      | zero =>
        apply hf
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))⟩
  refine ⟨(v1, v2, v3, v4), ?_⟩
  apply Subtype.ext; funext i j k l
  dsimp [skewD1, Poly4.add, Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulY, Poly4.mulZ, v1, v2, v3, v4]
  cases k with
  | succ k' =>
    cases j with
    | zero =>
      cases l with
      | zero =>
        cases i <;> simp only [R.zero_add] <;> exact (hey0 k' _).symm
      | succ l' =>
        cases i <;> simp only [R.zero_add]
    | succ j' =>
      cases l with
      | zero =>
        cases j' <;> cases i <;> simp only [R.zero_add, R.add_zero]
      | succ l' =>
        cases j' <;> cases i <;> simp only [R.zero_add, R.add_zero]
  | zero =>
    simp only [R.zero_add, R.add_zero]
    cases l with
    | zero =>
      cases j with
      | zero =>
        cases i <;> simp only [R.zero_add] <;> exact (hez00 _).symm
      | succ j' =>
        cases j' with
        | zero =>
          cases i with
          | zero =>
            simp only [R.zero_add]
            exact (heu0 0).symm
          | succ i' =>
            simp only [R.zero_add, R.add_zero]
            have hsc := altSum_shift_cancel R (fun a b => f.val a (b + 1) 0 0) i' 0
            have h0 := heu0 (i' + 1)
            have hcongr1 : altSum R (fun r => f.val (i' + 1 - r) (0 + r + 1) 0 0) (i' + 1) = R.zero := by
              refine Eq.trans ?_ h0
              apply altSum_congr; intro r _
              have he : 0 + r + 1 = r + 1 := by omega
              rw [he]
            have hcongr2 : altSum R (fun r => f.val (i' - r) (0 + 1 + r + 1) 0 0) i' =
                altSum R (fun r => f.val (i' - r) (0 + 2 + r) 0 0) i' := by
              apply altSum_congr; intro r _
              have he : 0 + 1 + r + 1 = 0 + 2 + r := by omega
              rw [he]
            rw [hcongr1, R.zero_add, hcongr2] at hsc
            exact hsc
        | succ j'' =>
          cases i with
          | zero =>
            simp only [R.zero_add, R.add_zero]
            rfl
          | succ i' =>
            simp only [R.zero_add, R.add_zero]
            have hsc := altSum_shift_cancel R (fun a b => f.val a (b + 2) 0 0) i' j''
            have hcongr1 : altSum R (fun r => f.val (i' + 1 - r) (j'' + r + 2) 0 0) (i' + 1) =
                altSum R (fun r => f.val (i' + 1 - r) (j'' + 2 + r) 0 0) (i' + 1) := by
              apply altSum_congr; intro r _
              have he : j'' + r + 2 = j'' + 2 + r := by omega
              rw [he]
            have hcongr2 : altSum R (fun r => f.val (i' - r) (j'' + 1 + r + 2) 0 0) i' =
                altSum R (fun r => f.val (i' - r) (j'' + 1 + 2 + r) 0 0) i' := by
              apply altSum_congr; intro r _
              have he : j'' + 1 + r + 2 = j'' + 1 + 2 + r := by omega
              rw [he]
            rw [hcongr1, hcongr2] at hsc
            exact hsc
    | succ l' =>
      cases j with
      | zero =>
        cases i with
        | zero =>
          simp only [R.zero_add]
          exact (hezS0 l' 0).symm
        | succ i' =>
          simp only [R.zero_add]
          have hsc := altSum_shift_cancel R (fun a b => f.val a b 0 (l' + 1)) i' 0
          have h0 := hezS0 l' (i' + 1)
          have hcongr1 : altSum R (fun r => f.val (i' + 1 - r) (0 + r) 0 (l' + 1)) (i' + 1) = R.zero := by
            refine Eq.trans ?_ h0
            apply altSum_congr; intro r _
            have he : 0 + r = r := by omega
            rw [he]
          rw [hcongr1, R.zero_add] at hsc
          exact hsc
      | succ j' =>
        cases i with
        | zero =>
          cases j' <;> simp only [R.zero_add, R.add_zero] <;> rfl
        | succ i' =>
          cases j' <;> simp only [R.zero_add]
          · have hsc := altSum_shift_cancel R (fun a b => f.val a (b + 1) 0 (l' + 1)) i' 0
            have hcongr1 : altSum R (fun r => f.val (i' + 1 - r) (0 + r + 1) 0 (l' + 1)) (i' + 1) =
                altSum R (fun r => f.val (i' + 1 - r) (0 + 1 + r) 0 (l' + 1)) (i' + 1) := by
              apply altSum_congr; intro r _
              have he : 0 + r + 1 = 0 + 1 + r := by omega
              rw [he]
            have hcongr2 : altSum R (fun r => f.val (i' - r) (0 + 1 + r + 1) 0 (l' + 1)) i' =
                altSum R (fun r => f.val (i' - r) (0 + 1 + 1 + r) 0 (l' + 1)) i' := by
              apply altSum_congr; intro r _
              have he : 0 + 1 + r + 1 = 0 + 1 + 1 + r := by omega
              rw [he]
            rw [hcongr1, hcongr2] at hsc
            exact hsc
          · rename_i j''
            have hsc := altSum_shift_cancel R (fun a b => f.val a (b + 1) 0 (l' + 1)) i' (j'' + 1)
            have hcongr1 : altSum R (fun r => f.val (i' + 1 - r) ((j'' + 1) + r + 1) 0 (l' + 1)) (i' + 1) =
                altSum R (fun r => f.val (i' + 1 - r) ((j'' + 1) + 1 + r) 0 (l' + 1)) (i' + 1) := by
              apply altSum_congr; intro r _
              have he : (j'' + 1) + r + 1 = (j'' + 1) + 1 + r := by omega
              rw [he]
            have hcongr2 : altSum R (fun r => f.val (i' - r) ((j'' + 1) + 1 + r + 1) 0 (l' + 1)) i' =
                altSum R (fun r => f.val (i' - r) ((j'' + 1) + 1 + 1 + r) 0 (l' + 1)) i' := by
              apply altSum_congr; intro r _
              have he : (j'' + 1) + 1 + r + 1 = (j'' + 1) + 1 + 1 + r := by omega
              rw [he]
            rw [hcongr1, hcongr2] at hsc
            exact hsc

private lemma part2a_ideal_iff {K : Type} (R : CommRingData K) (f : Poly4 K R) :
    InSkewIdeal R f ↔ skewNormalForm R f = FreeFiber.zero R := by
  constructor
  · rintro ⟨v, rfl⟩; exact nf_vanish_skewD1 R v
  · exact sub_section_nf_in_ideal R f

private lemma part2a_t_torsion_free {K : Type} (R : CommRingData K) (f : Poly4 K R)
    (h : InSkewIdeal R (Poly4.mulT R f)) : InSkewIdeal R f := by
  have hnf : FreeFiber.mulT R (skewNormalForm R f) = FreeFiber.zero R := by
    rw [← part2a_nf_mulT, (part2a_ideal_iff R _).mp h]
  apply (part2a_ideal_iff R f).mpr
  apply freeFiber_ext
  · apply Subtype.ext; funext i
    exact congrArg (fun b => b.eu.val (i + 1)) hnf
  · funext k; apply Subtype.ext; funext i
    exact congrArg (fun b => (b.ey k).val (i + 1)) hnf
  · funext l; apply Subtype.ext; funext i
    exact congrArg (fun b => (b.ez l).val (i + 1)) hnf

/-! ## Section 5: Exactness of the Length-3 Free Resolution (`Part 2b`) -/

private lemma mulY_inj {K : Type} (R : CommRingData K) (a b : Poly4 K R)
    (h : Poly4.mulY R a = Poly4.mulY R b) : a = b := by
  apply Subtype.ext; funext i j k l
  exact congrArg (fun f => f.val i j (k + 1) l) h

private lemma mulZ_inj {K : Type} (R : CommRingData K) (a b : Poly4 K R)
    (h : Poly4.mulZ R a = Poly4.mulZ R b) : a = b := by
  apply Subtype.ext; funext i j k l
  exact congrArg (fun f => f.val i j k (l + 1)) h

private lemma mulZ_mulY_syzygy {K : Type} (R : CommRingData K) (a b : Poly4 K R)
    (h : Poly4.add R (Poly4.mulZ R a) (Poly4.mulY R b) = Poly4.zero R) :
    ∃ q : Poly4 K R, a = Poly4.mulY R q ∧ b = Poly4.neg R (Poly4.mulZ R q) := by
  let q : Poly4 K R :=
    ⟨fun i j k l => a.val i j (k + 1) l, by
      rcases a.property with ⟨N, ha⟩
      refine ⟨N, fun i j k l hN => ha i j (k + 1) l ?_⟩
      rcases hN with hN | hN | hN | hN
      · exact Or.inl hN
      · exact Or.inr (Or.inl hN)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr hN))⟩
  refine ⟨q, ?_, ?_⟩
  · apply Subtype.ext; funext i j k l
    cases k with
    | zero =>
      have hl := congrArg (fun f => f.val i j 0 (l + 1)) h
      change R.add (a.val i j 0 l) R.zero = R.zero at hl
      rw [R.add_zero] at hl
      exact hl
    | succ _ => rfl
  · apply Subtype.ext; funext i j k l
    cases l with
    | zero =>
      have hk := congrArg (fun f => f.val i j (k + 1) 0) h
      change R.add R.zero (b.val i j k 0) = R.zero at hk
      rw [R.zero_add] at hk
      rw [hk]; exact (cr_neg_zero R).symm
    | succ l' =>
      have hkl := congrArg (fun f => f.val i j (k + 1) (l' + 1)) h
      change R.add (a.val i j (k + 1) l') (b.val i j k (l' + 1)) = R.zero at hkl
      rw [R.add_comm] at hkl
      exact cr_add_zero_eq R _ _ hkl

private lemma mulU_mulZ_syzygy {K : Type} (R : CommRingData K) (a b : Poly4 K R)
    (h : Poly4.add R (Poly4.mulU R a) (Poly4.mulZ R b) = Poly4.zero R) :
    ∃ q : Poly4 K R, a = Poly4.mulZ R q ∧ b = Poly4.neg R (Poly4.mulU R q) := by
  let q : Poly4 K R :=
    ⟨fun i j k l => a.val i j k (l + 1), by
      rcases a.property with ⟨N, ha⟩
      refine ⟨N, fun i j k l hN => ha i j k (l + 1) ?_⟩
      rcases hN with hN | hN | hN | hN
      · exact Or.inl hN
      · exact Or.inr (Or.inl hN)
      · exact Or.inr (Or.inr (Or.inl hN))
      · exact Or.inr (Or.inr (Or.inr (by omega)))⟩
  refine ⟨q, ?_, ?_⟩
  · apply Subtype.ext; funext i j k l
    cases l with
    | zero =>
      have hj := congrArg (fun f => f.val i (j + 1) k 0) h
      change R.add (a.val i j k 0) R.zero = R.zero at hj
      rw [R.add_zero] at hj
      exact hj
    | succ _ => rfl
  · apply Subtype.ext; funext i j k l
    cases j with
    | zero =>
      have hl := congrArg (fun f => f.val i 0 k (l + 1)) h
      change R.add R.zero (b.val i 0 k l) = R.zero at hl
      rw [R.zero_add] at hl
      rw [hl]; exact (cr_neg_zero R).symm
    | succ j' =>
      have hjl := congrArg (fun f => f.val i (j' + 1) k (l + 1)) h
      change R.add (a.val i j' k (l + 1)) (b.val i (j' + 1) k l) = R.zero at hjl
      rw [R.add_comm] at hjl
      exact cr_add_zero_eq R _ _ hjl

private lemma mulX_mulY_syzygy {K : Type} (R : CommRingData K) (a b : Poly4 K R)
    (h : Poly4.add R (Poly4.mulX R a) (Poly4.mulY R b) = Poly4.zero R) :
    ∃ q : Poly4 K R, a = Poly4.mulY R q ∧ b = Poly4.neg R (Poly4.mulX R q) := by
  have ha0 : ∀ i j l, a.val i j 0 l = R.zero := by
    intro i
    induction i with
    | zero =>
      intro j l
      have h0 := congrArg (fun f => f.val 0 (j + 1) 0 l) h
      change R.add (R.add (a.val 0 j 0 l) R.zero) R.zero = R.zero at h0
      rw [R.add_zero, R.add_zero] at h0
      exact h0
    | succ i' ih =>
      intro j l
      have h1 := congrArg (fun f => f.val (i' + 1) (j + 1) 0 l) h
      change R.add (R.add (a.val (i' + 1) j 0 l) (a.val i' (j + 1) 0 l)) R.zero = R.zero at h1
      rw [ih (j + 1) l, R.add_zero, R.add_zero] at h1
      exact h1
  let q : Poly4 K R :=
    ⟨fun i j k l => a.val i j (k + 1) l, by
      rcases a.property with ⟨N, ha⟩
      refine ⟨N, fun i j k l hN => ha i j (k + 1) l ?_⟩
      rcases hN with hN | hN | hN | hN
      · exact Or.inl hN
      · exact Or.inr (Or.inl hN)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr hN))⟩
  refine ⟨q, ?_, ?_⟩
  · apply Subtype.ext; funext i j k l
    cases k with
    | zero => exact ha0 i j l
    | succ _ => rfl
  · apply Subtype.ext; funext i j k l
    have hk := congrArg (fun f => f.val i j (k + 1) l) h
    change R.add ((Poly4.mulX R a).val i j (k + 1) l) (b.val i j k l) = R.zero at hk
    have hxq : (Poly4.mulX R a).val i j (k + 1) l = (Poly4.mulX R q).val i j k l := by
      cases j <;> cases i <;> rfl
    rw [hxq, R.add_comm] at hk
    exact cr_add_zero_eq R _ _ hk

private lemma part2b_d3_inj {K : Type} (R : CommRingData K) (q1 q2 : Poly4 K R)
    (h : skewD3 R q1 = skewD3 R q2) : q1 = q2 :=
  mulY_inj R q1 q2 (congrArg Prod.fst h)

private lemma part2b_exact_d2 {K : Type} (R : CommRingData K) (p : Poly4Vec4 K R) :
    skewD2 R p = (poly4Vec4AbGroup R).zero ↔ ∃ q, skewD3 R q = p := by
  constructor
  · intro hp
    have h1 : Poly4.add R (Poly4.mulZ R p.1) (Poly4.mulY R p.2.2.1) = Poly4.zero R :=
      congrArg Prod.fst hp
    have h2 : Poly4.add R (Poly4.neg R (Poly4.mulU R p.1)) (Poly4.mulY R p.2.2.2) = Poly4.zero R :=
      congrArg (fun v => v.2.1) hp
    have h3 : Poly4.add R (Poly4.mulZ R p.2.1) (Poly4.neg R (Poly4.mulX R p.2.2.1)) = Poly4.zero R :=
      congrArg (fun v => v.2.2.1) hp
    rcases mulZ_mulY_syzygy R p.1 p.2.2.1 h1 with ⟨q, hp1, hp3⟩
    have hp4 : p.2.2.2 = Poly4.mulU R q := by
      apply mulY_inj R
      apply Subtype.ext; funext i j k l
      have h2' := congrArg (fun f => f.val i j k l) h2
      rw [hp1] at h2'
      change R.add (R.neg ((Poly4.mulU R (Poly4.mulY R q)).val i j k l))
                   ((Poly4.mulY R p.2.2.2).val i j k l) = R.zero at h2'
      have hUY : (Poly4.mulU R (Poly4.mulY R q)).val i j k l = (Poly4.mulY R (Poly4.mulU R q)).val i j k l := by
        cases j <;> cases k <;> rfl
      rw [hUY, R.add_comm] at h2'
      have heq := cr_add_zero_eq R _ _ h2'
      rw [cr_neg_neg] at heq
      exact heq
    have hp2 : p.2.1 = Poly4.neg R (Poly4.mulX R q) := by
      apply mulZ_inj R
      apply Subtype.ext; funext i j k l
      have h3' := congrArg (fun f => f.val i j k l) h3
      rw [hp3] at h3'
      change R.add ((Poly4.mulZ R p.2.1).val i j k l)
                   (R.neg ((Poly4.mulX R (Poly4.neg R (Poly4.mulZ R q))).val i j k l)) = R.zero at h3'
      have hXZ : (Poly4.mulX R (Poly4.neg R (Poly4.mulZ R q))).val i j k l =
                 R.neg ((Poly4.mulZ R (Poly4.mulX R q)).val i j k l) := by
        dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.neg, Poly4.add]
        cases l with
        | zero =>
          cases j <;> cases i <;> simp only [R.zero_add, cr_neg_zero]
        | succ l' =>
          cases j with
          | zero =>
            cases i with
            | zero => simp only [R.zero_add, cr_neg_zero]
            | succ _ => simp only [R.zero_add]
          | succ _ =>
            cases i with
            | zero => simp only [R.add_zero]
            | succ _ => exact (cr_neg_add R _ _).symm
      rw [hXZ, cr_neg_neg] at h3'
      have heq := cr_add_zero_eq R _ _ h3'
      have hZneg : R.neg ((Poly4.mulZ R (Poly4.mulX R q)).val i j k l) =
                   (Poly4.mulZ R (Poly4.neg R (Poly4.mulX R q))).val i j k l := by
        cases l with
        | zero => exact cr_neg_zero R
        | succ _ => rfl
      rw [hZneg] at heq
      exact heq
    refine ⟨q, ?_⟩
    exact Prod.ext hp1.symm (Prod.ext hp2.symm (Prod.ext hp3.symm hp4.symm))
  · rintro ⟨q, rfl⟩
    have c1 : Poly4.add R (Poly4.mulZ R (Poly4.mulY R q)) (Poly4.mulY R (Poly4.neg R (Poly4.mulZ R q))) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l
      dsimp [Poly4.add, Poly4.neg, Poly4.mulY, Poly4.mulZ, Poly4.zero]
      cases l <;> cases k <;> simp only [R.zero_add, cr_neg_zero, R.add_neg]
    have c2 : Poly4.add R (Poly4.neg R (Poly4.mulU R (Poly4.mulY R q))) (Poly4.mulY R (Poly4.mulU R q)) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l
      dsimp [Poly4.add, Poly4.neg, Poly4.mulU, Poly4.mulY, Poly4.zero]
      cases j <;> cases k <;> simp only [R.zero_add, cr_neg_zero]
      rw [R.add_comm]; exact R.add_neg _
    have c3 : Poly4.add R (Poly4.mulZ R (Poly4.neg R (Poly4.mulX R q))) (Poly4.neg R (Poly4.mulX R (Poly4.neg R (Poly4.mulZ R q)))) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l
      dsimp [Poly4.add, Poly4.neg, Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.zero]
      cases l with
      | zero =>
        cases j <;> cases i <;> simp only [R.zero_add, cr_neg_zero]
      | succ l' =>
        cases j with
        | zero =>
          cases i with
          | zero => simp only [R.zero_add, cr_neg_zero]
          | succ _ => simp only [R.zero_add, cr_neg_neg]; rw [R.add_comm]; exact R.add_neg _
        | succ j' =>
          cases i with
          | zero => simp only [R.add_zero, cr_neg_neg]; rw [R.add_comm]; exact R.add_neg _
          | succ i' =>
            rw [← cr_neg_add R (q.val (i' + 1) j' k l') (q.val i' (j' + 1) k l'), cr_neg_neg, R.add_comm]
            exact R.add_neg _
    have c4 : Poly4.add R (Poly4.neg R (Poly4.mulU R (Poly4.neg R (Poly4.mulX R q)))) (Poly4.neg R (Poly4.mulX R (Poly4.mulU R q))) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l
      dsimp [Poly4.add, Poly4.neg, Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.zero]
      cases j with
      | zero =>
        cases i <;> simp only [R.zero_add, cr_neg_zero]
      | succ j' =>
        cases j' with
        | zero =>
          cases i <;> simp only [R.zero_add, cr_neg_zero, cr_neg_neg, R.add_neg]
        | succ j'' =>
          cases i <;> simp only [R.add_zero, cr_neg_neg, R.add_neg]
    exact Prod.ext c1 (Prod.ext c2 (Prod.ext c3 c4))

private lemma part2b_exact_d1 {K : Type} (R : CommRingData K) (v : Poly4Vec4 K R) :
    skewD1 R v = Poly4.zero R ↔ ∃ p, skewD2 R p = v := by
  constructor
  · intro hv
    let A : Poly4 K R := Poly4.add R (Poly4.mulU R v.1) (Poly4.mulZ R v.2.1)
    let B : Poly4 K R := Poly4.add R (Poly4.mulU R v.2.2.1) (Poly4.mulZ R v.2.2.2)
    have hAB : Poly4.add R (Poly4.mulX R A) (Poly4.mulY R B) = Poly4.zero R := by
      rw [← hv]
      apply Subtype.ext; funext i j k l
      have hX : (Poly4.mulX R A).val i j k l =
                R.add ((Poly4.mulX R (Poly4.mulU R v.1)).val i j k l)
                      ((Poly4.mulX R (Poly4.mulZ R v.2.1)).val i j k l) := by
        dsimp [A, Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.add]
        cases j with
        | zero =>
          cases i <;> simp only [R.zero_add]
        | succ _ =>
          cases i with
          | zero => simp only [R.add_zero]
          | succ _ => exact cr_add_sub_comm R _ _ _ _
      have hY : (Poly4.mulY R B).val i j k l =
                R.add ((Poly4.mulY R (Poly4.mulU R v.2.2.1)).val i j k l)
                      ((Poly4.mulY R (Poly4.mulZ R v.2.2.2)).val i j k l) := by
        cases k with
        | zero => exact (R.zero_add R.zero).symm
        | succ _ => rfl
      change R.add ((Poly4.mulX R A).val i j k l) ((Poly4.mulY R B).val i j k l) =
             R.add (R.add ((Poly4.mulX R (Poly4.mulU R v.1)).val i j k l)
                          ((Poly4.mulX R (Poly4.mulZ R v.2.1)).val i j k l))
                   (R.add ((Poly4.mulY R (Poly4.mulU R v.2.2.1)).val i j k l)
                          ((Poly4.mulY R (Poly4.mulZ R v.2.2.2)).val i j k l))
      rw [hX, hY]
    rcases mulX_mulY_syzygy R A B hAB with ⟨q, hAq, hBq⟩
    -- Split v.1 = v1_0 + y * a1 and v.2.1 = v2_0 + y * b1
    let v1_0 : Poly4 K R :=
      ⟨fun i j k l => match k with | 0 => v.1.val i j 0 l | _ + 1 => R.zero, by
        rcases v.1.property with ⟨N, hv1⟩
        refine ⟨N, fun i j k l hN => ?_⟩
        cases k with
        | succ _ => rfl
        | zero => exact hv1 i j 0 l hN⟩
    let v2_0 : Poly4 K R :=
      ⟨fun i j k l => match k with | 0 => v.2.1.val i j 0 l | _ + 1 => R.zero, by
        rcases v.2.1.property with ⟨N, hv2⟩
        refine ⟨N, fun i j k l hN => ?_⟩
        cases k with
        | succ _ => rfl
        | zero => exact hv2 i j 0 l hN⟩
    let a1 : Poly4 K R :=
      ⟨fun i j k l => v.1.val i j (k + 1) l, by
        rcases v.1.property with ⟨N, hv1⟩
        refine ⟨N, fun i j k l hN => hv1 i j (k + 1) l ?_⟩
        rcases hN with hN | hN | hN | hN
        · exact Or.inl hN
        · exact Or.inr (Or.inl hN)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr hN))⟩
    let b1 : Poly4 K R :=
      ⟨fun i j k l => v.2.1.val i j (k + 1) l, by
        rcases v.2.1.property with ⟨N, hv2⟩
        refine ⟨N, fun i j k l hN => hv2 i j (k + 1) l ?_⟩
        rcases hN with hN | hN | hN | hN
        · exact Or.inl hN
        · exact Or.inr (Or.inl hN)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr hN))⟩
    have hv12_0 : Poly4.add R (Poly4.mulU R v1_0) (Poly4.mulZ R v2_0) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l
      cases k with
      | succ _ =>
        change R.add (match j with | 0 => R.zero | _ + 1 => R.zero) (match l with | 0 => R.zero | _ + 1 => R.zero) = R.zero
        cases j <;> cases l <;> exact R.zero_add R.zero
      | zero =>
        have h0 := congrArg (fun f => f.val i j 0 l) hAq
        exact h0
    rcases mulU_mulZ_syzygy R v1_0 v2_0 hv12_0 with ⟨r1, hr1_1, hr1_2⟩
    have hq_eq : q = Poly4.add R (Poly4.mulU R a1) (Poly4.mulZ R b1) := by
      apply Subtype.ext; funext i j k l
      have hk := congrArg (fun f => f.val i j (k + 1) l) hAq
      exact hk.symm
    let c' : Poly4 K R := Poly4.add R v.2.2.1 (Poly4.mulX R a1)
    let d' : Poly4 K R := Poly4.add R v.2.2.2 (Poly4.mulX R b1)
    have hcd : Poly4.add R (Poly4.mulU R c') (Poly4.mulZ R d') = Poly4.zero R := by
      apply Subtype.ext; funext i j k l
      have hB := congrArg (fun f => f.val i j k l) hBq
      rw [hq_eq] at hB
      have hB' : R.add (B.val i j k l) ((Poly4.mulX R (Poly4.add R (Poly4.mulU R a1) (Poly4.mulZ R b1))).val i j k l) = R.zero := by
        change B.val i j k l = R.neg ((Poly4.mulX R (Poly4.add R (Poly4.mulU R a1) (Poly4.mulZ R b1))).val i j k l) at hB
        rw [hB, R.add_comm, R.add_neg]
      refine Eq.trans ?_ hB'
      have hU : (Poly4.mulU R c').val i j k l =
                R.add ((Poly4.mulU R v.2.2.1).val i j k l) ((Poly4.mulU R (Poly4.mulX R a1)).val i j k l) := by
        cases j with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
      have hZ : (Poly4.mulZ R d').val i j k l =
                R.add ((Poly4.mulZ R v.2.2.2).val i j k l) ((Poly4.mulZ R (Poly4.mulX R b1)).val i j k l) := by
        cases l with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
      change R.add ((Poly4.mulU R c').val i j k l) ((Poly4.mulZ R d').val i j k l) =
             R.add (R.add ((Poly4.mulU R v.2.2.1).val i j k l) ((Poly4.mulZ R v.2.2.2).val i j k l))
                   ((Poly4.mulX R (Poly4.add R (Poly4.mulU R a1) (Poly4.mulZ R b1))).val i j k l)
      rw [hU, hZ, cr_add_sub_comm]
      congr 1
      cases j with
      | zero =>
        cases l with
        | zero =>
          cases i <;> dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.add] <;> simp only [R.zero_add]
        | succ l' =>
          cases i <;> dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.add] <;> simp only [R.zero_add]
      | succ j' =>
        cases l with
        | zero =>
          cases i <;> dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.add] <;> simp only [R.add_zero]
        | succ l' =>
          cases i with
          | zero => dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.add]; simp only [R.add_zero]
          | succ i' => dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.add]; exact (cr_add_sub_comm R _ _ _ _).symm
    rcases mulU_mulZ_syzygy R c' d' hcd with ⟨r2, hr2_1, hr2_2⟩
    refine ⟨(r1, r2, a1, b1), ?_⟩
    have e1 : Poly4.add R (Poly4.mulZ R r1) (Poly4.mulY R a1) = v.1 := by
      rw [← hr1_1]; apply Subtype.ext; funext i j k l
      cases k with
      | zero => exact R.add_zero _
      | succ _ => exact R.zero_add _
    have e2 : Poly4.add R (Poly4.neg R (Poly4.mulU R r1)) (Poly4.mulY R b1) = v.2.1 := by
      rw [← hr1_2]; apply Subtype.ext; funext i j k l
      cases k with
      | zero => exact R.add_zero _
      | succ _ => exact R.zero_add _
    have e3 : Poly4.add R (Poly4.mulZ R r2) (Poly4.neg R (Poly4.mulX R a1)) = v.2.2.1 := by
      rw [← hr2_1]; apply Subtype.ext; funext i j k l
      change R.add (R.add (v.2.2.1.val i j k l) ((Poly4.mulX R a1).val i j k l))
                   (R.neg ((Poly4.mulX R a1).val i j k l)) = v.2.2.1.val i j k l
      rw [R.add_assoc, R.add_neg, R.add_zero]
    have e4 : Poly4.add R (Poly4.neg R (Poly4.mulU R r2)) (Poly4.neg R (Poly4.mulX R b1)) = v.2.2.2 := by
      rw [← hr2_2]; apply Subtype.ext; funext i j k l
      change R.add (R.add (v.2.2.2.val i j k l) ((Poly4.mulX R b1).val i j k l))
                   (R.neg ((Poly4.mulX R b1).val i j k l)) = v.2.2.2.val i j k l
      rw [R.add_assoc, R.add_neg, R.add_zero]
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  · rintro ⟨p, rfl⟩
    apply Subtype.ext; funext i j k l
    have hmulX_add : ∀ a b, Poly4.mulX R (Poly4.add R a b) = Poly4.add R (Poly4.mulX R a) (Poly4.mulX R b) := by
      intro a b; apply Subtype.ext; funext i j k l
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.add]
      cases j with
      | zero =>
        cases i <;> simp only [R.zero_add]
      | succ _ =>
        cases i with
        | zero => simp only [R.add_zero]
        | succ _ => exact cr_add_sub_comm R _ _ _ _
    have hmulU_add : ∀ a b, Poly4.mulU R (Poly4.add R a b) = Poly4.add R (Poly4.mulU R a) (Poly4.mulU R b) := by
      intro a b; apply Subtype.ext; funext i j k l
      cases j with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hmulZ_add : ∀ a b, Poly4.mulZ R (Poly4.add R a b) = Poly4.add R (Poly4.mulZ R a) (Poly4.mulZ R b) := by
      intro a b; apply Subtype.ext; funext i j k l
      cases l with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hmulY_add : ∀ a b, Poly4.mulY R (Poly4.add R a b) = Poly4.add R (Poly4.mulY R a) (Poly4.mulY R b) := by
      intro a b; apply Subtype.ext; funext i j k l
      cases k with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hmulX_neg : ∀ a, Poly4.mulX R (Poly4.neg R a) = Poly4.neg R (Poly4.mulX R a) := by
      intro a; apply Subtype.ext; funext i j k l
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.neg, Poly4.add]
      cases j with
      | zero =>
        cases i with
        | zero => rw [R.zero_add, cr_neg_zero]
        | succ _ => rw [R.zero_add, R.zero_add]
      | succ _ =>
        cases i with
        | zero => rw [R.add_zero, R.add_zero]
        | succ _ => exact (cr_neg_add R _ _).symm
    have hmulU_neg : ∀ a, Poly4.mulU R (Poly4.neg R a) = Poly4.neg R (Poly4.mulU R a) := by
      intro a; apply Subtype.ext; funext i j k l
      cases j with | zero => exact (cr_neg_zero R).symm | succ _ => rfl
    have hmulZ_neg : ∀ a, Poly4.mulZ R (Poly4.neg R a) = Poly4.neg R (Poly4.mulZ R a) := by
      intro a; apply Subtype.ext; funext i j k l
      cases l with | zero => exact (cr_neg_zero R).symm | succ _ => rfl
    have hmulY_neg : ∀ a, Poly4.mulY R (Poly4.neg R a) = Poly4.neg R (Poly4.mulY R a) := by
      intro a; apply Subtype.ext; funext i j k l
      cases k with | zero => exact (cr_neg_zero R).symm | succ _ => rfl
    have hUZ : ∀ a, Poly4.mulU R (Poly4.mulZ R a) = Poly4.mulZ R (Poly4.mulU R a) := by
      intro a; apply Subtype.ext; funext i j k l; cases j <;> cases l <;> rfl
    have hUY : ∀ a, Poly4.mulU R (Poly4.mulY R a) = Poly4.mulY R (Poly4.mulU R a) := by
      intro a; apply Subtype.ext; funext i j k l; cases j <;> cases k <;> rfl
    have hZY : ∀ a, Poly4.mulZ R (Poly4.mulY R a) = Poly4.mulY R (Poly4.mulZ R a) := by
      intro a; apply Subtype.ext; funext i j k l; cases l <;> cases k <;> rfl
    have hUX : ∀ a, Poly4.mulU R (Poly4.mulX R a) = Poly4.mulX R (Poly4.mulU R a) := by
      intro a; apply Subtype.ext; funext i j k l
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.add]
      cases j with
      | zero => cases i <;> exact (R.zero_add R.zero).symm
      | succ _ => rfl
    have hZX : ∀ a, Poly4.mulZ R (Poly4.mulX R a) = Poly4.mulX R (Poly4.mulZ R a) := by
      intro a; apply Subtype.ext; funext i j k l
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulZ, Poly4.add]
      cases l with
      | zero => cases j <;> cases i <;> exact (R.zero_add R.zero).symm
      | succ _ => rfl
    have hYX : ∀ a, Poly4.mulY R (Poly4.mulX R a) = Poly4.mulX R (Poly4.mulY R a) := by
      intro a; apply Subtype.ext; funext i j k l
      dsimp [Poly4.mulX, Poly4.mulU, Poly4.mulT, Poly4.mulY, Poly4.add]
      cases k with
      | zero => cases j <;> cases i <;> exact (R.zero_add R.zero).symm
      | succ _ => rfl
    have hfull : skewD1 R (skewD2 R p) = Poly4.zero R := by
      dsimp [skewD1, skewD2]
      simp only [hmulU_add, hmulZ_add, hmulX_add, hmulY_add,
                 hmulZ_neg, hmulX_neg, hmulU_neg, hmulY_neg,
                 hUZ, hUY, hZY, hUX, hZX, hYX]
      apply Subtype.ext; funext i' j' k' l'
      have hcancel4 : ∀ a b c d : K,
          R.add (R.add (R.add a b) (R.add (R.neg a) c))
                (R.add (R.add d (R.neg b)) (R.add (R.neg d) (R.neg c))) = R.zero := by
        intro a b c d
        have s1 : R.add (R.add a b) (R.add (R.neg a) c) = R.add b c := by
          rw [cr_add_sub_comm, R.add_neg, R.zero_add]
        have s2 : R.add (R.add d (R.neg b)) (R.add (R.neg d) (R.neg c)) = R.add (R.neg b) (R.neg c) := by
          rw [cr_add_sub_comm, R.add_neg, R.zero_add]
        rw [s1, s2, cr_add_sub_comm, R.add_neg, R.add_neg, R.zero_add]
      exact hcancel4 _ _ _ _
    exact congrArg (fun f => f.val i j k l) hfull

/-! ## Section 6: Special Fiber `t = 0` Failure and Smooth Fiber `t = 1` Success (`Parts 2c, 2d`) -/

private lemma skewDualD3_const_zero {K : Type} (R : CommRingData K) (u : Poly4Vec4 K R) :
    (skewDualD3 R u).val 0 0 0 0 = R.zero := by
  dsimp [skewDualD3, Poly4.add, Poly4.sub, Poly4.neg, Poly4.mulY, Poly4.mulX,
         Poly4.mulU, Poly4.mulT, Poly4.mulZ]
  simp only [R.zero_add, cr_neg_zero]

private lemma const_zero_in_im_skewDualD3 {K : Type} (R : CommRingData K) (f : Poly4 K R)
    (hf0 : f.val 0 0 0 0 = R.zero) :
    ∃ u : Poly4Vec4 K R, f = skewDualD3 R u := by
  let d : Poly4 K R :=
    ⟨fun i j k l => f.val i (j + 1) k l, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N, fun i j k l hN => hf i (j + 1) k l ?_⟩
      rcases hN with hN | hN | hN | hN
      · exact Or.inl hN
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl hN))
      · exact Or.inr (Or.inr (Or.inr hN))⟩
  let c : Poly4 K R :=
    ⟨fun i j k l => match j with | 0 => R.neg (f.val i 0 k (l + 1)) | _ + 1 => R.zero, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N, fun i j k l hN => ?_⟩
      cases j with
      | succ _ => rfl
      | zero =>
        dsimp only
        rw [hf i 0 k (l + 1) (by
          rcases hN with hN | hN | hN | hN
          · exact Or.inl hN
          · exact Or.inr (Or.inl hN)
          · exact Or.inr (Or.inr (Or.inl hN))
          · exact Or.inr (Or.inr (Or.inr (by omega))))]
        exact cr_neg_zero R⟩
  let a : Poly4 K R :=
    ⟨fun i j k l => match j, l with | 0, 0 => f.val i 0 (k + 1) 0 | _, _ => R.zero, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N, fun i j k l hN => ?_⟩
      cases j with
      | succ _ => rfl
      | zero =>
        cases l with
        | succ _ => rfl
        | zero =>
          exact hf i 0 (k + 1) 0 (by
            rcases hN with hN | hN | hN | hN
            · exact Or.inl hN
            · exact Or.inr (Or.inl hN)
            · exact Or.inr (Or.inr (Or.inl (by omega)))
            · exact Or.inr (Or.inr (Or.inr hN)))⟩
  let b : Poly4 K R :=
    ⟨fun i j k l => match j, k, l with | 0, 0, 0 => R.neg (f.val (i + 1) 0 0 0) | _, _, _ => R.zero, by
      rcases f.property with ⟨N, hf⟩
      refine ⟨N, fun i j k l hN => ?_⟩
      cases j with
      | succ _ => rfl
      | zero =>
        cases k with
        | succ _ => rfl
        | zero =>
          cases l with
          | succ _ => rfl
          | zero =>
            dsimp only
            rw [hf (i + 1) 0 0 0 (by
              rcases hN with hN | hN | hN | hN
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl hN)
              · exact Or.inr (Or.inr (Or.inl hN))
              · exact Or.inr (Or.inr (Or.inr hN)))]
            exact cr_neg_zero R⟩
  refine ⟨(a, b, c, Poly4.add R d b), ?_⟩
  apply Subtype.ext; funext i j k l
  dsimp [skewDualD3, Poly4.add, Poly4.sub, Poly4.neg, Poly4.mulY, Poly4.mulX,
         Poly4.mulU, Poly4.mulT, Poly4.mulZ, a, b, c, d]
  cases j with
  | succ j' =>
    cases j' with
    | zero =>
      cases k with
      | zero =>
        cases l with
        | zero =>
          cases i with
          | zero =>
            simp only [R.zero_add, R.add_zero, cr_neg_zero, cr_neg_neg]
            rw [R.add_comm (f.val 1 0 0 0), R.add_assoc, R.add_comm (R.neg (f.val 1 0 0 0)), R.add_neg, R.add_zero]
          | succ i' =>
            simp only [R.zero_add, R.add_zero, cr_neg_zero, cr_neg_neg]
            rw [R.add_comm (f.val (i' + 2) 0 0 0), R.add_assoc, R.add_comm (R.neg (f.val (i' + 2) 0 0 0)), R.add_neg, R.add_zero]
        | succ l' =>
          cases i <;> simp only [R.zero_add, R.add_zero, cr_neg_zero]
      | succ k' =>
        cases l <;> cases i <;> simp only [R.zero_add, R.add_zero, cr_neg_zero]
    | succ j'' =>
      cases k <;> cases l <;> cases i <;>
        simp only [R.zero_add, R.add_zero, cr_neg_zero]
  | zero =>
    cases l with
    | succ l' =>
      cases k <;> cases i <;>
        simp only [R.zero_add, cr_neg_zero, cr_neg_neg]
    | zero =>
      cases k with
      | succ k' =>
        cases i <;>
          simp only [R.zero_add, R.add_zero, cr_neg_zero]
      | zero =>
        cases i with
        | zero =>
          simp only [R.zero_add, cr_neg_zero, hf0]
        | succ i' =>
          simp only [R.zero_add, R.add_zero, cr_neg_zero, cr_neg_neg]

private lemma part2c_not_torsion_free {K : Type} (R : CommRingData K) :
    ¬ H2STorsionFree (skewDualWindowT R) := by
  intro htf
  let y : Z2 (skewDualWindowT R) := ⟨Poly4.one R, rfl⟩
  have hy_tor : IsSTorsionZ2 (skewDualWindowT R) y := by
    refine ⟨(Poly4.zero R, Poly4.neg R (Poly4.one R), Poly4.zero R, Poly4.neg R (Poly4.one R)), ?_⟩
    have hw := (specialFiberWitness R).property
    rcases hw with ⟨w', hw'⟩
    have h1 : skewDualD3 R (Poly4.zero R, Poly4.one R, Poly4.zero R, Poly4.one R) =
              Poly4.mulT R (Poly4.neg R (Poly4.one R)) := by
      have hspec : (skewDualWindowT R).d1 (specialFiberWitness R).val =
                   (skewDualWindowT R).s2 (Poly4.neg R (Poly4.one R)) := by
        -- Prove directly using d1_neg of skewDualWindowT
        have hY0 : Poly4.mulY R (Poly4.zero R) = Poly4.zero R := by
          apply Subtype.ext; funext i j k l; cases k <;> rfl
        have hZ0 : Poly4.mulZ R (Poly4.zero R) = Poly4.zero R := by
          apply Subtype.ext; funext i j k l; cases l <;> rfl
        change Poly4.add R
          (Poly4.sub R (Poly4.mulY R (Poly4.zero R)) (Poly4.mulX R (Poly4.one R)))
          (Poly4.sub R (Poly4.mulU R (Poly4.one R)) (Poly4.mulZ R (Poly4.zero R))) =
          Poly4.mulT R (Poly4.neg R (Poly4.one R))
        rw [hY0, hZ0]
        apply Subtype.ext; funext i j k l
        change R.add (R.add R.zero (R.neg (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l)
                                                 ((Poly4.mulT R (Poly4.one R)).val i j k l))))
                     (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l) (R.neg R.zero)) =
          (Poly4.mulT R (Poly4.neg R (Poly4.one R))).val i j k l
        rw [R.zero_add, cr_neg_zero, R.add_zero, cr_neg_add,
            R.add_comm (R.neg ((Poly4.mulU R (Poly4.one R)).val i j k l)),
            R.add_assoc, R.add_comm (R.neg ((Poly4.mulU R (Poly4.one R)).val i j k l)),
            R.add_neg, R.add_zero]
        cases i with
        | zero => exact cr_neg_zero R
        | succ _ => rfl
      exact hspec
    have hneg := congrArg (Poly4.neg R) h1
    have hneg_d1 : skewDualD3 R (Poly4.neg R (Poly4.zero R), Poly4.neg R (Poly4.one R),
                                 Poly4.neg R (Poly4.zero R), Poly4.neg R (Poly4.one R)) =
                   Poly4.neg R (skewDualD3 R (Poly4.zero R, Poly4.one R, Poly4.zero R, Poly4.one R)) :=
      (skewDualWindowT R).d1_neg (Poly4.zero R, Poly4.one R, Poly4.zero R, Poly4.one R)
    have hneg_zero : Poly4.neg R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; exact cr_neg_zero R
    have hneg_neg_one : Poly4.neg R (Poly4.neg R (Poly4.one R)) = Poly4.one R := by
      apply Subtype.ext; funext i j k l; exact cr_neg_neg R _
    change Poly4.mulT R (Poly4.one R) =
      skewDualD3 R (Poly4.zero R, Poly4.neg R (Poly4.one R), Poly4.zero R, Poly4.neg R (Poly4.one R))
    have hs2_neg : Poly4.mulT R (Poly4.neg R (Poly4.neg R (Poly4.one R))) =
                   Poly4.neg R (Poly4.mulT R (Poly4.neg R (Poly4.one R))) :=
      (skewDualWindowT R).s2_neg (Poly4.neg R (Poly4.one R))
    have h2 : Poly4.neg R (Poly4.mulT R (Poly4.neg R (Poly4.one R))) = Poly4.mulT R (Poly4.one R) := by
      rw [← hs2_neg, hneg_neg_one]
    rw [← h2, ← hneg, ← hneg_d1, hneg_zero]
  rcases htf y hy_tor with ⟨u, hu⟩
  let u' : Poly4Vec4 K R := u
  have h0 : R.one = (skewDualD3 R u').val 0 0 0 0 := congrArg (fun f => f.val 0 0 0 0) hu
  rw [skewDualD3_const_zero R u'] at h0
  exact R.one_ne_zero h0

private lemma part2c_not_surj_witness {K : Type} (R : CommRingData K)
    (a : H1ModS (skewDualWindowT R)) :
    baseChangeMap (skewDualWindowT R) a ≠
      Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R) := by
  intro heq
  have hc0 : ConnectingRel (skewDualWindowT R)
      (Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R))
      (H2Zero (skewDualWindowT R)) :=
    (part1_exact (skewDualWindowT R) _).mp ⟨a, heq⟩
  let yneg : Z2 (skewDualWindowT R) := ⟨Poly4.neg R (Poly4.one R), rfl⟩
  have hcn : ConnectingRel (skewDualWindowT R)
      (Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R))
      (Quot.mk (H2Rel (skewDualWindowT R)) yneg) := by
    refine ⟨specialFiberWitness R, yneg, rfl, rfl, ?_⟩
    have hY0 : Poly4.mulY R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases k <;> rfl
    have hZ0 : Poly4.mulZ R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases l <;> rfl
    change Poly4.add R
      (Poly4.sub R (Poly4.mulY R (Poly4.zero R)) (Poly4.mulX R (Poly4.one R)))
      (Poly4.sub R (Poly4.mulU R (Poly4.one R)) (Poly4.mulZ R (Poly4.zero R))) =
      Poly4.mulT R (Poly4.neg R (Poly4.one R))
    rw [hY0, hZ0]
    apply Subtype.ext; funext i j k l
    change R.add (R.add R.zero (R.neg (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l)
                                             ((Poly4.mulT R (Poly4.one R)).val i j k l))))
                 (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l) (R.neg R.zero)) =
      (Poly4.mulT R (Poly4.neg R (Poly4.one R))).val i j k l
    rw [R.zero_add, cr_neg_zero, R.add_zero, cr_neg_add,
        R.add_comm (R.neg ((Poly4.mulU R (Poly4.one R)).val i j k l)),
        R.add_assoc, R.add_comm (R.neg ((Poly4.mulU R (Poly4.one R)).val i j k l)),
        R.add_neg, R.add_zero]
    cases i with
    | zero => exact cr_neg_zero R
    | succ _ => rfl
  have hy0 : Quot.mk (H2Rel (skewDualWindowT R)) yneg = H2Zero (skewDualWindowT R) :=
    part1_conn_unique (skewDualWindowT R) _ _ _ hcn hc0
  have hrel : H2Rel (skewDualWindowT R) yneg ⟨(skewDualWindowT R).C2.zero, (skewDualWindowT R).d2_zero⟩ :=
    quot_exact_equiv (h2Rel_refl _) (h2Rel_symm _) (h2Rel_trans _) hy0
  rcases hrel with ⟨u, hu⟩
  rw [ab_sub_zero] at hu
  let u' : Poly4Vec4 K R := u
  have h0 : R.neg R.one = (skewDualD3 R u').val 0 0 0 0 := congrArg (fun f => f.val 0 0 0 0) hu
  rw [skewDualD3_const_zero R u'] at h0
  have h1 : R.one = R.zero := by
    rw [← cr_neg_neg R R.one, h0, cr_neg_zero]
  exact R.one_ne_zero h1

private lemma part2d_torsion_free_tm1 {K : Type} (R : CommRingData K) :
    H2STorsionFree (skewDualWindowTm1 R) := by
  intro y hy
  rcases hy with ⟨x, hx⟩
  let x' : Poly4Vec4 K R := x
  let yv : Poly4 K R := y.val
  have h0 : R.add R.zero (R.neg (yv.val 0 0 0 0)) = (skewDualD3 R x').val 0 0 0 0 :=
    congrArg (fun f => f.val 0 0 0 0) hx
  rw [R.zero_add, skewDualD3_const_zero R x'] at h0
  have hy0 : yv.val 0 0 0 0 = R.zero := by
    rw [← cr_neg_neg R (yv.val 0 0 0 0), h0, cr_neg_zero]
  exact const_zero_in_im_skewDualD3 R yv hy0

private lemma part2d_surj_tm1 {K : Type} (R : CommRingData K) :
    ∀ c : H1Red (skewDualWindowTm1 R),
      ∃ a : H1ModS (skewDualWindowTm1 R),
        baseChangeMap (skewDualWindowTm1 R) a = c :=
  (part1_surj_iff (skewDualWindowTm1 R)).mpr (part2d_torsion_free_tm1 R)

/-! ## Section 7: Concrete Ring Witness (`Part 3`) -/

private def intCommRingData : CommRingData Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  zero_mul := Int.zero_mul
  one_ne_zero := by decide

end OMA.P_mo_243620

theorem OMA.solution : type_of% @OMA.S_mo_243620.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W
    exact ⟨OMA.P_mo_243620.part1_beta_inj W,
           OMA.P_mo_243620.part1_conn_exists W,
           OMA.P_mo_243620.part1_conn_unique W,
           OMA.P_mo_243620.part1_exact W,
           OMA.P_mo_243620.part1_conn_surj W,
           OMA.P_mo_243620.part1_surj_iff W⟩
  · intro K R
    exact ⟨OMA.P_mo_243620.part2a_ideal_iff R,
           OMA.P_mo_243620.part2a_section_retract R,
           OMA.P_mo_243620.part2a_nf_mulT R,
           OMA.P_mo_243620.part2a_t_torsion_free R,
           OMA.P_mo_243620.part2b_d3_inj R,
           OMA.P_mo_243620.part2b_exact_d2 R,
           OMA.P_mo_243620.part2b_exact_d1 R,
           OMA.P_mo_243620.part2c_not_torsion_free R,
           OMA.P_mo_243620.part2c_not_surj_witness R,
           OMA.P_mo_243620.part2d_torsion_free_tm1 R,
           OMA.P_mo_243620.part2d_surj_tm1 R⟩
  · exact ⟨OMA.P_mo_243620.intCommRingData⟩

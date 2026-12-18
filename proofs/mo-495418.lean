import OMAStatements.S_mo_495418
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_495418_Proof

open OMA.S_mo_495418

private lemma intDot_smul : ∀ {r : Nat} (u : Fin r → Int) (c : Int) (v : Fin r → Int),
    intDot u (fun i => c * v i) = c * intDot u v
  | 0, _, _, _ => by simp [intDot]
  | _ + 1, u, c, v => by
    simp only [intDot, intDot_smul]
    ring

private lemma intDot_add : ∀ {r : Nat} (u v w : Fin r → Int),
    intDot u (fun i => v i + w i) = intDot u v + intDot u w
  | 0, _, _, _ => by simp [intDot]
  | _ + 1, u, v, w => by
    simp only [intDot, intDot_add]
    ring

private lemma intDot_sub : ∀ {r : Nat} (u v w : Fin r → Int),
    intDot u (fun i => v i - w i) = intDot u v - intDot u w
  | 0, _, _, _ => by simp [intDot]
  | _ + 1, u, v, w => by
    simp only [intDot, intDot_sub]
    ring

private lemma finMaxNat_mul : ∀ {m : Nat} (k : Nat) (f : Fin m → Nat),
    finMaxNat (fun i => k * f i) = k * finMaxNat f
  | 0, _, _ => by simp [finMaxNat]
  | _ + 1, k, f => by
    simp only [finMaxNat, finMaxNat_mul]
    rw [Nat.mul_max_mul_left]

private lemma finMaxNat_le_iff : ∀ {m : Nat} (f : Fin m → Nat) (C : Nat),
    finMaxNat f ≤ C ↔ ∀ i : Fin m, f i ≤ C
  | 0, _, _ => by simp [finMaxNat]
  | n + 1, f, C => by
    simp only [finMaxNat, max_le_iff, finMaxNat_le_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases h2 (fun j => h1 j) i
    · intro h
      exact ⟨fun j => h j.castSucc, h (Fin.last n)⟩

private lemma part1_hom {m r : Nat} (L : Fin m → Fin r → Int) (c : Int) (v : Fin r → Int) :
    thurstonNorm L (fun i => c * v i) = c.natAbs * thurstonNorm L v := by
  simp only [thurstonNorm, intDot_smul, Int.natAbs_mul, finMaxNat_mul]

private lemma part1_tri {m r : Nat} (L : Fin m → Fin r → Int) (u v : Fin r → Int) :
    thurstonNorm L (fun i => u i + v i) ≤ thurstonNorm L u + thurstonNorm L v := by
  simp only [thurstonNorm, finMaxNat_le_iff]
  intro i
  rw [intDot_add]
  have h1 : (intDot (L i) u).natAbs ≤ finMaxNat (fun j => (intDot (L j) u).natAbs) :=
    (finMaxNat_le_iff (fun j => (intDot (L j) u).natAbs) _).1 (le_refl _) i
  have h2 : (intDot (L i) v).natAbs ≤ finMaxNat (fun j => (intDot (L j) v).natAbs) :=
    (finMaxNat_le_iff (fun j => (intDot (L j) v).natAbs) _).1 (le_refl _) i
  have htri : (intDot (L i) u + intDot (L i) v).natAbs ≤
      (intDot (L i) u).natAbs + (intDot (L i) v).natAbs := Int.natAbs_add_le _ _
  omega

private lemma part1_fin {m r : Nat} (L : Fin m → Fin r → Int) (C : Nat)
    (hnd : ∀ v : Fin r → Int, thurstonNorm L v = 0 → v = fun _ => 0) :
    ¬ ∃ f : Nat → (Fin r → Int),
        (∀ i j : Nat, f i = f j → i = j) ∧
        (∀ k : Nat, thurstonNorm L (f k) ≤ C) := by
  rintro ⟨f, hinj, hbound⟩
  have hdot_le : ∀ (k : Nat) (l : Fin m), (intDot (L l) (f k)).natAbs ≤ C :=
    fun k => (finMaxNat_le_iff _ C).1 (hbound k)
  let Φ : Nat → (Fin m → Fin (2 * C + 1)) := fun k l =>
    ⟨(intDot (L l) (f k) + (C : Int)).toNat, by
      have := hdot_le k l; omega⟩
  rcases Finite.exists_ne_map_eq_of_infinite Φ with ⟨i, j, hij, hΦ⟩
  apply hij
  apply hinj
  have hdiff : ∀ l : Fin m, intDot (L l) (fun t => f i t - f j t) = 0 := by
    intro l
    rw [intDot_sub]
    have hl := congrArg Fin.val (congrFun hΦ l)
    dsimp only [Φ] at hl
    have hi := hdot_le i l
    have hj := hdot_le j l
    omega
  have hnorm0 : thurstonNorm L (fun t => f i t - f j t) = 0 := by
    apply Nat.le_zero.1
    rw [thurstonNorm, finMaxNat_le_iff]
    intro l
    rw [hdiff l]; rfl
  have hv0 := hnd (fun t => f i t - f j t) hnorm0
  funext t
  have ht := congrFun hv0 t
  omega

private lemma part2 :
    (∀ u v : Int × Int × Int, Qindef u v = Qindef v u) ∧
    (∀ v : Int × Int × Int, hypIsoInv (hypIso v) = v ∧ hypIso (hypIsoInv v) = v) ∧
    (∀ u v : Int × Int × Int, Qindef (hypIso u) (hypIso v) = Qindef u v) ∧
    (∀ v0 : Int × Int × Int, 0 ≤ v0.1 → 0 ≤ v0.2.1 → 0 < v0.2.2 →
      (∀ k : Nat, Qindef (iterHyp k v0) (iterHyp k v0) = Qindef v0 v0) ∧
      (∀ i j : Nat, iterHyp i v0 = iterHyp j v0 → i = j)) := by
  have hQ_iso : ∀ u v : Int × Int × Int, Qindef (hypIso u) (hypIso v) = Qindef u v := by
    rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩
    simp only [Qindef, hypIso]; ring
  refine ⟨fun ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ => by simp only [Qindef]; ring,
    fun ⟨v1, v2, v3⟩ => ⟨by simp only [hypIsoInv, hypIso, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩,
                        by simp only [hypIsoInv, hypIso, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩⟩,
    hQ_iso,
    fun v0 h1 h2 h3 => ⟨?_, ?_⟩⟩
  · intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterHyp, hQ_iso, ih]
  · have hpos : ∀ k : Nat, 0 ≤ (iterHyp k v0).1 ∧ 0 ≤ (iterHyp k v0).2.1 ∧ 0 < (iterHyp k v0).2.2 := by
      intro k
      induction k with
      | zero => exact ⟨h1, h2, h3⟩
      | succ k ih =>
        rcases ih with ⟨a, b, c⟩
        simp only [iterHyp, hypIso]
        exact ⟨by omega, by omega, by omega⟩
    have hstep : ∀ k : Nat, (iterHyp k v0).2.2 < (iterHyp (k + 1) v0).2.2 := by
      intro k
      rcases hpos k with ⟨a, b, c⟩
      simp only [iterHyp, hypIso]
      omega
    have hmono : ∀ i j : Nat, i < j → (iterHyp i v0).2.2 < (iterHyp j v0).2.2 := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : i = j
        · subst h; exact hstep i
        · exact lt_trans (ih (by omega)) (hstep j)
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono i j hlt; rw [hij] at this; omega
    · have := hmono j i hgt; rw [hij] at this; omega

private lemma part3 (C : Nat) :
    ¬ ∃ f : Nat → Int × Int × Int,
        (∀ i j : Nat, f i = f j → i = j) ∧
        (∀ k : Nat, Qpos (f k) (f k) ≤ (C : Int)) := by
  rintro ⟨f, hinj, hbound⟩
  have hcoord : ∀ k : Nat, (f k).1.natAbs ≤ C ∧ (f k).2.1.natAbs ≤ C ∧ (f k).2.2.natAbs ≤ C := by
    intro k
    have hk := hbound k
    simp only [Qpos] at hk
    have ha : (f k).1 * (f k).1 ≤ (C : Int) := by nlinarith [sq_nonneg (f k).2.1, sq_nonneg (f k).2.2]
    have hb : (f k).2.1 * (f k).2.1 ≤ (C : Int) := by nlinarith [sq_nonneg (f k).1, sq_nonneg (f k).2.2]
    have hc : (f k).2.2 * (f k).2.2 ≤ (C : Int) := by nlinarith [sq_nonneg (f k).1, sq_nonneg (f k).2.1]
    have hle : ∀ x : Int, x * x ≤ (C : Int) → x.natAbs ≤ C := by
      intro x hx
      by_contra hgt
      have h1 : (C : Int) + 1 ≤ (x.natAbs : Int) := by omega
      have h2 : (x.natAbs : Int) * (x.natAbs : Int) = x * x := by
        cases Int.natAbs_eq x with
        | inl h => conv_rhs => rw [h]
        | inr h =>
          have : x * x = (- (x.natAbs : Int)) * (- (x.natAbs : Int)) := by rw [← h]
          rw [this]; ring
      nlinarith
    exact ⟨hle _ ha, hle _ hb, hle _ hc⟩
  let Φ : Nat → Fin (2 * C + 1) × Fin (2 * C + 1) × Fin (2 * C + 1) := fun k =>
    (⟨((f k).1 + (C : Int)).toNat, by have := (hcoord k).1; omega⟩,
     ⟨((f k).2.1 + (C : Int)).toNat, by have := (hcoord k).2.1; omega⟩,
     ⟨((f k).2.2 + (C : Int)).toNat, by have := (hcoord k).2.2; omega⟩)
  rcases Finite.exists_ne_map_eq_of_infinite Φ with ⟨i, j, hij, hΦ⟩
  apply hij
  apply hinj
  have h1 := congrArg (fun p => p.1.val) hΦ
  have h2 := congrArg (fun p => p.2.1.val) hΦ
  have h3 := congrArg (fun p => p.2.2.val) hΦ
  dsimp only [Φ] at h1 h2 h3
  have hci := hcoord i
  have hcj := hcoord j
  apply Prod.ext
  · omega
  · apply Prod.ext <;> omega

-- Part 4: Grp power helpers
private lemma grp_mul_one {G : Type*} (grp : Grp G) (a : G) : grp.mul a grp.one = a := by
  have h1 : grp.mul (grp.inv a) (grp.mul a grp.one) = grp.mul (grp.inv a) a := by
    rw [← grp.mul_assoc, grp.mul_left_inv, grp.one_mul]
  have h2 := congrArg (grp.mul (grp.inv (grp.inv a))) h1
  rw [← grp.mul_assoc (grp.inv (grp.inv a)), ← grp.mul_assoc (grp.inv (grp.inv a)),
      grp.mul_left_inv, grp.one_mul, grp.one_mul] at h2
  exact h2

private lemma grp_mul_right_inv {G : Type*} (grp : Grp G) (a : G) :
    grp.mul a (grp.inv a) = grp.one := by
  have h1 : grp.mul (grp.inv a) (grp.mul a (grp.inv a)) = grp.mul (grp.inv a) grp.one := by
    rw [← grp.mul_assoc, grp.mul_left_inv, grp.one_mul, grp_mul_one]
  have h2 := congrArg (grp.mul (grp.inv (grp.inv a))) h1
  rw [← grp.mul_assoc (grp.inv (grp.inv a)), ← grp.mul_assoc (grp.inv (grp.inv a)),
      grp.mul_left_inv, grp.one_mul, grp.one_mul] at h2
  exact h2

private lemma grp_inv_inv {G : Type*} (grp : Grp G) (a : G) : grp.inv (grp.inv a) = a := by
  have h1 : grp.mul (grp.inv (grp.inv a)) (grp.inv a) = grp.mul a (grp.inv a) := by
    rw [grp.mul_left_inv, grp_mul_right_inv]
  have h2 := congrArg (fun z => grp.mul z a) h1
  rw [grp.mul_assoc, grp.mul_assoc, grp.mul_left_inv, grp_mul_one, grp_mul_one] at h2
  exact h2

private lemma grp_inv_mul {G : Type*} (grp : Grp G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  have h1 : grp.mul (grp.mul (grp.inv b) (grp.inv a)) (grp.mul a b) = grp.one := by
    rw [grp.mul_assoc (grp.inv b), ← grp.mul_assoc (grp.inv a) a b,
        grp.mul_left_inv, grp.one_mul, grp.mul_left_inv]
  have h2 := congrArg (fun z => grp.mul z (grp.inv (grp.mul a b))) h1
  rw [grp.mul_assoc, grp_mul_right_inv, grp_mul_one, grp.one_mul] at h2
  exact h2.symm

private lemma gPowNat_add {G : Type*} (grp : Grp G) (g : G) (m : Nat) :
    ∀ n : Nat, gPowNat grp g (m + n) = grp.mul (gPowNat grp g m) (gPowNat grp g n)
  | 0 => (grp_mul_one grp _).symm
  | n + 1 => by
    rw [← Nat.add_assoc]
    simp only [gPowNat, gPowNat_add grp g m n, grp.mul_assoc]

private lemma gPow_add {G : Type*} (grp : Grp G) (g : G) (k l : Int) :
    gPow grp g (k + l) = grp.mul (gPow grp g k) (gPow grp g l) := by
  have hinv_cancel_L : ∀ (a b : Nat), b ≤ a →
      grp.mul (gPowNat grp g a) (grp.inv (gPowNat grp g b)) = gPowNat grp g (a - b) := by
    intro a b hba
    have h1 : a = (a - b) + b := by omega
    conv_lhs => rw [h1, gPowNat_add]
    rw [grp.mul_assoc, grp_mul_right_inv, grp_mul_one]
  have hinv_cancel_R : ∀ (a b : Nat), a ≤ b →
      grp.mul (gPowNat grp g a) (grp.inv (gPowNat grp g b)) = grp.inv (gPowNat grp g (b - a)) := by
    intro a b hab
    have h1 : b = (b - a) + a := by omega
    conv_lhs => rw [h1, gPowNat_add, grp_inv_mul]
    rw [← grp.mul_assoc, grp_mul_right_inv, grp.one_mul]
  have hcomm : ∀ (a b : Nat),
      grp.mul (grp.inv (gPowNat grp g a)) (gPowNat grp g b) =
        grp.mul (gPowNat grp g b) (grp.inv (gPowNat grp g a)) := by
    intro a b
    have hnat_comm : grp.mul (gPowNat grp g a) (gPowNat grp g b) =
        grp.mul (gPowNat grp g b) (gPowNat grp g a) := by
      rw [← gPowNat_add, ← gPowNat_add, Nat.add_comm]
    have h1 := congrArg (fun z => grp.mul (grp.inv (gPowNat grp g a)) (grp.mul z (grp.inv (gPowNat grp g a)))) hnat_comm
    rw [← grp.mul_assoc (grp.inv _), ← grp.mul_assoc (grp.inv _), grp.mul_left_inv, grp.one_mul,
        grp.mul_assoc (gPowNat grp g b), grp_mul_right_inv, grp_mul_one] at h1
    exact h1.symm
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      exact gPowNat_add grp g m n
    | negSucc n =>
      by_cases h : n + 1 ≤ m
      · have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
          change (m : Int) + Int.negSucc n = ((m - (n + 1) : Nat) : Int); omega
        rw [heq]
        exact (hinv_cancel_L m (n + 1) h).symm
      · have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
          change (m : Int) + Int.negSucc n = Int.negSucc (n - m); omega
        rw [heq]
        simp only [gPow]
        rw [hinv_cancel_R m (n + 1) (by omega), show n + 1 - m = n - m + 1 by omega]
  | negSucc m =>
    cases l with
    | ofNat n =>
      by_cases h : m + 1 ≤ n
      · have heq : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := by
          change Int.negSucc m + (n : Int) = ((n - (m + 1) : Nat) : Int); omega
        rw [heq]
        simp only [gPow, hcomm]
        exact (hinv_cancel_L n (m + 1) h).symm
      · have heq : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := by
          change Int.negSucc m + (n : Int) = Int.negSucc (m - n); omega
        rw [heq]
        simp only [gPow, hcomm]
        rw [hinv_cancel_R n (m + 1) (by omega), show m + 1 - n = m - n + 1 by omega]
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      simp only [gPow]
      rw [← grp_inv_mul, ← gPowNat_add, show n + 1 + (m + 1) = m + n + 1 + 1 by omega]

private lemma part4 (G : Type) (grp : Grp G) (psi : Int × Int → G) (g0 : G)
    (hpsi_add : ∀ a b c d : Int, psi (a + c, b + d) = grp.mul (psi (a, b)) (psi (c, d)))
    (hcyc : ∀ x : Int × Int, ∃ k : Int, psi x = gPow grp g0 k)
    (_htf : ∀ k l : Int, gPow grp g0 k = gPow grp g0 l → k = l) :
    ∃ w : Int × Int, w ≠ (0, 0) ∧ psi w = grp.one := by
  have hpsi_zero : psi (0, 0) = grp.one := by
    have h := hpsi_add 0 0 0 0
    simp only [add_zero] at h
    have h2 := congrArg (grp.mul (grp.inv (psi (0, 0)))) h
    rw [← grp.mul_assoc, grp.mul_left_inv, grp.one_mul] at h2
    exact h2.symm
  have hpsi_neg : ∀ a b : Int, psi (-a, -b) = grp.inv (psi (a, b)) := by
    intro a b
    have h := hpsi_add (-a) (-b) a b
    simp only [neg_add_cancel, hpsi_zero] at h
    have h2 := congrArg (fun z => grp.mul z (grp.inv (psi (a, b)))) h
    rw [grp.mul_assoc, grp_mul_right_inv, grp_mul_one, grp.one_mul] at h2
    exact h2.symm
  have hpsi_smul : ∀ (n : Int) (a b : Int) (k : Int),
      psi (a, b) = gPow grp g0 k → psi (n * a, n * b) = gPow grp g0 (n * k) := by
    intro n a b k hk
    have hnat : ∀ m : Nat, psi ((m : Int) * a, (m : Int) * b) = gPow grp g0 ((m : Int) * k) := by
      intro m
      induction m with
      | zero => simp [hpsi_zero, gPow, gPowNat]
      | succ m ih =>
        have h1 : ((m + 1 : Nat) : Int) * a = (m : Int) * a + a := by push_cast; ring
        have h2 : ((m + 1 : Nat) : Int) * b = (m : Int) * b + b := by push_cast; ring
        have h3 : ((m + 1 : Nat) : Int) * k = (m : Int) * k + k := by push_cast; ring
        rw [h1, h2, h3, hpsi_add, ih, hk, gPow_add]
    cases n with
    | ofNat m => exact hnat m
    | negSucc m =>
      have h1 : Int.negSucc m * a = -(((m + 1 : Nat) : Int) * a) := by
        change -((m + 1 : Nat) : Int) * a = _; ring
      have h2 : Int.negSucc m * b = -(((m + 1 : Nat) : Int) * b) := by
        change -((m + 1 : Nat) : Int) * b = _; ring
      have h3 : Int.negSucc m * k = -(((m + 1 : Nat) : Int) * k) := by
        change -((m + 1 : Nat) : Int) * k = _; ring
      rw [h1, h2, h3, hpsi_neg, hnat (m + 1)]
      have hinv_pow : ∀ z : Int, grp.inv (gPow grp g0 z) = gPow grp g0 (-z) := by
        intro z
        have h := gPow_add grp g0 (-z) z
        rw [neg_add_cancel] at h
        have h0 : gPow grp g0 0 = grp.one := rfl
        rw [h0] at h
        have h2' := congrArg (fun u => grp.mul u (grp.inv (gPow grp g0 z))) h
        rw [grp.mul_assoc, grp_mul_right_inv, grp_mul_one, grp.one_mul] at h2'
        exact h2'
      exact hinv_pow _
  rcases hcyc (1, 0) with ⟨k1, hk1⟩
  rcases hcyc (0, 1) with ⟨k2, hk2⟩
  by_cases h0 : k1 = 0
  · refine ⟨(1, 0), by decide, ?_⟩
    rw [hk1, h0]; rfl
  · refine ⟨(-k2, k1), fun h => h0 (congrArg Prod.snd h), ?_⟩
    have h1 := hpsi_smul (-k2) 1 0 k1 hk1
    have h2 := hpsi_smul k1 0 1 k2 hk2
    simp only [mul_one, mul_zero] at h1 h2
    have h3 := hpsi_add (-k2) 0 0 k1
    simp only [add_zero, zero_add] at h3
    rw [h3, h1, h2, ← gPow_add]
    have hzero : -k2 * k1 + k1 * k2 = 0 := by ring
    rw [hzero]; rfl

end OMA.S_mo_495418_Proof

theorem OMA.solution : type_of% @OMA.S_mo_495418.main :=
  ⟨⟨OMA.S_mo_495418_Proof.part1_hom,
    OMA.S_mo_495418_Proof.part1_tri,
    OMA.S_mo_495418_Proof.part1_fin⟩,
   OMA.S_mo_495418_Proof.part2,
   OMA.S_mo_495418_Proof.part3,
   OMA.S_mo_495418_Proof.part4⟩

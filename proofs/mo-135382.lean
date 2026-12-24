import OMAStatements.S_mo_135382
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_135382

namespace P135382

def toV {R : Type} (Q : QuadForm4 R) : Fin 10 → R :=
  ![Q.a11, Q.a22, Q.a33, Q.a44, Q.a12, Q.a13, Q.a14, Q.a23, Q.a24, Q.a34]

lemma toV_inj {R : Type} {P Q : QuadForm4 R} (h : toV P = toV Q) : P = Q := by
  cases P; cases Q
  simp [toV, funext_iff, Fin.forall_fin_succ] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

lemma toV_sumFin {R : Type} [CommRing R] :
    ∀ {m : ℕ} (f : Fin m → QuadForm4 R), toV (sumFin f) = ∑ i, toV (f i)
  | 0, f => by
    funext t; simp only [sumFin, Finset.univ_eq_empty, Finset.sum_empty]
    fin_cases t <;> rfl
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, ← toV_sumFin]
    funext t; simp only [sumFin, Pi.add_apply]
    fin_cases t <;> rfl

lemma toV_smul {R : Type} [CommRing R] (c : R) (Q : QuadForm4 R) :
    toV (QuadForm4.smul c Q) = c • toV Q := by
  funext t; fin_cases t <;> rfl

/-- integer coordinates of the 12 rays -/
def rZ (k : Fin 12) : Fin 10 → ℤ := toV (secondPerfectRays k)

def rK {R : Type} [CommRing R] (k : Fin 12) : Fin 10 → R := fun t => ((rZ k t : ℤ) : R)

lemma rZ_val : rZ = ![![1,0,0,0,0,0,0,0,0,0], ![0,1,0,0,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0,0], ![1,0,1,0,0,-1,0,0,0,0], ![1,0,0,1,0,0,-1,0,0,0],
    ![0,1,1,0,0,0,0,-1,0,0], ![0,1,0,1,0,0,0,0,-1,0], ![0,0,1,1,0,0,0,0,0,-1],
    ![1,1,1,0,1,-1,0,-1,0,0], ![1,1,0,1,1,0,-1,0,-1,0], ![1,1,1,1,1,-1,-1,-1,-1,1]] := by
  funext k t; fin_cases k <;> fin_cases t <;> rfl

lemma kernel {R : Type} [CommRing R] (δ : Fin 12 → R) (h : ∑ k, δ k • (rK k : Fin 10 → R) = 0) :
    δ 1 = δ 0 ∧ δ 8 = δ 0 ∧ δ 11 = δ 0 ∧ δ 4 = δ 3 ∧ δ 6 = δ 3 ∧ δ 10 = δ 3 ∧
    δ 5 = δ 2 ∧ δ 7 = δ 2 ∧ δ 9 = δ 2 ∧ δ 0 + δ 3 + δ 2 = 0 := by
  have E : ∀ t, ∑ k, δ k * rK k t = 0 := fun t => by
    have := congrFun h t; simpa [Finset.sum_apply] using this
  have E0 := E 0; have E1 := E 1; have E2 := E 2; have E3 := E 3; have E4 := E 4
  have E5 := E 5; have E6 := E 6; have E7 := E 7; have E8 := E 8; have E9 := E 9
  simp [Fin.sum_univ_succ, rK, rZ_val] at E0 E1 E2 E3 E4 E5 E6 E7 E8 E9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1 : R) * (E0 - E1 + E5 + E6 - E7 - E8)
  · linear_combination (-1 : R) * (E0 + E5 + E6 + E9)
  · linear_combination (-1 : R) * (E0 + E5 + E6)
  · linear_combination (-1 : R) * (E3 + E4 + E5 + E6 + E8 + E9)
  · linear_combination (-1 : R) * (E3 + E4 + E6 + E7 + E8 + E9)
  · linear_combination (-1 : R) * (E3 + E6 + E8 + E9)
  · linear_combination (-1 : R) * (E2 + E4 + E5 + E6 + E7 + E9)
  · linear_combination (-1 : R) * (E2 + E4 + E5 + E7 + E8 + E9)
  · linear_combination (-1 : R) * (E2 + E5 + E7 + E9)
  · linear_combination E0 + E2 + E3 + E4 + 2 * E5 + 2 * E6 + E7 + E8 + 2 * E9


lemma triad_sum {R : Type} [CommRing R] (v l : Fin 4 → R) (a : Fin 4) :
    l a * (v 0 + v 1 + v 2 + v 3) +
      (l (skip4 a ⟨0, by decide⟩) - l a) * v (skip4 a ⟨0, by decide⟩) +
      (l (skip4 a ⟨1, by decide⟩) - l a) * v (skip4 a ⟨1, by decide⟩) +
      (l (skip4 a ⟨2, by decide⟩) - l a) * v (skip4 a ⟨2, by decide⟩) =
    l 0 * v 0 + l 1 * v 1 + l 2 * v 2 + l 3 * v 3 := by
  fin_cases a <;> simp [skip4] <;> ring

def conv {R : Type} [CommRing R] (a b c : Fin 4) (l : Fin 12 → R) (i : Fin 10) : R :=
  match i.val with
  | 0 => l (triad1 a) + l (triad2 b) + l (triad3 c)
  | 1 => l (triad1 (skip4 a ⟨0, by decide⟩)) - l (triad1 a)
  | 2 => l (triad1 (skip4 a ⟨1, by decide⟩)) - l (triad1 a)
  | 3 => l (triad1 (skip4 a ⟨2, by decide⟩)) - l (triad1 a)
  | 4 => l (triad2 (skip4 b ⟨0, by decide⟩)) - l (triad2 b)
  | 5 => l (triad2 (skip4 b ⟨1, by decide⟩)) - l (triad2 b)
  | 6 => l (triad2 (skip4 b ⟨2, by decide⟩)) - l (triad2 b)
  | 7 => l (triad3 (skip4 c ⟨0, by decide⟩)) - l (triad3 c)
  | 8 => l (triad3 (skip4 c ⟨1, by decide⟩)) - l (triad3 c)
  | _ => l (triad3 (skip4 c ⟨2, by decide⟩)) - l (triad3 c)

def aZ (a b c : Fin 4) (i : Fin 10) : Fin 10 → ℤ := toV (subdivConeRays a b c i)

def aK {R : Type} [CommRing R] (a b c : Fin 4) (i : Fin 10) : Fin 10 → R :=
  fun t => ((aZ a b c i t : ℤ) : R)

lemma e_T1 (t : Fin 10) : toV centralForm t =
    rZ (triad1 0) t + rZ (triad1 1) t + rZ (triad1 2) t + rZ (triad1 3) t := by
  fin_cases t <;> rfl
lemma e_T2 (t : Fin 10) : toV centralForm t =
    rZ (triad2 0) t + rZ (triad2 1) t + rZ (triad2 2) t + rZ (triad2 3) t := by
  fin_cases t <;> rfl
lemma e_T3 (t : Fin 10) : toV centralForm t =
    rZ (triad3 0) t + rZ (triad3 1) t + rZ (triad3 2) t + rZ (triad3 3) t := by
  fin_cases t <;> rfl

lemma sum12 {R : Type} [CommRing R] (f : Fin 12 → R) : ∑ k, f k =
    (f (triad1 0) + f (triad1 1) + f (triad1 2) + f (triad1 3)) +
    (f (triad2 0) + f (triad2 1) + f (triad2 2) + f (triad2 3)) +
    (f (triad3 0) + f (triad3 1) + f (triad3 2) + f (triad3 3)) := by
  simp [Fin.sum_univ_succ, triad1, triad2, triad3]
  ring

lemma sum10 {R : Type} [CommRing R] (f : Fin 10 → R) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]
  ring

lemma convC {R : Type} [CommRing R] (a b c : Fin 4) (l : Fin 12 → R) (t : Fin 10) :
    ∑ i, conv a b c l i * aK a b c i t = ∑ k, l k * rK k t := by
  rw [sum10, sum12]
  have h1 := triad_sum (fun q => (rK (triad1 q) t : R)) (fun q => l (triad1 q)) a
  have h2 := triad_sum (fun q => (rK (triad2 q) t : R)) (fun q => l (triad2 q)) b
  have h3 := triad_sum (fun q => (rK (triad3 q) t : R)) (fun q => l (triad3 q)) c
  have g1 : (aK a b c 0 t : R) = rK (triad1 0) t + rK (triad1 1) t + rK (triad1 2) t +
      rK (triad1 3) t := by
    simp only [aK, aZ, rK]; rw [show subdivConeRays a b c 0 = centralForm from rfl, e_T1]; push_cast; rfl
  have g2 : (aK a b c 0 t : R) = rK (triad2 0) t + rK (triad2 1) t + rK (triad2 2) t +
      rK (triad2 3) t := by
    simp only [aK, aZ, rK]; rw [show subdivConeRays a b c 0 = centralForm from rfl, e_T2]; push_cast; rfl
  have g3 : (aK a b c 0 t : R) = rK (triad3 0) t + rK (triad3 1) t + rK (triad3 2) t +
      rK (triad3 3) t := by
    simp only [aK, aZ, rK]; rw [show subdivConeRays a b c 0 = centralForm from rfl, e_T3]; push_cast; rfl
  try simp only at h1 h2 h3
  have c0 : conv a b c l 0 = l (triad1 a) + l (triad2 b) + l (triad3 c) := rfl
  rw [c0]
  show _ + (l (triad1 (skip4 a ⟨0, by decide⟩)) - l (triad1 a)) * rK (R := R) (triad1 (skip4 a ⟨0, by decide⟩)) t
    + (l (triad1 (skip4 a ⟨1, by decide⟩)) - l (triad1 a)) * rK (R := R) (triad1 (skip4 a ⟨1, by decide⟩)) t
    + (l (triad1 (skip4 a ⟨2, by decide⟩)) - l (triad1 a)) * rK (R := R) (triad1 (skip4 a ⟨2, by decide⟩)) t
    + (l (triad2 (skip4 b ⟨0, by decide⟩)) - l (triad2 b)) * rK (R := R) (triad2 (skip4 b ⟨0, by decide⟩)) t
    + (l (triad2 (skip4 b ⟨1, by decide⟩)) - l (triad2 b)) * rK (R := R) (triad2 (skip4 b ⟨1, by decide⟩)) t
    + (l (triad2 (skip4 b ⟨2, by decide⟩)) - l (triad2 b)) * rK (R := R) (triad2 (skip4 b ⟨2, by decide⟩)) t
    + (l (triad3 (skip4 c ⟨0, by decide⟩)) - l (triad3 c)) * rK (R := R) (triad3 (skip4 c ⟨0, by decide⟩)) t
    + (l (triad3 (skip4 c ⟨1, by decide⟩)) - l (triad3 c)) * rK (R := R) (triad3 (skip4 c ⟨1, by decide⟩)) t
    + (l (triad3 (skip4 c ⟨2, by decide⟩)) - l (triad3 c)) * rK (R := R) (triad3 (skip4 c ⟨2, by decide⟩)) t = _
  linear_combination h1 + h2 + h3 + l (triad1 a) * g1 + l (triad2 b) * g2 + l (triad3 c) * g3


def unskip (a q : Fin 4) : Fin 3 :=
  if h : q.val < a.val then ⟨q.val, by omega⟩
  else ⟨q.val - 1, by omega⟩

lemma skip_unskip : ∀ a : Fin 4, ∀ p : Fin 3, skip4 a p ≠ a ∧ unskip a (skip4 a p) = p := by
  decide

lemma omit_of : ∀ a q : Fin 4, q ≠ skip4 a ⟨0, by decide⟩ → q ≠ skip4 a ⟨1, by decide⟩ →
    q ≠ skip4 a ⟨2, by decide⟩ → q = a := by
  decide

def liftT {R : Type} [CommRing R] (a : Fin 4) (base : R) (f : Fin 3 → R) (q : Fin 4) : R :=
  if q = a then base else base + f (unskip a q)

def lift {R : Type} [CommRing R] (a b c : Fin 4) (x : Fin 10 → R) (k : Fin 12) : R :=
  let L1 := liftT a (x 0) (fun p => x ⟨p.val + 1, by omega⟩)
  let L2 := liftT b 0 (fun p => x ⟨p.val + 4, by omega⟩)
  let L3 := liftT c 0 (fun p => x ⟨p.val + 7, by omega⟩)
  match k.val with
  | 0 => L1 0 | 1 => L1 1 | 8 => L1 2 | 11 => L1 3
  | 3 => L2 0 | 4 => L2 1 | 6 => L2 2 | 10 => L2 3
  | 2 => L3 0 | 5 => L3 1 | 7 => L3 2 | _ => L3 3

lemma lift_T1 {R : Type} [CommRing R] (a b c : Fin 4) (x : Fin 10 → R) (q : Fin 4) :
    lift a b c x (triad1 q) = liftT a (x 0) (fun p => x ⟨p.val + 1, by omega⟩) q := by
  fin_cases q <;> rfl
lemma lift_T2 {R : Type} [CommRing R] (a b c : Fin 4) (x : Fin 10 → R) (q : Fin 4) :
    lift a b c x (triad2 q) = liftT b 0 (fun p => x ⟨p.val + 4, by omega⟩) q := by
  fin_cases q <;> rfl
lemma lift_T3 {R : Type} [CommRing R] (a b c : Fin 4) (x : Fin 10 → R) (q : Fin 4) :
    lift a b c x (triad3 q) = liftT c 0 (fun p => x ⟨p.val + 7, by omega⟩) q := by
  fin_cases q <;> rfl

lemma liftT_self {R : Type} [CommRing R] (a : Fin 4) (base : R) (f : Fin 3 → R) :
    liftT a base f a = base := by simp [liftT]

lemma liftT_skip {R : Type} [CommRing R] (a : Fin 4) (base : R) (f : Fin 3 → R) (p : Fin 3) :
    liftT a base f (skip4 a p) = base + f p := by
  simp [liftT, (skip_unskip a p).1, (skip_unskip a p).2]

lemma conv_lift {R : Type} [CommRing R] (a b c : Fin 4) (x : Fin 10 → R) :
    conv a b c (lift a b c x) = x := by
  funext i
  fin_cases i <;>
  simp only [conv, lift_T1, lift_T2, lift_T3, liftT_self, liftT_skip] <;>
  simp only [add_zero, add_sub_cancel_left] <;> rfl

lemma liftL {R : Type} [CommRing R] (a b c : Fin 4) (x : Fin 10 → R) (t : Fin 10) :
    ∑ i, x i * aK a b c i t = ∑ k, lift a b c x k * rK k t := by
  rw [← convC, conv_lift]

lemma liftT_nonneg {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : Fin 4) (base : K) (f : Fin 3 → K) (hf : ∀ p, 0 ≤ f p) (q : Fin 4) :
    base ≤ liftT a base f q := by
  unfold liftT; split_ifs
  · exact le_refl _
  · linarith [hf (unskip a q)]

lemma lift_nonneg {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : Fin 4) (x : Fin 10 → K) (hx : ∀ i, 0 ≤ x i) (k : Fin 12) : 0 ≤ lift a b c x k := by
  have h1 := fun q => liftT_nonneg a (x 0) (fun p => x ⟨p.val + 1, by omega⟩) (fun _ => hx _) q
  have h2 := fun q => liftT_nonneg b (0 : K) (fun p => x ⟨p.val + 4, by omega⟩) (fun _ => hx _) q
  have h3 := fun q => liftT_nonneg c (0 : K) (fun p => x ⟨p.val + 7, by omega⟩) (fun _ => hx _) q
  have h0 := hx 0
  fin_cases k
  · exact le_trans h0 (h1 0)
  · exact le_trans h0 (h1 1)
  · exact h3 0
  · exact h2 0
  · exact h2 1
  · exact h3 1
  · exact h2 2
  · exact h3 2
  · exact le_trans h0 (h1 2)
  · exact h3 3
  · exact h2 3
  · exact le_trans h0 (h1 3)

/-! cone membership in coordinates -/

lemma toV_castInt {K : Type} [CommRing K] (Q : QuadForm4 ℤ) (t : Fin 10) :
    toV (QuadForm4.castInt (R := K) Q) t = ((toV Q t : ℤ) : K) := by
  fin_cases t <;> rfl

lemma eqV {K : Type} [CommRing K] {m : ℕ} (rays : Fin m → QuadForm4 ℤ) (Q : QuadForm4 K)
    (c : Fin m → K) :
    Q = sumFin (fun i => QuadForm4.smul (c i) (QuadForm4.castInt (rays i))) ↔
      ∀ t, toV Q t = ∑ i, c i * ((toV (rays i) t : ℤ) : K) := by
  constructor
  · rintro rfl t
    rw [toV_sumFin]
    simp [Finset.sum_apply, toV_smul, toV_castInt]
  · intro h
    apply toV_inj
    rw [toV_sumFin]
    funext t
    rw [h t]
    simp [Finset.sum_apply, toV_smul, toV_castInt]

lemma inCone12 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (Q : QuadForm4 K) :
    InCone (fun i => (secondPerfectRays i).castInt) Q ↔
      ∃ c : Fin 12 → K, (∀ i, 0 ≤ c i) ∧ ∀ t, toV Q t = ∑ k, c k * rK k t := by
  unfold InCone
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, (eqV _ Q c).1 h⟩
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, (eqV _ Q c).2 h⟩

lemma inConeS {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c : Fin 4)
    (Q : QuadForm4 K) :
    InCone (fun i => (subdivConeRays a b c i).castInt) Q ↔
      ∃ x : Fin 10 → K, (∀ i, 0 ≤ x i) ∧ ∀ t, toV Q t = ∑ i, x i * aK a b c i t := by
  unfold InCone
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (eqV _ Q x).1 h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (eqV _ Q x).2 h⟩

lemma covering {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (Q : QuadForm4 K) :
    InCone (fun i => (secondPerfectRays i).castInt) Q ↔
      ∃ a b c : Fin 4, InCone (fun i => (subdivConeRays a b c i).castInt) Q := by
  rw [inCone12]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun q => l (triad1 q))
      Finset.univ_nonempty
    obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (fun q => l (triad2 q))
      Finset.univ_nonempty
    obtain ⟨c, -, hc⟩ := Finset.exists_min_image Finset.univ (fun q => l (triad3 q))
      Finset.univ_nonempty
    refine ⟨a, b, c, (inConeS a b c Q).2 ⟨conv a b c l, ?_, fun t => by rw [h t, convC]⟩⟩
    intro i
    fin_cases i <;> simp only [conv, Fin.isValue, sub_nonneg]
    · exact add_nonneg (add_nonneg (hl _) (hl _)) (hl _)
    all_goals first
      | exact ha _ (Finset.mem_univ _)
      | exact hb _ (Finset.mem_univ _)
      | exact hc _ (Finset.mem_univ _)
  · rintro ⟨a, b, c, hQ⟩
    obtain ⟨x, hx, h⟩ := (inConeS a b c Q).1 hQ
    exact ⟨lift a b c x, lift_nonneg a b c x hx, fun t => by rw [h t, liftL]⟩


lemma T1c {R : Type} [CommRing R] (δ : Fin 12 → R) (h1 : δ 1 = δ 0) (h2 : δ 8 = δ 0)
    (h3 : δ 11 = δ 0) (q : Fin 4) : δ (triad1 q) = δ (triad1 0) := by
  fin_cases q
  · rfl
  · exact h1
  · exact h2
  · exact h3
lemma T2c {R : Type} [CommRing R] (δ : Fin 12 → R) (h1 : δ 4 = δ 3) (h2 : δ 6 = δ 3)
    (h3 : δ 10 = δ 3) (q : Fin 4) : δ (triad2 q) = δ (triad2 0) := by
  fin_cases q
  · rfl
  · exact h1
  · exact h2
  · exact h3
lemma T3c {R : Type} [CommRing R] (δ : Fin 12 → R) (h1 : δ 5 = δ 2) (h2 : δ 7 = δ 2)
    (h3 : δ 9 = δ 2) (q : Fin 4) : δ (triad3 q) = δ (triad3 0) := by
  fin_cases q
  · rfl
  · exact h1
  · exact h2
  · exact h3

/-- triad-wise constancy of a kernel vector -/
lemma kernelT {R : Type} [CommRing R] (δ : Fin 12 → R) (h : ∀ t, ∑ k, δ k * rK k t = 0) :
    (∀ q, δ (triad1 q) = δ (triad1 0)) ∧ (∀ q, δ (triad2 q) = δ (triad2 0)) ∧
    (∀ q, δ (triad3 q) = δ (triad3 0)) ∧ δ (triad1 0) + δ (triad2 0) + δ (triad3 0) = 0 := by
  have hk := kernel δ (by funext t; simpa [Finset.sum_apply] using h t)
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, s⟩ := hk
  exact ⟨T1c δ a1 a2 a3, T2c δ b1 b2 b3, T3c δ c1 c2 c3, s⟩

lemma indep {R : Type} [CommRing R] (a b c : Fin 4) (y : Fin 10 → R)
    (h : ∀ t, ∑ i, y i * aK a b c i t = 0) : y = 0 := by
  obtain ⟨h1, h2, h3, s⟩ := kernelT (lift a b c y) (fun t => by rw [← liftL]; exact h t)
  have e1a := h1 a
  have e2b := h2 b
  have e3c := h3 c
  rw [lift_T1, liftT_self] at e1a
  rw [lift_T2, liftT_self] at e2b
  rw [lift_T3, liftT_self] at e3c
  have y0 : y 0 = 0 := by rw [e1a]; linear_combination s + e2b + e3c
  have p1 : ∀ p : Fin 3, y ⟨p.val + 1, by omega⟩ = 0 := fun p => by
    have := h1 (skip4 a p); rw [lift_T1, liftT_skip, ← e1a, y0] at this; simpa using this
  have p2 : ∀ p : Fin 3, y ⟨p.val + 4, by omega⟩ = 0 := fun p => by
    have := h2 (skip4 b p); rw [lift_T2, liftT_skip, ← e2b] at this; simpa using this
  have p3 : ∀ p : Fin 3, y ⟨p.val + 7, by omega⟩ = 0 := fun p => by
    have := h3 (skip4 c p); rw [lift_T3, liftT_skip, ← e3c] at this; simpa using this
  funext i
  fin_cases i
  · exact y0
  · exact p1 0
  · exact p1 1
  · exact p1 2
  · exact p2 0
  · exact p2 1
  · exact p2 2
  · exact p3 0
  · exact p3 1
  · exact p3 2

def lamM (M : QuadForm4 ℤ) : Fin 12 → ℤ :=
  ![M.a11 + M.a13 + M.a14, M.a22 + M.a23 + M.a24, M.a33 + M.a12 + M.a13 + M.a23 + M.a34,
    M.a44 + M.a14 + M.a24 + M.a34, -M.a12 - M.a13, -M.a14, -M.a12 - M.a23, -M.a24, -M.a34,
    M.a12, 0, 0]

lemma lamM_spec (M : QuadForm4 ℤ) (t : Fin 10) : ∑ k, lamM M k * rK k t = toV M t := by
  fin_cases t <;> simp [Fin.sum_univ_succ, rK, rZ_val, lamM, toV] <;> ring

lemma eqVZ {m : ℕ} (rays : Fin m → QuadForm4 ℤ) (Q : QuadForm4 ℤ) (c : Fin m → ℤ) :
    Q = sumFin (fun i => QuadForm4.smul (c i) (rays i)) ↔
      ∀ t, toV Q t = ∑ i, c i * toV (rays i) t := by
  constructor
  · rintro rfl t
    rw [toV_sumFin]
    simp [Finset.sum_apply, toV_smul]
  · intro h
    apply toV_inj
    rw [toV_sumFin]
    funext t
    rw [h t]
    simp [Finset.sum_apply, toV_smul]

lemma unimodS (a b c : Fin 4) : IsUnimodularBasis (subdivConeRays a b c) := by
  intro M
  refine ⟨conv a b c (lamM M), ?_, ?_⟩
  · refine (eqVZ _ _ _).2 ?_
    intro t
    have := convC a b c (lamM M) t
    have h2 := lamM_spec M t
    simp only [aK, rK, Int.cast_id] at this h2
    show toV M t = ∑ i, conv a b c (lamM M) i * aZ a b c i t
    rw [this, h2]
  · intro y hy
    replace hy := (eqVZ _ _ _).1 hy
    have h0 : ∀ t, ∑ i, (y - conv a b c (lamM M)) i * aK a b c i t = 0 := by
      intro t
      have := convC a b c (lamM M) t
      have h2 := lamM_spec M t
      simp only [aK, rK, Int.cast_id] at this h2 ⊢
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [this, h2, hy t]
      exact sub_self _
    have := indep a b c _ h0
    exact sub_eq_zero.mp this

def pZ (k : Fin 10) : Fin 10 → ℤ := toV (principalRays k)

lemma pZ_val : pZ = ![![1,0,0,0,0,0,0,0,0,0], ![0,1,0,0,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0,0], ![1,1,0,0,-1,0,0,0,0,0], ![1,0,1,0,0,-1,0,0,0,0],
    ![1,0,0,1,0,0,-1,0,0,0], ![0,1,1,0,0,0,0,-1,0,0], ![0,1,0,1,0,0,0,0,-1,0],
    ![0,0,1,1,0,0,0,0,0,-1]] := by
  funext k t; fin_cases k <;> fin_cases t <;> rfl

def muM (M : QuadForm4 ℤ) : Fin 10 → ℤ :=
  ![M.a11 + M.a12 + M.a13 + M.a14, M.a22 + M.a12 + M.a23 + M.a24,
    M.a33 + M.a13 + M.a23 + M.a34, M.a44 + M.a14 + M.a24 + M.a34,
    -M.a12, -M.a13, -M.a14, -M.a23, -M.a24, -M.a34]

lemma unimodP : IsUnimodularBasis principalRays := by
  intro M
  refine ⟨muM M, ?_, ?_⟩
  · refine (eqVZ _ _ _).2 ?_
    intro t
    show toV M t = ∑ i, muM M i * pZ i t
    fin_cases t <;> simp [Fin.sum_univ_succ, muM, toV, pZ_val] <;> ring
  · intro y hy
    replace hy := (eqVZ _ _ _).1 hy
    have E : ∀ t, ∑ i, y i * pZ i t = toV M t := fun t => (hy t).symm
    have E0 := E 0; have E1 := E 1; have E2 := E 2; have E3 := E 3; have E4 := E 4
    have E5 := E 5; have E6 := E 6; have E7 := E 7; have E8 := E 8; have E9 := E 9
    simp [Fin.sum_univ_succ, pZ_val, toV] at E0 E1 E2 E3 E4 E5 E6 E7 E8 E9
    funext i
    fin_cases i <;> simp [muM] <;> linarith


section ord
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma triArg (a a' : Fin 4) (p : Fin 3) (base base' : K) (f f' : Fin 3 → K)
    (hf' : ∀ p, 0 ≤ f' p) (hq : skip4 a p = a')
    (e : liftT a base f (skip4 a p) - liftT a' base' f' (skip4 a p) =
      liftT a base f a - liftT a' base' f' a) : f p ≤ 0 := by
  rw [liftT_skip, liftT_self] at e
  rw [hq, liftT_self] at e
  have := liftT_nonneg a' base' f' hf' a
  linarith

lemma fanT1 (a b c a' b' c' : Fin 4) (x d : Fin 10 → K) (hd : ∀ i, 0 ≤ d i)
    (h1 : ∀ q, (fun k => lift a b c x k - lift a' b' c' d k) (triad1 q) =
      (fun k => lift a b c x k - lift a' b' c' d k) (triad1 0))
    (p : Fin 3) (hne : ∀ p', skip4 a p ≠ skip4 a' p') : x ⟨p.val + 1, by omega⟩ ≤ 0 := by
  have hq := omit_of a' (skip4 a p) (hne _) (hne _) (hne _)
  have e := (h1 (skip4 a p)).trans (h1 a).symm
  simp only [lift_T1] at e
  exact triArg a a' p _ _ _ _ (fun _ => hd _) hq e

lemma fanT2 (a b c a' b' c' : Fin 4) (x d : Fin 10 → K) (hd : ∀ i, 0 ≤ d i)
    (h1 : ∀ q, (fun k => lift a b c x k - lift a' b' c' d k) (triad2 q) =
      (fun k => lift a b c x k - lift a' b' c' d k) (triad2 0))
    (p : Fin 3) (hne : ∀ p', skip4 b p ≠ skip4 b' p') : x ⟨p.val + 4, by omega⟩ ≤ 0 := by
  have hq := omit_of b' (skip4 b p) (hne _) (hne _) (hne _)
  have e := (h1 (skip4 b p)).trans (h1 b).symm
  simp only [lift_T2] at e
  exact triArg b b' p _ _ _ _ (fun _ => hd _) hq e

lemma fanT3 (a b c a' b' c' : Fin 4) (x d : Fin 10 → K) (hd : ∀ i, 0 ≤ d i)
    (h1 : ∀ q, (fun k => lift a b c x k - lift a' b' c' d k) (triad3 q) =
      (fun k => lift a b c x k - lift a' b' c' d k) (triad3 0))
    (p : Fin 3) (hne : ∀ p', skip4 c p ≠ skip4 c' p') : x ⟨p.val + 7, by omega⟩ ≤ 0 := by
  have hq := omit_of c' (skip4 c p) (hne _) (hne _) (hne _)
  have e := (h1 (skip4 c p)).trans (h1 c).symm
  simp only [lift_T3] at e
  exact triArg c c' p _ _ _ _ (fun _ => hd _) hq e

lemma fan (a b c a' b' c' : Fin 4) (coeff : Fin 10 → K) (hc : ∀ i, (0 : K) ≤ coeff i)
    (hin : InCone (fun i => (subdivConeRays a' b' c' i).castInt)
          (sumFin (fun i => QuadForm4.smul (coeff i) (subdivConeRays a b c i).castInt)))
    (i : Fin 10) (H : ∀ j : Fin 10, subdivConeRays a b c i ≠ subdivConeRays a' b' c' j) :
    coeff i = 0 := by
  obtain ⟨d, hd, hQ⟩ := (inConeS a' b' c' _).1 hin
  have hQ' := (eqV (subdivConeRays a b c) _ coeff).1 rfl
  have hδ : ∀ t, ∑ k, (fun k => lift a b c coeff k - lift a' b' c' d k) k * rK k t = 0 := by
    intro t
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← liftL, ← liftL]
    have h1 := hQ' t
    have h2 := hQ t
    simp only [aK, aZ] at h1 h2 ⊢
    rw [← h1, ← h2, sub_self]
  obtain ⟨h1, h2, h3, -⟩ := kernelT _ hδ
  fin_cases i
  · exact (H 0 rfl).elim
  all_goals apply le_antisymm _ (hc _)
  · refine fanT1 a b c a' b' c' coeff d hd h1 ⟨0, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 1 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
      | exact H 2 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
      | exact H 3 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
  · refine fanT1 a b c a' b' c' coeff d hd h1 ⟨1, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 1 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
      | exact H 2 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
      | exact H 3 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
  · refine fanT1 a b c a' b' c' coeff d hd h1 ⟨2, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 1 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
      | exact H 2 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
      | exact H 3 (congrArg (fun q => secondPerfectRays (triad1 q)) h)
  · refine fanT2 a b c a' b' c' coeff d hd h2 ⟨0, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 4 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
      | exact H 5 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
      | exact H 6 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
  · refine fanT2 a b c a' b' c' coeff d hd h2 ⟨1, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 4 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
      | exact H 5 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
      | exact H 6 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
  · refine fanT2 a b c a' b' c' coeff d hd h2 ⟨2, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 4 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
      | exact H 5 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
      | exact H 6 (congrArg (fun q => secondPerfectRays (triad2 q)) h)
  · refine fanT3 a b c a' b' c' coeff d hd h3 ⟨0, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 7 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
      | exact H 8 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
      | exact H 9 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
  · refine fanT3 a b c a' b' c' coeff d hd h3 ⟨1, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 7 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
      | exact H 8 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
      | exact H 9 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
  · refine fanT3 a b c a' b' c' coeff d hd h3 ⟨2, by decide⟩ fun p' h => ?_
    fin_cases p' <;> first
      | exact H 7 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
      | exact H 8 (congrArg (fun q => secondPerfectRays (triad3 q)) h)
      | exact H 9 (congrArg (fun q => secondPerfectRays (triad3 q)) h)

end ord


section ord2
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mon (x : Fin 4 → K) : Fin 10 → K :=
  ![x 0 * x 0, x 1 * x 1, x 2 * x 2, x 3 * x 3, 2 * (x 0 * x 1), 2 * (x 0 * x 2),
    2 * (x 0 * x 3), 2 * (x 1 * x 2), 2 * (x 1 * x 3), 2 * (x 2 * x 3)]

lemma evalLin (Q : QuadForm4 K) (x : Fin 4 → K) : Q.eval x = ∑ t, toV Q t * mon x t := by
  simp [QuadForm4.eval, Fin.sum_univ_succ, toV, mon]; ring

lemma eval_comb {m : ℕ} (rays : Fin m → QuadForm4 ℤ) (c : Fin m → K) (Q : QuadForm4 K)
    (h : ∀ t, toV Q t = ∑ i, c i * ((toV (rays i) t : ℤ) : K)) (x : Fin 4 → K) :
    Q.eval x = ∑ i, c i * ((rays i).castInt (R := K)).eval x := by
  rw [evalLin]
  simp only [h, evalLin, toV_castInt, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

lemma eval_rank1 (v : Fin 4 → ℤ) (x : Fin 4 → K) :
    ((QuadForm4.rank1 v).castInt (R := K)).eval x =
      ((v 0 : K) * x 0 + (v 1 : K) * x 1 + (v 2 : K) * x 2 + (v 3 : K) * x 3) ^ 2 := by
  simp [QuadForm4.eval, QuadForm4.castInt, QuadForm4.rank1]; ring

lemma eval_e (x : Fin 4 → K) : (centralForm.castInt (R := K)).eval x =
    x 0 ^ 2 + x 1 ^ 2 + (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 := by
  simp [QuadForm4.eval, QuadForm4.castInt, centralForm]; ring

lemma e_pos (x : Fin 4 → K) (hx : ∃ i : Fin 4, x i ≠ 0) :
    0 < (centralForm.castInt (R := K)).eval x := by
  rw [eval_e]
  by_contra hle
  push Not at hle
  have s0 := sq_nonneg (x 0)
  have s1 := sq_nonneg (x 1)
  have s2 := sq_nonneg (x 2 - x 3)
  have s3 := sq_nonneg (x 0 + x 1 - x 2 - x 3)
  have h0 : x 0 ^ 2 = 0 := by linarith
  have h1 : x 1 ^ 2 = 0 := by linarith
  have h2 : (x 2 - x 3) ^ 2 = 0 := by linarith
  have h3 : (x 0 + x 1 - x 2 - x 3) ^ 2 = 0 := by linarith
  have h0' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have h3' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
  obtain ⟨i, hi⟩ := hx
  have e2 : x 2 = 0 := by linarith
  have e3 : x 3 = 0 := by linarith
  fin_cases i
  · exact hi h0'
  · exact hi h1'
  · exact hi e2
  · exact hi e3

lemma posP (Q : QuadForm4 K) (hQ : InOpenCone (fun i => (principalRays i).castInt) Q) :
    IsPosDef Q := by
  obtain ⟨c, hc, h⟩ := hQ
  intro x hx
  rw [eval_comb principalRays c Q ((eqV _ Q c).1 h) x]
  have hnn : ∀ i, 0 ≤ c i * ((principalRays i).castInt (R := K)).eval x := fun i => by
    apply mul_nonneg (hc i).le
    rw [principalRays, eval_rank1]; positivity
  obtain ⟨j, hj⟩ := hx
  have hp : 0 < c ⟨j.val, by omega⟩ * ((principalRays ⟨j.val, by omega⟩).castInt (R := K)).eval x := by
    apply mul_pos (hc _)
    rw [principalRays, eval_rank1]
    fin_cases j <;> simp [principalVecs] <;> positivity
  exact lt_of_lt_of_le hp (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _))

lemma subdiv_rank1 (a b c : Fin 4) (i : Fin 10) (hi : i ≠ 0) :
    ∃ v, subdivConeRays a b c i = QuadForm4.rank1 v := by
  fin_cases i
  · exact absurd rfl hi
  all_goals exact ⟨_, rfl⟩

lemma posS (a b c : Fin 4) (Q : QuadForm4 K)
    (hQ : InOpenCone (fun i => (subdivConeRays a b c i).castInt) Q) : IsPosDef Q := by
  obtain ⟨y, hy, h⟩ := hQ
  intro x hx
  rw [eval_comb (subdivConeRays a b c) y Q ((eqV _ Q y).1 h) x]
  have hnn : ∀ i, 0 ≤ y i * ((subdivConeRays a b c i).castInt (R := K)).eval x := fun i => by
    apply mul_nonneg (hy i).le
    by_cases hi : i = 0
    · subst hi; exact (e_pos x hx).le
    · obtain ⟨v, hv⟩ := subdiv_rank1 a b c i hi
      rw [hv, eval_rank1]; positivity
  have hp : 0 < y 0 * ((subdivConeRays a b c 0).castInt (R := K)).eval x :=
    mul_pos (hy 0) (e_pos x hx)
  exact lt_of_lt_of_le hp (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _))

def Fd (w : Fin 4 → ℤ) : ℤ :=
  w 0 ^ 2 + w 1 ^ 2 + (w 2 - w 3) ^ 2 + (w 0 + w 1 - w 2 - w 3 + 1) ^ 2

lemma evalDel (w : Fin 4 → ℤ) :
    (centralForm.castInt (R := K)).eval
      (fun i => (w i : K) - (fun i : Fin 4 => match i.val with
        | 2 => (2 : K)⁻¹ | 3 => (2 : K)⁻¹ | _ => 0) i) = ((Fd w : ℤ) : K) := by
  rw [eval_e]
  simp [Fd]
  ring

lemma Fd_ge (u : Fin 4 → ℤ) : 1 ≤ Fd u := by
  unfold Fd
  by_contra hlt
  push Not at hlt
  have s0 := sq_nonneg (u 0)
  have s1 := sq_nonneg (u 1)
  have s2 := sq_nonneg (u 2 - u 3)
  have s3 := sq_nonneg (u 0 + u 1 - u 2 - u 3 + 1)
  have h0 : u 0 ^ 2 = 0 := by linarith
  have h1 : u 1 ^ 2 = 0 := by linarith
  have h2 : (u 2 - u 3) ^ 2 = 0 := by linarith
  have h3 : (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 = 0 := by linarith
  have h0' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have h3' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
  omega

lemma Fd_one (w : Fin 4 → ℤ) : Fd w ≤ 1 ↔ hole1Vertices w := by
  unfold Fd hole1Vertices
  generalize w 0 = p at *
  generalize w 1 = q at *
  generalize w 2 = r at *
  generalize w 3 = s at *
  constructor
  · intro h
    have hp : -1 ≤ p ∧ p ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg q, sq_nonneg (r - s), sq_nonneg (p + q - r - s + 1)]
    have hq : -1 ≤ q ∧ q ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg p, sq_nonneg (r - s), sq_nonneg (p + q - r - s + 1)]
    have hrs : -1 ≤ r - s ∧ r - s ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg (p + q - r - s + 1)]
    have ht : -1 ≤ p + q - r - s + 1 ∧ p + q - r - s + 1 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg (r - s)]
    have hr : -2 ≤ r ∧ r ≤ 3 := by omega
    have hs : -2 ≤ s ∧ s ≤ 3 := by omega
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨hs1, hs2⟩ := hs
    clear hrs ht
    interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;>
      revert h <;> norm_num
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;>
      subst h0 h1 h2 h3 <;> norm_num

lemma delaunay (w : Fin 4 → ℤ) :
    IsDelaunayNearest (centralForm.castInt (R := K))
      (fun i => match i.val with | 2 => (2 : K)⁻¹ | 3 => (2 : K)⁻¹ | _ => 0) w ↔
      hole1Vertices w := by
  unfold IsDelaunayNearest
  simp only [evalDel]
  constructor
  · intro h
    have := h 0
    have h0 : Fd (0 : Fin 4 → ℤ) = 1 := by decide
    rw [h0] at this
    exact (Fd_one w).1 (by exact_mod_cast this)
  · intro hw u
    have h1 := (Fd_one w).2 hw
    have h2 := Fd_ge u
    exact_mod_cast h1.trans h2

end ord2

section gl
variable {K : Type} [CommRing K]

lemma ent (Q : QuadForm4 K) :
    Q.entry 0 0 = Q.a11 ∧ Q.entry 1 1 = Q.a22 ∧ Q.entry 2 2 = Q.a33 ∧ Q.entry 3 3 = Q.a44 ∧
    Q.entry 0 1 = Q.a12 ∧ Q.entry 1 0 = Q.a12 ∧ Q.entry 0 2 = Q.a13 ∧ Q.entry 2 0 = Q.a13 ∧
    Q.entry 0 3 = Q.a14 ∧ Q.entry 3 0 = Q.a14 ∧ Q.entry 1 2 = Q.a23 ∧ Q.entry 2 1 = Q.a23 ∧
    Q.entry 1 3 = Q.a24 ∧ Q.entry 3 1 = Q.a24 ∧ Q.entry 2 3 = Q.a34 ∧ Q.entry 3 2 = Q.a34 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Sm (Q : QuadForm4 K) : Matrix (Fin 4) (Fin 4) K := fun i j => Q.entry i j

def Mk (g : GL4Z) : Matrix (Fin 4) (Fin 4) K := fun i j => ((g.M i j : ℤ) : K)
def Mik (g : GL4Z) : Matrix (Fin 4) (Fin 4) K := fun i j => ((g.Minv i j : ℤ) : K)

set_option maxHeartbeats 2000000 in
lemma Sm_gl (g : GL4Z) (Q : QuadForm4 K) : Sm (gl4Act g Q) = Mk g * Sm Q * (Mk g).transpose := by
  obtain ⟨e00, e11, e22, e33, e01, e10, e02, e20, e03, e30, e12, e21, e13, e31, e23, e32⟩ := ent Q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sm, gl4Act, Matrix.mul_apply, Fin.sum_univ_four, Mk, QuadForm4.entry] <;> ring

lemma Sm_inj {P Q : QuadForm4 K} (h : Sm P = Sm Q) : P = Q := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h22 := congrFun (congrFun h 2) 2
  have h33 := congrFun (congrFun h 3) 3
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h03 := congrFun (congrFun h 0) 3
  have h12 := congrFun (congrFun h 1) 2
  have h13 := congrFun (congrFun h 1) 3
  have h23 := congrFun (congrFun h 2) 3
  cases P; cases Q
  simp only [Sm, QuadForm4.entry] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  subst h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  rfl

def ginv (g : GL4Z) : GL4Z := ⟨g.Minv, g.M, g.inv_mul, g.mul_inv⟩

lemma Mik_Mk (g : GL4Z) : (Mik g : Matrix (Fin 4) (Fin 4) K) * Mk g = 1 := by
  ext i j
  have := g.inv_mul i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Mik, Mk, Matrix.one_apply]
  have h2 := congrArg (fun z : ℤ => (z : K)) this
  push_cast at h2
  rw [h2]
  try (split_ifs <;> simp)

lemma gl_inv (g : GL4Z) (Q : QuadForm4 K) : gl4Act (ginv g) (gl4Act g Q) = Q := by
  apply Sm_inj
  rw [Sm_gl, Sm_gl]
  have h1 : (Mk (ginv g) : Matrix (Fin 4) (Fin 4) K) = Mik g := rfl
  rw [h1]
  calc (Mik g : Matrix (Fin 4) (Fin 4) K) * (Mk g * Sm Q * (Mk g).transpose) * (Mik g).transpose
      = ((Mik g : Matrix (Fin 4) (Fin 4) K) * Mk g) * Sm Q *
          ((Mik g : Matrix (Fin 4) (Fin 4) K) * Mk g).transpose := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Sm Q := by rw [Mik_Mk]; simp

lemma gl_add (g : GL4Z) (P Q : QuadForm4 K) :
    gl4Act g (QuadForm4.add P Q) = QuadForm4.add (gl4Act g P) (gl4Act g Q) := by
  apply Sm_inj
  have : Sm (QuadForm4.add P Q) = Sm P + Sm Q := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : ∀ R S : QuadForm4 K, Sm (QuadForm4.add R S) = Sm R + Sm S := fun R S => by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Sm_gl, h2, h2, Sm_gl, Sm_gl, Matrix.mul_add, Matrix.add_mul]

lemma gl_smul (g : GL4Z) (c : K) (Q : QuadForm4 K) :
    gl4Act g (QuadForm4.smul c Q) = QuadForm4.smul c (gl4Act g Q) := by
  apply Sm_inj
  have h2 : ∀ R : QuadForm4 K, Sm (QuadForm4.smul c R) = c • Sm R := fun R => by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Sm_gl, h2, h2, Sm_gl, Matrix.mul_smul, Matrix.smul_mul]

lemma gl_zero (g : GL4Z) : gl4Act g (QuadForm4.zero : QuadForm4 K) = QuadForm4.zero := by
  apply Sm_inj
  have h2 : Sm (QuadForm4.zero : QuadForm4 K) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Sm_gl, h2]; simp

lemma gl_sum (g : GL4Z) : ∀ {m : ℕ} (c : Fin m → K) (Y : Fin m → QuadForm4 K),
    gl4Act g (sumFin (fun i => QuadForm4.smul (c i) (Y i))) =
      sumFin (fun i => QuadForm4.smul (c i) (gl4Act g (Y i)))
  | 0, _, _ => gl_zero g
  | m + 1, c, Y => by
    show gl4Act g (QuadForm4.add _ _) = QuadForm4.add _ _
    rw [gl_add, gl_smul, gl_sum g (fun i => c i.castSucc) (fun i => Y i.castSucc)]

lemma gl_cast (g : GL4Z) (X : QuadForm4 ℤ) :
    gl4Act g (X.castInt (R := K)) = (gl4Act g X).castInt := by
  apply Sm_inj
  rw [Sm_gl]
  have h2 : ∀ R : QuadForm4 ℤ, Sm (R.castInt (R := K)) = (Sm R).map (Int.castRingHom K) :=
    fun R => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : (Mk g : Matrix (Fin 4) (Fin 4) K) = (Mk g : Matrix (Fin 4) (Fin 4) ℤ).map (Int.castRingHom K) := by
    ext i j; simp [Mk]
  rw [h2, h2, Sm_gl, h3]
  simp only [Matrix.map_mul, Matrix.transpose_map]

lemma sumFin_reindex {m : ℕ} (e : Fin m ≃ Fin m) (c : Fin m → K) (X : Fin m → QuadForm4 K) :
    sumFin (fun i => QuadForm4.smul (c i) (X (e i))) =
      sumFin (fun j => QuadForm4.smul (c (e.symm j)) (X j)) := by
  apply toV_inj
  rw [toV_sumFin, toV_sumFin]
  simp only [toV_smul]
  rw [← Equiv.sum_comp e (fun j => c (e.symm j) • toV (X j))]
  simp

end gl

lemma coneEquiv_of {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : Fin 10 → QuadForm4 ℤ) (g : GL4Z) (e : Fin 10 ≃ Fin 10)
    (h : ∀ i, gl4Act g (A i) = B (e i)) :
    ConeEquiv (fun i => (A i).castInt (R := K)) (fun i => (B i).castInt (R := K)) := by
  refine ⟨g, fun Q => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun j => c (e.symm j), fun j => hc _, ?_⟩
    rw [gl_sum]
    simp only [gl_cast, h]
    exact sumFin_reindex e c (fun j => (B j).castInt)
  · rintro ⟨d, hd, hQ⟩
    refine ⟨fun i => d (e i), fun i => hd _, ?_⟩
    have h1 : ∀ j, (B j).castInt (R := K) = gl4Act g ((A (e.symm j)).castInt) := fun j => by
      rw [gl_cast, h, Equiv.apply_symm_apply]
    have h2 := congrArg (gl4Act (ginv g)) hQ
    rw [gl_inv] at h2
    rw [h2]
    simp only [h1]
    rw [← gl_sum, gl_inv]
    exact sumFin_reindex e.symm d (fun i => (A i).castInt)

set_option maxHeartbeats 4000000 in
def gData : List (List ℕ) := [[2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2],
  [2, 2, 2, 2, 3, 2, 2, 3, 3, 4, 3, 3, 3, 4, 4, 4],
  [2, 3, 2, 3, 3, 3, 2, 3, 3, 2, 3, 2, 3, 4, 4, 3],
  [2, 3, 2, 3, 3, 2, 2, 3, 3, 3, 3, 2, 3, 3, 4, 3],
  [2, 2, 2, 2, 3, 2, 3, 2, 3, 4, 3, 3, 3, 4, 4, 4],
  [2, 2, 2, 2, 3, 2, 3, 3, 3, 4, 3, 4, 3, 4, 4, 3],
  [2, 2, 2, 2, 3, 2, 3, 2, 3, 4, 3, 3, 3, 4, 4, 4],
  [2, 3, 2, 2, 3, 3, 3, 2, 3, 2, 3, 3, 3, 4, 4, 4],
  [2, 3, 3, 2, 3, 3, 3, 2, 3, 2, 2, 3, 3, 4, 3, 4],
  [2, 2, 2, 2, 3, 2, 2, 3, 3, 4, 3, 3, 3, 4, 4, 4],
  [2, 2, 2, 2, 3, 2, 2, 2, 3, 4, 3, 4, 3, 4, 4, 3],
  [2, 2, 2, 2, 3, 2, 2, 2, 3, 4, 4, 3, 3, 4, 3, 4],
  [2, 3, 3, 2, 3, 2, 3, 2, 3, 3, 2, 3, 3, 3, 3, 4],
  [2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 4, 4, 4],
  [2, 2, 2, 2, 3, 2, 2, 2, 3, 4, 3, 4, 3, 4, 4, 3],
  [2, 3, 2, 2, 3, 2, 2, 2, 3, 3, 3, 4, 3, 3, 4, 3],
  [2, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 2, 4, 2, 3, 3],
  [2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 4, 3, 4, 3],
  [2, 2, 2, 2, 2, 3, 2, 3, 4, 3, 3, 3, 3, 4, 4, 3],
  [2, 3, 2, 2, 2, 3, 2, 3, 3, 3, 4, 3, 4, 2, 3, 3],
  [2, 3, 2, 2, 3, 3, 3, 2, 3, 2, 3, 3, 4, 3, 3, 4],
  [2, 2, 2, 2, 2, 3, 2, 2, 4, 3, 3, 4, 4, 3, 4, 3],
  [2, 2, 2, 2, 2, 3, 2, 3, 4, 3, 3, 3, 4, 3, 4, 4],
  [2, 2, 2, 2, 2, 3, 2, 2, 4, 3, 4, 3, 3, 4, 4, 4],
  [2, 2, 2, 2, 2, 3, 3, 2, 4, 3, 3, 3, 3, 4, 3, 4],
  [2, 2, 2, 2, 2, 3, 3, 2, 4, 3, 3, 3, 4, 3, 4, 4],
  [2, 2, 2, 2, 2, 3, 3, 3, 4, 3, 3, 4, 4, 3, 4, 3],
  [2, 3, 2, 2, 3, 3, 3, 2, 3, 4, 4, 4, 4, 3, 3, 4],
  [2, 3, 2, 2, 2, 3, 3, 2, 3, 3, 3, 4, 4, 2, 3, 3],
  [2, 2, 2, 2, 2, 3, 2, 2, 4, 3, 3, 4, 3, 4, 4, 4],
  [2, 3, 2, 2, 3, 3, 2, 3, 3, 4, 4, 4, 4, 3, 4, 3],
  [2, 3, 2, 3, 2, 3, 2, 2, 3, 3, 4, 3, 4, 2, 3, 3],
  [2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3, 4],
  [2, 2, 2, 2, 3, 2, 3, 3, 3, 4, 4, 3, 4, 3, 3, 3],
  [2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 3, 3, 4, 3, 4, 3],
  [2, 3, 2, 2, 2, 4, 3, 3, 3, 2, 3, 3, 4, 3, 4, 3],
  [2, 2, 2, 2, 3, 2, 3, 3, 3, 4, 3, 4, 4, 3, 3, 3],
  [2, 3, 2, 3, 2, 2, 2, 2, 4, 3, 4, 4, 3, 4, 4, 3],
  [2, 3, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 3, 4, 3],
  [2, 2, 2, 2, 2, 3, 2, 2, 3, 4, 4, 4, 4, 3, 4, 3],
  [2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 3, 3, 4, 3, 3, 4],
  [2, 3, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 3, 3, 4],
  [2, 3, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 3, 3, 4],
  [2, 2, 2, 2, 3, 2, 2, 2, 3, 4, 4, 3, 4, 3, 4, 4],
  [2, 3, 2, 2, 2, 4, 3, 3, 3, 2, 3, 3, 4, 3, 3, 4],
  [2, 2, 2, 2, 2, 3, 2, 2, 3, 4, 4, 4, 4, 3, 3, 4],
  [2, 2, 2, 2, 3, 2, 2, 2, 3, 4, 3, 4, 4, 3, 4, 4],
  [2, 2, 2, 2, 2, 3, 2, 2, 3, 4, 4, 4, 4, 3, 3, 4],
  [2, 3, 2, 3, 2, 4, 3, 3, 3, 2, 3, 2, 4, 3, 3, 3],
  [2, 2, 2, 2, 3, 2, 2, 3, 3, 4, 3, 3, 4, 3, 4, 3],
  [2, 2, 2, 2, 2, 3, 2, 3, 3, 4, 4, 3, 4, 3, 3, 3],
  [2, 2, 2, 2, 2, 3, 2, 3, 3, 4, 4, 3, 4, 3, 3, 3],
  [2, 2, 2, 2, 3, 2, 3, 2, 3, 4, 3, 3, 4, 3, 3, 4],
  [2, 3, 2, 2, 2, 2, 2, 2, 4, 3, 3, 4, 4, 3, 4, 3],
  [2, 3, 2, 2, 2, 2, 2, 2, 4, 3, 4, 3, 3, 4, 4, 4],
  [2, 2, 2, 2, 2, 3, 2, 3, 3, 4, 4, 3, 4, 3, 4, 4],
  [2, 2, 2, 2, 2, 3, 3, 2, 3, 4, 3, 4, 4, 3, 3, 3],
  [2, 3, 2, 2, 2, 2, 2, 2, 4, 3, 3, 4, 3, 4, 4, 4],
  [2, 3, 2, 3, 2, 2, 2, 2, 3, 4, 4, 3, 4, 3, 3, 3],
  [2, 2, 2, 2, 3, 2, 2, 3, 3, 4, 4, 4, 4, 3, 4, 3],
  [2, 2, 2, 2, 2, 3, 3, 2, 3, 4, 3, 4, 4, 3, 3, 3],
  [2, 2, 2, 2, 2, 3, 3, 2, 3, 4, 3, 4, 4, 3, 4, 4],
  [2, 2, 2, 2, 3, 2, 3, 2, 3, 4, 4, 4, 4, 3, 3, 4],
  [2, 3, 2, 2, 2, 4, 3, 3, 4, 3, 3, 4, 4, 3, 4, 3]]

set_option maxHeartbeats 4000000 in
def giData : List (List ℕ) := [[2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2],
  [2, 3, 3, 2, 3, 3, 4, 3, 3, 2, 2, 3, 3, 4, 3, 4],
  [2, 4, 3, 3, 3, 4, 3, 4, 3, 2, 3, 3, 3, 2, 2, 2],
  [2, 3, 3, 2, 3, 2, 3, 2, 3, 3, 3, 4, 3, 3, 2, 3],
  [2, 3, 3, 2, 3, 3, 4, 3, 3, 4, 3, 4, 3, 2, 2, 3],
  [2, 2, 2, 2, 3, 2, 3, 3, 3, 4, 3, 4, 3, 4, 4, 3],
  [2, 3, 3, 2, 3, 3, 4, 3, 3, 4, 3, 4, 3, 2, 2, 3],
  [2, 3, 2, 2, 3, 3, 2, 3, 3, 4, 4, 4, 3, 2, 3, 3],
  [2, 4, 3, 3, 3, 4, 3, 4, 3, 2, 2, 2, 3, 2, 3, 3],
  [2, 3, 3, 2, 3, 3, 4, 3, 3, 2, 2, 3, 3, 4, 3, 4],
  [2, 4, 3, 3, 3, 4, 4, 4, 3, 2, 2, 3, 3, 2, 3, 2],
  [2, 4, 3, 3, 3, 4, 4, 4, 3, 2, 3, 2, 3, 2, 2, 3],
  [2, 3, 3, 2, 3, 2, 3, 2, 3, 3, 2, 3, 3, 3, 3, 4],
  [2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 4, 4, 4],
  [2, 4, 3, 3, 3, 4, 4, 4, 3, 2, 2, 3, 3, 2, 3, 2],
  [2, 3, 2, 2, 3, 2, 2, 2, 3, 3, 3, 4, 3, 3, 4, 3],
  [3, 2, 3, 3, 3, 2, 3, 2, 2, 4, 3, 3, 3, 3, 2, 3],
  [3, 4, 3, 4, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2],
  [3, 3, 4, 3, 3, 4, 4, 4, 3, 2, 2, 3, 2, 3, 2, 2],
  [3, 2, 2, 3, 3, 2, 2, 2, 3, 3, 4, 3, 2, 4, 3, 3],
  [3, 4, 3, 4, 3, 3, 2, 3, 2, 3, 3, 2, 3, 2, 3, 3],
  [3, 4, 4, 4, 2, 4, 3, 3, 3, 2, 2, 3, 3, 2, 3, 2],
  [3, 3, 4, 3, 2, 3, 3, 2, 3, 2, 2, 3, 3, 4, 3, 4],
  [2, 3, 3, 2, 2, 4, 3, 3, 4, 3, 4, 4, 3, 2, 2, 3],
  [3, 3, 4, 3, 3, 4, 4, 4, 2, 3, 2, 2, 3, 2, 2, 3],
  [3, 3, 4, 3, 2, 3, 3, 2, 3, 4, 3, 4, 3, 2, 2, 3],
  [3, 2, 3, 3, 2, 2, 2, 2, 3, 4, 3, 4, 3, 4, 4, 3],
  [3, 4, 3, 4, 4, 4, 4, 4, 2, 3, 3, 2, 3, 2, 3, 3],
  [3, 2, 2, 3, 3, 2, 2, 2, 2, 4, 3, 3, 3, 3, 4, 3],
  [2, 3, 3, 2, 2, 4, 3, 3, 3, 2, 2, 3, 4, 3, 4, 4],
  [3, 4, 3, 4, 4, 4, 4, 4, 3, 2, 3, 3, 2, 3, 3, 2],
  [2, 3, 2, 3, 2, 3, 2, 2, 3, 3, 4, 3, 4, 2, 3, 3],
  [3, 2, 3, 3, 3, 3, 4, 3, 2, 3, 2, 2, 3, 4, 3, 4],
  [3, 3, 3, 4, 3, 2, 3, 3, 3, 4, 4, 3, 2, 3, 2, 2],
  [3, 2, 3, 3, 3, 3, 4, 3, 3, 4, 3, 4, 2, 3, 2, 2],
  [3, 2, 2, 3, 3, 3, 2, 3, 3, 4, 4, 4, 2, 3, 3, 2],
  [3, 3, 3, 4, 3, 2, 3, 3, 2, 3, 2, 2, 3, 4, 4, 3],
  [2, 2, 2, 2, 3, 2, 2, 3, 3, 4, 4, 4, 4, 3, 4, 3],
  [3, 2, 2, 3, 4, 2, 3, 3, 3, 4, 4, 4, 2, 3, 3, 2],
  [2, 3, 2, 3, 2, 4, 3, 3, 4, 3, 4, 4, 3, 2, 3, 2],
  [3, 2, 3, 3, 3, 3, 4, 3, 2, 3, 2, 2, 3, 4, 3, 4],
  [3, 2, 2, 3, 4, 2, 3, 3, 2, 3, 3, 2, 3, 4, 4, 4],
  [3, 2, 2, 3, 4, 2, 3, 3, 2, 3, 3, 2, 3, 4, 4, 4],
  [2, 4, 3, 3, 2, 3, 3, 2, 4, 3, 4, 4, 3, 2, 2, 3],
  [3, 2, 2, 3, 3, 3, 2, 3, 2, 3, 3, 2, 3, 4, 4, 4],
  [2, 3, 2, 3, 2, 4, 3, 3, 3, 2, 3, 2, 4, 3, 4, 4],
  [2, 4, 3, 3, 2, 3, 3, 2, 3, 2, 2, 3, 4, 3, 4, 4],
  [2, 3, 2, 3, 2, 4, 3, 3, 3, 2, 3, 2, 4, 3, 4, 4],
  [3, 3, 3, 4, 3, 4, 3, 4, 2, 3, 3, 2, 3, 2, 2, 2],
  [3, 4, 4, 4, 3, 3, 4, 3, 3, 2, 2, 3, 2, 3, 2, 2],
  [3, 3, 3, 4, 3, 4, 4, 4, 3, 2, 3, 2, 2, 3, 2, 2],
  [3, 3, 3, 4, 3, 4, 4, 4, 3, 2, 3, 2, 2, 3, 2, 2],
  [3, 4, 4, 4, 3, 3, 4, 3, 2, 3, 2, 2, 3, 2, 2, 3],
  [4, 3, 4, 4, 4, 2, 3, 3, 2, 3, 2, 3, 2, 3, 3, 2],
  [3, 2, 3, 2, 4, 2, 3, 3, 3, 4, 4, 4, 2, 3, 2, 3],
  [2, 2, 2, 2, 2, 3, 3, 2, 4, 3, 4, 4, 3, 4, 3, 4],
  [3, 3, 3, 4, 3, 4, 4, 4, 2, 3, 2, 2, 3, 2, 3, 2],
  [3, 2, 3, 2, 4, 2, 3, 3, 2, 3, 2, 3, 3, 4, 4, 4],
  [3, 3, 3, 4, 4, 3, 4, 4, 2, 3, 3, 2, 3, 2, 2, 2],
  [2, 3, 2, 3, 2, 2, 2, 2, 4, 3, 4, 4, 3, 4, 4, 3],
  [3, 3, 3, 4, 3, 4, 4, 4, 2, 3, 2, 2, 3, 2, 3, 2],
  [2, 2, 2, 2, 2, 3, 3, 2, 3, 4, 3, 4, 4, 3, 4, 4],
  [2, 3, 2, 3, 2, 2, 2, 2, 3, 4, 4, 3, 4, 3, 4, 4],
  [4, 3, 4, 4, 4, 4, 4, 4, 2, 3, 2, 3, 2, 3, 3, 2]]

set_option maxHeartbeats 4000000 in
def piData : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [0, 3, 1, 2, 8, 7, 9, 6, 5, 4],
  [0, 2, 3, 1, 8, 9, 7, 6, 4, 5],
  [0, 1, 3, 2, 8, 7, 9, 6, 4, 5],
  [0, 3, 1, 2, 6, 5, 4, 8, 7, 9],
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 9],
  [0, 3, 1, 2, 6, 5, 4, 7, 8, 9],
  [0, 2, 1, 3, 6, 4, 5, 7, 8, 9],
  [0, 2, 3, 1, 6, 4, 5, 8, 9, 7],
  [0, 3, 1, 2, 7, 8, 9, 6, 5, 4],
  [0, 3, 2, 1, 9, 8, 7, 6, 5, 4],
  [0, 3, 2, 1, 6, 5, 4, 9, 8, 7],
  [0, 1, 3, 2, 6, 4, 5, 8, 7, 9],
  [0, 2, 1, 3, 7, 8, 9, 6, 4, 5],
  [0, 3, 2, 1, 9, 8, 7, 6, 5, 4],
  [0, 1, 2, 3, 9, 8, 7, 6, 5, 4],
  [0, 6, 4, 5, 8, 7, 9, 3, 2, 1],
  [0, 7, 8, 9, 1, 3, 2, 6, 4, 5],
  [0, 9, 8, 7, 2, 1, 3, 6, 5, 4],
  [0, 6, 5, 4, 2, 3, 1, 9, 8, 7],
  [0, 7, 8, 9, 6, 4, 5, 1, 3, 2],
  [0, 3, 2, 1, 9, 8, 7, 6, 5, 4],
  [0, 3, 1, 2, 7, 8, 9, 6, 5, 4],
  [0, 9, 7, 8, 6, 5, 4, 3, 2, 1],
  [0, 9, 8, 7, 6, 5, 4, 2, 1, 3],
  [0, 3, 1, 2, 6, 5, 4, 7, 8, 9],
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 9],
  [0, 7, 8, 9, 3, 2, 1, 4, 5, 6],
  [0, 6, 5, 4, 9, 8, 7, 2, 3, 1],
  [0, 9, 7, 8, 3, 2, 1, 6, 5, 4],
  [0, 7, 8, 9, 4, 5, 6, 3, 2, 1],
  [0, 6, 4, 5, 1, 2, 3, 9, 7, 8],
  [0, 6, 4, 5, 8, 7, 9, 1, 2, 3],
  [0, 7, 9, 8, 2, 1, 3, 4, 5, 6],
  [0, 6, 4, 5, 1, 2, 3, 7, 8, 9],
  [0, 6, 5, 4, 1, 3, 2, 7, 8, 9],
  [0, 7, 9, 8, 4, 5, 6, 2, 1, 3],
  [0, 9, 8, 7, 5, 4, 6, 3, 2, 1],
  [0, 6, 5, 4, 9, 7, 8, 3, 2, 1],
  [0, 6, 4, 5, 9, 8, 7, 3, 2, 1],
  [0, 6, 4, 5, 7, 8, 9, 1, 2, 3],
  [0, 6, 5, 4, 3, 2, 1, 9, 7, 8],
  [0, 6, 5, 4, 3, 2, 1, 9, 7, 8],
  [0, 7, 9, 8, 6, 5, 4, 3, 1, 2],
  [0, 6, 5, 4, 7, 8, 9, 1, 3, 2],
  [0, 6, 4, 5, 3, 2, 1, 9, 8, 7],
  [0, 7, 9, 8, 3, 1, 2, 6, 5, 4],
  [0, 6, 4, 5, 3, 2, 1, 9, 7, 8],
  [0, 6, 5, 4, 8, 9, 7, 3, 1, 2],
  [0, 7, 9, 8, 1, 2, 3, 6, 5, 4],
  [0, 6, 4, 5, 2, 1, 3, 9, 8, 7],
  [0, 6, 4, 5, 2, 1, 3, 9, 8, 7],
  [0, 7, 9, 8, 6, 5, 4, 1, 2, 3],
  [0, 3, 1, 2, 9, 7, 8, 6, 4, 5],
  [0, 9, 8, 7, 6, 4, 5, 3, 2, 1],
  [0, 6, 4, 5, 7, 8, 9, 3, 1, 2],
  [0, 6, 4, 5, 9, 8, 7, 2, 1, 3],
  [0, 9, 8, 7, 3, 2, 1, 6, 4, 5],
  [0, 6, 5, 4, 1, 2, 3, 9, 7, 8],
  [0, 7, 9, 8, 4, 5, 6, 3, 2, 1],
  [0, 6, 4, 5, 9, 8, 7, 2, 1, 3],
  [0, 6, 4, 5, 3, 1, 2, 7, 8, 9],
  [0, 7, 9, 8, 3, 2, 1, 4, 5, 6],
  [0, 3, 1, 2, 4, 5, 6, 7, 8, 9]]

set_option maxHeartbeats 4000000 in
def pinvData : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [0, 2, 3, 1, 9, 8, 7, 5, 4, 6],
  [0, 3, 1, 2, 8, 9, 7, 6, 4, 5],
  [0, 1, 3, 2, 8, 9, 7, 5, 4, 6],
  [0, 2, 3, 1, 6, 5, 4, 8, 7, 9],
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 9],
  [0, 2, 3, 1, 6, 5, 4, 7, 8, 9],
  [0, 2, 1, 3, 5, 6, 4, 7, 8, 9],
  [0, 3, 1, 2, 5, 6, 4, 9, 7, 8],
  [0, 2, 3, 1, 9, 8, 7, 4, 5, 6],
  [0, 3, 2, 1, 9, 8, 7, 6, 5, 4],
  [0, 3, 2, 1, 6, 5, 4, 9, 8, 7],
  [0, 1, 3, 2, 5, 6, 4, 8, 7, 9],
  [0, 2, 1, 3, 8, 9, 7, 4, 5, 6],
  [0, 3, 2, 1, 9, 8, 7, 6, 5, 4],
  [0, 1, 2, 3, 9, 8, 7, 6, 5, 4],
  [0, 9, 8, 7, 2, 3, 1, 5, 4, 6],
  [0, 4, 6, 5, 8, 9, 7, 1, 2, 3],
  [0, 5, 4, 6, 9, 8, 7, 3, 2, 1],
  [0, 6, 4, 5, 3, 2, 1, 9, 8, 7],
  [0, 7, 9, 8, 5, 6, 4, 1, 2, 3],
  [0, 3, 2, 1, 9, 8, 7, 6, 5, 4],
  [0, 2, 3, 1, 9, 8, 7, 4, 5, 6],
  [0, 9, 8, 7, 6, 5, 4, 2, 3, 1],
  [0, 8, 7, 9, 6, 5, 4, 3, 2, 1],
  [0, 2, 3, 1, 6, 5, 4, 7, 8, 9],
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 9],
  [0, 6, 5, 4, 7, 8, 9, 1, 2, 3],
  [0, 9, 7, 8, 3, 2, 1, 6, 5, 4],
  [0, 6, 5, 4, 9, 8, 7, 2, 3, 1],
  [0, 9, 8, 7, 4, 5, 6, 1, 2, 3],
  [0, 4, 5, 6, 2, 3, 1, 8, 9, 7],
  [0, 7, 8, 9, 2, 3, 1, 5, 4, 6],
  [0, 5, 4, 6, 7, 8, 9, 1, 3, 2],
  [0, 4, 5, 6, 2, 3, 1, 7, 8, 9],
  [0, 4, 6, 5, 3, 2, 1, 7, 8, 9],
  [0, 8, 7, 9, 4, 5, 6, 1, 3, 2],
  [0, 9, 8, 7, 5, 4, 6, 3, 2, 1],
  [0, 9, 8, 7, 3, 2, 1, 5, 6, 4],
  [0, 9, 8, 7, 2, 3, 1, 6, 5, 4],
  [0, 7, 8, 9, 2, 3, 1, 4, 5, 6],
  [0, 6, 5, 4, 3, 2, 1, 8, 9, 7],
  [0, 6, 5, 4, 3, 2, 1, 8, 9, 7],
  [0, 8, 9, 7, 6, 5, 4, 1, 3, 2],
  [0, 7, 9, 8, 3, 2, 1, 4, 5, 6],
  [0, 6, 5, 4, 2, 3, 1, 9, 8, 7],
  [0, 5, 6, 4, 9, 8, 7, 1, 3, 2],
  [0, 6, 5, 4, 2, 3, 1, 8, 9, 7],
  [0, 8, 9, 7, 3, 2, 1, 6, 4, 5],
  [0, 4, 5, 6, 9, 8, 7, 1, 3, 2],
  [0, 5, 4, 6, 2, 3, 1, 9, 8, 7],
  [0, 5, 4, 6, 2, 3, 1, 9, 8, 7],
  [0, 7, 8, 9, 6, 5, 4, 1, 3, 2],
  [0, 2, 3, 1, 8, 9, 7, 5, 6, 4],
  [0, 9, 8, 7, 5, 6, 4, 3, 2, 1],
  [0, 8, 9, 7, 2, 3, 1, 4, 5, 6],
  [0, 8, 7, 9, 2, 3, 1, 6, 5, 4],
  [0, 6, 5, 4, 8, 9, 7, 3, 2, 1],
  [0, 4, 5, 6, 3, 2, 1, 8, 9, 7],
  [0, 9, 8, 7, 4, 5, 6, 1, 3, 2],
  [0, 8, 7, 9, 2, 3, 1, 6, 5, 4],
  [0, 5, 6, 4, 2, 3, 1, 7, 8, 9],
  [0, 6, 5, 4, 7, 8, 9, 1, 3, 2],
  [0, 2, 3, 1, 4, 5, 6, 7, 8, 9]]

set_option maxHeartbeats 4000000 in
def kindData : List ℕ := [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]


def idx3 (a b c : Fin 4) : ℕ := 16 * a.val + 4 * b.val + c.val
def gM (a b c : Fin 4) (i j : Fin 4) : ℤ :=
  ((gData.getD (idx3 a b c) []).getD (4 * i.val + j.val) 0 : ℤ) - 3
def giM (a b c : Fin 4) (i j : Fin 4) : ℤ :=
  ((giData.getD (idx3 a b c) []).getD (4 * i.val + j.val) 0 : ℤ) - 3

lemma gmul : ∀ a b c : Fin 4, ∀ i j : Fin 4,
    gM a b c i 0 * giM a b c 0 j + gM a b c i 1 * giM a b c 1 j + gM a b c i 2 * giM a b c 2 j +
      gM a b c i 3 * giM a b c 3 j = if i = j then 1 else 0 := by decide
lemma gimul : ∀ a b c : Fin 4, ∀ i j : Fin 4,
    giM a b c i 0 * gM a b c 0 j + giM a b c i 1 * gM a b c 1 j + giM a b c i 2 * gM a b c 2 j +
      giM a b c i 3 * gM a b c 3 j = if i = j then 1 else 0 := by decide

def gG (a b c : Fin 4) : GL4Z := ⟨gM a b c, giM a b c, gmul a b c, gimul a b c⟩

def piF (a b c : Fin 4) (i : Fin 10) : Fin 10 :=
  ⟨(piData.getD (idx3 a b c) []).getD i.val 0 % 10, Nat.mod_lt _ (by decide)⟩
def pinvF (a b c : Fin 4) (i : Fin 10) : Fin 10 :=
  ⟨(pinvData.getD (idx3 a b c) []).getD i.val 0 % 10, Nat.mod_lt _ (by decide)⟩
def kindF (a b c : Fin 4) : Fin 4 := ⟨kindData.getD (idx3 a b c) 0 % 4, Nat.mod_lt _ (by decide)⟩

lemma pi_inv1 : ∀ a b c : Fin 4, ∀ i : Fin 10, pinvF a b c (piF a b c i) = i := by decide
lemma pi_inv2 : ∀ a b c : Fin 4, ∀ i : Fin 10, piF a b c (pinvF a b c i) = i := by decide

def piE (a b c : Fin 4) : Fin 10 ≃ Fin 10 :=
  ⟨piF a b c, pinvF a b c, pi_inv1 a b c, pi_inv2 a b c⟩

instance qdec : DecidableEq (QuadForm4 ℤ) := fun P Q =>
  decidable_of_iff (toV P = toV Q) ⟨toV_inj, fun h => h ▸ rfl⟩

set_option maxHeartbeats 4000000 in
lemma maps0 : ∀ b c : Fin 4, ∀ i : Fin 10,
    gl4Act (gG 0 b c) (subdivConeRays 0 b c i) = subdivConeRays 0 0 (kindF 0 b c) (piF 0 b c i) := by
  decide
set_option maxHeartbeats 4000000 in
lemma maps1 : ∀ b c : Fin 4, ∀ i : Fin 10,
    gl4Act (gG 1 b c) (subdivConeRays 1 b c i) = subdivConeRays 0 0 (kindF 1 b c) (piF 1 b c i) := by
  decide
set_option maxHeartbeats 4000000 in
lemma maps2 : ∀ b c : Fin 4, ∀ i : Fin 10,
    gl4Act (gG 2 b c) (subdivConeRays 2 b c i) = subdivConeRays 0 0 (kindF 2 b c) (piF 2 b c i) := by
  decide
set_option maxHeartbeats 4000000 in
lemma maps3 : ∀ b c : Fin 4, ∀ i : Fin 10,
    gl4Act (gG 3 b c) (subdivConeRays 3 b c i) = subdivConeRays 0 0 (kindF 3 b c) (piF 3 b c i) := by
  decide

lemma maps (a b c : Fin 4) (i : Fin 10) :
    gl4Act (gG a b c) (subdivConeRays a b c i) = subdivConeRays 0 0 (kindF a b c) (piF a b c i) := by
  fin_cases a
  · exact maps0 b c i
  · exact maps1 b c i
  · exact maps2 b c i
  · exact maps3 b c i

lemma equivTab {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c : Fin 4) :
    ConeEquiv (fun i => (subdivConeRays a b c i).castInt (R := K))
      (fun i => (subdivConeRays 0 0 (kindF a b c) i).castInt (R := K)) :=
  coneEquiv_of _ _ (gG a b c) (piE a b c) (maps a b c)

lemma kind01 : ∀ a b c : Fin 4, kindF a b c = 0 ∨ kindF a b c = 1 := by decide

lemma cop_of_kind (a b c : Fin 4) (h : kindF a b c = 1) : IsCoplanarDrop a b c := by
  revert h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intro h <;>
  first
    | exact absurd h (by decide)
    | exact ⟨-2, 2, 2, by decide, by decide⟩
    | exact ⟨-2, -2, 2, by decide, by decide⟩
    | exact ⟨-2, 2, -2, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
lemma notcop_of_kind (a b c : Fin 4) (h : kindF a b c = 0) : ¬ IsCoplanarDrop a b c := by
  revert h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intro h <;>
  first
    | exact absurd h (by decide)
    | (rintro ⟨u, v, w, hne, hrel⟩
       have h0 := hrel 0
       have h1 := hrel 1
       have h2 := hrel 2
       have h3 := hrel 3
       simp [secondPerfectVecs, triad1, triad2, triad3] at h0 h1 h2 h3
       omega)


section p4
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma gl_toV (g : GL4Z) (A : Fin 10 → QuadForm4 ℤ) (Q : QuadForm4 K) (c : Fin 10 → K)
    (h : ∀ t, toV Q t = ∑ i, c i * ((toV (A i) t : ℤ) : K)) :
    ∀ t, toV (gl4Act g Q) t = ∑ i, c i * toV (gl4Act g ((A i).castInt)) t := by
  have hQ := (eqV A Q c).2 h
  intro t
  rw [hQ, gl_sum, toV_sumFin]
  simp [Finset.sum_apply, toV_smul]

lemma ray_in (A : Fin 10 → QuadForm4 ℤ) (i : Fin 10) :
    InCone (fun k => (A k).castInt (R := K)) ((A i).castInt) := by
  refine ⟨fun k => if k = i then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, ?_⟩
  refine (eqV A _ _).2 fun t => ?_
  simp [toV_castInt]

lemma ext_ray (A B : Fin 10 → QuadForm4 ℤ)
    (hB : ∀ y : Fin 10 → K, (∀ t, ∑ i, y i * ((toV (B i) t : ℤ) : K) = 0) → y = 0)
    (g : GL4Z)
    (hg : ∀ Q : QuadForm4 K, InCone (fun i => (A i).castInt) Q ↔
      InCone (fun i => (B i).castInt) (gl4Act g Q)) (j : Fin 10) :
    ∃ i : Fin 10, ∃ β : K, 0 < β ∧
      ∀ t, toV (gl4Act g ((A i).castInt (R := K))) t = β * ((toV (B j) t : ℤ) : K) := by
  have hAi : ∀ i, ∃ β : Fin 10 → K, (∀ k, 0 ≤ β k) ∧
      ∀ t, toV (gl4Act g ((A i).castInt (R := K))) t = ∑ k, β k * ((toV (B k) t : ℤ) : K) := by
    intro i
    obtain ⟨β, hβ, h⟩ := (hg _).1 (ray_in A i)
    exact ⟨β, hβ, (eqV B _ β).1 h⟩
  choose β hβ0 hβ using hAi
  have hgQ : gl4Act g (gl4Act (ginv g) ((B j).castInt (R := K))) = (B j).castInt :=
    gl_inv (ginv g) _
  have hQin : InCone (fun i => (A i).castInt (R := K)) (gl4Act (ginv g) ((B j).castInt)) := by
    rw [hg, hgQ]; exact ray_in B j
  obtain ⟨c, hc, hQ⟩ := hQin
  have hQ' := (eqV A _ c).1 hQ
  have h1 := gl_toV g A _ c hQ'
  rw [hgQ] at h1
  have key : (fun k => ∑ i, c i * β i k - if k = j then 1 else 0) = 0 := by
    apply hB
    intro t
    have := h1 t
    simp only [hβ, Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    rw [toV_castInt] at this
    rw [this]
    simp only [mul_assoc, sub_self]
  have hk : ∀ k, ∑ i, c i * β i k = if k = j then 1 else 0 := fun k => by
    have := congrFun key k
    simp only [Pi.zero_apply] at this
    linarith
  have hj := hk j
  rw [if_pos rfl] at hj
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hj]; exact one_ne_zero)
  have hci : 0 < c i := lt_of_le_of_ne (hc i) (fun h => hi (by rw [← h, zero_mul]))
  have hbi : 0 < β i j := lt_of_le_of_ne (hβ0 i j) (fun h => hi (by rw [← h, mul_zero]))
  refine ⟨i, β i j, hbi, fun t => ?_⟩
  rw [hβ i t, Finset.sum_eq_single j]
  · intro k _ hkj
    have h2 := hk k
    rw [if_neg hkj] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => mul_nonneg (hc i') (hβ0 i' k))).1
      h2 i (Finset.mem_univ _)
    have : β i k = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hci.ne'
      · exact h
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma Sm_rank1 (v : Fin 4 → ℤ) (p q : Fin 4) :
    Sm ((QuadForm4.rank1 v).castInt (R := K)) p q = (v p : K) * (v q : K) := by
  fin_cases p <;> fin_cases q <;>
    simp [Sm, QuadForm4.entry, QuadForm4.castInt, QuadForm4.rank1] <;> ring

set_option maxHeartbeats 1000000 in
lemma rank1_minor (g : GL4Z) (v : Fin 4 → ℤ) :
    toV (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 2 *
      toV (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 3 =
      toV (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 9 ^ 2 := by
  have h := Sm_gl g ((QuadForm4.rank1 v).castInt (R := K))
  have e22 := congrFun (congrFun h 2) 2
  have e33 := congrFun (congrFun h 3) 3
  have e23 := congrFun (congrFun h 2) 3
  have t2 : toV (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 2 =
    Sm (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 2 2 := rfl
  have t3 : toV (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 3 =
    Sm (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 3 3 := rfl
  have t9 : toV (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 9 =
    Sm (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) 2 3 := rfl
  rw [t2, t3, t9, e22, e33, e23]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Sm_rank1]
  ring

lemma indepK (a b c : Fin 4) (y : Fin 10 → K)
    (h : ∀ t, ∑ i, y i * ((toV (subdivConeRays a b c i) t : ℤ) : K) = 0) : y = 0 :=
  indep a b c y h

lemma notP (k : Fin 4) :
    ¬ ConeEquiv (fun i => (principalRays i).castInt (R := K))
      (fun i => (subdivConeRays 0 0 k i).castInt (R := K)) := by
  rintro ⟨g, hg⟩
  obtain ⟨i, β, hβ, h⟩ := ext_ray principalRays (subdivConeRays 0 0 k) (indepK 0 0 k) g hg 0
  have m := rank1_minor (K := K) g (principalVecs i)
  have h2 := h 2
  have h3 := h 3
  have h9 := h 9
  have q : principalRays i = QuadForm4.rank1 (principalVecs i) := rfl
  rw [q] at h2 h3 h9
  rw [h2, h3, h9] at m
  have c2 : ((toV (subdivConeRays 0 0 k 0) 2 : ℤ) : K) = 2 := by
    show ((2 : ℤ) : K) = 2; norm_num
  have c3 : ((toV (subdivConeRays 0 0 k 0) 3 : ℤ) : K) = 2 := by
    show ((2 : ℤ) : K) = 2; norm_num
  have c9 : ((toV (subdivConeRays 0 0 k 0) 9 : ℤ) : K) = 0 := by
    show ((0 : ℤ) : K) = 0; norm_num
  rw [c2, c3, c9] at m
  nlinarith

end p4


def vS (a b c : Fin 4) (i : Fin 10) : Fin 4 → ℤ :=
  match i.val with
  | 0 => fun _ => 0
  | 1 => secondPerfectVecs (triad1 (skip4 a ⟨0, by decide⟩))
  | 2 => secondPerfectVecs (triad1 (skip4 a ⟨1, by decide⟩))
  | 3 => secondPerfectVecs (triad1 (skip4 a ⟨2, by decide⟩))
  | 4 => secondPerfectVecs (triad2 (skip4 b ⟨0, by decide⟩))
  | 5 => secondPerfectVecs (triad2 (skip4 b ⟨1, by decide⟩))
  | 6 => secondPerfectVecs (triad2 (skip4 b ⟨2, by decide⟩))
  | 7 => secondPerfectVecs (triad3 (skip4 c ⟨0, by decide⟩))
  | 8 => secondPerfectVecs (triad3 (skip4 c ⟨1, by decide⟩))
  | _ => secondPerfectVecs (triad3 (skip4 c ⟨2, by decide⟩))

lemma subdiv_vS (a b c : Fin 4) (i : Fin 10) (hi : i ≠ 0) :
    subdivConeRays a b c i = QuadForm4.rank1 (vS a b c i) := by
  fin_cases i
  · exact absurd rfl hi
  all_goals rfl

def minorZ (u v w : Fin 4 → ℤ) (r1 r2 r3 : Fin 4) : ℤ :=
  u r1 * (v r2 * w r3 - v r3 * w r2) - u r2 * (v r1 * w r3 - v r3 * w r1) +
    u r3 * (v r1 * w r2 - v r2 * w r1)

def Zt (u v w : Fin 4 → ℤ) : Prop :=
  minorZ u v w 0 1 2 = 0 ∧ minorZ u v w 0 1 3 = 0 ∧ minorZ u v w 0 2 3 = 0 ∧
    minorZ u v w 1 2 3 = 0

instance (u v w : Fin 4 → ℤ) : Decidable (Zt u v w) := by unfold Zt; infer_instance

lemma minor_of {K : Type} [Field K] [CharZero K] (u v w : Fin 4 → ℤ) (α γ : K)
    (h : ∀ q, (u q : K) = α * v q + γ * w q) (r1 r2 r3 : Fin 4) : minorZ u v w r1 r2 r3 = 0 := by
  have : ((minorZ u v w r1 r2 r3 : ℤ) : K) = 0 := by
    simp only [minorZ]; push_cast
    rw [h r1, h r2, h r3]; ring
  exact_mod_cast this

lemma Zt_of {K : Type} [Field K] [CharZero K] (u v w : Fin 4 → ℤ) (α γ : K)
    (h : ∀ q, (u q : K) = α * v q + γ * w q) : Zt u v w :=
  ⟨minor_of u v w α γ h _ _ _, minor_of u v w α γ h _ _ _, minor_of u v w α γ h _ _ _,
    minor_of u v w α γ h _ _ _⟩

def nbII (p x : Fin 10) : Prop :=
  ∃ y : Fin 10, y ≠ 0 ∧ y ≠ p ∧ y ≠ x ∧
    (Zt (vS 0 0 1 p) (vS 0 0 1 x) (vS 0 0 1 y) ∨ Zt (vS 0 0 1 p) (vS 0 0 1 y) (vS 0 0 1 x))

instance (p x : Fin 10) : Decidable (nbII p x) := by unfold nbII; infer_instance

set_option maxHeartbeats 4000000 in
lemma nb_card : ∀ p : Fin 10, p ≠ 0 →
    (Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ p ∧ nbII p x)).card ≤ 4 := by
  decide

lemma Bminor : ∀ j : Fin 10, j ≠ 0 →
    toV (subdivConeRays 0 0 0 j) 2 * toV (subdivConeRays 0 0 0 j) 3 =
      toV (subdivConeRays 0 0 0 j) 9 ^ 2 := by decide

lemma relIII : (∀ q, vS 0 0 0 2 q = -1 * vS 0 0 0 4 q + 1 * vS 0 0 0 7 q) ∧
    (∀ q, vS 0 0 0 2 q = -1 * vS 0 0 0 5 q + 1 * vS 0 0 0 8 q) ∧
    (∀ q, vS 0 0 0 2 q = 1 * vS 0 0 0 6 q + (-1) * vS 0 0 0 9 q) := by decide

section p5
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma prop_vec (x y : Fin 4 → K) (β : K) (hβ : 0 < β) (h : ∀ p q, x p * x q = β * (y p * y q))
    (hy : ∃ m, y m ≠ 0) : ∃ l : K, l ≠ 0 ∧ ∀ p, x p = l * y p := by
  obtain ⟨m, hm⟩ := hy
  have hxm : x m ≠ 0 := by
    intro h0
    have := h m m
    rw [h0, zero_mul] at this
    have : β * (y m * y m) ≠ 0 := mul_ne_zero hβ.ne' (mul_ne_zero hm hm)
    exact this (by linarith)
  refine ⟨β * y m / x m, div_ne_zero (mul_ne_zero hβ.ne' hm) hxm, fun p => ?_⟩
  have := h p m
  field_simp
  linear_combination this

lemma Sm_gl_rank1 (g : GL4Z) (v : Fin 4 → ℤ) (p q : Fin 4) :
    Sm (gl4Act g ((QuadForm4.rank1 v).castInt (R := K))) p q =
      ((Mk g : Matrix (Fin 4) (Fin 4) K).mulVec (fun i => (v i : K))) p *
      ((Mk g : Matrix (Fin 4) (Fin 4) K).mulVec (fun i => (v i : K))) q := by
  rw [Sm_gl]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Sm_rank1,
    Matrix.mulVec, dotProduct]
  ring

lemma Sm_smul (c : K) (Y : QuadForm4 K) (p q : Fin 4) :
    Sm (QuadForm4.smul c Y) p q = c * Sm Y p q := by
  fin_cases p <;> fin_cases q <;> rfl

lemma vS_ne (j : Fin 10) (hj : j ≠ 0) : ∃ m, ((vS 0 0 0 j m : ℤ) : K) ≠ 0 := by
  have : ∀ j : Fin 10, j ≠ 0 → ∃ m, vS 0 0 0 j m ≠ 0 := by decide
  obtain ⟨m, hm⟩ := this j hj
  exact ⟨m, by exact_mod_cast hm⟩

lemma transfer (g : GL4Z) (v0 va vb w0 wa wb : Fin 4 → ℤ) (s t : ℤ)
    (hw : ∀ q, w0 q = s * wa q + t * wb q) (l0 la lb : K) (ha : la ≠ 0) (hb : lb ≠ 0)
    (h0 : ∀ p, ((Mk g : Matrix (Fin 4) (Fin 4) K).mulVec (fun i => (v0 i : K))) p = l0 * w0 p)
    (h1 : ∀ p, ((Mk g : Matrix (Fin 4) (Fin 4) K).mulVec (fun i => (va i : K))) p = la * wa p)
    (h2 : ∀ p, ((Mk g : Matrix (Fin 4) (Fin 4) K).mulVec (fun i => (vb i : K))) p = lb * wb p) :
    Zt v0 va vb := by
  set M := (Mk g : Matrix (Fin 4) (Fin 4) K)
  have key : M.mulVec (fun i => (v0 i : K) - (l0 * s / la) * va i - (l0 * t / lb) * vb i) = 0 := by
    have e : (fun i => (v0 i : K) - (l0 * s / la) * va i - (l0 * t / lb) * vb i) =
        (fun i => (v0 i : K)) - (l0 * s / la) • (fun i => (va i : K)) -
          (l0 * t / lb) • (fun i => (vb i : K)) := by
      funext i; simp
    rw [e, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    funext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h0, h1, h2, hw]
    push_cast
    field_simp
    ring
  have key2 := congrArg (fun z => (Mik g : Matrix (Fin 4) (Fin 4) K).mulVec z) key
  simp only [Matrix.mulVec_mulVec, Mik_Mk, Matrix.one_mulVec, Matrix.mulVec_zero, M] at key2
  apply Zt_of v0 va vb (l0 * s / la) (l0 * t / lb)
  intro q
  have := congrFun key2 q
  simp only [Pi.zero_apply] at this
  linarith

lemma notII_III :
    ¬ ConeEquiv (fun i => (subdivConeRays 0 0 1 i).castInt (R := K))
      (fun i => (subdivConeRays 0 0 0 i).castInt (R := K)) := by
  rintro ⟨g, hg⟩
  have E := ext_ray (subdivConeRays 0 0 1) (subdivConeRays 0 0 0) (indepK 0 0 0) g hg
  choose ι β hβ hgi using E
  -- step a
  have ha : ι 0 = 0 := by
    by_contra h
    obtain ⟨v, hv⟩ := subdiv_rank1 0 0 1 (ι 0) h
    have m := rank1_minor (K := K) g v
    have h2 := hgi 0 2
    have h3 := hgi 0 3
    have h9 := hgi 0 9
    rw [hv] at h2 h3 h9
    rw [h2, h3, h9] at m
    have c2 : ((toV (subdivConeRays 0 0 0 0) 2 : ℤ) : K) = 2 := by
      show ((2 : ℤ) : K) = 2; norm_num
    have c3 : ((toV (subdivConeRays 0 0 0 0) 3 : ℤ) : K) = 2 := by
      show ((2 : ℤ) : K) = 2; norm_num
    have c9 : ((toV (subdivConeRays 0 0 0 0) 9 : ℤ) : K) = 0 := by
      show ((0 : ℤ) : K) = 0; norm_num
    rw [c2, c3, c9] at m
    nlinarith [hβ 0]
  -- step b
  have hb : ∀ j, j ≠ 0 → ι j ≠ 0 := by
    intro j hj h
    have f0 : ∀ t, toV (gl4Act g ((subdivConeRays 0 0 1 0).castInt (R := K))) t =
        β 0 * ((toV (subdivConeRays 0 0 0 0) t : ℤ) : K) := by
      intro t; have := hgi 0 t; rwa [ha] at this
    have fj : ∀ t, toV (gl4Act g ((subdivConeRays 0 0 1 0).castInt (R := K))) t =
        β j * ((toV (subdivConeRays 0 0 0 j) t : ℤ) : K) := by
      intro t; have := hgi j t; rwa [h] at this
    have e2 := (f0 2).symm.trans (fj 2)
    have e3 := (f0 3).symm.trans (fj 3)
    have e9 := (f0 9).symm.trans (fj 9)
    have bm := Bminor j hj
    have bm' : ((toV (subdivConeRays 0 0 0 j) 2 : ℤ) : K) * ((toV (subdivConeRays 0 0 0 j) 3 : ℤ) : K)
        = ((toV (subdivConeRays 0 0 0 j) 9 : ℤ) : K) ^ 2 := by exact_mod_cast bm
    have c2 : ((toV (subdivConeRays 0 0 0 0) 2 : ℤ) : K) = 2 := by
      show ((2 : ℤ) : K) = 2; norm_num
    have c3 : ((toV (subdivConeRays 0 0 0 0) 3 : ℤ) : K) = 2 := by
      show ((2 : ℤ) : K) = 2; norm_num
    have c9 : ((toV (subdivConeRays 0 0 0 0) 9 : ℤ) : K) = 0 := by
      show ((0 : ℤ) : K) = 0; norm_num
    rw [c2] at e2; rw [c3] at e3; rw [c9] at e9
    have hb0 := hβ 0
    have hz : β j * ((toV (subdivConeRays 0 0 0 j) 9 : ℤ) : K) = 0 := by rw [← e9]; ring
    have : (β 0 * 2) * (β 0 * 2) = (β j * ((toV (subdivConeRays 0 0 0 j) 9 : ℤ) : K)) ^ 2 := by
      linear_combination (β 0 * 2) * e2 + (β j * ((toV (subdivConeRays 0 0 0 j) 2 : ℤ) : K)) * e3 +
        (β j) ^ 2 * bm'
    rw [hz] at this
    nlinarith
  -- step c
  have hc : ∀ j k, ι j = ι k → j = k := by
    intro j k hjk
    by_contra hne
    have fk : ∀ t, toV (gl4Act g ((subdivConeRays 0 0 1 (ι j)).castInt (R := K))) t =
        β k * ((toV (subdivConeRays 0 0 0 k) t : ℤ) : K) := by
      intro t; rw [hjk]; exact hgi k t
    have hy := indepK (K := K) 0 0 0
      (β j • Pi.single (M := fun _ => K) j 1 - β k • Pi.single (M := fun _ => K) k 1) (fun t => by
        have e := (hgi j t).symm.trans (fk t)
        have hs : ∑ m, (β j • Pi.single (M := fun _ => K) j 1 -
            β k • Pi.single (M := fun _ => K) k 1) m * ((toV (subdivConeRays 0 0 0 m) t : ℤ) : K) =
            β j * ((toV (subdivConeRays 0 0 0 j) t : ℤ) : K) -
              β k * ((toV (subdivConeRays 0 0 0 k) t : ℤ) : K) := by
          simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]
        rw [hs, e, sub_self])
    have := congrFun hy j
    simp [Pi.single_apply, hne] at this
    exact (hβ j).ne' this
  -- step d
  have hd : ∀ j, j ≠ 0 → ∃ l : K, l ≠ 0 ∧ ∀ p,
      ((Mk g : Matrix (Fin 4) (Fin 4) K).mulVec (fun i => (vS 0 0 1 (ι j) i : K))) p =
        l * vS 0 0 0 j p := by
    intro j hj
    have hv := subdiv_vS 0 0 1 (ι j) (hb j hj)
    have hw := subdiv_vS 0 0 0 j hj
    have heq : gl4Act g ((QuadForm4.rank1 (vS 0 0 1 (ι j))).castInt (R := K)) =
        QuadForm4.smul (β j) ((QuadForm4.rank1 (vS 0 0 0 j)).castInt) := by
      apply toV_inj; funext t
      rw [← hv, hgi j t, toV_smul, Pi.smul_apply, smul_eq_mul, toV_castInt, hw]
    apply prop_vec _ _ (β j) (hβ j) _ (vS_ne j hj)
    intro p q
    have := congrFun (congrFun (congrArg Sm heq) p) q
    rw [Sm_gl_rank1, Sm_smul, Sm_rank1] at this
    exact this
  choose! l hl0 hl using hd
  obtain ⟨r1, r2, r3⟩ := relIII
  have z1 := transfer g _ _ _ _ _ _ _ _ r1 (l 2) (l 4) (l 7) (hl0 4 (by decide))
    (hl0 7 (by decide)) (hl 2 (by decide)) (hl 4 (by decide)) (hl 7 (by decide))
  have z2 := transfer g _ _ _ _ _ _ _ _ r2 (l 2) (l 5) (l 8) (hl0 5 (by decide))
    (hl0 8 (by decide)) (hl 2 (by decide)) (hl 5 (by decide)) (hl 8 (by decide))
  have z3 := transfer g _ _ _ _ _ _ _ _ r3 (l 2) (l 6) (l 9) (hl0 6 (by decide))
    (hl0 9 (by decide)) (hl 2 (by decide)) (hl 6 (by decide)) (hl 9 (by decide))
  -- step f
  set p := ι 2
  have hp0 : p ≠ 0 := hb 2 (by decide)
  have nz : ∀ j : Fin 10, j ≠ 0 → ι j ≠ 0 := hb
  have dist : ∀ j k : Fin 10, j ≠ k → ι j ≠ ι k := fun j k h e => h (hc j k e)
  let f : Fin 6 → Fin 10 := ![ι 4, ι 7, ι 5, ι 8, ι 6, ι 9]
  have hf : ∀ a ∈ (Finset.univ : Finset (Fin 6)),
      f a ∈ Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ p ∧ nbII p x) := by
    intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases a
    · exact ⟨nz 4 (by decide), dist 4 2 (by decide),
        ⟨ι 7, nz 7 (by decide), dist 7 2 (by decide), dist 7 4 (by decide), Or.inl z1⟩⟩
    · exact ⟨nz 7 (by decide), dist 7 2 (by decide),
        ⟨ι 4, nz 4 (by decide), dist 4 2 (by decide), dist 4 7 (by decide), Or.inr z1⟩⟩
    · exact ⟨nz 5 (by decide), dist 5 2 (by decide),
        ⟨ι 8, nz 8 (by decide), dist 8 2 (by decide), dist 8 5 (by decide), Or.inl z2⟩⟩
    · exact ⟨nz 8 (by decide), dist 8 2 (by decide),
        ⟨ι 5, nz 5 (by decide), dist 5 2 (by decide), dist 5 8 (by decide), Or.inr z2⟩⟩
    · exact ⟨nz 6 (by decide), dist 6 2 (by decide),
        ⟨ι 9, nz 9 (by decide), dist 9 2 (by decide), dist 9 6 (by decide), Or.inl z3⟩⟩
    · exact ⟨nz 9 (by decide), dist 9 2 (by decide),
        ⟨ι 6, nz 6 (by decide), dist 6 2 (by decide), dist 6 9 (by decide), Or.inr z3⟩⟩
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 6)) := by
    intro a _ b _ hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab (dist _ _ (by decide))
  have h6 := Finset.card_le_card_of_injOn f hf hinj
  have h4 := nb_card p hp0
  have h7 := le_trans h6 h4
  simp at h7

end p5

end P135382

namespace P135382

lemma triadSums :
    sumFin (fun i => secondPerfectRays (triad1 i)) = centralForm ∧
    sumFin (fun i => secondPerfectRays (triad2 i)) = centralForm ∧
    sumFin (fun i => secondPerfectRays (triad3 i)) = centralForm :=
  ⟨toV_inj (by funext t; fin_cases t <;> rfl), toV_inj (by funext t; fin_cases t <;> rfl),
    toV_inj (by funext t; fin_cases t <;> rfl)⟩

lemma part3 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ a b c : Fin 4,
        IsCoplanarDrop a b c →
        ConeEquiv (fun i => (subdivConeRays a b c i).castInt (R := K))
                  (fun i => (voronoiConeII i).castInt (R := K))) ∧
      (∀ a b c : Fin 4,
        ¬ IsCoplanarDrop a b c →
        ConeEquiv (fun i => (subdivConeRays a b c i).castInt (R := K))
                  (fun i => (voronoiConeIII i).castInt (R := K))) := by
  constructor
  · intro a b c h
    rcases kind01 a b c with hk | hk
    · exact absurd h (notcop_of_kind a b c hk)
    · have := equivTab (K := K) a b c
      rw [hk] at this
      exact this
  · intro a b c h
    rcases kind01 a b c with hk | hk
    · have := equivTab (K := K) a b c
      rw [hk] at this
      exact this
    · exact absurd (cop_of_kind a b c hk) h

end P135382

theorem OMA.solution : type_of% @OMA.S_mo_135382.main :=
  ⟨P135382.triadSums,
   fun _ _ _ _ => ⟨fun x hx => P135382.e_pos x hx, P135382.delaunay⟩,
   ⟨P135382.unimodP, P135382.unimodS⟩,
   fun _ _ _ _ => ⟨P135382.covering, P135382.posP, P135382.posS, P135382.fan⟩,
   fun K _ _ _ => P135382.part3 K,
   fun _ _ _ _ => ⟨P135382.notP 1, P135382.notP 0, P135382.notII_III⟩⟩

import OMAStatements.S_mo_456161
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Module
open OMA.S_mo_456161

namespace OMA.E8

/-- sparse integer vectors -/
abbrev SV := List (ℕ × ℤ)

/-- evaluation of a sparse vector on a family -/
def ev {V : Type} [AddCommGroup V] (G : ℕ → V) : SV → V
  | [] => 0
  | p :: l => p.2 • G p.1 + ev G l

/-- sorted insertion with addition, dropping zeros -/
def ins (a : ℕ) (c : ℤ) : SV → SV
  | [] => [(a, c)]
  | p :: l =>
    match Nat.beq a p.1 with
    | true => match c + p.2 with
      | Int.ofNat 0 => l
      | x => (a, x) :: l
    | false => match Nat.blt a p.1 with
      | true => (a, c) :: p :: l
      | false => p :: ins a c l

/-- `acc + c * v` -/
def addS (c : ℤ) : SV → SV → SV
  | [], acc => acc
  | p :: l, acc => ins p.1 (c * p.2) (addS c l acc)

/-- operators, given by the images of basis vectors -/
abbrev Op := ℕ → SV

def ap (M : Op) : SV → SV
  | [] => []
  | p :: l => addS p.2 (M p.1) (ap M l)

def isNil : SV → Bool
  | [] => true
  | _ => false

/-- equality of the vectors represented -/
def eqv (u v : SV) : Bool := isNil (addS (-1) v (addS 1 u []))

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allB n p

/-- binary trees for fast lookup; bit 0 of the index is used first -/
inductive BT where
  | e : BT
  | l : SV → BT
  | n : BT → BT → BT

def BT.get : BT → ℕ → SV
  | .e, _ => []
  | .l v, a => match a with
    | 0 => v
    | _ + 1 => []
  | .n x y, a => match Nat.beq (a % 2) 0 with
    | true => x.get (a / 2)
    | false => y.get (a / 2)

/-- pairing of a sparse covector with a sparse vector -/
def coef (a : ℕ) : SV → ℤ
  | [] => 0
  | p :: l => match Nat.beq a p.1 with
    | true => p.2 + coef a l
    | false => coef a l

def dot : SV → SV → ℤ
  | [], _ => 0
  | p :: l, v => p.2 * coef p.1 v + dot l v

section ev
variable {V : Type} [AddCommGroup V] (G : ℕ → V)

theorem ev_ins (a c l) : ev G (ins a c l) = c • G a + ev G l := by
  induction l with
  | nil => simp [ins, ev]
  | cons p l ih =>
    unfold ins
    split
    · rename_i h
      have h := Nat.eq_of_beq_eq_true h
      split
      · rename_i h0
        have h0 : c + p.2 = 0 := h0
        rw [ev, ← add_assoc, h, ← add_smul, h0]; simp
      · simp only [ev]; rw [h, add_smul, add_assoc]
    · split
      · simp [ev]
      · simp only [ev]; rw [ih]; abel

theorem ev_addS (c u acc) : ev G (addS c u acc) = c • ev G u + ev G acc := by
  induction u with
  | nil => simp [addS, ev]
  | cons p l ih => simp only [addS, ev_ins, ih, ev, smul_add, mul_smul]; abel

theorem ev_eq_of_eqv {u v} (h : eqv u v = true) : ev G u = ev G v := by
  unfold eqv at h
  have h1 : ev G (addS (-1) v (addS 1 u [])) = 0 := by
    revert h
    cases addS (-1) v (addS 1 u []) with
    | nil => intro _; rfl
    | cons p l => intro h; simp [isNil] at h
  rw [ev_addS, ev_addS] at h1
  simp only [ev, one_smul, neg_smul, add_zero] at h1
  exact (neg_add_eq_zero.mp h1).symm

theorem allB_spec {n p} (h : allB n p = true) : ∀ a < n, p a = true := by
  induction n with
  | zero => intro a ha; omega
  | succ n ih =>
    simp only [allB, Bool.and_eq_true] at h
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | h1
    · exact ih h.2 a h1
    · exact h1 ▸ h.1
end ev

/-- `M` describes bracketing with `x` on the family `G`. -/
def IsOp {𝔤 : Type} [LieRing 𝔤] (G : ℕ → 𝔤) (M : Op) (x : 𝔤) : Prop :=
  ∀ a, ⁅x, G a⁆ = ev G (M a)

theorem IsOp.ap {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} {M : Op} {x : 𝔤} (h : IsOp G M x) (v : SV) :
    ⁅x, ev G v⁆ = ev G (OMA.E8.ap M v) := by
  induction v with
  | nil => simp [ev, OMA.E8.ap]
  | cons p l ih => simp only [ev, OMA.E8.ap, ev_addS, lie_add, ih, lie_zsmul, h p.1]

end OMA.E8

-- BEGIN HELPER 1
namespace OMA.E8.H1

theorem zsmul_z (K : Type) [Field K] [CharZero K] {V : Type} [AddCommGroup V] [Module K V]
    {n : ℤ} (hn : n ≠ 0) {x : V} (h : n • x = 0) : x = 0 := by
  rw [← Int.cast_smul_eq_zsmul K] at h
  exact (smul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hn)

section sl2
variable {𝔤 : Type} [LieRing 𝔤]

theorem sl2_h {e h z : 𝔤} {c : ℤ} (he : ⁅h, e⁆ = (2:ℤ) • e) (hz : ⁅h, z⁆ = c • z) (r : ℕ) :
    ⁅h, adPower e r z⁆ = (c + 2 * r) • adPower e r z := by
  induction r with
  | zero => simpa [adPower] using hz
  | succ r ih =>
    simp only [adPower]
    rw [leibniz_lie, he, ih, lie_zsmul, zsmul_lie, ← add_smul]
    congr 1; push_cast; ring

theorem sl2_f {e f h z : 𝔤} {c : ℤ} (hef : ⁅f, e⁆ = -h) (he : ⁅h, e⁆ = (2:ℤ) • e)
    (hf : ⁅f, z⁆ = 0) (hz : ⁅h, z⁆ = c • z) (r : ℕ) :
    ⁅f, adPower e (r + 1) z⁆ = (-((r + 1) * (c + r)) : ℤ) • adPower e r z := by
  induction r with
  | zero =>
    simp only [adPower]
    rw [leibniz_lie, hef, hf, neg_lie, hz, lie_zero, add_zero, ← neg_smul]
    congr 1; push_cast; ring
  | succ r ih =>
    have h1 : adPower e (r + 1 + 1) z = ⁅e, adPower e (r + 1) z⁆ := rfl
    have h2 : ⁅e, adPower e r z⁆ = adPower e (r + 1) z := rfl
    rw [h1, leibniz_lie, hef, ih, neg_lie, sl2_h he hz, lie_zsmul, h2, ← neg_smul, ← add_smul]
    congr 1; push_cast; ring

theorem sl2_zero (K : Type) [Field K] [CharZero K] [LieAlgebra K 𝔤]
    {e f h z : 𝔤} {c : ℤ} (hef : ⁅f, e⁆ = -h) (he : ⁅h, e⁆ = (2:ℤ) • e)
    (hf : ⁅f, z⁆ = 0) (hz : ⁅h, z⁆ = c • z) (hc : 0 < c) (r : ℕ)
    (hr : adPower e r z = 0) : z = 0 := by
  induction r with
  | zero => exact hr
  | succ r ih =>
    have h1 := sl2_f hef he hf hz r
    rw [hr, lie_zero] at h1
    refine ih (zsmul_z K ?_ h1.symm)
    have : (0:ℤ) < (r + 1) * (c + r) := by positivity
    omega
end sl2

/-- Generators of a Chevalley-Serre system, indexed by natural numbers. -/
structure Sys {𝔤 : Type} [LieRing 𝔤] (m : ℕ) (c : ℕ → ℕ → ℤ) (e f h : ℕ → 𝔤) : Prop where
  hh : ∀ i < m, ∀ j < m, ⁅h i, h j⁆ = 0
  he : ∀ i < m, ∀ j < m, ⁅h i, e j⁆ = c i j • e j
  hf : ∀ i < m, ∀ j < m, ⁅h i, f j⁆ = -(c i j • f j)
  ef : ∀ i < m, ∀ j < m, ⁅e i, f j⁆ = if i = j then h i else 0
  ne : ∀ k < m, ∀ x, ∃ r, adPower (e k) r x = 0
  nf : ∀ k < m, ∀ x, ∃ r, adPower (f k) r x = 0

theorem Sys.fe {𝔤 : Type} [LieRing 𝔤] {m : ℕ} {c : ℕ → ℕ → ℤ} {e f h : ℕ → 𝔤}
    (S : Sys m c e f h) : ∀ i < m, ∀ j < m, ⁅f i, e j⁆ = if i = j then -h i else 0 := by
  intro i hi j hj
  rw [← lie_skew, S.ef j hj i hi]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), neg_zero]

theorem Sys.symm {𝔤 : Type} [LieRing 𝔤] {m : ℕ} {c : ℕ → ℕ → ℤ} {e f h : ℕ → 𝔤}
    (S : Sys m c e f h) : Sys m c f e (fun k => -h k) where
  hh i hi j hj := by simp [S.hh i hi j hj]
  he i hi j hj := by simp [S.hf i hi j hj]
  hf i hi j hj := by simp [S.he i hi j hj]
  ef := S.fe
  ne := S.nf
  nf := S.ne

/-- all keys satisfy `q` -/
def keysB (q : ℕ → Bool) : SV → Bool
  | [] => true
  | p :: l => q p.1 && keysB q l

theorem ap_keys {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} {M : Op} {x : 𝔤} {q : ℕ → Bool} (v : SV)
    (hv : keysB q v = true) (h : ∀ a, q a = true → ⁅x, G a⁆ = ev G (M a)) :
    ⁅x, ev G v⁆ = ev G (ap M v) := by
  induction v with
  | nil => simp [ev, ap]
  | cons p l ih =>
    simp only [keysB, Bool.and_eq_true] at hv
    simp only [ev, ap, ev_addS, lie_add, ih hv.2, lie_zsmul, h p.1 hv.1]

theorem ev_wt {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} {x : 𝔤} {q : ℕ → Bool} {c : ℤ} (v : SV)
    (hv : keysB q v = true) (h : ∀ a, q a = true → ⁅x, G a⁆ = c • G a) :
    ⁅x, ev G v⁆ = c • ev G v := by
  induction v with
  | nil => simp [ev]
  | cons p l ih =>
    simp only [keysB, Bool.and_eq_true] at hv
    simp only [ev, lie_add, ih hv.2, lie_zsmul, h p.1 hv.1, smul_add]
    rw [smul_comm]

/-- `v - δ_kj x [b]` -/
def dl (k j b : ℕ) (x : ℤ) (v : SV) : SV :=
  match Nat.beq k j with
  | true => match x with
    | Int.ofNat 0 => v
    | x => ins b (-x) v
  | false => v

theorem ev_dl {V : Type} [AddCommGroup V] (G : ℕ → V) (k j b : ℕ) (x : ℤ) (v : SV) :
    ev G (dl k j b x v) = (if k = j then -(x • G b) else 0) + ev G v := by
  unfold dl
  split
  · rename_i h
    rw [if_pos (Nat.eq_of_beq_eq_true h)]
    split
    · simp
    · rw [ev_ins, neg_smul]
  · rename_i h
    rw [if_neg (Nat.ne_of_beq_eq_false h), zero_add]

/-- the vector `x • [a]` -/
def h1_sw (x : ℤ) (a : ℕ) : SV := match x with
  | Int.ofNat 0 => []
  | x => [(a, x)]

theorem ev_sw {V : Type} [AddCommGroup V] (G : ℕ → V) (x : ℤ) (a : ℕ) :
    ev G (h1_sw x a) = x • G a := by
  unfold h1_sw
  split <;> simp [ev]

/-- existence below `n` -/
def anyB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyB n p

theorem anyB_spec {n p} (h : anyB n p = true) : ∃ a < n, p a = true := by
  induction n with
  | zero => simp [anyB] at h
  | succ n ih =>
    simp only [anyB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨a, h1, h2⟩ := ih h
      exact ⟨a, by omega, h2⟩

/-- Checked properties of the positive half of the tables. -/
structure HChk (N m : ℕ) (c : ℕ → ℕ → ℤ) (ii pp ht : ℕ → ℕ) (ge gf : ℕ → Op) (w : ℕ → ℕ → ℤ) :
    Prop where
  mN : m ≤ N
  c2 : ∀ k < m, c k k = 2
  par : ∀ a < N, (decide (a < m) ||
    (decide (ii a < m) && decide (pp a < a) && decide (ht a = ht (pp a) + 1))) = true
  wa : ∀ a < N, ∀ k < m, (if a < m then decide (w k a = c k a)
    else decide (w k a = c k (ii a) + w k (pp a))) = true
  fa : ∀ a < N, ∀ k < m, (if a < m then eqv (gf k a) (if k = a then [(N + a, -1)] else [])
    else eqv (gf k a) (dl k (ii a) (pp a) (w k (pp a)) (ap (ge (ii a)) (gf k (pp a))))) = true
  kf : ∀ b < N, ∀ k < m, keysB (fun x => (decide (x < N) && decide (ht x + 1 = ht b)) ||
    (decide (N ≤ x) && decide (x < N + m))) (gf k b) = true
  ke : ∀ b < N, ∀ k < m, keysB (fun x => decide (x < N) && decide (ht x = ht b + 1) &&
    allB m (fun l => decide (w l x = c l k + w l b))) (ge k b) = true
  eh : ∀ l < m, ∀ j < m, eqv (ge j (N + l)) (h1_sw (- c l j) j) = true
  id : ∀ b < N, ∀ j < m, ∀ k < m,
    eqv (dl k j b (w k b) (ap (ge j) (gf k b))) (ap (gf k) (ge j b)) = true
  pos : ∀ b < N, ∀ j < m, anyB m (fun k => decide (0 < w k b + c k j)) = true

theorem half (K : Type) [Field K] [CharZero K] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra K 𝔤]
    {N m : ℕ} {c : ℕ → ℕ → ℤ} {ii pp ht : ℕ → ℕ} {ge gf : ℕ → Op} {w : ℕ → ℕ → ℤ}
    (H : HChk N m c ii pp ht ge gf w) {e f h : ℕ → 𝔤} (S : Sys m c e f h) {E : ℕ → 𝔤}
    (E1 : ∀ a < m, E a = e a) (E2 : ∀ a < N, m ≤ a → E a = ⁅e (ii a), E (pp a)⁆)
    (E3 : ∀ k < m, E (N + k) = h k) :
    (∀ a < N, ∀ k < m, ⁅f k, E a⁆ = ev E (gf k a)) ∧
    (∀ a < N, ∀ k < m, ⁅h k, E a⁆ = w k a • E a) ∧
    (∀ a < N + m, ∀ j < m, ⁅e j, E a⁆ = ev E (ge j a)) := by
  have hmN := H.mN
  have hE : ∀ l < m, ∀ j < m, ⁅e j, E (N + l)⁆ = ev E (ge j (N + l)) := by
    intro l hl j hj
    rw [ev_eq_of_eqv E (H.eh l hl j hj), ev_sw, E3 l hl, ← lie_skew, S.he l hl j hj]
    simp [E1 j hj]
  have base : ∀ a < m, ∀ k < m, ⁅f k, E a⁆ = ev E (gf k a) ∧ ⁅h k, E a⁆ = w k a • E a := by
    intro a ha k hk
    have h1 := H.fa a (by omega) k hk
    have h2 := H.wa a (by omega) k hk
    rw [if_pos ha] at h1 h2
    rw [ev_eq_of_eqv E h1, of_decide_eq_true h2, E1 a ha, S.he k hk a ha, S.fe k hk a ha]
    refine ⟨?_, rfl⟩
    by_cases hka : k = a
    · subst hka; simp [ev, E3 k hk]
    · simp [hka, ev]
  have main : ∀ t, (∀ a < N, ht a ≤ t → ∀ k < m,
      ⁅f k, E a⁆ = ev E (gf k a) ∧ ⁅h k, E a⁆ = w k a • E a) ∧
      (∀ a < N, ht a < t → ∀ j < m, ⁅e j, E a⁆ = ev E (ge j a)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, fun a _ h => absurd h (Nat.not_lt_zero _)⟩
      intro a ha hh
      by_cases ham : a < m
      · exact base a ham
      · have h3 := H.par a ha
        simp only [ham, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h3
        omega
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have s1 : ∀ a < N, ht a ≤ t + 1 → ∀ k < m,
          ⁅f k, E a⁆ = ev E (gf k a) ∧ ⁅h k, E a⁆ = w k a • E a := by
        intro a ha hh
        by_cases ham : a < m
        · exact base a ham
        intro k hk
        have h3 := H.par a ha
        simp only [ham, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨⟨hi, hp⟩, hth⟩ := h3
        have h1 := H.fa a ha k hk
        have h2 := H.wa a ha k hk
        rw [if_neg ham] at h1 h2
        have hpN : pp a < N := by omega
        obtain ⟨p1, p2⟩ := ih1 (pp a) hpN (by omega) k hk
        have hke := ap_keys (x := e (ii a)) (M := ge (ii a)) (G := E) _ (H.kf (pp a) hpN k hk) (by
          intro x hx
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
          rcases hx with hx | hx
          · exact ih2 x hx.1 (by omega) _ hi
          · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hx.1
            exact hE l (by omega) _ hi)
        constructor
        · rw [ev_eq_of_eqv E h1, ev_dl, E2 a ha (by omega), leibniz_lie, p1, hke, S.fe k hk _ hi]
          congr 1
          by_cases hki : k = ii a
          · rw [if_pos hki, if_pos hki, neg_lie, p2]
          · rw [if_neg hki, if_neg hki, zero_lie]
        · rw [of_decide_eq_true h2, E2 a ha (by omega), leibniz_lie, p2, S.he k hk _ hi,
            zsmul_lie, lie_zsmul, add_smul]
      refine ⟨s1, ?_⟩
      intro b hb hbt j hj
      have hbt' : ht b ≤ t := by omega
      rcases Nat.lt_or_eq_of_le hbt' with hlt | heq
      · exact ih2 b hb hlt j hj
      have hz1 : ∀ k < m, ⁅f k, ⁅e j, E b⁆ - ev E (ge j b)⁆ = 0 := by
        intro k hk
        obtain ⟨p1, p2⟩ := ih1 b hb hbt' k hk
        have a1 := ap_keys (x := e j) (M := ge j) (G := E) _ (H.kf b hb k hk) (by
          intro x hx
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
          rcases hx with hx | hx
          · exact ih2 x hx.1 (by omega) _ hj
          · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hx.1
            exact hE l (by omega) _ hj)
        have a2 := ap_keys (x := f k) (M := gf k) (G := E) _ (H.ke b hb j hj) (by
          intro x hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          exact (s1 x hx.1.1 (by omega) k hk).1)
        rw [lie_sub, a2, ← ev_eq_of_eqv E (H.id b hb j hj k hk), ev_dl, leibniz_lie, p1, a1,
          S.fe k hk j hj]
        by_cases hkj : k = j
        · rw [if_pos hkj, if_pos hkj, neg_lie, p2, sub_self]
        · rw [if_neg hkj, if_neg hkj, zero_lie, sub_self]
      have hz2 : ∀ k < m, ⁅h k, ⁅e j, E b⁆ - ev E (ge j b)⁆ =
          (w k b + c k j) • (⁅e j, E b⁆ - ev E (ge j b)) := by
        intro k hk
        obtain ⟨p1, p2⟩ := ih1 b hb hbt' k hk
        have a2 := ev_wt (x := h k) (c := w k b + c k j) (G := E) _ (H.ke b hb j hj) (by
          intro x hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          rw [(s1 x hx.1.1 (by omega) k hk).2, of_decide_eq_true (allB_spec hx.2 k hk), add_comm])
        rw [lie_sub, a2, leibniz_lie, p2, S.he k hk j hj, zsmul_lie, lie_zsmul, smul_sub,
          ← add_smul, add_comm (c k j)]
      obtain ⟨k, hk, hpos⟩ := anyB_spec (H.pos b hb j hj)
      obtain ⟨r, hr⟩ := S.ne k hk (⁅e j, E b⁆ - ev E (ge j b))
      refine sub_eq_zero.mp (sl2_zero K (f := f k) (h := h k) ?_ ?_ (hz1 k hk) (hz2 k hk)
        (of_decide_eq_true hpos) r hr)
      · rw [S.fe k hk k hk, if_pos rfl]
      · rw [S.he k hk k hk, H.c2 k hk]
  refine ⟨fun a ha k hk => ((main (ht a)).1 a ha le_rfl k hk).1,
    fun a ha k hk => ((main (ht a)).1 a ha le_rfl k hk).2, ?_⟩
  intro a ha j hj
  by_cases haN : a < N
  · exact (main (ht a + 1)).2 a haN (by omega) j hj
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp haN)
    exact hE l (by omega) j hj

section present
variable (K : Type) [Field K] {m : ℕ} (C : Fin m → Fin m → ℤ)

/-- The generators (0: e, 1: f, 2: h) of the presented algebra, indexed by natural numbers. -/
noncomputable def gen (s : Fin 3) (j : ℕ) : SplitLie K C :=
  if h : j < m then LieSubmodule.Quotient.mk (FreeLieAlgebra.of K (s, ⟨j, h⟩)) else 0

/-- The quotient map as a Lie homomorphism. -/
noncomputable def qm : FreeLieAlgebra K (Fin 3 × Fin m) →ₗ⁅K⁆ SplitLie K C :=
  { (LieSubmodule.Quotient.mk' (LieSubmodule.lieSpan K (FreeLieAlgebra K (Fin 3 × Fin m))
      (relations K C)) : FreeLieAlgebra K (Fin 3 × Fin m) →ₗ[K] SplitLie K C) with
    map_lie' := fun {_ _} => rfl }

theorem qm_of (s : Fin 3) (j : Fin m) : qm K C (FreeLieAlgebra.of K (s, j)) = gen K C s j := by
  unfold gen
  rw [dif_pos j.2]
  rfl

theorem qm_surj : Function.Surjective (qm K C) := LieSubmodule.Quotient.surjective_mk' _

theorem qm_rel {r : FreeLieAlgebra K (Fin 3 × Fin m)} (h : r ∈ relations K C) :
    qm K C r = 0 :=
  LieSubmodule.Quotient.mk_eq_zero'.mpr (LieSubmodule.subset_lieSpan h)

theorem gen_span (T : LieSubalgebra K (SplitLie K C))
    (h : ∀ s, ∀ j < m, gen K C s j ∈ T) : T = ⊤ := by
  let φ : FreeLieAlgebra K (Fin 3 × Fin m) →ₗ⁅K⁆ T :=
    FreeLieAlgebra.lift K (fun p => ⟨gen K C p.1 p.2, h p.1 p.2 p.2.2⟩)
  have h1 : T.incl.comp φ = qm K C := by
    apply FreeLieAlgebra.hom_ext
    rintro ⟨s, j⟩
    rw [qm_of, LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
    rfl
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := qm_surj K C x
  rw [← h1]
  exact (φ y).2

theorem adPower_eq {L : Type} [LieRing L] [LieAlgebra K L] (x : L) (n : ℕ) (y : L) :
    adPower x n y = ((LieAlgebra.ad K L x) ^ n) y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ← ih]; rfl

theorem map_adPower {L L' : Type} [LieRing L] [LieRing L'] [LieAlgebra K L] [LieAlgebra K L']
    (φ : L →ₗ⁅K⁆ L') (x : L) (n : ℕ) (y : L) :
    φ (adPower x n y) = adPower (φ x) n (φ y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [adPower, LieHom.map_lie, ih]

theorem gen_sys {c : ℕ → ℕ → ℤ} (hC : ∀ i j : Fin m, C i j = c i j) (_ : ∀ k < m, c k k = 2) :
    Sys m c (gen K C 0) (gen K C 1) (gen K C 2) := by
  have rel : ∀ i j : Fin m, ⁅gen K C 2 i, gen K C 2 j⁆ = 0 ∧
      ⁅gen K C 2 i, gen K C 0 j⁆ - c i j • gen K C 0 j = 0 ∧
      ⁅gen K C 2 i, gen K C 1 j⁆ + c i j • gen K C 1 j = 0 ∧
      ⁅gen K C 0 i, gen K C 1 j⁆ - (if i = j then gen K C 2 i else 0) = 0 ∧
      (i ≠ j → adPower (gen K C 0 i) (1 - c i j).toNat (gen K C 0 j) = 0 ∧
        adPower (gen K C 1 i) (1 - c i j).toNat (gen K C 1 j) = 0) := by
    intro i j
    refine ⟨?_, ?_, ?_, ?_, fun hij => ⟨?_, ?_⟩⟩
    · have := qm_rel K C (r := _) ⟨i, j, Or.inl rfl⟩
      rwa [LieHom.map_lie, qm_of, qm_of] at this
    · have := qm_rel K C (r := _) ⟨i, j, Or.inr (Or.inl rfl)⟩
      rwa [map_sub, map_zsmul, LieHom.map_lie, qm_of, qm_of, hC] at this
    · have := qm_rel K C (r := _) ⟨i, j, Or.inr (Or.inr (Or.inl rfl))⟩
      rwa [map_add, map_zsmul, LieHom.map_lie, qm_of, qm_of, hC] at this
    · have := qm_rel K C (r := _) ⟨i, j, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      rw [map_sub, LieHom.map_lie, qm_of, qm_of] at this
      by_cases h : i = j
      · rw [if_pos h] at this ⊢; rwa [qm_of] at this
      · rw [if_neg h] at this ⊢; rwa [map_zero] at this
    · have := qm_rel K C (r := _) ⟨i, j, Or.inr (Or.inr (Or.inr (Or.inr ⟨hij, Or.inl rfl⟩)))⟩
      rwa [map_adPower, qm_of, qm_of, hC] at this
    · have := qm_rel K C (r := _) ⟨i, j, Or.inr (Or.inr (Or.inr (Or.inr ⟨hij, Or.inr rfl⟩)))⟩
      rwa [map_adPower, qm_of, qm_of, hC] at this
  have nilp : ∀ x : SplitLie K C, (∀ s, ∀ j < m, ∃ r, adPower x r (gen K C s j) = 0) →
      ∀ y, ∃ r, adPower x r y = 0 := by
    intro x hx y
    have h1 : LieSubalgebra.engel K x = ⊤ := by
      apply gen_span
      intro s j hj
      obtain ⟨r, hr⟩ := hx s j hj
      exact (LieSubalgebra.mem_engel_iff K x _).mpr ⟨r, by rw [← adPower_eq]; exact hr⟩
    have h2 : y ∈ LieSubalgebra.engel K x := by rw [h1]; trivial
    obtain ⟨r, hr⟩ := (LieSubalgebra.mem_engel_iff K x _).mp h2
    exact ⟨r, by rw [adPower_eq K]; exact hr⟩
  have hh : ∀ i < m, ∀ j < m, ⁅gen K C 2 i, gen K C 2 j⁆ = 0 :=
    fun i hi j hj => (rel ⟨i, hi⟩ ⟨j, hj⟩).1
  have he : ∀ i < m, ∀ j < m, ⁅gen K C 2 i, gen K C 0 j⁆ = c i j • gen K C 0 j :=
    fun i hi j hj => sub_eq_zero.mp (rel ⟨i, hi⟩ ⟨j, hj⟩).2.1
  have hf : ∀ i < m, ∀ j < m, ⁅gen K C 2 i, gen K C 1 j⁆ = -(c i j • gen K C 1 j) :=
    fun i hi j hj => eq_neg_of_add_eq_zero_left (rel ⟨i, hi⟩ ⟨j, hj⟩).2.2.1
  have ef : ∀ i < m, ∀ j < m, ⁅gen K C 0 i, gen K C 1 j⁆ = if i = j then gen K C 2 i else 0 := by
    intro i hi j hj
    have := sub_eq_zero.mp (rel ⟨i, hi⟩ ⟨j, hj⟩).2.2.2.1
    simpa only [Fin.mk.injEq] using this
  refine ⟨hh, he, hf, ef, ?_, ?_⟩
  · intro k hk
    apply nilp
    intro s j hj
    match s with
    | 0 =>
      by_cases hkj : k = j
      · subst hkj; exact ⟨1, by simp [adPower]⟩
      · exact ⟨_, ((rel ⟨k, hk⟩ ⟨j, hj⟩).2.2.2.2 (by simpa using hkj)).1⟩
    | 1 =>
      refine ⟨3, ?_⟩
      simp only [adPower]
      rw [ef k hk j hj]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, ← lie_skew (gen K C 0 k) (gen K C 2 k), he k hk k hk, lie_neg, lie_zsmul,
          lie_self, smul_zero, neg_zero]
      · rw [if_neg hkj, lie_zero, lie_zero]
    | 2 =>
      refine ⟨2, ?_⟩
      simp only [adPower]
      rw [← lie_skew (gen K C 0 k) (gen K C 2 j), he j hj k hk, lie_neg, lie_zsmul,
          lie_self, smul_zero, neg_zero]
  · intro k hk
    apply nilp
    intro s j hj
    match s with
    | 1 =>
      by_cases hkj : k = j
      · subst hkj; exact ⟨1, by simp [adPower]⟩
      · exact ⟨_, ((rel ⟨k, hk⟩ ⟨j, hj⟩).2.2.2.2 (by simpa using hkj)).2⟩
    | 0 =>
      refine ⟨3, ?_⟩
      simp only [adPower]
      rw [← lie_skew (gen K C 1 k) (gen K C 0 j), ef j hj k hk]
      by_cases hkj : j = k
      · subst hkj
        rw [if_pos rfl, lie_neg, ← lie_skew (gen K C 1 j) (gen K C 2 j), hf j hj j hj, neg_neg,
          lie_neg, lie_zsmul, lie_self, smul_zero, neg_zero]
      · rw [if_neg hkj, neg_zero, lie_zero, lie_zero]
    | 2 =>
      refine ⟨2, ?_⟩
      simp only [adPower]
      rw [← lie_skew (gen K C 1 k) (gen K C 2 j), hf j hj k hk, neg_neg, lie_zsmul,
          lie_self, smul_zero]
end present


section tab
variable {𝔤 : Type} [LieRing 𝔤]

/-- nested root vectors, with fuel -/
def mkE (m : ℕ) (ii pp : ℕ → ℕ) (e : ℕ → 𝔤) : ℕ → ℕ → 𝔤
  | 0, _ => 0
  | t + 1, a => if a < m then e a else ⁅e (ii a), mkE m ii pp e t (pp a)⁆

theorem mkE_st {N m : ℕ} {ii pp : ℕ → ℕ} {e : ℕ → 𝔤} (hp : ∀ a < N, m ≤ a → pp a < a) :
    ∀ s t a, a < N → a < s → a < t → mkE m ii pp e s a = mkE m ii pp e t a := by
  intro s
  induction s with
  | zero => intro t a _ h; omega
  | succ s ih =>
    intro t a hN hs ht
    cases t with
    | zero => omega
    | succ t =>
      rw [mkE, mkE]
      split
      · rfl
      · have := hp a hN (by omega)
        rw [ih t (pp a) (by omega) (by omega) (by omega)]

/-- positive half: root vectors, then the h -/
def hfam (N m : ℕ) (ii pp : ℕ → ℕ) (e h : ℕ → 𝔤) (a : ℕ) : 𝔤 :=
  if a < N then mkE m ii pp e (a + 1) a else h (a - N)

/-- the whole family -/
def Gb (N m : ℕ) (ii pp : ℕ → ℕ) (e f h : ℕ → 𝔤) (a : ℕ) : 𝔤 :=
  if a < N then mkE m ii pp e (a + 1) a else if a < N + m then h (a - N)
  else if a < N + m + N then mkE m ii pp f (a - (N + m) + 1) (a - (N + m)) else 0

theorem hfam1 {N m : ℕ} {ii pp : ℕ → ℕ} {e h : ℕ → 𝔤} (hm : m ≤ N) :
    ∀ a < m, hfam N m ii pp e h a = e a := by
  intro a ha
  rw [hfam, if_pos (by omega), mkE, if_pos ha]

theorem hfam2 {N m : ℕ} {ii pp : ℕ → ℕ} {e h : ℕ → 𝔤} (hp : ∀ a < N, m ≤ a → pp a < a) :
    ∀ a < N, m ≤ a → hfam N m ii pp e h a = ⁅e (ii a), hfam N m ii pp e h (pp a)⁆ := by
  intro a ha hm
  have := hp a ha hm
  rw [hfam, if_pos ha, mkE, if_neg (by omega), hfam, if_pos (by omega),
    mkE_st hp a (pp a + 1) (pp a) (by omega) (by omega) (by omega)]

theorem hfam3 {N m : ℕ} {ii pp : ℕ → ℕ} {e h : ℕ → 𝔤} :
    ∀ k < m, hfam N m ii pp e h (N + k) = h k := by
  intro k _
  rw [hfam, if_neg (by omega), Nat.add_sub_cancel_left]

/-- the reflection of the positive half to the negative one -/
def sig (N n0 : ℕ) : SV → SV
  | [] => []
  | p :: l => (match Nat.blt p.1 N with
    | true => (n0 + p.1, p.2)
    | false => (p.1, -p.2)) :: sig N n0 l

theorem ev_pos {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} (v : SV)
    (hv : keysB (fun x => decide (x < N + m)) v = true) :
    ev (hfam N m ii pp e h) v = ev (Gb N m ii pp e f h) v := by
  induction v with
  | nil => rfl
  | cons p l ih =>
    simp only [keysB, Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [ev, ev, ih hv.2]
    congr 2
    unfold hfam Gb
    split
    · rfl
    · rw [if_pos hv.1]

theorem ev_neg {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} (v : SV)
    (hv : keysB (fun x => decide (x < N + m)) v = true) :
    ev (hfam N m ii pp f (fun k => -h k)) v = ev (Gb N m ii pp e f h) (sig N (N + m) v) := by
  induction v with
  | nil => rfl
  | cons p l ih =>
    simp only [keysB, Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [ev, sig, ev, ih hv.2]
    congr 1
    split
    · rename_i h1
      have h1 : p.1 < N := Nat.blt_eq.mp h1
      simp only [hfam, Gb]
      rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left]
    · rename_i h1
      have h1 : ¬ p.1 < N := fun h2 => by rw [Nat.blt_eq.mpr h2] at h1; cases h1
      simp only [hfam, Gb]
      rw [if_neg h1, if_neg h1, if_pos hv.1, smul_neg, neg_smul]

theorem keysB_mono {q r : ℕ → Bool} (h : ∀ x, q x = true → r x = true) (v : SV)
    (hv : keysB q v = true) : keysB r v = true := by
  induction v with
  | nil => rfl
  | cons p l ih =>
    simp only [keysB, Bool.and_eq_true] at hv ⊢
    exact ⟨h _ hv.1, ih hv.2⟩

/-- weights on the whole family -/
def wt (N m : ℕ) (w : ℕ → ℕ → ℤ) (k a : ℕ) : ℤ :=
  if a < N then w k a else if a < N + m then 0
  else if a < N + m + N then - w k (a - (N + m)) else 0

/-- checks on the negative half -/
structure FChk (N m : ℕ) (c : ℕ → ℕ → ℤ) (ii pp ht : ℕ → ℕ) (A B : ℕ → Op) (w : ℕ → ℕ → ℤ) :
    Prop where
  H : HChk N m c ii pp ht A B w
  an : ∀ a < N, ∀ j < m, eqv (A j (N + m + a)) (sig N (N + m) (B j a)) = true
  bn : ∀ a < N, ∀ j < m, eqv (B j (N + m + a)) (sig N (N + m) (A j a)) = true
  bh : ∀ l < m, ∀ j < m, eqv (B j (N + l)) (h1_sw (c l j) (N + m + j)) = true
  ao : ∀ a, N + m + N ≤ a → ∀ j < m, A j a = []
  bo : ∀ a, N + m + N ≤ a → ∀ j < m, B j a = []

theorem full (K : Type) [Field K] [CharZero K] [LieAlgebra K 𝔤]
    {N m : ℕ} {c : ℕ → ℕ → ℤ} {ii pp ht : ℕ → ℕ} {A B : ℕ → Op} {w : ℕ → ℕ → ℤ}
    (F : FChk N m c ii pp ht A B w) {e f h : ℕ → 𝔤} (S : Sys m c e f h) :
    (∀ j < m, IsOp (Gb N m ii pp e f h) (A j) (e j)) ∧
    (∀ j < m, IsOp (Gb N m ii pp e f h) (B j) (f j)) ∧
    (∀ k < m, ∀ a, ⁅h k, Gb N m ii pp e f h a⁆ = wt N m w k a • Gb N m ii pp e f h a) := by
  have hmN := F.H.mN
  have hp : ∀ a < N, m ≤ a → pp a < a := by
    intro a ha hm
    have h3 := F.H.par a ha
    simp only [Nat.not_lt.mpr hm, decide_false, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h3
    exact h3.1.2
  obtain ⟨P1, P2, P3⟩ := half K F.H S (hfam1 (ii := ii) (pp := pp) hmN) (hfam2 hp) hfam3
  obtain ⟨M1, M2, M3⟩ := half K F.H S.symm (hfam1 (ii := ii) (pp := pp) hmN) (hfam2 hp) hfam3
  have kf : ∀ b < N, ∀ k < m, keysB (fun x => decide (x < N + m)) (B k b) = true := by
    intro b hb k hk
    refine keysB_mono ?_ _ (F.H.kf b hb k hk)
    intro x hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    omega
  have ke : ∀ b < N, ∀ k < m, keysB (fun x => decide (x < N + m)) (A k b) = true := by
    intro b hb k hk
    refine keysB_mono ?_ _ (F.H.ke b hb k hk)
    intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    omega
  have g1 : ∀ a < N, Gb N m ii pp e f h a = hfam N m ii pp e h a := by
    intro a ha; rw [Gb, hfam, if_pos ha, if_pos ha]
  have g2 : ∀ a < m, Gb N m ii pp e f h (N + a) = h a := by
    intro a ha; rw [Gb, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have g3 : ∀ a < N, Gb N m ii pp e f h (N + m + a) = hfam N m ii pp f (fun k => -h k) a := by
    intro a ha
    rw [Gb, hfam, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos ha,
      Nat.add_sub_cancel_left]
  have g4 : ∀ a, N + m + N ≤ a → Gb N m ii pp e f h a = 0 := by
    intro a ha
    rw [Gb, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have cs : ∀ a, a < N ∨ (∃ l < m, a = N + l) ∨ (∃ b < N, a = N + m + b) ∨ N + m + N ≤ a := by
    intro a
    by_cases h1 : a < N
    · exact Or.inl h1
    by_cases h2 : a < N + m
    · exact Or.inr (Or.inl ⟨a - N, by omega, by omega⟩)
    by_cases h3 : a < N + m + N
    · exact Or.inr (Or.inr (Or.inl ⟨a - (N + m), by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  refine ⟨?_, ?_, ?_⟩
  · intro j hj a
    rcases cs a with ha | ⟨l, hl, rfl⟩ | ⟨b, hb, rfl⟩ | ha
    · rw [g1 a ha, P3 a (by omega) j hj, ev_pos _ (ke a ha j hj)]
    · rw [ev_eq_of_eqv _ (F.H.eh l hl j hj), ev_sw, g2 l hl, ← lie_skew, S.he l hl j hj]
      rw [neg_smul]
      rw [g1 j (by omega), hfam1 hmN j hj]
    · rw [g3 b hb, M1 b hb j hj, ev_neg _ (kf b hb j hj), ev_eq_of_eqv _ (F.an b hb j hj)]
    · rw [g4 a ha, F.ao a ha j hj, lie_zero]; rfl
  · intro j hj a
    rcases cs a with ha | ⟨l, hl, rfl⟩ | ⟨b, hb, rfl⟩ | ha
    · rw [g1 a ha, P1 a ha j hj, ev_pos _ (kf a ha j hj)]
    · rw [ev_eq_of_eqv _ (F.bh l hl j hj), ev_sw, g2 l hl, ← lie_skew, S.hf l hl j hj]
      rw [neg_neg]
      rw [g3 j (by omega), hfam1 hmN j hj]
    · rw [g3 b hb, M3 b (by omega) j hj, ev_neg _ (ke b hb j hj), ev_eq_of_eqv _ (F.bn b hb j hj)]
    · rw [g4 a ha, F.bo a ha j hj, lie_zero]; rfl
  · intro k hk a
    rcases cs a with ha | ⟨l, hl, rfl⟩ | ⟨b, hb, rfl⟩ | ha
    · rw [g1 a ha, P2 a ha k hk, wt, if_pos ha]
    · rw [g2 l hl, S.hh k hk l hl, wt, if_neg (by omega), if_pos (by omega), zero_smul]
    · have := M2 b hb k hk
      rw [neg_lie] at this
      rw [g3 b hb, wt, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left, neg_smul, ← this, neg_neg]
    · rw [g4 a ha, lie_zero, smul_zero]

theorem Gb_e {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} (hm : m ≤ N) {a : ℕ} (ha : a < m) :
    Gb N m ii pp e f h a = e a := by
  rw [Gb, if_pos (by omega), mkE, if_pos ha]

theorem Gb_h {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} {a : ℕ} (ha : a < m) :
    Gb N m ii pp e f h (N + a) = h a := by
  rw [Gb, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem Gb_f {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} (hm : m ≤ N) {a : ℕ} (ha : a < m) :
    Gb N m ii pp e f h (N + m + a) = f a := by
  rw [Gb, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
    mkE, if_pos ha]

theorem Gb_o {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} {a : ℕ} (ha : N + m + N ≤ a) :
    Gb N m ii pp e f h a = 0 := by
  rw [Gb, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem Gb_re {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} (hp : ∀ a < N, m ≤ a → pp a < a)
    {a : ℕ} (ha : a < N) (hm : m ≤ a) :
    Gb N m ii pp e f h a = ⁅e (ii a), Gb N m ii pp e f h (pp a)⁆ := by
  have := hp a ha hm
  rw [Gb, if_pos ha, mkE, if_neg (by omega), Gb, if_pos (by omega),
    mkE_st hp a (pp a + 1) (pp a) (by omega) (by omega) (by omega)]

theorem Gb_rf {N m : ℕ} {ii pp : ℕ → ℕ} {e f h : ℕ → 𝔤} (hp : ∀ a < N, m ≤ a → pp a < a)
    {a : ℕ} (ha : a < N) (hm : m ≤ a) :
    Gb N m ii pp e f h (N + m + a) = ⁅f (ii a), Gb N m ii pp e f h (N + m + pp a)⁆ := by
  have := hp a ha hm
  rw [Gb, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
    mkE, if_neg (by omega), Gb, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, mkE_st hp a (pp a + 1) (pp a) (by omega) (by omega) (by omega)]

/-- one step to a smaller index, for the proof that the root vectors do not vanish -/
def nxt (N m : ℕ) (ii nb : ℕ → ℕ) (A B : ℕ → Op) (a : ℕ) : SV :=
  if a < m then ap (A (nb a)) (B a a) else if a < N then B (ii a) a
  else if a < N + m then A (a - N) a
  else if a < N + m + m then ap (A (a - (N + m))) (A (a - (N + m)) a)
  else A (ii (a - (N + m))) a

def h1_stp (a : ℕ) : SV → Bool
  | [p] => decide (p.1 < a) && decide (p.2 ≠ 0)
  | _ => false

theorem nonz (K : Type) [Field K] [CharZero K] [LieAlgebra K 𝔤] {N m n : ℕ} {ii nb : ℕ → ℕ}
    {A B : ℕ → Op} {e f : ℕ → 𝔤} {G : ℕ → 𝔤}
    (hA : ∀ j < m, IsOp G (A j) (e j)) (hB : ∀ j < m, IsOp G (B j) (f j))
    (hn : n = N + m + N) (hi : ∀ a < N, m ≤ a → ii a < m) (hb : ∀ a < m, nb a < m)
    (hs : ∀ a < n, (decide (a = 0) || h1_stp a (nxt N m ii nb A B a)) = true) (h0 : G 0 ≠ 0) :
    ∀ a < n, G a ≠ 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha hz
    by_cases ha0 : a = 0
    · subst ha0; exact h0 hz
    have h1 := hs a ha
    simp only [ha0, decide_false, Bool.false_or] at h1
    have h2 : ev G (nxt N m ii nb A B a) = 0 := by
      unfold nxt
      split
      · rename_i h
        rw [← (hA _ (hb a h)).ap, ← hB a h a, hz, lie_zero, lie_zero]
      split
      · rw [← hB _ (hi a (by omega) (by omega)) a, hz, lie_zero]
      split
      · rw [← hA _ (by omega) a, hz, lie_zero]
      split
      · rw [← (hA _ (by omega)).ap, ← hA _ (by omega) a, hz, lie_zero, lie_zero]
      · rw [← hA _ (hi _ (by omega) (by omega)) a, hz, lie_zero]
    revert h1 h2
    generalize nxt N m ii nb A B a = v
    intro h1 h2
    match v, h1 with
    | [p], h1 =>
      simp only [h1_stp, Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [ev, add_zero] at h2
      exact ih p.1 h1.1 (by omega) (zsmul_z K h1.2 h2)

def sumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, t => t n + sumZ n t

theorem sum_eig (n : ℕ) (t : ℕ → ℤ) (h : ℕ → 𝔤) (μ : ℕ → ℤ) (x : 𝔤)
    (hh : ∀ k < n, ⁅h k, x⁆ = μ k • x) :
    ⁅∑ k ∈ Finset.range n, t k • h k, x⁆ = sumZ n (fun k => t k * μ k) • x := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_lie, ih (fun k hk => hh k (by omega)), zsmul_lie,
      hh n (by omega), sumZ, add_smul, mul_smul, add_comm]

/-- data for the proof of linear independence -/
structure IChk (N m : ℕ) (c ci : ℕ → ℕ → ℤ) (w : ℕ → ℕ → ℤ) (t : ℕ → ℤ) (inv : ℤ → ℕ) : Prop where
  ci : ∀ l < m, ∀ k < m, sumZ m (fun j => c l j * ci j k) = if l = k then 1 else 0
  iv : ∀ a < N + m + N, (decide (N ≤ a) && decide (a < N + m) ||
    decide (inv (sumZ m (fun k => t k * wt N m w k a)) = a) &&
    decide (sumZ m (fun k => t k * wt N m w k a) ≠ 0)) = true

theorem sumZ_eq (n : ℕ) (t : ℕ → ℤ) : sumZ n t = ∑ k ∈ Finset.range n, t k := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [Finset.sum_range_succ, sumZ, ih, add_comm]

theorem indep (K : Type) [Field K] [CharZero K] [LieAlgebra K 𝔤] {N m n : ℕ}
    {c ci : ℕ → ℕ → ℤ} {w : ℕ → ℕ → ℤ} {t : ℕ → ℤ} {inv : ℤ → ℕ} {e h : ℕ → 𝔤} {G : ℕ → 𝔤}
    (I : IChk N m c ci w t inv) (hn : n = N + m + N)
    (hw : ∀ k < m, ∀ a, ⁅h k, G a⁆ = wt N m w k a • G a)
    (hh : ∀ k < m, G (N + k) = h k) (he : ∀ i < m, ∀ j < m, ⁅h i, e j⁆ = c i j • e j)
    (e0 : ∀ j < m, e j ≠ 0) (hz : ∀ a < n, G a ≠ 0) :
    LinearIndependent K (fun a : Fin n => G a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let R (a : Fin n) : Prop := N ≤ a.1 ∧ a.1 < N + m
  let lam (a : ℕ) : ℤ := sumZ m (fun k => t k * wt N m w k a)
  let X : 𝔤 := ∑ k ∈ Finset.range m, t k • h k
  have hX : ∀ a, ⁅X, G a⁆ = lam a • G a := fun a => sum_eig m t h _ _ (fun k hk => hw k hk a)
  let z : 𝔤 := ∑ a : Fin n, if R a then g a • G a else 0
  have hXz : ⁅X, z⁆ = 0 := by
    simp only [z, lie_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    split
    · rename_i hR
      have : lam a = 0 := by
        simp only [lam, sumZ_eq]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [wt, if_neg (by have := hR.1; omega), if_pos hR.2, mul_zero]
      rw [lie_smul, hX, this, zero_smul, smul_zero]
    · rw [lie_zero]
  have iv : ∀ a : Fin n, ¬ R a → inv (lam a) = a ∧ lam a ≠ 0 := by
    intro a ha
    have h1 := I.iv a (by omega)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.resolve_left ha
  let v : Option {a : Fin n // ¬ R a} → 𝔤 := fun o => o.elim z (fun a => G a.1)
  let μ : Option {a : Fin n // ¬ R a} → K := fun o => o.elim 0 (fun a => (lam a.1 : K))
  have ev1 : ∀ a : {a : Fin n // ¬ R a},
      (LieAlgebra.ad K 𝔤 X).HasEigenvector (lam a.1 : K) (G a.1) := by
    intro a
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hz _ a.1.2⟩
    rw [LieAlgebra.ad_apply, hX, Int.cast_smul_eq_zsmul]
  have inj1 : Function.Injective (fun a : {a : Fin n // ¬ R a} => (lam a.1 : K)) := by
    intro a b hab
    have h1 : lam a.1 = lam b.1 := Int.cast_injective hab
    apply Subtype.ext; apply Fin.ext
    rw [← (iv a.1 a.2).1, ← (iv b.1 b.2).1, h1]
  have split1 : z + ∑ a : {a : Fin n // ¬ R a}, g a.1 • G a.1 = 0 := by
    rw [← hg, ← Finset.sum_subtype (Finset.univ.filter (fun a => ¬ R a)) (by simp)
      (fun a : Fin n => g a • G a), Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : R a <;> simp [h]
  have z0 : z = 0 := by
    by_contra hz0
    have hv : LinearIndependent K v := by
      refine Module.End.eigenvectors_linearIndependent' (LieAlgebra.ad K 𝔤 X) μ ?_ v ?_
      · rintro (_ | a) (_ | b) hab
        · rfl
        · exact absurd (Int.cast_eq_zero.mp (Eq.symm hab)) (iv b.1 b.2).2
        · exact absurd (Int.cast_eq_zero.mp hab) (iv a.1 a.2).2
        · exact congrArg some (inj1 hab)
      · rintro (_ | a)
        · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hz0⟩
          change ⁅X, z⁆ = (0 : K) • z
          rw [hXz, zero_smul]
        · exact ev1 a
    have h1 := Fintype.linearIndependent_iff.mp hv (fun o => o.elim 1 (fun a => g a.1)) (by
      rw [Fintype.sum_option]
      simpa [v] using split1) none
    exact one_ne_zero h1
  have r0 : ∀ a : Fin n, ¬ R a → g a = 0 := by
    intro a ha
    have hv := Module.End.eigenvectors_linearIndependent' (LieAlgebra.ad K 𝔤 X) _ inj1 _ ev1
    rw [z0, zero_add] at split1
    exact Fintype.linearIndependent_iff.mp hv (fun a => g a.1) split1 ⟨a, ha⟩
  have s0 : ∀ j < m, ∑ a : Fin n, (if R a then g a * (c (a - N) j : K) else 0) = 0 := by
    intro j hj
    have h1 : (∑ a : Fin n, (if R a then g a * (c (a - N) j : K) else 0)) • e j = ⁅z, e j⁆ := by
      simp only [z, sum_lie, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split
      · rename_i hR
        have h2 : G a = h (a - N) := by
          rw [← hh _ (by have := hR.1; have := hR.2; omega)]
          congr 1; have := hR.1; omega
        rw [smul_lie, h2, he _ (by have := hR.1; have := hR.2; omega) j hj, mul_smul,
          Int.cast_smul_eq_zsmul]
      · rw [zero_smul, zero_lie]
    rw [z0, zero_lie] at h1
    exact (smul_eq_zero.mp h1).resolve_right (e0 j hj)
  intro b
  by_cases hb : R b
  · have hb1 := hb.1
    have hb2 := hb.2
    have h1 : ∑ j ∈ Finset.range m, (∑ a : Fin n, (if R a then g a * (c (a - N) j : K) else 0)) *
        (ci j (b - N) : K) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [s0 j (Finset.mem_range.mp hj), zero_mul]
    simp only [Finset.sum_mul] at h1
    rw [Finset.sum_comm] at h1
    rw [Finset.sum_eq_single b] at h1
    · rw [← h1]
      have h2 := I.ci (b - N) (by omega) (b - N) (by omega)
      rw [if_pos rfl, sumZ_eq] at h2
      have h3 : (∑ j ∈ Finset.range m, (c (b - N) j : K) * (ci j (b - N) : K)) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → K) h2
      simp only [if_pos hb, mul_assoc]
      rw [← Finset.mul_sum, h3, mul_one]
    · intro a _ hab
      by_cases ha : R a
      · have ha1 := ha.1
        have ha2 := ha.2
        have h2 := I.ci (a - N) (by omega) (b - N) (by omega)
        rw [if_neg (by intro h; apply hab; apply Fin.ext; omega), sumZ_eq] at h2
        have h3 : (∑ j ∈ Finset.range m, (c (a - N) j : K) * (ci j (b - N) : K)) = 0 := by
          exact_mod_cast congrArg (Int.cast : ℤ → K) h2
        simp only [if_pos ha, mul_assoc]
        rw [← Finset.mul_sum, h3, mul_zero]
      · simp [ha]
    · simp
  · exact r0 b hb
end tab

theorem serre0 (K : Type) [Field K] [CharZero K] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra K 𝔤]
    {e f h z : 𝔤} {c : ℤ} (hef : ⁅f, e⁆ = -h) (he : ⁅h, e⁆ = (2:ℤ) • e)
    (hf : ⁅f, z⁆ = 0) (hz : ⁅h, z⁆ = c • z) (hc : c ≤ 0)
    (hn : ∀ x, ∃ r, adPower e r x = 0) : adPower e (1 - c).toNat z = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, c = -r := ⟨(-c).toNat, by omega⟩
  have h1 : (1 - c).toNat = r + 1 := by omega
  rw [h1]
  obtain ⟨s, hs⟩ := hn (adPower e (r + 1) z)
  refine sl2_zero K hef he (z := adPower e (r + 1) z) ?_ (sl2_h he hz (r + 1)) ?_ s hs
  · rw [sl2_f hef he hf hz, hr]; simp
  · rw [hr]; push_cast; omega

section rep
variable (K : Type) [Field K]

/-- commutator bracket on the operators of the representation -/
noncomputable instance h1_lieRing : LieRing (Module.End K (ℕ →₀ K)) := LieRing.ofAssociativeRing

theorem h1_lie (f g : Module.End K (ℕ →₀ K)) : ⁅f, g⁆ = f * g - g * f := rfl

/-- the standard basis -/
noncomputable def G0 (a : ℕ) : ℕ →₀ K := Finsupp.single a 1

/-- the linear operator given by a table -/
noncomputable def opr (M : Op) : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K (fun a => ev (G0 K) (M a))

theorem opr_G0 (M : Op) (a : ℕ) : opr K M (G0 K a) = ev (G0 K) (M a) := by
  simp [opr, G0]

theorem opr_ev (M : Op) (v : SV) : opr K M (ev (G0 K) v) = ev (G0 K) (ap M v) := by
  induction v with
  | nil => simp [ev, ap]
  | cons p l ih => simp only [ev, ap, ev_addS, map_add, map_zsmul, ih, opr_G0]

/-- the diagonal operator -/
noncomputable def dia (μ : ℕ → ℤ) : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K (fun a => μ a • G0 K a)

theorem dia_G0 (μ : ℕ → ℤ) (a : ℕ) : dia K μ (G0 K a) = μ a • G0 K a := by
  simp [dia, G0]

theorem dia_ev (μ : ℕ → ℤ) (d : ℤ) (v : SV) (hv : keysB (fun x => decide (μ x = d)) v = true) :
    dia K μ (ev (G0 K) v) = d • ev (G0 K) v := by
  induction v with
  | nil => simp [ev]
  | cons p l ih =>
    simp only [keysB, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [ev, map_add, map_zsmul, ih hv.2, dia_G0, hv.1, smul_add]
    rw [smul_comm]

theorem end_ext {f g : Module.End K (ℕ →₀ K)} (h : ∀ a, f (G0 K a) = g (G0 K a)) : f = g := by
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext_ring
  exact h a

theorem end_nil {f : Module.End K (ℕ →₀ K)} (h : IsNilpotent f) (x : Module.End K (ℕ →₀ K)) :
    ∃ r, adPower f r x = 0 := by
  obtain ⟨r, hr⟩ : IsNilpotent (LieAlgebra.ad K (Module.End K (ℕ →₀ K)) f) :=
    LieAlgebra.ad_nilpotent_of_nilpotent h
  exact ⟨r, by rw [adPower_eq K, hr]; rfl⟩

/-- checks for the adjoint representation -/
structure RChk (N m : ℕ) (c : ℕ → ℕ → ℤ) (A B : ℕ → Op) (w : ℕ → ℕ → ℤ) : Prop where
  cn : ∀ i < m, ∀ j < m, (decide (i = j) || decide (c i j ≤ 0)) = true
  ka : ∀ a < N + m + N, ∀ j < m, ∀ i < m,
    keysB (fun x => decide (wt N m w i x = c i j + wt N m w i a)) (A j a) = true
  kb : ∀ a < N + m + N, ∀ j < m, ∀ i < m,
    keysB (fun x => decide (wt N m w i x = - c i j + wt N m w i a)) (B j a) = true
  cm : ∀ b < m + N, ∀ i < m, ∀ j < m, eqv (dl j i (N + b) (wt N m w j (N + b))
    (ap (A i) (B j (N + b)))) (ap (B j) (A i (N + b))) = true
  na : ∀ a < N + m + N, ∀ j < m, isNil (ap (A j) (ap (A j) (ap (A j) (A j a)))) = true
  nb : ∀ a < N + m + N, ∀ j < m, isNil (ap (B j) (ap (B j) (ap (B j) (B j a)))) = true

theorem isNil_spec {v : SV} (h : isNil v = true) : v = [] := by
  cases v with
  | nil => rfl
  | cons p l => simp [isNil] at h

/-- the generators as operators -/
noncomputable def rgen (N m : ℕ) (A B : ℕ → Op) (w : ℕ → ℕ → ℤ) (s : Fin 3) (j : ℕ) :
    Module.End K (ℕ →₀ K) :=
  match s with
  | 0 => opr K (A j)
  | 1 => opr K (B j)
  | 2 => dia K (wt N m w j)

theorem gen_ne [CharZero K] {N m : ℕ} (C : Fin m → Fin m → ℤ) {c : ℕ → ℕ → ℤ}
    (hC : ∀ i j : Fin m, C i j = c i j) {ii pp ht : ℕ → ℕ} {A B : ℕ → Op} {w : ℕ → ℕ → ℤ}
    (F : FChk N m c ii pp ht A B w) (R : RChk N m c A B w) (hm : 0 < m) :
    gen K C 0 0 ≠ 0 := by
  let φ : FreeLieAlgebra K (Fin 3 × Fin m) →ₗ⁅K⁆ Module.End K (ℕ →₀ K) :=
    FreeLieAlgebra.lift K (fun p => rgen K N m A B w p.1 p.2)
  have hφ : ∀ s (j : Fin m), φ (FreeLieAlgebra.of K (s, j)) = rgen K N m A B w s j :=
    fun s j => FreeLieAlgebra.lift_of_apply _ _
  have lt : ∀ a, a < N ∨ (∃ b < m + N, a = N + b) ∨ N + m + N ≤ a := by
    intro a
    by_cases h1 : a < N
    · exact Or.inl h1
    by_cases h2 : a < N + m + N
    · exact Or.inr (Or.inl ⟨a - N, by omega, by omega⟩)
    · exact Or.inr (Or.inr (by omega))
  have wo : ∀ a, N + m + N ≤ a → ∀ i, wt N m w i a = 0 := by
    intro a ha i
    rw [wt, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hh : ∀ i j, ⁅dia K (wt N m w i), dia K (wt N m w j)⁆ = 0 := by
    intro i j
    apply end_ext
    intro a
    rw [h1_lie]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, dia_G0, map_zsmul, LinearMap.zero_apply]
    rw [smul_comm, sub_self]
  have he : ∀ i < m, ∀ j < m, ⁅dia K (wt N m w i), opr K (A j)⁆ = c i j • opr K (A j) := by
    intro i hi j hj
    apply end_ext
    intro a
    rw [h1_lie]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, dia_G0, opr_G0, map_zsmul,
      LinearMap.smul_apply]
    by_cases ha : a < N + m + N
    · rw [dia_ev K _ _ _ (R.ka a ha j hj i hi), add_smul, add_sub_cancel_right]
    · rw [F.ao a (by omega) j hj]; simp [ev]
  have hf : ∀ i < m, ∀ j < m, ⁅dia K (wt N m w i), opr K (B j)⁆ = -(c i j • opr K (B j)) := by
    intro i hi j hj
    apply end_ext
    intro a
    rw [h1_lie]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, dia_G0, opr_G0, map_zsmul,
      LinearMap.smul_apply, LinearMap.neg_apply]
    by_cases ha : a < N + m + N
    · rw [dia_ev K _ _ _ (R.kb a ha j hj i hi), add_smul, add_sub_cancel_right, neg_smul]
    · rw [F.bo a (by omega) j hj]; simp [ev]
  have ef : ∀ i < m, ∀ j < m, ⁅opr K (A i), opr K (B j)⁆ =
      if i = j then dia K (wt N m w i) else 0 := by
    intro i hi j hj
    apply end_ext
    intro a
    rw [h1_lie]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, opr_G0, opr_ev]
    have key : a < N + m + N → eqv (dl j i a (wt N m w j a) (ap (A i) (B j a)))
        (ap (B j) (A i a)) = true := by
      intro ha
      rcases lt a with h | ⟨b, hb, rfl⟩ | h
      · have := F.H.id a h i hi j hj
        rwa [wt, if_pos h]
      · exact R.cm b hb i hi j hj
      · omega
    by_cases ha : a < N + m + N
    · rw [← ev_eq_of_eqv _ (key ha), ev_dl]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl, dia_G0]; abel
      · rw [if_neg hij, if_neg (Ne.symm hij)]; simp
    · rw [F.ao a (by omega) i hi, F.bo a (by omega) j hj]
      split
      · rw [dia_G0, wo a (by omega)]; simp [ev, ap]
      · simp [ev, ap]
  have fe : ∀ i < m, ∀ j < m, ⁅opr K (B i), opr K (A j)⁆ =
      if i = j then -dia K (wt N m w i) else 0 := by
    intro i hi j hj
    rw [← lie_skew, ef j hj i hi]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), neg_zero]
  have nA : ∀ j < m, IsNilpotent (opr K (A j)) := by
    intro j hj
    refine ⟨4, end_ext K fun a => ?_⟩
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, opr_G0, opr_ev]
    by_cases ha : a < N + m + N
    · rw [isNil_spec (R.na a ha j hj)]; rfl
    · rw [F.ao a (by omega) j hj]; rfl
  have nB : ∀ j < m, IsNilpotent (opr K (B j)) := by
    intro j hj
    refine ⟨4, end_ext K fun a => ?_⟩
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, opr_G0, opr_ev]
    by_cases ha : a < N + m + N
    · rw [isNil_spec (R.nb a ha j hj)]; rfl
    · rw [F.bo a (by omega) j hj]; rfl
  have cn : ∀ i < m, ∀ j < m, i ≠ j → c i j ≤ 0 := by
    intro i hi j hj hij
    have := R.cn i hi j hj
    simpa [hij] using this
  have rel : ∀ r ∈ relations K C, φ r = 0 := by
    rintro r ⟨i, j, h | h | h | h | ⟨hij, h | h⟩⟩
    · rw [h, LieHom.map_lie, hφ, hφ]; exact hh i j
    · rw [h, map_sub, map_zsmul, LieHom.map_lie, hφ, hφ, hC]
      exact sub_eq_zero.mpr (he i i.2 j j.2)
    · rw [h, map_add, map_zsmul, LieHom.map_lie, hφ, hφ, hC]
      exact add_eq_zero_iff_eq_neg.mpr (hf i i.2 j j.2)
    · rw [h, map_sub, LieHom.map_lie, hφ, hφ, sub_eq_zero]
      refine (ef i i.2 j j.2).trans ?_
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl, hφ]; rfl
      · rw [if_neg h, if_neg (fun h1 => h (Fin.ext h1)), map_zero]
    · have hij' : i.1 ≠ j.1 := fun h1 => hij (Fin.ext h1)
      rw [h, map_adPower, hφ, hφ, hC]
      refine serre0 K (f := opr K (B i)) (h := dia K (wt N m w i)) ?_ ?_ ?_ ?_
        (cn i i.2 j j.2 hij') (end_nil K (nA i i.2))
      · exact (fe i i.2 i i.2).trans (if_pos rfl)
      · exact (he i i.2 i i.2).trans (by rw [F.H.c2 i i.2]; rfl)
      · exact (fe i i.2 j j.2).trans (if_neg hij')
      · exact he i i.2 j j.2
    · have hij' : i.1 ≠ j.1 := fun h1 => hij (Fin.ext h1)
      rw [h, map_adPower, hφ, hφ, hC]
      refine serre0 K (f := opr K (A i)) (h := -dia K (wt N m w i)) ?_ ?_ ?_ ?_
        (cn i i.2 j j.2 hij') (end_nil K (nB i i.2))
      · rw [neg_neg]; exact (ef i i.2 i i.2).trans (if_pos rfl)
      · rw [neg_lie]
        refine (congrArg Neg.neg (hf i i.2 i i.2)).trans ?_
        rw [neg_neg, F.H.c2 i i.2]; rfl
      · exact (ef i i.2 j j.2).trans (if_neg hij')
      · rw [neg_lie]
        exact (congrArg Neg.neg (hf i i.2 j j.2)).trans (neg_neg _)
  intro h0
  rw [gen, dif_pos hm] at h0
  have h1 := LieSubmodule.Quotient.mk_eq_zero'.mp h0
  have h2 : LieSubmodule.lieSpan K (FreeLieAlgebra K (Fin 3 × Fin m)) (relations K C) ≤ φ.ker :=
    LieSubmodule.lieSpan_le.mpr (fun r hr => LieHom.mem_ker.mpr (rel r hr))
  have h3 := LieHom.mem_ker.mp (h2 h1)
  rw [hφ] at h3
  have h4 : opr K (A 0) (G0 K (N + 0)) = 0 := by
    change rgen K N m A B w 0 0 (G0 K (N + 0)) = 0
    rw [h3]; rfl
  rw [opr_G0, ev_eq_of_eqv _ (F.H.eh 0 hm 0 hm), ev_sw, F.H.c2 0 hm] at h4
  simp [G0] at h4
end rep

section conclude
variable (K : Type) [Field K] {m : ℕ} (C : Fin m → Fin m → ℤ)

theorem gen_span2 {c : ℕ → ℕ → ℤ} (S : Sys m c (gen K C 0) (gen K C 1) (gen K C 2))
    (T : LieSubalgebra K (SplitLie K C))
    (h : ∀ j < m, gen K C 0 j ∈ T ∧ gen K C 1 j ∈ T) : T = ⊤ := by
  apply gen_span
  intro s j hj
  match s with
  | 0 => exact (h j hj).1
  | 1 => exact (h j hj).2
  | 2 =>
    have h1 := T.lie_mem (h j hj).1 (h j hj).2
    rwa [S.ef j hj j hj, if_pos rfl] at h1

theorem h1_ev_mem {V : Type} [AddCommGroup V] [Module K V] (W : Submodule K V) {G : ℕ → V}
    (h : ∀ a, G a ∈ W) (v : SV) : ev G v ∈ W := by
  induction v with
  | nil => exact W.zero_mem
  | cons p l ih => exact W.add_mem (W.toAddSubgroup.zsmul_mem (h _) _) ih

theorem span_top {𝔤 : Type} [LieRing 𝔤] [LieAlgebra K 𝔤] {m : ℕ} {e f : ℕ → 𝔤}
    (S : ∀ T : LieSubalgebra K 𝔤, (∀ j < m, e j ∈ T ∧ f j ∈ T) → T = ⊤) {n : ℕ}
    {G : ℕ → 𝔤} {A B : ℕ → Op} (hA : ∀ j < m, IsOp G (A j) (e j))
    (hB : ∀ j < m, IsOp G (B j) (f j)) (h0 : ∀ a, n ≤ a → G a = 0)
    (he : ∀ j < m, ∃ a, e j = G a) (hf : ∀ j < m, ∃ a, f j = G a) :
    Submodule.span K (Set.range fun a : Fin n => G a) = ⊤ := by
  let W := Submodule.span K (Set.range fun a : Fin n => G a)
  have hG : ∀ a, G a ∈ W := by
    intro a
    by_cases ha : a < n
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · rw [h0 a (by omega)]; exact W.zero_mem
  have st : ∀ (M : Op) (x : 𝔤), IsOp G M x → ∀ y ∈ W, ⁅x, y⁆ ∈ W := by
    intro M x hM y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; rw [hM a]; exact h1_ev_mem K W hG _
    | zero => rw [lie_zero]; exact W.zero_mem
    | add y z _ _ h1 h2 => rw [lie_add]; exact W.add_mem h1 h2
    | smul r y _ h1 => rw [lie_smul]; exact W.smul_mem r h1
  let N : LieSubalgebra K (𝔤) :=
    { carrier := {x | ∀ y ∈ W, ⁅x, y⁆ ∈ W}
      add_mem' := fun {a b} ha hb y hy => by rw [add_lie]; exact W.add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y _ => by rw [zero_lie]; exact W.zero_mem
      smul_mem' := fun r a ha y hy => by rw [smul_lie]; exact W.smul_mem r (ha y hy)
      lie_mem' := fun {a b} ha hb y hy => by
        rw [lie_lie]; exact W.sub_mem (ha _ (hb y hy)) (hb _ (ha y hy)) }
  have hN : N = ⊤ := S N (fun j hj => ⟨st _ _ (hA j hj), st _ _ (hB j hj)⟩)
  let T : LieSubalgebra K (𝔤) :=
    { W with
      lie_mem' := fun {a b} _ hb => by
        have : a ∈ N := by rw [hN]; trivial
        exact this b hb }
  have hT : T = ⊤ := by
    refine S T fun j hj => ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := he j hj; rw [ha]; exact hG a
    · obtain ⟨a, ha⟩ := hf j hj; rw [ha]; exact hG a
  rw [eq_top_iff]
  intro x _
  have : x ∈ T := by rw [hT]; trivial
  exact this

/-- the operator of a bracket -/
theorem comm_op {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} {M M' R : Op} {x y : 𝔤}
    (hx : IsOp G M x) (hy : IsOp G M' y) (n : ℕ) (h0 : ∀ a, n ≤ a → G a = 0)
    (hR : ∀ a, n ≤ a → R a = [])
    (h : ∀ a < n, eqv (R a) (addS (-1) (ap M' (M a)) (ap M (M' a))) = true) :
    IsOp G R ⁅x, y⁆ := by
  intro a
  by_cases ha : a < n
  · rw [ev_eq_of_eqv _ (h a ha), ev_addS, lie_lie, hx a, hy a, hx.ap, hy.ap]
    simp only [neg_smul, one_smul]; abel
  · rw [h0 a (by omega), hR a (by omega), lie_zero]; rfl

theorem isOp_congr {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} {M R : Op} {x : 𝔤}
    (hx : IsOp G M x) (n : ℕ) (h0 : ∀ a, n ≤ a → G a = 0) (hR : ∀ a, n ≤ a → R a = [])
    (h : ∀ a < n, eqv (R a) (M a) = true) : IsOp G R x := by
  intro a
  by_cases ha : a < n
  · rw [ev_eq_of_eqv _ (h a ha), hx a]
  · rw [h0 a (by omega), hR a (by omega), lie_zero]; rfl

/-- depth bound of a tree -/
def _root_.OMA.E8.BT.dep : BT → ℕ → Bool
  | .n _ _, 0 => false
  | .n x y, d + 1 => x.dep d && y.dep d
  | _, _ => true

theorem _root_.OMA.E8.BT.get_big (t : BT) : ∀ d a, t.dep d = true → 2 ^ d ≤ a → t.get a = [] := by
  induction t with
  | e => intro _ _ _ _; rfl
  | l v =>
    intro d a _ ha
    have : 0 < 2 ^ d := by positivity
    cases a with
    | zero => omega
    | succ a => rfl
  | n x y hx hy =>
    intro d a hd ha
    cases d with
    | zero => simp [BT.dep] at hd
    | succ d =>
      simp only [BT.dep, Bool.and_eq_true] at hd
      rw [BT.get]
      split
      · exact hx d _ hd.1 (by omega)
      · exact hy d _ hd.2 (by omega)

theorem get_out {t : BT} {n d : ℕ} (h1 : t.dep d = true) 
    (h2 : allB (2 ^ d - n) (fun a => isNil (t.get (n + a))) = true) : ∀ a, n ≤ a → t.get a = [] := by
  intro a ha
  by_cases h : 2 ^ d ≤ a
  · exact t.get_big d a h1 h
  · have := isNil_spec (allB_spec h2 (a - n) (by omega))
    rwa [Nat.add_sub_cancel' ha] at this

def nthB : List BT → ℕ → BT
  | [], _ => .e
  | t :: _, 0 => t
  | _ :: l, j + 1 => nthB l j

def key1 : SV → ℕ
  | p :: _ => p.1
  | _ => 0
def key2 : SV → ℕ
  | _ :: p :: _ => p.1
  | _ => 0
def key3 : SV → ℕ
  | _ :: _ :: p :: _ => p.1
  | _ => 0
end conclude

section checks
variable {N m : ℕ} {c : ℕ → ℕ → ℤ} {ii pp ht : ℕ → ℕ} {A B : ℕ → Op} {w : ℕ → ℕ → ℤ}

theorem mkH (h0 : m ≤ N) (h1 : allB m (fun k => decide (c k k = 2)) = true)
    (h2 : allB N (fun a => decide (a < m) ||
      (decide (ii a < m) && decide (pp a < a) && decide (ht a = ht (pp a) + 1))) = true)
    (h3 : allB N (fun a => allB m (fun k => if a < m then decide (w k a = c k a)
      else decide (w k a = c k (ii a) + w k (pp a)))) = true)
    (h4 : allB N (fun a => allB m (fun k =>
      if a < m then eqv (B k a) (if k = a then [(N + a, -1)] else [])
      else eqv (B k a) (dl k (ii a) (pp a) (w k (pp a)) (ap (A (ii a)) (B k (pp a)))))) = true)
    (h5 : allB N (fun b => allB m (fun k =>
      keysB (fun x => (decide (x < N) && decide (ht x + 1 = ht b)) ||
        (decide (N ≤ x) && decide (x < N + m))) (B k b))) = true)
    (h6 : allB N (fun b => allB m (fun k =>
      keysB (fun x => decide (x < N) && decide (ht x = ht b + 1) &&
        allB m (fun l => decide (w l x = c l k + w l b))) (A k b))) = true)
    (h7 : allB m (fun l => allB m (fun j => eqv (A j (N + l)) (h1_sw (- c l j) j))) = true)
    (h8 : allB N (fun b => allB m (fun j => allB m (fun k =>
      eqv (dl k j b (w k b) (ap (A j) (B k b))) (ap (B k) (A j b))))) = true)
    (h9 : allB N (fun b => allB m (fun j => anyB m (fun k => decide (0 < w k b + c k j)))) = true) :
    HChk N m c ii pp ht A B w where
  mN := h0
  c2 k hk := of_decide_eq_true (allB_spec h1 k hk)
  par a ha := allB_spec h2 a ha
  wa a ha k hk := allB_spec (allB_spec h3 a ha) k hk
  fa a ha k hk := allB_spec (allB_spec h4 a ha) k hk
  kf a ha k hk := allB_spec (allB_spec h5 a ha) k hk
  ke a ha k hk := allB_spec (allB_spec h6 a ha) k hk
  eh a ha k hk := allB_spec (allB_spec h7 a ha) k hk
  id a ha j hj k hk := allB_spec (allB_spec (allB_spec h8 a ha) j hj) k hk
  pos a ha k hk := allB_spec (allB_spec h9 a ha) k hk

theorem mkF (H : HChk N m c ii pp ht A B w)
    (h1 : allB N (fun a => allB m (fun j =>
      eqv (A j (N + m + a)) (sig N (N + m) (B j a)))) = true)
    (h2 : allB N (fun a => allB m (fun j =>
      eqv (B j (N + m + a)) (sig N (N + m) (A j a)))) = true)
    (h3 : allB m (fun l => allB m (fun j => eqv (B j (N + l)) (h1_sw (c l j) (N + m + j)))) = true)
    (h4 : ∀ a, N + m + N ≤ a → ∀ j < m, A j a = [])
    (h5 : ∀ a, N + m + N ≤ a → ∀ j < m, B j a = []) : FChk N m c ii pp ht A B w where
  H := H
  an a ha k hk := allB_spec (allB_spec h1 a ha) k hk
  bn a ha k hk := allB_spec (allB_spec h2 a ha) k hk
  bh a ha k hk := allB_spec (allB_spec h3 a ha) k hk
  ao := h4
  bo := h5

theorem mkR (h1 : allB m (fun i => allB m (fun j => decide (i = j) || decide (c i j ≤ 0))) = true)
    (h2 : allB (N + m + N) (fun a => allB m (fun j => allB m (fun i =>
      keysB (fun x => decide (wt N m w i x = c i j + wt N m w i a)) (A j a)))) = true)
    (h3 : allB (N + m + N) (fun a => allB m (fun j => allB m (fun i =>
      keysB (fun x => decide (wt N m w i x = - c i j + wt N m w i a)) (B j a)))) = true)
    (h4 : allB (m + N) (fun b => allB m (fun i => allB m (fun j =>
      eqv (dl j i (N + b) (wt N m w j (N + b)) (ap (A i) (B j (N + b))))
        (ap (B j) (A i (N + b)))))) = true)
    (h5 : allB (N + m + N) (fun a => allB m (fun j =>
      isNil (ap (A j) (ap (A j) (ap (A j) (A j a)))))) = true)
    (h6 : allB (N + m + N) (fun a => allB m (fun j =>
      isNil (ap (B j) (ap (B j) (ap (B j) (B j a)))))) = true) : RChk N m c A B w where
  cn a ha k hk := allB_spec (allB_spec h1 a ha) k hk
  ka a ha j hj k hk := allB_spec (allB_spec (allB_spec h2 a ha) j hj) k hk
  kb a ha j hj k hk := allB_spec (allB_spec (allB_spec h3 a ha) j hj) k hk
  cm a ha j hj k hk := allB_spec (allB_spec (allB_spec h4 a ha) j hj) k hk
  na a ha k hk := allB_spec (allB_spec h5 a ha) k hk
  nb a ha k hk := allB_spec (allB_spec h6 a ha) k hk

theorem mkI {ci : ℕ → ℕ → ℤ} {t : ℕ → ℤ} {inv : ℤ → ℕ}
    (h1 : allB m (fun l => allB m (fun k =>
      decide (sumZ m (fun j => c l j * ci j k) = if l = k then 1 else 0))) = true)
    (h2 : allB (N + m + N) (fun a => decide (N ≤ a) && decide (a < N + m) ||
      decide (inv (sumZ m (fun k => t k * wt N m w k a)) = a) &&
      decide (sumZ m (fun k => t k * wt N m w k a) ≠ 0)) = true) : IChk N m c ci w t inv where
  ci l hl k hk := of_decide_eq_true (allB_spec (allB_spec h1 l hl) k hk)
  iv a ha := allB_spec h2 a ha

/-- all trees of a list have depth at most `d` and vanish from `n` on -/
theorem out_all {l : List BT} {n d : ℕ} (h1 : allB m (fun j => (nthB l j).dep d) = true)
    (h2 : allB m (fun j => allB (2 ^ d - n) (fun a => isNil ((nthB l j).get (n + a)))) = true) :
    ∀ a, n ≤ a → ∀ j < m, (nthB l j).get a = [] :=
  fun a ha j hj => get_out (allB_spec h1 j hj) (allB_spec h2 j hj) a ha
end checks

/-- everything about the basis of a presented algebra -/
theorem basis_all (K : Type) [Field K] [CharZero K] {N m n : ℕ} {C : Fin m → Fin m → ℤ}
    {c ci : ℕ → ℕ → ℤ} {ii pp ht nb : ℕ → ℕ} {A B : ℕ → Op} {w : ℕ → ℕ → ℤ} {t : ℕ → ℤ}
    {inv : ℤ → ℕ} (hC : ∀ i j : Fin m, C i j = c i j) (hn : n = N + m + N) (hm : 0 < m)
    (F : FChk N m c ii pp ht A B w) (R : RChk N m c A B w) (I : IChk N m c ci w t inv)
    (hb : ∀ a < m, nb a < m)
    (hs : allB n (fun a => decide (a = 0) || h1_stp a (nxt N m ii nb A B a)) = true)
    {G : ℕ → SplitLie K C}
    (hG : G = Gb N m ii pp (gen K C 0) (gen K C 1) (gen K C 2)) :
    (∀ j < m, IsOp G (A j) (gen K C 0 j)) ∧ (∀ j < m, IsOp G (B j) (gen K C 1 j)) ∧
    (∀ k < m, ∀ a, ⁅gen K C 2 k, G a⁆ = wt N m w k a • G a) ∧
    LinearIndependent K (fun a : Fin n => G a) ∧
    Submodule.span K (Set.range fun a : Fin n => G a) = ⊤ := by
  have S := gen_sys K C hC F.H.c2
  have hmN := F.H.mN
  obtain ⟨h1, h2, h3⟩ := full K F S
  have par : ∀ a < N, m ≤ a → ii a < m := by
    intro a ha hm
    have h3 := F.H.par a ha
    simp only [Nat.not_lt.mpr hm, decide_false, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h3
    exact h3.1.1
  rw [← hG] at h1 h2 h3
  have ge : ∀ j < m, G j = gen K C 0 j := fun j hj => by rw [hG]; exact Gb_e hmN hj
  have gf : ∀ j < m, G (N + m + j) = gen K C 1 j := fun j hj => by rw [hG]; exact Gb_f hmN hj
  have gh : ∀ j < m, G (N + j) = gen K C 2 j := fun j hj => by rw [hG]; exact Gb_h hj
  have go : ∀ a, n ≤ a → G a = 0 := fun a ha => by rw [hG]; exact Gb_o (by omega)
  have nz := nonz K h1 h2 hn par hb (allB_spec hs)
    (by rw [ge 0 hm]; exact gen_ne K C hC F R hm)
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · exact indep K I hn h3 gh S.he (fun j hj => by rw [← ge j hj]; exact nz j (by omega)) nz
  · exact span_top K (gen_span2 K C S) h1 h2 go (fun j hj => ⟨j, (ge j hj).symm⟩)
      (fun j hj => ⟨_, (gf j hj).symm⟩)

theorem h1_wrow {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} {R : Op} {x : 𝔤} {μ : ℕ → ℤ}
    (hx : ∀ a, ⁅x, G a⁆ = μ a • G a) (n : ℕ) (h0 : ∀ a, n ≤ a → G a = 0)
    (hR : ∀ a, n ≤ a → R a = []) (h : allB n (fun a => eqv (R a) (h1_sw (μ a) a)) = true) :
    IsOp G R x := by
  intro a
  by_cases ha : a < n
  · rw [ev_eq_of_eqv _ (allB_spec h a ha), hx a, ev_sw]
  · rw [h0 a (by omega), hR a (by omega), lie_zero]; rfl
def h1_gea2_0 : BT := .n (.n (.n (.n .e (.l [(6, 1)])) (.n .e (.l [(11, 3)]))) (.n (.n (.l [(3, 1)]) (.l [(9,
  3)])) (.n (.l [(0, -2)]) .e))) (.n (.n (.n (.l [(2, 1)]) .e) .e) (.n (.n (.l [(4, 1)]) (.l [(10, 4)])) (.n
  (.l [(0, 1)]) .e)))
def h1_gea2_1 : BT := .n (.n (.n (.n (.l [(2, -1)]) .e) (.n (.l [(5, 1)]) .e)) (.n (.n .e (.l [(8, -1)])) (.n
  (.l [(1, 3)]) .e))) (.n (.n (.n .e (.l [(7, 1)])) (.n .e (.l [(12, 1)]))) (.n .e (.n (.l [(1, -2)]) .e)))
def h1_gfa2_0 : BT := .n (.n (.n (.n (.l [(6, -1)]) .e) (.n (.l [(3, 3)]) .e)) (.n (.n (.l [(1, 3)]) (.l [(11,
  1)])) (.n (.l [(8, 2)]) .e))) (.n (.n (.n .e (.l [(10, 1)])) .e) (.n (.n (.l [(2, 4)]) (.l [(12, 1)])) (.n
  (.l [(8, -1)]) .e)))
def h1_gfa2_1 : BT := .n (.n (.n (.n .e (.l [(10, -1)])) (.n .e (.l [(13, 1)]))) (.n (.n (.l [(0, -1)]) .e)
  (.n (.l [(9, -3)]) .e))) (.n (.n (.n (.l [(7, -1)]) .e) (.n (.l [(4, 1)]) .e)) (.n .e (.n (.l [(9, 2)])
  .e)))
/-- brackets with the generators e -/
def geT2 (j : ℕ) : BT := nthB [h1_gea2_0, h1_gea2_1] j
/-- brackets with the generators f -/
def gfT2 (j : ℕ) : BT := nthB [h1_gfa2_0, h1_gfa2_1] j
def h1_cT2 : BT := .n (.l [(0, 2), (1, -3)]) (.l [(0, -1), (1, 2)])
def h1_ciT2 : BT := .n (.l [(0, 2), (1, 3)]) (.l [(0, 1), (1, 2)])
def h1_pT2 : BT := .n (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(0, 0), (3, 0), (4, 0)])) (.n (.l [(0, 0),
  (1, 0), (2, 0)]) .e)) (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(1, 0), (4, 0), (5, 0)])) (.n (.l [(0, 0),
  (2, 0), (3, 0)]) .e))
def h1_wT2 : BT := .n (.n (.n (.l [(0, 2), (1, -1)]) (.l [(0, 3), (1, -1)])) (.n (.l [(0, -1), (1, 1)]) .e))
  (.n (.n (.l [(0, -3), (1, 2)]) (.l [(1, 1)])) (.n (.l [(0, 1)]) .e))
def h1_nT2 : BT := .n (.l [(1, 0)]) (.l [(0, 0)])
def h1_tT2 : SV := [(0, 6), (1, 11)]
def h1_iT2 : BT := .n (.n (.n .e (.n (.n .e (.l [(1, 0)])) (.n (.l [(9, 0)]) .e))) (.n (.n .e (.n (.l [(11,
  0)]) .e)) (.n (.n .e (.l [(3, 0)])) .e))) (.n (.n (.n (.n .e (.l [(0, 0)])) (.n (.l [(12, 0)]) .e)) (.n (.n
  (.l [(13, 0)]) (.l [(2, 0)])) .e)) (.n (.n .e (.n (.l [(10, 0)]) (.l [(5, 0)]))) (.n (.n .e (.l [(4, 0)]))
  (.n (.l [(8, 0)]) .e))))
def h1_c2 (i j : ℕ) : ℤ := coef j (h1_cT2.get i)
def h1_ci2 (i j : ℕ) : ℤ := coef j (h1_ciT2.get i)
/-- index of the simple root removed first -/
def ii2 (a : ℕ) : ℕ := key1 (h1_pT2.get a)
/-- index of the root left over -/
def pp2 (a : ℕ) : ℕ := key2 (h1_pT2.get a)
def h1_ht2 (a : ℕ) : ℕ := key3 (h1_pT2.get a)
def h1_w2 (k a : ℕ) : ℤ := coef k (h1_wT2.get a)
def h1_nb2 (a : ℕ) : ℕ := key1 (h1_nT2.get a)
def h1_t2 (k : ℕ) : ℤ := coef k h1_tT2
def h1_inv2 (z : ℤ) : ℕ := key1 (h1_iT2.get (z + 16).toNat)

theorem hchk2 : HChk 6 2 h1_c2 ii2 pp2 h1_ht2 (fun j => (geT2 j).get) (fun j => (gfT2 j).get) h1_w2 := by
  apply mkH <;> decide +kernel

theorem fchk2 : FChk 6 2 h1_c2 ii2 pp2 h1_ht2 (fun j => (geT2 j).get) (fun j => (gfT2 j).get) h1_w2 :=
  mkF hchk2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (out_all (d := 4) (by decide +kernel) (by decide +kernel)) (out_all (d := 4) (by decide +kernel) (by decide +kernel))

theorem rchk2 : RChk 6 2 h1_c2 (fun j => (geT2 j).get) (fun j => (gfT2 j).get) h1_w2 := by
  apply mkR <;> decide +kernel

theorem ichk2 : IChk 6 2 h1_c2 h1_ci2 h1_w2 h1_t2 h1_inv2 := by
  apply mkI <;> decide +kernel

/-- the basis, in the index order: positive roots, Cartan part, negative roots -/
noncomputable def G2 (K : Type) [Field K] : ℕ → SplitLie K g2Cartan :=
  Gb 6 2 ii2 pp2 (gen K g2Cartan 0) (gen K g2Cartan 1) (gen K g2Cartan 2)

section
variable (K : Type) [Field K]

theorem h1_pp2 : ∀ a < 6, 2 ≤ a → pp2 a < a := by
  intro a ha hm
  have h3 := hchk2.par a ha
  simp only [Nat.not_lt.mpr hm, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h3
  exact h3.1.2

theorem G2_e {i : ℕ} (hi : i < 2) : G2 K i = gen K g2Cartan 0 i := Gb_e (by decide) hi
theorem G2_h {i : ℕ} (hi : i < 2) : G2 K (6 + i) = gen K g2Cartan 2 i := Gb_h hi
theorem G2_f {i : ℕ} (hi : i < 2) : G2 K (8 + i) = gen K g2Cartan 1 i :=
  Gb_f (N := 6) (by decide) hi
theorem G2_out {a : ℕ} (ha : 14 ≤ a) : G2 K a = 0 := Gb_o ha
theorem G2_rec_e {a : ℕ} (h1 : 2 ≤ a) (h2 : a < 6) :
    G2 K a = ⁅G2 K (ii2 a), G2 K (pp2 a)⁆ := by
  have h3 := hchk2.par a h2
  simp only [Nat.not_lt.mpr h1, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h3
  rw [G2_e K h3.1.1]
  exact Gb_re h1_pp2 h2 h1
theorem G2_rec_f {a : ℕ} (h1 : 2 ≤ a) (h2 : a < 6) :
    G2 K (8 + a) = ⁅G2 K (8 + ii2 a), G2 K (8 + pp2 a)⁆ := by
  have h3 := hchk2.par a h2
  simp only [Nat.not_lt.mpr h1, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h3
  rw [G2_f K h3.1.1]
  exact Gb_rf h1_pp2 h2 h1

theorem top2 (T : LieSubalgebra K (SplitLie K g2Cartan))
    (h : ∀ i < 2, G2 K i ∈ T ∧ G2 K (8 + i) ∈ T) : T = ⊤ :=
  gen_span2 K _ (gen_sys K _ (c := h1_c2) (by decide +kernel) hchk2.c2) T
    (fun j hj => by rw [← G2_e K hj, ← G2_f K hj]; exact h j hj)

variable [CharZero K]

theorem h1_basis2 :
    (∀ j < 2, IsOp (G2 K) (geT2 j).get (gen K g2Cartan 0 j)) ∧
    (∀ j < 2, IsOp (G2 K) (gfT2 j).get (gen K g2Cartan 1 j)) ∧
    (∀ k < 2, ∀ a, ⁅gen K g2Cartan 2 k, G2 K a⁆ = wt 6 2 h1_w2 k a • G2 K a) ∧
    LinearIndependent K (fun a : Fin 14 => G2 K a) ∧
    Submodule.span K (Set.range fun a : Fin 14 => G2 K a) = ⊤ :=
  basis_all K (nb := h1_nb2) (by decide +kernel) rfl (by decide) fchk2 rchk2 ichk2
    (by decide +kernel) (by decide +kernel) rfl

theorem isOp_e2 : ∀ j < 2, IsOp (G2 K) (geT2 j).get (G2 K j) :=
  fun j hj => by rw [G2_e K hj]; exact (h1_basis2 K).1 j hj
theorem isOp_f2 : ∀ j < 2, IsOp (G2 K) (gfT2 j).get (G2 K (8 + j)) :=
  fun j hj => by rw [G2_f K hj]; exact (h1_basis2 K).2.1 j hj
theorem wt_h2 : ∀ k < 2, ∀ a,
    ⁅G2 K (6 + k), G2 K a⁆ = wt 6 2 h1_w2 k a • G2 K a :=
  fun k hk => by rw [G2_h K hk]; exact (h1_basis2 K).2.2.1 k hk
theorem indep2 : LinearIndependent K (fun a : Fin 14 => G2 K a) := (h1_basis2 K).2.2.2.1
theorem span2 : Submodule.span K (Set.range fun a : Fin 14 => G2 K a) = ⊤ :=
  (h1_basis2 K).2.2.2.2
end

def h1_r2_0 : BT := .n (.n (.n (.n .e (.l [(6, 1)])) (.n .e (.l [(11, 3)]))) (.n (.n (.l [(3, 1)]) (.l [(9,
  3)])) (.n (.l [(0, -2)]) .e))) (.n (.n (.n (.l [(2, 1)]) .e) .e) (.n (.n (.l [(4, 1)]) (.l [(10, 4)])) (.n
  (.l [(0, 1)]) .e)))
def h1_r2_1 : BT := .n (.n (.n (.n (.l [(2, -1)]) .e) (.n (.l [(5, 1)]) .e)) (.n (.n .e (.l [(8, -1)])) (.n
  (.l [(1, 3)]) .e))) (.n (.n (.n .e (.l [(7, 1)])) (.n .e (.l [(12, 1)]))) (.n .e (.n (.l [(1, -2)]) .e)))
def h1_r2_2 : BT := .n (.n (.n (.n (.l [(3, -1)]) (.l [(1, -3)])) .e) (.n (.n .e (.l [(6, -1), (7, -3)])) (.n
  (.l [(2, 1)]) .e))) (.n (.n (.n .e (.l [(0, 1)])) (.n .e (.l [(11, 3)]))) (.n (.n (.l [(5, -1)]) (.l [(8,
  4)])) (.n (.l [(2, -1)]) .e)))
def h1_r2_3 : BT := .n (.n (.n (.n (.l [(4, -1)]) (.l [(2, -4)])) (.n .e (.l [(8, -12)]))) (.n (.n (.l [(5,
  1)]) (.l [(0, -4)])) (.n (.l [(3, -1)]) .e))) (.n (.n .e (.n .e (.l [(10, 12)]))) (.n (.n .e (.l [(6, 8),
  (7, 12)])) .e))
def h1_r2_4 : BT := .n (.n (.n (.n .e (.l [(3, -3)])) (.n .e (.l [(6, -36), (7, -36)]))) (.n .e (.n (.l [(4,
  -3)]) .e))) (.n (.n (.n (.l [(5, -1)]) .e) (.n .e (.l [(9, 36)]))) (.n (.n .e (.l [(0, 12)])) (.n (.l [(4,
  1)]) .e)))
def h1_r2_5 : BT := .n (.n (.n .e (.n .e (.l [(1, -36)]))) (.n (.n .e (.l [(3, -3)])) .e)) (.n (.n (.n .e (.l
  [(4, -1)])) (.n .e (.l [(6, 36), (7, 72)]))) (.n (.n .e (.l [(2, -12)])) (.n (.l [(5, -1)]) .e)))
def h1_r2_6 : BT := .n (.n (.n (.n (.l [(0, 2)]) (.l [(8, -2)])) (.n (.l [(4, 3)]) (.l [(12, -3)]))) (.n (.n
  (.l [(2, -1)]) (.l [(10, 1)])) .e)) (.n (.n (.n (.l [(1, -3)]) (.l [(9, 3)])) .e) (.n (.n (.l [(3, 1)]) (.l
  [(11, -1)])) .e))
def h1_r2_7 : BT := .n (.n (.n (.n (.l [(0, -1)]) (.l [(8, 1)])) (.n (.l [(4, -1)]) (.l [(12, 1)]))) (.n (.n
  (.l [(2, 1)]) (.l [(10, -1)])) .e)) (.n (.n (.n (.l [(1, 2)]) (.l [(9, -2)])) (.n (.l [(5, 1)]) (.l [(13,
  -1)]))) .e)
def h1_r2_8 : BT := .n (.n (.n (.n (.l [(6, -1)]) .e) (.n (.l [(3, 3)]) .e)) (.n (.n (.l [(1, 3)]) (.l [(11,
  1)])) (.n (.l [(8, 2)]) .e))) (.n (.n (.n .e (.l [(10, 1)])) .e) (.n (.n (.l [(2, 4)]) (.l [(12, 1)])) (.n
  (.l [(8, -1)]) .e)))
def h1_r2_9 : BT := .n (.n (.n (.n .e (.l [(10, -1)])) (.n .e (.l [(13, 1)]))) (.n (.n (.l [(0, -1)]) .e) (.n
  (.l [(9, -3)]) .e))) (.n (.n (.n (.l [(7, -1)]) .e) (.n (.l [(4, 1)]) .e)) (.n .e (.n (.l [(9, 2)]) .e)))
def h1_r2_10 : BT := .n (.n (.n (.n (.l [(9, -3)]) (.l [(11, -1)])) .e) (.n (.n (.l [(6, 1), (7, 3)]) .e) (.n
  (.l [(10, -1)]) .e))) (.n (.n (.n (.l [(8, 1)]) .e) (.n (.l [(3, 3)]) .e)) (.n (.n (.l [(0, 4)]) (.l [(13,
  -1)])) (.n (.l [(10, 1)]) .e)))
def h1_r2_11 : BT := .n (.n (.n (.n (.l [(10, -4)]) (.l [(12, -1)])) (.n (.l [(0, -12)]) .e)) (.n (.n (.l [(8,
  -4)]) (.l [(13, 1)])) (.n (.l [(11, 1)]) .e))) (.n (.n .e (.n (.l [(2, 12)]) .e)) (.n (.n (.l [(6, -8), (7,
  -12)]) .e) .e))
def h1_r2_12 : BT := .n (.n (.n (.n (.l [(11, -3)]) .e) (.n (.l [(6, 36), (7, 36)]) .e)) (.n .e (.n (.l [(12,
  3)]) .e))) (.n (.n (.n .e (.l [(13, -1)])) (.n (.l [(1, 36)]) .e)) (.n (.n (.l [(8, 12)]) .e) (.n (.l [(12,
  -1)]) .e)))
def h1_r2_13 : BT := .n (.n (.n .e (.n (.l [(9, -36)]) .e)) (.n (.n (.l [(11, -3)]) .e) .e)) (.n (.n (.n (.l
  [(12, -1)]) .e) (.n (.l [(6, -36), (7, -72)]) .e)) (.n (.n (.l [(10, -12)]) .e) (.n (.l [(13, 1)]) .e)))
/-- the full bracket table of G2 -/
def row2 (b : ℕ) : BT := nthB [h1_r2_0, h1_r2_1, h1_r2_2, h1_r2_3, h1_r2_4, h1_r2_5, h1_r2_6, h1_r2_7, h1_r2_8, h1_r2_9, h1_r2_10, h1_r2_11, h1_r2_12, h1_r2_13] b

section
variable (K : Type) [Field K] [CharZero K]

theorem h1_ro2 : ∀ a, 14 ≤ a → ∀ b < 14, (row2 b).get a = [] :=
  out_all (d := 4) (by decide +kernel) (by decide +kernel)

theorem h1_row2_0 : IsOp (G2 K) (row2 0).get (G2 K 0) :=
  isOp_congr (isOp_e2 K 0 (by decide)) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 0 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_1 : IsOp (G2 K) (row2 1).get (G2 K 1) :=
  isOp_congr (isOp_e2 K 1 (by decide)) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 1 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_6 : IsOp (G2 K) (row2 6).get (G2 K 6) :=
  h1_wrow (wt_h2 K 0 (by decide)) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 6 (by decide)) (by decide +kernel)
theorem h1_row2_7 : IsOp (G2 K) (row2 7).get (G2 K 7) :=
  h1_wrow (wt_h2 K 1 (by decide)) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 7 (by decide)) (by decide +kernel)
theorem h1_row2_8 : IsOp (G2 K) (row2 8).get (G2 K 8) :=
  isOp_congr (isOp_f2 K 0 (by decide)) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 8 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_9 : IsOp (G2 K) (row2 9).get (G2 K 9) :=
  isOp_congr (isOp_f2 K 1 (by decide)) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 9 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_2 : IsOp (G2 K) (row2 2).get (G2 K 2) := by
  have h : G2 K 2 = ⁅G2 K 0, G2 K 1⁆ := G2_rec_e K (a := 2) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_0 K) (h1_row2_1 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 2 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_3 : IsOp (G2 K) (row2 3).get (G2 K 3) := by
  have h : G2 K 3 = ⁅G2 K 0, G2 K 2⁆ := G2_rec_e K (a := 3) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_0 K) (h1_row2_2 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 3 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_4 : IsOp (G2 K) (row2 4).get (G2 K 4) := by
  have h : G2 K 4 = ⁅G2 K 0, G2 K 3⁆ := G2_rec_e K (a := 4) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_0 K) (h1_row2_3 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 4 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_5 : IsOp (G2 K) (row2 5).get (G2 K 5) := by
  have h : G2 K 5 = ⁅G2 K 1, G2 K 4⁆ := G2_rec_e K (a := 5) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_1 K) (h1_row2_4 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 5 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_10 : IsOp (G2 K) (row2 10).get (G2 K 10) := by
  have h : G2 K 10 = ⁅G2 K 8, G2 K 9⁆ := G2_rec_f K (a := 2) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_8 K) (h1_row2_9 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 10 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_11 : IsOp (G2 K) (row2 11).get (G2 K 11) := by
  have h : G2 K 11 = ⁅G2 K 8, G2 K 10⁆ := G2_rec_f K (a := 3) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_8 K) (h1_row2_10 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 11 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_12 : IsOp (G2 K) (row2 12).get (G2 K 12) := by
  have h : G2 K 12 = ⁅G2 K 8, G2 K 11⁆ := G2_rec_f K (a := 4) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_8 K) (h1_row2_11 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 12 (by decide))
    (allB_spec (by decide +kernel))
theorem h1_row2_13 : IsOp (G2 K) (row2 13).get (G2 K 13) := by
  have h : G2 K 13 = ⁅G2 K 9, G2 K 12⁆ := G2_rec_f K (a := 5) (by decide) (by decide)
  rw [h]
  exact comm_op (h1_row2_9 K) (h1_row2_12 K) 14 (fun _ ha => G2_out K ha) (fun a ha => h1_ro2 a ha 13 (by decide))
    (allB_spec (by decide +kernel))

theorem isOp_row2 : ∀ b < 14, IsOp (G2 K) (row2 b).get (G2 K b) := by
  intro b hb
  interval_cases b
  exacts [h1_row2_0 K, h1_row2_1 K, h1_row2_2 K, h1_row2_3 K, h1_row2_4 K, h1_row2_5 K, h1_row2_6 K, h1_row2_7 K, h1_row2_8 K, h1_row2_9 K, h1_row2_10 K, h1_row2_11 K, h1_row2_12 K, h1_row2_13 K]
end
def h1_gea8_0 : BT := .n (.n (.n (.n (.n (.n (.n (.n .e (.l [(120, 1)])) .e) (.n (.n (.l [(37, 1)]) .e) (.n .e
  (.l [(220, 1)])))) (.n (.n (.n (.l [(22, 1)]) .e) .e) (.n (.n (.l [(52, 1)]) .e) .e))) (.n (.n (.n (.n .e
  (.l [(129, 1)])) (.n .e (.l [(195, 1)]))) (.n (.n (.l [(45, 1)]) .e) (.n (.l [(106, 1)]) .e))) (.n (.n (.n
  (.l [(29, 1)]) .e) .e) (.n .e (.n (.l [(0, -2)]) .e))))) (.n (.n (.n .e (.n (.n .e (.l [(159, 1)])) (.n .e
  (.l [(225, 1)])))) (.n .e (.n (.n .e (.l [(176, 1)])) .e))) (.n (.n .e (.n (.n .e (.l [(167, 1)])) (.n .e
  (.l [(235, 1)])))) (.n (.n .e (.n (.l [(96, 1)]) .e)) (.n (.n (.l [(65, 1)]) .e) .e))))) (.n (.n (.n (.n (.n
  .e (.n .e (.l [(189, 1)]))) .e) .e) (.n (.n .e (.n .e (.n .e (.l [(232, 1)])))) (.n .e (.n (.n .e (.l [(182,
  1)])) .e)))) (.n (.n (.n .e (.n (.n .e (.l [(161, 1)])) .e)) (.n (.n (.n .e (.l [(144, 1)])) .e) (.n (.n (.l
  [(58, 1)]) .e) .e))) (.n (.n (.n .e (.n .e (.l [(201, 1)]))) (.n (.n .e (.l [(169, 1)])) (.n .e (.l [(237,
  1)])))) (.n (.n (.n .e (.l [(153, 1)])) .e) .e))))) (.n (.n (.n (.n (.n (.n (.n (.l [(8, 1)]) .e) (.n .e (.l
  [(188, 1)]))) (.n (.n (.l [(38, 1)]) .e) (.n (.l [(100, 1)]) .e))) (.n (.n (.n (.l [(23, 1)]) .e) .e) (.n
  (.n (.l [(53, 1)]) .e) (.n .e (.l [(239, 1)]))))) (.n (.n (.n (.n (.l [(15, 1)]) .e) (.n (.l [(78, 1)]) .e))
  (.n (.n (.l [(46, 1)]) .e) .e)) (.n (.n (.n (.l [(30, 1)]) .e) .e) (.n .e (.n (.l [(0, 1)]) .e))))) (.n (.n
  (.n .e (.n (.n .e (.l [(160, 1)])) (.n (.l [(103, 1)]) .e))) (.n .e (.n (.n .e (.l [(177, 1)])) .e))) (.n
  (.n .e (.n (.n .e (.l [(168, 1)])) (.n (.l [(110, 1)]) .e))) (.n (.n (.n .e (.l [(152, 1)])) .e) (.n (.n (.l
  [(66, 1)]) .e) .e))))) (.n (.n (.n (.n (.n .e (.n (.l [(72, 1)]) .e)) .e) (.n .e (.n (.n .e (.l [(175, 1)]))
  .e))) (.n (.n .e (.n .e (.n (.l [(108, 1)]) .e))) (.n .e (.n (.n .e (.l [(183, 1)])) .e)))) (.n (.n (.n .e
  (.n (.n (.l [(44, 1)]) .e) (.n .e (.l [(229, 1)])))) (.n (.n (.n .e (.l [(145, 1)])) .e) (.n (.n (.l [(59,
  1)]) .e) .e))) (.n (.n (.n (.n .e (.l [(137, 1)])) .e) (.n (.n (.l [(51, 1)]) .e) (.n (.l [(113, 1)]) .e)))
  (.n (.n (.n (.l [(36, 1)]) .e) .e) .e)))))
def h1_gea8_1 : BT := .n (.n (.n (.n (.n (.n (.n (.n (.l [(8, -1)]) .e) (.n .e (.l [(187, 1)]))) (.n (.n .e
  (.l [(154, 1)])) .e)) (.n (.n (.n .e (.l [(138, 1)])) .e) (.n .e (.n .e (.l [(238, 1)]))))) (.n (.n (.n (.n
  .e (.l [(128, -1)])) (.n (.l [(77, 1)]) .e)) (.n (.n .e (.l [(162, 1)])) (.n .e (.l [(230, 1)])))) (.n (.n
  (.n .e (.l [(146, 1)])) (.n (.l [(92, 1)]) .e)) (.n (.n .e (.l [(179, 1)])) (.n (.l [(1, 1)]) .e))))) (.n
  (.n (.n .e (.n (.n (.l [(43, 1)]) .e) .e)) (.n .e (.n (.n (.l [(57, 1)]) .e) .e))) (.n (.n .e (.n (.n (.l
  [(50, 1)]) .e) .e)) (.n (.n .e (.n .e (.l [(216, 1)]))) .e)))) (.n (.n (.n (.n (.n (.n (.l [(9, 1)]) .e) (.n
  (.l [(71, 1)]) .e)) (.n (.n (.l [(40, 1)]) .e) (.n (.l [(101, 1)]) .e))) (.n (.n (.n (.l [(24, 1)]) .e) .e)
  (.n (.n .e (.l [(172, 1)])) (.n .e (.l [(241, 1)]))))) (.n (.n (.n (.n (.l [(16, 1)]) .e) .e) (.n (.n (.l
  [(49, 1)]) .e) .e)) (.n (.n (.n (.l [(32, 1)]) .e) .e) (.n (.n (.l [(63, 1)]) .e) (.n (.l [(1, 1)]) .e)))))
  (.n (.n (.n (.n .e (.n .e (.l [(193, 1)]))) (.n .e (.n (.l [(104, 1)]) .e))) .e) (.n (.n (.n .e (.n (.l
  [(83, 1)]) .e)) (.n .e (.n (.l [(112, 1)]) .e))) .e)))) (.n (.n (.n (.n (.n (.n (.n .e (.l [(121, 1)])) (.n
  (.l [(70, 1)]) .e)) (.n (.n .e (.l [(155, 1)])) (.n .e (.l [(221, 1)])))) (.n (.n (.n .e (.l [(139, 1)]))
  .e) (.n (.n .e (.l [(170, 1)])) (.n (.l [(114, 1)]) .e)))) (.n (.n (.n (.n .e (.l [(130, 1)])) .e) (.n (.n
  .e (.l [(163, 1)])) (.n (.l [(107, 1)]) .e))) (.n (.n (.n .e (.l [(147, 1)])) .e) (.n (.n .e (.l [(180,
  1)])) (.n (.l [(1, -2)]) .e))))) (.n (.n (.n .e (.n .e (.n .e (.l [(226, 1)])))) .e) (.n (.n (.n .e (.n .e
  (.l [(200, 1)]))) .e) (.n (.n .e (.n (.l [(97, 1)]) .e)) .e)))) (.n (.n (.n (.n .e (.n (.n (.l [(41, 1)])
  .e) .e)) (.n (.n (.n (.l [(25, 1)]) .e) (.n .e (.l [(206, 1)]))) (.n (.n (.l [(56, 1)]) .e) .e))) (.n (.n
  (.n (.n (.l [(17, 1)]) .e) .e) (.n (.n .e (.l [(164, 1)])) (.n .e (.l [(233, 1)])))) (.n (.n (.n (.l [(33,
  1)]) .e) .e) (.n (.n (.l [(64, 1)]) .e) .e)))) (.n (.n (.n (.n .e (.n .e (.l [(194, 1)]))) .e) .e) (.n .e
  (.n .e (.n (.n .e (.l [(186, 1)])) .e))))))
def h1_gea8_2 : BT := .n (.n (.n (.n (.n .e (.n (.n .e (.n .e (.l [(205, 1)]))) (.n (.n .e (.l [(169, 1)]))
  .e))) (.n (.n (.n (.n (.l [(15, -1)]) .e) .e) .e) (.n (.n .e (.n .e (.l [(213, 1)]))) (.n (.n (.l [(62, 1)])
  .e) .e)))) (.n (.n (.n (.n .e (.n .e (.l [(191, 1)]))) (.n (.n .e (.l [(158, 1)])) .e)) (.n (.n (.n (.l
  [(26, 1)]) .e) .e) (.n (.n .e (.l [(174, 1)])) .e))) (.n (.n (.n (.n (.l [(18, 1)]) .e) .e) (.n (.n .e (.l
  [(166, 1)])) (.n (.l [(110, 1)]) .e))) (.n (.n (.n (.l [(34, 1)]) .e) .e) .e)))) (.n (.n (.n (.n (.n (.n .e
  (.l [(122, 1)])) .e) (.n (.n .e (.l [(156, 1)])) (.n .e (.l [(223, 1)])))) (.n (.n (.n .e (.l [(140, 1)]))
  .e) (.n .e (.n (.l [(115, 1)]) .e)))) (.n (.n (.n (.n .e (.l [(131, 1)])) (.n .e (.l [(198, 1)]))) .e) (.n
  (.n (.n .e (.l [(148, 1)])) (.n (.l [(93, 1)]) .e)) (.n .e (.n (.l [(2, -2)]) .e))))) (.n (.n (.n (.n .e (.n
  (.l [(74, 1)]) .e)) (.n (.n (.l [(44, 1)]) .e) (.n .e (.l [(227, 1)])))) (.n (.n .e (.n .e (.l [(211, 1)])))
  .e)) (.n (.n .e (.n (.n (.l [(52, 1)]) .e) (.n .e (.l [(236, 1)])))) (.n (.n (.n (.l [(36, 1)]) .e) .e) (.n
  (.n .e (.l [(184, 1)])) .e)))))) (.n (.n (.n (.n (.n (.n (.n (.l [(9, -1)]) .e) .e) (.n (.n (.l [(39, 1)])
  .e) .e)) (.n .e (.n (.n (.l [(55, 1)]) .e) .e))) (.n (.n (.n (.n .e (.l [(129, -1)])) .e) (.n (.n (.l [(48,
  1)]) .e) .e)) (.n (.n (.n (.l [(31, 1)]) .e) .e) (.n .e (.n (.l [(2, 1)]) .e))))) (.n (.n .e (.n (.n .e (.n
  (.l [(88, 1)]) .e)) (.n (.n (.l [(59, 1)]) .e) .e))) (.n (.n (.n .e (.n (.l [(80, 1)]) .e)) (.n .e (.n .e
  (.l [(235, 1)])))) (.n (.n .e (.n .e (.l [(218, 1)]))) .e)))) (.n (.n (.n (.n (.n (.n (.l [(10, 1)]) .e) .e)
  (.n .e (.n (.l [(102, 1)]) .e))) (.n (.n .e (.n (.l [(86, 1)]) .e)) (.n .e (.n .e (.l [(242, 1)]))))) (.n
  (.n (.n (.n .e (.l [(135, 1)])) (.n .e (.l [(199, 1)]))) (.n .e (.n (.l [(109, 1)]) .e))) (.n .e (.n (.n .e
  (.l [(181, 1)])) (.n (.l [(2, 1)]) .e))))) (.n (.n (.n (.n (.n (.l [(11, 1)]) .e) (.n (.l [(75, 1)]) .e))
  (.n (.n .e (.l [(161, 1)])) .e)) (.n .e (.n (.n .e (.l [(177, 1)])) .e))) (.n (.n (.n (.n .e (.l [(136,
  -1)])) .e) .e) (.n (.n (.n .e (.l [(153, 1)])) (.n (.l [(98, 1)]) .e)) (.n (.n (.l [(68, 1)]) .e) (.n (.l
  [(2, 1)]) .e)))))))
def h1_gea8_3 : BT := .n (.n (.n (.n (.n (.n (.n .e (.n (.l [(71, 1)]) .e)) .e) (.n (.n (.n .e (.l [(137,
  -1)])) (.n (.l [(84, 1)]) .e)) (.n (.n (.l [(54, 1)]) .e) .e))) (.n (.n .e (.n .e (.n (.l [(107, 1)]) .e)))
  (.n .e (.n (.n .e (.l [(178, 1)])) .e)))) (.n (.n (.n (.n (.n (.l [(12, 1)]) .e) .e) .e) (.n (.n (.n .e (.l
  [(141, 1)])) (.n .e (.l [(208, 1)]))) (.n (.n (.l [(58, 1)]) .e) (.n .e (.l [(243, 1)]))))) (.n (.n (.n (.n
  .e (.l [(132, 1)])) .e) (.n (.n (.l [(51, 1)]) .e) (.n .e (.l [(234, 1)])))) (.n (.n (.n .e (.l [(149, 1)]))
  .e) (.n .e (.n (.l [(3, 1)]) .e)))))) (.n (.n (.n (.n (.n (.n (.l [(10, -1)]) .e) (.n .e (.l [(187, 1)])))
  .e) (.n .e (.n (.n (.l [(56, 1)]) .e) .e))) (.n (.n (.n (.n .e (.l [(130, -1)])) (.n (.l [(79, 1)]) .e)) (.n
  .e (.n (.l [(108, 1)]) .e))) (.n (.n .e (.n .e (.l [(215, 1)]))) (.n (.n .e (.l [(180, 1)])) (.n (.l [(3,
  1)]) .e))))) (.n (.n (.n .e (.n .e (.n (.l [(105, 1)]) .e))) (.n (.n (.n .e (.l [(143, -1)])) (.n (.l [(89,
  1)]) .e)) (.n (.n .e (.l [(176, 1)])) .e))) (.n .e (.n (.n (.n .e (.l [(151, 1)])) .e) .e))))) (.n (.n (.n
  (.n .e (.n (.n (.n (.l [(25, 1)]) .e) (.n (.l [(85, 1)]) .e)) .e)) (.n (.n (.n (.n (.l [(16, -1)]) .e) .e)
  (.n .e (.n .e (.l [(230, 1)])))) (.n (.n (.n .e (.l [(145, 1)])) (.n .e (.l [(214, 1)]))) (.n (.n (.l [(63,
  1)]) .e) .e)))) (.n (.n .e (.n (.n (.n (.l [(28, 1)]) .e) (.n .e (.l [(209, 1)]))) .e)) (.n (.n (.n (.n (.l
  [(20, 1)]) .e) .e) .e) (.n .e (.n (.n .e (.l [(183, 1)])) .e))))) (.n (.n (.n (.n (.n (.n .e (.l [(123,
  1)])) .e) .e) (.n (.n (.n .e (.l [(139, 1)])) .e) (.n (.n .e (.l [(172, 1)])) (.n (.l [(116, 1)]) .e)))) (.n
  (.n (.n (.n (.l [(19, 1)]) .e) .e) (.n .e (.n .e (.l [(232, 1)])))) (.n (.n .e (.n (.l [(95, 1)]) .e)) (.n
  (.n (.l [(66, 1)]) .e) (.n (.l [(3, -2)]) .e))))) (.n (.n (.n (.n .e (.n .e (.l [(192, 1)]))) (.n (.n (.l
  [(47, 1)]) .e) .e)) (.n (.n (.n (.l [(30, 1)]) .e) (.n (.l [(90, 1)]) .e)) (.n (.n (.l [(61, 1)]) .e) .e)))
  (.n (.n (.n (.n (.l [(22, -1)]) .e) (.n .e (.l [(202, 1)]))) (.n (.n .e (.l [(167, 1)])) .e)) (.n (.n .e (.n
  .e (.l [(219, 1)]))) (.n (.n .e (.l [(185, 1)])) .e))))))
def h1_gea8_4 : BT := .n (.n (.n (.n (.n .e (.n (.n (.n (.l [(24, -1)]) .e) (.n .e (.l [(203, 1)]))) .e)) (.n
  (.n (.n .e (.n .e (.l [(194, 1)]))) (.n .e (.n .e (.l [(229, 1)])))) (.n (.n (.n .e (.l [(144, -1)])) .e)
  .e))) (.n (.n (.n (.n (.n .e (.l [(124, 1)])) (.n (.l [(74, 1)]) .e)) (.n (.n (.l [(44, 1)]) .e) .e)) (.n .e
  (.n .e (.n (.l [(117, 1)]) .e)))) (.n (.n (.n (.n .e (.l [(131, -1)])) (.n (.l [(81, 1)]) .e)) (.n (.n .e
  (.l [(164, 1)])) .e)) (.n .e (.n (.n .e (.l [(182, 1)])) (.n (.l [(4, -2)]) .e)))))) (.n (.n (.n (.n (.n .e
  (.n (.l [(72, 1)]) .e)) (.n .e (.n (.l [(102, 1)]) .e))) (.n (.n (.n .e (.l [(138, -1)])) (.n (.l [(87, 1)])
  .e)) (.n (.n .e (.l [(171, 1)])) .e))) (.n (.n (.n (.n (.l [(18, -1)]) .e) (.n .e (.l [(196, 1)]))) (.n .e
  (.n .e (.l [(231, 1)])))) (.n .e (.n (.n (.l [(65, 1)]) .e) .e)))) (.n (.n (.n (.n .e (.n .e (.l [(191,
  1)]))) (.n (.n .e (.l [(158, 1)])) (.n .e (.l [(226, 1)])))) (.n (.n (.n (.l [(29, -1)]) .e) .e) (.n (.n (.l
  [(60, 1)]) .e) .e))) (.n (.n (.n (.n (.l [(21, 1)]) .e) .e) .e) (.n (.n (.n (.l [(38, 1)]) .e) (.n .e (.l
  [(217, 1)]))) .e))))) (.n (.n (.n (.n (.n (.n .e (.n .e (.l [(186, 1)]))) (.n (.n .e (.l [(153, 1)])) .e))
  (.n (.n .e (.n .e (.l [(204, 1)]))) .e)) (.n .e (.n (.n (.n (.l [(33, 1)]) .e) (.n (.l [(94, 1)]) .e)) .e)))
  (.n (.n (.n (.n (.n (.l [(13, 1)]) .e) .e) (.n .e (.n (.l [(104, 1)]) .e))) (.n (.n (.n .e (.l [(142, 1)]))
  .e) (.n .e (.n .e (.l [(244, 1)]))))) (.n (.n (.n (.n .e (.l [(133, 1)])) (.n .e (.l [(199, 1)]))) .e) (.n
  (.n (.n .e (.l [(150, -1)])) .e) (.n (.n (.l [(67, 1)]) .e) (.n (.l [(4, 1)]) .e)))))) (.n (.n (.n (.n (.n
  (.n (.l [(12, -1)]) .e) (.n .e (.l [(189, 1)]))) (.n .e (.n .e (.l [(223, 1)])))) (.n (.n (.n (.l [(27, 1)])
  .e) .e) .e)) (.n (.n (.n .e (.n (.l [(80, 1)]) .e)) (.n (.n (.l [(50, 1)]) .e) .e)) (.n (.n (.n .e (.l
  [(147, 1)])) .e) (.n .e (.n (.l [(4, 1)]) .e))))) (.n (.n (.n (.n .e (.n (.l [(77, 1)]) .e)) (.n (.n .e (.l
  [(159, 1)])) (.n (.l [(106, 1)]) .e))) (.n (.n .e (.n .e (.l [(210, 1)]))) .e)) (.n .e (.n (.n (.n (.l [(39,
  1)]) .e) (.n (.l [(99, 1)]) .e)) (.n (.n (.l [(70, 1)]) .e) .e))))))
def h1_gea8_5 : BT := .n (.n (.n (.n (.n (.n .e (.n (.n .e (.l [(152, -1)])) .e)) (.n (.n .e (.n (.l [(86,
  1)]) .e)) (.n (.n .e (.l [(167, 1)])) .e))) (.n (.n (.n .e (.n (.l [(78, 1)]) .e)) .e) (.n (.n (.n (.l [(32,
  -1)]) .e) .e) (.n (.n (.l [(63, 1)]) .e) .e)))) (.n (.n (.n (.n (.n (.l [(13, -1)]) .e) (.n .e (.l [(190,
  1)]))) (.n .e (.n (.l [(103, 1)]) .e))) (.n (.n (.n .e (.l [(140, -1)])) (.n (.l [(89, 1)]) .e)) (.n (.n .e
  (.l [(172, 1)])) .e))) (.n (.n (.n (.n (.l [(20, -1)]) .e) (.n .e (.l [(197, 1)]))) (.n (.n (.l [(52, 1)])
  .e) .e)) (.n .e (.n .e (.n (.l [(5, 1)]) .e)))))) (.n (.n (.n (.n .e (.n .e (.n .e (.l [(221, 1)])))) (.n
  (.n (.n (.l [(26, -1)]) .e) .e) (.n (.n (.l [(57, 1)]) .e) .e))) (.n .e (.n (.n (.n .e (.l [(146, -1)])) (.n
  (.l [(95, 1)]) .e)) (.n (.n .e (.l [(179, 1)])) .e)))) (.n (.n (.n (.n (.n (.l [(14, 1)]) .e) .e) (.n (.n
  (.l [(46, 1)]) .e) .e)) (.n (.n .e (.n .e (.l [(208, 1)]))) (.n (.n .e (.l [(175, 1)])) (.n .e (.l [(245,
  1)]))))) (.n (.n (.n (.n .e (.l [(134, 1)])) (.n .e (.l [(200, 1)]))) (.n (.n .e (.l [(166, 1)])) .e)) (.n
  .e (.n (.n (.l [(68, 1)]) .e) (.n (.l [(5, 1)]) .e))))))) (.n (.n (.n (.n (.n .e (.n (.n (.l [(41, 1)]) .e)
  (.n (.l [(101, 1)]) .e))) .e) (.n (.n (.n .e (.n .e (.l [(195, 1)]))) (.n (.n .e (.l [(161, 1)])) .e)) (.n
  (.n .e (.n .e (.l [(212, 1)]))) (.n (.n .e (.l [(178, 1)])) .e)))) (.n (.n (.n (.n (.n .e (.l [(125, 1)]))
  (.n (.l [(76, 1)]) .e)) (.n (.n .e (.l [(157, -1)])) (.n .e (.l [(225, 1)])))) (.n .e (.n .e (.n (.l [(118,
  1)]) .e)))) (.n (.n (.n (.n .e (.l [(132, -1)])) (.n (.l [(83, 1)]) .e)) .e) (.n (.n (.n (.l [(37, -1)]) .e)
  (.n (.l [(98, 1)]) .e)) (.n .e (.n (.l [(5, -2)]) .e)))))) (.n (.n (.n (.n (.n .e (.n (.l [(73, 1)]) .e))
  (.n (.n .e (.l [(155, 1)])) .e)) (.n (.n .e (.n .e (.l [(205, 1)]))) (.n (.n (.l [(58, 1)]) .e) .e))) (.n .e
  (.n (.n (.n (.l [(35, 1)]) .e) (.n .e (.l [(215, 1)]))) .e))) (.n (.n (.n .e (.n (.n (.l [(48, 1)]) .e) (.n
  .e (.l [(228, 1)])))) (.n (.n .e (.n (.l [(91, 1)]) .e)) .e)) (.n (.n .e (.n (.n (.l [(54, 1)]) .e) .e)) (.n
  (.n .e (.n .e (.l [(218, 1)]))) (.n (.n .e (.l [(184, 1)])) .e))))))
def h1_gea8_6 : BT := .n (.n (.n (.n (.n (.n (.n .e (.n .e (.l [(185, 1)]))) (.n (.n (.l [(40, -1)]) .e) (.n
  (.l [(100, 1)]) .e))) (.n (.n .e (.n .e (.l [(202, 1)]))) (.n (.n (.l [(55, 1)]) .e) .e))) (.n (.n (.n .e
  (.n .e (.l [(193, 1)]))) (.n (.n .e (.l [(160, -1)])) .e)) (.n (.n .e (.n (.l [(93, 1)]) .e)) .e))) (.n (.n
  (.n (.n .e (.n (.l [(75, 1)]) .e)) (.n .e (.n .e (.l [(224, 1)])))) (.n (.n (.n (.l [(28, -1)]) .e) (.n .e
  (.l [(207, 1)]))) (.n (.n (.l [(59, 1)]) .e) .e))) (.n (.n (.n .e (.n (.l [(82, 1)]) .e)) .e) (.n (.n (.n .e
  (.l [(148, -1)])) (.n (.l [(97, 1)]) .e)) (.n (.n (.l [(67, 1)]) .e) .e))))) (.n (.n (.n (.n (.n .e (.n .e
  (.l [(186, 1)]))) (.n (.n .e (.l [(154, -1)])) .e)) (.n (.n .e (.n .e (.l [(204, 1)]))) .e)) (.n (.n (.n .e
  (.n (.l [(80, 1)]) .e)) (.n (.n .e (.l [(163, 1)])) .e)) (.n (.n (.n (.l [(34, -1)]) .e) (.n .e (.l [(213,
  1)]))) (.n (.n (.l [(66, 1)]) .e) .e)))) (.n (.n (.n (.n (.n .e (.l [(126, 1)])) (.n (.l [(77, 1)]) .e)) .e)
  (.n .e (.n (.n (.l [(61, 1)]) .e) (.n (.l [(119, 1)]) .e)))) (.n (.n (.n (.n .e (.l [(133, -1)])) .e) (.n
  (.n (.l [(53, 1)]) .e) .e)) (.n .e (.n .e (.n (.l [(6, -2)]) .e))))))) (.n (.n (.n (.n (.n (.n .e (.n (.l
  [(72, 1)]) .e)) (.n .e (.n .e (.l [(220, 1)])))) (.n (.n .e (.n (.l [(87, 1)]) .e)) (.n (.n .e (.l [(169,
  1)])) .e))) (.n (.n .e (.n (.n (.l [(49, 1)]) .e) .e)) (.n .e (.n (.n (.l [(64, 1)]) .e) .e)))) (.n (.n (.n
  (.n (.n (.l [(14, -1)]) .e) .e) (.n (.n (.l [(45, -1)]) .e) .e)) (.n (.n (.n .e (.l [(141, -1)])) (.n (.l
  [(90, 1)]) .e)) (.n (.n .e (.l [(174, 1)])) .e))) (.n (.n (.n (.n (.l [(21, -1)]) .e) (.n .e (.l [(198,
  1)]))) (.n (.n .e (.l [(165, -1)])) .e)) (.n (.n .e (.n .e (.l [(216, 1)]))) (.n (.n .e (.l [(182, 1)])) (.n
  (.l [(6, 1)]) .e)))))) (.n (.n (.n (.n (.n .e (.n .e (.l [(188, 1)]))) (.n (.n (.l [(42, 1)]) .e) .e)) .e)
  (.n (.n (.n .e (.n .e (.l [(196, 1)]))) .e) (.n .e (.n (.n .e (.l [(180, 1)])) .e)))) (.n (.n (.n (.n .e (.n
  .e (.l [(191, 1)]))) .e) (.n (.n .e (.n .e (.l [(209, 1)]))) (.n (.n .e (.l [(176, 1)])) (.n .e (.l [(246,
  1)]))))) (.n (.n (.n .e (.n (.l [(84, 1)]) .e)) .e) (.n .e (.n (.n (.l [(71, 1)]) .e) .e))))))
def h1_gea8_7 : BT := .n (.n (.n (.n (.n (.n .e (.n (.n (.l [(41, 1)]) .e) .e)) (.n (.n (.n (.l [(25, 1)]) .e)
  (.n (.l [(87, 1)]) .e)) (.n .e (.n (.l [(114, 1)]) .e)))) (.n (.n .e (.n (.n (.l [(49, -1)]) .e) .e)) (.n
  (.n (.n (.l [(33, -1)]) .e) .e) .e))) (.n (.n (.n (.n .e (.n (.l [(76, 1)]) .e)) .e) (.n (.n .e (.n (.l
  [(90, 1)]) .e)) .e)) (.n (.n (.n .e (.n .e (.l [(196, 1)]))) .e) .e))) (.n (.n (.n (.n (.n (.n (.l [(11,
  -1)]) .e) .e) (.n (.n (.l [(42, -1)]) .e) .e)) (.n (.n (.n (.l [(27, -1)]) .e) (.n .e (.l [(203, 1)]))) (.n
  .e (.n .e (.l [(240, 1)]))))) (.n (.n (.n (.n (.l [(19, 1)]) .e) (.n (.l [(81, 1)]) .e)) (.n (.n .e (.l
  [(162, -1)])) .e)) (.n (.n (.n (.l [(35, 1)]) .e) (.n .e (.l [(212, 1)]))) (.n .e (.n (.l [(7, 1)]) .e)))))
  (.n (.n (.n .e (.n (.n .e (.l [(157, -1)])) .e)) (.n (.n (.n (.l [(30, 1)]) .e) (.n (.l [(91, 1)]) .e)) .e))
  (.n (.n .e (.n (.n .e (.l [(165, 1)])) (.n (.l [(113, 1)]) .e))) (.n (.n (.n .e (.l [(150, 1)])) (.n (.l
  [(99, 1)]) .e)) (.n (.n (.l [(69, 1)]) .e) .e)))))) (.n (.n (.n (.n (.n .e (.n (.n .e (.l [(152, -1)])) .e))
  (.n (.n (.n .e (.l [(137, -1)])) (.n .e (.l [(202, 1)]))) (.n (.n .e (.l [(168, -1)])) (.n .e (.l [(238,
  1)]))))) (.n (.n (.n (.n (.l [(17, -1)]) .e) .e) (.n (.n .e (.l [(160, 1)])) .e)) (.n (.n (.n .e (.l [(144,
  1)])) (.n (.l [(95, 1)]) .e)) .e))) (.n (.n (.n (.n .e (.n .e (.l [(190, 1)]))) (.n (.n (.l [(46, 1)]) .e)
  .e)) (.n (.n .e (.n .e (.l [(207, 1)]))) (.n (.n .e (.l [(173, -1)])) .e))) (.n (.n .e (.n (.n (.l [(53,
  -1)]) .e) (.n (.l [(111, 1)]) .e))) (.n (.n (.n (.l [(38, -1)]) .e) .e) .e)))) (.n (.n (.n (.n .e (.n (.n .e
  (.l [(154, 1)])) (.n .e (.l [(222, 1)])))) (.n (.n (.n .e (.l [(138, 1)])) .e) .e)) (.n (.n (.n (.n .e (.l
  [(130, -1)])) (.n (.l [(82, 1)]) .e)) .e) (.n (.n (.n .e (.l [(146, -1)])) (.n .e (.l [(214, 1)]))) .e)))
  (.n (.n (.n (.n (.n .e (.l [(127, 1)])) .e) .e) (.n (.n (.n .e (.l [(143, -1)])) (.n .e (.l [(208, 1)])))
  .e)) (.n (.n (.n (.n (.l [(23, -1)]) .e) (.n (.l [(85, 1)]) .e)) (.n .e (.n .e (.l [(237, 1)])))) (.n (.n .e
  (.n .e (.l [(217, 1)]))) (.n .e (.n (.l [(7, -2)]) .e)))))))
def h1_gfa8_0 : BT := .n (.n (.n (.n (.n (.n (.n (.n (.l [(120, -1)]) .e) .e) (.n (.n .e (.l [(165, 1)])) (.n
  (.l [(92, 1)]) .e))) (.n (.n (.n .e (.l [(150, 1)])) .e) (.n (.n .e (.l [(180, 1)])) .e))) (.n (.n (.n (.n
  (.l [(1, 1)]) .e) (.n (.l [(67, 1)]) .e)) (.n (.n .e (.l [(173, 1)])) (.n .e (.l [(234, 1)])))) (.n (.n (.n
  .e (.l [(157, 1)])) .e) (.n .e (.n (.l [(128, 2)]) .e))))) (.n (.n (.n .e (.n (.n (.l [(31, 1)]) .e) (.n (.l
  [(97, 1)]) .e))) (.n .e (.n (.n (.l [(48, 1)]) .e) .e))) (.n (.n .e (.n (.n (.l [(39, 1)]) .e) (.n (.l
  [(107, 1)]) .e))) (.n (.n .e (.n .e (.l [(224, 1)]))) (.n (.n .e (.l [(193, 1)])) .e))))) (.n (.n (.n (.n
  (.n .e (.n (.l [(61, 1)]) .e)) .e) .e) (.n (.n .e (.n .e (.n (.l [(104, 1)]) .e))) (.n .e (.n (.n (.l [(54,
  1)]) .e) .e)))) (.n (.n (.n .e (.n (.n (.l [(33, 1)]) .e) .e)) (.n (.n (.n (.l [(16, 1)]) .e) .e) (.n (.n .e
  (.l [(186, 1)])) .e))) (.n (.n (.n .e (.n (.l [(73, 1)]) .e)) (.n (.n (.l [(41, 1)]) .e) (.n (.l [(109, 1)])
  .e))) (.n (.n (.n (.l [(25, 1)]) .e) .e) .e))))) (.n (.n (.n (.n (.n (.n (.n .e (.l [(136, 1)])) (.n (.l
  [(60, 1)]) .e)) (.n (.n .e (.l [(166, 1)])) (.n .e (.l [(228, 1)])))) (.n (.n (.n .e (.l [(151, 1)])) .e)
  (.n (.n .e (.l [(181, 1)])) (.n (.l [(111, 1)]) .e)))) (.n (.n (.n (.n .e (.l [(143, 1)])) (.n .e (.l [(206,
  1)]))) (.n (.n .e (.l [(174, 1)])) .e)) (.n (.n (.n .e (.l [(158, 1)])) .e) (.n .e (.n (.l [(128, -1)])
  .e))))) (.n (.n (.n .e (.n (.n (.l [(32, 1)]) .e) (.n .e (.l [(231, 1)])))) (.n .e (.n (.n (.l [(49, 1)])
  .e) .e))) (.n (.n .e (.n (.n (.l [(40, 1)]) .e) (.n .e (.l [(238, 1)])))) (.n (.n (.n (.l [(24, 1)]) .e) .e)
  (.n (.n .e (.l [(194, 1)])) .e))))) (.n (.n (.n (.n (.n .e (.n .e (.l [(200, 1)]))) .e) (.n .e (.n (.n (.l
  [(47, 1)]) .e) .e))) (.n (.n .e (.n .e (.n .e (.l [(236, 1)])))) (.n .e (.n (.n (.l [(55, 1)]) .e) .e))))
  (.n (.n (.n .e (.n (.n .e (.l [(172, 1)])) (.n (.l [(101, 1)]) .e))) (.n (.n (.n (.l [(17, 1)]) .e) .e) (.n
  (.n .e (.l [(187, 1)])) .e))) (.n (.n (.n (.n (.l [(9, 1)]) .e) .e) (.n (.n .e (.l [(179, 1)])) (.n .e (.l
  [(241, 1)])))) (.n (.n (.n .e (.l [(164, 1)])) .e) .e)))))
def h1_gfa8_1 : BT := .n (.n (.n (.n (.n (.n (.n (.n .e (.l [(136, -1)])) (.n (.l [(59, 1)]) .e)) (.n (.n (.l
  [(26, 1)]) .e) .e)) (.n (.n (.n (.l [(10, 1)]) .e) .e) (.n .e (.n (.l [(110, 1)]) .e)))) (.n (.n (.n (.n (.l
  [(0, -1)]) .e) (.n .e (.l [(205, 1)]))) (.n (.n (.l [(34, 1)]) .e) (.n (.l [(102, 1)]) .e))) (.n (.n (.n (.l
  [(18, 1)]) .e) (.n .e (.l [(220, 1)]))) (.n (.n (.l [(51, 1)]) .e) (.n (.l [(129, -1)]) .e))))) (.n (.n (.n
  .e (.n (.n .e (.l [(171, 1)])) .e)) (.n .e (.n (.n .e (.l [(185, 1)])) .e))) (.n (.n .e (.n (.n .e (.l
  [(178, 1)])) .e)) (.n (.n .e (.n (.l [(88, 1)]) .e)) .e)))) (.n (.n (.n (.n (.n (.n .e (.l [(137, 1)])) (.n
  .e (.l [(199, 1)]))) (.n (.n .e (.l [(168, 1)])) (.n .e (.l [(229, 1)])))) (.n (.n (.n .e (.l [(152, 1)]))
  .e) (.n (.n (.l [(44, 1)]) .e) (.n (.l [(113, 1)]) .e)))) (.n (.n (.n (.n .e (.l [(144, 1)])) .e) (.n (.n .e
  (.l [(177, 1)])) .e)) (.n (.n (.n .e (.l [(160, 1)])) .e) (.n (.n .e (.l [(191, 1)])) (.n (.l [(129, -1)])
  .e))))) (.n (.n (.n (.n .e (.n (.l [(65, 1)]) .e)) (.n .e (.n .e (.l [(232, 1)])))) .e) (.n (.n (.n .e (.n
  .e (.l [(211, 1)]))) (.n .e (.n .e (.l [(240, 1)])))) .e)))) (.n (.n (.n (.n (.n (.n (.n (.l [(121, -1)])
  .e) (.n .e (.l [(198, 1)]))) (.n (.n (.l [(27, 1)]) .e) (.n (.l [(93, 1)]) .e))) (.n (.n (.n (.l [(11, 1)])
  .e) .e) (.n (.n (.l [(42, 1)]) .e) (.n .e (.l [(242, 1)]))))) (.n (.n (.n (.n (.l [(2, 1)]) .e) .e) (.n (.n
  (.l [(35, 1)]) .e) (.n .e (.l [(235, 1)])))) (.n (.n (.n (.l [(19, 1)]) .e) .e) (.n (.n (.l [(52, 1)]) .e)
  (.n (.l [(129, 2)]) .e))))) (.n (.n (.n .e (.n .e (.n (.l [(98, 1)]) .e))) .e) (.n (.n (.n .e (.n (.l [(72,
  1)]) .e)) .e) (.n (.n .e (.n .e (.l [(225, 1)]))) .e)))) (.n (.n (.n (.n .e (.n (.n .e (.l [(169, 1)])) .e))
  (.n (.n (.n .e (.l [(153, 1)])) (.n (.l [(78, 1)]) .e)) (.n (.n .e (.l [(184, 1)])) .e))) (.n (.n (.n (.n .e
  (.l [(145, 1)])) .e) (.n (.n (.l [(36, 1)]) .e) (.n (.l [(105, 1)]) .e))) (.n (.n (.n .e (.l [(161, 1)]))
  .e) (.n (.n .e (.l [(192, 1)])) .e)))) (.n (.n (.n (.n .e (.n (.l [(66, 1)]) .e)) .e) .e) (.n .e (.n .e (.n
  (.n (.l [(58, 1)]) .e) .e))))))
def h1_gfa8_2 : BT := .n (.n (.n (.n (.n .e (.n (.n .e (.n (.l [(77, 1)]) .e)) (.n (.n (.l [(41, 1)]) .e)
  .e))) (.n (.n (.n (.n .e (.l [(143, -1)])) .e) .e) (.n (.n .e (.n (.l [(85, 1)]) .e)) (.n (.n .e (.l [(190,
  1)])) .e)))) (.n (.n (.n (.n .e (.n (.l [(63, 1)]) .e)) (.n (.n (.l [(30, 1)]) .e) .e)) (.n (.n (.n .e (.l
  [(154, 1)])) .e) (.n (.n (.l [(46, 1)]) .e) .e))) (.n (.n (.n (.n .e (.l [(146, 1)])) .e) (.n (.n (.l [(38,
  1)]) .e) (.n .e (.l [(238, 1)])))) (.n (.n (.n .e (.l [(162, 1)])) .e) .e)))) (.n (.n (.n (.n (.n (.n (.l
  [(122, -1)]) .e) .e) (.n (.n (.l [(28, 1)]) .e) (.n (.l [(95, 1)]) .e))) (.n (.n (.n (.l [(12, 1)]) .e) .e)
  (.n .e (.n .e (.l [(243, 1)]))))) (.n (.n (.n (.n (.l [(3, 1)]) .e) (.n (.l [(70, 1)]) .e)) .e) (.n (.n (.n
  (.l [(20, 1)]) .e) (.n .e (.l [(221, 1)]))) (.n .e (.n (.l [(130, 2)]) .e))))) (.n (.n (.n (.n .e (.n .e (.l
  [(202, 1)]))) (.n (.n .e (.l [(172, 1)])) (.n (.l [(99, 1)]) .e))) (.n (.n .e (.n (.l [(83, 1)]) .e)) .e))
  (.n (.n .e (.n (.n .e (.l [(180, 1)])) (.n (.l [(108, 1)]) .e))) (.n (.n (.n .e (.l [(164, 1)])) .e) (.n (.n
  (.l [(56, 1)]) .e) .e)))))) (.n (.n (.n (.n (.n (.n (.n .e (.l [(137, -1)])) .e) (.n (.n .e (.l [(167, 1)]))
  .e)) (.n .e (.n (.n .e (.l [(183, 1)])) .e))) (.n (.n (.n (.n (.l [(1, -1)]) .e) .e) (.n (.n .e (.l [(176,
  1)])) .e)) (.n (.n (.n .e (.l [(159, 1)])) .e) (.n .e (.n (.l [(130, -1)]) .e))))) (.n (.n .e (.n (.n .e (.n
  .e (.l [(216, 1)]))) (.n (.n .e (.l [(187, 1)])) .e))) (.n (.n (.n .e (.n .e (.l [(208, 1)]))) (.n .e (.n
  (.l [(107, 1)]) .e))) (.n (.n .e (.n (.l [(90, 1)]) .e)) .e)))) (.n (.n (.n (.n (.n (.n .e (.l [(138, 1)]))
  .e) (.n .e (.n .e (.l [(230, 1)])))) (.n (.n .e (.n .e (.l [(214, 1)]))) (.n .e (.n (.l [(114, 1)]) .e))))
  (.n (.n (.n (.n (.l [(7, 1)]) .e) (.n (.l [(71, 1)]) .e)) (.n .e (.n .e (.l [(237, 1)])))) (.n .e (.n (.n
  (.l [(53, 1)]) .e) (.n (.l [(130, -1)]) .e))))) (.n (.n (.n (.n (.n .e (.l [(139, 1)])) (.n .e (.l [(203,
  1)]))) (.n (.n (.l [(33, 1)]) .e) .e)) (.n .e (.n (.n (.l [(49, 1)]) .e) .e))) (.n (.n (.n (.n (.l [(8,
  -1)]) .e) .e) .e) (.n (.n (.n (.l [(25, 1)]) .e) (.n .e (.l [(226, 1)]))) (.n (.n .e (.l [(196, 1)])) (.n
  (.l [(130, -1)]) .e)))))))
def h1_gfa8_3 : BT := .n (.n (.n (.n (.n (.n (.n .e (.n .e (.l [(199, 1)]))) .e) (.n (.n (.n (.l [(9, -1)])
  .e) (.n .e (.l [(212, 1)]))) (.n (.n .e (.l [(182, 1)])) .e))) (.n (.n .e (.n .e (.n .e (.l [(235, 1)]))))
  (.n .e (.n (.n (.l [(50, 1)]) .e) .e)))) (.n (.n (.n (.n (.n .e (.l [(140, 1)])) .e) .e) (.n (.n (.n (.l
  [(13, 1)]) .e) (.n (.l [(80, 1)]) .e)) (.n (.n .e (.l [(186, 1)])) (.n (.l [(115, 1)]) .e)))) (.n (.n (.n
  (.n (.l [(4, 1)]) .e) .e) (.n (.n .e (.l [(179, 1)])) (.n (.l [(106, 1)]) .e))) (.n (.n (.n (.l [(21, 1)])
  .e) .e) (.n .e (.n (.l [(131, -1)]) .e)))))) (.n (.n (.n (.n (.n (.n .e (.l [(138, -1)])) (.n (.l [(59, 1)])
  .e)) .e) (.n .e (.n (.n .e (.l [(184, 1)])) .e))) (.n (.n (.n (.n (.l [(2, -1)]) .e) (.n .e (.l [(207,
  1)]))) (.n .e (.n .e (.l [(236, 1)])))) (.n (.n .e (.n (.l [(87, 1)]) .e)) (.n (.n (.l [(52, 1)]) .e) (.n
  (.l [(131, -1)]) .e))))) (.n (.n (.n .e (.n .e (.n .e (.l [(233, 1)])))) (.n (.n (.n (.l [(15, -1)]) .e) (.n
  .e (.l [(217, 1)]))) (.n (.n (.l [(48, 1)]) .e) .e))) (.n .e (.n (.n (.n (.l [(23, 1)]) .e) .e) .e))))) (.n
  (.n (.n (.n .e (.n (.n (.n .e (.l [(153, 1)])) (.n .e (.l [(213, 1)]))) .e)) (.n (.n (.n (.n .e (.l [(144,
  -1)])) .e) (.n .e (.n (.l [(102, 1)]) .e))) (.n (.n (.n (.l [(17, 1)]) .e) (.n (.l [(86, 1)]) .e)) (.n (.n
  .e (.l [(191, 1)])) .e)))) (.n (.n .e (.n (.n (.n .e (.l [(156, 1)])) (.n (.l [(81, 1)]) .e)) .e)) (.n (.n
  (.n (.n .e (.l [(148, 1)])) .e) .e) (.n .e (.n (.n (.l [(55, 1)]) .e) .e))))) (.n (.n (.n (.n (.n (.n (.l
  [(123, -1)]) .e) .e) .e) (.n (.n (.n (.l [(11, 1)]) .e) .e) (.n (.n (.l [(44, 1)]) .e) (.n .e (.l [(244,
  1)]))))) (.n (.n (.n (.n .e (.l [(147, 1)])) .e) (.n .e (.n (.l [(104, 1)]) .e))) (.n (.n .e (.n .e (.l
  [(223, 1)]))) (.n (.n .e (.l [(194, 1)])) (.n (.l [(131, 2)]) .e))))) (.n (.n (.n (.n .e (.n (.l [(64, 1)])
  .e)) (.n (.n .e (.l [(175, 1)])) .e)) (.n (.n (.n .e (.l [(158, 1)])) (.n .e (.l [(218, 1)]))) (.n (.n .e
  (.l [(189, 1)])) .e))) (.n (.n (.n (.n .e (.l [(150, -1)])) (.n (.l [(74, 1)]) .e)) (.n (.n (.l [(39, 1)])
  .e) .e)) (.n (.n .e (.n (.l [(91, 1)]) .e)) (.n (.n (.l [(57, 1)]) .e) .e))))))
def h1_gfa8_4 : BT := .n (.n (.n (.n (.n .e (.n (.n (.n .e (.l [(152, -1)])) (.n (.l [(75, 1)]) .e)) .e)) (.n
  (.n (.n .e (.n (.l [(66, 1)]) .e)) (.n .e (.n (.l [(101, 1)]) .e))) (.n (.n (.n (.l [(16, -1)]) .e) .e)
  .e))) (.n (.n (.n (.n (.n (.l [(124, -1)]) .e) (.n .e (.l [(202, 1)]))) (.n (.n .e (.l [(172, 1)])) .e)) (.n
  .e (.n .e (.n .e (.l [(245, 1)]))))) (.n (.n (.n (.n (.l [(3, -1)]) .e) (.n .e (.l [(209, 1)]))) (.n (.n (.l
  [(36, 1)]) .e) .e)) (.n .e (.n (.n (.l [(54, 1)]) .e) (.n (.l [(132, 2)]) .e)))))) (.n (.n (.n (.n (.n .e
  (.n .e (.l [(200, 1)]))) (.n .e (.n .e (.l [(230, 1)])))) (.n (.n (.n (.l [(10, -1)]) .e) (.n .e (.l [(215,
  1)]))) (.n (.n (.l [(43, 1)]) .e) .e))) (.n (.n (.n (.n .e (.l [(146, -1)])) (.n (.l [(68, 1)]) .e)) (.n .e
  (.n (.l [(103, 1)]) .e))) (.n .e (.n (.n .e (.l [(193, 1)])) .e)))) (.n (.n (.n (.n .e (.n (.l [(63, 1)])
  .e)) (.n (.n (.l [(30, 1)]) .e) (.n (.l [(98, 1)]) .e))) (.n (.n (.n .e (.l [(157, -1)])) .e) (.n (.n .e (.l
  [(188, 1)])) .e))) (.n (.n (.n (.n .e (.l [(149, 1)])) .e) .e) (.n (.n (.n .e (.l [(166, 1)])) (.n (.l [(89,
  1)]) .e)) .e))))) (.n (.n (.n (.n (.n (.n .e (.n (.l [(58, 1)]) .e)) (.n (.n (.l [(25, 1)]) .e) .e)) (.n (.n
  .e (.n (.l [(76, 1)]) .e)) .e)) (.n .e (.n (.n (.n .e (.l [(161, 1)])) (.n .e (.l [(222, 1)]))) .e))) (.n
  (.n (.n (.n (.n .e (.l [(141, 1)])) .e) (.n .e (.n .e (.l [(232, 1)])))) (.n (.n (.n (.l [(14, 1)]) .e) .e)
  (.n .e (.n (.l [(116, 1)]) .e)))) (.n (.n (.n (.n (.l [(5, 1)]) .e) (.n (.l [(71, 1)]) .e)) .e) (.n (.n (.n
  (.l [(22, -1)]) .e) .e) (.n (.n .e (.l [(195, 1)])) (.n (.l [(132, -1)]) .e)))))) (.n (.n (.n (.n (.n (.n .e
  (.l [(140, -1)])) (.n (.l [(61, 1)]) .e)) (.n .e (.n (.l [(95, 1)]) .e))) (.n (.n (.n .e (.l [(155, 1)]))
  .e) .e)) (.n (.n (.n .e (.n .e (.l [(208, 1)]))) (.n (.n .e (.l [(178, 1)])) .e)) (.n (.n (.n (.l [(19, 1)])
  .e) .e) (.n .e (.n (.l [(132, -1)]) .e))))) (.n (.n (.n (.n .e (.n .e (.l [(205, 1)]))) (.n (.n (.l [(31,
  1)]) .e) (.n .e (.l [(234, 1)])))) (.n (.n .e (.n (.l [(82, 1)]) .e)) .e)) (.n .e (.n (.n (.n .e (.l [(167,
  1)])) (.n .e (.l [(227, 1)]))) (.n (.n .e (.l [(198, 1)])) .e))))))
def h1_gfa8_5 : BT := .n (.n (.n (.n (.n (.n .e (.n (.n (.l [(24, -1)]) .e) .e)) (.n (.n .e (.n .e (.l [(214,
  1)]))) (.n (.n (.l [(39, 1)]) .e) .e))) (.n (.n (.n .e (.n .e (.l [(206, 1)]))) .e) (.n (.n (.n .e (.l
  [(160, -1)])) .e) (.n (.n .e (.l [(191, 1)])) .e)))) (.n (.n (.n (.n (.n .e (.l [(141, -1)])) (.n (.l [(62,
  1)]) .e)) (.n .e (.n .e (.l [(231, 1)])))) (.n (.n (.n (.l [(12, -1)]) .e) (.n .e (.l [(217, 1)]))) (.n (.n
  (.l [(44, 1)]) .e) .e))) (.n (.n (.n (.n .e (.l [(148, -1)])) (.n (.l [(69, 1)]) .e)) (.n (.n .e (.l [(180,
  1)])) .e)) (.n .e (.n .e (.n (.l [(133, -1)]) .e)))))) (.n (.n (.n (.n .e (.n .e (.n (.l [(93, 1)]) .e)))
  (.n (.n (.n .e (.l [(154, -1)])) .e) (.n (.n .e (.l [(185, 1)])) .e))) (.n .e (.n (.n (.n (.l [(18, -1)])
  .e) (.n .e (.l [(223, 1)]))) (.n (.n (.l [(51, 1)]) .e) .e)))) (.n (.n (.n (.n (.n .e (.l [(142, 1)])) .e)
  (.n (.n .e (.l [(174, 1)])) .e)) (.n (.n .e (.n (.l [(80, 1)]) .e)) (.n (.n (.l [(47, 1)]) .e) (.n (.l
  [(117, 1)]) .e)))) (.n (.n (.n (.n (.l [(6, 1)]) .e) (.n (.l [(72, 1)]) .e)) (.n (.n (.l [(38, 1)]) .e) .e))
  (.n .e (.n (.n .e (.l [(196, 1)])) (.n (.l [(133, -1)]) .e))))))) (.n (.n (.n (.n (.n .e (.n (.n .e (.l
  [(169, 1)])) (.n .e (.l [(229, 1)])))) .e) (.n (.n (.n .e (.n (.l [(67, 1)]) .e)) (.n (.n (.l [(33, 1)]) .e)
  .e)) (.n (.n .e (.n (.l [(84, 1)]) .e)) (.n (.n (.l [(50, 1)]) .e) .e)))) (.n (.n (.n (.n (.n (.l [(125,
  -1)]) .e) (.n .e (.l [(204, 1)]))) (.n (.n (.l [(29, -1)]) .e) (.n (.l [(97, 1)]) .e))) (.n .e (.n .e (.n .e
  (.l [(246, 1)]))))) (.n (.n (.n (.n (.l [(4, -1)]) .e) (.n .e (.l [(211, 1)]))) .e) (.n (.n (.n .e (.l
  [(165, -1)])) (.n .e (.l [(226, 1)]))) (.n .e (.n (.l [(133, 2)]) .e)))))) (.n (.n (.n (.n (.n .e (.n .e (.l
  [(201, 1)]))) (.n (.n (.l [(27, 1)]) .e) .e)) (.n (.n .e (.n (.l [(77, 1)]) .e)) (.n (.n .e (.l [(186, 1)]))
  .e))) (.n .e (.n (.n (.n .e (.l [(163, 1)])) (.n (.l [(87, 1)]) .e)) .e))) (.n (.n (.n .e (.n (.n .e (.l
  [(176, 1)])) (.n (.l [(100, 1)]) .e))) (.n (.n .e (.n .e (.l [(219, 1)]))) .e)) (.n (.n .e (.n (.n .e (.l
  [(182, 1)])) .e)) (.n (.n .e (.n (.l [(90, 1)]) .e)) (.n (.n (.l [(56, 1)]) .e) .e))))))
def h1_gfa8_6 : BT := .n (.n (.n (.n (.n (.n (.n .e (.n (.l [(57, 1)]) .e)) (.n (.n .e (.l [(168, -1)])) (.n
  .e (.l [(228, 1)])))) (.n (.n .e (.n (.l [(74, 1)]) .e)) (.n (.n .e (.l [(183, 1)])) .e))) (.n (.n (.n .e
  (.n (.l [(65, 1)]) .e)) (.n (.n (.l [(32, -1)]) .e) .e)) (.n (.n .e (.n .e (.l [(221, 1)]))) .e))) (.n (.n
  (.n (.n .e (.n .e (.l [(203, 1)]))) (.n .e (.n (.l [(96, 1)]) .e))) (.n (.n (.n .e (.l [(156, -1)])) (.n (.l
  [(79, 1)]) .e)) (.n (.n .e (.l [(187, 1)])) .e))) (.n (.n (.n .e (.n .e (.l [(210, 1)]))) .e) (.n (.n (.n
  (.l [(20, -1)]) .e) (.n .e (.l [(225, 1)]))) (.n (.n .e (.l [(195, 1)])) .e))))) (.n (.n (.n (.n (.n .e (.n
  (.l [(58, 1)]) .e)) (.n (.n (.l [(26, -1)]) .e) .e)) (.n (.n .e (.n (.l [(76, 1)]) .e)) .e)) (.n (.n (.n .e
  (.n .e (.l [(208, 1)]))) (.n (.n (.l [(35, 1)]) .e) .e)) (.n (.n (.n .e (.l [(162, -1)])) (.n (.l [(85, 1)])
  .e)) (.n (.n .e (.l [(194, 1)])) .e)))) (.n (.n (.n (.n (.n (.l [(126, -1)]) .e) (.n .e (.l [(205, 1)])))
  .e) (.n .e (.n (.n .e (.l [(189, 1)])) (.n .e (.l [(247, 1)]))))) (.n (.n (.n (.n (.l [(5, -1)]) .e) .e) (.n
  (.n .e (.l [(181, 1)])) .e)) (.n .e (.n .e (.n (.l [(134, 2)]) .e))))))) (.n (.n (.n (.n (.n (.n .e (.n .e
  (.l [(200, 1)]))) (.n .e (.n (.l [(92, 1)]) .e))) (.n (.n .e (.n .e (.l [(215, 1)]))) (.n (.n (.l [(41, 1)])
  .e) .e))) (.n (.n .e (.n (.n .e (.l [(177, 1)])) .e)) (.n .e (.n (.n .e (.l [(192, 1)])) .e)))) (.n (.n (.n
  (.n (.n .e (.l [(142, -1)])) .e) (.n (.n .e (.l [(173, -1)])) .e)) (.n (.n (.n (.l [(13, -1)]) .e) (.n .e
  (.l [(218, 1)]))) (.n (.n (.l [(46, 1)]) .e) .e))) (.n (.n (.n (.n .e (.l [(149, -1)])) (.n (.l [(70, 1)])
  .e)) (.n (.n (.l [(37, -1)]) .e) .e)) (.n (.n .e (.n (.l [(88, 1)]) .e)) (.n (.n (.l [(54, 1)]) .e) (.n (.l
  [(134, -1)]) .e)))))) (.n (.n (.n (.n (.n .e (.n (.l [(60, 1)]) .e)) (.n (.n .e (.l [(170, 1)])) .e)) .e)
  (.n (.n (.n .e (.n (.l [(68, 1)]) .e)) .e) (.n .e (.n (.n (.l [(52, 1)]) .e) .e)))) (.n (.n (.n (.n .e (.n
  (.l [(63, 1)]) .e)) .e) (.n (.n .e (.n (.l [(81, 1)]) .e)) (.n (.n (.l [(48, 1)]) .e) (.n (.l [(118, 1)])
  .e)))) (.n (.n (.n .e (.n .e (.l [(212, 1)]))) .e) (.n .e (.n (.n .e (.l [(199, 1)])) .e))))))
def h1_gfa8_7 : BT := .n (.n (.n (.n (.n (.n .e (.n (.n .e (.l [(169, 1)])) .e)) (.n (.n (.n .e (.l [(153,
  1)])) (.n .e (.l [(215, 1)]))) (.n .e (.n .e (.l [(242, 1)]))))) (.n (.n .e (.n (.n .e (.l [(177, -1)]))
  .e)) (.n (.n (.n .e (.l [(161, -1)])) .e) .e))) (.n (.n (.n (.n .e (.n .e (.l [(204, 1)]))) .e) (.n (.n .e
  (.n .e (.l [(218, 1)]))) .e)) (.n (.n (.n .e (.n (.l [(68, 1)]) .e)) .e) .e))) (.n (.n (.n (.n (.n (.n .e
  (.l [(139, -1)])) .e) (.n (.n .e (.l [(170, -1)])) .e)) (.n (.n (.n .e (.l [(155, -1)])) (.n (.l [(75, 1)])
  .e)) (.n .e (.n (.l [(112, 1)]) .e)))) (.n (.n (.n (.n .e (.l [(147, 1)])) (.n .e (.l [(209, 1)]))) (.n (.n
  (.l [(34, -1)]) .e) .e)) (.n (.n (.n .e (.l [(163, 1)])) (.n (.l [(84, 1)]) .e)) (.n .e (.n (.l [(135, -1)])
  .e))))) (.n (.n (.n .e (.n (.n (.l [(29, -1)]) .e) .e)) (.n (.n (.n .e (.l [(158, 1)])) (.n .e (.l [(219,
  1)]))) .e)) (.n (.n .e (.n (.n (.l [(37, 1)]) .e) (.n .e (.l [(241, 1)])))) (.n (.n (.n (.l [(22, 1)]) .e)
  (.n .e (.l [(227, 1)]))) (.n (.n .e (.l [(197, 1)])) .e)))))) (.n (.n (.n (.n (.n .e (.n (.n (.l [(24, -1)])
  .e) .e)) (.n (.n (.n (.l [(9, -1)]) .e) (.n (.l [(74, 1)]) .e)) (.n (.n (.l [(40, -1)]) .e) (.n (.l [(110,
  1)]) .e)))) (.n (.n (.n (.n .e (.l [(145, -1)])) .e) (.n (.n (.l [(32, 1)]) .e) .e)) (.n (.n (.n (.l [(16,
  1)]) .e) (.n .e (.l [(223, 1)]))) .e))) (.n (.n (.n (.n .e (.n (.l [(62, 1)]) .e)) (.n (.n .e (.l [(174,
  1)])) .e)) (.n (.n .e (.n (.l [(79, 1)]) .e)) (.n (.n (.l [(45, -1)]) .e) .e))) (.n (.n .e (.n (.n .e (.l
  [(181, -1)])) (.n .e (.l [(239, 1)])))) (.n (.n (.n .e (.l [(166, -1)])) .e) .e)))) (.n (.n (.n (.n .e (.n
  (.n (.l [(26, 1)]) .e) (.n (.l [(94, 1)]) .e))) (.n (.n (.n (.l [(10, 1)]) .e) .e) .e)) (.n (.n (.n (.n (.l
  [(2, -1)]) .e) (.n .e (.l [(210, 1)]))) .e) (.n (.n (.n (.l [(18, -1)]) .e) (.n (.l [(86, 1)]) .e)) .e)))
  (.n (.n (.n (.n (.n (.l [(127, -1)]) .e) .e) .e) (.n (.n (.n (.l [(15, -1)]) .e) (.n (.l [(80, 1)]) .e))
  .e)) (.n (.n (.n (.n .e (.l [(151, -1)])) (.n .e (.l [(213, 1)]))) (.n .e (.n (.l [(109, 1)]) .e))) (.n (.n
  .e (.n (.l [(89, 1)]) .e)) (.n .e (.n (.l [(135, 2)]) .e)))))))
/-- brackets with the generators e -/
def geT8 (j : ℕ) : BT := nthB [h1_gea8_0, h1_gea8_1, h1_gea8_2, h1_gea8_3, h1_gea8_4, h1_gea8_5, h1_gea8_6, h1_gea8_7] j
/-- brackets with the generators f -/
def gfT8 (j : ℕ) : BT := nthB [h1_gfa8_0, h1_gfa8_1, h1_gfa8_2, h1_gfa8_3, h1_gfa8_4, h1_gfa8_5, h1_gfa8_6, h1_gfa8_7] j
def h1_cT8 : BT := .n (.n (.n (.l [(0, 2), (1, -1)]) (.l [(3, -1), (4, 2), (5, -1)])) (.n (.l [(1, -1), (2,
  2), (3, -1), (7, -1)]) (.l [(5, -1), (6, 2)]))) (.n (.n (.l [(0, -1), (1, 2), (2, -1)]) (.l [(4, -1), (5,
  2), (6, -1)])) (.n (.l [(2, -1), (3, 2), (4, -1)]) (.l [(2, -1), (7, 2)])))
def h1_ciT8 : BT := .n (.n (.n (.l [(0, 4), (1, 7), (2, 10), (3, 8), (4, 6), (5, 4), (6, 2), (7, 5)]) (.l [(0,
  6), (1, 12), (2, 18), (3, 15), (4, 12), (5, 8), (6, 4), (7, 9)])) (.n (.l [(0, 10), (1, 20), (2, 30), (3,
  24), (4, 18), (5, 12), (6, 6), (7, 15)]) (.l [(0, 2), (1, 4), (2, 6), (3, 5), (4, 4), (5, 3), (6, 2), (7,
  3)]))) (.n (.n (.l [(0, 7), (1, 14), (2, 20), (3, 16), (4, 12), (5, 8), (6, 4), (7, 10)]) (.l [(0, 4), (1,
  8), (2, 12), (3, 10), (4, 8), (5, 6), (6, 3), (7, 6)])) (.n (.l [(0, 8), (1, 16), (2, 24), (3, 20), (4, 15),
  (5, 10), (6, 5), (7, 12)]) (.l [(0, 5), (1, 10), (2, 15), (3, 12), (4, 9), (5, 6), (6, 3), (7, 8)])))
def h1_pT8 : BT := .n (.n (.n (.n (.n (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(1, 0), (59, 0), (10, 0)]))
  (.n (.l [(1, 0), (26, 0), (5, 0)]) (.l [(0, 0), (92, 0), (17, 0)]))) (.n (.n (.l [(1, 0), (10, 0), (3, 0)])
  (.l [(2, 0), (77, 0), (13, 0)])) (.n (.l [(2, 0), (41, 0), (7, 0)]) (.l [(1, 0), (110, 0), (23, 0)])))) (.n
  (.n (.n (.l [(0, 0), (1, 0), (2, 0)]) (.l [(0, 0), (67, 0), (11, 0)])) (.n (.l [(1, 0), (34, 0), (6, 0)])
  (.l [(1, 0), (102, 0), (19, 0)]))) (.n (.n (.l [(1, 0), (18, 0), (4, 0)]) (.l [(2, 0), (85, 0), (15, 0)]))
  (.n (.l [(1, 0), (51, 0), (9, 0)]) .e)))) (.n (.n (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(2, 0), (63,
  0), (11, 0)])) (.n (.l [(0, 0), (31, 0), (6, 0)]) (.l [(0, 0), (97, 0), (18, 0)]))) (.n (.n (.l [(3, 0),
  (13, 0), (3, 0)]) (.l [(3, 0), (80, 0), (14, 0)])) (.n (.l [(0, 0), (48, 0), (8, 0)]) (.l [(3, 0), (115, 0),
  (26, 0)])))) (.n (.n (.n (.l [(3, 0), (4, 0), (2, 0)]) (.l [(5, 0), (69, 0), (12, 0)])) (.n (.l [(0, 0),
  (39, 0), (7, 0)]) (.l [(0, 0), (107, 0), (21, 0)]))) (.n (.n (.l [(3, 0), (21, 0), (4, 0)]) (.l [(1, 0),
  (88, 0), (16, 0)])) (.n (.l [(4, 0), (54, 0), (9, 0)]) .e))))) (.n (.n (.n (.n (.n (.l [(0, 0), (0, 0), (1,
  0)]) (.l [(0, 0), (61, 0), (10, 0)])) (.n (.l [(2, 0), (28, 0), (5, 0)]) (.l [(2, 0), (95, 0), (17, 0)])))
  (.n (.n (.l [(2, 0), (12, 0), (3, 0)]) (.l [(6, 0), (76, 0), (13, 0)])) (.n (.l [(1, 0), (44, 0), (8, 0)])
  (.l [(1, 0), (113, 0), (24, 0)])))) (.n (.n (.n (.l [(2, 0), (3, 0), (2, 0)]) (.l [(2, 0), (70, 0), (12,
  0)])) (.n (.l [(6, 0), (35, 0), (6, 0)]) (.l [(0, 0), (104, 0), (20, 0)]))) (.n (.n (.l [(2, 0), (20, 0),
  (4, 0)]) (.l [(3, 0), (87, 0), (15, 0)])) (.n (.l [(0, 0), (54, 0), (9, 0)]) .e)))) (.n (.n (.n (.n (.l [(0,
  0), (0, 0), (1, 0)]) (.l [(1, 0), (65, 0), (11, 0)])) (.n (.l [(0, 0), (33, 0), (6, 0)]) (.l [(2, 0), (99,
  0), (18, 0)]))) (.n (.n (.l [(0, 0), (16, 0), (4, 0)]) (.l [(2, 0), (83, 0), (14, 0)])) (.n (.l [(3, 0),
  (48, 0), (8, 0)]) (.l [(5, 0), (117, 0), (28, 0)])))) (.n (.n (.n (.l [(5, 0), (6, 0), (2, 0)]) (.l [(0, 0),
  (73, 0), (12, 0)])) (.n (.l [(0, 0), (41, 0), (7, 0)]) (.l [(0, 0), (109, 0), (22, 0)]))) (.n (.n (.l [(0,
  0), (25, 0), (5, 0)]) (.l [(4, 0), (89, 0), (16, 0)])) (.n (.l [(2, 0), (56, 0), (10, 0)]) .e)))))) (.n (.n
  (.n (.n (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(0, 0), (60, 0), (10, 0)])) (.n (.l [(1, 0), (27, 0), (5,
  0)]) (.l [(1, 0), (93, 0), (17, 0)]))) (.n (.n (.l [(1, 0), (11, 0), (3, 0)]) (.l [(4, 0), (76, 0), (13,
  0)])) (.n (.l [(1, 0), (42, 0), (7, 0)]) (.l [(0, 0), (111, 0), (23, 0)])))) (.n (.n (.n (.l [(1, 0), (2,
  0), (2, 0)]) (.l [(5, 0), (67, 0), (11, 0)])) (.n (.l [(1, 0), (35, 0), (6, 0)]) (.l [(3, 0), (102, 0), (19,
  0)]))) (.n (.n (.l [(1, 0), (19, 0), (4, 0)]) (.l [(3, 0), (86, 0), (15, 0)])) (.n (.l [(1, 0), (52, 0), (9,
  0)]) .e)))) (.n (.n (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(7, 0), (62, 0), (11, 0)])) (.n (.l [(0, 0),
  (32, 0), (6, 0)]) (.l [(1, 0), (98, 0), (18, 0)]))) (.n (.n (.l [(4, 0), (14, 0), (3, 0)]) (.l [(3, 0), (81,
  0), (14, 0)])) (.n (.l [(0, 0), (49, 0), (8, 0)]) (.l [(4, 0), (116, 0), (27, 0)])))) (.n (.n (.n (.l [(4,
  0), (5, 0), (2, 0)]) (.l [(1, 0), (72, 0), (12, 0)])) (.n (.l [(0, 0), (40, 0), (7, 0)]) (.l [(2, 0), (107,
  0), (21, 0)]))) (.n (.n (.l [(0, 0), (24, 0), (5, 0)]) (.l [(2, 0), (90, 0), (16, 0)])) (.n (.l [(3, 0),
  (55, 0), (9, 0)]) .e))))) (.n (.n (.n (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(4, 0), (61, 0), (10, 0)]))
  (.n (.l [(5, 0), (27, 0), (5, 0)]) (.l [(4, 0), (95, 0), (17, 0)]))) (.n (.n (.l [(3, 0), (11, 0), (3, 0)])
  (.l [(1, 0), (78, 0), (13, 0)])) (.n (.l [(0, 0), (47, 0), (8, 0)]) (.l [(2, 0), (114, 0), (25, 0)])))) (.n
  (.n (.n (.l [(2, 0), (7, 0), (2, 0)]) (.l [(2, 0), (71, 0), (12, 0)])) (.n (.l [(1, 0), (36, 0), (7, 0)])
  (.l [(1, 0), (105, 0), (20, 0)]))) (.n (.n (.l [(4, 0), (19, 0), (4, 0)]) (.l [(5, 0), (87, 0), (15, 0)]))
  (.n (.l [(0, 0), (55, 0), (9, 0)]) .e)))) (.n (.n (.n (.n (.l [(0, 0), (0, 0), (1, 0)]) (.l [(1, 0), (66,
  0), (11, 0)])) (.n (.l [(2, 0), (33, 0), (6, 0)]) (.l [(0, 0), (101, 0), (19, 0)]))) (.n (.n (.l [(0, 0),
  (17, 0), (4, 0)]) (.l [(4, 0), (82, 0), (14, 0)])) (.n (.l [(2, 0), (49, 0), (8, 0)]) (.l [(6, 0), (118, 0),
  (29, 0)])))) (.n (.n (.n (.l [(0, 0), (9, 0), (3, 0)]) (.l [(3, 0), (74, 0), (13, 0)])) (.n (.l [(3, 0),
  (39, 0), (7, 0)]) (.l [(7, 0), (109, 0), (22, 0)]))) (.n (.n (.l [(2, 0), (25, 0), (5, 0)]) (.l [(3, 0),
  (91, 0), (16, 0)])) (.n (.l [(1, 0), (58, 0), (10, 0)]) .e))))))
def h1_wT8 : BT := .n (.n (.n (.n (.n (.n (.n (.l [(0, 2), (1, -1)]) (.l [(1, 1), (3, -1), (6, 1)])) (.n (.l
  [(0, -1), (1, 1), (5, 1), (6, -1), (7, -1)]) (.l [(0, 1), (6, -1)]))) (.n (.n (.l [(0, -1), (1, 1), (3, 1),
  (4, -1), (7, -1)]) (.l [(2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, -1)])) (.n (.l [(0, -1), (2, 1), (3,
  -1), (5, 1), (6, -1)]) (.l [(1, 1), (7, -1)])))) (.n (.n (.n (.l [(0, 1), (1, 1), (2, -1)]) (.l [(0, 1), (1,
  -1), (4, 1), (5, -1), (6, 1)])) (.n (.l [(0, -1), (1, 1), (6, 1), (7, -1)]) (.l [(0, -1), (1, 1), (3, -1),
  (4, 1)]))) (.n (.n (.l [(0, -1), (1, 1), (4, 1), (5, -1), (7, -1)]) (.l [(1, -1), (2, 1), (6, -1)])) (.n (.l
  [(1, 1), (2, -1), (3, 1), (5, -1)]) .e)))) (.n (.n (.n (.n (.l [(3, -1), (4, 2), (5, -1)]) (.l [(2, 1), (4,
  -1), (5, 1), (6, -1), (7, -1)])) (.n (.l [(0, 1), (1, -1), (2, 1), (4, -1)]) (.l [(0, 1), (5, -1), (6,
  1)]))) (.n (.n (.l [(2, -1), (3, 1), (5, 1), (6, -1)]) (.l [(3, 1), (5, -1), (6, 1), (7, -1)])) (.n (.l [(0,
  1), (1, -1), (2, 1), (3, -1), (5, 1), (6, -1)]) (.l [(3, 1), (4, -1)])))) (.n (.n (.n (.l [(2, -1), (3, 1),
  (4, 1), (5, -1)]) (.l [(4, -1), (5, 1), (6, -1), (7, 1)])) (.n (.l [(0, 1), (1, -1), (2, 1), (3, -1), (4,
  1), (5, -1)]) (.l [(0, 1), (2, -1), (3, 1)]))) (.n (.n (.l [(2, -1), (3, 1), (6, 1)]) (.l [(0, -1), (1, 1),
  (6, -1)])) (.n (.l [(0, -1), (4, 1), (6, -1)]) .e))))) (.n (.n (.n (.n (.n (.l [(1, -1), (2, 2), (3, -1),
  (7, -1)]) (.l [(0, 1), (1, -1), (3, 1), (4, -1), (6, 1)])) (.n (.l [(1, -1), (2, 1), (6, 1), (7, -1)]) (.l
  [(1, -1), (2, 1), (4, -1), (5, 1)]))) (.n (.n (.l [(1, -1), (2, 1), (4, 1), (5, -1), (7, -1)]) (.l [(4, -1),
  (6, 1), (7, 1)])) (.n (.l [(1, 1), (3, -1), (4, 1), (5, -1)]) (.l [(1, 1), (2, -1), (7, 1)])))) (.n (.n (.n
  (.l [(1, -1), (2, 1), (3, 1), (4, -1), (7, -1)]) (.l [(2, 1), (3, -1), (4, 1), (6, -1), (7, -1)])) (.n (.l
  [(1, -1), (6, 1), (7, 1)]) (.l [(0, 1), (3, -1), (4, 1)]))) (.n (.n (.l [(1, -1), (2, 1), (5, 1), (6, -1),
  (7, -1)]) (.l [(2, -1), (3, 1), (5, -1), (6, 1), (7, 1)])) (.n (.l [(0, 1), (1, -1), (3, 1), (4, -1), (5,
  1), (6, -1)]) .e)))) (.n (.n (.n (.n (.l [(5, -1), (6, 2)]) (.l [(1, 1), (2, -1), (4, 1), (6, -1)])) (.n (.l
  [(0, 1), (2, -1), (4, 1), (5, -1), (7, 1)]) (.l [(1, -1), (2, 1), (3, -1), (4, 1)]))) (.n (.n (.l [(0, 1),
  (3, 1), (4, -1), (7, -1)]) (.l [(2, 1), (3, -1), (5, 1), (7, -1)])) (.n (.l [(0, -1), (3, 1), (4, -1), (5,
  1), (6, -1)]) (.l [(5, 1), (6, -1)])))) (.n (.n (.n (.l [(4, -1), (5, 1), (6, 1)]) (.l [(0, 1), (1, -1), (5,
  1)])) (.n (.l [(0, 1), (2, -1), (5, 1), (6, -1), (7, 1)]) (.l [(0, 1), (1, -1), (2, 1), (7, -1)]))) (.n (.n
  (.l [(0, 1), (2, -1), (3, 1), (4, -1), (7, 1)]) (.l [(4, 1), (7, -1)])) (.n (.l [(2, 1), (5, -1), (7, -1)])
  .e)))))) (.n (.n (.n (.n (.n (.n (.l [(0, -1), (1, 2), (2, -1)]) (.l [(0, 1), (1, -1), (4, 1), (6, -1)]))
  (.n (.l [(0, -1), (1, 1), (2, -1), (4, 1), (5, -1), (7, 1)]) (.l [(0, -1), (1, 1), (5, -1), (6, 1)]))) (.n
  (.n (.l [(0, -1), (1, 1), (3, -1), (7, 1)]) (.l [(3, -1), (4, 1), (6, -1), (7, 1)])) (.n (.l [(0, -1), (1,
  1), (2, -1), (6, 1), (7, 1)]) (.l [(0, 1), (1, -1), (7, 1)])))) (.n (.n (.n (.l [(0, -1), (1, 1), (2, 1),
  (3, -1), (7, -1)]) (.l [(0, -1), (5, 1)])) (.n (.l [(0, -1), (1, 1), (2, -1), (5, 1), (6, -1), (7, 1)]) (.l
  [(1, -1), (3, 1)]))) (.n (.n (.l [(0, -1), (1, 1), (2, -1), (3, 1), (4, -1), (7, 1)]) (.l [(3, 1), (4, -1),
  (5, 1), (7, -1)])) (.n (.l [(1, 1), (3, -1), (5, 1), (6, -1)]) .e)))) (.n (.n (.n (.n (.l [(4, -1), (5, 2),
  (6, -1)]) (.l [(5, -1), (7, 1)])) (.n (.l [(0, 1), (5, 1), (6, -1), (7, -1)]) (.l [(0, -1), (1, 1), (4, -1),
  (5, 1)]))) (.n (.n (.l [(3, -1), (4, 1), (6, 1)]) (.l [(2, -1), (3, 1), (6, -1), (7, 1)])) (.n (.l [(0, 1),
  (2, -1), (6, 1), (7, 1)]) (.l [(4, 1), (5, -1)])))) (.n (.n (.n (.l [(3, -1), (4, 1), (5, 1), (6, -1)]) (.l
  [(1, 1), (2, -1), (4, 1), (5, -1), (6, 1)])) (.n (.l [(0, 1), (6, 1), (7, -1)]) (.l [(0, -1), (2, 1), (7,
  -1)]))) (.n (.n (.l [(0, 1), (4, 1), (5, -1), (7, -1)]) (.l [(1, -1), (2, 1), (5, -1), (6, 1)])) (.n (.l
  [(0, -1), (3, 1), (4, -1), (6, 1)]) .e))))) (.n (.n (.n (.n (.n (.l [(2, -1), (3, 2), (4, -1)]) (.l [(0,
  -1), (4, 1), (5, -1), (6, 1)])) (.n (.l [(1, -1), (5, 1), (6, -1), (7, 1)]) (.l [(2, -1), (4, 1), (7, 1)])))
  (.n (.n (.l [(1, -1), (3, 1), (4, -1), (7, 1)]) (.l [(1, 1), (2, -1), (5, 1)])) (.n (.l [(0, 1), (1, -1),
  (3, 1), (5, -1)]) (.l [(2, 1), (3, -1)])))) (.n (.n (.n (.l [(1, -1), (2, 1), (3, -1), (7, 1)]) (.l [(2, 1),
  (4, -1), (6, 1), (7, -1)])) (.n (.l [(1, 1), (4, -1)]) (.l [(0, -1), (1, 1), (2, -1), (3, 1)]))) (.n (.n (.l
  [(1, -1), (4, 1), (5, -1), (7, 1)]) (.l [(3, -1), (5, 1), (7, 1)])) (.n (.l [(0, 1), (1, -1), (2, 1), (3,
  -1), (6, 1)]) .e)))) (.n (.n (.n (.n (.l [(2, -1), (7, 2)]) (.l [(1, 1), (2, -1), (3, 1), (4, -1), (6, 1)]))
  (.n (.l [(0, -1), (2, 1), (3, -1), (4, 1), (5, -1)]) (.l [(0, 1), (4, -1), (5, 1)]))) (.n (.n (.l [(0, 1),
  (3, -1), (7, 1)]) (.l [(3, -1), (4, 1), (5, -1), (6, 1), (7, 1)])) (.n (.l [(0, -1), (2, 1), (3, -1), (6,
  1)]) (.l [(6, 1)])))) (.n (.n (.n (.l [(0, 1), (2, 1), (3, -1), (7, -1)]) (.l [(3, 1), (6, -1), (7, -1)]))
  (.n (.l [(0, -1), (3, 1), (5, -1)]) (.l [(0, -1), (7, 1)]))) (.n (.n (.l [(0, -1), (2, 1), (4, -1)]) (.l
  [(2, -1), (3, 1), (4, -1), (5, 1), (7, 1)])) (.n (.l [(1, 1), (2, -1), (3, 1), (4, -1), (5, 1), (6, -1)])
  .e))))))
def h1_nT8 : BT := .n (.n (.n (.l [(1, 0)]) (.l [(3, 0)])) (.n (.l [(1, 0)]) (.l [(5, 0)]))) (.n (.n (.l [(0,
  0)]) (.l [(4, 0)])) (.n (.l [(2, 0)]) (.l [(2, 0)])))
def h1_tT8 : SV := [(0, 613), (1, 1210), (2, 1803), (3, 1465), (4, 1117), (5, 750), (6, 376), (7, 920)]
def h1_iT8 : BT := .n (.n (.n (.n (.n (.n (.n (.n .e (.n (.n .e (.l [(60, 0)])) (.n (.l [(188, 0)]) .e))) .e)
  .e) (.n (.n (.n (.n (.n .e (.l [(0, 0)])) .e) (.n (.n .e (.l [(65, 0)])) (.n (.l [(178, 0)]) .e))) (.n .e
  (.n (.n .e (.l [(90, 0)])) (.n (.l [(139, 0)]) .e)))) (.n (.n (.n (.n .e (.l [(11, 0)])) (.n (.l [(218, 0)])
  .e)) .e) (.n (.n (.n .e (.l [(50, 0)])) (.n (.l [(193, 0)]) .e)) (.n .e (.n (.l [(128, 0)]) .e)))))) (.n (.n
  (.n (.n .e (.n (.n (.l [(247, 0)]) .e) .e)) .e) (.n (.n (.n (.n .e (.l [(18, 0)])) .e) (.n (.n .e (.l [(86,
  0)])) (.n (.l [(169, 0)]) .e))) (.n (.n (.n .e (.l [(46, 0)])) .e) .e))) (.n (.n (.n .e (.n .e (.n (.l
  [(174, 0)]) .e))) (.n (.n (.n .e (.l [(41, 0)])) (.n (.l [(214, 0)]) .e)) (.n .e (.n (.l [(146, 0)]) .e))))
  (.n .e (.n (.n .e (.n .e (.l [(119, 0)]))) .e))))) (.n (.n (.n (.n (.n (.n (.n .e (.l [(1, 0)])) .e) .e) (.n
  (.n (.n .e (.l [(23, 0)])) .e) (.n (.n .e (.l [(81, 0)])) (.n (.l [(157, 0)]) .e)))) (.n (.n (.n (.n .e (.l
  [(20, 0)])) .e) (.n (.n (.l [(244, 0)]) .e) (.n (.l [(167, 0)]) .e))) (.n .e (.n .e (.n (.l [(149, 0)])
  .e))))) (.n (.n (.n (.n (.n .e (.l [(8, 0)])) .e) (.n (.n .e (.l [(70, 0)])) (.n (.l [(172, 0)]) .e))) (.n
  (.n (.n .e (.l [(35, 0)])) .e) (.n .e (.n (.l [(152, 0)]) .e)))) (.n (.n (.n (.n .e (.l [(17, 0)])) .e) .e)
  (.n (.n .e (.n (.l [(196, 0)]) .e)) .e)))) (.n (.n (.n (.n .e (.n (.n .e (.l [(68, 0)])) .e)) (.n .e (.n .e
  (.n (.l [(145, 0)]) .e)))) (.n (.n (.n (.n .e (.l [(24, 0)])) .e) (.n .e (.n (.l [(163, 0)]) .e))) (.n (.n
  (.n .e (.l [(44, 0)])) (.n (.l [(198, 0)]) .e)) (.n .e (.n (.l [(136, 0)]) .e))))) (.n (.n (.n (.n (.n .e
  (.l [(21, 0)])) .e) .e) (.n (.n (.n .e (.l [(39, 0)])) (.n .e (.l [(116, 0)]))) (.n .e (.n (.l [(148, 0)])
  .e)))) (.n (.n (.n (.n .e (.l [(29, 0)])) (.n (.l [(209, 0)]) .e)) (.n .e (.n (.l [(151, 0)]) .e))) (.n .e
  (.n .e (.n (.l [(129, 0)]) .e)))))))) (.n (.n (.n (.n (.n (.n (.n (.n .e (.l [(6, 0)])) .e) (.n (.n .e (.l
  [(67, 0)])) .e)) (.n .e (.n .e (.n (.l [(153, 0)]) .e)))) (.n (.n (.n .e (.n .e (.l [(112, 0)]))) .e) (.n .e
  (.n (.n (.l [(238, 0)]) (.l [(98, 0)])) .e)))) (.n (.n (.n .e (.n (.n .e (.l [(72, 0)])) .e)) (.n (.n .e (.n
  .e (.l [(115, 0)]))) .e)) (.n (.n (.n .e (.n (.l [(213, 0)]) .e)) (.n (.n .e (.l [(89, 0)])) (.n (.l [(158,
  0)]) .e))) (.n (.n .e (.n (.l [(203, 0)]) .e)) (.n (.n (.l [(237, 0)]) .e) .e))))) (.n (.n (.n (.n (.n (.n
  .e (.l [(3, 0)])) (.n (.l [(231, 0)]) .e)) (.n (.n (.l [(246, 0)]) .e) (.n (.l [(179, 0)]) .e))) .e) (.n (.n
  .e (.n (.n .e (.l [(69, 0)])) (.n (.l [(170, 0)]) .e))) (.n (.n (.n .e (.l [(53, 0)])) (.n (.l [(205, 0)])
  .e)) (.n (.n .e (.l [(99, 0)])) .e)))) (.n (.n (.n (.n (.n .e (.l [(13, 0)])) (.n (.l [(229, 0)]) .e)) (.n
  .e (.n (.l [(175, 0)]) .e))) (.n (.n (.n .e (.l [(49, 0)])) .e) (.n .e (.n (.l [(156, 0)]) .e)))) (.n (.n
  (.n (.n .e (.l [(19, 0)])) (.n (.l [(215, 0)]) .e)) .e) (.n (.n (.n .e (.l [(56, 0)])) .e) .e))))) (.n (.n
  (.n (.n (.n .e (.n .e (.n (.l [(184, 0)]) .e))) (.n .e (.n (.n .e (.l [(87, 0)])) (.n (.l [(147, 0)]) .e))))
  (.n (.n (.n (.n .e (.l [(28, 0)])) .e) (.n .e (.n (.l [(177, 0)]) .e))) (.n (.n (.n .e (.l [(47, 0)])) .e)
  (.n (.n .e (.l [(101, 0)])) (.n (.l [(141, 0)]) .e))))) (.n (.n (.n (.n .e (.n (.l [(227, 0)]) .e)) (.n (.n
  .e (.l [(77, 0)])) (.n (.l [(181, 0)]) .e))) (.n (.n (.n .e (.l [(42, 0)])) (.n (.l [(197, 0)]) .e)) .e))
  (.n .e (.n (.n (.n .e (.l [(51, 0)])) (.n .e (.l [(118, 0)]))) (.n (.n .e (.l [(103, 0)])) (.n (.l [(131,
  0)]) .e)))))) (.n (.n (.n (.n (.n .e (.n .e (.l [(109, 0)]))) (.n (.n .e (.l [(75, 0)])) .e)) (.n (.n (.n .e
  (.l [(30, 0)])) (.n (.l [(217, 0)]) .e)) (.n (.n .e (.l [(85, 0)])) .e))) (.n (.n .e (.n (.n (.l [(243, 0)])
  .e) .e)) (.n (.n .e (.n (.l [(200, 0)]) .e)) .e))) (.n (.n (.n (.n .e (.n (.l [(226, 0)]) (.l [(110, 0)])))
  .e) (.n .e (.n (.n (.l [(240, 0)]) .e) .e))) (.n (.n (.n (.n .e (.l [(25, 0)])) .e) .e) (.n (.n .e (.n (.l
  [(195, 0)]) .e)) (.n .e (.n (.l [(134, 0)]) .e))))))))) (.n (.n (.n (.n (.n (.n (.n (.n .e (.n (.l [(233,
  0)]) .e)) (.n (.n .e (.l [(63, 0)])) (.n (.l [(194, 0)]) .e))) .e) (.n (.n (.n .e (.n (.l [(225, 0)]) .e))
  (.n (.n .e (.l [(80, 0)])) .e)) (.n (.n (.n .e (.l [(38, 0)])) (.n (.l [(202, 0)]) .e)) (.n .e (.n (.l
  [(143, 0)]) .e))))) (.n (.n (.n (.n .e (.n (.l [(228, 0)]) .e)) (.n (.n (.l [(245, 0)]) .e) (.n (.l [(189,
  0)]) .e))) (.n (.n (.n .e (.l [(33, 0)])) .e) (.n .e (.n (.l [(154, 0)]) .e)))) (.n (.n (.n (.n .e (.l [(34,
  0)])) .e) (.n (.n .e (.l [(76, 0)])) .e)) (.n .e (.n .e (.n (.l [(137, 0)]) .e)))))) (.n (.n (.n (.n (.n (.n
  .e (.l [(14, 0)])) (.n .e (.l [(106, 0)]))) (.n (.n .e (.l [(73, 0)])) (.n (.l [(185, 0)]) .e))) (.n (.n (.n
  .e (.l [(31, 0)])) .e) .e)) (.n (.n (.n (.n .e (.l [(22, 0)])) (.n (.l [(223, 0)]) .e)) (.n (.n .e (.l [(79,
  0)])) .e)) .e)) (.n (.n (.n (.n (.n .e (.l [(16, 0)])) .e) (.n (.n .e (.l [(78, 0)])) .e)) (.n (.n (.n .e
  (.l [(36, 0)])) .e) (.n (.n .e (.l [(88, 0)])) .e))) (.n (.n .e (.n (.n (.l [(242, 0)]) .e) .e)) (.n (.n (.n
  .e (.l [(64, 0)])) .e) (.n (.n .e (.l [(104, 0)])) (.n (.l [(133, 0)]) .e))))))) (.n (.n (.n (.n (.n .e (.n
  (.n .e (.l [(62, 0)])) .e)) (.n (.n (.n .e (.l [(45, 0)])) .e) (.n (.n .e (.l [(94, 0)])) .e))) (.n (.n (.n
  (.n .e (.l [(7, 0)])) (.n (.l [(221, 0)]) .e)) .e) (.n (.n (.n .e (.l [(55, 0)])) .e) .e))) (.n (.n (.n (.n
  (.n .e (.l [(10, 0)])) .e) .e) (.n (.n .e (.n (.l [(212, 0)]) .e)) .e)) (.n (.n (.n (.n .e (.l [(40, 0)]))
  .e) .e) (.n (.n (.n .e (.l [(59, 0)])) .e) (.n (.n .e (.l [(102, 0)])) (.n (.l [(130, 0)]) .e)))))) (.n (.n
  (.n (.n .e (.n .e (.n (.l [(180, 0)]) .e))) (.n (.n (.n .e (.l [(27, 0)])) (.n (.l [(210, 0)]) .e)) (.n (.n
  (.l [(239, 0)]) (.l [(91, 0)])) (.n (.l [(160, 0)]) .e)))) (.n .e (.n (.n (.n .e (.l [(54, 0)])) .e) (.n (.n
  (.l [(236, 0)]) (.l [(96, 0)])) (.n (.l [(132, 0)]) .e))))) (.n (.n (.n (.n (.n .e (.l [(12, 0)])) .e) (.n
  (.n .e (.l [(83, 0)])) (.n (.l [(176, 0)]) .e))) (.n (.n (.n .e (.l [(43, 0)])) .e) (.n (.n .e (.l [(92,
  0)])) .e))) (.n (.n .e (.n (.n (.l [(241, 0)]) .e) (.n (.l [(165, 0)]) .e))) (.n (.n (.n .e (.l [(58, 0)]))
  (.n (.l [(199, 0)]) .e)) (.n (.n (.l [(235, 0)]) .e) .e))))))) (.n (.n (.n (.n (.n (.n (.n .e (.n .e (.l
  [(107, 0)]))) (.n (.n .e (.l [(71, 0)])) (.n (.l [(186, 0)]) .e))) (.n (.n (.n .e (.l [(37, 0)])) (.n .e (.l
  [(113, 0)]))) .e)) (.n (.n (.n .e (.n (.l [(220, 0)]) .e)) (.n .e (.n (.l [(171, 0)]) .e))) (.n (.n (.n .e
  (.l [(48, 0)])) (.n (.l [(211, 0)]) .e)) (.n .e (.n (.l [(140, 0)]) .e))))) (.n (.n (.n (.n (.n .e (.l [(4,
  0)])) (.n (.l [(224, 0)]) (.l [(108, 0)]))) (.n .e (.n (.l [(182, 0)]) .e))) .e) (.n (.n (.n (.n .e (.l
  [(32, 0)])) (.n (.l [(219, 0)]) (.l [(111, 0)]))) (.n (.n .e (.l [(82, 0)])) (.n (.l [(155, 0)]) .e))) (.n
  (.n (.n .e (.l [(52, 0)])) .e) .e)))) (.n (.n (.n (.n (.n (.n .e (.l [(2, 0)])) (.n (.l [(230, 0)]) .e)) (.n
  .e (.n (.l [(187, 0)]) .e))) (.n .e (.n .e (.n (.l [(168, 0)]) .e)))) (.n (.n .e (.n (.n .e (.l [(84, 0)]))
  .e)) (.n .e (.n .e (.n (.l [(138, 0)]) .e))))) (.n (.n (.n .e (.n .e (.n (.l [(183, 0)]) .e))) (.n .e (.n
  (.n .e (.l [(93, 0)])) (.n (.l [(135, 0)]) .e)))) (.n (.n (.n .e (.n (.l [(222, 0)]) .e)) (.n .e (.n (.l
  [(173, 0)]) .e))) (.n (.n .e (.n (.l [(190, 0)]) .e)) .e))))) (.n (.n (.n (.n (.n (.n (.n .e (.l [(5, 0)]))
  (.n (.l [(232, 0)]) .e)) (.n .e (.n (.l [(192, 0)]) .e))) (.n (.n .e (.n .e (.l [(114, 0)]))) .e)) (.n (.n
  (.n .e (.n (.l [(216, 0)]) .e)) (.n .e (.n (.l [(164, 0)]) .e))) (.n (.n .e (.n (.l [(206, 0)]) .e)) (.n .e
  (.n (.l [(144, 0)]) .e))))) (.n (.n .e (.n (.n .e (.n (.l [(207, 0)]) .e)) (.n (.n .e (.l [(95, 0)])) (.n
  (.l [(150, 0)]) .e)))) (.n (.n .e (.n .e (.n (.l [(159, 0)]) .e))) (.n (.n (.n .e (.l [(57, 0)])) (.n (.l
  [(201, 0)]) .e)) (.n (.n (.l [(234, 0)]) .e) (.n (.l [(142, 0)]) .e)))))) (.n (.n (.n (.n (.n (.n .e (.l
  [(9, 0)])) .e) .e) (.n (.n .e (.n (.l [(204, 0)]) .e)) (.n .e (.n (.l [(162, 0)]) .e)))) (.n (.n (.n (.n .e
  (.l [(26, 0)])) .e) (.n .e (.n (.l [(161, 0)]) .e))) (.n (.n (.n .e (.l [(61, 0)])) (.n .e (.l [(117, 0)])))
  (.n (.n .e (.l [(100, 0)])) .e)))) (.n (.n (.n (.n (.n .e (.l [(15, 0)])) .e) (.n (.n .e (.l [(74, 0)])) (.n
  (.l [(166, 0)]) .e))) (.n (.n .e (.n (.l [(208, 0)]) .e)) (.n (.n .e (.l [(97, 0)])) .e))) (.n .e (.n (.n
  (.n .e (.l [(66, 0)])) (.n (.l [(191, 0)]) .e)) (.n (.n .e (.l [(105, 0)])) .e))))))))
def h1_c8 (i j : ℕ) : ℤ := coef j (h1_cT8.get i)
def h1_ci8 (i j : ℕ) : ℤ := coef j (h1_ciT8.get i)
/-- index of the simple root removed first -/
def ii8 (a : ℕ) : ℕ := key1 (h1_pT8.get a)
/-- index of the root left over -/
def pp8 (a : ℕ) : ℕ := key2 (h1_pT8.get a)
def h1_ht8 (a : ℕ) : ℕ := key3 (h1_pT8.get a)
def h1_w8 (k a : ℕ) : ℤ := coef k (h1_wT8.get a)
def h1_nb8 (a : ℕ) : ℕ := key1 (h1_nT8.get a)
def h1_t8 (k : ℕ) : ℤ := coef k h1_tT8
def h1_inv8 (z : ℤ) : ℕ := key1 (h1_iT8.get (z + 512).toNat)

theorem hchk8 : HChk 120 8 h1_c8 ii8 pp8 h1_ht8 (fun j => (geT8 j).get) (fun j => (gfT8 j).get) h1_w8 := by
  apply mkH <;> decide +kernel

theorem fchk8 : FChk 120 8 h1_c8 ii8 pp8 h1_ht8 (fun j => (geT8 j).get) (fun j => (gfT8 j).get) h1_w8 :=
  mkF hchk8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (out_all (d := 8) (by decide +kernel) (by decide +kernel)) (out_all (d := 8) (by decide +kernel) (by decide +kernel))

theorem rchk8 : RChk 120 8 h1_c8 (fun j => (geT8 j).get) (fun j => (gfT8 j).get) h1_w8 := by
  apply mkR <;> decide +kernel

theorem ichk8 : IChk 120 8 h1_c8 h1_ci8 h1_w8 h1_t8 h1_inv8 := by
  apply mkI <;> decide +kernel

/-- the basis, in the index order: positive roots, Cartan part, negative roots -/
noncomputable def G8 (K : Type) [Field K] : ℕ → SplitLie K e8Cartan :=
  Gb 120 8 ii8 pp8 (gen K e8Cartan 0) (gen K e8Cartan 1) (gen K e8Cartan 2)

section
variable (K : Type) [Field K]

theorem h1_pp8 : ∀ a < 120, 8 ≤ a → pp8 a < a := by
  intro a ha hm
  have h3 := hchk8.par a ha
  simp only [Nat.not_lt.mpr hm, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h3
  exact h3.1.2

theorem G8_e {i : ℕ} (hi : i < 8) : G8 K i = gen K e8Cartan 0 i := Gb_e (by decide) hi
theorem G8_h {i : ℕ} (hi : i < 8) : G8 K (120 + i) = gen K e8Cartan 2 i := Gb_h hi
theorem G8_f {i : ℕ} (hi : i < 8) : G8 K (128 + i) = gen K e8Cartan 1 i :=
  Gb_f (N := 120) (by decide) hi
theorem G8_out {a : ℕ} (ha : 248 ≤ a) : G8 K a = 0 := Gb_o ha
theorem G8_rec_e {a : ℕ} (h1 : 8 ≤ a) (h2 : a < 120) :
    G8 K a = ⁅G8 K (ii8 a), G8 K (pp8 a)⁆ := by
  have h3 := hchk8.par a h2
  simp only [Nat.not_lt.mpr h1, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h3
  rw [G8_e K h3.1.1]
  exact Gb_re h1_pp8 h2 h1
theorem G8_rec_f {a : ℕ} (h1 : 8 ≤ a) (h2 : a < 120) :
    G8 K (128 + a) = ⁅G8 K (128 + ii8 a), G8 K (128 + pp8 a)⁆ := by
  have h3 := hchk8.par a h2
  simp only [Nat.not_lt.mpr h1, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h3
  rw [G8_f K h3.1.1]
  exact Gb_rf h1_pp8 h2 h1

theorem top8 (T : LieSubalgebra K (SplitLie K e8Cartan))
    (h : ∀ i < 8, G8 K i ∈ T ∧ G8 K (128 + i) ∈ T) : T = ⊤ :=
  gen_span2 K _ (gen_sys K _ (c := h1_c8) (by decide +kernel) hchk8.c2) T
    (fun j hj => by rw [← G8_e K hj, ← G8_f K hj]; exact h j hj)

variable [CharZero K]

theorem h1_basis8 :
    (∀ j < 8, IsOp (G8 K) (geT8 j).get (gen K e8Cartan 0 j)) ∧
    (∀ j < 8, IsOp (G8 K) (gfT8 j).get (gen K e8Cartan 1 j)) ∧
    (∀ k < 8, ∀ a, ⁅gen K e8Cartan 2 k, G8 K a⁆ = wt 120 8 h1_w8 k a • G8 K a) ∧
    LinearIndependent K (fun a : Fin 248 => G8 K a) ∧
    Submodule.span K (Set.range fun a : Fin 248 => G8 K a) = ⊤ :=
  basis_all K (nb := h1_nb8) (by decide +kernel) rfl (by decide) fchk8 rchk8 ichk8
    (by decide +kernel) (by decide +kernel) rfl

theorem isOp_e8 : ∀ j < 8, IsOp (G8 K) (geT8 j).get (G8 K j) :=
  fun j hj => by rw [G8_e K hj]; exact (h1_basis8 K).1 j hj
theorem isOp_f8 : ∀ j < 8, IsOp (G8 K) (gfT8 j).get (G8 K (128 + j)) :=
  fun j hj => by rw [G8_f K hj]; exact (h1_basis8 K).2.1 j hj
theorem wt_h8 : ∀ k < 8, ∀ a,
    ⁅G8 K (120 + k), G8 K a⁆ = wt 120 8 h1_w8 k a • G8 K a :=
  fun k hk => by rw [G8_h K hk]; exact (h1_basis8 K).2.2.1 k hk
theorem indep8 : LinearIndependent K (fun a : Fin 248 => G8 K a) := (h1_basis8 K).2.2.2.1
theorem span8 : Submodule.span K (Set.range fun a : Fin 248 => G8 K a) = ⊤ :=
  (h1_basis8 K).2.2.2.2
end


end OMA.E8.H1

-- BEGIN HELPER 2
namespace OMA.E8

/-- `acc + c * v`, skipping `c = 0` -/
def addZ : ℤ → SV → SV → SV
  | Int.ofNat 0, _, acc => acc
  | c, v, acc => addS c v acc

def nz : ℤ → Bool
  | Int.ofNat 0 => false
  | _ => true

def ieq : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

def keysLt (n : ℕ) : SV → Bool
  | [] => true
  | p :: l => Nat.blt p.1 n && keysLt n l

def allK (p : ℕ → Bool) : SV → Bool
  | [] => true
  | q :: l => p q.1 && allK p l

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | q :: l => p q && allL p l

def dep : BT → ℕ → Bool
  | .e, _ => true
  | .l _, _ => true
  | .n x y, d => match d with
    | 0 => false
    | d + 1 => dep x d && dep y d

/-- all entries of the tree at indices `≥ n` are empty (trees of depth at most 8) -/
def hiE (n : ℕ) (T : BT) : Bool := dep T 8 && allB (256 - n) (fun i => isNil (T.get (n + i)))

/-- step `c` of: `N` is the commutator of `Mx` and `My` -/
def ckComm (Mx My N : BT) (c : ℕ) : Bool :=
  isNil (addS (-1) (N.get c) (addS (-1) (ap My.get (Mx.get c)) (ap Mx.get (My.get c))))

def sumC (c : ℕ) : List (ℤ × BT × ℕ) → SV
  | [] => []
  | t :: l => addS t.1 (t.2.1.get c) (sumC c l)

def sumU : List (ℤ × BT × ℕ) → SV
  | [] => []
  | t :: l => (t.2.2, t.1) :: sumU l

/-- step `c` of: `M` is the combination `L` of the operators in `L` -/
def ckComb (L : List (ℤ × BT × ℕ)) (M : BT) (c : ℕ) : Bool :=
  isNil (addS (-1) (M.get c) (sumC c L))

/-- step `a` of: `Mt` is the transpose of `M` -/
def ckTr (M Mt : BT) (a : ℕ) : Bool :=
  allK (fun k => ieq (coef a (Mt.get k)) (coef k (M.get a))) (M.get a) &&
  allK (fun k => ieq (coef k (Mt.get a)) (coef a (M.get k))) (Mt.get a)

/-- a word in the operators; the head is applied last -/
def wd (ops : ℕ → BT) : List ℕ → SV → SV
  | [], v => v
  | o :: w, v => ap (ops o).get (wd ops w v)

def evP (ops : ℕ → BT) : List (ℤ × List ℕ) → SV → SV
  | [], _ => []
  | t :: l, v => addS t.1 (wd ops t.2 v) (evP ops l v)

/-- step `a` of: `FT` holds the images of the basis under the word `W` -/
def ckImg (ops : ℕ → BT) (W : List ℕ) (FT : BT) (a : ℕ) : Bool :=
  isNil (addS (-1) (FT.get a) (wd ops W [(a, 1)]))

def ckR1 (ops : ℕ → BT) (P : List (ℤ × List ℕ)) (FT : BT) (w φ : SV) (a : ℕ) : Bool :=
  isNil (addZ (-(coef a φ)) w (evP ops P (FT.get a)))

def ckR2 (ops : ℕ → BT) (P : List (ℤ × List ℕ)) (FT : BT) (w w' φ φ' : SV) (a : ℕ) : Bool :=
  isNil (addZ (-(coef a φ)) w (addZ (-(coef a φ')) w' (evP ops P (FT.get a))))

def ckLam (ops : ℕ → BT) (lam : List (ℤ × List ℕ)) (w w' : SV) (D2 : ℤ) : Bool :=
  isNil (addS (-1) w' (evP ops lam w)) && isNil (addS (-D2) w (evP ops lam w'))

def stp : List (ℕ × ℕ × ℤ) → ℕ → ℕ × ℕ × ℤ
  | [], _ => (0, 0, 0)
  | t :: _, 0 => t
  | _ :: l, j + 1 => stp l j

/-- `c • U k = op o (U src)`, `src < k`, `c ≠ 0` for the step `(o, src, c)` -/
def ckStep (op : ℕ → BT) (U : BT) (k : ℕ) : ℕ × ℕ × ℤ → Bool
  | (o, src, c) => Nat.blt src k && (nz c &&
      isNil (addS (-c) (U.get k) (ap (op o).get (U.get src))))

def stepOp (nO : ℕ) (ops : ℕ → BT) (opW : BT) (o : ℕ) : BT :=
  match Nat.beq o nO with
  | true => opW
  | false => ops o

/-- `c • G t = Σ x_k • U k` with all `k < N`, `c ≠ 0` for the target `(c, t, x)` -/
def ckTg (N : ℕ) (U : BT) : ℤ × ℕ × SV → Bool
  | (c, t, x) => nz c && (keysLt N x && isNil (addS (-c) [(t, 1)] (ap U.get x)))

def finE (a : ℕ) (sS ell : BT) (qv : SV) : ℕ → SV → SV
  | 0, acc => acc
  | k + 1, acc => addZ (coef a (sS.get k) * coef k qv) (ell.get k) (finE a sS ell qv k acc)

def ckFin (nS NV : ℕ) (sS ell V : BT) (qv : SV) (c0 : ℤ) (B : BT) (a : ℕ) : Bool :=
  keysLt NV (B.get a) &&
    isNil (addS (-c0) [(a, 1)] (finE a sS ell qv nS (ap V.get (B.get a))))

def ckDual (sS ell : BT) (k j : ℕ) : Bool :=
  match Nat.beq j k with
  | true => nz (dot (ell.get k) (sS.get j))
  | false => ieq (dot (ell.get k) (sS.get j)) 0

def opOf : List BT → ℕ → BT
  | [], _ => .e
  | t :: _, 0 => t
  | _ :: l, o + 1 => opOf l o

def gvOf (sS : BT) : List ℕ → ℕ → SV
  | [], _ => []
  | k :: _, 0 => sS.get k
  | _ :: l, o + 1 => gvOf sS l o

section basics

theorem addZ_ev {V : Type} [AddCommGroup V] (G : ℕ → V) (c u acc) :
    ev G (addZ c u acc) = c • ev G u + ev G acc := by
  unfold addZ
  split
  · have : (Int.ofNat 0) = 0 := rfl
    rw [this, zero_smul, zero_add]
  · exact ev_addS G _ _ _

theorem nz_spec {c : ℤ} (h : nz c = true) : c ≠ 0 := by
  rintro rfl
  exact absurd h (by decide)

theorem ieq_spec {a b : ℤ} (h : ieq a b = true) : a = b := by
  unfold ieq at h
  split at h
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · exact absurd h (by decide)

theorem ev_nil {V : Type} [AddCommGroup V] (G : ℕ → V) {u : SV} (h : isNil u = true) :
    ev G u = 0 := by
  cases u with
  | nil => rfl
  | cons p l => simp [isNil] at h

theorem nil_of_isNil {u : SV} (h : isNil u = true) : u = [] := by
  cases u with
  | nil => rfl
  | cons p l => simp [isNil] at h

theorem keysLt_spec {n : ℕ} {v : SV} (h : keysLt n v = true) : ∀ p ∈ v, p.1 < n := by
  induction v with
  | nil => intro p hp; simp at hp
  | cons q l ih =>
    simp only [keysLt, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_of_ble_eq_true h.1
    · exact ih h.2 p hp

theorem allK_spec {p : ℕ → Bool} {v : SV} (h : allK p v = true) : ∀ q ∈ v, p q.1 = true := by
  induction v with
  | nil => intro p hp; simp at hp
  | cons q l ih =>
    simp only [allK, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem allL_spec {α : Type} {p : α → Bool} {v : List α} (h : allL p v = true) :
    ∀ q ∈ v, p q = true := by
  induction v with
  | nil => intro p hp; simp at hp
  | cons q l ih =>
    simp only [allL, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

/-- chunking: from a check on `[a, a+m)` extend a statement known below `a` -/
theorem rng_ext {p : ℕ → Bool} {a : ℕ} (m : ℕ) (h0 : ∀ k < a, p k = true)
    (h : allB m (fun i => p (a + i)) = true) : ∀ k < a + m, p k = true := by
  intro k hk
  by_cases hka : k < a
  · exact h0 k hka
  · have := allB_spec h (k - a) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

theorem rng0 {p : ℕ → Prop} : ∀ k < 0, p k := fun k hk => absurd hk (Nat.not_lt_zero k)

theorem all3 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i < 3, p i := by
  intro i hi
  interval_cases i <;> assumption

theorem all4 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ i < 4, p i := by
  intro i hi
  interval_cases i <;> assumption

theorem all5 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) :
    ∀ i < 5, p i := by
  intro i hi
  interval_cases i <;> assumption

theorem dep_spec {T : BT} : ∀ {d : ℕ}, dep T d = true → ∀ c, 2 ^ d ≤ c → T.get c = [] := by
  induction T with
  | e => intro d _ c _; rfl
  | l v =>
    intro d _ c hc
    have : 0 < 2 ^ d := Nat.pow_pos (by norm_num)
    cases c with
    | zero => omega
    | succ c => rfl
  | n x y ihx ihy =>
    intro d h c hc
    cases d with
    | zero => simp [dep] at h
    | succ d =>
      simp only [dep, Bool.and_eq_true] at h
      have h2 : 2 ^ d ≤ c / 2 := by rw [pow_succ] at hc; omega
      unfold BT.get
      split
      · exact ihx h.1 _ h2
      · exact ihy h.2 _ h2

theorem hiE_spec {n : ℕ} {T : BT} (h : hiE n T = true) : ∀ c, n ≤ c → T.get c = [] := by
  simp only [hiE, Bool.and_eq_true] at h
  intro c hc
  by_cases h2 : 256 ≤ c
  · exact dep_spec h.1 c (by norm_num; exact h2)
  · have := allB_spec h.2 (c - n) (by omega)
    rw [Nat.add_sub_cancel' hc] at this
    exact nil_of_isNil this

theorem coef_cons (a : ℕ) (p : ℕ × ℤ) (l : SV) :
    coef a (p :: l) = (if a = p.1 then p.2 else 0) + coef a l := by
  rw [coef]
  split
  · rename_i h
    rw [if_pos (Nat.eq_of_beq_eq_true h)]
  · rename_i h
    rw [if_neg (Nat.ne_of_beq_eq_false h), zero_add]

theorem coef_zero {k : ℕ} {v : SV} (h : ∀ p ∈ v, p.1 ≠ k) : coef k v = 0 := by
  induction v with
  | nil => rfl
  | cons p l ih =>
    unfold coef
    split
    · rename_i hb
      exact absurd (Nat.eq_of_beq_eq_true hb).symm (h p (by simp))
    · exact ih fun q hq => h q (by simp [hq])

theorem ckTr_spec {n : ℕ} {M Mt : BT} (h : ∀ a < n, ckTr M Mt a = true) :
    ∀ a < n, ∀ k < n, coef a (Mt.get k) = coef k (M.get a) := by
  intro a ha k hk
  have h1 := h a ha
  have h2 := h k hk
  simp only [ckTr, Bool.and_eq_true] at h1 h2
  by_cases hm : ∃ p ∈ M.get a, p.1 = k
  · obtain ⟨p, hp, rfl⟩ := hm
    exact ieq_spec (allK_spec h1.1 p hp)
  · by_cases hm' : ∃ p ∈ Mt.get k, p.1 = a
    · obtain ⟨p, hp, rfl⟩ := hm'
      exact ieq_spec (allK_spec h2.2 p hp)
    · push Not at hm hm'
      rw [coef_zero hm, coef_zero hm']

theorem ev_map {V W : Type} [AddCommGroup V] [AddCommGroup W] (f : V →+ W) (G : ℕ → V) (v : SV) :
    f (ev G v) = ev (fun a => f (G a)) v := by
  induction v with
  | nil => simp [ev]
  | cons p l ih => simp only [ev, map_add, map_zsmul, ih]

end basics

section lie
variable {F : Type} [Field F] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra F 𝔤]

/-- coordinates with respect to the basis `G a`, `a < n` -/
structure Crd (F : Type) [Field F] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra F 𝔤]
    (G : ℕ → 𝔤) (n : ℕ) where
  crd : ℕ → 𝔤 →ₗ[F] F
  G0 : ∀ a, n ≤ a → G a = 0
  crd_G : ∀ a < n, ∀ b < n, crd a (G b) = if a = b then 1 else 0
  crd0 : ∀ a, n ≤ a → crd a = 0
  inj : ∀ y z : 𝔤, (∀ a < n, crd a y = crd a z) → y = z
  ext : ∀ {W : Type} [AddCommGroup W] [Module F W] (f g : 𝔤 →ₗ[F] W),
    (∀ a < n, f (G a) = g (G a)) → f = g
  sum : ∀ y : 𝔤, y = ∑ a ∈ Finset.range n, crd a y • G a

noncomputable def mkCrd (G : ℕ → 𝔤) {n : ℕ} (hG0 : ∀ a, n ≤ a → G a = 0)
    (hli : LinearIndependent F (fun a : Fin n => G a))
    (hsp : Submodule.span F (Set.range fun a : Fin n => G a) = ⊤) : Crd F G n where
  crd a := if h : a < n then (Module.Basis.mk hli hsp.ge).coord ⟨a, h⟩ else 0
  G0 := hG0
  crd_G a ha b hb := by
    have h := (Module.Basis.mk hli hsp.ge).repr_self_apply ⟨b, hb⟩ ⟨a, ha⟩
    rw [Module.Basis.mk_apply] at h
    rw [dif_pos ha, Module.Basis.coord_apply, h]
    simp only [Fin.mk.injEq, eq_comm]
  crd0 a ha := dif_neg (by omega)
  inj y z h := by
    refine (Module.Basis.mk hli hsp.ge).ext_elem fun i => ?_
    have := h i i.2
    simpa only [dif_pos i.2, Module.Basis.coord_apply] using this
  ext f g h := by
    refine (Module.Basis.mk hli hsp.ge).ext fun i => ?_
    rw [Module.Basis.mk_apply]
    exact h i i.2
  sum y := by
    have h := (Module.Basis.mk hli hsp.ge).sum_repr y
    rw [Finset.sum_range]
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.mk_apply, dif_pos i.2, Module.Basis.coord_apply]

variable {G : ℕ → 𝔤} {n : ℕ} (C : Crd F G n)

/-- the linear form of a covector -/
def Crd.cv (φ : SV) : 𝔤 →ₗ[F] F := ev C.crd φ

theorem Crd.cv_apply (φ : SV) (y : 𝔤) : C.cv φ y = ev (fun a => C.crd a y) φ := by
  unfold Crd.cv
  exact ev_map (LinearMap.applyₗ (R := F) (M₂ := F) y).toAddMonoidHom C.crd φ

theorem Crd.cv_eqv {u v : SV} (h : eqv u v = true) : C.cv u = C.cv v := ev_eq_of_eqv _ h

theorem Crd.cv_addS (c : ℤ) (u acc : SV) : C.cv (addS c u acc) = c • C.cv u + C.cv acc :=
  ev_addS _ _ _ _

theorem Crd.crd_ev {a : ℕ} (ha : a < n) (v : SV) : C.crd a (ev G v) = ((coef a v : ℤ) : F) := by
  induction v with
  | nil => simp [ev, coef]
  | cons p l ih =>
    rw [ev, map_add, map_zsmul, ih, coef_cons]
    by_cases hp : p.1 < n
    · rw [C.crd_G a ha p.1 hp]
      split_ifs <;> simp
    · rw [C.G0 p.1 (by omega), if_neg (by omega)]
      simp

theorem Crd.cv_G {b : ℕ} (hb : b < n) (φ : SV) : C.cv φ (G b) = ((coef b φ : ℤ) : F) := by
  rw [C.cv_apply]
  induction φ with
  | nil => simp [ev, coef]
  | cons p l ih =>
    rw [ev, ih, coef_cons]
    by_cases hp : p.1 < n
    · rw [C.crd_G p.1 hp b hb]
      by_cases h : p.1 = b
      · rw [if_pos h, if_pos h.symm]; simp
      · rw [if_neg h, if_neg (Ne.symm h)]; simp
    · rw [C.crd0 p.1 (by omega), if_neg (by omega)]
      simp

theorem Crd.cv_ev {φ : SV} (h : keysLt n φ = true) (v : SV) :
    C.cv φ (ev G v) = ((dot φ v : ℤ) : F) := by
  rw [C.cv_apply]
  replace h := keysLt_spec h
  induction φ with
  | nil => simp [ev, dot]
  | cons p l ih =>
    rw [ev, dot, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), C.crd_ev (h p List.mem_cons_self)]
    simp

theorem isNil_add {V : Type} [AddCommGroup V] (G : ℕ → V) {c u acc}
    (h : isNil (addS c u acc) = true) : c • ev G u + ev G acc = 0 := by
  rw [← ev_addS]; exact ev_nil G h

/-- commutator of two operators -/
theorem IsOp.comm {Mx My N : BT} {x y : 𝔤} (hG0 : ∀ a, n ≤ a → G a = 0)
    (hx : IsOp G Mx.get x) (hy : IsOp G My.get y)
    (h : ∀ c < n, ckComm Mx My N c = true) (hN : hiE n N = true) : IsOp G N.get ⁅x, y⁆ := by
  intro c
  by_cases hc : c < n
  · have h1 := isNil_add G (h c hc)
    rw [ev_addS, ← hx.ap, ← hy.ap, ← hx c, ← hy c] at h1
    rw [lie_lie]
    simp only [neg_smul, one_smul] at h1
    rw [neg_add_eq_zero] at h1
    rw [h1]; abel
  · rw [hG0 c (by omega), hiE_spec hN c (by omega), lie_zero]; rfl

theorem IsOp.row {Mx My N : BT} {i p r : ℕ} (hG0 : ∀ a, n ≤ a → G a = 0)
    (hx : IsOp G Mx.get (G i)) (hy : IsOp G My.get (G p))
    (hr : eqv (Mx.get p) [(r, 1)] = true)
    (h : ∀ c < n, ckComm Mx My N c = true) (hN : hiE n N = true) : IsOp G N.get (G r) := by
  have h1 := IsOp.comm hG0 hx hy h hN
  have h2 : ⁅G i, G p⁆ = G r := by
    rw [hx p, ev_eq_of_eqv G hr]; simp [ev]
  rwa [h2] at h1

theorem IsOp.comb {L : List (ℤ × BT × ℕ)} {M : BT} {s : SV} (hG0 : ∀ a, n ≤ a → G a = 0)
    (hL : ∀ t ∈ L, IsOp G t.2.1.get (G t.2.2))
    (h : ∀ c < n, ckComb L M c = true) (hM : hiE n M = true) (hs : eqv (sumU L) s = true) :
    IsOp G M.get (ev G s) := by
  have key : ∀ c, ev G (sumC c L) = ⁅ev G (sumU L), G c⁆ := by
    intro c
    clear h hs
    induction L with
    | nil => simp [sumC, sumU, ev]
    | cons t l ih =>
      simp only [sumC, sumU, ev_addS, ev, add_lie, zsmul_lie]
      rw [ih fun q hq => hL q (List.mem_cons_of_mem _ hq), hL t List.mem_cons_self c]
  intro c
  by_cases hc : c < n
  · have h1 := isNil_add G (h c hc)
    rw [key, ev_eq_of_eqv G hs] at h1
    simp only [neg_smul, one_smul] at h1
    exact (neg_add_eq_zero.mp h1).symm
  · rw [hG0 c (by omega), hiE_spec hM c (by omega), lie_zero]; rfl

/-- all operators of the list belong to the generators -/
def OpsOK (G : ℕ → 𝔤) (sS : BT) (opl : List BT) (gens : List ℕ) : Prop :=
  ∀ o, IsOp G (opOf opl o).get (ev G (gvOf sS gens o))

theorem OpsOK.nil (sS : BT) : OpsOK G sS [] [] := by
  intro o a
  simp [opOf, gvOf, ev, BT.get]

theorem OpsOK.cons {sS : BT} {M : BT} {k : ℕ} {opl : List BT} {gens : List ℕ}
    (h : IsOp G M.get (ev G (sS.get k))) (hl : OpsOK G sS opl gens) :
    OpsOK G sS (M :: opl) (k :: gens) := by
  intro o
  cases o with
  | zero => exact h
  | succ o => exact hl o

def TrOK (A B : List BT) : Prop :=
  ∀ o, (∀ a < 248, ckTr (opOf A o) (opOf B o) a = true) ∧ hiE 248 (opOf B o) = true

theorem TrOK.nil : TrOK [] [] := by
  intro o
  refine ⟨fun a _ => ?_, ?_⟩
  · rfl
  · rfl

theorem TrOK.cons {M N : BT} {A B : List BT} (h : ∀ a < 248, ckTr M N a = true)
    (h' : hiE 248 N = true) (hl : TrOK A B) : TrOK (M :: A) (N :: B) := by
  intro o
  cases o with
  | zero => exact ⟨h, h'⟩
  | succ o => exact hl o

/-- words and polynomials in the operators as linear maps -/
noncomputable def wdL (F : Type) [Field F] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra F 𝔤] (x : ℕ → 𝔤) :
    List ℕ → 𝔤 →ₗ[F] 𝔤
  | [] => LinearMap.id
  | o :: w => (LieAlgebra.ad F 𝔤 (x o) : 𝔤 →ₗ[F] 𝔤) ∘ₗ wdL F x w

noncomputable def evPL (F : Type) [Field F] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra F 𝔤] (x : ℕ → 𝔤) :
    List (ℤ × List ℕ) → 𝔤 →ₗ[F] 𝔤
  | [] => 0
  | t :: l => t.1 • wdL F x t.2 + evPL F x l

variable {x : ℕ → 𝔤} {ops : ℕ → BT}

theorem wdL_ev (hx : ∀ o, IsOp G (ops o).get (x o)) (W : List ℕ) (v : SV) :
    wdL F x W (ev G v) = ev G (wd ops W v) := by
  induction W with
  | nil => rfl
  | cons o w ih =>
    simp only [wdL, wd, LinearMap.comp_apply, ih, LieAlgebra.ad_apply]
    exact (hx o).ap _

theorem evPL_ev (hx : ∀ o, IsOp G (ops o).get (x o)) (P : List (ℤ × List ℕ)) (v : SV) :
    evPL F x P (ev G v) = ev G (evP ops P v) := by
  induction P with
  | nil => rfl
  | cons t l ih =>
    simp only [evPL, evP, LinearMap.add_apply, LinearMap.smul_apply, ih, wdL_ev hx, ev_addS]

theorem wdL_mem {T : LieSubalgebra F 𝔤} (hT : ∀ o, x o ∈ T) (W : List ℕ) {y : 𝔤} (hy : y ∈ T) :
    wdL F x W y ∈ T := by
  induction W with
  | nil => exact hy
  | cons o w ih => exact T.lie_mem (hT o) ih

theorem evPL_mem {T : LieSubalgebra F 𝔤} (hT : ∀ o, x o ∈ T) (P : List (ℤ × List ℕ)) {y : 𝔤}
    (hy : y ∈ T) : evPL F x P y ∈ T := by
  induction P with
  | nil => exact T.zero_mem
  | cons t l ih => exact add_mem (zsmul_mem (wdL_mem hT _ hy) _) ih

theorem img_spec (hx : ∀ o, IsOp G (ops o).get (x o)) {W : List ℕ} {FT : BT}
    {a : ℕ} (h : ckImg ops W FT a = true) : wdL F x W (G a) = ev G (FT.get a) := by
  have h1 := isNil_add G h
  rw [← wdL_ev (F := F) hx] at h1
  simp only [neg_smul, one_smul, ev, add_zero] at h1
  exact (neg_add_eq_zero.mp h1).symm

include C in
theorem R1_spec (hx : ∀ o, IsOp G (ops o).get (x o)) {W : List ℕ} {FT : BT}
    (hF : ∀ a < n, ckImg ops W FT a = true) {P : List (ℤ × List ℕ)} {w φ : SV}
    (h : ∀ a < n, ckR1 ops P FT w φ a = true) (y : 𝔤) :
    evPL F x P (wdL F x W y) = C.cv φ y • ev G w := by
  have : evPL F x P ∘ₗ wdL F x W = (C.cv φ).smulRight (ev G w) := by
    refine C.ext _ _ fun a ha => ?_
    have h1 := ev_nil G (h a ha)
    rw [LinearMap.comp_apply, img_spec hx (hF a ha), evPL_ev hx, LinearMap.smulRight_apply,
      C.cv_G ha, Int.cast_smul_eq_zsmul]
    rw [addZ_ev, neg_smul] at h1
    exact (neg_add_eq_zero.mp h1).symm
  exact LinearMap.congr_fun this y

include C in
theorem R2_spec (hx : ∀ o, IsOp G (ops o).get (x o)) {W : List ℕ} {FT : BT}
    (hF : ∀ a < n, ckImg ops W FT a = true) {P : List (ℤ × List ℕ)} {w w' φ φ' : SV}
    (h : ∀ a < n, ckR2 ops P FT w w' φ φ' a = true) (y : 𝔤) :
    evPL F x P (wdL F x W y) = C.cv φ y • ev G w + C.cv φ' y • ev G w' := by
  have : evPL F x P ∘ₗ wdL F x W =
      (C.cv φ).smulRight (ev G w) + (C.cv φ').smulRight (ev G w') := by
    refine C.ext _ _ fun a ha => ?_
    have h1 := ev_nil G (h a ha)
    rw [LinearMap.comp_apply, img_spec hx (hF a ha), evPL_ev hx, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.smulRight_apply,
      C.cv_G ha, C.cv_G ha, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    rw [addZ_ev, addZ_ev, neg_smul, neg_smul] at h1
    rw [neg_add_eq_zero] at h1
    rw [h1]; abel
  exact LinearMap.congr_fun this y

theorem lam_spec (hx : ∀ o, IsOp G (ops o).get (x o)) {lam : List (ℤ × List ℕ)} {w w' : SV}
    {D2 : ℤ} (h : ckLam ops lam w w' D2 = true) :
    evPL F x lam (ev G w) = ev G w' ∧ evPL F x lam (ev G w') = (D2 : F) • ev G w := by
  simp only [ckLam, Bool.and_eq_true] at h
  have h1 := isNil_add G h.1
  have h2 := isNil_add G h.2
  rw [neg_smul, neg_add_eq_zero] at h1 h2
  rw [one_smul] at h1
  exact ⟨by rw [evPL_ev hx, h1], by rw [evPL_ev hx, ← h2, Int.cast_smul_eq_zsmul]⟩

/-- transposed operators act on covectors by precomposition -/
theorem cv_tr {M Mt : BT} {z : 𝔤} (hz : IsOp G M.get z)
    (h : ∀ a < n, ckTr M Mt a = true) (hMt : hiE n Mt = true) (φ : SV) (y : 𝔤) :
    C.cv (ap Mt.get φ) y = C.cv φ ⁅z, y⁆ := by
  have key : ∀ k, C.cv (Mt.get k) = C.crd k ∘ₗ (LieAlgebra.ad F 𝔤 z : 𝔤 →ₗ[F] 𝔤) := by
    intro k
    by_cases hk : k < n
    · refine C.ext _ _ fun a ha => ?_
      rw [C.cv_G ha, LinearMap.comp_apply, LieAlgebra.ad_apply, hz a, C.crd_ev hk,
        ckTr_spec h a ha k hk]
    · rw [hiE_spec hMt k (by omega), C.crd0 k (by omega)]
      simp [Crd.cv, ev]
  induction φ with
  | nil => simp [ap, Crd.cv, ev]
  | cons p l ih =>
    simp only [ap]
    rw [C.cv_addS, LinearMap.add_apply, ih, key]
    simp only [Crd.cv, ev, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LieAlgebra.ad_apply]

section char
variable [CharZero F]

theorem mem_of_zsmul (T : LieSubalgebra F 𝔤) {c : ℤ} (hc : c ≠ 0) {y : 𝔤} (h : c • y ∈ T) :
    y ∈ T := by
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [← Int.cast_smul_eq_zsmul F] at h
  have := T.smul_mem ((c : F)⁻¹) h
  rwa [smul_smul, inv_mul_cancel₀ hc', one_smul] at this

/-- the vectors `U k` lie in `T` -/
theorem chain (T : LieSubalgebra F 𝔤) (hx : ∀ o, IsOp G (ops o).get (x o)) (hT : ∀ o, x o ∈ T)
    {U : BT} {m N : ℕ} (h0 : ∀ k < m, ev G (U.get k) ∈ T) {st : List (ℕ × ℕ × ℤ)}
    (h : ∀ j < N, ckStep ops U (m + j) (stp st j) = true) :
    ∀ k < m + N, ev G (U.get k) ∈ T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkm : k < m
    · exact h0 k hkm
    · have h1 := h (k - m) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at h1
      revert h1
      generalize stp st (k - m) = q
      obtain ⟨o, src, c⟩ := q
      intro h1
      simp only [ckStep, Bool.and_eq_true] at h1
      have hs : src < k := Nat.le_of_ble_eq_true h1.1
      have h2 := isNil_add G h1.2.2
      rw [neg_smul, neg_add_eq_zero, ← (hx o).ap] at h2
      refine mem_of_zsmul T (nz_spec h1.2.1) ?_
      rw [h2]
      exact T.lie_mem (hT o) (ih src hs (by omega))

theorem stepOp_isOp {nO : ℕ} {opW : BT} {w : 𝔤} (hx : ∀ o, IsOp G (ops o).get (x o))
    (hw : IsOp G opW.get w) (o : ℕ) :
    IsOp G (stepOp nO ops opW o).get (if o = nO then w else x o) := by
  unfold stepOp
  split
  · rename_i h; rw [if_pos (Nat.eq_of_beq_eq_true h)]; exact hw
  · rename_i h; rw [if_neg (Nat.ne_of_beq_eq_false h)]; exact hx o

omit [CharZero F] in
theorem ev_mem (T : LieSubalgebra F 𝔤) {H : ℕ → 𝔤} {v : SV} (h : ∀ p ∈ v, H p.1 ∈ T) :
    ev H v ∈ T := by
  induction v with
  | nil => exact T.zero_mem
  | cons p l ih =>
    exact add_mem (zsmul_mem (h p List.mem_cons_self) _)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem ap_U (U : BT) (v : SV) : ev G (ap U.get v) = ev (fun k => ev G (U.get k)) v := by
  induction v with
  | nil => rfl
  | cons p l ih => simp only [ap, ev, ev_addS, ih]

theorem target_mem (T : LieSubalgebra F 𝔤) {U : BT} {N : ℕ} (hU : ∀ k < N, ev G (U.get k) ∈ T)
    {t : ℤ × ℕ × SV} (h : ckTg N U t = true) : G t.2.1 ∈ T := by
  obtain ⟨c, t, v⟩ := t
  simp only [ckTg, Bool.and_eq_true] at h
  have h1 := isNil_add G h.2.2
  rw [neg_smul, neg_add_eq_zero, ap_U] at h1
  simp only [ev, one_smul, add_zero] at h1
  refine mem_of_zsmul T (nz_spec h.1) ?_
  rw [h1]
  exact ev_mem T fun p hp => hU p.1 (keysLt_spec h.2.1 p hp)

/-- the data and the checks of the maximality proof -/
structure Cert where
  /-- basis of `S`: `s k`, `k < 31` -/
  sS : BT
  /-- generators of `S`: indices into `sS` -/
  gens : List ℕ
  /-- operators of the generators -/
  opl : List BT
  /-- their transposes -/
  opTl : List BT
  /-- covectors: `V 0..2 = phi1`, `V (3+2i) = phi2 i`, `V (4+2i) = phi2' i` -/
  V : BT
  nV : ℕ
  st3 : List (ℕ × ℕ × ℤ)
  W1 : List ℕ
  FT1 : BT
  poly1 : ℕ → List (ℤ × List ℕ)
  w1 : SV
  opW1 : BT
  U1 : BT
  n1 : ℕ
  st1 : List (ℕ × ℕ × ℤ)
  tg1 : List (ℤ × ℕ × SV)
  W2 : List ℕ
  FT2 : BT
  poly2 : ℕ → List (ℤ × List ℕ)
  w2 : SV
  w2' : SV
  opW2 : BT
  U2 : BT
  n2 : ℕ
  st2 : List (ℕ × ℕ × ℤ)
  tg2 : List (ℤ × ℕ × SV)
  lam : List (ℤ × List ℕ)
  D2 : ℤ
  ell : BT
  qv : SV
  c0 : ℤ
  B : BT
  a0 : ℕ
  hgens : allL (fun k => Nat.blt k 31) gens = true
  hTr : TrOK opl opTl
  hF1 : ∀ a < 248, ckImg (opOf opl) W1 FT1 a = true
  hR1 : ∀ i < 3, ∀ a < 248, ckR1 (opOf opl) (poly1 i) FT1 w1 (V.get i) a = true
  hU1w : eqv (U1.get 0) w1 = true
  hU1s : ∀ k < 31, eqv (U1.get (1 + k)) (sS.get k) = true
  hU1 : ∀ j < n1, ckStep (stepOp 11 (opOf opl) opW1) U1 (32 + j) (stp st1 j) = true
  hT1 : allL (ckTg (32 + n1) U1) tg1 = true
  hT1c : tg1.map (fun t => t.2.1) = [0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 132, 133, 134, 135]
  hF2 : ∀ a < 248, ckImg (opOf opl) W2 FT2 a = true
  hR2 : ∀ i < 5, ∀ a < 248,
    ckR2 (opOf opl) (poly2 i) FT2 w2 w2' (V.get (3 + 2 * i)) (V.get (4 + 2 * i)) a = true
  hlam : ckLam (opOf opl) lam w2 w2' D2 = true
  hU2w : eqv (U2.get 0) w2 = true
  hU2s : ∀ k < 31, eqv (U2.get (1 + k)) (sS.get k) = true
  hU2 : ∀ j < n2, ckStep (stepOp 11 (opOf opl) opW2) U2 (32 + j) (stp st2 j) = true
  hT2 : allL (ckTg (32 + n2) U2) tg2 = true
  hT2c : tg2.map (fun t => t.2.1) = [0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 132, 133, 134, 135]
  hV : ∀ j < nV, ckStep (opOf opTl) V (13 + j) (stp st3 j) = true
  hc0 : nz c0 = true
  hfin : ∀ a < 248, ckFin 31 (13 + nV) sS ell V qv c0 B a = true
  hP : ∀ k < 31, ieq (dot (V.get 0) (sS.get k)) 0 = true
  hPk : keysLt 248 (V.get 0) = true
  hPa : Nat.blt a0 248 = true
  hP0 : nz (coef a0 (V.get 0)) = true

omit [CharZero F] in
theorem gv_mem {sS : BT} (T : LieSubalgebra F 𝔤) (hs : ∀ k < 31, ev G (sS.get k) ∈ T) :
    ∀ {gens : List ℕ}, allL (fun k => Nat.blt k 31) gens = true →
    ∀ o, ev G (gvOf sS gens o) ∈ T := by
  intro gens
  induction gens with
  | nil => intro _ o; exact T.zero_mem
  | cons k l ih =>
    intro h o
    simp only [allL, Bool.and_eq_true] at h
    cases o with
    | zero => exact hs k (Nat.le_of_ble_eq_true h.1)
    | succ o => exact ih h.2 o

/-- the common end of cases 1 and 2 -/
theorem top_of_mem (hx : ∀ o, IsOp G (ops o).get (x o)) {sS : BT} (T : LieSubalgebra F 𝔤)
    (hs : ∀ k < 31, ev G (sS.get k) ∈ T) (hT : ∀ o, x o ∈ T)
    (htop : ∀ T : LieSubalgebra F 𝔤, (∀ i < 8, G i ∈ T ∧ G (128 + i) ∈ T) → T = ⊤)
    {w : SV} {opW U : BT} {N : ℕ} {st : List (ℕ × ℕ × ℤ)} {tg : List (ℤ × ℕ × SV)}
    (hw : ev G w ∈ T) (hopW : IsOp G opW.get (ev G w))
    (h0 : eqv (U.get 0) w = true) (h1 : ∀ k < 31, eqv (U.get (1 + k)) (sS.get k) = true)
    (h2 : ∀ j < N, ckStep (stepOp 11 ops opW) U (32 + j) (stp st j) = true)
    (h3 : allL (ckTg (32 + N) U) tg = true)
    (h4 : tg.map (fun t => t.2.1) =
      [0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 132, 133, 134, 135]) : T = ⊤ := by
  have hU : ∀ k < 32 + N, ev G (U.get k) ∈ T := by
    refine chain T (stepOp_isOp hx hopW) (fun o => ?_) (fun k hk => ?_) h2
    · split_ifs
      · exact hw
      · exact hT o
    · cases k with
      | zero => rw [ev_eq_of_eqv G h0]; exact hw
      | succ k =>
        rw [add_comm, ev_eq_of_eqv G (h1 k (by omega))]
        exact hs k (by omega)
  have ht : ∀ i ∈ tg.map (fun t => t.2.1), G i ∈ T := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact target_mem T hU (allL_spec h3 t ht)
  rw [h4] at ht
  refine htop T fun i hi => ⟨ht i ?_, ht (128 + i) ?_⟩ <;> interval_cases i <;> simp

omit [CharZero F] in
theorem finE_cv (a : ℕ) (sS ell : BT) (qv acc : SV) (N : ℕ) (y : 𝔤) :
    C.cv (finE a sS ell qv N acc) y = (∑ k ∈ Finset.range N,
      ((coef a (sS.get k) : ℤ) : F) * (((coef k qv : ℤ) : F) * C.cv (ell.get k) y)) +
      C.cv acc y := by
  induction N with
  | zero => simp [finE]
  | succ N ih =>
    have h1 : ∀ c u acc, C.cv (addZ c u acc) = c • C.cv u + C.cv acc := addZ_ev C.crd
    rw [finE, h1, LinearMap.add_apply, ih, Finset.sum_range_succ, LinearMap.smul_apply,
      zsmul_eq_mul, Int.cast_mul]
    ring

theorem isCoatom_of_cert (C : Crd F G 248) (Z : Cert)
    (hops : OpsOK G Z.sS Z.opl Z.gens)
    (hopW1 : IsOp G Z.opW1.get (ev G Z.w1)) (hopW2 : IsOp G Z.opW2.get (ev G Z.w2))
    (hD2 : ∀ r : F, r ^ 2 ≠ (Z.D2 : F))
    (htop : ∀ T : LieSubalgebra F 𝔤, (∀ i < 8, G i ∈ T ∧ G (128 + i) ∈ T) → T = ⊤)
    (S : LieSubalgebra F 𝔤)
    (hS : S.toSubmodule = Submodule.span F (Set.range fun k : Fin 31 => ev G (Z.sS.get k))) :
    IsCoatom S := by
  have hsS : ∀ k < 31, ev G (Z.sS.get k) ∈ S := fun k hk => by
    have : ev G (Z.sS.get k) ∈ S.toSubmodule := by
      rw [hS]; exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    exact this
  constructor
  · intro hST
    have h1 : ∀ y ∈ S.toSubmodule, C.cv (Z.V.get 0) y = 0 := by
      intro y hy
      rw [hS] at hy
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨k, rfl⟩ := h
        change C.cv _ (ev G _) = 0
        rw [C.cv_ev Z.hPk, ieq_spec (Z.hP k k.2)]; simp
      | zero => simp
      | add y z _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul c y _ h1 => rw [map_smul, h1, smul_zero]
    have h2 := h1 (G Z.a0) (by rw [hST]; trivial)
    rw [C.cv_G (Nat.le_of_ble_eq_true Z.hPa)] at h2
    exact nz_spec Z.hP0 (Int.cast_eq_zero.mp h2)
  · intro T hST
    have hs : ∀ k < 31, ev G (Z.sS.get k) ∈ T := fun k hk => hST.le (hsS k hk)
    have hT : ∀ o, ev G (gvOf Z.sS Z.gens o) ∈ T := gv_mem T hs Z.hgens
    by_cases hc1 : ∃ i < 3, ∃ y ∈ T, C.cv (Z.V.get i) y ≠ 0
    · obtain ⟨i, hi, y, hy, hne⟩ := hc1
      have h1 := evPL_mem hT (Z.poly1 i) (wdL_mem hT Z.W1 hy)
      rw [R1_spec C hops Z.hF1 (Z.hR1 i hi)] at h1
      have hw : ev G Z.w1 ∈ T := by
        have := T.smul_mem (C.cv (Z.V.get i) y)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      exact top_of_mem hops T hs hT htop hw hopW1 Z.hU1w Z.hU1s Z.hU1 Z.hT1 Z.hT1c
    by_cases hc2 : ∃ i < 5, ∃ y ∈ T, C.cv (Z.V.get (3 + 2 * i)) y ≠ 0 ∨
        C.cv (Z.V.get (4 + 2 * i)) y ≠ 0
    · obtain ⟨i, hi, y, hy, hne⟩ := hc2
      have h1 := evPL_mem hT (Z.poly2 i) (wdL_mem hT Z.W2 hy)
      rw [R2_spec C hops Z.hF2 (Z.hR2 i hi)] at h1
      have h2 := evPL_mem hT Z.lam h1
      obtain ⟨l1, l2⟩ := lam_spec (F := F) hops Z.hlam
      rw [map_add, map_smul, map_smul, l1, l2] at h2
      generalize C.cv (Z.V.get (3 + 2 * i)) y = α at *
      generalize C.cv (Z.V.get (4 + 2 * i)) y = β at *
      have h3 := sub_mem (T.smul_mem α h1) (T.smul_mem β h2)
      have h4 : α • (α • ev G Z.w2 + β • ev G Z.w2') -
          β • (α • ev G Z.w2' + β • (Z.D2 : F) • ev G Z.w2) =
          (α ^ 2 - β ^ 2 * (Z.D2 : F)) • ev G Z.w2 := by module
      rw [h4] at h3
      have h5 : α ^ 2 - β ^ 2 * (Z.D2 : F) ≠ 0 := by
        intro h0
        by_cases hβ : β = 0
        · subst hβ
          have : α = 0 := by simpa using h0
          simp [this] at hne
        · refine hD2 (α / β) ?_
          field_simp
          exact sub_eq_zero.mp h0
      have hw : ev G Z.w2 ∈ T := by
        have := T.smul_mem (α ^ 2 - β ^ 2 * (Z.D2 : F))⁻¹ h3
        rwa [smul_smul, inv_mul_cancel₀ h5, one_smul] at this
      exact top_of_mem hops T hs hT htop hw hopW2 Z.hU2w Z.hU2s Z.hU2 Z.hT2 Z.hT2c
    · exfalso
      push Not at hc1 hc2
      have hV : ∀ k < 13 + Z.nV, ∀ y ∈ T, C.cv (Z.V.get k) y = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk y hy
          by_cases hk3 : k < 3
          · exact hc1 k hk3 y hy
          by_cases hk13 : k < 13
          · rcases Nat.even_or_odd' (k - 3) with ⟨i, h | h⟩
            · have := (hc2 i (by omega) y hy).1
              rwa [show 3 + 2 * i = k by omega] at this
            · have := (hc2 i (by omega) y hy).2
              rwa [show 4 + 2 * i = k by omega] at this
          · have h1 := Z.hV (k - 13) (by omega)
            rw [Nat.add_sub_cancel' (by omega)] at h1
            revert h1
            generalize stp Z.st3 (k - 13) = q
            obtain ⟨o, src, c⟩ := q
            intro h1
            simp only [ckStep, Bool.and_eq_true] at h1
            have hs : src < k := Nat.le_of_ble_eq_true h1.1
            have h2 : (-c) • C.cv (Z.V.get k) + C.cv _ = 0 := isNil_add C.crd h1.2.2
            rw [neg_smul, neg_add_eq_zero] at h2
            have h3 := LinearMap.congr_fun h2 y
            rw [cv_tr C (hops o) (Z.hTr o).1 (Z.hTr o).2,
              ih src hs (by omega) _ (T.lie_mem (hT o) hy), LinearMap.smul_apply,
              zsmul_eq_mul] at h3
            exact (mul_eq_zero.mp h3).resolve_left (Int.cast_ne_zero.mpr (nz_spec h1.2.1))
      refine hST.not_ge fun y hy => ?_
      have h6 : ∀ v : SV, (∀ p ∈ v, p.1 < 13 + Z.nV) → C.cv (ap Z.V.get v) y = 0 := by
        intro v hv
        induction v with
        | nil => simp [ap, Crd.cv, ev]
        | cons p l ih =>
          rw [ap, C.cv_addS, LinearMap.add_apply, LinearMap.smul_apply,
            hV p.1 (hv p List.mem_cons_self) y hy,
            ih fun q hq => hv q (List.mem_cons_of_mem _ hq)]
          simp
      have h7 : Z.c0 • y = ∑ k ∈ Finset.range 31,
          (((coef k Z.qv : ℤ) : F) * C.cv (Z.ell.get k) y) • ev G (Z.sS.get k) := by
        refine C.inj _ _ fun a ha => ?_
        have h1 := Z.hfin a ha
        simp only [ckFin, Bool.and_eq_true] at h1
        have h2 : (-Z.c0) • C.cv [(a, 1)] + C.cv _ = 0 := isNil_add C.crd h1.2
        rw [neg_smul, neg_add_eq_zero] at h2
        have h3 := LinearMap.congr_fun h2 y
        rw [finE_cv, h6 _ (keysLt_spec h1.1), add_zero] at h3
        rw [map_zsmul, map_sum]
        have h4 : C.cv [(a, 1)] y = C.crd a y := by simp [Crd.cv, ev]
        rw [LinearMap.smul_apply, h4] at h3
        rw [h3]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, C.crd_ev ha, smul_eq_mul, mul_comm]
      refine mem_of_zsmul S (nz_spec Z.hc0) ?_
      rw [h7]
      exact sum_mem fun k hk => S.smul_mem _ (hsS k (Finset.mem_range.mp hk))

end char

end lie

end OMA.E8


-- BEGIN HELPER 2b
namespace OMA.E8
open scoped Quaternion

section iso

theorem ev_eq_sum {V : Type} [AddCommGroup V] {H : ℕ → V} {n : ℕ} (h0 : ∀ a, n ≤ a → H a = 0)
    (v : SV) : ev H v = ∑ a ∈ Finset.range n, coef a v • H a := by
  induction v with
  | nil => simp [ev, coef]
  | cons p l ih =>
    simp only [ev, ih, coef_cons, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    congr 1
    by_cases hp : p.1 < n
    · rw [Finset.sum_ite_eq' (Finset.range n) p.1 (fun a => p.2 • H a),
        if_pos (Finset.mem_range.mpr hp)]
    · rw [h0 p.1 (by omega), smul_zero, Finset.sum_eq_zero]
      intro a ha
      rw [if_neg]
      have := Finset.mem_range.mp ha
      omega

variable {F : Type} [Field F] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra F 𝔤]

theorem li_of_dual [CharZero F] {G : ℕ → 𝔤} {n : ℕ} (C : Crd F G n) {sS ell : BT} {N : ℕ}
    (hk : ∀ k < N, keysLt n (ell.get k) = true)
    (h : ∀ k < N, ∀ j < N, ckDual sS ell k j = true) :
    LinearIndependent F (fun k : Fin N => ev G (sS.get k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h1 := congrArg (C.cv (ell.get k)) hc
  rw [map_sum, map_zero, Finset.sum_eq_single k] at h1
  · rw [map_smul, C.cv_ev (hk k k.2), smul_eq_mul] at h1
    refine (mul_eq_zero.mp h1).resolve_right ?_
    have h2 := h k k.2 k k.2
    unfold ckDual at h2
    split at h2
    · exact Int.cast_ne_zero.mpr (nz_spec h2)
    · rename_i h3
      exact absurd rfl (Nat.ne_of_beq_eq_false h3)
  · intro j _ hj
    have h2 := h k k.2 j j.2
    unfold ckDual at h2
    split at h2
    · rename_i h3
      exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h3)) hj
    · rw [map_smul, C.cv_ev (hk k k.2), ieq_spec h2]; simp
  · intro h; exact absurd (Finset.mem_univ k) h

variable {d : F} [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)] {M : Type} [LieRing M]
  [LieAlgebra (QuadraticAlgebra F d 0) M]

/-- `z • g b` on the target side -/
def act (P Q : ℕ → 𝔤) (z : QuadraticAlgebra F d 0) (b : ℕ) : 𝔤 := z.re • P b + z.im • Q b

variable {g : ℕ → M} (C : Crd (QuadraticAlgebra F d 0) g 14) (P Q : ℕ → 𝔤)

noncomputable def psi : M →+ 𝔤 where
  toFun x := ∑ b ∈ Finset.range 14, act P Q (C.crd b x) b
  map_zero' := by simp [act]
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [act, map_add, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_smul]
    abel

theorem psi_apply (x : M) : psi C P Q x = ∑ b ∈ Finset.range 14, act P Q (C.crd b x) b := rfl

theorem psi_smul (c : F) (x : M) :
    psi C P Q (algebraMap F (QuadraticAlgebra F d 0) c • x) = c • psi C P Q x := by
  rw [psi_apply, psi_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [act, smul_add, smul_smul]

variable {P Q} (hP0 : ∀ a, 14 ≤ a → P a = 0) (hQ0 : ∀ a, 14 ≤ a → Q a = 0)

include hP0 hQ0 in
theorem psi_ev (z : QuadraticAlgebra F d 0) (v : SV) :
    psi C P Q (z • ev g v) = z.re • ev P v + z.im • ev Q v := by
  rw [psi_apply, ev_eq_sum hP0, ev_eq_sum hQ0, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, C.crd_ev (Finset.mem_range.mp hb), act, ← Int.cast_smul_eq_zsmul F,
    ← Int.cast_smul_eq_zsmul F, smul_smul, smul_smul]
  simp

include hP0 hQ0 in
theorem psi_g (z : QuadraticAlgebra F d 0) (b : ℕ) : psi C P Q (z • g b) = act P Q z b := by
  have := psi_ev C hP0 hQ0 z [(b, 1)]
  simpa [ev, act] using this

/-- the bracket relations of the images for the index `b` -/
def Rel (g : ℕ → M) (P Q : ℕ → 𝔤) (d : F) (row : ℕ → ℕ → SV) (b : ℕ) : Prop :=
  ∀ c < 14, ⁅g b, g c⁆ = ev g (row b c) ∧ ⁅P b, P c⁆ = ev P (row b c) ∧
    ⁅P b, Q c⁆ = ev Q (row b c) ∧ ⁅Q b, P c⁆ = ev Q (row b c) ∧ ⁅Q b, Q c⁆ = d • ev P (row b c)

include hP0 hQ0 in
theorem psi_lie_g {row : ℕ → ℕ → SV} {b : ℕ} (h : Rel g P Q d row b)
    (z : QuadraticAlgebra F d 0) (y : M) :
    psi C P Q ⁅z • g b, y⁆ = ⁅act P Q z b, psi C P Q y⁆ := by
  conv_lhs => rw [C.sum y]
  rw [lie_sum, map_sum, psi_apply, lie_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := h c (Finset.mem_range.mp hc)
  rw [smul_lie, lie_smul, smul_smul, h1, psi_ev C hP0 hQ0]
  simp only [act, add_lie, lie_add, smul_lie, lie_smul, h2, h3, h4, h5]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  module

include hP0 hQ0 in
theorem psi_lie {row : ℕ → ℕ → SV} {gl : List ℕ} (h : ∀ b ∈ gl, Rel g P Q d row b)
    (hgen : ∀ T : LieSubalgebra (QuadraticAlgebra F d 0) M, (∀ b ∈ gl, g b ∈ T) → T = ⊤)
    (x y : M) : psi C P Q ⁅x, y⁆ = ⁅psi C P Q x, psi C P Q y⁆ := by
  let T : LieSubalgebra (QuadraticAlgebra F d 0) M :=
    { carrier := {x | ∀ (z : QuadraticAlgebra F d 0) (y : M),
        psi C P Q ⁅z • x, y⁆ = ⁅psi C P Q (z • x), psi C P Q y⁆}
      add_mem' := by
        intro x x' hx hx' z y
        rw [smul_add, add_lie, map_add, map_add, add_lie, hx z y, hx' z y]
      zero_mem' := by intro z y; simp
      smul_mem' := by
        intro c x hx z y
        rw [smul_smul]; exact hx _ y
      lie_mem' := by
        intro x x' hx hx' z y
        have h1 : ∀ y, psi C P Q ⁅x', y⁆ = ⁅psi C P Q x', psi C P Q y⁆ := fun y => by
          simpa using hx' 1 y
        rw [← smul_lie, lie_lie, map_sub, hx, hx, h1, h1, hx, lie_lie] }
  have hT : T = ⊤ := hgen T fun b hb z y => by
    rw [psi_lie_g C hP0 hQ0 (h b hb), psi_g C hP0 hQ0]
  have hx : x ∈ T := by rw [hT]; trivial
  simpa using hx 1 y

/-- the quaternion part -/
def chi (a b : F) (I J K : 𝔤) (q : traceZero F a b) : 𝔤 :=
  q.1.imI • I + q.1.imJ • J + q.1.imK • K

theorem chi_lie {a b : F} {I J K : 𝔤} (hIJ : ⁅I, J⁆ = (2 : F) • K)
    (hJK : ⁅J, K⁆ = (-(2 * b)) • I) (hIK : ⁅I, K⁆ = (2 * a) • J) (q r : traceZero F a b) :
    chi a b I J K ⁅q, r⁆ = ⁅chi a b I J K q, chi a b I J K r⁆ := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨r, hr⟩ := r
  change q.re = 0 at hq
  change r.re = 0 at hr
  have hJI : ⁅J, I⁆ = -((2 : F) • K) := by rw [← hIJ, lie_skew]
  have hKJ : ⁅K, J⁆ = -((-(2 * b)) • I) := by rw [← hJK, lie_skew]
  have hKI : ⁅K, I⁆ = -((2 * a) • J) := by rw [← hIK, lie_skew]
  change (q * r - r * q).imI • I + (q * r - r * q).imJ • J + (q * r - r * q).imK • K = _
  simp only [chi, add_lie, lie_add, smul_lie, lie_smul, lie_self, hIJ, hJK, hIK, hJI, hKJ, hKI,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, hq, hr]
  module

include C hP0 hQ0 in
theorem iso_exists {a b : F} {I J K : 𝔤} {row : ℕ → ℕ → SV} {gl : List ℕ}
    (h : ∀ b ∈ gl, Rel g P Q d row b)
    (hgen : ∀ T : LieSubalgebra (QuadraticAlgebra F d 0) M, (∀ b ∈ gl, g b ∈ T) → T = ⊤)
    (hIJ : ⁅I, J⁆ = (2 : F) • K) (hJK : ⁅J, K⁆ = (-(2 * b)) • I) (hIK : ⁅I, K⁆ = (2 * a) • J)
    (hc : ∀ c < 14, ⁅I, P c⁆ = 0 ∧ ⁅J, P c⁆ = 0 ∧ ⁅K, P c⁆ = 0 ∧
      ⁅I, Q c⁆ = 0 ∧ ⁅J, Q c⁆ = 0 ∧ ⁅K, Q c⁆ = 0)
    {s : ℕ → 𝔤} (hsP : ∀ c < 14, s c = P c) (hsQ : ∀ c < 14, s (14 + c) = Q c)
    (hsI : s 28 = I) (hsJ : s 29 = J) (hsK : s 30 = K)
    (hli : LinearIndependent F (fun k : Fin 31 => s k)) :
    letI : LieAlgebra F M := restrictLie F (QuadraticAlgebra F d 0) M
    ∃ S : LieSubalgebra F 𝔤,
      S.toSubmodule = Submodule.span F (Set.range fun k : Fin 31 => s k) ∧
      Nonempty (S ≃ₗ⁅F⁆ (traceZero F a b) × M) := by
  letI : LieAlgebra F M := restrictLie F (QuadraticAlgebra F d 0) M
  have hcom : ∀ (q : traceZero F a b) (x : M), ⁅chi a b I J K q, psi C P Q x⁆ = 0 := by
    intro q x
    rw [psi_apply, lie_sum]
    refine Finset.sum_eq_zero fun c hc' => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc c (Finset.mem_range.mp hc')
    simp [chi, act, h1, h2, h3, h4, h5, h6]
  let Φ : (traceZero F a b × M) →ₗ⁅F⁆ 𝔤 :=
    { toFun := fun p => chi a b I J K p.1 + psi C P Q p.2
      map_add' := by
        intro p q
        have : chi a b I J K (p.1 + q.1) = chi a b I J K p.1 + chi a b I J K q.1 := by
          change (p.1.1 + q.1.1).imI • I + (p.1.1 + q.1.1).imJ • J + (p.1.1 + q.1.1).imK • K = _
          simp only [chi, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
            QuaternionAlgebra.imK_add]
          module
        rw [Prod.fst_add, Prod.snd_add, this, map_add]
        abel
      map_smul' := by
        intro c p
        have h1 : chi a b I J K (c • p.1) = c • chi a b I J K p.1 := by
          change (c • p.1.1).imI • I + (c • p.1.1).imJ • J + (c • p.1.1).imK • K = _
          simp only [chi, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
            QuaternionAlgebra.imK_smul, smul_eq_mul]
          module
        have h2 : psi C P Q (c • p.2) = c • psi C P Q p.2 := psi_smul C P Q c p.2
        rw [Prod.smul_fst, Prod.smul_snd, h1, h2, RingHom.id_apply, smul_add]
      map_lie' := by
        intro p q
        have h1 : ⁅psi C P Q p.2, chi a b I J K q.1⁆ = 0 := by
          rw [← lie_skew, hcom, neg_zero]
        change chi a b I J K ⁅p.1, q.1⁆ + psi C P Q ⁅p.2, q.2⁆ = _
        rw [chi_lie hIJ hJK hIK, psi_lie C hP0 hQ0 h hgen, add_lie, lie_add, lie_add, hcom, h1]
        abel }
  have hΦ : ∀ q x, Φ (q, x) = chi a b I J K q + psi C P Q x := fun q x => rfl
  have hsum : ∀ c : ℕ → F, ∑ k : Fin 31, c k • s k =
      (∑ b ∈ Finset.range 14, (c b • P b + c (14 + b) • Q b)) +
        c 28 • I + c 29 • J + c 30 • K := by
    intro c
    rw [Fin.sum_univ_eq_sum_range (fun k => c k • s k) 31, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, hsI, hsJ, hsK,
      Finset.sum_range_add (fun k => c k • s k) 14 14, Finset.sum_add_distrib]
    congr 4
    · exact Finset.sum_congr rfl fun k hk => by rw [hsP k (Finset.mem_range.mp hk)]
    · exact Finset.sum_congr rfl fun k hk => by rw [hsQ k (Finset.mem_range.mp hk)]
  let cf : traceZero F a b → M → ℕ → F := fun q x k =>
    if k < 14 then (C.crd k x).re else if k < 28 then (C.crd (k - 14) x).im
    else if k = 28 then q.1.imI else if k = 29 then q.1.imJ else q.1.imK
  have hcf : ∀ q x, Φ (q, x) = ∑ k : Fin 31, cf q x k • s k := by
    intro q x
    rw [hsum, hΦ, psi_apply]
    have h1 : ∀ b ∈ Finset.range 14, cf q x b • P b + cf q x (14 + b) • Q b =
        act P Q (C.crd b x) b := by
      intro b hb
      have hb := Finset.mem_range.mp hb
      have e1 : cf q x b = (C.crd b x).re := if_pos hb
      have e2 : cf q x (14 + b) = (C.crd b x).im := by
        simp only [cf]
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      rw [e1, e2, act]
    rw [Finset.sum_congr rfl h1]
    change _ = _ + q.1.imI • I + q.1.imJ • J + q.1.imK • K
    rw [chi]
    abel
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨q, x⟩ h0
    rw [hcf] at h0
    have h1 := Fintype.linearIndependent_iff.mp hli _ h0
    have hx : x = 0 := by
      refine C.inj _ _ fun b hb => ?_
      rw [map_zero]
      have e1 := h1 ⟨b, by omega⟩
      have e2 := h1 ⟨14 + b, by omega⟩
      simp only [cf] at e1 e2
      rw [if_pos hb] at e1
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at e2
      exact QuadraticAlgebra.ext e1 e2
    have hq : q = 0 := by
      refine Subtype.ext ?_
      exact QuaternionAlgebra.ext q.2 (h1 ⟨28, by omega⟩) (h1 ⟨29, by omega⟩) (h1 ⟨30, by omega⟩)
    rw [hx, hq]; rfl
  refine ⟨Φ.range, ?_, ⟨(LieEquiv.ofInjective Φ hinj).symm⟩⟩
  apply le_antisymm
  · rintro _ ⟨⟨q, x⟩, rfl⟩
    change Φ (q, x) ∈ _
    rw [hcf]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    change s k ∈ Φ.range
    have z1 : chi a b I J K 0 = 0 := by simp [chi]
    by_cases h1 : k < 14
    · refine ⟨(0, (1 : QuadraticAlgebra F d 0) • g k), ?_⟩
      change chi a b I J K 0 + psi C P Q _ = _
      rw [z1, psi_g C hP0 hQ0, hsP k h1]; simp [act, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    by_cases h2 : k < 28
    · refine ⟨(0, (⟨0, 1⟩ : QuadraticAlgebra F d 0) • g (k - 14)), ?_⟩
      change chi a b I J K 0 + psi C P Q _ = _
      have := hsQ (k - 14) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [z1, psi_g C hP0 hQ0, this]; simp [act]
    have h3 : k = 28 ∨ k = 29 ∨ k = 30 := by omega
    rcases h3 with rfl | rfl | rfl
    · refine ⟨(⟨⟨0, 1, 0, 0⟩, rfl⟩, 0), ?_⟩
      change chi a b I J K _ + psi C P Q 0 = _
      rw [map_zero, hsI]; simp [chi]
    · refine ⟨(⟨⟨0, 0, 1, 0⟩, rfl⟩, 0), ?_⟩
      change chi a b I J K _ + psi C P Q 0 = _
      rw [map_zero, hsJ]; simp [chi]
    · refine ⟨(⟨⟨0, 0, 0, 1⟩, rfl⟩, 0), ?_⟩
      change chi a b I J K _ + psi C P Q 0 = _
      rw [map_zero, hsK]; simp [chi]

end iso

section isoCert

/-- `Σ_e (c * v_e * nu (off + e)) • (off + e)` -/
def scl (c : ℤ) (nu : ℕ → ℤ) (off : ℕ) : SV → SV
  | [] => []
  | p :: l => (off + p.1, c * p.2 * nu (off + p.1)) :: scl c nu off l

/-- `(nu x * nu y) • [s x, s y] = Σ_e (c * v_e * nu (off + e)) • s (off + e)`, `M` = operator of `s x` -/
def ckRel (sS M : BT) (nu : ℕ → ℤ) (c : ℤ) (x y off : ℕ) (v : SV) : Bool :=
  isNil (addS (-(nu x * nu y)) (ap M.get (sS.get y)) (ap sS.get (scl c nu off v)))

/-- the generator indices of G₂ -/
def gb : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 8
  | _ => 9

/-- data and checks of the isomorphism; `opl` are the operators of
`s 0, s 1, s 8, s 9, s 14, s 15, s 22, s 23, s 28, s 29, s 30` -/
structure IsoCert (sS : BT) (opl : List BT) (row2 : ℕ → BT) (d a b : ℤ) where
  kap : ℤ
  nu : ℕ → ℤ
  ell : BT
  hkap : nz kap = true
  hnu : ∀ k < 28, nz (nu k) = true
  hrow : ∀ o < 4, ∀ c < 14, keysLt 14 ((row2 (gb o)).get c) = true
  hPP : ∀ o < 4, ∀ c < 14, ckRel sS (opOf opl o) nu kap (gb o) c 0 ((row2 (gb o)).get c) = true
  hPQ : ∀ o < 4, ∀ c < 14,
    ckRel sS (opOf opl o) nu kap (gb o) (14 + c) 14 ((row2 (gb o)).get c) = true
  hQP : ∀ o < 4, ∀ c < 14,
    ckRel sS (opOf opl (4 + o)) nu kap (14 + gb o) c 14 ((row2 (gb o)).get c) = true
  hQQ : ∀ o < 4, ∀ c < 14,
    ckRel sS (opOf opl (4 + o)) nu (kap * d) (14 + gb o) (14 + c) 0 ((row2 (gb o)).get c) = true
  hIJ : isNil (addS (-2) (sS.get 30) (ap (opOf opl 8).get (sS.get 29))) = true
  hJK : isNil (addS (2 * b) (sS.get 28) (ap (opOf opl 9).get (sS.get 30))) = true
  hIK : isNil (addS (-(2 * a)) (sS.get 29) (ap (opOf opl 8).get (sS.get 30))) = true
  hI : ∀ c < 28, isNil (ap (opOf opl 8).get (sS.get c)) = true
  hJ : ∀ c < 28, isNil (ap (opOf opl 9).get (sS.get c)) = true
  hK : ∀ c < 28, isNil (ap (opOf opl 10).get (sS.get c)) = true
  hellk : ∀ k < 31, keysLt 248 (ell.get k) = true
  hell : ∀ k < 31, ∀ j < 31, ckDual sS ell k j = true

variable {F : Type} [Field F] [CharZero F] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra F 𝔤]

omit [CharZero F] in
theorem scl_ev (s : ℕ → 𝔤) (c : ℤ) (nu : ℕ → ℤ) (off : ℕ) (v : SV) (kap t : F) (hk : kap ≠ 0)
    (hc : (c : F) = kap * t) {R : ℕ → 𝔤}
    (hR : ∀ p ∈ v, R p.1 = (kap⁻¹ * (nu (off + p.1) : F)) • s (off + p.1)) :
    (kap⁻¹ * kap⁻¹) • ev s (scl c nu off v) = t • ev R v := by
  induction v with
  | nil => simp [scl, ev]
  | cons p l ih =>
    rw [scl, ev, ev, smul_add, smul_add, ih fun q hq => hR q (List.mem_cons_of_mem _ hq),
      hR p List.mem_cons_self, ← Int.cast_smul_eq_zsmul F, ← Int.cast_smul_eq_zsmul F]
    congr 1
    simp only [smul_smul, Int.cast_mul, hc]
    congr 1
    field_simp

omit [CharZero F] in
theorem ckRel_spec {G : ℕ → 𝔤} {sS M : BT} {nu : ℕ → ℤ} {c : ℤ} {x y off : ℕ} {v : SV}
    (hM : IsOp G M.get (ev G (sS.get x))) (h : ckRel sS M nu c x y off v = true)
    (kap t : F) (hk : kap ≠ 0) (hc : (c : F) = kap * t) {R : ℕ → 𝔤}
    (hR : ∀ p ∈ v, R p.1 = (kap⁻¹ * (nu (off + p.1) : F)) • ev G (sS.get (off + p.1))) :
    ⁅(kap⁻¹ * (nu x : F)) • ev G (sS.get x), (kap⁻¹ * (nu y : F)) • ev G (sS.get y)⁆ =
      t • ev R v := by
  have h1 := isNil_add G h
  rw [neg_smul, neg_add_eq_zero, ← hM.ap, ap_U] at h1
  rw [← scl_ev (fun k => ev G (sS.get k)) c nu off v kap t hk hc hR, ← h1, smul_lie, lie_smul,
    ← Int.cast_smul_eq_zsmul F, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem iso_of_cert {G : ℕ → 𝔤} (C : Crd F G 248) {d a b : ℤ}
    [Fact (∀ r : F, r ^ 2 ≠ (d : F) + 0 * r)] {M : Type} [LieRing M]
    [LieAlgebra (QuadraticAlgebra F (d : F) 0) M] {g : ℕ → M}
    (Cg : Crd (QuadraticAlgebra F (d : F) 0) g 14) {row2 : ℕ → BT}
    (hg : ∀ o < 4, IsOp g (row2 (gb o)).get (g (gb o)))
    (hgen : ∀ T : LieSubalgebra (QuadraticAlgebra F (d : F) 0) M,
      (∀ o < 4, g (gb o) ∈ T) → T = ⊤)
    {sS : BT} {opl : List BT}
    (hops : OpsOK G sS opl [0, 1, 8, 9, 14, 15, 22, 23, 28, 29, 30])
    (Z : IsoCert sS opl row2 d a b) :
    letI : LieAlgebra F M := restrictLie F (QuadraticAlgebra F (d : F) 0) M
    ∃ S : LieSubalgebra F 𝔤,
      S.toSubmodule = Submodule.span F (Set.range fun k : Fin 31 => ev G (sS.get k)) ∧
      Nonempty (S ≃ₗ⁅F⁆ (traceZero F (a : F) (b : F)) × M) := by
  have hkap : (Z.kap : F) ≠ 0 := Int.cast_ne_zero.mpr (nz_spec Z.hkap)
  let u : ℕ → F := fun k => if k < 28 then (Z.kap : F)⁻¹ * (Z.nu k : F) else 1
  have hu1 : ∀ k < 28, u k = (Z.kap : F)⁻¹ * (Z.nu k : F) := fun k hk => if_pos hk
  have hu2 : ∀ k, 28 ≤ k → u k = 1 := fun k hk => if_neg (by omega)
  have hu : ∀ k, u k ≠ 0 := by
    intro k
    by_cases hk : k < 28
    · rw [hu1 k hk]
      exact mul_ne_zero (inv_ne_zero hkap) (Int.cast_ne_zero.mpr (nz_spec (Z.hnu k hk)))
    · rw [hu2 k (by omega)]; exact one_ne_zero
  let s : ℕ → 𝔤 := fun k => u k • ev G (sS.get k)
  have hs1 : ∀ k < 28, s k = ((Z.kap : F)⁻¹ * (Z.nu k : F)) • ev G (sS.get k) :=
    fun k hk => by simp only [s]; rw [hu1 k hk]
  have hs2 : ∀ k, 28 ≤ k → s k = ev G (sS.get k) :=
    fun k hk => by simp only [s]; rw [hu2 k hk, one_smul]
  let P : ℕ → 𝔤 := fun k => if k < 14 then s k else 0
  let Q : ℕ → 𝔤 := fun k => if k < 14 then s (14 + k) else 0
  have hP : ∀ k < 14, P k = s k := fun k hk => if_pos hk
  have hQ : ∀ k < 14, Q k = s (14 + k) := fun k hk => if_pos hk
  have hgl : ∀ o < 4, gb o < 14 := by decide
  have o1 : ∀ o < 4, IsOp G (opOf opl o).get (ev G (sS.get (gb o))) := by
    intro o ho
    have := hops o
    interval_cases o <;> exact this
  have o2 : ∀ o < 4, IsOp G (opOf opl (4 + o)).get (ev G (sS.get (14 + gb o))) := by
    intro o ho
    have := hops (4 + o)
    interval_cases o <;> exact this
  have o8 : IsOp G (opOf opl 8).get (ev G (sS.get 28)) := hops 8
  have o9 : IsOp G (opOf opl 9).get (ev G (sS.get 29)) := hops 9
  have o10 : IsOp G (opOf opl 10).get (ev G (sS.get 30)) := hops 10
  have hrel : ∀ b ∈ [0, 1, 8, 9], Rel g P Q (d : F) (fun b c => (row2 b).get c) b := by
    have key : ∀ o < 4, Rel g P Q (d : F) (fun b c => (row2 b).get c) (gb o) := by
      intro o ho c hc
      have hb := hgl o ho
      have hr := keysLt_spec (Z.hrow o ho c hc)
      have rP : ∀ p ∈ (row2 (gb o)).get c, P p.1 =
          ((Z.kap : F)⁻¹ * (Z.nu (0 + p.1) : F)) • ev G (sS.get (0 + p.1)) := fun p hp => by
        rw [hP _ (hr p hp), hs1 _ (by have := hr p hp; omega), zero_add]
      have rQ : ∀ p ∈ (row2 (gb o)).get c, Q p.1 =
          ((Z.kap : F)⁻¹ * (Z.nu (14 + p.1) : F)) • ev G (sS.get (14 + p.1)) := fun p hp => by
        rw [hQ _ (hr p hp), hs1 _ (by have := hr p hp; omega)]
      refine ⟨hg o ho c, ?_, ?_, ?_, ?_⟩
      · rw [hP _ hb, hP _ hc, hs1 _ (by omega), hs1 _ (by omega),
          ckRel_spec (o1 o ho) (Z.hPP o ho c hc) (Z.kap : F) 1 hkap (by simp) rP, one_smul]
      · rw [hP _ hb, hQ _ hc, hs1 _ (by omega), hs1 _ (by omega),
          ckRel_spec (o1 o ho) (Z.hPQ o ho c hc) (Z.kap : F) 1 hkap (by simp) rQ, one_smul]
      · rw [hQ _ hb, hP _ hc, hs1 _ (by omega), hs1 _ (by omega),
          ckRel_spec (o2 o ho) (Z.hQP o ho c hc) (Z.kap : F) 1 hkap (by simp) rQ, one_smul]
      · rw [hQ _ hb, hQ _ hc, hs1 _ (by omega), hs1 _ (by omega),
          ckRel_spec (o2 o ho) (Z.hQQ o ho c hc) (Z.kap : F) (d : F) hkap (by push_cast; rfl) rP]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact key 0 (by norm_num)
    · exact key 1 (by norm_num)
    · exact key 2 (by norm_num)
    · exact key 3 (by norm_num)
  have z8 : ∀ k < 28, ⁅ev G (sS.get 28), s k⁆ = 0 := fun k hk => by
    rw [hs1 k hk, lie_smul, o8.ap, ev_nil G (Z.hI k hk), smul_zero]
  have z9 : ∀ k < 28, ⁅ev G (sS.get 29), s k⁆ = 0 := fun k hk => by
    rw [hs1 k hk, lie_smul, o9.ap, ev_nil G (Z.hJ k hk), smul_zero]
  have z10 : ∀ k < 28, ⁅ev G (sS.get 30), s k⁆ = 0 := fun k hk => by
    rw [hs1 k hk, lie_smul, o10.ap, ev_nil G (Z.hK k hk), smul_zero]
  have hli : LinearIndependent F (fun k : Fin 31 => s k) := by
    have h0 := li_of_dual C Z.hellk Z.hell
    exact h0.units_smul (fun k : Fin 31 => Units.mk0 (u k) (hu k))
  have e1 : ⁅ev G (sS.get 28), ev G (sS.get 29)⁆ = (2 : F) • ev G (sS.get 30) := by
    have h1 := isNil_add G Z.hIJ
    rw [neg_smul, neg_add_eq_zero, ← o8.ap, ← Int.cast_smul_eq_zsmul F] at h1
    rw [← h1]; norm_num
  have e2 : ⁅ev G (sS.get 29), ev G (sS.get 30)⁆ = (-(2 * (b : F))) • ev G (sS.get 28) := by
    have h1 := isNil_add G Z.hJK
    rw [← o9.ap, ← Int.cast_smul_eq_zsmul F] at h1
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, ← h1]; norm_num
  have e3 : ⁅ev G (sS.get 28), ev G (sS.get 30)⁆ = (2 * (a : F)) • ev G (sS.get 29) := by
    have h1 := isNil_add G Z.hIK
    rw [neg_smul, neg_add_eq_zero, ← o8.ap, ← Int.cast_smul_eq_zsmul F] at h1
    rw [← h1]; norm_num
  obtain ⟨S, hS, hiso⟩ := iso_exists Cg (P := P) (Q := Q) (fun k hk => if_neg (by omega))
    (fun k hk => if_neg (by omega)) hrel
    (fun T hT => hgen T fun o ho => hT (gb o) (by interval_cases o <;> simp [gb]))
    e1 e2 e3
    (fun c hc => ⟨by rw [hP c hc]; exact z8 c (by omega), by rw [hP c hc]; exact z9 c (by omega),
      by rw [hP c hc]; exact z10 c (by omega), by rw [hQ c hc]; exact z8 _ (by omega),
      by rw [hQ c hc]; exact z9 _ (by omega), by rw [hQ c hc]; exact z10 _ (by omega)⟩)
    (s := s) (fun c hc => (hP c hc).symm) (fun c hc => (hQ c hc).symm)
    (hs2 28 le_rfl) (hs2 29 (by norm_num)) (hs2 30 (by norm_num)) hli
  refine ⟨S, ?_, hiso⟩
  rw [hS]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have h1 : ev G (sS.get k) = (u k)⁻¹ • s k := by
      simp only [s]; rw [smul_smul, inv_mul_cancel₀ (hu k), one_smul]
    change ev G (sS.get k) ∈ _
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end isoCert

section assembly

/-- `D2 = d m²` is a non-square if `d` is -/
theorem nonsq_of {F : Type} [Field F] [CharZero F] {d D2 m : ℤ}
    (hd : ∀ r : F, r ^ 2 ≠ (d : F) + 0 * r) (hm : nz m = true) (h : D2 = d * m ^ 2) :
    ∀ r : F, r ^ 2 ≠ (D2 : F) := by
  intro r hr
  have hm' : (m : F) ≠ 0 := Int.cast_ne_zero.mpr (nz_spec hm)
  refine hd (r / m) ?_
  rw [div_pow, hr, h]
  push_cast
  field_simp
  ring

/-- everything together: the statement of `main` from the bases, operators and certificates -/
theorem main_of {p : ℕ} [hp : Fact p.Prime] {d a b m : ℤ}
    [Fact (∀ r : ℚ_[p], r ^ 2 ≠ (d : ℚ_[p]) + 0 * r)]
    (ha : nz a = true) (hb : nz b = true)
    (hdiv : ∀ x : ℍ[ℚ_[p],(a : ℚ_[p]),(b : ℚ_[p])], x ≠ 0 → IsUnit x)
    {G : ℕ → SplitLie ℚ_[p] e8Cartan} (C : Crd ℚ_[p] G 248)
    {g : ℕ → SplitLie (QuadraticAlgebra ℚ_[p] (d : ℚ_[p]) 0) g2Cartan}
    (Cg : Crd (QuadraticAlgebra ℚ_[p] (d : ℚ_[p]) 0) g 14) {row2 : ℕ → BT}
    (hg : ∀ o < 4, IsOp g (row2 (gb o)).get (g (gb o)))
    (hgen : ∀ T : LieSubalgebra (QuadraticAlgebra ℚ_[p] (d : ℚ_[p]) 0)
      (SplitLie (QuadraticAlgebra ℚ_[p] (d : ℚ_[p]) 0) g2Cartan),
      (∀ o < 4, g (gb o) ∈ T) → T = ⊤)
    (htop : ∀ T : LieSubalgebra ℚ_[p] (SplitLie ℚ_[p] e8Cartan),
      (∀ i < 8, G i ∈ T ∧ G (128 + i) ∈ T) → T = ⊤)
    (Z : Cert) (hgens : Z.gens = [0, 1, 8, 9, 14, 15, 22, 23, 28, 29, 30])
    (hops : OpsOK G Z.sS Z.opl Z.gens)
    (hopW1 : IsOp G Z.opW1.get (ev G Z.w1)) (hopW2 : IsOp G Z.opW2.get (ev G Z.w2))
    (hm : nz m = true) (hD2 : Z.D2 = d * m ^ 2)
    (Y : IsoCert Z.sS Z.opl row2 d a b) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F L : Type) (_ : Field F) (_ : Field L)
      (_ : Algebra ℚ_[p] F) (_ : FiniteDimensional ℚ_[p] F) (_ : Algebra F L)
      (_ : FiniteDimensional F L),
      Module.finrank F L = 2 ∧
      ∃ (a b : F), a ≠ 0 ∧ b ≠ 0 ∧
        (∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x) ∧
        letI : LieAlgebra F (SplitLie L g2Cartan) := restrictLie F L _
        ∃ S : LieSubalgebra F (SplitLie F e8Cartan),
          IsCoatom S ∧ Nonempty (S ≃ₗ⁅F⁆ (traceZero F a b) × SplitLie L g2Cartan) := by
  refine ⟨p, hp, ℚ_[p], QuadraticAlgebra ℚ_[p] (d : ℚ_[p]) 0, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    QuadraticAlgebra.finrank_eq_two _ _, (a : ℚ_[p]), (b : ℚ_[p]),
    Int.cast_ne_zero.mpr (nz_spec ha), Int.cast_ne_zero.mpr (nz_spec hb), hdiv, ?_⟩
  have hops' := hops
  rw [hgens] at hops'
  obtain ⟨S, hS, hiso⟩ := iso_of_cert C Cg hg hgen hops' Y
  exact ⟨S, isCoatom_of_cert C Z hops hopW1 hopW2 (nonsq_of (m := m) (Fact.out) hm hD2) htop S hS,
    hiso⟩

end assembly

end OMA.E8

-- BEGIN HELPER 3
namespace OMA.E8.H3
/-- signed integer from its code -/
def zz (z : ℕ) : ℤ := match Nat.beq (Nat.mod z 2) 0 with
  | true => Int.ofNat (Nat.div z 2)
  | false => Int.negSucc (Nat.div z 2)

/-- sparse vector packed in a natural number: entries of 8 bits for the index, `c` codes for the coefficient -/
def dV (c : ℕ) : ℕ → ℕ → SV
  | 0, _ => []
  | f + 1, N => match Nat.beq N 0 with
    | true => []
    | false => (Nat.mod N 256, zz (Nat.mod (Nat.div N 256) c)) :: dV c f (Nat.div N (Nat.mul 256 c))

/-- tree packed in a natural number: length of the left part, left part, right part -/
def dT (c w : ℕ) : ℕ → ℕ → BT
  | 0, N => .l (dV c 64 N)
  | d + 1, N => match Nat.beq N 0 with
    | true => .e
    | false => .n (dT c w d (Nat.mod (Nat.shiftRight N (w + d + 1)) (Nat.pow 2 (Nat.mod N (Nat.pow 2 (w + d + 1))))))
        (dT c w d (Nat.shiftRight N (Nat.add (w + d + 1) (Nat.mod N (Nat.pow 2 (w + d + 1))))))

def ckRow (Mx My N : BT) (p r : ℕ) : Bool :=
  eqv (Mx.get p) [(r, 1)] && (hiE 248 N && allB 248 (ckComm Mx My N))

def ckCmb (L : List (ℤ × BT × ℕ)) (M : BT) (s : SV) : Bool :=
  eqv (sumU L) s && (hiE 248 M && allB 248 (ckComb L M))

theorem row_of {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤}
    (hG0 : ∀ a, 248 ≤ a → G a = 0) {Mx My N : BT} {i p r : ℕ} (h : ckRow Mx My N p r = true)
    (hx : IsOp G Mx.get (G i)) (hy : IsOp G My.get (G p)) : IsOp G N.get (G r) := by
  simp only [ckRow, Bool.and_eq_true] at h
  exact IsOp.row hG0 hx hy h.1 (allB_spec h.2.2) h.2.1

theorem cmb_of {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤}
    (hG0 : ∀ a, 248 ≤ a → G a = 0) {L : List (ℤ × BT × ℕ)} {M : BT} {s : SV}
    (h : ckCmb L M s = true) (hL : ∀ t ∈ L, IsOp G t.2.1.get (G t.2.2)) : IsOp G M.get (ev G s) := by
  simp only [ckCmb, Bool.and_eq_true] at h
  exact IsOp.comb hG0 hL (allB_spec h.2.2) h.2.1 h.1

def r0 : BT := dT 4 3 8 0x8929c9ce3519d3a890726ea3ba75220e4ee508b29c0275aadc1c04d94000cd5e0e0248a02664e4f52153a9807273755500e013d620e0267aa801c02747802810f53938ba9d27541f4e85d5de11ad3a17a72732544d4eaf0208a7432225fcd85320e4eed0aa41d648013751d53a90072750838032995b0380ba000019af4009992030c834e982809dd615383804f580380b8429f07009d1f00a043b4e4e6aa8b69d6185020e8644694e85a9c9db8112d3a780726e9b5e0d12c4
def r1 : BT := dT 4 3 8 0x5740e000584004cc904814e8869c9dd215203a11a726ea38a759c10cd3a18a69c0195a67cc3404ec8002666e20000648301aad01d4983939aeaa3075040e4dd4e555503a8b07276e85360e91aa790743222618bb4e14094e809ac9a281608013586700d47f4e8829c9c634e8429c9acbc42ac074314e4e65a8a29d23d4134e86444bfad80027195380331cd3808ae9c01939806ab3074b954903a1b982a20749b58006c11eee005140e4e9a0757610896c0e5b214c6b0c
def r2 : BT := dT 4 3 8 0x40552253a62aa641d0e201a918ac41c05420e92ea0ba742e96a02aad41c04db40b1c2870742eaf2004ad404e66a04154e4d62fb3eda00277580250a026b23ba74b1404c019c054087e9c9c614ec08352571bd38089e9d0996a4ad2d62a0d700e8929c9dd811a53804f698013b8c22ca7495404dd2d60540976a9407436305060e853ce740a301c9dbe14e03a7a0726e9b5bb1153939baaa6074254e4dd55c0e86a9c9d3c0eafc009ac5f8fa9d6a801387cb52315483acd002600cd0ca82fc
def r3 : BT := dT 4 3 8 0xae41d6d8013a9c1d65045a5b0398f69d2d543d4e862fa7580004d636e0752153a5fa0277400213a726b274aab01d4583939ec1c9995a67d6e0e0214a72666d108729d0802e8fe9d6b05220e86e6004425a92b956a19a74200b9448d52e0e4c05600e966b1e0d8269a000656603aad01d6b80139b28127d6081b0398e29c057610a96c099199101d029507277504674ea101c9babcc23aa75a014683a18329c99968ac81c04d74000cc6d4e952b120d8247a026656534c02dc
def r4 : BT := dT 4 3 8 0x48d4e98ea27a74202d2002735553e0e936809ba5a812814983938ca9d285013590dd393b7c015e84325b0395960409521d3b2c0d4ac70a141d0a7bd0014703939a28106d39358bf2f54434e840598004e9907574004d62620959b64226a7430ad393331e53a3b2d4ae20a781d5f801374d920d380b9c0162044a5b039aac1d2bd6281b04cd40922809ac6c66e0955b0380a901d28d60c1b0399d68004594e92aa7c0742e96b200d4ae500584004d659611896c000b500a92ed
def r5 : BT := dT 4 3 8 0x15c03ada00271b5380332dd013b90230a7009d1ed7088e9d0808ea9d668013a6c1d24d01358be95c16813154965b04a758406c09a76a0017086741b2654fa0e863b3d640eb50009d420eb0c009ac996a29a7009cb92ab9c0b5225380a981d64050c0e85d5ea15783ad000271753a0ea726b1b6b3074bf59206c00239a746a5a95ba0000ca5a4e05a0011a53ac508a4b60735603a59ac6036099e815f04365b039798fe9d2096a5275013335383a56a027980680612d3cc0b04
def r6 : BT := dT 4 3 8 0x91e9c04a9404ccdec15803ad100275f801332b55a0380b10009998aa9d5e001358667481aab6075b0004f4a0db1822b2d81c55c0e96ab1a0d825b2d874b5254d52053808c69c019aa41d2bd013b700124501358bea065306a0011ad3b0a0d495cef51ed380936a7e07429d5642a75aa12296c15183a50a026b2cc00279a06d74004d5a5afe43a74c359406c1295013331dd3acf08e4b60b800125d01358d92ed013d0036c10026ae37a7594004e64a944b6b90026e5b17ecab0f
def r7 : BT := dT 4 3 8 0xc1e816c8013bb4012ad45e5b039b4031e0d827f0726651ad60c9036094ab040d8135140e4ede0a681c027475149a5a94df53596809b5a0db3c009c5d4eaf8009ac5e97ea9007435003a232d495ddc1a806d9418906c198068061958cbd48b4e98ea96074338d54a0e013cb750f53a1ce8340308d03d02d4088e9d0e881b28d4274e85cde000b2c2372d82552d85cb5254d4ecb100099996a809c99404cc9cc865a94c65a0189ca812bd4334e8629a70065693281ab8
def r128 : BT := dT 8 3 8 0x5480e4ef10acc1d04d393755d83a11a72732d5580e013ad46f4e02ec0000662fa70164001332727ab081d0c5393bb8228a7009e31a7017384414e013a3e02414f0393ab81d67051e0e85d4df55a83a97072772054c0e8f2a8807432225fad7c334e4e6da8a69d24d013755d03a10a72710d38032991b53809a2800198f6809992030d820eb80009cd7513d3804f185380986a1fa7009d1e405829d072775055a0e90ea01a74322b40752c0e4e5caa941d7896a4e5b1e0d12c4
def r129 : BT := dT 8 3 8 0x11d53800121501332416003aa1072734d4494ea441c9baae01d2755320e86a9070065699f7080139228099998a800192090371a53a13a7277584474e80a9c9babc822aa74174e4e5da86e9d6305e65b04788862ed78002d30026b2e800483404d619e066bf075400e4eb1075200e4d64e351653a9807277285500eb1c28907432225fb2c5013ac81c019ae41c05560e00c9ce06633a75b810953a199aa22a759a10096c11e6ea04154e4e1aa747758806c0e5b212c630a
def r130 : BT := dT 8 3 8 0xc14d880eb88219a7430896a46231a70110d3acb0a2c1d0ba5ac14c6b4e02ed0048f503d3a17539502d60027730028a0726b17d9d2d50139ae81680013595d83ad8002600cf0520a7c1c9d600e80cb52575b8380a9c1d8906a4ad2d60a04714ea901c9cd955a03804f29d01398eaac07594004dd2d482b05ba10a53a191aa03a7429ef3004194e4e5fa8729d7a96a4e5b1bb510393bb8226a75240e4dd45d4ea681c9c3d4e8fe809ac5faf81d2ad013c783523114d3a4da02600cd0ca82fc
def r131 : BT := dT 8 3 8 0x239a74b7404e27a749559606c0e6bd075b414f03a1abc1d20501358db20eec2075be004e68a05260e4d65e811653a0ba7277b96a461659f1bd380a501c999946a9c074200babf074ad508d3a199a819006a4aed50a641d0802e512350bd393011853ad9087cb60ba40001959c1cc694e95e809dd800b3c2052d81cd700e023bac503604c8cc7c1c8215a7273555660e8129c9ba9ceaba074a1506d3a1a301c999688ca9c05d60000cd6c0eb502132d82c70026656534bfada
def r132 : BT := dT 8 3 8 0x16303ae30a9c1d08094a809dd410fd3acd0026e96b092084e9c9d640eb40009aca6c1c9cbf408f6b180d81cacaff0936183a2d2d4a47a8169d0a79d281075393ba00146839358bf6f05420e840499404e19a7475404d62620958966aa607434a8393335e03b3a0d4a62a87a9d1fd01374d960838099e812256481b0398ae9d6b842a5b05cc00b20009ac6c66c84b8da9c04494eb442072d81cdea0002ac0759417c96c0e566212d4a65a0485404d649759806c000b500a92ed
def r133 : BT := dT 8 3 8 0x4714e96a809d6c0e00cdb6004e64aac01c0274795eaa3074202ba0749b404e1ba7592004d62fa5642d82e20d28360b4c2092d8135ec000261a8ecb6cc0becb608ccd1953a54a02710d3a43a026b2e50aa41c0272e4aae7859b101c044d4e922a06a742ea75a8be9d285013ab81d47039358db19d3adf0894b60015c83b340d4a5da000652d278590015a03a45aca0360731653ad90864b60b9c011f56341b03979afc1da006a56700133313d3ad60027189680612d3cc0302
def r134 : BT := dT 8 3 8 0x58e0e02d400266676a8c29d28d0138fe809995a8d29c0489404ccd540e8f2809ac333a61a636a74b1404e4b2d91ab2a0d81c45d4eb6821b2d835a0dc7035254d5600380ac41c0198a69d6b80139728164001358bea064e435800ad41d0596a4aef70af41c059a17e96c09952c2074ab5a206c111d3ad00026b24ca0271a96c75404d5a5afec3075c211496c1690013335d83a4face03609828165801358d96e8013904b641a026aeb707495404ee40d403639a026e5b17ecab0f
def r135 : BT := dT 8 3 8 0x487b04b3404e6da05aa19706c0e650a87cb60bfcb52308b2b544a5b05a410296c09a0aa7272f54354e013a3a8b4c0d4aef0da83404d2d96c9f404eae0747d404d62f5be10853a18829d9106a4ae6ea944b64aa84cb608c4b4030cac65eac5075c610b53a1bc4225a7009edb0a781d0c765a01846c3c8254aa8c1d0c8a5b6885260e85cce14092eb360d83540dc5835254d4eb91280999b68009d98004cc9ce841a96c41a018bc8016b85320e86a9070065693281ab7
def r9 : BT := dT 4 3 8 0x209a04cb54983a1a001c999aa81c05360e8469c9ac4c826812796a59e06d84004d5de213e96c7e5a94d153096c214e4dcbc376e900006640a74b9404fbe0000c25c2675c0d02db20bd2f21771a5ce418706a5da0052a6040d7dbb43414cacc1d15d3938e69d569024aece00271953803273099a24b661a0273796d82004d5e981a052e601074099156fd508a29d04e1408629c9ac8829c9d74004cc9cc1340c60352f186701b509024dfd815183ac80c18360ca0376a10f96bede11eacc301
def r10 : BT := dT 4 3 8 0x82a819106a55083ac60026b25da8929d0c4e5a918468548262a027c0002462a607566687074169904040e4d5b5af6b10775c0097a00154986a9d038a14b622a72600ca0aa9129d698013b8c26d2d0134f65b2c543f4e865f2d884b5254d4d961b640d03d413a968096a9075100e4e672da7c81254bb0a9ab81d8d06a537502f6bd05dc6b7498fa9d8406a5db0ca836b508183608b090082a80000bc801668013cb8377210953a070d7d1002536d022d2d495d020e4e4ba02664e51693ae3
def r11 : BT := dT 4 3 8 0x21734c96e401a95d600962809acaa01d6685100e86980754a6020740e5ea0baab41d6986301b05be417f5e82ee34f8002b734183a0a501d1396a4ada9e9d40964b5f9dcb6af204954694eae0009ac3382e813150130176002c60a041d0c465a918594a25d33501301125393ef002a3204952542e4006701a018b1c009f64010706a4a92913155393b8cd3a0eafc21ba7431f4a0d976a472d832c0d00c2bd165bcf093cb5f9bcb62f2d4954e75a006c3f4e4e30a700656592cc2a6
def r12 : BT := dT 4 3 8 0x45f4e4f3e0de204765afb7a1cb64d2d4a6ca000652a1934896d8e68b0741e508e29d2a546e5b046bace901a05b600adc2080d81cb2bfe0ca051e0e4ec0002666f3007300094d7408529c9ac5ea34b40f1002312d4954865a95220ead0009ac4b4e2af6b00138729c999af4812a5c1d5c8013589706503a4004804b554103a19a6811296a4ad65270c9ac01d8e06a5e7004ab57c5ec2f542a0cb79618506bf19d3a4fa80c1d0ba78d58368907275d8013333c96814d902460dd14ca2c6
def r13 : BT := dT 4 3 8 0x4c25a94794e00cd4e409181f836816900139ccb6ad204954834eb1c2472d83b414983a292d49c3c3761b34996ccd404efabe05dc458606a54b03a51a8101d0ba59aac1d2996a54c83abd0026b38a004a68a06cc0092b4a582f706d4954eea04ba5afd3c0eb08009acbd0016584965b077401b808569d0387898ea8a0743e4006f82352d7dbd6e40953a40918375243675e0d0005da6a4074bd54183a19aaa692d828352710d235380f08000314f83a412d4a900700652d16a72fe
def r14 : BT := dT 4 3 8 0x7540094f65b2cd013577a854e0e03c013796d70004dc335580ee884aa5afd7c004ccd0a5bc6002400c5230e9abc1d2d96a54e838033779a981d2fd5080e87b800a94c181afb785e78012de0012315083a5ba0273196c9d404d5af2758b874d2e5a07042fcbe85e95fca00253596ca750283a172b14d83a56a026b2812db142452d83b014903ab30026e5e1670754934e996a8c07433b96c725a92a8acb52303f4796cc552896c14c03803333d02b20026b0cd269e2bd
def r137 : BT := dT 4 4 8 0xc4a40b94109a8f490028f2a391528f010da8fa440795312ae252069c07148f24e9094015309c55be01d9f01c52e806c00752003ca9fa14f59a540001cb0007db8000ad7d20001b2a512a9724e01ed0013d4f3464f9d7cc0041d2714ad240e5030493911e9d0e92e919a8faac0795ae407f580014309394015ac807801c20512ae200eb840015db80e9054015309324e01cb0502a3d195134cdaaa6a801e8ef00014c00f2a635000f2b1d2802a3840c4a408624e29634c712774000143db6262351f242a069391c51274d538f01c88f524879c5359
def r138 : BT := dT 4 4 8 0x18a4811149c522151f232802a636e82a401e9326038a0d93a8a501710002b40480506e2651fd9040ea3d1fa400504a3ca981dcd48c547d5d2014b4240ea029a01e8cfb8403aa201e5400718a4d8803e53500566356d807002ade80eb6014f80f49af01d9001c50bcec781b19924e016a4ee80700298a547c10a3caecc0773c00142f34514a8b947c352714bb8004f73d5193e77f4057c03e08938a56d31549d1aab069391a62491dc524000013928093540158ba4e9ca69201e8cf8ef5148052ed0019601c50c20151e56cb0005470804e149338
def r139 : BT := dT 4 4 8 0xa2d5cc01d1049c526b5016c0002a631428f93550428f490c28fe9028251e8cfd0f8b4c5aa3e5354312723f78009fe7aa327ceae0903b6080d47a385147e4c0714303b21d544eb00722dd80eeb800285f5a00f8e14015311ce2d205c4000a804d8a02465402a3d264407141b31948542e60005402a401e56bc903a2000a1794e8b500023893800dc8ea00ad652061d27142f299375500f2bf1043aa3e3f553603d227495275ba0d180e471649c006cc3c501d4f4e9c0722db80ecb80e285f79824093a9f01e56b001e0070c6701c62f6
def r140 : BT := dT 4 4 8 0xabc07958fa4ea2273a03911ef0c076980714bb000001c29d18ae400ef1820b51e8eca9ae007da80cd80e469bf50491270096d4046eac224e467e7046f189020f51e56405005472735014c48052eb0014a00f2a6269e300e01624819801c50bf42038a422a3e3450054c4a85797f9594015a7007951cef000290ba8f8e54015312a63120549201400b6810128f4974800c900e28606328e8c5460a3e1c938a59d205aa09f27ba32b9278203a96982a4e455980fb3c141a8f48808595a4e82547958ed40151cde00e01cd000506c7c4d9c3318
def r141 : BT := dT 4 4 8 0x1b001c52bc01e0073a6000a0d88f1a90252500577203bac000a17d8203e47568c0723ad261351f9401c50f90a7ad1aae480eb9800159f67ca327c9a0c938a42ca3ed10508a3d22018e2b51fa901c521951f1ea802a634548052e80013348050c0a6629a8c6a6ca01f544eb8072287947c84a00a98ce8a024b56940723aea409c269501e8cf90b71820a51e92c89027c9cd00e447bdb000539c000a0d8f8b7a3552f49c0003ec089147dbc080d47a4ba81b401d8549c50f9296300f0161480006e1f51fa001c521051e0070a84e175354
def r142 : BT := dT 4 4 8 0x155480537a03ad900054c275544ea3c05813b701d1c2802a7c718b147d453aa01c8a3e50054738403a8c900a000dca2a39517a8fd680e290ea8f0039f7044ca3edf0408a3d25712074818649c88f5274f4805278900a0dc42a3edb000576203ace00054c0d2581b9a395cb01c028299fa7da32b4d294900a6d4075a60a1547a43f31436a3ed600054c78003a4556880723ac261251f19a802a7e8531f1c9b2407dca083147a4dd80ece00e285f9501c506c47c701d7103500391c30a3c00e5ce0023250054c4725215f30c
def r16 : BT := dT 4 4 8 0x8415ae01d8b01c529b01f608002a6330aa2b51e936a08ca4e44525c88269693a65545ea3d278c14b80fdd823e9391265ad31b28f82407953f239e35500f01e60011028f2a614749d1428f2b6d80000385488240b3818701c8e0301e5472745012e2802b6b80093d50a01c8cfcf07199ed600e013f49d2ca802a615180fc000e296d4ce127002930ce0a8f547c0407143f000a108280b4400159f24e003778828893ac80005768086147a32a38c20ad300ea100795a5407ca8a00a98dd40027b9ea79046a68d01f1649c50c0fa7f1d62f8
def r17 : BT := dT 4 4 8 0x22290314038a5d20025c50054c6a201f6403000391d2403e0901e54c4f108a80b380015a5807c04071430f7024551e0232938a0d934bf9924e294049c006ed90472a3eb3000550091114d4a03e65560c07239bd59401d0380f2a7f4e00fb0413fcf53c823716a028c01f28aa160391a72a9473c1342802b734812da802a6115a8f2a002493147cc127148fa4e2837ec067407584089d47a48dd47ca4a00a98a18e2b3c118a8f49724815d022151e90fe6154a527230019422a0005bc0025750054c73403806b411749c88a498551612d9
def r18 : BT := dT 4 4 8 0x424aa7a4eb4a40299901dbf00050be58938a4dcac880eaa261b51e8d34e1664d0e03d1c7ca3c00e678074bca00ad62000a8e150ab849405a40c400e4772800003979024851e026d5010d28f2a626484954a49d2f49c53be08f147802a90d47c9d2714ab811849c8ca8c46d9b5aac07da6099a4e4773824151f1128f2a81db000006c47124814280f2bb9040803d1954eaa025d54f93dcf408dc51c03e18038a18230f78926a901e032e03a58540807233ee3800290500f2a383fb3018101c8eb5047527232ae00002950480506c7c51965324
def r19 : BT := dT 4 4 8 0x44d2074c14480f4774033003a2451e54fe14038a0d88e2690308038a40c07141bce80eafa67f9ee7a046de8d01f0b01c50c11472ea00774013349c8a8493ab4988d47a33ee302549391474a3eb200054c4c509aa4c51f8101c52de0010fa8f2a6375000011949c506c7e601b89a558801c8c02a001f6248052aa900a0d94ea501fcd000527156540756130701c89324551f600002bd6001ad00050bcd07ac26a000572000a8e5e0000051e03e36938a1815394097a4e4537aa7a93a3c938a1f4e8a02ba900a46ca3e5250054c4d270988320
def r20 : BT := dT 4 4 8 0xd580ee9026c939157c092a4e465524a8fb1a62e51e8e7893800d98a2899394780b8413f49d594c46a3d1a6ceca02c000057ae0a2c07c3407143e3b9ff1448134a802b0301c506ec5000571e03a55541803d21f98f96000a5ba0a4407d6e09024e469d14a8f2b35a80d6000286054338cbc28a93d47f400014a5c07d76000a98de60cf80e01b20438a3d19517214569007608071400a324eafa40291a49c506ca450e9c0750c03cadc80a0a4e81407953f9f67c9ec11a99b153a49c00a8c55e480531203a5350054c0a62e1482db
def r144 : BT := dT 4 4 8 0x32099724e85a4e290da8f905401531b8415580f49354e640722292e520ae580eb9415780f49634c2ea3e769cf80e4499eb056c03e8951e54fc8e79454a3c05992054003ca9871c0755003cacb6a0000e15290501272a0e9391d06a3ca8e5e8002dc000565750167831493919f9e0e433f2c49c037e03ad900054c22351f0049c53da0dc00e005261bc015e80fc0a4e287e001432090251500577c03800dce2ae200e92140159a269801e8ca8e3904c9927408a3cac2aa3ed400054c66a5017b5e979ec4a20d51f9601c50c0f87e1d32f5
def r145 : BT := dT 4 4 8 0x148a808524e2934a80b7000153188947c90a8024e470928fa254795313c6452049ca00ac2ca3f02938a185b936280f019901c506c9a5f6c80714e000e00372caab901f19a802a8048a45512a8fb9410349c8eef04512750ea3ca9fc38a3e4155fd7a5e7b13795150628fb4418b49c8d3952a39e0ba00015f9800b6c001530aac0795001259803f60038a67c07141bb6263a93a42554e03d256e03ed200054c50c7149eaac407a4f90008e955080f487f7083520391800cb2290004bca02d700054c63493804b539701c88a498549602d8
def r146 : BT := dT 4 4 8 0x1924f3c077a400148ca4e9fa40285fac01c52ee04452775014d80f469a70f3020751e8ebe01e00723c93ade00056315005470a855e49204a4a8424e4732a800039392ac801e02ed0014d00f2a6264c9279403b5e038a57d35e00f00556180fd380e29172b30039195188da36715a8f94d5b301c8e67558203ea201e5502b690000d88e9250102a8f2b394d08a3d1955ea002dd05f17b5ebb13783947e31271430459ef492a2951e022e93ad8060927233ea3a40294528f2a383f93150149c8e35567407232aa024029d0000506c7c51966325
def r147 : BT := dT 4 4 8 0x293501534c12a3d1cd0a8c24ea9007953fc524e283623a4d404112714c1a4e28371d49ddf05fd7b5ebb13683547e2d271430449cb2849d504ecc0722e100eed02a301e8cfa8c9d500e455d00f8c94015313164d36600f80a4e292f280a7c0795319a94000cc80e28363f2fcdbdd208424e46011028ff100029d5000506ca712a8fa6a402978822a93bb00c3a4e44996280f9014015ab24096a40285e683d7269000472a00a8e4e0a00041ea3f36038a18152949d780e4577837a03b3c038a1f5e8003ba000a56c03ed200054c4d27098731f
def r148 : BT := dT 4 4 8 0x4ad275493b601c8a3e569407232ab2407f8c15700f47bc01c006cc54a2ace01e026156fc0776415180f469b7b0009014015aba60b51f8d49c50f8ee80528a02e90005706938a0dc8aa00ac3d275aa0a3147a43f31d2d2014975508a8f8dd5a001c8d3aa901e56eb0012c48050c0a867198ca26cf01f50480521751f1da802a6339aa3e93804c934e00f46545cca264893a04938a007180777c0014cd00e2836522824e93a0651e566457040750aa3ca9fdf57c5efb128bb01ba01c00a8c3de000521293ad300054c0a62e1472d8
def r24 : BT := dT 4 4 8 0x2185016b480532603b74000a17cc927149c158b01d10a8f2a7e6294147da12014b7c0044ea3ca98c5ea3cacf127554000a98150c68614050003cadc40036a000a185e20935478088147951c27c61200083007951cbaa4001d2061c0744807143d301505cea401f6702709391c8ca3ebc98a147a33fd700028362393d4780a1a4eda000285f4b80f98550080f496d4812a2802a6078352309a8c07f30001497150901c8caa4a51fc2000527c93a1001e54c0d10c2a9e01f7c5ed7a5e41632b6c18e01c00abce0037608200e458501d1d49c50bce8861f7392
def r25 : BT := dT 4 4 8 0x8ca74a03b9c0a0807a3b9819201d15a8f2a7f5682200391950ca329a924e01de063c07002980407958880e28363f28b4403a70938a51d27452a3ca9870413149c8ad6047ea3eac0005500e3194817f5ed7a5e41632c680e00374a80f80c0795b4014200f95551301c8d390e801eb9ad54000f49744812fa802a614d00fb2a40296f480006ca70ca80e4026c93914e4a02b8900a187a80057608bd47a48f547c7d2714303b9ed0ca80b280015a2a4ead0001530bb814c49c0242938a0d93619553a03c04b4a00a8e58530380f471e49c506c9a5296e338
def r26 : BT := dT 4 4 8 0x21a50002b80005472cc98d147a396552349c8ca8b94449c006e8701e007048284692000f080097950a01c8cfa9c938051003e58542403d22018e1a501c7046ca3d1db4002b100054c69293a3051e566d5478a3f4c09024e449a85418eec34a039a08e947a3f2000ad4001530bc819901dc000052d70482a3e2251e55010d1a4e78075a537d5f17b5e81640ac810680f4857764d292758930501c8ad206180745007143e48a6da101c00032e03a0201e566e501558002a6269a7a4ee2800292549c506f22038050203e5650054c4a85794e39f
def r27 : BT := dT 4 4 8 0x11b4caaa3c05ca0a4007c58a3caa07000014b8a71203a5a542403d2269c2febe2f6bd02c654549d2eaa0c01e90fe9601f634c0803d1da60a1407d50000aa021d1086d4072c0014a424e0037f0001bf00052de990547d56091a4e469a8486d528a8fb4a40296c80089d479531b9c006e40014a0407e9412149c88f8ec7b9e18a947951cb3266693915ac0a2007802b2e71c0014c700e00370701c5000463546d3a001c031e03a16038a17cb0a8980e465432e2000294349d56824c93919f4eaa025e938a478a3e5750054c4d269978280
def r152 : BT := dT 4 5 8 0x1982407ac0002d13247ce89002c34d9003c5af0021648fa840202e451b2d00087a00002d2f9402a70080b8daaf0080bef001f1514005c6a2e8dbcc1202002880bcc45009a9200586b389566804002a00080b87c57a60a00014614405c3ff500000548983923f2448f16218d42ec66a2428849c56e001e4d630043bc05500102622cb89002c1e09ecf0080070c01f342400b0d2172885c2050251027f68002d40000b8d4841d54c151194429848016b700c4923c985d6500428448016df003e902880b8d473cc130f14427c9ee7a9e685c6b2d950e247800bace4809d938424792c1491f9d0078b0d0802484503ed
def r153 : BT := dT 4 5 8 0x14c9525247d389808a204d331512247d560101722c5a564091e4c2e0de992ba400f00af130f247800b6812880be4491e2c1e1185a48891fb80078b71c01f5480405c6b41276200f25958aafc0211614005c8c3e5325009fe7b9ea79a171ac3491e001e854a214194405e502a042885aa064c91e4c552508c90e5d6040051027fa0002df0000b8d61a2887940002def000000785ccc9202904ed801e4b790003b8000161ada89011d955780409ebd00867c01e2c3520c876649012514005f8a00f8d0a002e359b8ae6003c034200f160f0ab99261d288005b4000170ff840a1ca204d9e0078b0785516a32438a
def r154 : BT := dT 4 5 8 0x334480008e0a002e1ff3015a00409ad9034600f26170cbc40078007a072880007c280b34d140002c2480b780c5123c9889ce00780410510b600a48a204e461b734480a3935b00409a5a280462500171b72401f5800405eed02bc0084989d0003c94a84911f20dcd12029a4d7401026b21202352800b8d6722a3248fa012005a572ac100854401017231274d151e247fa409f67c9ee7aa1722464551a5102717fd80e5003fc4061491e4b291506247e5091e2c4427ca9c8491e00008b923e822880bddc0008aca002e361d39e00fa292005b4a00f160f44491e01009442d60000b8d85d1842e43fb
def r155 : BT := dT 4 5 8 0xa6cab54020013295081442ac0080b91a8048016f88109247db40524510272a0f73fcf93dcf542e35e2803edd028c288139161628878c0a10a204d2995029442282800b918942539b24052c9002dc80078007ae04809f92005bde05820108acad1803c98a848e6c9b44021e90000b4b2500a9c0202e3699ca01392400b4025109293a1007929108221e4215500405c3fe6036600f25958a820a20002f1968e4801687123c003d872478b000270ed4d95202478043c91f8b2478b0d2d8032648f261706f442400b70c01f1695a600793112f50006bc01e2d5e0042d70000b8d8741d23402c4
def r31 : BT := dT 8 4 8 0x4fe9ee3d279060dae3063007002aca80e018401c006c7d4400fd6821001e8cfeea00132aa120391cdea0000e18cb3ce00eb2013e49c8ede052d274c2a8c147a44e94947cdd2714b4c12228fa980015403c40807148980e28370500f2b668009614015312a9386ef3a03a6d500564c51f312802a634a00f0122a8f9714015312ac7d20009cd4042203ca98d6a000ad9c00232038a18150b187d4058c09ea4e473a280ab812f49c8cfeec0011b28f2b8001d52824e93919f1de1f501608002b2eaa2b51e90ae8d01f0580f2b2449c506ca8609d135e
def r32 : BT := dT 4 4 8 0x220553c03c0566000a8e5a131ca8f472949c506c9b5649d3c49c53b400260938a17c9ea3f6a09b24e4400462d640902da900a7740044007142fa9a4e01d20600074b8a86007a44d3848134b80fe1000298701d55021401e90fe765000234038a0d8fccd36d10280e4023f51e8c02f1064c076ec001491947d4c08a147a440435ad30101c8a4951f560002a636548052b2900a0d8f8a9cd80eb14001592947801c82407959c152228fa9000154032440a020501e57ae0a1807d7920143eb9018b01d0d01c527d9f27b9ea7906f2549c51613c8f1e937d
def r33 : BT := dT 4 4 8 0x4852000b8814500f8c9479540dd80029724e080743003ca9f186ae93a02038a764004c2a00a9859c002a200054c47254c42a000535276b400142ff7000dd000292328fa9012949c8cfced214816b4c100722c280e00374700fda0218039159609fe7c9ee7a9e41bc6c07146756a2c7caea902635462a3d21fda133849c8b0003aa500054c0c310aaaa93b8409e24e4517a8f2a39e7051e03c04dea90d47d6932749c8934fe7c48539a01d620002b1101c506ea2938048aa3e5c546407233f31442acb00e81c0795eb00000372649c506c4647164322
def r35 : BT := dT 4 4 8 0x91a40b1c0015b8400468a3ca98cbea8d00e465432b0010501c8e9893a62545007233e8680e2966827f9f67c9ee7a06e014cec77c8d20482a3cad39274c6a8980e467db80005236038a0d8fa2350002d40604076a011828f469b72000d90002937a80a7412949c8cfcee789b888d55849c031003b5a000a17de00c800e9d24e29680009524e286076cb00e8380e298601c006ea2938059600000e0fc9aa600780d580028374780f9a550b01c8e715000070c75549dbe0478a3d1d25274b927142f9d954480f99953649c8e5b5005470e4781a5334
def r160 : BT := dT 4 5 8 0x6809878a20011994005c3fe802b9008136a401e2c1e157ac00fde003c5ab4480d8003c58696780426a4ed801e4a0013464540500f680005aba480c8123c5869d300780548980123edc0298288139507ba80a85ca21422400b41c91f15154a14409c8b7b0000033448f160f08c38c79740480a4135f80409801389513247cec9002d630042262aa80081391893f5818124792d920108b0a002e36f280005bb2000160f08a2ee3648f914a002f650040003f4494405ef002c400844850017230dda024050a51017ab93031443bc00016224c8542c91f8d2478b5f57c5ed7a5e716fa50078b170a926a42a3d1
def r161 : BT := dT 4 5 8 0xa84a00013115051442b20080b91a7648016f90102247d3051017220d7d7007e0491e2d592405c2000171ac9c500888a002e360fc5de8490001cd007cb49002c34b712027448016b180211215a90079311482a84a01eb030848f2582923c003d071442684e3091e4b25957f5f17b5e979c5be6c91e2c6c2e4971107d400171815880409c8be8037000f2580123e252800b8d46bd093d5007d089de003c96af0080b87ece4c1e51000bbc0b0c021da034e00f252a11643ea12a3448f910a002f912478b07ba200f00b140216e0199247931146cd09316247d0e51017ab1200003da60078b07827138312372
def r163 : BT := dT 4 5 8 0x1519402472800bcc2500ad00202e36b7c0cd123c985c1bc80561491e4dcc007dc4065091e4c44c6923c5a4d2afebeaf8bdaf58b7002b0fa40aa328058201017e7003ee3032648f26224e09002d9b2478b07845d1920002542a0248f941358004098a93214026448016bbc0010e95a900793114832103cba327b000f0084123e5a480161a4e0544091fba0078b4a0500d5003c586a4145891f872478b41891e001ee8803c024b2800007c461570c14400256480160f41e510ba40c5923c9af10000007c6dea803e7c4d7801026e4803f5c00f161a5ec0412510b980db003c9adb0000b87c7d2103a0388
def r41 : BT := dT 4 5 8 0x94934b0042c20000bdba0008e4a202e3690003c583c13d6c91f5d80005fa8000994a002e35954a215680005ec80201008000bc6e1d7292405bc9918a204d53247c6401e2c34d980005b9600090803c58682dca49c7803e0d0080bdfd7d5f17b5e979020e880002c66a18021ac02140081340a01091803c586a419402318a4aae123c02ec4d0001000175dc062801f3f2478b674098923c945a3d452500008d8a202e1ff200027848f16924a215f266048f252210234a9200857c00017944a21a40000b0d66b2a2200f269c8a930a20002f19a2928000740001632400b0d2820084d05001781c0212e2478b0d4741b439239b
def r42 : BT := dT 4 5 8 0x95135f247d7e00017b7000169263b28813117e0062401f5900005e220080b87c6cc7803eb9020e00813d4891f0e00405c6b0a80405ec602060086600002c451b47d520010af80920a204e00a20021130078b53891e001e1722a2ab648f00b3c00150011b94409c8d7001408040026248f160f0ac374676544d7491e0152811b007930ba8448f16b2800163264600f25220d75c00005efebf2fabe2f6bd0106cc480163355c91f5580005ec4020e00fa580002e4520c8ddbc985803c9401622400b07827ad123e432880be7409a923c945b3b94027a48f16b89349247800b46b1c02a435d
def r169 : BT := dT 4 5 8 0x154950b1442422800bcba500ae40202e36d0123c583c13f6c01f1d94005ea8480b940002e35b540211694005e482a81288000bc6e1d7549403de058c01026e9803f3248f161a4cc9002d4b24068491e2c3416ea92a1e48fa34a202f3fcfb3e4f73d4f3e4291120058cf031442584d2851026a14a21a32478b0d483284469a927b800f00fb01001440005d37150a247efc01e2d1d276200f25168f5a92400056c010170fd90901bc0078b592010ef81b000792910811a30914423e2800bda2010921200586b758191247935e4059801000178cda924000540901e30000b0d2022885d000017a1ca21ae0078b0d4741b2390398
def r170 : BT := dT 4 5 8 0x2aa2bbe00f8fca002f2e1403d205760102622dc0984923e322800bd44510170f8d90f247c72551c51027e9003e9c2880b8d6952880bc8c550c5108c1200588a368fa840a211f156400409c010414432648f16e7003c003c2e6a89ed803c024f280440556e01027234c0540251000d8803c583c2b0dc19caa8aee803c02252b3648f261770801e2d251403c6068c91e4a441ae382800bcff3f4fb3e4f73d790bcc0001633f5c01f1594005e442b0e48f858a002e4520c8e7bc0c5923c9401e20000b07827ed003ec30080bc749da803c945b7b80037a00f16f881c9007800b46b1c02a435f
def r49 : BT := dT 4 5 8 0x13124057400017b600016b264028813117dc060801f5600005f2c045001026170f75a00005f9e000000f4b4510d280005ac10006480002c351cc61d14010934a202f4e80005c3f80007c6401e2dc402a648f00168d53124045401e2d06007d34000171acff3f4fb3e4f73d4f204c8e003c5b7c043801f31952a0079314ccd29244d3126c248f00bb92024200f161a51c91e2d290078b078458c4a97ca2159812494409e0200fb4131e94409889e0000548050c91e4d372478b0786b231110078b4ae510000fcb651000948a21652400b0d45d8c4a013794005f94040e01000175c8901478135247931104d1882f8364
def r177 : BT := dT 4 6 8 0x2b114011d0a000ccb02803d602c000222912edc260424422c1400198b09aa05088a43210d1a0a000cd3c48000021b68008c94480062411401121200180e83f06b4142846cd00221987450006422800910cc89100c5104f4c008000310e9588a00ca89100c6184884342800321d5fd7e5f57c5ed7a5e62a66704880627c271c2442e301aa1220291686c8b10952b115e1002000fb8000d089100c073c7002018d489100c0421336226df0023198ab240088ab022443d002bd00222912ac024022415c3002029db80100c0421d44c3222440316b8011000456d8011005a40047ca0000301d066d88900bbc0000669426871422000cbe400020f15b50020291282a06a867c3b4
def r55 : BT := dT 4 5 8 0x26528842a01017b540016d2400b0d7d805fd7e5f57c5ef7a5e40975300005e0e0080007ca88dcaa000215700005e96025000f26175c004ba51000c6013d247928b4651d94180436604a051026b3c000001fb7931f00792efc0ab123c005a31d2804a801e4c2e808021220078b6e00013314005c6a398b41999b9202a448f16ad923e4e00f161a54a052c91e4dc102ae48f9a0a98003c98a6454dc9988a2001048040003f4f00005f74042201098803c5888360cc9dca012194405c6d492478b000278dca984a2001c6020b0084805101722c0c010ce80005ae6480c4013b2479290c8121030636b
def r183 : BT := dT 8 6 8 0x2e500234a8a110ccaa2803da0000301d5b04cfe9f93ea7c4f71e93ccc538985000668e1422000885cedc4c0028462e14001985856a04880a43298055ba0044010c13bd0020280c43708040628466626d000222993c50000022f780cf8910144fc4f58008000310d90a0ad5091014865410a11d109100c4e04805cc0000321d07e0c50dfd6e2803a4004031db0021a71220180e62515cb002029a089eb8010ba006c04880a45a12d5b8ab880088028914220008a1e1400199d09a44508ec44880604a0ec1c17b8000b0c0088643be480100c0000af6e26e1002200a309a2c508d8000443225d0c28463a240031f300010813bb0020281244688f86983bd
def r61 : BT := dT 8 5 8 0x35c043801026b44087003e9648f16227a8081803e522880bd10000170f8d93d2400058c000c78000586b1400405f0804dc01e4a2d1545dcfe9f93ea7c8f71e93c814b5804a851026b280012494405c6db902b248f001686d65247e9408880204d6080028d0000b8da1400f9bca002fb20004d2500171a8e64008467a48000af923e5e00f161a41801e015a247cd654d801e4c441af4c00016bb9310007cda54c401e4c53b0923e970000bed00864021800000b1108220d1e94021f0080bd7491e001ef00162247d3a00017a1923c583c35c7a5000084c0212394405c6d2a0078b5d0901422478b0d05b18634038d
def r189 : BT := dT 4 6 8 0x4b84d38284453288ac70910e580100c0956a138312216900110cc1028003211076af45000024614010f1200180eaa81422198209db89101406217433afebf2fabe6f7bd2f315325826d40022299285005920044321dce44f6400800031077e500212513510a1114c8228020d1400190ef142442ef000019990900ba40000643a0fc230235af4500003be00435e2440301ce18488003b40042eb01b61220291283ac98480063ee03202442ed01b112202916bc20042171400199a09a64508c004800604a11c23dbd12014f8a110cf7400800021b009f100108745000678600403010875de8900005262846c70022190ef54244031f40001c20020180e43206a87183e2
def r67 : BT := dT 4 4 8 0x5ad2700b3011501d5049c50fbce083007e5c12ba8f473baa380380151fe50038a57e098547802bab8005fd7e5f77cdef7a5e400506c3a19721aa0401fa400052c40018800050c2e00011780f2b5e49d4949c50bcd16849c02ba001428002a630900f01ab04880700292695467286902a504b4a3d258d27001b9514795ad0004f00714302a5a527678001486007801c9880e291080f00383f26e86981807c4e03cadbd33701c88a6cc93b2c000a4baa3eda99e80e447c7590d404a80714ae410d80fa00126a8f489f478002b754814849c50bca6719db34a
def r195 : BT := dT 8 6 8 0xf58010004982b2a2443a00040302559c4d1828462e26d7002229bdc06704880003212fa81220188fc55c200440019c5c28027f4fc9f63e47b8f49e660016c7d10e1e1c313420a119209000c4882802102400301d4c02802af142219ef0010e480100c0721fbd00040011d0a008145000643ba485088025627442440001885d0ce0f8d86280225156d00111578c00800021b50008866341401bc1220180e8337a40084784800629814220008b62244031508a11000441342f6c315430a11a9c508867de036e24405018f98008458480062dd0023ed01bd12202812846f0c4806a848806239154d8a11800559a0044542ec1e280033f50001c80020180e43288808ec3f9
def r72 : BT := dT 8 4 8 0x2d893aba938a00794006440014001bc30074b4071499147801c8540780aa4004000014302a16124280cf822a01e8e3603b02000a17db808900e8cc0795bba40a724e285e7692156a49d5a49c52b604c6a3e5051e550398002ae938a41814d49c88a4c0779eea4240a800015e2000c2800285f34a8f0158022201f4101c50fcc7990005372087407802a9a80e291300f820002860532a69090275545803d26fc10e00fb8a6760391266400014aac005b934201c88f8c348480027f4fc9f63e47b8f49e53c000c4d33328fa2415449c8e5e51f4301c50c0ee862133a4
def r73 : BT := dT 8 4 8 0xa780015b1400559271430f2022803a5b51e54008d4b8002b5c026551e00ae6951f440002b53022801f0500050fcf06852530d01d5e49c52be0013d01c50c23601e56ab00137aa8603919f98e9600056b3044403e7f4fd1f63e47b8f49e40057828d00e000023348decdaa3f3a097d47a3c0023c01e8cabc0085407e3c12ca8f4756026351e00ad013101c524003800dcd0a3c054808a407802b2792d0700f8c0079599947801c9b80e29774cc4a3c0151364954d6a3c0564088c07ca6a3caa043803c05d932a01d4e49c50f4c26e992337
def r200 : BT := dT 4 6 8 0x1ec0021dd002018002ca24022224003000043c60910d689100c5c80044001152a284401148a00c009000c07419835b9024023e26aa142229cd89108089000c0732e0ac90910acc508867ee00039c0040301c88ee409f50010ed00100c46c2ae300236800110c8994c1201d7002018c309e68010140621d04784a1640a008805000668824020a2400301cdd2004401180aa88508f044880604b0ef191200189c89a7450880032da89100c54c2847082400301d0650cdb205005ea02ac14222a9f89a70508fc406ec4880a05a8809000c4562803dc038424405025075b20500002febf2fbbe6f7bd2f2bc4f002f0cf73001182457500080a6de0023c31220180e84789689a444f
def r201 : BT := dT 4 6 8 0x43c280033228a00eb00100c07564139412216d80110c800152171400198e055ca00440019dd2004608140019898555028470a240030258900fab2456344887780080623e1401bd1220180eab61422198ac5005de0386244052258778585000663315510a11bfafdbeef9bdef4bcc5002a10f9a122000000158748816ed00231d136f801114c004d78284452195804d2a28461e26d90022298b055c600440019898d889100c68048800021ba00088022415548a110006617c2da8e1423580a110cdcc004400116dc488063ee02e20022000c82ef244dd6004401190aa8c508da600443226538284401f601aa1221ce0020181243a884078c3dc
def r77 : BT := dT 4 4 8 0xb0a4e2801e20018b00052040005470a7b60012ba8f2a6142825a51e92a3058d27410000a9f9c8b39354046203cac84075fd7e5f77cdef7ade57800169d6d804600747003cad4d27141b315352000008e80e014f822d01f4801c50fcc4471b1a6a40a680015009ad47808a007c0c0a300e467e6393553628fc982bc93916d0004a8a3ca9859808e00e013ba80a824e2860623c29a9023201e5774002e49a000e447b3528fc5000295202c893ae09a380e4498848a80ebaa63501e8f6009300e80414301c8d32c404d0a3e82000560c0005470c87fa0b3b4
def r78 : BT := dT 4 4 8 0x29905892723b4a4e0037e100003560b324e00524c85007d22000accea3c00e502000ad4208b407802b2795b4e480024603a84038a17c3403e3a01e562a01f38aa9003919f9e24e5014802be9391d5e0020004aca3d2207140056d27149dd56349d0e054d27224c41a267c26e51f98000537c09100ebfafdbeef9bdef4bcaf0090407e992ee000c480029538000038538a80e9a80e29b204940700299a94780a7c11700f8340015403219b3b2a3401e937000000dc70074ec0714001bd3933628f979479581400151caca4e294901c506c7c5514234a
def r205 : BT := dT 8 6 8 0x1e1002018002c4240216240031420a000c8441966c2402d70022190ea05156d0011154462bc600428814001912c4406bf34480562284433a112213fa7e4fb1f23dc7a8f29e2b80198879605660488570284433d30020180843b59a280000006744880021f15568a11e409100c0961d82b440b668a0086850006400bac008802a81423430ae30910148961df9a26ec00231313de0020289a0900b500088643a9305670488002f70001d00020180e83b08fd9a2802b21422199d0900f900e00910140937500118509000c4482bc80043e0038e2440502d09eca8910fa80ad45088a660274c24428115c312202916a44157400118085000668c1400190883c09889d0473
def r206 : BT := dT 8 6 8 0x4322bc4004053e9002000086c22400012b13e60020000c42e528284611140019b9c008800228045000662115568a110006617c346ce140000d18910e109100c0734d0a11ae8508866aa14237880e40910148962439c24021015df0020298bc5005002ad600222a1328a2403b60040317b80f18010c709e98010140b42745204a97700118c09000c4f84e884884fe9fa3ec7c8f71e93ca78af608a113b9515c12010912001889c500000220cb951221b51220189909d28910000637500110043e2aae1423468a000c8981e03def6015a0a11154e048000021ce0910dd89100c00010ece15760011b780088668514001908bb2004031c912201808426067861c3f3
def r83 : BT := dT 8 4 8 0x10a80fa4c16549c8ed693800df740000d202d093a1a000a1e9828b04c6a3d26bc004b6a3ca985b1274fe9fa3ec7c8f71ea3ca7804bea3f8d3600000e2c11ca9a40bba40292901d05051c07223d88007c7e03cae7c11880f9c954d01c8d350d534c3803e8a000565a03a10000a17c4a03c053807141b1f97c72e7051f92000525003a02091807a33eec000c100029070002a385394d4000d6000965479530b14005792714ab24e2836532c23901e57660b524e00534001c52ce93800d8faec900a69c12e01d4901c50f6be000023501f1400050c0a85e95b2f2
def r211 : BT := dT 4 6 8 0x2951423098af2801014fac00800021ae8900004904fa0008634480060490e9058ab8c0088aa5e2402db0022190ebd80042febf6fbbe6f7bd6f2bc4fb7c0089be1b1400000885e09f5a62803ee000031a912218513c7122028126a014235f8a110cc7c4d622846f201cd12202916c505a62a9c1423050a000ceb448862048006039a945088039c2440301084d0e7115de0004624240031a812218113630a111489558120102120018a38500064220cbd3120000960900b640088643a914500778008063ac004030108650d5ae45088666627d400400018f00488063ce0040001084cfb00000c49c4eb8488724488060498f8500002b51423941200180e8330728694391
theorem k9 : ckRow r1 r2 r9 2 9 = true := by decide +kernel
theorem k10 : ckRow r2 r3 r10 3 10 = true := by decide +kernel
theorem k11 : ckRow r2 r7 r11 7 11 = true := by decide +kernel
theorem k12 : ckRow r3 r4 r12 4 12 = true := by decide +kernel
theorem k13 : ckRow r4 r5 r13 5 13 = true := by decide +kernel
theorem k14 : ckRow r5 r6 r14 6 14 = true := by decide +kernel
theorem k137 : ckRow r129 r130 r137 130 137 = true := by decide +kernel
theorem k138 : ckRow r130 r131 r138 131 138 = true := by decide +kernel
theorem k139 : ckRow r130 r135 r139 135 139 = true := by decide +kernel
theorem k140 : ckRow r131 r132 r140 132 140 = true := by decide +kernel
theorem k141 : ckRow r132 r133 r141 133 141 = true := by decide +kernel
theorem k142 : ckRow r133 r134 r142 134 142 = true := by decide +kernel
theorem k16 : ckRow r1 r10 r16 10 16 = true := by decide +kernel
theorem k17 : ckRow r1 r11 r17 11 17 = true := by decide +kernel
theorem k18 : ckRow r2 r12 r18 12 18 = true := by decide +kernel
theorem k19 : ckRow r3 r11 r19 11 19 = true := by decide +kernel
theorem k20 : ckRow r3 r13 r20 13 20 = true := by decide +kernel
theorem k144 : ckRow r129 r138 r144 138 144 = true := by decide +kernel
theorem k145 : ckRow r129 r139 r145 139 145 = true := by decide +kernel
theorem k146 : ckRow r130 r140 r146 140 146 = true := by decide +kernel
theorem k147 : ckRow r131 r139 r147 139 147 = true := by decide +kernel
theorem k148 : ckRow r131 r141 r148 141 148 = true := by decide +kernel
theorem k24 : ckRow r1 r18 r24 18 24 = true := by decide +kernel
theorem k25 : ckRow r1 r19 r25 19 25 = true := by decide +kernel
theorem k26 : ckRow r2 r20 r26 20 26 = true := by decide +kernel
theorem k27 : ckRow r4 r19 r27 19 27 = true := by decide +kernel
theorem k152 : ckRow r129 r146 r152 146 152 = true := by decide +kernel
theorem k153 : ckRow r129 r147 r153 147 153 = true := by decide +kernel
theorem k154 : ckRow r130 r148 r154 148 154 = true := by decide +kernel
theorem k155 : ckRow r132 r147 r155 147 155 = true := by decide +kernel
theorem k31 : ckRow r2 r25 r31 25 31 = true := by decide +kernel
theorem k32 : ckRow r1 r26 r32 26 32 = true := by decide +kernel
theorem k33 : ckRow r1 r27 r33 27 33 = true := by decide +kernel
theorem k35 : ckRow r5 r27 r35 27 35 = true := by decide +kernel
theorem k160 : ckRow r129 r154 r160 154 160 = true := by decide +kernel
theorem k161 : ckRow r129 r155 r161 155 161 = true := by decide +kernel
theorem k163 : ckRow r133 r155 r163 155 163 = true := by decide +kernel
theorem k41 : ckRow r1 r35 r41 35 41 = true := by decide +kernel
theorem k42 : ckRow r6 r35 r42 35 42 = true := by decide +kernel
theorem k169 : ckRow r129 r163 r169 163 169 = true := by decide +kernel
theorem k170 : ckRow r134 r163 r170 163 170 = true := by decide +kernel
theorem k49 : ckRow r1 r42 r49 42 49 = true := by decide +kernel
theorem k177 : ckRow r129 r170 r177 170 177 = true := by decide +kernel
theorem k55 : ckRow r2 r49 r55 49 55 = true := by decide +kernel
theorem k183 : ckRow r130 r177 r183 177 183 = true := by decide +kernel
theorem k61 : ckRow r3 r55 r61 55 61 = true := by decide +kernel
theorem k189 : ckRow r131 r183 r189 183 189 = true := by decide +kernel
theorem k67 : ckRow r4 r61 r67 61 67 = true := by decide +kernel
theorem k195 : ckRow r132 r189 r195 189 195 = true := by decide +kernel
theorem k72 : ckRow r0 r67 r72 67 72 = true := by decide +kernel
theorem k73 : ckRow r5 r67 r73 67 73 = true := by decide +kernel
theorem k200 : ckRow r128 r195 r200 195 200 = true := by decide +kernel
theorem k201 : ckRow r133 r195 r201 195 201 = true := by decide +kernel
theorem k77 : ckRow r1 r72 r77 72 77 = true := by decide +kernel
theorem k78 : ckRow r0 r73 r78 73 78 = true := by decide +kernel
theorem k205 : ckRow r129 r200 r205 200 205 = true := by decide +kernel
theorem k206 : ckRow r128 r201 r206 201 206 = true := by decide +kernel
theorem k83 : ckRow r1 r78 r83 78 83 = true := by decide +kernel
theorem k211 : ckRow r129 r206 r211 206 211 = true := by decide +kernel
def sS : BT := dT 64 6 5 0x2a9829067a62e447f11f867d21f087b21e867911e36c5e7a97cff299ba1e8979e5cf171f424758d9f19435d2d4434f0c7830fa4eaeeedc2a306841a01648b37148c62118802129ec5f219c283022828a031bb18c8715a7107c226a879424b992dce0734be3116c25aa989458b862d27049a61c5d0fbe5e835234d8b342cc167a8948c3628d0a31c91a18619182c20a18267e6418b162818915242069fc37e0df437c11e8279a14d9b0655f6c6da17645d017046889f1ac465796c15a09642500504208a2e8ec90e5c1960e201fb85d218af0285120463c1814c018d70b2438e76f83ae0eb0ba80e30b01a4c2911a40682190c50ea397c55715581541918200e1851c1098c2210804053e9eaf17cbc
def s0 : BT := dT 8 6 8 0x113a22841012abacd7488289ba7311552b4c98bb14a2401917f74ae8a609dea9b3314a8a30b6560e5c1768188890513154bc9d53395ac751631139430d9130a172bd7b01158a252a7dec0276ea874953828c36b25a382b0ac131941650bcb85b17189e11220809556b4b4585097674ca544aea8c25508bca9817fc73693f2be152fa5801358e6ee3e1543903a031f12605e2eaf2bdc0384677228b26afa5628c7e7f4f69e8013956d6998971fa363614377f2fc5f5be37b6f45e65c2d04d1941458c5166e98f324b0d4715aa8d4611179430b68e84482b5b33a645090a5759e6a209a154043a7c9ab4941041f88d10151c2514df7b009a3a3b44c7c9adf38d2c0ad792a45081151897edbdb35c136f4758e4a9374b59ab20164e1848d120a42bb09d112208095dd1a964c144d6766529e5b0f60cc0c3e28c0bf6f66f2745aca460287278414a60703a0387c51814ca7baa7415a73248dd109f31b6f60cb82b3fe7acf200a0ad6bed48ac56c74654489ca9859d9452796a1642a32424a18980c73086105dbe1a8e29cb5706b00134d39a092a0ed188890512952ecae62ee39fa34284b96d2c941433f27d2a384c27aa35400072d3b114a29d43018ac59314ee3b693429b59c22c284969d552514af142951c249464b7021574aa5c982c9f9b2ea1e2b4a5301638499c53815cae611ea1b3e5f6b2c6ac09a0c83901a3e2cc8be5ddec9cc5702cec8a2897612c091456894656389ca9817edf3ad58134e6871ba123e61adca48ccb4f400447e529602c2e198e426841559386123572ad1d9e034f8c51120c546260ae49b8b6ed534f84925dfae95c80ce56f8850920302f96378af001732aea20925b2330a162d4a50d161d267754f28f004d76abf368032b5e91b43080c0be4b13eb0f08a1041c734d1f0a25b896a9ca01a85095512f2a605fdbd379392b4ae6c9ea183e6195d2a10043cd8f10f2848542f2ea9d0555366800e59b5d21e527b4f49e4013952f55ce028d8d850ddad9491915b228b9162c4e56278a21689674afe
theorem ks0 : ckCmb [(1,r2,2),(1,r16,16),(3,r17,17),(1,r19,19),(1,r142,142),(-1,r195,195)] s0 (sS.get 0) = true := by decide +kernel
def s1 : BT := dT 4 4 8 0x14c82c4b0cd85b6949c006fc4f0800c580029ab059927408000a9f1fe1401f488002bb604cea3e5751e54fe85a0412d28f5d51d4208b6c696208000554d2088d3a4d9811880f2b234840c5fd7e5f77cdef7ade578050807688db6010d2300663a8e00c9f8a807ce2aa454d2bac485249ca6d00a4015f49c8eaf00100025651e91038a08e80eada4e294fceea8b6c69621c0a454d2bab6957290b3a9a99b947d34cc0003fbe0488075fd7edf77cdef7a5e578048203f4c9770135a8fc48002953822801f03028c0391a72524d54566c5319304d6bc95d5ed1b20494074a8a3caa459808e4d4a60053f3baa2e01f0682a09391ac2514ca6a409d951a46406576e9b8001724d000722478e4d4a631409d80e455202c893ae09a380e44989ba7262b36298baa6359794cadd8024c03a0580414301cb55ac404d0a3e820565272383014901c8ca900a3a8d56e
theorem ks1 : ckCmb [(1,r77,77),(1,r78,78)] s1 (sS.get 1) = true := by decide +kernel
def s2 : BT := dT 16 5 8 0x693291590582bf6256b52e5d46e26d5aa65e1950b10a609bdab26cc9a59a16a2b8f586d4623696e5596415f525505085d42b302faaf38169d833189112ed370acbc9056abcae200ba856dc19dcba398dd88484a369b2d6e29a97665a2ec5144aed18d84c0e93191690582bee5ad66352d46e56d1938ad5ea518a9411768c5bb5afeb19798585c85a3536fb23a9daf67ec18c0b03c6d18d879c85b97b172128eae9eefb6b363015fd5ed5ea352b37adb99ab80d6d834b395fd5f95f6df2deede95e40ccb4558b6895d9493999b67f90d8397b5ec098a94a17696932d2a82f6cc6cb1696a15f6266b5665ee10e02ce80a6ed3682c401a8da8003a9aaddc19dcbb8ed76b4c029db157d5197b54d50b08c5e03564db996c9657d74573578b519488cd8ca3c0d524b3898ab5b2c9948b482c15fb32b4112aea2e56cfc9c5e9fa0e206a031b462bbdaeb2f17ac22849ad78d0a069fa1da0d406266aea7de99a8bd6eb42c250e14cf6e55b2415efe2f42f30a756b5795c9517d4ea458c483176968b67d4e2eccac4e2d629564c0cb621882ff54360e5f25b1c29646a77497435281a932d2842ea163e79b0bb7ed6958cb516db6cb60819f99f403a989dc46c40b9dbc4d9594cbaaf2a2802e9d5af6b5a6632edc3566352d45d56caaa65d3c50500ea62ad36c8232ccad2c4aba7dbab3d534bd86142cd24ef16f0035eacdb0c5152da5d8aacc8cbe7ec3ac0b01c6c98583bced84ec5c8023aba8b8b213202d53a98e2260c5d9b0ed8cbeaacbd6eb24c43870b67692d9d2d2ebd1644fd52b22c9b26b20a86a1d7e06a9259cacaca249f1d62d44b18c4e03464f9377016fb1db132ea2b791d31cc750b4929be1c2d9b1ad738b382f712b33172ea2e1596c905ea5a680369397587983e3535b58fd4d23b36d30a7b854b68c89c50b22b20c870ebec8ea4cba8ac4caaa951daf52ac50c08bb464dded732f156f566186f0a96d2d76d468002cf2c7e4d2d42bb077a66a2f1488d2e76eeb47e4d2ebdabd2bcc6a562baab3afadb069673692d94b49cbacb5482d329a6d445b4b66b26
theorem ks2 : ckCmb [(-3,r14,14),(3,r67,67),(3,r130,130),(3,r144,144),(1,r145,145),(3,r147,147)] s2 (sS.get 8) = true := by decide +kernel
def s3 : BT := dT 4 6 8 0x4644dc570801b19dd2004400114c530940082c5000662b15730011c209000c09626b282442222400311b0af38010eb80100c095054049f680080ca469093b8f5a246b102400302e8a213ae759a4c036224403151d42506efebf2fbbe6f7bd6f2bc4fb085089bc9bac09cd5304c6b74dc131a116a84887c405a7640a1b198a82eece734a004404dbe0044532f12018013d600202812645154e8a11b6c008867ef1f1371eb448d51c2ad3b2050d8d07819c30233be689f700108d4304c00451f0aa88508dfd7edf77cdef7a5e5789fc112206e2865c15eb0021048a000cc9c4ea04886184d8c2844522d0afb3457b2951435098ab7ab51436348d23229528a11ea00100c0ab4c13eaa7050d003ef1f13ae12218d13680011148c62a060b9a2403ec0368d9131a194751c1400bc805802844542b7aa9c1435050aaec5088aa4826e400237800b1c5088a85c177ce13eca5450d5ea03bdb51232328c0554c28470ac093b0c5088cc66a209f400108109b640088a71826c91422290c84b0bf0c0c656
theorem ks3 : ckCmb [(-1,r205,205),(-1,r206,206)] s3 (sS.get 9) = true := by decide +kernel
def s4 : BT := dT 16 6 8 0x51950b20a6095fb1d696a60b29b9d994478be93191590682006c67dd6dcd451350ac9001dda858d9605dacd018ac594164aecec4c85f55354528c6058d366cbaca25bb6d11120a262b69b698003dab6a931f97a20c05136112a666424cab51960b10a6095fab6a931a1729da73108b96b1949c58e936ef56f1382fe559e58f0051b08703220bafeaf400789e58ef15f001e92a6a7c2c9ead8ac88423a1da0d8068f8b34335a59a04990eaa694d42981533a158f0b511202a26c205cd4b46318c30fe4ac315ac568a8d6362c67d75d4cb02edea70a585ca0afba47a27c26a3a9da92a32aaae2a8c8c8ecad7ac5243488d0cc645099018b90946da5c1cb82f6ca62444a1ab4d0cb77db5a5626d6e3f6342e53ef6b86ac0163ac314384c2b4aad1960b20a5095fb016ba44145169e621162f5fd5ed5e95e401b19ae3ada2665f58ac6e884d8a99cfe4fc8fa8f88f68f44f34abd2bc801e3f9d7bb2b98bd2b4d09eb14a234daed8d2c0ab0ed02c070f8a34325da6d0cb82f424bc48dec8caaa945e89a815111102e6a662ecc59b0195721867b5acc6c801466b66621d47df680c562c9cb3eaae82f5ace98e4a93e5f55620047bc5052a384e2877bcc02b5e954b4d654499eceaca41e5fb2511890593962ef56f12c2fe399b191525d9b54453cbd7e162443288b261950b10a5095fb08abaa20b29b91985954bda218dac54d8b1a1973913717b395029bb11a234da0d835705dec5e800e134b0bd57413e85a68f85136c76bbc982f098bc58d933b6bb3241395d4b1ea8d2131ad6a5b1d17a0e206c0347c59a994cc2e861d864828bec3c7091bdc2baad940360c54c50a28b4d0cd5c59c0bf99a76a28b27da4d7ed68030db0c171e2814d7937700d76b4b530594d9b97593cbd9cadd48d88111a192f7cc02fc432eb2c00a365b5d0dc80a424245c78a05296ab2586582517ada76a28b27dba3a2b9e02c6527163a4fbc73689916b39a353752042679695419051f4e8b88b17272c98b7b3398bd6ed46b419c1267b22b0b2517b06502c0f87c59a99af66e4016a1652aa6302c696d64b6392d6751e50f2e50582e8c598a97d8bdc
theorem ks4 : ckCmb [(3,r9,9),(1,r10,10),(3,r11,11),(3,r25,25),(3,r134,134),(-1,r201,201)] s4 (sS.get 14) = true := by decide +kernel
def s5 : BT := dT 16 4 8 0xa2b3629ab260cca4bb771966b5a00076e56dd001488002ba9019a16860d000590d110600fb1608b6b1ada61abc16449d56d6816418ae6c5b35fd5fadf6df2deedeade55e0157d687ad4acd80080000153c7230594c522e053f9dd72a01cbb1490d81ca05814191c08315aee029010901ca7e266071169f9dd54c4085725e4d9394d306764653148bd1c9a94d58a04b4a3d2ed818b6c69670402a093922c5980a4a0425751e5606064e9354d2f363faa0b924855705a1a069200082c4062802142b0082a301062bbb6016949da080016d8024403a87024101e95392f54d60532000ad72d5808e80eab2b40b265c50011ae5e5b4824c03a0406565a095010a8a490a02ea9a72258071857ed6608e66a5b338aa3b01e919690064002097560cceb426e548403d227a0e485019d96016d4e0c5c042fe2fc2fa6f86f66f42f22f00c92043c52dbe05992762412a28f474d6bc9670a024301e952d42c4ad8552
theorem ks5 : ckCmb [(-1,r72,72),(-3,r83,83)] s5 (sS.get 15) = true := by decide +kernel
def s6 : BT := dT 16 5 8 0x66462da28a26db324722559379567a4e2a26c224202056b35fb8b6b16656909092e77b12a2a32dabcac200ba652525ecdc80560c292a128558ddd2d1a693692ad8842ea15636230a9bb48afe5a4e93191a40609666be8950f32516b145136da45692d252de2597a99353c1851a47bbd6e25e2ab290f107c6a6c4a13202b7f17a54da3a96e24e0ad7d5a549974f6db6cac4014fe0541c40e162c1ba47a16980ac14a22a114599578c0a052632148ac12cc9557ebcadfc9240cbd6cc1b4c48897676c6572545eb82accbc5a755b7d6966856c72bb1a50145aeda858c06a56698f62a4b05f5e6c21c02ae014f725a2415ab15a218d53601a305ab97c5596df8da4b49495bc4e04b23c870e24d2529145cc945b450c4db7124022e593f8965aa9977f17b17a179b59b05dab6758cbd6ca4518906accebfabf5bedbe5bddbd2bc817a17954dbdb92f3b613af4aa586a2a4b2bb12b8a32d67f0640e2030b260b725a1505b57c10935d52ca920aa45a42932825992f2b570660c0783155b44cd8ca353eb1e669d035757c40174ca97a66a2f5d0dcc6a527ef96b340018553c00da4a6b704ee55158f54a446a26772b47d389d25595085d3295deb592f15acc6cab196a2d16cf934a9f80207a9a54a9918b58a189bac49094b964de12d5920aad98c644c1aab15df92f7015b951b10438532b72501415abdabd2e75294dbd26a2adf5682265d45994713b575f810b348d6932d92cafbd19a529c2a5b2b2caea9a974fd0ed063031326064ad4ba69968a5a8748651b98495452a2d50d40ca29800cd8af11f002c5acc23aba79484fc4d22cd8cc006d29395c85b97b323b225593774b3ea697518d031bc70962bd706772eb130b90b46a64b13a6398aa159200e25a7957a64a255262b16b588eae9e5d65124f8aa7830a34937b56ca632ab71a0523870a65da2d02c10297696aa65a7555efce6c2a8e46e246441133b84b2a904e7f0e406a030b05ccec4c8bec18aa50428ab0b965731a954f147e4e2d3aaac5715d0b42b3c
theorem ks6 : ckCmb [(1,r6,6),(-3,r73,73),(-1,r137,137),(-3,r138,138),(-1,r139,139),(-1,r153,153)] s6 (sS.get 22) = true := by decide +kernel
def s7 : BT := dT 16 6 8 0x37665448dc4c4dcadba00746b75801100045994974b8061116001a89055d000468d1400191304fe8c16250b13e3d5a2c6c67178abc8004bb6004030265d965458e4fe4fc8fa8f88f68f48f24f17bbe0040fb4a446cb8068016001a1247e8da74db20a805ef87c5daa162436aa5a6cb0ed0ac025ac7142236192ae0bd0349151cdfad9951c126f787c56c44887c806ceb3450e0d0711bdd36c82bbab38246e14276d0012155361778ead1439440aba00048563564c17a51221b5c00906b430bd9b670a1c1b07e25861c69b7205fc00085202122e0026c882ea8142340b0296e309101a8d32c0abd2004a02140019a602ed10b12c709d822c48542f8b6b4c50061916001ac724585ece8b12ec80100c0b34512016f6b5163824b4c2c4b420bb580088ac4e13a28f7205805f501b95ac2a3836c7e4665eeab382c737880d762c48583be1017600a1115d2b17738011ddc03610b12160c027ae40b00bd80000662715570a11cfecfccfb8f98f78f4cf2cf17ec914227f2ca7c26f30012a122f6a0012165deda891ba5056c316242b15c600e18d4863f
theorem ks7 : ckCmb [(-3,r200,200),(-1,r211,211)] s7 (sS.get 23) = true := by decide +kernel
def s8 : BT := dT 32 5 8 0x110f807665cd9c98766daf66d6c8b2c803ebed8da5ca7b2730ecd52655aaad299e5d92d82e31665b3a2f6ef61e9676f697a11688a0c5cf323e0f0c3d86eeb75f0bcb3b302d00cb7fdfca38806c45af067036af0a211676f7d7ad17c8acc64962451c5a9d16d06009a56a465c9b20a098c0986eb687bf48e85cacb2c30ec8b5c5585902996e7d7bd178bb9a83459d8f78f661d24369fa8f65bd9b9877a6c2630e11cefb6f33b5c3530e5ca4142ce921b32b72d28e4d15e7da8913d9b9c83859d5b95d65c61dbbe87c58024281bf77f0fcb3b37c9ad6beb566648ae42c44820cb7759cd6cc65d04202cef22c90c1118832d8f50d7dd1b8bca8ca0a397aabca8aa44a62e65913064612c3775c98c60a38002b3c5159f1cc5b4530ece3b63324bae5ac5c82ccb75b9e36e265d2c252ce801265859818766daf66d6c8b2cc9e1c7d8f303d96eeb7d31a4bc9dc74a3800483cb87641ac1c8078cb4b3430ecd75ea5ab9151994764661d5bbec8d85e5164451c9a2bcfb51227b324c705626c0265bbaaf6fc238177710e0b3b79712cbe6f06cc3881d561518725dd9d99c5b22b02c614cb65a42a2ea9720c806c8092b62a61d249d56d465d9c332cede24442e42582187505153cedcccbba87459d9b44d0b5a5a833236c34c3ab7332d30cb8c81859d41249ed2cacc8c3bd0e1098708efae3597d8e18987000913cadc8cbb686c59d9aebd4b5722a33264713632c0965bbaca9b2930ede3c472c01214117382762842
theorem ks8 : ckCmb [(2,r3,3),(-6,r7,7),(-6,r131,131),(2,r135,135)] s8 (sS.get 28) = true := by decide +kernel
def s9 : BT := dT 32 6 8 0x5461a11501a48c46521310084b2fca6cf34f5b2853c23c994774971ed22472d62bca8a1d2d6e22f0af56c42611aaa3cc9a2b0c8428c1aced0df9acf1b4c7e1334d5a06ca9a18c8c1b24125cec8d82f1fd8fcc7d63e31ef0f4c79dfc6fc37d1be0decef4379b1737416ed74d5a04763264bb9356639096183546de45eeae426e31912c12c3b8e30888092275be6d4abe1543154966cc34618cd0660a5221b60d0a64ed5d4b759b98b5c5acb80aae5561802550dcc5c05d759848032e475e0a1cc0a501c28a04a7850760d0bfbb45d99684b25f985bec9823e306b71078572d588cc23164b5830a0c292a03285304aa0a8492f836015ee873c33d6ba64f30f2651bbc5b597846a5eb6306e34a6c58d0e5b38b9b4e12696afe57d2be15ecaf57f0be85f02f617a7b07589a899194c424440c4b2f70f460f1d93f474965518a843406923119884a40212cb707818a1dbb45a4cb3ada552219a5f40582188b502a09821328aa6e52eeaf3eb2897469e979c2cdc9c54d306b7196b6b188b4c61328864c52058d4e684de45eeae426e31699722a98920c1b4ef2dd1ae31bc4741384d83f27c58f1e2f6974997f36894887e926b0718b018ac6461002652ee1a932e0490c55259a30d9863361982948869834295584afa30d08680d24523290948042593651a5e941172c6b75970ab58908c6af28250812f2e6c74ef97532f8950c5bc2c39614d031e081c40a10162d5aa8d50b949504a06288eb06151852550650a6095414eabfd8bc99d84c862e19a39605c1090c21c9142da1aca3409917d4ec222864a2146049d2a8a3eef365b2e2b7852c870973f99f0cf667a33ccfe27c13d89e84f2fa13e61571676d98a5c21d4da934c146ca354d8a68c5211862d0c16996aab328abb70d18a8186e5233104bec0aaf2c14acc1ada65c8aa62483134837e6b3c5231f84cd329242f5173d752b3989b65c134462d8904210994bc66adcc612d31b12d1309e5398c4444953d1892ef12f85c44e05ac99a42130881736ba0b76ba5ad023b192a59961ba15c62598e8a70994955db2e833072d8940882966b8718b018ae6461002652fa0d4c6a5b68093049536a8350c3096062a314254f542b4a2bb7150964986e6210894bf885aa696b622aa8459328dd65c2ad6242315e0a14c0e501c38a04a7850560d0a6e49a19613c4992420c913b726acc7212c31af1025843179835391a37d4bcf3a899cbf44d1f94421e60d6e52eeae7ab2897463c967c13d89eb3e19eccf4954151ef2e5b2eb37892c874978628e588f22643287244eb685b3568ab262a76188432589a30a4e95411c9e26a4aad09648a421126154966cb34598a5221b10d08619356c536251428858007bfbdbb8ce5065f25185cc1add8355cb012b2fe19444205489a09686913d1a785a258faa220f306d74871eb4991cc4c9305982716189624a34f46de21f0ae267031c50e26453221835ee1a932e0490c51910553258a2e6c733bce6cb71508a8166e6213104cf843aa596b6132a8859328d986bea9813e315e0604c0e605c38614a7860160d0a6bae5d66634ae25622324e49a19617c5992420c913ade15ad5e29a98f0035c69db403170475328a3d3ebd8dc95d82c862c5962560dc3082c4129142e60e03276b3190083a976c50da34c6c5cd1193cf1cc667d33e19eccf46799f44f827b13d09e5f425b66d064455b0a810212cbb1530a970eca4c5254ca4aa5754529c24152b4
theorem ks9 : ckCmb [(1,r18,18),(3,r32,32),(3,r33,33),(-3,r35,35),(-6,r55,55),(-3,r146,146),(-1,r160,160),(-1,r161,161),(1,r163,163),(-2,r183,183)] s9 (sS.get 29) = true := by decide +kernel
def s10 : BT := dT 32 6 8 0xd49a6cd34698914946ca34518c9b5632d95422c60df75c70995d9ac284b2e4b639938307cf1b963babd1cca15d628a5d266906075c7184cc20994b5d16e31d14e0c5e586e4d5989713931626534928d9d56d43300ee0c60fee62e06662a018cd22da1acad48a686324ca692be25f0ae257031a2cb1382ca1260df6d1765711968ab2c084ba8cb4322030954069231194858b530d4245b97ac3d336d97424b65503471ba23779a027662bf95f0af657acfe67c33d99e9935aaaefcb5178d57c4a8c464b714d89514c8860dfca6dd647c594cbab0f4f69cc19a30a4e60dd2094f54d2d15530b1a37bc71adac612d316bd650604ca834214bd32924769c723298520c6bc2c39a162038131e141cc0ac1a6d51aa19094a8c50b044b86f76e307cf094a0c45dd4966cb34698914986cc34518c96feb7e5beadf2ef777a5bcdbfadf96fab7cbbddde96f36aeeef2e5b2b24de54b59627cd40e31602d5228c5004ca6adbc46e15e5562330b1292da65c89299520d1c5de35ad5e31a98cc990c982a993452d25228a412abe25f0ae257031b38b9b938a9a60dedfcace9f88ccc000fef7cb2d9735bc496b394b7b26c12c462c9904a10994eec1aaeac18acc5a32d04884a25509648a4652062d4a9579136a4b3669a2cc48a4c3651a30c64be5368ca3f194ca220f4ca77a4d8eca5ad2647592a5b6cb22886e510634a6c994957768db2bc1ab4659620a593fc9f64f927b93d49e6fe17d0be05ec2f4179953f6c6544b8da62222606a5d4e50cb18627306e906477a9b9f3a999cc6c98c3302ae28c921064ca59de5b99565b794e44589ad84453285302c6a90bda6d265956d3292cc92dbc3439a0620b8529e181cc02c1a73a4d4c5a5b69313149535a1350488cc25519a48a4262062d4c5641622f22ce72f455269a61ec4a4a3536dc2d24970a4868e2e71b36a71934c5ba35c53a31c18373b5ec6e493b1990d5ef971a3018be5460802653dbc5b5cbc53531aa8b50c2fbaf31514a13292452dbe51eeae416e31a66514c06b8630c88293295e636056632018afcb6723f2999a383bdd736b55732b18bda2e09a23168a826084ca79d66ae94edb598b843a9ab12d130daeda4625224ca2ac51d3155259a89498698dcf34f54f30f1837dd25c76536692a3ac992e7d33e19eccf55f4af857b2bd326b625fbe3b8cd8658e6085c8190ca1c994b3b4d685b2b6d31a14c936d986250dbb12c6c4d93282ad2dded2e4cec264317c26ca2cbe309928a2e994f71178572f988ac2c174b5e141cc0a501b0e6852c0c8f193530f7697499699b4aa4b344bc93432c672662926064ca16f975190125f2aa2c013d60614d29230306c90509552985de9a6cb30b3d28d98626da3350968232548cc42520089326bd991bec9813e3163f93e307cbd7ba1d12c7e2ec544a1e994eee4a92ae0890c50b304d8b34498373b1b59c16c032f88b94697c622a5185d329facd84b9d8b5990983a9e422502a44b045ce123f22f745c8adc6b986be8a618f8d1bed82d5e5829598bc32899442c996418869549228822ebbd1549a6167b12928c4dd9e59ec9e51e306fb14b89914a88633e19eccf4679af857b2bd15e5935aaaedcb42ad8940c5c33472c4f24ca8660e4ca5719ab64c662d3598e5a6352da39498c4a994d2696ef5373e7533398d23182c22102306fe835dc5a0c766ad7b0a8c09754684297a65248dfa63a0cd786852c0c41f0e63c3029405834ed72eb6572ab18bc21571a7710a45c61d4ca6924ad22a66a491324
theorem ks10 : ckCmb [(-3,r24,24),(-3,r26,26),(3,r27,27),(-9,r41,41),(-6,r61,61),(-3,r152,152),(-3,r154,154),(3,r155,155),(-1,r169,169),(6,r189,189)] s10 (sS.get 30) = true := by decide +kernel
def t0 : BT := dT 8 5 8 0x527a44a1c1625ac972892e25ab53261921742904d6c572cccd29a168ac7a86c8c40bf6e56520a9525408428914169f53ce069d0646388955f70997c905d572bd00552a95c13b951c8dd10e12817d966e26a4e6545e2b44a8b96562b2526a41a1c1cb3591a9492e55a3938babc94454411560bb76abfb19330a17c2d026df48e4ed5cfe0ec0a077d72caca72adcaec59088eaa9bbeb5963017f4f85ed3cd4c173d6b9957015b41a51abf27d2f89e00b32a2b16a25460ceb55a972d0d0729af40915128557e925a2a0aeced945a5244fb126b2ccaf0ae019d012f696818802a354001b47505c13b95c757669804b6c57ca329aa5506111780c16edc96f2cab5d6b9af129252c668ca081a92499464f2a1a454814386ccb46255126e559f27154fc1e819017d7ae6ef5752f15585142cdd78a140a7f43a832030b15351de935155b9a1425870b636e56f20a95ff3dd79cf16325dd5caf9515a9c91463831561b4567d389cc989b16629660b8bf5fd75ad050d072925a38259026ba7742a502a4968842a954af9cd856fd5a58c947b6d6cac1027e4fa5f004ca8a188d102a6fc4b2a532b55ca840154ca3ed5693195b85591a9493aab2aa64cf082806911368fd27a4548282687b6ccb4a25512dba67a9a4db0850a368d78af002bd3368622a4afec559232967f0e60501bec1696779d6c2ec59028eaa978b909202da9c98c44831562bb6c4be5595d6e64910c38531da46ce5a4cfe9edbd279ad8aeb09775e7a19503524933654a393dfd62a88c62270192f5f25dc06fa3b44caa4b7e3a472fea15244de1c298aeab2714e0af12cc8b9447b84cb49055a953401c499750f20f8135b51f9347f36a609ec2a52f5b4825f5f48e49954b624aa529fd792a8a1022abd6eef573978bde9984370a94bf6bad45000678c7c9a524525b5e9351514d1a54df7547c9a54fe9f0bd9794f1b3c67ba96752b6834a35691b2a5a5d9732d48252a925549542a60aae
theorem kt0 : (hiE 248 t0 && allB 248 (ckTr s0 t0)) = true := by decide +kernel
def t1 : BT := dT 4 5 8 0xe739a9808c93715c201a30ba4020001f98a61500416500178acab98021842400b1148ef3bcd532848f8892005a362bce00feb803c5889054053ed003cbe4690a771eb4933882400b15c97279e739aa00d8923c5aa3a854357e9f57c9e979c6c2288271deb04e6a984ccee9b84cc906a891ff102d3b20a34604e2bb9de6a602204dbe01026979203004f5801e4a43914aa74a216d80405fef1f26e3d692668e2ad3b20a346271300b2173739cd4fdc00f8d430980208f8aa88a217d9e578778248f39344b857ac01f0494005e4e4ea091f8626c62881314ca1f3bcd53d94a9466132adead4a34631a464a54a510ea003c589f4c27d54e146403ef1f275c48fc69368004098b84e171f3bcd5007d80da3649992f8ea385005e4058051027287aa9c28cc145576510279213720042f002c728813954ade739a9fb29528cdea077b6a4982f8c0aa98a21856053b0ca20605fa213e8007c089b640204d8c26c9288130b88a2d85be5da
theorem kt1 : (hiE 248 t1 && allB 248 (ckTr s1 t1)) = true := by decide +kernel
def t2 : BT := dT 16 5 8 0xb86a262231eeb5aec885a8ba79895557d32b16314d1203564ba5ba2a6176f5a6d6634a96d36cb60cb856d0588c485a856606756675f5895158c6275da59198585d7bae3018acb50ad7deb0176dda84a4b4e16d2dae4b6385e85104d1960b5da31b0981bc3513510935ad4b62c5d459d9955457b54b09aa18bd768c578f36a9faf785a5ca58053b1d6ef1f17a1d40c4068f96d18d87bc87b80b84b3b22949eafb2b2a3479fd5f19ed5e406acb5ad9994ba3d1b8d8b395f99f55f19e2fa16c131960a559373098363970da397d54b516118bd769b6974312176b6998992ea15f75af35442ea10a030ec6a6ad3283044788d88173a9aadbef580ba8ec76c4d1a9dbeb8d960bb5ea54c50c097b564db65b3570bdbd8e88e5751748acdac80d93618b3898ab5b2e1888a8847ba0a972616a3674caa9eb587183581c3e5b462dbd37a9d2d94c6059aa78a0abd81207603c3e5b458546eace85d396498dd886367b6cb072e173f8bd93c8bc00d18f6b96a62b2ed89466a26275da6ce94593d685a855195095d93032d95624c0170da397b96d70b58029cd24d0a4b1dda588c485a858dd9732771d3f6345d44b6cb2a83167e67d57c8d4ac2a751b50007769d6254a5eea2c045652756dc75b54d17b6b4e18b1751b4eaab252faf1a1573a98ab4daf0d44c44544140bcdd2d4b26149ee6e5d61e5f4a4c0934939c59c17b2b6618f586e369b59b1aac17a0d41d4063e4b26160fb339977006772296a2c26c0c8a5da268cd6244ebb462dbebad560bd396848dd84a3696b6526335abfabde3d2bc80d58d9cc531fbc33364d862ce6e56d12cf02d3918b113065ed596e4cdcadbb6a6a7c5a8dde574d72059cd6e442c251b4645b6f16f003733575442d46c8985859694b0d2a6d26eeb4f34780a776b5fada016575ea8db0c46d19138a15c75a6c7c5a8dc4daab9405a8684d54a5ebb464b7b37a9cafa56cda9eb0c46d2576545008ae6d1e50f5d42bb07756742f548cd007766d5d50f5ebfabe33db3cabc0105c37ab7381a371b16735b9498c97d911751655329a6d5c596b06b58
theorem kt2 : (hiE 248 t2 && allB 248 (ckTr s2 t2)) = true := by decide +kernel
def t3 : BT := dT 4 4 8 0x14e536605320b12c33616da527001bf13c200316000a6ac16649d020002a7c7fd3b4da42803e91000576c099d47caea3ca9fd0b40825a51ebaa3a84116d8d2c410000aa9a412ad394da011880f2b234840c5fa7d5f27a5e414201d29bed804348c0198ea380327e2a01f38aa91534aeb121494ed36605200afa4e475780080012b28f4881c504740756d2714a7e77545b634b10e0522a695d5b4ab9475614e53673728fa69980007f7c09100ebecf2bc024101edd83b809ad47e240014a9c11400f81814601c8d3929a769b48acd8a632609ad792babda36409280e951479548b3011c9a94c00a7e77545c03e0d05412723584a2ada769b402765469190195dba6e0005c934001c891e3935298c5027603915480b224eb8268e03912626e9ca6ce2b36298baa6359794cadd8024c03a0580414301cb55ac404d0a3e820565272383014901c8ca900a8aa2565
theorem kt3 : (hiE 248 t3 && allB 248 (ckTr s3 t3)) = true := by decide +kernel
def t4 : BT := dT 16 6 8 0x166562c9251eccc8ec4a5ca6f28cf64e1744c84584140979b19f8b5ad598bc85848a8e5d8ca828c5ed5caca0058a0b256ef62e401ac0852952941735eeb68d4d17a4ada8415252a51b5182e3db49afe968ba4d647482c117343292855acc8c5224a3da4d694b4594f8865ea98bd4f83058e933778dc65e176561e60f4251b12a112017afecf6af4cf2bcd8ce64d716702fafad224c549f6d96c8c400d3f60441d40d19a99ee95e81a601ac04a31528a1735d7840a0349ac86911822e6a5b328c898fc4917ad883662c4454cf6c4aeca85b5c3564bc28a0b1bead24d05f63b5dad2802adae5a8d8c02d48cd11ed15166a67326c25c06ae00537732d32097d62344b1a26c00d8cfabcbeaac5edfada52d16536f53852c4321d0e16384c2b4ac59958924947c4c80c5c5c9ef10cb54c4d7f67c57b67a5796788e9c7ddda36763135b09163160d2e697d278019fd9ed5e95e59e1da1198d2de75b05d7ad5243545459a7632baa317cfd83607501466662db9969540bd5f41058e5d56cac902f489486936822e6a662f0c51a81902495062d6d53323242517ad798a7405abafa8015272cef49a85574b738d45945df6d6280016144f000f140a5b833b8b8ae3d12951a4667b94a3ea70bb49591082a4e58dde3599785d66b6563124db44b3f268bc7e57d003e502c0b959958b18a58944977b13210971729bc2dab9205eb6231a4441a5cd4cd7c87b806b76a3220c382cd76e6505412f3f93e0bd8bd13cba41391ad7a66a17beb43131525d9951d4ecbdaf81050e137492db2c96b7ab342530a8a34d96d753513a7f43941ac0a3353219e5e0d16248b8764316379859555291daa5a8594130006c68de2be00362d99474a93e5253f5344766d66000f140a6b92b715d998ed894b94ddd6cfa689d46b4046f47059a993704ee2ac442ec2c84a325a9d11ca3d423240078a052969d8b6b51d2a4f97494593d1ea7c182c749fed1b2cc62f5bad0091e1c166b769b41b040697296a989272c98d7cf360b8e6375236204667b85b2aa40bb3f61d80c40519a99a766642d6c08aa9430a1735e5b5ce3517a79a3e4e1450572e8c5976970cbfc
theorem kt4 : (hiE 248 t4 && allB 248 (ckTr s4 t4)) = true := by decide +kernel
def t5 : BT := dT 16 5 8 0x174c7217bb2ca966e8997b94b7403a6bbac02200209959756010894005f1217ba0023a34b003049252f4cf218a30a2142cbbc756946ccf1797e4007ddb0088c11f766549359f55e99e63bbe0114194a8daa02802800b904b42fd7a6390c00def0f95aa24798ea929b5cee852015f639644d4c35c26d01492e76df8d9ae7492f7c3e5db12c8df202ced9a59b33371ad7a6390c5d5670b37428bb68020513627c7ab4b35a20be8003c9cbf2615694b236b80405e862acdd9c59b321d1145b0c7ee98e42f7c0023206125401148856a82c8e812055ee31644d4cb960bf4803f01160062604e8891f638bb04a205055296f4cf218010c94005e3962c5b3a48fbb201118295452c06dead4a3645a6247d0856d600894118912757a6790c00fa816e46b173a671fb19adbab3849abc40aeca204e6c840ad80591289593b9c02377016114409cac47dd31c85c06f60000c6272f5716467e17d27c179278eb64964561134f8bf3003e124da801026ef5b52cd6942ec328814144af31e6105d5
theorem kt5 : (hiE 248 t5 && allB 248 (ckTr s5 t5)) = true := by decide +kernel
def t6 : BT := dT 16 5 8 0xb922322171d8e34b4c252f3a6551e5a9359119028201a305d65cd514bd4232401db51b1a582b6b1404565275453ceccc8b554551a508c176766e5d2515eed9446242d42b53653001cab6a447eac4080a89908aec97912a35e488ca854956d488d154b69e625175f192724c2377adea70ade519e18f014d84b8122157f27b17a279019b02f2f11f002f4b534f894d5b5595088743941900c7c964c15a49a149a3aa8a52d40982ecf4291e2f11602899082ac1517ebcaecbc933588d168d2365da5d71d4960adbd3812c5532a5d2bd14f8ba389d892c29eaeaa848d0e575e914b0d46c9817b5089008ba3536d0e0cb855b613162210dbdab177cb5a9597ad8fc8d164b7bcae0ab00c76c32cd2529147b922322131d8035d910b4fb4e625165afe4f82f64f42f24f004b79dc76d53356b118db44a6cbb3cfaaf0bcfe4f62f42f24f004064665d9732695d34a7a4531b3b5cb1b2c1787281203c3e5b260ed1684b855094bcb37644aa294b44c40a22a20ab05d562e0c9d7cae49432f7b4acd6c80533593330ec577ca022b293ab5eaba135ad3a2395d3cbe2acc0115bc1055cea6272f7cc05d7ad52535654b676759583d5bb2d1112149d4fbd6f52c56f1d332325d459b5154f577e27d58e2428d5cbc911910b50a109f2c26aea21297913092aada258dd6226cbb25e9c99b96ce6a01372238d95a05835c273fb3e2bdabd33c8105b595eaae85de81a6c7c5a8b1caee4c2ac245e51b48bb63b3490bb2b6a48f446a369ad696474ac1d40c8063e4b05d642d4c6ef24cb0ec7166ee11d52ca02d811511408a5ed592e24e0ade629da2929ad22bf2b4021b21858e25a6f79177015d8d2d3094bb365d24f5b39adc48c882364c1bde602af12cb8cb00a6cb2ba5b90242c24a9b4a4eaaf7aca768a4a6b7574473c0c649c9308fe3cdaa64be72d189b89046ca5a1502418ae9c5d45954caabcf64e6556e546341670b67645849295c1b40903c3e5315ddec5c806a0653551182ecb6b92c8e57d9d1e10f55329ac57257aadab55
theorem kt6 : (hiE 248 t6 && allB 248 (ckTr s6 t6)) = true := by decide +kernel
def t7 : BT := dT 16 4 8 0x129b245a2b9b16ce4c132b2ed9b5f35a8f0039b94b74006910005aa404d0a3e0d00055010f14f122f8300862c18b6c69656d5e0ac8b42b6938a205159b14d5f49e85e415f49cead48cd800c00000b1faa15f8a6c917034fceeaa540418452c3606f40902824701ec566ee0240c2406a7ea66069053f9dd73101d724c9b9396d2e6361453648bc73352d9c5032d2d0496d8116d635b50402a82d04ab9b3012501d95d6816c0c093b26ada606e8054d714a6c916b824eb4052400116c4045003f42900828c03982e5b00ad2b428200056d8029101087032081048a29a8a78917034c8002dae4ab014740856527144de2800c6b2f29a414980860404aca3d2a1215228a7891702baae72a5806986bf2b3051c9a94d6715e3b02099a748024001e96d5826751f9b97908082652434a6c916027650056a7045c03ebf33eabe33cabc024901f56037c0accb42c4832a2d04d35abcb66140643020952d48b92d556b
theorem kt7 : (hiE 248 t7 && allB 248 (ckTr s7 t7)) = true := by decide +kernel
def t8 : BT := dT 32 5 8 0x5c38c1d9bb987259dbdb26cc5b5acb000fa76db69974f09cb3b7aabca8aa44a6325c72d8bb05976ce8bd97b67a61d9b44d0b5a5a83327871f63cc0f65bbacafb2f30ede04402e1fc6f587f5bd34e5751299c83601b130ad08c3b37c9ad6beb566792c1230e2d5f44682c05e94522e498e0ac4d804cb75b43cf4b7432eb2161676e2c91502d614c373e9bd6bc649ab1a30ee3e5ded8f51f0ef647a968ac285314df76f0dcb3b94d9314708efbe379796b9a94724a58a187490d9d6e169872f4499f14569ec49cb1c30eaddd742e2cecbeb3e30012140df97f67e61dbdf5eb45f22b31722490822b1061bbadf34662e50590187724472188b04176c7a869dd6dc675185061c9aa4cab555a533264713632c0965bbaf3183061c00159e28acf8ef16229676f8e319772e49682eb1661baddf8c712e52d92987400937610c0b3b7b64d98b6b5962e7991f07861ec37759d36d2673b83a61c00241e57690d0b3b7ae4d48aeb5462e8e1196756e765b619d16111872f4499f14569ec5c9b20a098c0986eeabd9e16e064b8b3830eccbb4b3326f1b28e2065565451cbbb8765e458e2b0b6052ed9690a8ba6eb9582a59d24bea8d45cb3b3330ecc4b4432e1202167505157e71ccb97567461dbda5e845a2283171b034b3ab7799130b91961861d41249ed7650c8b3b9439094708e75db59996398947000917e51c8b96d66c61dbd726a4575aa31732c8983230961bbadd4c292cecc7b4730012141173827167e5
theorem kt8 : (hiE 248 t8 && allB 248 (ckTr s8 t8)) = true := by decide +kernel
def t9 : BT := dT 32 7 8 0xcb72d19a8466e123110a6e72873c33d194c9e61e2529fa458f9a4a8e31057254303e2f7885c24d5cc456162a92e990c5464c142c36bed35f86cf6d09f98cc92da1aca340990b8dc92257f65b6066fc47b1bd11e31f96f6c7a5bc199b2f40aec94d3414ed84c49ae4359393160b0d890be42ee9c8adc2fa4450440ec8e088940898a777c3a92f99505ed48a6c234118d34698114946cc8d856149281cb72d19a84d4029219b848c44222030940dd72eb12025712b300090a3e616012bb33150185c4b6f0b0e105100e852c088f040e646c316da16cd5a2ac8c6cc15f530a7c2c36bc46e124b4c416160b125b01940452ea0d28230262995a4b6706300666e9b3cd3d17429e11e2529dbc2b5abc53518b6c10dd1a236181c0f1ce166e4e2a68c4fe17e13e85e73f95f8cfa5793235db10d10e32313112c3092ef73d0a0f0f04b08d0a5596e5a33500cdc2462204d907806181fbda5d21d9cda252599926681704d11140482108252995b7945ba4cf994abac4f24d9c5cda70934586d78c55b3194b45e26210d26590181b0ec442f90bba722b70bdd31644a6548171bdf78ae8371b794e8c70498fdcf8607879bb45a43bfada55259f92deb1b18501ab0518a004852db81a4ae18905ad48a68236118d366981149468c8d855961266cb73509a8066e22111026f2832f928c2e3036bd62c29aca842faf1025843178c0d876dbe2d4af95505abc1438a143034f0a0e505300991af541a824a62a314305096d80ca82297546941181314cac2c1bd85c9762b20b58618e201641150cc1c4c52ad03654d0c6431a71910832e88b1862726289237bc3963b89bcc96b3824bf89f42f827a0bc89e2bf99f4af867a2bc99e1313d9cc5ae14ec6611714749754866043621ab3659a0949860c8d8641ca3012c614b596e33719db05abac08ac586d74c5912995205ef48d7e1b3d4827e63324291257d4bcf3a899c5ef6c582188d6ca8260824296e30d6d8cc5a2dac4544327ba7098948898a64912ef88bc33895c062930c85133080c0def40aec94b3414ed84a497966ba2dc69613a11c12148acdb62d01e0d6caa0b4123bd73630a03570a3140090a59d01a60d2c68313189497551aa066176012a0941314caf2c85378b72d19a84d4029239b848c44222030941671175432d1884aa6162529deb1614d654217b7858508388074396044782053236159b2430c409c890a4981898a7ae4359393160b6af28250812f171b8ec372f5173d752b38c6d10c7d44c1e2c36bca2dd24f4ca55d60f1267f33e95f0af46799fc4fa17c0bd09e4f90a6feef1658eeade54b59d11ec32c7104724428620e2629dda2eccb425917b4e3313065d8863044e4c5324ca4959950b2dcb466a13500a4866e1231108880c25036a453629a14c45251b28d1460c4d7c50e26453220c0003fcf78ee17b28d2f4a08b8b0dad80d5d583158c6618844c0564430444325299263eee88a3e512878b8def49b1e690a38bde4842c213a2cd1234925299277c4de13885c05f629b128a144161b6dc0d2570c482d0c942acc8a28606e3b0f61dece136a8a5a308554a2c4a53b981be930c7c2f6f0d02107082e8734288f0202646c2b2d716b0f1aab955968c4bb2430c40bc8b0a4981898a7778b6b2f08d45f300d5c19d88012e30e9294c932957d83c93b19905e8b144901b218a1650926295e63600e76660a02c74935b0836c684d86070495f9ee6153f89f82fa17913c67f33f15f4af26783f42ddb0e80e225b3282c2092eecb4c5a5cec44c2252429158588a6ca1c4a8938a
theorem kt9 : (hiE 248 t9 && allB 248 (ckTr s9 t9)) = true := by decide +kernel
def t10 : BT := dT 32 7 8 0xbbd954966d67a12930da6dd514b55590b0c0e2f58b0975d5ae484c2e25c1cb9c0c100f77945bacd1acb25d5a892d932c82c3b238a265102629dba35c53a31c0c665cae4b59696239296131509529b7d58d4196079061820bcc6c0acc64018bd235a16cb148c68532262a12bbc4de19c4ce03162cd1342cc123038bb46d964455a32cac2096d19a842405128d01648a4662134371925308fef7b2a92cd9a68d3173d094986ca34518828ed9b42b6650161c5e815dd6891d8c67f2be99f0af35fccfa57c33c991b0addbe1d466365f8aa2d189762971322951060712e52eeae3e652aeb03c93539432c6189c60704a13196a965a5528b0b8e7718ab731c8b46357b0a0a097505843179314c94ba62c8aa724818b786872c2880650253c3039414d0ddaa8b50b84c5452860212d9be5b860807b26843e4e9bbd9549a6967a12928d26e3f2df18f6b78c7e5be31ed6f0666e8f79b2d7596f325b0b08ef5258c680c54123180098a857ee22f0b32b3115856944b1d336454cc902c38dbc5b5cbc53518bc908c942a33258a6249395496267bc4de19c4ce031738d9b538c9a3038d7e1b3c7f1331800083bbc396bb9cdf14b61c92e6c9704d116b2541304131536c16af2c14ac63519a802426128d09a48c46620343715e5a08deef655269859e84a4a309b9ca5d10c7db2954621e4c54dd25c75d2e692a3b094975b308841b74528d31b1314caedb45d9660e5a2acad0496fe27e0be89e82f227893fc5fa4fb17a93cc5e13941ac4344c8dc6312258692da730668c2938c0e0933317d4bcf5d4ace3172450cb0ac8a2a4c81898a77de6b90d663798e62584dac04292943180d0e897dda5d25d966d2a930c8975e161cb0220594298f0a0e50134375f49698d4b8d2526312936a12d0048ca251a32c91884a40686e32ccf16f17dcb0abbd59e8cc770d495c3120b0e3671737271534635d16e31d14e060703cc7d8bc9762b20b66f9b185016be64690013152ef1ad6af18d462d51aa165f95e52a3141314c94267bc85dd9ca4dc31664314b06c8628cc42898a7b98b81998a80311bf359cfcc662c381e76b975b2b955863368d82588b5a320942098a97d65ae0cee3594ba23a4d1b13512cdb2d8262622262a9645449cef7b2a92cd9a68d3173d094986ca3451882d9e59ec9e51e181c5e9363ae9ab4991d84c4b9fccfc57d2bd19e6bf95f8cfa67a2bc9fa18e1cf7b770cb8668e588648150cc1c4c53bed2da1acb1b4a686322695b2cc4c1b96268d11b13154b22717d83c95da2c8319c25ca34bdb09528c2e4c54bc46e164bd62330ac5c963786072829807439614d0213c32371937b4da4bb4ada65261a12cb24b0cc19b99124941898ab1df36a2e02be65460011c6c0a29650260303a254a7961171eef655259b34d1a6167a12930d9468a3103a8cb426a01496232909882424646cb982bea9923e18c1fb9f0c100c39bb2d1347dae8944c1e4c54db81a4cb912418c16509d16589181c0f2382f8318033388d94597b62325145c98a92eb2e132766b2a12c7492226028c89a0868704a4bc8ddd3919b85e5985be930a7c2e39bb06abab062b18cc33099843499a416864a532508c91fdcf34f54f30f0c0e2e29b12a29910633f99f4af857933c57f2be99f0cf25783f4318fb6c3a196e2a031b0cb1cc13b93321943898a71e32d6d8ca5a2d78e6a62d2e239898a4a4c5425499df52f3d752b38c5911415119010c0e25d05bb9a0a762fabd654504caa2c218bc98a64ae7a5ba065bc2c29a0440f28729e1414c02686ebae6d6aae65618cc28d71676d0825c51d262a12a4d896496a4b093e5
theorem kt10 : (hiE 248 t10 && allB 248 (ckTr s10 t10)) = true := by decide +kernel
def oW2 : BT := dT 8 5 8 0x109e1142080abd7488519b4e622a99317a28c480c54af49e8029b53001bb06ae1788921260e90158da200ddc8984ad0115946cf6a1b2401bdac9654154263282d45e9e793a613a2244101575ad2c93373a652a848bca3479e39b4aa5ecb006ec7376050e80f00c7c95ea294bcb77014ed452cdcbe9595bf97b2f402547b5a66531b1b14660b413865052cc4e0f487a4baa954006eda5a004678c95367b759e60242c80a9b969282b23440a1a3c40d1d1da86ac6960a8a9142a6cf2dbbb204ea9ca86ad99b20001199cd589e1122080aab4b4c24d59d594bc3e835030f94bd47bd5bcbd2918146f0341d01c7c95c6a79f54e8559c8dca377065c2abfd7aaf202749b5eea016322728dd5149eb60b2150c909558aa2652e4c887f5c1ac00dda6b4294444851a3bbb339973f468a1aab69656004667a8cd0006ed3988ac052b2cd1ddc76d26708b14352aa4a54011190d2c08ad2d4c2cd59b2e954a6302cd9e5c538294ac7a51ab1a582a8340e4070f96c5492bbb2732b4ed14935708e001465272cd9f5beb580a729b966eadaa45cf4010323ba0487e2684140168dcf0298a2258e1f6724dcb54d3e24cdba3720521424b1c3f41de27c00aba88499b22b0978a50d2c70fa9e31e01bafcda010da1854d9e99cf1a228416d347c519b5565014245e51a3cbbd6f26958f4a3555d2a2d0f10f54d9f206eaba1354e9a00dd9b2e953da7a4f202647a366c499d5b52270b91658e1e994f841880a7ec
theorem kw1 : ckCmb [(1,r31,31)] r31 [(31,1)] = true := by decide +kernel
theorem kw2 : ckCmb [(1,r2,2),(1,r16,16),(-3,r17,17),(-1,r19,19)] oW2 [(2,1),(16,1),(17,-3),(19,-1)] = true := by decide +kernel
def opl : List BT := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
def opTl : List BT := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
def gens : List ℕ := [0, 1, 8, 9, 14, 15, 22, 23, 28, 29, 30]
def w1 : SV := [(31,1)]
def w2 : SV := [(2,1),(16,1),(17,-3),(19,-1)]
def w2p : SV := [(9,6),(10,2),(11,-6),(25,-6)]
section
/-- the operators of the generators of E8 on the basis `G` -/
def OpHyp {𝔤 : Type} [LieRing 𝔤] (G : ℕ → 𝔤) : Prop :=
  (∀ a, 248 ≤ a → G a = 0) ∧
  (∀ i < 8, IsOp G (opOf [r0, r1, r2, r3, r4, r5, r6, r7] i).get (G i)) ∧
  ∀ i < 8, IsOp G (opOf [r128, r129, r130, r131, r132, r133, r134, r135] i).get (G (128 + i))
variable {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} (H : OpHyp G)
include H
theorem q9 : IsOp G r9.get (G 9) := row_of H.1 k9 (H.2.1 1 (by decide)) (H.2.1 2 (by decide))
theorem q10 : IsOp G r10.get (G 10) := row_of H.1 k10 (H.2.1 2 (by decide)) (H.2.1 3 (by decide))
theorem q11 : IsOp G r11.get (G 11) := row_of H.1 k11 (H.2.1 2 (by decide)) (H.2.1 7 (by decide))
theorem q12 : IsOp G r12.get (G 12) := row_of H.1 k12 (H.2.1 3 (by decide)) (H.2.1 4 (by decide))
theorem q13 : IsOp G r13.get (G 13) := row_of H.1 k13 (H.2.1 4 (by decide)) (H.2.1 5 (by decide))
theorem q14 : IsOp G r14.get (G 14) := row_of H.1 k14 (H.2.1 5 (by decide)) (H.2.1 6 (by decide))
theorem q137 : IsOp G r137.get (G 137) := row_of H.1 k137 (H.2.2 1 (by decide)) (H.2.2 2 (by decide))
theorem q138 : IsOp G r138.get (G 138) := row_of H.1 k138 (H.2.2 2 (by decide)) (H.2.2 3 (by decide))
theorem q139 : IsOp G r139.get (G 139) := row_of H.1 k139 (H.2.2 2 (by decide)) (H.2.2 7 (by decide))
theorem q140 : IsOp G r140.get (G 140) := row_of H.1 k140 (H.2.2 3 (by decide)) (H.2.2 4 (by decide))
theorem q141 : IsOp G r141.get (G 141) := row_of H.1 k141 (H.2.2 4 (by decide)) (H.2.2 5 (by decide))
theorem q142 : IsOp G r142.get (G 142) := row_of H.1 k142 (H.2.2 5 (by decide)) (H.2.2 6 (by decide))
theorem q16 : IsOp G r16.get (G 16) := row_of H.1 k16 (H.2.1 1 (by decide)) (q10 H)
theorem q17 : IsOp G r17.get (G 17) := row_of H.1 k17 (H.2.1 1 (by decide)) (q11 H)
theorem q18 : IsOp G r18.get (G 18) := row_of H.1 k18 (H.2.1 2 (by decide)) (q12 H)
theorem q19 : IsOp G r19.get (G 19) := row_of H.1 k19 (H.2.1 3 (by decide)) (q11 H)
theorem q20 : IsOp G r20.get (G 20) := row_of H.1 k20 (H.2.1 3 (by decide)) (q13 H)
theorem q144 : IsOp G r144.get (G 144) := row_of H.1 k144 (H.2.2 1 (by decide)) (q138 H)
theorem q145 : IsOp G r145.get (G 145) := row_of H.1 k145 (H.2.2 1 (by decide)) (q139 H)
theorem q146 : IsOp G r146.get (G 146) := row_of H.1 k146 (H.2.2 2 (by decide)) (q140 H)
theorem q147 : IsOp G r147.get (G 147) := row_of H.1 k147 (H.2.2 3 (by decide)) (q139 H)
theorem q148 : IsOp G r148.get (G 148) := row_of H.1 k148 (H.2.2 3 (by decide)) (q141 H)
theorem q24 : IsOp G r24.get (G 24) := row_of H.1 k24 (H.2.1 1 (by decide)) (q18 H)
theorem q25 : IsOp G r25.get (G 25) := row_of H.1 k25 (H.2.1 1 (by decide)) (q19 H)
theorem q26 : IsOp G r26.get (G 26) := row_of H.1 k26 (H.2.1 2 (by decide)) (q20 H)
theorem q27 : IsOp G r27.get (G 27) := row_of H.1 k27 (H.2.1 4 (by decide)) (q19 H)
theorem q152 : IsOp G r152.get (G 152) := row_of H.1 k152 (H.2.2 1 (by decide)) (q146 H)
theorem q153 : IsOp G r153.get (G 153) := row_of H.1 k153 (H.2.2 1 (by decide)) (q147 H)
theorem q154 : IsOp G r154.get (G 154) := row_of H.1 k154 (H.2.2 2 (by decide)) (q148 H)
theorem q155 : IsOp G r155.get (G 155) := row_of H.1 k155 (H.2.2 4 (by decide)) (q147 H)
theorem q31 : IsOp G r31.get (G 31) := row_of H.1 k31 (H.2.1 2 (by decide)) (q25 H)
theorem q32 : IsOp G r32.get (G 32) := row_of H.1 k32 (H.2.1 1 (by decide)) (q26 H)
theorem q33 : IsOp G r33.get (G 33) := row_of H.1 k33 (H.2.1 1 (by decide)) (q27 H)
theorem q35 : IsOp G r35.get (G 35) := row_of H.1 k35 (H.2.1 5 (by decide)) (q27 H)
theorem q160 : IsOp G r160.get (G 160) := row_of H.1 k160 (H.2.2 1 (by decide)) (q154 H)
theorem q161 : IsOp G r161.get (G 161) := row_of H.1 k161 (H.2.2 1 (by decide)) (q155 H)
theorem q163 : IsOp G r163.get (G 163) := row_of H.1 k163 (H.2.2 5 (by decide)) (q155 H)
theorem q41 : IsOp G r41.get (G 41) := row_of H.1 k41 (H.2.1 1 (by decide)) (q35 H)
theorem q42 : IsOp G r42.get (G 42) := row_of H.1 k42 (H.2.1 6 (by decide)) (q35 H)
theorem q169 : IsOp G r169.get (G 169) := row_of H.1 k169 (H.2.2 1 (by decide)) (q163 H)
theorem q170 : IsOp G r170.get (G 170) := row_of H.1 k170 (H.2.2 6 (by decide)) (q163 H)
theorem q49 : IsOp G r49.get (G 49) := row_of H.1 k49 (H.2.1 1 (by decide)) (q42 H)
theorem q177 : IsOp G r177.get (G 177) := row_of H.1 k177 (H.2.2 1 (by decide)) (q170 H)
theorem q55 : IsOp G r55.get (G 55) := row_of H.1 k55 (H.2.1 2 (by decide)) (q49 H)
theorem q183 : IsOp G r183.get (G 183) := row_of H.1 k183 (H.2.2 2 (by decide)) (q177 H)
theorem q61 : IsOp G r61.get (G 61) := row_of H.1 k61 (H.2.1 3 (by decide)) (q55 H)
theorem q189 : IsOp G r189.get (G 189) := row_of H.1 k189 (H.2.2 3 (by decide)) (q183 H)
theorem q67 : IsOp G r67.get (G 67) := row_of H.1 k67 (H.2.1 4 (by decide)) (q61 H)
theorem q195 : IsOp G r195.get (G 195) := row_of H.1 k195 (H.2.2 4 (by decide)) (q189 H)
theorem q72 : IsOp G r72.get (G 72) := row_of H.1 k72 (H.2.1 0 (by decide)) (q67 H)
theorem q73 : IsOp G r73.get (G 73) := row_of H.1 k73 (H.2.1 5 (by decide)) (q67 H)
theorem q200 : IsOp G r200.get (G 200) := row_of H.1 k200 (H.2.2 0 (by decide)) (q195 H)
theorem q201 : IsOp G r201.get (G 201) := row_of H.1 k201 (H.2.2 5 (by decide)) (q195 H)
theorem q77 : IsOp G r77.get (G 77) := row_of H.1 k77 (H.2.1 1 (by decide)) (q72 H)
theorem q78 : IsOp G r78.get (G 78) := row_of H.1 k78 (H.2.1 0 (by decide)) (q73 H)
theorem q205 : IsOp G r205.get (G 205) := row_of H.1 k205 (H.2.2 1 (by decide)) (q200 H)
theorem q206 : IsOp G r206.get (G 206) := row_of H.1 k206 (H.2.2 0 (by decide)) (q201 H)
theorem q83 : IsOp G r83.get (G 83) := row_of H.1 k83 (H.2.1 1 (by decide)) (q78 H)
theorem q211 : IsOp G r211.get (G 211) := row_of H.1 k211 (H.2.2 1 (by decide)) (q206 H)
theorem qs0 : IsOp G s0.get (ev G (sS.get 0)) := cmb_of H.1 ks0 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (H.2.1 2 (by decide))
  · exact (q16 H)
  · exact (q17 H)
  · exact (q19 H)
  · exact (q142 H)
  · exact (q195 H)
  )
theorem qs1 : IsOp G s1.get (ev G (sS.get 1)) := cmb_of H.1 ks1 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact (q77 H)
  · exact (q78 H)
  )
theorem qs2 : IsOp G s2.get (ev G (sS.get 8)) := cmb_of H.1 ks2 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (q14 H)
  · exact (q67 H)
  · exact (H.2.2 2 (by decide))
  · exact (q144 H)
  · exact (q145 H)
  · exact (q147 H)
  )
theorem qs3 : IsOp G s3.get (ev G (sS.get 9)) := cmb_of H.1 ks3 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact (q205 H)
  · exact (q206 H)
  )
theorem qs4 : IsOp G s4.get (ev G (sS.get 14)) := cmb_of H.1 ks4 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (q9 H)
  · exact (q10 H)
  · exact (q11 H)
  · exact (q25 H)
  · exact (H.2.2 6 (by decide))
  · exact (q201 H)
  )
theorem qs5 : IsOp G s5.get (ev G (sS.get 15)) := cmb_of H.1 ks5 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact (q72 H)
  · exact (q83 H)
  )
theorem qs6 : IsOp G s6.get (ev G (sS.get 22)) := cmb_of H.1 ks6 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (H.2.1 6 (by decide))
  · exact (q73 H)
  · exact (q137 H)
  · exact (q138 H)
  · exact (q139 H)
  · exact (q153 H)
  )
theorem qs7 : IsOp G s7.get (ev G (sS.get 23)) := cmb_of H.1 ks7 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact (q200 H)
  · exact (q211 H)
  )
theorem qs8 : IsOp G s8.get (ev G (sS.get 28)) := cmb_of H.1 ks8 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact (H.2.1 3 (by decide))
  · exact (H.2.1 7 (by decide))
  · exact (H.2.2 3 (by decide))
  · exact (H.2.2 7 (by decide))
  )
theorem qs9 : IsOp G s9.get (ev G (sS.get 29)) := cmb_of H.1 ks9 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (q18 H)
  · exact (q32 H)
  · exact (q33 H)
  · exact (q35 H)
  · exact (q55 H)
  · exact (q146 H)
  · exact (q160 H)
  · exact (q161 H)
  · exact (q163 H)
  · exact (q183 H)
  )
theorem qs10 : IsOp G s10.get (ev G (sS.get 30)) := cmb_of H.1 ks10 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (q24 H)
  · exact (q26 H)
  · exact (q27 H)
  · exact (q41 H)
  · exact (q61 H)
  · exact (q152 H)
  · exact (q154 H)
  · exact (q155 H)
  · exact (q169 H)
  · exact (q189 H)
  )
theorem hopW1 : IsOp G r31.get (ev G w1) := cmb_of H.1 kw1 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact (q31 H)
  )
theorem hopW2 : IsOp G oW2.get (ev G w2) := cmb_of H.1 kw2 (by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact (H.2.1 2 (by decide))
  · exact (q16 H)
  · exact (q17 H)
  · exact (q19 H)
  )
theorem hops : OpsOK G sS opl gens :=
  .cons (qs0 H) <| .cons (qs1 H) <| .cons (qs2 H) <| .cons (qs3 H) <| .cons (qs4 H) <| .cons (qs5 H) <| .cons (qs6 H) <| .cons (qs7 H) <| .cons (qs8 H) <| .cons (qs9 H) <| .cons (qs10 H) <| OpsOK.nil sS
end
theorem split_tr {M N : BT} (h : (hiE 248 N && allB 248 (ckTr M N)) = true) :
    hiE 248 N = true ∧ ∀ a < 248, ckTr M N a = true := by
  rw [Bool.and_eq_true] at h
  exact ⟨h.1, allB_spec h.2⟩
theorem hTr : TrOK opl opTl :=
  .cons (split_tr kt0).2 (split_tr kt0).1 <| .cons (split_tr kt1).2 (split_tr kt1).1 <| .cons (split_tr kt2).2 (split_tr kt2).1 <| .cons (split_tr kt3).2 (split_tr kt3).1 <| .cons (split_tr kt4).2 (split_tr kt4).1 <| .cons (split_tr kt5).2 (split_tr kt5).1 <| .cons (split_tr kt6).2 (split_tr kt6).1 <| .cons (split_tr kt7).2 (split_tr kt7).1 <| .cons (split_tr kt8).2 (split_tr kt8).1 <| .cons (split_tr kt9).2 (split_tr kt9).1 <| .cons (split_tr kt10).2 (split_tr kt10).1 <| TrOK.nil
def W1 : List ℕ := [0,0,0,0]
def W2 : List ℕ := [0,0]
def lam : List (ℤ × List ℕ) := [(1,[0,6])]
def poly1 : ℕ → List (ℤ × List ℕ)
  | 0 => [(1,[9,8])]
  | 1 => [(1,[10,8])]
  | _ => [(1,[8,8]),(12,[])]
def poly2 : ℕ → List (ℤ × List ℕ)
  | 0 => [(1,[8,10,9,8]),(1,[8,8,9,10])]
  | 1 => [(1,[10,9,10,10]),(3,[8,9,8,10]),(-3,[9,10,9,9])]
  | 2 => [(-3,[10,9,9,8]),(3,[8,8,10,8]),(-6,[8,9,9,10]),(1,[10,8,10,10])]
  | 3 => [(3,[9,9,9,8]),(3,[8,8,9,8]),(-2,[8,10,10,9]),(-1,[9,8,10,10])]
  | _ => [(-9,[9,9,9,9]),(6,[9,9,10,10]),(-1,[10,10,10,10]),(9,[8,8,8,8]),(12,[10,9,10,9])]
def FT1 : BT := dT 256 4 8 0x478f815360000002f957266400500003b909c82a6c00000003d048
def FT2 : BT := dT 64 6 8 0xf8c008eb02b872e0c381301c403300402b9c33780754254070800b6670099a0048583eec02b2724e0b1e8562ef200098b7b12e88c8c005b0f85e0fe3e28746e3a8eccf8508eb82a4ac95163a36d1057ae5ea170000b7b501832185181200bc904bdf60095a004b62115434a4d898011236da21f86689802618b83f63e3078703b0fc200e564a8b1cf3405a28c13167c602d483332cc9417eba18f061e9a1b0b1223931a58670216262df4c04bd0e6c4980cf431b10628ac1c733806260c13bc20f00b9d0000371b893e6f0013b5c19816205161200bc956983002430bb19302c40a005e491b6510718213a72ecce0118880151866400b9c9382c7b170660fe3e2874703d0f31e320e78e25d874c00b71bc33a2ce544cd002449d10508e3296a21a7a891c2c489235c8d00251605f900044571105e7c284758153245890ac5f16f37800942416001a8e82e540708217a72e9a6020c8616204802e2413395a004eeb40739938307471e9809625c6184e9cbb11466040044583e0e21cd9b666c9982025b87425c9186e610882545611d6e633b500239d2274194a02589944613a72e329353a804e3002585632cc06098bbda1340388005b3ac3e60eb804aa0ea032f4e5c6428887cb5002537c3d60f18072bca8a1b28e982a550908197a72ec61305c41651920a1124131728004f2415880011157ee0002228bb2b18262d13c538e410a47cd
def V : BT := dT 131072 7 8 0x13b85518000c01ac400034400068d00011b2b203730001700000b5c00029d56b4800091c00024c000225d980002be24401cf9a00014c0000468000430a921800083aed8000b680005b20002d05640d44000a9e00061e000307ec90000c3000082c000412ad228000912ec0a1a9e0782de00064b00009c80018b152c300014773800059a444dd460005a10003500000a48000446000121000110000184b4c800162c0003140006895697c0004ae00015600032a506000603234034344c0002220006100003012b56c000ab40005590003287c40005e0447e9bc000c9600053a00031c5e20003708001b5400052cad3a800099fcbfb60a20188f2fc88287e1ac28c5211ba4fc3e153300009029c00024d2226cc600062d23b400018ec000c4c000625b8028cc4d5d70002eb0001b18000500ad578000812d380008c4000c4400060c5640def00016580016e40005592b800095800048c000600559d8000cc9e6024ed90122797f903cbfc13123549477614000b02000205000100ab5b6000106dbc0002b52327ebd0009548001a68000a7a00022900030d58600018e000109800084156e2000270d7e0002b32427279190000858001828000412a9754000b9400059700014b6870001039220b508000a48000442000612db60002da0000ec8000b415a3a00011c6bf99035fc5808fe280d7f1204804906bf83482ed784d28e07cea702a6800031ddeb0001610001ab800053aac81df80004f800017a00023c2ad9800048000012e00030edea0002e7233f9cb68c000b42000223000110ab5d20002c7dd60001c20003570000a755903af0000b0a00013c000102d7c000ca80002460003002a4e400066ead0000564464e424fdcd2000147000093000089556d80000852e98000b2090a161c000306000581000103800180c000403ac000025400012800010a2b530000c7db940005ba484e4f65b00032d0001564000ca0ab6d0000a900004fc000c6773000057c4880baa0006ca00034b8000a5b64800061800043200060a568d000046543fcc851022c1aff14144089036024850fc1a4d7cbda6b473a8800193c000a3c00060f54a3000044f6300031691136a600064822d620002a20000c6000089ef40a34137ed00016900006d0000564a9bbc0005960002ba00035c80006e000055977000054848b4a6c00033000011b00010c6d5000365000165c00052cad39f97f60143f2a0a1f94050fc5184e697a52a6800033000011a00010c2ad82000288dd00001bb0001530000a95590337800152c00027200062cd8600058e00010880018095ab8000624d720002ac242721574800071c00034c0002a555bb60001da0000ec8000b42db80008dc910563400046dbbc0005960001ba00015c2b4d5afc544c4a581a23a83b41f0b3100009848e6b0003216df00036b80017580005a8ac81f48000b1c00034c0002a554d50000aa000030800022fdec0002e424401cb1a90002cd80008a4000c36b1538000832f40000aec00054c0002a55640dd10000e78000a7800051fb6c0005a00001c10001442b49800063eba8286a791e69b40002a40001340001192ac7d0001be00009e2f18000ab490d36f0000b0a00068100009e0000414000403af00009500008a0000408a9aa8000d5000069400011857a00023d2340add2a800092800022e00061655aa800052800022e000616be40002ee244055400049400021700030b5e500016e8001b4400051ead1c80018b360498287e440d8120035f8201afa180d803a4176bb2664b8c2600011100028800018095b648000a1abc00023522274bc000235239ac000a8400022e00030ede6146726f77800072c000b720002ac56dd60002c29f00006f600027a3c346a10000c90000484000c253400014ec000c4c000625559d28829c06c0620a2022050f862f9c52d40da800003240001200003092b492000606dc60002ad2427ded0002e900016fc000567328001574000c9e00061e55b900019baba00015c1193509aa8000350000184000117aadb10000d1000063000044fbf80009e88d031f80006fa000278dda0006d20002df8000acd5a6500032eebf9f131f1c474ce9ce3d4a854d20002479548001a6c00045200061b5841d260005910000c80000a0956190000858001428000413bc80005dc488139ee88000b3c00033c00028f56dd00002bbd6c000231000291000083559057680007480003680002b2ad8001968000cb2000650549c40004e1e5fcc8f2fe2c2881143cc089614628c8e742800160400020a00020156b8c000280ef0000ad4889dadc000b4200019200011b8000884000c253280015740004a200060f55a28000912e2000170919353b97c0002ae00025600032a2adbc000a9600053a00031c714000588447ea6c00053000021b00010c5ac000c8400022e00030eaa47e000633904980d8244024120012082011fa1809003a3972b9a614669680002b20001410001042ac82000208d460006a1000111800088559032a90002cd8001668000b3000012900030d8001868000c313d0000de40004f0796c400054400068d00011b5e20002f02340b156a8000b500006940001182b6aa0003540001a50000d08000230000317f6000055644b29b40004a400013f000319de500016e8000b3c00053cad30510578287ca81440500a1f045f38a5a942d00000a4800024000061256b98000581b7c000bae0006d600016a2b206da00025200009a00008ca620000b08000954000c2cab58000115dee14343baf30001b00000b5c00029d5699800028000012e00030ed8a0002c423405940001186df0000ea0001b18000500ad366c01c1312960684e310dc8602052
def st3 : List (ℕ × ℕ × ℤ) := [(1,0,-864),(1,13,-2),(8,14,2),(10,14,6),(5,0,-864),(1,1,864),(5,1,864),(1,2,-864),(5,2,-864),(6,7,-15552),(6,11,31104),(0,14,1),(0,24,2),(8,25,-6),(10,25,-6),(4,14,-1),(0,16,-1),(4,16,1),(0,18,1),(4,18,3),(6,9,5184),(2,11,-93312),(8,34,4),(0,13,-1),(4,13,-1),(0,15,1),(4,15,-3),(0,20,-1),(4,20,-1),(8,23,12),(2,0,864),(6,1,864),(1,7,2592),(1,9,-2592),(1,11,-15552),(5,11,-15552),(6,13,-1),(6,49,-2),(8,50,6),(2,49,-6),(10,50,6),(8,52,-2),(10,52,6),(3,54,-1),(3,56,2),(8,57,-6),(9,57,6),(7,54,1),(6,18,1),(2,20,1),(6,22,1),(10,45,12),(0,46,-1),(4,46,1),(8,48,-12),(3,63,-1),(10,63,-12),(4,64,3),(9,65,4),(9,66,12),(4,67,1),(8,68,-2),(9,74,-12),(9,68,2),(10,68,12),(6,71,3),(1,75,1),(2,75,-3),(5,75,1),(6,75,-1),(5,77,3),(6,77,-1),(6,0,-864),(2,1,-2592),(2,2,-864),(6,87,6),(7,88,1),(9,89,6),(10,89,-6),(6,2,-864),(6,3,-1728),(5,7,-7776),(5,9,2592),(2,13,-1),(2,18,3),(2,22,3),(2,23,3),(3,99,1),(8,100,4),(6,101,3),(6,23,1),(6,33,1),(0,45,-3),(4,45,3),(9,46,4),(0,47,1),(3,50,-1),(7,50,1),(3,51,-1),(7,51,1),(3,52,-1),(7,52,1),(3,53,1),(7,55,-1),(7,63,-3),(2,68,-3),(6,68,-1),(7,69,3),(2,76,-3),(2,88,-1),(6,122,-12),(9,123,6),(10,123,-6),(3,123,-1),(3,126,2),(9,127,-6),(10,127,6),(7,123,1),(3,124,1),(7,124,-1),(3,125,1),(7,125,-1),(2,127,3),(2,135,-6),(9,136,-2),(10,136,-6),(6,127,1),(2,129,3),(6,129,1),(2,131,1),(6,131,-1),(2,126,3),(6,126,-1),(2,128,1),(6,128,1),(2,133,-3),(6,133,1),(10,122,-6),(7,122,-3),(9,122,6),(0,125,1),(4,131,-1),(4,133,1),(6,88,1),(10,100,-6),(0,124,1),(0,131,1),(0,133,-1),(6,20,1),(2,33,3),(4,47,-1),(2,74,-3),(6,74,-3),(6,76,-3),(3,122,-1),(6,109,-1),(2,37,-3),(6,169,2),(7,170,3),(8,170,-6),(1,171,1),(8,171,-6),(10,171,-6),(8,173,-6),(10,173,6),(7,177,1),(3,170,1),(10,170,-6),(3,172,1),(2,175,3),(2,182,6),(3,183,1),(9,183,-2),(5,184,1),(9,184,2),(10,184,6),(7,185,1),(8,189,-6),(7,183,1),(9,186,-2),(10,186,-6),(6,178,-3),(2,174,1),(6,174,1),(4,177,1),(6,184,-1),(2,188,1),(6,188,-1),(2,171,3),(6,171,1),(0,172,-1),(4,172,-3),(6,175,-1),(0,177,-1),(2,184,-1),(2,187,3),(6,187,-1),(0,170,-1),(6,44,2),(2,43,6),(2,87,6),(2,3,1728),(2,7,-7776),(2,9,-2592)]
def ell : BT := dT 8 4 5 0x1242ac89e14cdcf47aa6783d4cb884ae4560a806645494b59aa85a4d532e20a188255036f39e2b2557442a2b8214cb880ea4547912299a020e54010129970ef01
def qv : SV := [(0,186624),(1,186624),(2,186624),(3,-93312),(4,-31104),(5,31104),(6,-93312),(7,93312),(8,-62208),(9,-186624),(10,62208),(11,-31104),(12,-31104),(13,-31104),(14,62208),(15,-186624),(16,186624),(17,-93312),(18,-10368),(19,-10368),(20,62208),(21,62208),(22,186624),(23,-62208),(24,-62208),(25,31104),(26,31104),(27,-31104),(28,93312),(29,186624),(30,-62208)]
def Bt : BT := dT 1048576 7 8 0x2d900582d8ff2236f2ffa40f2fe841e600276c7fc816c7fa52d90084515479805a079802003cc01f03cc0185b1ff7e2d9012e2d900c85b1fe9addaf02b6400f6363447fcbfe583cc05483cc03503cc02083cbf88db203445b2031c5b1fe905b1fdddb6d900ab16c7f560004808f300a816c809e0f2ff9616c80626c635b1ff9c5b200905b1fe8de5ff9e1e5fea81e600a4a0002cd445b20010b6400fe37e6035c3cc03503cc03283cc030c1e601c01e5fce03cbfc86d901ae5b201a85b201945b201862d900e02d8fe705b200438388f2ffb40f2ff6b079803e0797f30b6402fc5b2025c5b1fd90b64012dbbcbfe8c3cbfd26d8ffa62d8ff6636392bb6c805703cbf9580024055b201722d901442d90132a4acb6402b45b1fd845b2017ad900bc16c809f16c7f7552f2ffd5079807407980730f300230f2ff17b6403545b1fdd05b1fdccb64008cb64005e2a34e7a8e5cfb63ff08b63fed8b63fd74b63fca9bad900ac16c7f3116c802ef300bd079809b0797f4a505579805883cbfd0879802703cbf97c457fdc0b63fd3c457fbc16c80328b63fa6465b201925b20189e60360b6403105b201c41e601b9ad52d979805503cbf9e83cc016db2017c2d901342d8fe88a400b640658b640548b63fb50b640208b63f88f97fd107980c70797fa407980776bf300b20797f570000b0c00018050008f03b63fe70b63fd8cd98ce5a88b6400356c802246ed901a42d900845b20027e603201e602943cc02113d51e5ff35b63feb2376c80578b6402e00003058004803000d802797fb396c80298797fa8a838927f2ff360f30032b64016cb63fce4dbcbff283cbff0c3cbfdb43cc00e2d901ae5b201942d900e05b200da2d9007112fdb6402dc1e601e81e6019c3cc0146d900578ddb20017001197a8fd1a93dd6c7ff08b63fed96c7fd756c7fd61bfcc06c079806996c806496c80620b6403896c803783cc0370797f9e16c800b797fd80f2ffd32d8ffc92d8ffc416c7f712d8ff6f0797f6e0f3003c2d90016f7fb5b203385b201b0b640118b640057cbfe7879804103cbfbc8797faa35db201805b2017c5b200f45b200b7cc05003cc04e83cc04d03cc02235b81c9f2ffa42d901982d8fed20f300856c7fd016c80c816c7fa516c80766db6400d8b6400cbcc016c3cc00e4d0e5e5ff820f301300f3007f6c80598b640160001183a92a8b34316c80076d900438ddb200685b200676c802d16c801d1b1d3cbff143cbfe8ed8ffc62d8ffa636b6400f9af01111a15fe5ff381e5fdb03cbfd183cc0056d9019e5b201042d900f25b200a8db6c806116c805e16c803116c802eb6404f83cc04d8b6403a83cc02536b8ad8ff242d90020b63fe50b64023cdbcc03583cc033497e01d05b1fdced900d62d900cd445807416c7f736e712becd12cfcbfe583cbfb50798008db1ff44b6402185b1fddd45516c80588b63fd096c802716c7fa18b64017db1ff700f2ff4e5b1fef00f30098dde601640f300ae00016180002e0a0008e076c7fb196c7fa796c8022a9389ebb6402b45b201845b1fd7ad900bc16c7f9f16c807552f2ffc90f2ffc4050ff6e051003cb63fec4457fe2222bfb88b6403716c801e44bf7cc02e81e602701e6018c3cc013ed900590df9805903cc02b80006060000c02800478180241285c96c7f9396c800c5b1ff265b201186de5fe881e602641e5fe601e600fed900582d90056001b014000480edae0f2ffce0f2ff6cb63ff3cb63fde4dbcc02bc1e5fd70000082c000bc180048012d8ff7a2d8ff673663283e603141e6028c3cc011cb640052d8ff8c2d8ff4c5b200fc5b1fea0dbe601941e601876c7fd72d8ffca16c7f7016c80386d54db200b1b64017037e600d61e600cd1e600741e5ff73b6401acb64019b11600e85b1fee6dee44ad63abd2c6d653b63ff08b63fed96c7fd756c7fd61bad900252d9001ff300950f3008e34395b1fe685b200676c802d16c7f9d1b5b1fed85b200905b1fe8de5fef21e5fea81e600a4a0aa49ed900262d9001cf300920f3008d34f2fec00f2febe0f3007a0f3005b6c7fa016c7f9d16c809a16c80446d705b1ff37b63fe76376c805b83cbfbd03cbfb38797fa8801d8bd445e6001eb64011637e5ff660f30058000160f6c80608b6404c0b6401fa92abcbfed03cbfdac1e5fcf81e600c2d900bf16c7f9716c80642d9004b6e001d76c805803cbfb003cc02fdb201762d901402d8ff3aa56c7f6116c7f5e16c803116c802eb63fcf83cc04d8b63fba83cc02536b8bcbff696c7fefc6ed900ba16c7f9c16c7f632d8ff4f003b17697112ed9002c0ddb202a45b1fd04b6400485b1fc47cbfe383cbfd216c8041a7b12d8ffb116c7fa12d8ff4e2d9004316c802fb6402e01e5fe9cb6401e01e60131bbcbfec16c7fe48b6403896c7fb783cbfb75b1fee25b1fede6cc573ad900075b200811bb63fcf03cc04b03cbfb40b640315b1fd585b1fd540008c240011c21b5c5e6018a1e600936c806316c80331b5b201642d8feae00048180008e0a001ae07e5ff381e5fe9e1e6008aa0e257548797f93079800e5b1ff245b2011a6d6c80cc16c80692d9000db6406816c80428b6403b28aabcbfe90b63fe60b6403483cc0215b203405b203205b1fe945b1fdd9b6d901ae5b201862d900e02d8fe70007557bcbfe283cbfd18797fa396c800a5b203185b20298b6401f8b640141b6d8ff442d901322d901302d8fe7fe5fcb01e600ac00120280002c1dadc16c80550b6401e8b63f96f9805f03cbfcd03cc022285b2015e2d900b80000a160011e0c006c00800925158c2d82c7ed8ffe12d8ffdb2d8ffaead8ffac37f9803343cc01d03cbfdcc00b3e5ff29b63ff22376c801f7600022341e6d90007db200801bb640658b6403516c8008f980d10f3008607980774f54797f92879800fdb1ff2a5b2011c6d6c805c8b63fd10b63fccdb2015c0f300560008e14a4ac49d105b20019b640114376c7fcc16c7f692d9000db63fe816c80428b63fbb28aaad8ffb42d8ff4016c803e16c8030f300bf079809707980640f3004d6cf2ffc007980960798068b6402d45b201540008c254954cadb200485b200416c804a16c80479b7980540b63fcf0797fcb0b63fb15b201562d900ac0008e10a4c650ca69f45b1fea45b20104b6400485b20047cc06383cc05216c8041a7b12d8ff945b1ff901bf2ffb05b1ff922d8fee20f2fedc00732ebcc02b01e600c41e5fcbad900bd16c7f9b16c804a52b6404f03cc04b03cbfb40b63fb15b201585b1fd540008c240012021b5c40019fb64009cb640062d900932d9008c36f2ffb507980550000b09b6403005b202585b201a149556c80588b6405096c80270b64017db1ff700f3014e5b1fef01e600ca0f30099156c80578b63fae00002858004803000d802797fbd16c80298797fa8a8389ebb6400376c802206fcc06b8798061879803903cbfb803cbf9c5b1fee45b1fee06cc5b6402c01e601801e5fd7ed900bb16c7fa016c809d520016a72d3c90727e0a3a1
def U1 : BT := dT 64 7 8 0x287181c604197a0d48d362cd0b3059ea25230d8a3428c452489bee0d482e1fc283023028c0267c91a18619182c20a18253cae4d8cdaf4282599062c58a062454908193cae304821040c083081178bcfe1bf06fa1be08f413ca816080166287911a085c3f9b06558d0882bb2468618106bc20417ed8db42ec8ba02e08d109e571fc5953e14128d6232b1c1205b9242061910e5b0940672d82b412c84a00a08410a25920c5b88a08ea130840604121cb832c1c403351e88d5182001910d223410c7b85d20c080490fb1b8504abc0a1448118f0605300540b030d081178c0830c8414331ae16483824138408894061412b7c1d707585d40718580502c0c354c2481910d490818674985223480d043218a1ca25920c5bdee1412cbe2ab8aac0aa0c8c100289646290c20e18104161048c70c28e084c61108402024f2b9002cc514532262dfc279170ff6e15183420d00b2459b8a463108c401094424099ea859414b8d2c663ba1c281181c601349ec5f20c88466169418504b0a0c08a0a280998ec449a424718104ae12b0c46ec6320e0904d1001e91e8504a7107c226a879424b992ca25918ac30a38604144420219e7039a2e1f1243e5c41708c083188b612d54c4a2c5c316522d0c75784083020abe12a0cc9c1268c0804a0fa23c238c585122e1fcf52f9c684415f18680170fcfe23d04f24df299ba1e8979e5cf171ea05823c60c2a141291d63671c1205b5384183020c221010ce3286ba5a8869e18f061ea45a2105b88a56e1412e98b902e1f0a29c1268b87ec61a00623f88fc33e90f843d90f433c88f0da75278685ea1738c0828506045051804d2a98290322119ac10a206041930a405e1f0a090741b444448a24d8978
def st1 : List (ℕ × ℕ × ℤ) := [(11,27,6),(1,32,-1),(10,33,-6),(5,32,1),(9,33,2),(11,36,-1),(1,37,-1),(10,38,6),(2,39,3),(6,39,1),(10,37,-6),(7,39,1),(11,13,2),(5,42,1),(6,32,1),(6,46,-2),(7,47,3),(0,48,-2),(1,49,-1),(1,50,2),(9,51,-6),(11,52,-1),(10,53,-6),(9,54,2),(8,55,2),(10,56,6),(8,53,2),(6,57,-1),(2,57,3),(11,60,-1),(4,60,-3),(8,62,-4),(6,54,-1),(11,64,1),(5,61,1),(5,65,-1),(3,67,-1),(11,59,-1),(1,65,1),(0,58,1),(11,47,-1),(1,72,1),(4,54,1),(2,55,3),(6,65,-1),(2,76,2),(6,61,-1),(3,41,1),(7,40,1)]
def tg1 : List (ℤ × ℕ × SV) := [(2,0,[(17,1),(45,1),(66,1),(70,3)]),(12,1,[(63,-2),(78,2),(79,1),(80,1)]),(2,2,[(68,1),(74,1)]),(1,3,[(57,1)]),(2,4,[(34,1),(75,1)]),(12,5,[(22,-2),(63,2),(78,-2),(79,1),(80,-1)]),(2,6,[(35,1),(73,1)]),(12,7,[(29,-1),(54,-6),(57,2),(63,2)]),(6,128,[(44,1),(72,1)]),(4,129,[(63,-2),(78,2),(79,-1),(80,-1)]),(6,130,[(59,1),(77,1)]),(1,131,[(54,1)]),(2,132,[(37,1),(71,-1)]),(4,133,[(22,-2),(63,2),(78,-2),(79,-1),(80,1)]),(6,134,[(15,1),(43,1),(65,-3),(69,-1)]),(4,135,[(29,1),(54,6),(57,-2),(63,2)])]
def U2 : BT := dT 64 7 8 0x66468a170fe5e835234d8b342cc167a8948c3628d0a31149226e7f09e4604121841c31c91a18619182c20a18253cae400b3c88d042e1fc283023028c026799062c58a062454908193cae4dd623510c082a91a6d229186cd27f0df837d0df047a09e540b04e8d01a88a8228181066c195634220ae8d18d860414a0508318045e69db1b685d917405c11a213cae4e0cf82c20918105181138c46b11958e0904daf423d18104fe23d04f24d96c15a09642500504208512c92030c538525018504a43970658388066a3d11aa984903221e30d002fee174830201203e53824d170fd46080066bc0a1448118f0605300540b04144c1128c0828b0a246235c2c9070482688013f85428256f83ae0eb0ba80e30b00a0581865a096460414c8d1431a4c2911a40682190c50e512c9042d72d84a03221abc20418cbe2ab8aac0aa0c8c1002896482d061018c886af84a833c30a38213184421008093cae408b51761640a2586420a1910f6e15183420d00b2459b8a463108c401094424099a321050c88724840c333d8be419108961ff081178b87ec91a18630a0c08a0a280998ec64cc61168c886d70b58623763190704826881122b882e118104e20f844d50f28497325944b23144c210170ff7c6d417e7039a2e1f11c3ccae12b0c082a11a486210848d3188b612d54c4a2c5c316522d13f438c0e3020d784082f27049a30201203d8ac09f63d0a0967a97ce34220ae9418c060416a85940cb8d2c69f299ba1e8979e5cf171ea0582746856308b4644361851c3123ac6ce3824136aa0aa06041488d04318ca1ae96a21a7863c187a91688316c2854f8504a8506045051804d3a62e40b87c64c5c10e8c886870a046071804d23f88fc33e90f843d90f433c88f0da752e877611080864435384183154c14819108953f8504bb01558bc4c5110840202331d8c622044453e2928a42
def st2 : List (ℕ × ℕ × ℤ) := [(2,0,6),(6,0,2),(8,32,4),(9,33,6),(11,35,1),(1,36,-1),(6,37,-1),(7,37,-1),(8,37,-2),(10,37,6),(10,36,6),(9,42,2),(8,43,-6),(10,38,-6),(10,39,6),(6,46,3),(11,47,2),(1,48,-1),(5,48,3),(7,49,-3),(2,40,3),(2,41,-3),(9,46,6),(2,47,-2),(6,55,6),(9,56,-6),(3,56,1),(11,57,1),(11,59,2),(9,60,-2),(11,61,1),(6,47,2),(2,58,-3),(1,62,1),(9,63,6),(2,48,-3),(2,67,2),(6,67,-2),(7,68,3),(7,52,1),(2,62,-3),(2,72,-6),(3,73,-1),(11,71,3),(11,64,-1),(11,76,-2),(1,77,-1),(5,77,3),(9,79,2),(10,79,-6),(0,80,1),(0,82,6),(9,83,-2),(5,84,1),(3,85,1),(3,45,1),(7,53,1)]
def tg2 : List (ℤ × ℕ × SV) := [(2,0,[(17,1),(50,3),(65,1),(85,1)]),(12,1,[(34,-2),(72,2),(87,1),(88,1)]),(2,2,[(0,1),(42,-1),(48,1)]),(1,3,[(61,1)]),(2,4,[(66,1),(81,1)]),(12,5,[(22,-2),(34,2),(72,-2),(87,1),(88,-1)]),(2,6,[(23,1),(69,1),(73,1),(78,1)]),(12,7,[(29,-1),(33,-2),(34,2),(61,4)]),(6,128,[(25,-1),(70,-1),(74,-1),(77,1)]),(4,129,[(34,-2),(72,2),(87,-1),(88,-1)]),(6,130,[(55,1),(68,1)]),(3,131,[(33,1),(61,-1)]),(2,132,[(44,-1),(54,-1),(75,1)]),(4,133,[(22,-2),(34,2),(72,-2),(87,-1),(88,1)]),(6,134,[(15,1),(51,-3),(62,-1),(86,1)]),(4,135,[(29,1),(33,2),(34,2),(61,-4)])]
theorem zF1 : allB 248 (ckImg (opOf opl) W1 FT1) = true := by decide +kernel
theorem zR1 : allB 3 (fun i => allB 248 (ckR1 (opOf opl) (poly1 i) FT1 w1 (V.get i))) = true := by decide +kernel
theorem zF2 : allB 248 (ckImg (opOf opl) W2 FT2) = true := by decide +kernel
theorem zR2 : allB 5 (fun i => allB 248 (ckR2 (opOf opl) (poly2 i) FT2 w2 w2p (V.get (3 + 2 * i)) (V.get (4 + 2 * i)))) = true := by decide +kernel
theorem zU1s : allB 31 (fun k => eqv (U1.get (1 + k)) (sS.get k)) = true := by decide +kernel
theorem zU1 : allB 49 (fun j => ckStep (stepOp 11 (opOf opl) r31) U1 (32 + j) (stp st1 j)) = true := by decide +kernel
theorem zU2s : allB 31 (fun k => eqv (U2.get (1 + k)) (sS.get k)) = true := by decide +kernel
theorem zU2 : allB 57 (fun j => ckStep (stepOp 11 (opOf opl) oW2) U2 (32 + j) (stp st2 j)) = true := by decide +kernel
theorem zV : allB 204 (fun j => ckStep (opOf opTl) V (13 + j) (stp st3 j)) = true := by decide +kernel
theorem zfin : allB 248 (ckFin 31 (13 + 204) sS ell V qv 186624 Bt) = true := by decide +kernel
def Z : Cert where
  sS := sS
  gens := gens
  opl := opl
  opTl := opTl
  V := V
  nV := 204
  st3 := st3
  W1 := W1
  FT1 := FT1
  poly1 := poly1
  w1 := w1
  opW1 := r31
  U1 := U1
  n1 := 49
  st1 := st1
  tg1 := tg1
  W2 := W2
  FT2 := FT2
  poly2 := poly2
  w2 := w2
  w2' := w2p
  opW2 := oW2
  U2 := U2
  n2 := 57
  st2 := st2
  tg2 := tg2
  lam := lam
  D2 := 12
  ell := ell
  qv := qv
  c0 := 186624
  B := Bt
  a0 := 28
  hgens := by decide +kernel
  hTr := hTr
  hF1 := allB_spec zF1
  hR1 := fun i hi => allB_spec (allB_spec zR1 i hi)
  hU1w := by decide +kernel
  hU1s := allB_spec zU1s
  hU1 := allB_spec zU1
  hT1 := by decide +kernel
  hT1c := by decide +kernel
  hF2 := allB_spec zF2
  hR2 := fun i hi => allB_spec (allB_spec zR2 i hi)
  hlam := by decide +kernel
  hU2w := by decide +kernel
  hU2s := allB_spec zU2s
  hU2 := allB_spec zU2
  hT2 := by decide +kernel
  hT2c := by decide +kernel
  hV := allB_spec zV
  hc0 := by decide +kernel
  hfin := allB_spec zfin
  hP := allB_spec (p := fun k => ieq (dot (V.get 0) (sS.get k)) 0) (by decide +kernel)
  hPk := by decide +kernel
  hPa := by decide +kernel
  hP0 := by decide +kernel
def g0 : BT := dT 16 3 4 0x10054054095a80a9c9e01582603ace0b08181d154
def g1 : BT := dT 8 3 4 0xc068106040e0e8700dc201b02d40a5b047
def g8 : BT := dT 16 3 4 0x844c190059a8281c9c08b82f00de701dc1a5b0d4
def g9 : BT := dT 8 3 4 0x81360812a0f2d8284dc025b0684281b047
def row2 : ℕ → BT
  | 0 => g0
  | 1 => g1
  | 8 => g8
  | 9 => g9
  | _ => .e
def nu (k : ℕ) : ℤ := match Nat.beq k 8 || (Nat.beq k 10 || Nat.beq k 11) with
  | true => 1
  | false => 3
theorem yrow : allB 4 (fun o => allB 14 (fun c => keysLt 14 ((row2 (gb o)).get c))) = true := by decide +kernel
theorem yPP : allB 4 (fun o => allB 14 (fun c => ckRel sS (opOf opl o) nu 3 (gb o) c 0 ((row2 (gb o)).get c))) = true := by decide +kernel
theorem yPQ : allB 4 (fun o => allB 14 (fun c => ckRel sS (opOf opl o) nu 3 (gb o) (14 + c) 14 ((row2 (gb o)).get c))) = true := by decide +kernel
theorem yQP : allB 4 (fun o => allB 14 (fun c => ckRel sS (opOf opl (4 + o)) nu 3 (14 + gb o) c 14 ((row2 (gb o)).get c))) = true := by decide +kernel
theorem yQQ : allB 4 (fun o => allB 14 (fun c => ckRel sS (opOf opl (4 + o)) nu (3 * 3) (14 + gb o) (14 + c) 0 ((row2 (gb o)).get c))) = true := by decide +kernel
theorem yI : allB 28 (fun c => isNil (ap (opOf opl 8).get (sS.get c))) = true := by decide +kernel
theorem yJ : allB 28 (fun c => isNil (ap (opOf opl 9).get (sS.get c))) = true := by decide +kernel
theorem yK : allB 28 (fun c => isNil (ap (opOf opl 10).get (sS.get c))) = true := by decide +kernel
theorem yellk : allB 31 (fun k => keysLt 248 (ell.get k)) = true := by decide +kernel
theorem yell : allB 31 (fun k => allB 31 (ckDual sS ell k)) = true := by decide +kernel
def Y : IsoCert sS opl row2 3 (-3) (-3) where
  kap := 3
  nu := nu
  ell := ell
  hkap := by decide +kernel
  hnu := allB_spec (p := fun k => nz (nu k)) (by decide +kernel)
  hrow := fun o ho => allB_spec (allB_spec yrow o ho)
  hPP := fun o ho => allB_spec (allB_spec yPP o ho)
  hPQ := fun o ho => allB_spec (allB_spec yPQ o ho)
  hQP := fun o ho => allB_spec (allB_spec yQP o ho)
  hQQ := fun o ho => allB_spec (allB_spec yQQ o ho)
  hIJ := by decide +kernel
  hJK := by decide +kernel
  hIK := by decide +kernel
  hI := allB_spec yI
  hJ := allB_spec yJ
  hK := allB_spec yK
  hellk := allB_spec yellk
  hell := fun k hk => allB_spec (allB_spec yell k hk)
open Quaternion OMA.S_mo_456161 in
/-- the theorem from the bases (with these 16 + 4 operator tables) and the division algebra -/
theorem fin_of [Fact (Nat.Prime 3)] [Fact (∀ r : ℚ_[3], r ^ 2 ≠ ((3 : ℤ) : ℚ_[3]) + 0 * r)]
    (hdiv : ∀ x : ℍ[ℚ_[3],((-3 : ℤ) : ℚ_[3]),((-3 : ℤ) : ℚ_[3])], x ≠ 0 → IsUnit x)
    {G : ℕ → SplitLie ℚ_[3] e8Cartan} (C : Crd ℚ_[3] G 248)
    (H : OpHyp G)
    {g : ℕ → SplitLie (QuadraticAlgebra ℚ_[3] ((3 : ℤ) : ℚ_[3]) 0) g2Cartan}
    (Cg : Crd (QuadraticAlgebra ℚ_[3] ((3 : ℤ) : ℚ_[3]) 0) g 14)
    (hg : ∀ o < 4, IsOp g (row2 (gb o)).get (g (gb o)))
    (hgen : ∀ T : LieSubalgebra (QuadraticAlgebra ℚ_[3] ((3 : ℤ) : ℚ_[3]) 0)
      (SplitLie (QuadraticAlgebra ℚ_[3] ((3 : ℤ) : ℚ_[3]) 0) g2Cartan),
      (∀ o < 4, g (gb o) ∈ T) → T = ⊤)
    (htop : ∀ T : LieSubalgebra ℚ_[3] (SplitLie ℚ_[3] e8Cartan),
      (∀ i < 8, G i ∈ T ∧ G (128 + i) ∈ T) → T = ⊤) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F L : Type) (_ : Field F) (_ : Field L)
      (_ : Algebra ℚ_[p] F) (_ : FiniteDimensional ℚ_[p] F) (_ : Algebra F L)
      (_ : FiniteDimensional F L),
      Module.finrank F L = 2 ∧
      ∃ (a b : F), a ≠ 0 ∧ b ≠ 0 ∧
        (∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x) ∧
        letI : LieAlgebra F (SplitLie L g2Cartan) := restrictLie F L _
        ∃ S : LieSubalgebra F (SplitLie F e8Cartan),
          IsCoatom S ∧ Nonempty (S ≃ₗ⁅F⁆ (traceZero F a b) × SplitLie L g2Cartan) :=
  main_of (m := 2) (by decide) (by decide) hdiv C Cg hg hgen htop Z rfl
    (hops H) (hopW1 H) (hopW2 H) (by decide) (by decide) Y
end OMA.E8.H3

namespace OMA.E8.H3
def ckTab (n : ℕ) (A B : BT) : Bool :=
  hiE n A && allB n (fun a => eqv (A.get a) (B.get a))

theorem tab_of {𝔤 : Type} [LieRing 𝔤] {G : ℕ → 𝔤} {n : ℕ} (h0 : ∀ a, n ≤ a → G a = 0)
    {A B : BT} {x : 𝔤} (hx : IsOp G B.get x) (h : ckTab n A B = true) : IsOp G A.get x := by
  simp only [ckTab, Bool.and_eq_true] at h
  exact H1.isOp_congr hx n h0 (hiE_spec h.1) (allB_spec h.2)

theorem tabE : allB 8 (fun i => ckTab 248 (opOf [r0, r1, r2, r3, r4, r5, r6, r7] i) (H1.geT8 i)) = true := by
  decide +kernel
theorem tabF : allB 8 (fun i => ckTab 248 (opOf [r128, r129, r130, r131, r132, r133, r134, r135] i) (H1.gfT8 i))
    = true := by
  decide +kernel
theorem tab2 : allB 4 (fun o => Nat.blt (gb o) 14 && ckTab 14 (row2 (gb o)) (H1.row2 (gb o))) = true := by
  decide +kernel

theorem opHyp8 (K : Type) [Field K] [CharZero K] : OpHyp (H1.G8 K) :=
  ⟨fun _ ha => H1.G8_out K ha,
    fun i hi => tab_of (fun _ ha => H1.G8_out K ha) (H1.isOp_e8 K i hi) (allB_spec tabE i hi),
    fun i hi => tab_of (fun _ ha => H1.G8_out K ha) (H1.isOp_f8 K i hi) (allB_spec tabF i hi)⟩

theorem row2_ok (K : Type) [Field K] [CharZero K] :
    ∀ o < 4, IsOp (H1.G2 K) (row2 (gb o)).get (H1.G2 K (gb o)) := by
  intro o ho
  have h := allB_spec tab2 o ho
  simp only [Bool.and_eq_true] at h
  exact tab_of (fun _ ha => H1.G2_out K ha) (H1.isOp_row2 K _ (Nat.le_of_ble_eq_true h.1)) h.2

open Quaternion OMA.S_mo_456161 in
/-- the theorem from the two number-theoretic facts at 3 -/
theorem fin_of' [Fact (Nat.Prime 3)] [Fact (∀ r : ℚ_[3], r ^ 2 ≠ ((3 : ℤ) : ℚ_[3]) + 0 * r)]
    (hdiv : ∀ x : ℍ[ℚ_[3],((-3 : ℤ) : ℚ_[3]),((-3 : ℤ) : ℚ_[3])], x ≠ 0 → IsUnit x) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F L : Type) (_ : Field F) (_ : Field L)
      (_ : Algebra ℚ_[p] F) (_ : FiniteDimensional ℚ_[p] F) (_ : Algebra F L)
      (_ : FiniteDimensional F L),
      Module.finrank F L = 2 ∧
      ∃ (a b : F), a ≠ 0 ∧ b ≠ 0 ∧
        (∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x) ∧
        letI : LieAlgebra F (SplitLie L g2Cartan) := restrictLie F L _
        ∃ S : LieSubalgebra F (SplitLie F e8Cartan),
          IsCoatom S ∧ Nonempty (S ≃ₗ⁅F⁆ (traceZero F a b) × SplitLie L g2Cartan) := by
  have : CharZero (QuadraticAlgebra ℚ_[3] ((3 : ℤ) : ℚ_[3]) 0) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[3] _).injective
  refine fin_of hdiv (G := H1.G8 ℚ_[3])
    (mkCrd _ (fun _ ha => H1.G8_out _ ha) (H1.indep8 _) (H1.span8 _)) (opHyp8 _)
    (g := H1.G2 _) (mkCrd _ (fun _ ha => H1.G2_out _ ha) (H1.indep2 _) (H1.span2 _)) (row2_ok _)
    (fun T hT => H1.top2 _ T fun i hi => ?_) (H1.top8 _)
  interval_cases i
  · exact ⟨hT 0 (by decide), hT 2 (by decide)⟩
  · exact ⟨hT 1 (by decide), hT 3 (by decide)⟩
end OMA.E8.H3

-- BEGIN HELPER 1b
namespace OMA.E8
open scoped Quaternion

theorem h1b_unit (t : ℤ_[3]) : ‖1 + t ^ 2‖ = 1 := by
  rw [← PadicInt.isUnit_iff]
  by_contra h
  have h1 : (1 + t ^ 2 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] := h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_one, map_pow] at h1
  revert h1
  generalize PadicInt.toZMod t = s
  revert s
  decide

theorem h1b_aux {x y : ℚ_[3]} (hx : x ≠ 0) (h : ‖y‖ ≤ ‖x‖) : ‖x ^ 2 + y ^ 2‖ = ‖x‖ ^ 2 := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖y / x‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hx').mpr h
  obtain ⟨t, ht⟩ : ∃ t : ℤ_[3], (t : ℚ_[3]) = y / x := ⟨⟨y / x, h1⟩, rfl⟩
  have h2 := h1b_unit t
  rw [PadicInt.norm_def, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_pow, ht] at h2
  have h3 : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by field_simp
  rw [h3, norm_mul, h2, mul_one, norm_pow]

/-- the norm of a sum of two squares -/
theorem h1b_sq (x y : ℚ_[3]) :
    ∃ u : ℚ_[3], ‖x ^ 2 + y ^ 2‖ = ‖u‖ ^ 2 ∧ (u = 0 → x = 0 ∧ y = 0) := by
  rcases le_total ‖y‖ ‖x‖ with h | h
  · by_cases hx : x = 0
    · subst hx
      have : y = 0 := by simpa using h
      exact ⟨0, by simp [this], fun _ => ⟨rfl, this⟩⟩
    · exact ⟨x, h1b_aux hx h, fun h0 => absurd h0 hx⟩
  · by_cases hy : y = 0
    · subst hy
      have : x = 0 := by simpa using h
      exact ⟨0, by simp [this], fun _ => ⟨this, rfl⟩⟩
    · exact ⟨y, by rw [add_comm]; exact h1b_aux hy h, fun h0 => absurd h0 hy⟩

/-- the parity of the valuation -/
theorem h1b_par {u v : ℚ_[3]} (h : ‖u‖ ^ 2 = ‖(3 : ℚ_[3])‖ * ‖v‖ ^ 2) : u = 0 ∧ v = 0 := by
  have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by simpa using Padic.norm_p (p := 3)
  by_cases hv : v = 0
  · subst hv
    exact ⟨by simpa using h, rfl⟩
  have hu : u ≠ 0 := by
    rintro rfl
    rw [h3] at h
    simp at h
    exact hv h
  exfalso
  rw [h3, Padic.norm_eq_zpow_neg_valuation hu, Padic.norm_eq_zpow_neg_valuation hv] at h
  have h4 : (3 : ℝ) ^ (-u.valuation * 2) = 3 ^ (-1 + -v.valuation * 2) := by
    rw [zpow_add₀ (by norm_num), zpow_mul, zpow_mul]
    simpa using h
  have := zpow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num) h4
  omega

/-- the norm form of the quaternion algebra is anisotropic -/
theorem anis3 {x y z w : ℚ_[3]} (h : x ^ 2 + y ^ 2 + 3 * z ^ 2 + 3 * w ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨u, hu, hu0⟩ := h1b_sq x y
  obtain ⟨v, hv, hv0⟩ := h1b_sq z w
  have h1 : x ^ 2 + y ^ 2 = -(3 * (z ^ 2 + w ^ 2)) := by linear_combination h
  rw [h1, norm_neg, norm_mul, hv] at hu
  obtain ⟨h2, h3⟩ := h1b_par hu.symm
  exact ⟨(hu0 h2).1, (hu0 h2).2, (hv0 h3).1, (hv0 h3).2⟩

/-- 3 is no square, in homogeneous form -/
theorem sq3 {x y : ℚ_[3]} (h : x ^ 2 = 3 * y ^ 2) : x = 0 ∧ y = 0 :=
  h1b_par (by rw [← norm_pow, h, norm_mul, norm_pow])

/-- -3 is no square, in homogeneous form -/
theorem sqm3 {x y : ℚ_[3]} (h : x ^ 2 = -3 * y ^ 2) : x = 0 ∧ y = 0 :=
  h1b_par (by rw [← norm_pow, h, norm_mul, norm_neg, norm_pow])

/-- -1 is no square, in homogeneous form -/
theorem sqm1 {x y : ℚ_[3]} (h : x ^ 2 = -1 * y ^ 2) : x = 0 ∧ y = 0 := by
  have := anis3 (x := x) (y := y) (z := 0) (w := 0) (by linear_combination h)
  exact ⟨this.1, this.2.1⟩

theorem no_sq3 (x : ℚ_[3]) : x ^ 2 ≠ 3 := fun h => one_ne_zero (sq3 (y := 1) (by rw [h]; ring)).2
theorem no_sqm3 (x : ℚ_[3]) : x ^ 2 ≠ -3 :=
  fun h => one_ne_zero (sqm3 (y := 1) (by rw [h]; ring)).2
theorem no_sqm1 (x : ℚ_[3]) : x ^ 2 ≠ -1 :=
  fun h => one_ne_zero (sqm1 (y := 1) (by rw [h]; ring)).2

/-- the quaternion algebra (-3, -3) over the 3-adic numbers is a division algebra -/
theorem quat_unit (x : ℍ[ℚ_[3],-3,-3]) (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨r, r1⟩ : ∃ r : ℚ_[3], r = x.re ^ 2 + 3 * x.imI ^ 2 + 3 * x.imJ ^ 2 + 9 * x.imK ^ 2 :=
    ⟨_, rfl⟩
  have hr : r ≠ 0 := by
    intro h
    rw [r1] at h
    obtain ⟨h1, h2, h3, h4⟩ := anis3 (x := x.re) (y := 3 * x.imK) (z := x.imI) (w := x.imJ)
      (by linear_combination h)
    apply hx
    ext
    · exact h1
    · exact h3
    · exact h4
    · exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have e1 : x * star x = (r : ℍ[ℚ_[3],-3,-3]) := by
    ext <;> simp <;> (try rw [r1]) <;> ring
  have e2 : star x * x = (r : ℍ[ℚ_[3],-3,-3]) := by
    ext <;> simp <;> (try rw [r1]) <;> ring
  refine ⟨⟨x, r⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, e1, QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hr, QuaternionAlgebra.coe_one]
  · rw [smul_mul_assoc, e2, QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hr, QuaternionAlgebra.coe_one]

/-- the same for parameters that are only propositionally -3 -/
theorem quat_unit' {a b : ℚ_[3]} (ha : a = -3) (hb : b = -3) (x : ℍ[ℚ_[3],a,b]) (hx : x ≠ 0) :
    IsUnit x := by
  subst ha hb
  exact quat_unit x hx

end OMA.E8

namespace OMA.E8.H3
open Quaternion OMA.S_mo_456161 in
theorem main_final :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F L : Type) (_ : Field F) (_ : Field L)
      (_ : Algebra ℚ_[p] F) (_ : FiniteDimensional ℚ_[p] F) (_ : Algebra F L)
      (_ : FiniteDimensional F L),
      Module.finrank F L = 2 ∧
      ∃ (a b : F), a ≠ 0 ∧ b ≠ 0 ∧
        (∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x) ∧
        letI : LieAlgebra F (SplitLie L g2Cartan) := restrictLie F L _
        ∃ S : LieSubalgebra F (SplitLie F e8Cartan),
          IsCoatom S ∧ Nonempty (S ≃ₗ⁅F⁆ (traceZero F a b) × SplitLie L g2Cartan) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (∀ r : ℚ_[3], r ^ 2 ≠ ((3 : ℤ) : ℚ_[3]) + 0 * r) :=
    ⟨fun r h => no_sq3 r (by rw [h]; push_cast; ring)⟩
  exact fin_of' (quat_unit' (by push_cast; ring) (by push_cast; ring))
end OMA.E8.H3

theorem OMA.solution : type_of% @OMA.S_mo_456161.main := OMA.E8.H3.main_final


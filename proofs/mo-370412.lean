import OMAStatements.S_mo_370412
import Mathlib

-- Problem: mo-370412
-- Upstream: https://mathoverflow.net/questions/370412
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_370412
open S_mo_370412

theorem agree (m n : Nat) : S_mo_370412.ack m n = _root_.ack m n := by
  induction m generalizing n with
  | zero => rw [S_mo_370412.ack, ack_zero]
  | succ m ih =>
    induction n with
    | zero => rw [S_mo_370412.ack, ack_succ_zero, ih]
    | succ n hn => rw [S_mo_370412.ack, ack_succ_succ, ih, hn]

theorem coord {k : Nat} (v : Fin k → Nat) (i : Fin k) : v i ≤ sumTuple v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [sumTuple]
    cases i using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ i => exact (ih (tailTuple v) i).trans (Nat.le_add_left _ _)

theorem sumBound {m : Nat} {α : Type} (s : α → Nat) (f : Fin m → α → Nat)
    (h : ∀ i, ∃ r, ∀ v, f i v < _root_.ack r (s v)) :
    ∃ r, ∀ v, sumTuple (fun i => f i v) < _root_.ack r (s v) := by
  induction m with
  | zero => exact ⟨0, fun v => ack_pos 0 (s v)⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    refine ⟨max a b + 3, fun v => ?_⟩
    rw [sumTuple]
    apply lt_of_lt_of_le _ (ack_add_one_sq_lt_ack_add_three (max a b) (s v))
    have hx := (ha v).trans_le (ack_mono_left (s v) (le_max_left a b))
    have hy := (hb v).trans_le (ack_mono_left (s v) (le_max_right a b))
    change f 0 v + sumTuple (fun i : Fin m => f i.succ v) < _
    nlinarith

theorem sc {k : Nat} (x : Nat) (v : Fin k → Nat) :
    sumTuple (consTuple x v) = x + sumTuple v := by
  rw [sumTuple]
  rfl

theorem bound {k : Nat} {f : (Fin k → Nat) → Nat} (h : PrimRec k f) :
    ∃ r, ∀ v, f v < _root_.ack r (sumTuple v) := by
  induction h with
  | zero => exact ⟨0, fun v => ack_pos _ _⟩
  | succ =>
    refine ⟨1, fun v => ?_⟩
    dsimp only
    rw [ack_one, sumTuple]
    omega
  | proj k i => exact ⟨0, fun v => (coord v i).trans_lt (lt_ack_right _ _)⟩
  | @comp k m g fs _ _ hg hf =>
    obtain ⟨a, ha⟩ := hg
    obtain ⟨b, hb⟩ := sumBound sumTuple fs hf
    exact ⟨max a b + 2, fun v => (ha _).trans
      ((ack_strictMono_right a (hb v)).trans (ack_ack_lt_ack_max_add_two a b _))⟩
  | @prec k f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    let r := max a (max b 2 + 2)
    refine ⟨r + 1, fun v => ?_⟩
    rw [sumTuple]
    dsimp only
    generalize tailTuple v = w
    generalize v ⟨0, Nat.zero_lt_succ k⟩ = y
    induction y with
    | zero =>
      rw [primRecAux, zero_add]
      exact (ha w).trans_le (ack_mono_left _ (by unfold r; omega))
    | succ y ih =>
      rw [primRecAux, Nat.succ_add, ack_succ_succ]
      apply lt_trans (hb _)
      rw [sc, sc]
      let z := _root_.ack (r + 1) (y + sumTuple w)
      have hz : y + sumTuple w < z := lt_ack_right _ _
      apply lt_of_le_of_lt _ ((ack_ack_lt_ack_max_add_two b 2 z).trans_le
        (ack_mono_left z (show max b 2 + 2 ≤ r from le_max_right _ _)))
      apply ack_mono_right
      rw [ack_two]
      change primRecAux f g w y < z at ih
      omega

abbrev Bin (c : List Ty) := Term c (.arr .nat (.arr .nat .nat))

def plus {c} : Bin c :=
  .lam (.lam (.recT .nat (.var (.vs .vz)) (.lam (.lam (.succ (.var .vz)))) (.var .vz)))

def times {c} : Bin c :=
  .lam (.lam (.recT .nat .zero
    (.lam (.lam (.app (.app plus (.var .vz)) (.var (.vs (.vs (.vs .vz))))))) (.var .vz)))

def power {c} : Bin c :=
  .lam (.lam (.recT .nat (.succ .zero)
    (.lam (.lam (.app (.app times (.var .vz)) (.var (.vs (.vs (.vs .vz))))))) (.var .vz)))

def big {c} : Bin c :=
  .lam (.recT (.arr .nat .nat) (.lam (.succ (.var .vz)))
    (.lam (.lam (.lam (.recT .nat (.app (.var (.vs .vz)) (.succ .zero))
      (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)))) (.var .vz)))))
    (.var .vz))

def diag : Term [] (.arr .nat .nat) :=
  .lam (.app (.app big (.var .vz)) (.var .vz))

theorem ep {c} (e : Env c) (x y : Nat) : eval plus e x y = x + y := by
  simp only [plus, eval, lookupEnv]
  induction y <;> simp_all [natRec, Nat.add_assoc]

theorem et {c} (e : Env c) (x y : Nat) : eval times e x y = x * y := by
  simp only [times, eval, lookupEnv, ep]
  induction y <;> simp_all [natRec, Nat.mul_succ]

theorem ew {c} (e : Env c) (x y : Nat) : eval power e x y = x ^ y := by
  simp only [power, eval, lookupEnv, et]
  induction y <;> simp_all [natRec, pow_succ]

theorem eb {c} (e : Env c) (x y : Nat) : eval big e x y = S_mo_370412.ack x y := by
  simp only [big, eval, lookupEnv]
  induction x generalizing y with
  | zero => simp [natRec, S_mo_370412.ack]
  | succ x ih =>
    rw [natRec]
    induction y with
    | zero => rw [natRec, ih, S_mo_370412.ack]
    | succ y hy => rw [natRec, hy, ih, S_mo_370412.ack]

theorem ed (n : Nat) : eval diag .nil n = S_mo_370412.ack n n := by
  simp only [diag, eval, lookupEnv, eb]

end OMA.Aux_mo_370412

open OMA.S_mo_370412 OMA.Aux_mo_370412

theorem OMA.solution : type_of% @OMA.S_mo_370412.main := by
  have hd : InFragment 1 diag := by simp [diag, big, InFragment, tyRank]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨plus, ?_, ep .nil⟩, ⟨times, ?_, et .nil⟩,
    ⟨power, ?_, ew .nil⟩⟩, ⟨⟨big, ?_, eb .nil⟩, ⟨diag, hd, ed⟩⟩,
    ?_, ⟨diag, hd, ?_⟩⟩
  · intro ctx a n m t ht hnm
    induction t <;> simp_all only [InFragment] <;> grind
  · intros
    simp only [eval]
  · intros
    simp only [eval, natRec, and_self]
  · simp [plus, InFragment, tyRank]
  · simp [times, plus, InFragment, tyRank]
  · simp [power, times, plus, InFragment, tyRank]
  · simp [big, InFragment, tyRank]
  · intro k f h
    obtain ⟨m, hm⟩ := bound h
    exact ⟨m, fun v => by rw [agree]; exact hm v⟩
  · intro h
    obtain ⟨m, hm⟩ := bound h
    have bad := hm (fun _ => m)
    simp [ed, agree, sumTuple] at bad

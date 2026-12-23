import OMAStatements.S_mo_376499
import Mathlib

-- Problem: mo-376499
-- Upstream: https://mathoverflow.net/questions/376499
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_376499
open OMA.S_mo_376499
noncomputable section

structure Rot where
  c : ℝ
  s : ℝ
  unit : c^2 + s^2 = 1

theorem rotInf : Infinite Rot := by
  let f : ℝ → Rot := fun t =>
    ⟨1 / Real.sqrt (1 + t^2), t / Real.sqrt (1 + t^2), by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), ← add_div, one_pow,
        div_self (by positivity)]⟩
  have h (t : ℝ) : (f t).s / (f t).c = t := by
    change t / Real.sqrt (1 + t^2) / (1 / Real.sqrt (1 + t^2)) = t
    have hp : 0 < Real.sqrt (1 + t^2) := by positivity
    field_simp
  exact Infinite.of_injective f fun a b e => by rw [← h a, e, h]

variable {d : ℕ}
abbrev V (d : ℕ) := Fin (d+1+1) → ℝ
abbrev P (d : ℕ) := SpherePoint (d+1)
def pack (a b : ℝ) (z : Fin d → ℝ) : V d :=
  Fin.cons a (Fin.cons b z)

def act (r : Rot) (u : Fin d → Bool) (x : V d) : V d :=
  pack (r.c * x 0 - r.s * x (Fin.succ 0))
    (r.s * x 0 + r.c * x (Fin.succ 0))
    (fun i => if u i then -x i.succ.succ else x i.succ.succ)

theorem dot (r : Rot) (u : Fin d → Bool) (x y : V d) :
    ∑ i, act r u x i * act r u y i = ∑ i, x i * y i := by
  simp only [Fin.sum_univ_succ, act, pack, Fin.cons_zero, Fin.cons_succ]
  have h (i : Fin d) : (if u i then -x i.succ.succ else x i.succ.succ) *
      (if u i then -y i.succ.succ else y i.succ.succ) = x i.succ.succ * y i.succ.succ := by
    split <;> simp
  simp only [h]
  linear_combination (x 0 * y 0 + x (Fin.succ 0) * y (Fin.succ 0)) * r.unit

def move (r : Rot) (u : Fin d → Bool) (x : P d) : P d :=
  ⟨act r u x.val, by simpa only [sq] using
    (dot r u x.val x.val).trans (by simpa only [sq] using x.property)⟩

def rev (r : Rot) : Rot := ⟨r.c, -r.s, by simpa using r.unit⟩

theorem back (r : Rot) (u : Fin d → Bool) (x : P d) :
    move (rev r) u (move r u x) = x := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp only [move, act, pack, rev, Fin.cons_zero, Fin.cons_succ]
    linear_combination x.val 0 * r.unit
  · simp only [move, act, pack, rev, Fin.cons_zero, Fin.cons_succ]
    linear_combination x.val (Fin.succ 0) * r.unit
  · simp only [move, act, pack, Fin.cons_succ]
    split <;> simp

theorem forth (r : Rot) (u : Fin d → Bool) (x : P d) :
    move r u (move (rev r) u x) = x := by
  have e : rev (rev r) = r := by cases r; simp [rev]
  simpa only [e] using back (rev r) u x

def east : Rot := ⟨1,0,by norm_num⟩
def north : Rot := ⟨0,1,by norm_num⟩
def west : Rot := ⟨-1,0,by norm_num⟩
def south : Rot := ⟨0,-1,by norm_num⟩

def good (a b : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ (a = 0 → b = 0)

def base : Finset Rot := by
  classical
  exact [east,north,west,south].toFinset

theorem cover (a b : ℝ) : ∃ r ∈ base,
    good (r.c * a - -r.s * b) (-r.s * a + r.c * b) := by
  classical
  by_cases h : 0 < a ∧ 0 ≤ b
  · exact ⟨east, by simp [base], by simp [east, good]; grind⟩
  by_cases j : 0 < b ∧ a ≤ 0
  · exact ⟨north, by simp [base], by simp [north, good]; grind⟩
  by_cases k : a < 0 ∧ b ≤ 0
  · exact ⟨west, by simp [base], by simp [west, good]; grind⟩
  exact ⟨south, by simp [base], by simp [south, good]; grind⟩

def tile (x : P d) := RightAngledSimplex (d+1) x ∧
  (x.val 0 = 0 → x.val (Fin.succ 0) = 0)

theorem covered (x : P d) : ∃ r ∈ base, ∃ u : Fin d → Bool,
    tile (move (rev r) u x) := by
  obtain ⟨r, hr, h⟩ := cover (x.val 0) (x.val (Fin.succ 0))
  let u : Fin d → Bool := fun i => decide (x.val i.succ.succ < 0)
  refine ⟨r, hr, u, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact h.1
    · exact h.2.1
    · simp only [move, act, pack, Fin.cons_succ, u, decide_eq_true_eq]
      split <;> linarith
  · exact h.2.2

def point (d : ℕ) : P d :=
  ⟨fun _ => 1 / Real.sqrt ((d : ℝ) + 1 + 1), by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, div_pow]
    rw [Real.sq_sqrt (by positivity)]
    field_simp⟩

theorem strict (d : ℕ) : IsStrictSubSimplexTile (d+1) tile (fun x => x = point d) := by
  refine ⟨?_, ⟨_, rfl⟩, fun _ h => h.1, ?_⟩
  · rintro _ rfl
    have hp (i) : 0 < (point d).val i := by unfold point; dsimp; positivity
    exact ⟨fun i => (hp i).le, fun h => ((hp 0).ne' h).elim⟩
  · let v : P d := ⟨pack 0 1 (fun _ => 0), by simp [Fin.sum_univ_succ, pack]⟩
    refine ⟨v, ?_, fun h => one_ne_zero (h.2 rfl)⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [v, pack]

theorem distinct {r t : Rot} {u v : Fin d → Bool}
    (h : move r u (point d) = move t v (point d)) : r = t ∧ u = v := by
  let a := 1 / Real.sqrt ((d : ℝ) + 1 + 1)
  have ha : 0 < a := by unfold a; positivity
  have eq (i) := congrArg (fun x : P d => x.val i) h
  have e : r.c * a - r.s * a = t.c * a - t.s * a := eq 0
  have f : r.s * a + r.c * a = t.s * a + t.c * a := eq (Fin.succ 0)
  constructor
  · have ec : r.c = t.c := mul_right_cancel₀ ha.ne' (by linarith)
    have es : r.s = t.s := mul_right_cancel₀ ha.ne' (by linarith)
    cases r
    cases t
    congr
  · funext i
    have g : (if u i then -a else a) = (if v i then -a else a) := eq i.succ.succ
    cases hu : u i <;> cases hv : v i <;> first | rfl | (simp [hu, hv] at g; linarith)

theorem build (d m : ℕ) (hm : 5 ≤ m) : HasIsometricTiling (d+1) (2^d * m) := by
  classical
  let _ := rotInf
  have hb : base.card ≤ m := by
    exact (List.toFinset_card_le [east,north,west,south]).trans (by simp; omega)
  obtain ⟨s, hs, hc⟩ := Infinite.exists_superset_card_eq base m hb
  let e : Fin (2^d * m) ≃ ((Fin d → Bool) × ↥s) :=
    Fintype.equivOfCardEq (by simp [hc])
  refine ⟨tile, fun x => x = point d, fun k => move (e k).2.val (e k).1,
    strict d, ?_, ?_, ?_⟩
  · intro k
    exact ⟨⟨Function.LeftInverse.injective (back _ _),
      Function.RightInverse.surjective (forth _ _)⟩, fun x y => dot _ _ x.val y.val⟩
  · intro x
    obtain ⟨r, hr, u, ht⟩ := covered x
    obtain ⟨k, hk⟩ := e.surjective (u, ⟨r, hs hr⟩)
    exact ⟨k, _, ht, by dsimp only; rw [hk]; exact forth r u x⟩
  · rintro k l h _ _ rfl rfl he
    obtain ⟨hr, hu⟩ := distinct he
    exact h (e.injective (Prod.ext hu (Subtype.ext hr)))

end
end OMA.Aux_mo_376499

theorem OMA.solution : type_of% @OMA.S_mo_376499.main := by
  have h : ∀ n m : ℕ, 1 ≤ n → 5 ≤ m →
      OMA.S_mo_376499.HasIsometricTiling n (2 ^ (n - 1) * m) := by
    rintro (_ | d) m hn hm
    · omega
    · exact OMA.Aux_mo_376499.build d m hm
  refine ⟨h, fun m hm => h 4 m (by decide) hm, ?_⟩
  intro n B hn
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (B + 5)
  exact ⟨p, _, prime, by omega, dvd_mul_left p _, h n p hn (by omega)⟩

import FormalConjectures.Wikipedia.SquarePacking

namespace P

def R : Fin 3 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 1)
  | 1 => (178313, 148584, 232105)
  | 2 => (103415, 139128, 173353)

def oi (i : Fin 17) : Fin 3 :=
  if i.1 < 6 then 1 else if i.1 = 6 then 2 else 0

abbrev O (i : Fin 17) := R (oi i)

def pos (i : Fin 17) : ℤ × ℤ :=
  if i.1 < 6 then
    let p := [(64016, 200002), (149271, 140875), (223126, 72249)].getD (i.1 / 2) (0, 0)
    if i.1 % 2 = 0 then p else (p.1 + 73185, p.2 + 68385)
  else
    let s := 100000; let b := 367560
    [(334813, 267298), (0, 0), (s, 0), (0, s), (0, b), (b, 0),
     (b - s, 0), (b, s), (b, b), (184736, b), (b, 211350)].getD (i.1 - 6) (0, 0)

def ax (r : Fin 3) (b : Bool) : ℤ × ℤ :=
  if b then ((R r).1, (R r).2.1) else (-(R r).2.1, (R r).1)

def bd (i : Fin 17) (n : ℤ × ℤ) : ℤ × ℤ :=
  let r := O i; let p := pos i
  let a := n.1 * r.1 + n.2 * r.2.1; let b := -n.1 * r.2.1 + n.2 * r.1
  let t := r.2.2 * (n.1 * p.1 + n.2 * p.2)
  (t + 100000 * (min a 0 + min b 0), t + 100000 * (max a 0 + max b 0))

lemma sqU : ∀ r : Fin 3, (R r).1 ^ 2 + (R r).2.1 ^ 2 = (R r).2.2 ^ 2 ∧ 0 < (R r).2.2 := by decide

lemma inA : ∀ i : Fin 17, ∀ b : Bool,
    0 ≤ (bd i (ax 0 b)).1 ∧ (bd i (ax 0 b)).2 ≤ 467560 * (O i).2.2 := by decide

lemma sepA : ∀ i j : Fin 17, i < j → ∃ r : Fin 3, ∃ b : Bool,
    (O j).2.2 * (bd i (ax r b)).2 ≤ (O i).2.2 * (bd j (ax r b)).1 ∨
    (O i).2.2 * (bd j (ax r b)).2 ≤ (O j).2.2 * (bd i (ax r b)).1 := by decide

end P

open EuclideanGeometry SquarePacking P in
theorem OMA.solution : type_of% @SquarePacking.seventeen_square_packing_in_square_bound := by
  have hR (r : Fin 3) : ((R r).1 : ℝ) ^ 2 + ((R r).2.1 : ℝ) ^ 2 = ((R r).2.2 : ℝ) ^ 2 ∧
      (0 : ℝ) < (R r).2.2 := by exact_mod_cast sqU r
  let dot (n : ℤ × ℤ) (z : ℝ²) : ℝ := n.1 * z 0 + n.2 * z 1
  let mkE (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) : ℝ² ≃ᵢ ℝ² := {
    toFun p := !₂[x + c * p 0 - s * p 1, y + s * p 0 + c * p 1]
    invFun q := !₂[c * (q 0 - x) + s * (q 1 - y), -s * (q 0 - x) + c * (q 1 - y)]
    left_inv p := by
      ext r; fin_cases r
      · dsimp; linear_combination p 0 * h
      · dsimp; linear_combination p 1 * h
    right_inv q := by
      ext r; fin_cases r
      · dsimp; linear_combination (q 0 - x) * h
      · dsimp; linear_combination (q 1 - y) * h
    isometry_toFun := Isometry.of_dist_eq fun a b => by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
      linear_combination ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) * h }
  let emb (i : Fin 17) : ℝ² ≃ᵢ ℝ² :=
    mkE ((O i).1 / (O i).2.2) ((O i).2.1 / (O i).2.2) ((pos i).1 / 100000) ((pos i).2 / 100000) (by
      have ⟨h1, h2⟩ := hR (oi i); have := h2.ne'; field_simp; exact h1)
  have hBox {a b u v : ℝ} (hab : 0 < a ^ 2 + b ^ 2) (h0 : 0 < u) (h1 : u < 1) (g0 : 0 < v) (g1 : v < 1) :
      min a 0 + min b 0 < a * u + b * v ∧ a * u + b * v < max a 0 + max b 0 := by
    have f {x t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
        min x 0 ≤ x * t ∧ x * t ≤ max x 0 ∧ (x ≠ 0 → min x 0 < x * t ∧ x * t < max x 0) := by
      rcases lt_trichotomy x 0 with h | rfl | h <;>
        [rw [min_eq_left h.le, max_eq_right h.le]; simp; rw [min_eq_right h.le, max_eq_left h.le]] <;>
        refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> nlinarith
    have ⟨a1, a2, a3⟩ := f h0 h1 (x := a); have ⟨b1, b2, b3⟩ := f g0 g1 (x := b)
    by_cases ha : a = 0
    · obtain ⟨_, _⟩ := b3 (by rintro rfl; subst ha; norm_num at hab); exact ⟨by linarith, by linarith⟩
    · obtain ⟨_, _⟩ := a3 ha; exact ⟨by linarith, by linarith⟩
  have hProj (i : Fin 17) (r : Fin 3) (b : Bool) {p : ℝ²} (hp : p ∈ UnitSquare) :
      let v := 100000 * ((O i).2.2 : ℝ) * dot (ax r b) (emb i p)
      ((bd i (ax r b)).1 : ℝ) < v ∧ v < ((bd i (ax r b)).2 : ℝ) := by
    obtain ⟨h0, h1, g0, g1⟩ := hp
    have ⟨hi1, hi2⟩ := hR (oi i); have ⟨hr1, hr2⟩ := hR r
    set n := ax r b with hn_def
    have hn : 0 < (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 := by
      rw [hn_def]; cases b <;> dsimp [ax] <;> push_cast <;> nlinarith
    let a : ℝ := n.1 * (O i).1 + n.2 * (O i).2.1
    let bb : ℝ := -n.1 * (O i).2.1 + n.2 * (O i).1
    have hab : 0 < a ^ 2 + bb ^ 2 := by
      have hid : a ^ 2 + bb ^ 2 = ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) *
          (((O i).1 : ℝ) ^ 2 + ((O i).2.1 : ℝ) ^ 2) := by dsimp [a, bb]; ring
      nlinarith [sq_pos_of_pos hi2]
    have ⟨hb1, hb2⟩ := hBox hab h0 h1 g0 g1
    have heq : 100000 * ((O i).2.2 : ℝ) * dot n (emb i p) =
        (O i).2.2 * (n.1 * (pos i).1 + n.2 * (pos i).2) + 100000 * (a * p 0 + bb * p 1) := by
      have := hi2.ne'; dsimp [dot, emb, mkE, a, bb]; field_simp; ring
    dsimp [bd]; push_cast; rw [heq]; exact ⟨by linarith, by linarith⟩
  have hDisj {i j : Fin 17} (hij : i < j) : Disjoint (emb i '' UnitSquare) (emb j '' UnitSquare) := by
    obtain ⟨r, b, hsep⟩ := sepA i j hij
    have hsep' : ((O j).2.2 : ℝ) * (bd i (ax r b)).2 ≤ (O i).2.2 * (bd j (ax r b)).1 ∨
        ((O i).2.2 : ℝ) * (bd j (ax r b)).2 ≤ (O j).2.2 * (bd i (ax r b)).1 := by exact_mod_cast hsep
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
    have ⟨hi1, hi2⟩ := hProj i r b hp; have ⟨hj1, hj2⟩ := hProj j r b hq
    rw [hEq] at hj1 hj2; have := (hR (oi i)).2; have := (hR (oi j)).2
    rcases hsep' with h | h <;> nlinarith
  refine ⟨⟨emb, fun i j hij => (lt_or_gt_of_ne hij).elim hDisj fun h => (hDisj h).symm, fun i => ?_⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  have hC (b : Bool) : (0 : ℝ) ≤ (bd i (ax 0 b)).1 ∧ ((bd i (ax 0 b)).2 : ℝ) ≤ 467560 * (O i).2.2 := by
    exact_mod_cast inA i b
  have ⟨hxL, hxU⟩ := hProj i 0 true hp; have ⟨hyL, hyU⟩ := hProj i 0 false hp
  have e1 : dot (ax 0 true) (emb i p) = emb i p 0 := by simp [dot, ax, R]
  have e2 : dot (ax 0 false) (emb i p) = emb i p 1 := by simp [dot, ax, R]
  rw [e1] at hxL hxU; rw [e2] at hyL hyU
  have ⟨hx0, hx1⟩ := hC true; have ⟨hy0, hy1⟩ := hC false
  have : (0 : ℝ) < (O i).2.2 := (hR (oi i)).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

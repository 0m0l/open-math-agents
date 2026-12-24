import OMAReductions.R_bb6_integer_map_96_R1

namespace OMA.P_bb6_integer_map_96_R1_H1

open OMA.S_bb6_integer_map_96
open OMA.R_bb6_integer_map_96_R1

def f (o : Option Cfg) : Option Cfg := o.bind step

lemma f_add (m n : ℕ) (x : Option Cfg) : f^[m + n] x = f^[n] (f^[m] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma rep01_snoc (k : ℕ) (L : List Symbol) :
    (List.replicate k [Symbol.s0, Symbol.s1]).flatten ++ (.s0 :: .s1 :: L) =
      (List.replicate (k + 1) [Symbol.s0, Symbol.s1]).flatten ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

lemma sweep_left (b : ℕ) (L R : List Symbol) :
    f^[2 * b] (some ⟨.A, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++ L, .s1, R⟩) =
      some ⟨.A, L, .s1, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++ R⟩ := by
  induction b generalizing R with
  | zero => rfl
  | succ b ih =>
    have hstep : f^[2] (some ⟨.A, .s0 :: .s1 :: ((List.replicate b [Symbol.s0, Symbol.s1]).flatten ++ L), .s1, R⟩) =
        some ⟨.A, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++ L, .s1, .s0 :: .s1 :: R⟩ := rfl
    have hrew : 2 * (b + 1) = 2 + 2 * b := by omega
    rw [hrew, f_add]
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rw [hstep, ih (.s0 :: .s1 :: R), rep01_snoc]
    rfl

lemma sweep_right (k : ℕ) (L R : List Symbol) :
    f^[2 * (k + 1)] (some ⟨.A, L, .s0, .s1 :: ((List.replicate k [Symbol.s0, Symbol.s1]).flatten ++ R)⟩) =
      some ⟨.A, (List.replicate (k + 1) [Symbol.s0, Symbol.s1]).flatten ++ L, R.headD .s0, R.tail⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have hstep : f^[2] (some ⟨.A, L, .s0, .s1 :: .s0 :: .s1 :: ((List.replicate k [Symbol.s0, Symbol.s1]).flatten ++ R)⟩) =
        some ⟨.A, .s0 :: .s1 :: L, .s0, .s1 :: ((List.replicate k [Symbol.s0, Symbol.s1]).flatten ++ R)⟩ := rfl
    have hrew : 2 * (k + 1 + 1) = 2 + 2 * (k + 1) := by omega
    rw [hrew, f_add]
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rw [hstep, ih (.s0 :: .s1 :: L), rep01_snoc]
    rfl

end OMA.P_bb6_integer_map_96_R1_H1

open OMA.S_bb6_integer_map_96 OMA.R_bb6_integer_map_96_R1 OMA.P_bb6_integer_map_96_R1_H1 in
theorem OMA.solution : OMA.R_bb6_integer_map_96_R1.H1 := by
  intro c hc a b d i j
  refine ⟨4 * b + 5, by omega, ?_⟩
  change f^[4 * b + 5] (some (c (a + 3) b (d + 1) i j)) = some (c a (b + 2) d i j)
  rw [hc, hc]
  simp only [List.append_assoc]
  have hL : List.replicate (a + 3) Symbol.s1 ++ List.replicate i Symbol.s0 =
      .s1 :: .s1 :: .s1 :: (List.replicate a Symbol.s1 ++ List.replicate i Symbol.s0) := by
    simp [List.replicate_succ]
  have hR_head : (List.replicate (d + 1) Symbol.s1 ++ List.replicate j Symbol.s0).headD .s0 = .s1 := by
    simp [List.replicate_succ]
  have hR_tail : (List.replicate (d + 1) Symbol.s1 ++ List.replicate j Symbol.s0).tail =
      List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0 := by
    simp [List.replicate_succ]
  rw [hL, hR_head, hR_tail]
  have hsplit : 4 * b + 5 = 2 * b + 3 + 2 * (b + 1) := by omega
  rw [hsplit, f_add, f_add, sweep_left]
  have hturn : f^[3] (some ⟨.A, .s1 :: .s1 :: .s1 :: (List.replicate a Symbol.s1 ++ List.replicate i Symbol.s0),
      .s1, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++ (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0)⟩) =
      some ⟨.A, .s0 :: .s1 :: (List.replicate a Symbol.s1 ++ List.replicate i Symbol.s0),
      .s0, .s1 :: ((List.replicate b [Symbol.s0, Symbol.s1]).flatten ++ (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0))⟩ := rfl
  rw [hturn, sweep_right, rep01_snoc]

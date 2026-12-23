import OMAStatements.S_mo_468881

open OMA.S_mo_468881

namespace OMA.P_mo_468881

/-! ### Part 1: Fundamental Integer & Slope Inequalities -/

private theorem natAbs_add_le (a b : Int) :
    Int.natAbs (a + b) ≤ Int.natAbs a + Int.natAbs b := by omega

private theorem natAbs_sub_le (a b c : Int) :
    Int.natAbs (a - c) ≤ Int.natAbs (a - b) + Int.natAbs (b - c) := by omega

private theorem natAbs_mul_nat (k : Nat) (x : Int) :
    Int.natAbs ((k : Int) * x) = k * Int.natAbs x := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]

private theorem slope_zero (f : Slope) : Int.natAbs (f.val 0) ≤ f.bound := by
  have h := f.defect 0 0
  simp only [Int.add_zero] at h
  have heq : f.val 0 - f.val 0 - f.val 0 = -f.val 0 := by omega
  rw [heq, Int.natAbs_neg] at h
  exact h

private theorem slope_neg (f : Slope) (p : Int) :
    Int.natAbs (f.val (-p) + f.val p) ≤ 2 * f.bound := by
  have h1 := f.defect p (-p)
  have h0 := slope_zero f
  have heq : p + -p = 0 := by omega
  rw [heq] at h1
  omega

private theorem slope_mul_nat_pos (f : Slope) :
    ∀ (k : Nat) (a : Int), k ≥ 1 →
      Int.natAbs (f.val ((k : Int) * a) - (k : Int) * f.val a) ≤ (k - 1) * f.bound
  | 0, _, hk => by omega
  | 1, a, _ => by
      rw [Int.natCast_one, Int.one_mul, Int.one_mul, Int.sub_self]
      simp
  | k + 2, a, _ => by
      have ih := slope_mul_nat_pos f (k + 1) a (by omega)
      have hd := f.defect ((k + 1 : Nat) * a) a
      have harg : ((k + 2 : Nat) : Int) * a = ((k + 1 : Nat) : Int) * a + a := by
        have h1 : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
        rw [h1, Int.add_mul, Int.one_mul]
      have hlin : ((k + 2 : Nat) : Int) * f.val a = ((k + 1 : Nat) : Int) * f.val a + f.val a := by
        have h1 : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
        rw [h1, Int.add_mul, Int.one_mul]
      rw [harg, hlin]
      have hsplit : f.val (((k + 1 : Nat) : Int) * a + a) - (((k + 1 : Nat) : Int) * f.val a + f.val a) =
          (f.val (((k + 1 : Nat) : Int) * a + a) - f.val (((k + 1 : Nat) : Int) * a) - f.val a) +
          (f.val (((k + 1 : Nat) : Int) * a) - ((k + 1 : Nat) : Int) * f.val a) := by omega
      rw [hsplit]
      have htri := natAbs_add_le
        (f.val (((k + 1 : Nat) : Int) * a + a) - f.val (((k + 1 : Nat) : Int) * a) - f.val a)
        (f.val (((k + 1 : Nat) : Int) * a) - ((k + 1 : Nat) : Int) * f.val a)
      have hsum : f.bound + (k + 1 - 1) * f.bound = (k + 2 - 1) * f.bound := by
        have : k + 1 - 1 = k := by omega
        have : k + 2 - 1 = k + 1 := by omega
        rw [‹k + 1 - 1 = k›, ‹k + 2 - 1 = k + 1›, Nat.succ_mul, Nat.add_comm]
      omega

/-- Fundamental Arthan ratio-Cauchy inequality for slopes (Clause 2). -/
private theorem slope_ratio_nat (f : Slope) (m n : Nat) :
    Int.natAbs ((n : Int) * f.val (m : Int) - (m : Int) * f.val (n : Int)) ≤ (m + n) * f.bound := by
  rcases Decidable.em (m = 0) with hm | hm
  · subst hm
    have h0 := slope_zero f
    simp only [Int.natCast_zero, Int.zero_mul, Int.sub_zero, natAbs_mul_nat, Nat.zero_add]
    exact Nat.mul_le_mul_left n h0
  · rcases Decidable.em (n = 0) with hn | hn
    · subst hn
      have h0 := slope_zero f
      simp only [Int.natCast_zero, Int.zero_mul, Int.zero_sub, Int.natAbs_neg, natAbs_mul_nat, Nat.add_zero]
      exact Nat.mul_le_mul_left m h0
    · have h1 := slope_mul_nat_pos f n (m : Int) (by omega)
      have h2 := slope_mul_nat_pos f m (n : Int) (by omega)
      have hcomm : (n : Int) * (m : Int) = (m : Int) * (n : Int) := Int.mul_comm _ _
      rw [hcomm] at h1
      have hsplit : (n : Int) * f.val (m : Int) - (m : Int) * f.val (n : Int) =
          -(f.val ((m : Int) * (n : Int)) - (n : Int) * f.val (m : Int)) +
          (f.val ((m : Int) * (n : Int)) - (m : Int) * f.val (n : Int)) := by omega
      rw [hsplit]
      have htri := natAbs_add_le
        (-(f.val ((m : Int) * (n : Int)) - (n : Int) * f.val (m : Int)))
        (f.val ((m : Int) * (n : Int)) - (m : Int) * f.val (n : Int))
      rw [Int.natAbs_neg] at htri
      have hle : (n - 1) * f.bound + (m - 1) * f.bound ≤ (m + n) * f.bound := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right f.bound (by omega)
      omega

private theorem slope_linear_nat (f : Slope) (k : Nat) :
    Int.natAbs (f.val (k : Int)) ≤ k * (Int.natAbs (f.val 1) + f.bound) + f.bound := by
  rcases Decidable.em (k = 0) with hk | hk
  · subst hk; simpa using slope_zero f
  · have h := slope_mul_nat_pos f k 1 (by omega)
    rw [Int.mul_one] at h
    have hsplit : f.val (k : Int) = (f.val (k : Int) - (k : Int) * f.val 1) + (k : Int) * f.val 1 := by
      omega
    rw [hsplit]
    have htri := natAbs_add_le (f.val (k : Int) - (k : Int) * f.val 1) ((k : Int) * f.val 1)
    rw [natAbs_mul_nat] at htri
    have h1 : (k - 1) * f.bound ≤ k * f.bound := Nat.mul_le_mul_right f.bound (by omega)
    rw [Nat.mul_add]
    omega

private theorem slope_linear_bound (f : Slope) (p : Int) :
    Int.natAbs (f.val p) ≤ Int.natAbs p * (Int.natAbs (f.val 1) + f.bound) + 3 * f.bound := by
  rcases Decidable.em (0 ≤ p) with hp | hp
  · have hEq : p = (Int.natAbs p : Int) := by omega
    have h := slope_linear_nat f (Int.natAbs p)
    rw [← hEq] at h
    omega
  · have hEq : -p = (Int.natAbs p : Int) := by omega
    have h1 := slope_linear_nat f (Int.natAbs p)
    rw [← hEq] at h1
    have hneg := slope_neg f p
    omega

private theorem slope_sub_bound (f : Slope) (a b : Int) :
    Int.natAbs (f.val a - f.val b) ≤
      Int.natAbs (a - b) * (Int.natAbs (f.val 1) + f.bound) + 4 * f.bound := by
  have hd := f.defect (a - b) b
  have harg : (a - b) + b = a := by omega
  rw [harg] at hd
  have hlin := slope_linear_bound f (a - b)
  omega

private theorem slope_ratio_int (f : Slope) (m : Int) (k : Nat) :
    Int.natAbs ((k : Int) * f.val m - m * f.val (k : Int)) ≤
      (Int.natAbs m + 3 * k) * f.bound := by
  rcases Decidable.em (0 ≤ m) with hm | hm
  · have hEq : m = (Int.natAbs m : Int) := by omega
    have h := slope_ratio_nat f (Int.natAbs m) k
    rw [← hEq] at h
    have hle : (Int.natAbs m + k) * f.bound ≤ (Int.natAbs m + 3 * k) * f.bound :=
      Nat.mul_le_mul_right f.bound (by omega)
    omega
  · have hEq : -m = (Int.natAbs m : Int) := by omega
    have h := slope_ratio_nat f (Int.natAbs m) k
    rw [← hEq] at h
    have hneg := slope_neg f m
    have hmul : Int.natAbs ((k : Int) * (f.val (-m) + f.val m)) ≤ k * (2 * f.bound) := by
      rw [natAbs_mul_nat]
      exact Nat.mul_le_mul_left k hneg
    have hsplit : (k : Int) * f.val m - m * f.val (k : Int) =
        (k : Int) * (f.val (-m) + f.val m) - ((k : Int) * f.val (-m) - (-m) * f.val (k : Int)) := by
      have : (-m) * f.val (k : Int) = -(m * f.val (k : Int)) := Int.neg_mul m _
      have : (k : Int) * (f.val (-m) + f.val m) = (k : Int) * f.val (-m) + (k : Int) * f.val m :=
        Int.mul_add _ _ _
      omega
    rw [hsplit]
    have hle : k * (2 * f.bound) + (Int.natAbs m + k) * f.bound = (Int.natAbs m + 3 * k) * f.bound := by
      have h1 : k * (2 * f.bound) = (2 * k) * f.bound := by
        rw [← Nat.mul_assoc, Nat.mul_comm k 2]
      rw [h1, ← Nat.add_mul]
      congr 1; omega
    omega

/-! ### Part 2: Clause (4) — Composition of Slopes and Commutativity -/

private theorem comp_is_slope (f g : Slope) :
    ∃ C : Nat, ∀ p q : Int,
      Int.natAbs (f.val (g.val (p + q)) - f.val (g.val p) - f.val (g.val q)) ≤ C := by
  refine ⟨g.bound * (Int.natAbs (f.val 1) + f.bound) + 5 * f.bound, fun p q => ?_⟩
  have h1 := slope_sub_bound f (g.val (p + q)) (g.val p + g.val q)
  have h2 := f.defect (g.val p) (g.val q)
  have hg := g.defect p q
  have hsub : Int.natAbs (g.val (p + q) - (g.val p + g.val q)) ≤ g.bound := by
    have heq : g.val (p + q) - (g.val p + g.val q) = g.val (p + q) - g.val p - g.val q := by omega
    rw [heq]; exact hg
  have h1' : Int.natAbs (f.val (g.val (p + q)) - f.val (g.val p + g.val q)) ≤
      g.bound * (Int.natAbs (f.val 1) + f.bound) + 4 * f.bound := by
    have hm := Nat.mul_le_mul_right (Int.natAbs (f.val 1) + f.bound) hsub
    omega
  omega

private theorem comp_respects_equiv (f g f' g' : Slope)
    (hf : SlopeEquiv f f') (hg : SlopeEquiv g g') :
    ∃ B : Nat, ∀ p : Int, Int.natAbs (f.val (g.val p) - f'.val (g'.val p)) ≤ B := by
  rcases hf with ⟨Bf, hBf⟩
  rcases hg with ⟨Bg, hBg⟩
  refine ⟨Bg * (Int.natAbs (f.val 1) + f.bound) + 4 * f.bound + Bf, fun p => ?_⟩
  have h1 := slope_sub_bound f (g.val p) (g'.val p)
  have h2 := hBf (g'.val p)
  have h3 := hBg p
  have hm := Nat.mul_le_mul_right (Int.natAbs (f.val 1) + f.bound) h3
  omega

private theorem nat_le_of_mul_le_add {a b k r : Nat} (hk : r < k) (h : k * a ≤ k * b + r) :
    a ≤ b := by
  rcases Decidable.em (a ≤ b) with hab | hab
  · exact hab
  · have h1 : b + 1 ≤ a := by omega
    have h2 : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- Arthan's commutativity theorem for Eudoxus multiplication: `f ∘ g ∼ g ∘ f`. -/
private theorem comp_comm (f g : Slope) :
    ∃ B : Nat, ∀ p : Int, Int.natAbs (f.val (g.val p) - g.val (f.val p)) ≤ B := by
  let M : Nat := Int.natAbs (f.val 1) + f.bound + 3 * f.bound
  let N : Nat := Int.natAbs (g.val 1) + g.bound + 3 * g.bound
  let B0 : Nat := 3 * f.bound + 3 * g.bound + 3 * N * f.bound + 3 * M * g.bound
  let B : Nat := B0 + Int.natAbs (f.val (g.val 0) - g.val (f.val 0))
  refine ⟨B, fun p => ?_⟩
  rcases Decidable.em (p = 0) with hp | hp
  · subst hp; omega
  · have hp_pos : 0 < Int.natAbs p := by omega
    have hgp : Int.natAbs (g.val p) ≤ Int.natAbs p * N := by
      have h := slope_linear_bound g p
      have h3 : 3 * g.bound ≤ Int.natAbs p * (3 * g.bound) := by
        calc 3 * g.bound = 1 * (3 * g.bound) := (Nat.one_mul _).symm
          _ ≤ Int.natAbs p * (3 * g.bound) := Nat.mul_le_mul_right _ hp_pos
      have : Int.natAbs p * N = Int.natAbs p * (Int.natAbs (g.val 1) + g.bound) + Int.natAbs p * (3 * g.bound) :=
        Nat.mul_add _ _ _
      omega
    have hfp : Int.natAbs (f.val p) ≤ Int.natAbs p * M := by
      have h := slope_linear_bound f p
      have h3 : 3 * f.bound ≤ Int.natAbs p * (3 * f.bound) := by
        calc 3 * f.bound = 1 * (3 * f.bound) := (Nat.one_mul _).symm
          _ ≤ Int.natAbs p * (3 * f.bound) := Nat.mul_le_mul_right _ hp_pos
      have : Int.natAbs p * M = Int.natAbs p * (Int.natAbs (f.val 1) + f.bound) + Int.natAbs p * (3 * f.bound) :=
        Nat.mul_add _ _ _
      omega
    -- Remainder independent of k:
    let R : Nat := Int.natAbs p * (Int.natAbs (g.val p) * f.bound + Int.natAbs (f.val p) * g.bound) +
        Int.natAbs (g.val p) * (Int.natAbs p * f.bound) +
        Int.natAbs (f.val p) * (Int.natAbs p * g.bound)
    let k : Nat := R + 1
    have hk_pos : 0 < k := by omega
    have h1 := slope_ratio_int f (g.val p) k
    have h2 := slope_ratio_int g (f.val p) k
    have h3 := slope_ratio_int f p k
    have h4 := slope_ratio_int g p k
    -- Key algebraic identity:
    -- k * p * (f(g(p)) - g(f(p))) =
    --   p * (k * f(g(p)) - g(p) * f(k)) - p * (k * g(f(p)) - f(p) * g(k))
    --   + g(p) * (p * f(k) - k * f(p)) - f(p) * (p * g(k) - k * g(p))
    have hid : (k : Int) * p * (f.val (g.val p) - g.val (f.val p)) =
        p * ((k : Int) * f.val (g.val p) - g.val p * f.val (k : Int)) -
        p * ((k : Int) * g.val (f.val p) - f.val p * g.val (k : Int)) -
        g.val p * ((k : Int) * f.val p - p * f.val (k : Int)) +
        f.val p * ((k : Int) * g.val p - p * g.val (k : Int)) := by
      have e1 : (k : Int) * p * (f.val (g.val p) - g.val (f.val p)) =
          p * ((k : Int) * f.val (g.val p)) - p * ((k : Int) * g.val (f.val p)) := by
        rw [Int.mul_sub, Int.mul_comm (k : Int) p, Int.mul_assoc, Int.mul_assoc]
      have e2 : p * ((k : Int) * f.val (g.val p) - g.val p * f.val (k : Int)) =
          p * ((k : Int) * f.val (g.val p)) - p * (g.val p * f.val (k : Int)) := Int.mul_sub _ _ _
      have e3 : p * ((k : Int) * g.val (f.val p) - f.val p * g.val (k : Int)) =
          p * ((k : Int) * g.val (f.val p)) - p * (f.val p * g.val (k : Int)) := Int.mul_sub _ _ _
      have e4 : g.val p * ((k : Int) * f.val p - p * f.val (k : Int)) =
          g.val p * ((k : Int) * f.val p) - g.val p * (p * f.val (k : Int)) := Int.mul_sub _ _ _
      have e5 : f.val p * ((k : Int) * g.val p - p * g.val (k : Int)) =
          f.val p * ((k : Int) * g.val p) - f.val p * (p * g.val (k : Int)) := Int.mul_sub _ _ _
      have c1 : p * (g.val p * f.val (k : Int)) = g.val p * (p * f.val (k : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm p (g.val p), Int.mul_assoc]
      have c2 : p * (f.val p * g.val (k : Int)) = f.val p * (p * g.val (k : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm p (f.val p), Int.mul_assoc]
      have c3 : g.val p * ((k : Int) * f.val p) = f.val p * ((k : Int) * g.val p) := by
        rw [← Int.mul_assoc, Int.mul_comm (g.val p) (k : Int), Int.mul_assoc, Int.mul_comm (g.val p) (f.val p),
            ← Int.mul_assoc, Int.mul_comm (k : Int) (f.val p), Int.mul_assoc]
      omega
    have hnatAbs : k * Int.natAbs p * Int.natAbs (f.val (g.val p) - g.val (f.val p)) ≤
        Int.natAbs p * Int.natAbs ((k : Int) * f.val (g.val p) - g.val p * f.val (k : Int)) +
        Int.natAbs p * Int.natAbs ((k : Int) * g.val (f.val p) - f.val p * g.val (k : Int)) +
        Int.natAbs (g.val p) * Int.natAbs ((k : Int) * f.val p - p * f.val (k : Int)) +
        Int.natAbs (f.val p) * Int.natAbs ((k : Int) * g.val p - p * g.val (k : Int)) := by
      have hl : Int.natAbs ((k : Int) * p * (f.val (g.val p) - g.val (f.val p))) =
          k * Int.natAbs p * Int.natAbs (f.val (g.val p) - g.val (f.val p)) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      rw [← hl, hid]
      have ha1 := Int.natAbs_mul p ((k : Int) * f.val (g.val p) - g.val p * f.val (k : Int))
      have ha2 := Int.natAbs_mul p ((k : Int) * g.val (f.val p) - f.val p * g.val (k : Int))
      have ha3 := Int.natAbs_mul (g.val p) ((k : Int) * f.val p - p * f.val (k : Int))
      have ha4 := Int.natAbs_mul (f.val p) ((k : Int) * g.val p - p * g.val (k : Int))
      omega
    have ht1 : Int.natAbs p * Int.natAbs ((k : Int) * f.val (g.val p) - g.val p * f.val (k : Int)) ≤
        Int.natAbs p * (Int.natAbs (g.val p) * f.bound) + k * Int.natAbs p * (3 * f.bound) := by
      have := Nat.mul_le_mul_left (Int.natAbs p) h1
      rw [Nat.add_mul, Nat.mul_add] at this
      have hcomm : Int.natAbs p * (3 * k * f.bound) = k * Int.natAbs p * (3 * f.bound) := by
        have : 3 * k * f.bound = k * (3 * f.bound) := by
          rw [Nat.mul_comm 3 k, Nat.mul_assoc]
        rw [this, ← Nat.mul_assoc, Nat.mul_comm (Int.natAbs p) k]
      omega
    have ht2 : Int.natAbs p * Int.natAbs ((k : Int) * g.val (f.val p) - f.val p * g.val (k : Int)) ≤
        Int.natAbs p * (Int.natAbs (f.val p) * g.bound) + k * Int.natAbs p * (3 * g.bound) := by
      have := Nat.mul_le_mul_left (Int.natAbs p) h2
      rw [Nat.add_mul, Nat.mul_add] at this
      have hcomm : Int.natAbs p * (3 * k * g.bound) = k * Int.natAbs p * (3 * g.bound) := by
        have : 3 * k * g.bound = k * (3 * g.bound) := by
          rw [Nat.mul_comm 3 k, Nat.mul_assoc]
        rw [this, ← Nat.mul_assoc, Nat.mul_comm (Int.natAbs p) k]
      omega
    have ht3 : Int.natAbs (g.val p) * Int.natAbs ((k : Int) * f.val p - p * f.val (k : Int)) ≤
        Int.natAbs (g.val p) * (Int.natAbs p * f.bound) + k * Int.natAbs p * (3 * N * f.bound) := by
      have h3' := Nat.mul_le_mul_left (Int.natAbs (g.val p)) h3
      rw [Nat.add_mul, Nat.mul_add] at h3'
      have h3b : Int.natAbs (g.val p) * (3 * k * f.bound) ≤ k * Int.natAbs p * (3 * N * f.bound) := by
        have hm := Nat.mul_le_mul_right (3 * k * f.bound) hgp
        have hcomm : Int.natAbs p * N * (3 * k * f.bound) = k * Int.natAbs p * (3 * N * f.bound) := by
          calc Int.natAbs p * N * (3 * k * f.bound)
              = Int.natAbs p * N * (k * (3 * f.bound)) := by rw [Nat.mul_comm 3 k, Nat.mul_assoc k 3 f.bound]
            _ = k * (Int.natAbs p * N * (3 * f.bound)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (Int.natAbs p * N) k, Nat.mul_assoc]
            _ = k * Int.natAbs p * (N * (3 * f.bound)) := by simp only [Nat.mul_assoc]
            _ = k * Int.natAbs p * (3 * N * f.bound) := by
                rw [← Nat.mul_assoc N 3 f.bound, Nat.mul_comm N 3]
        omega
      omega
    have ht4 : Int.natAbs (f.val p) * Int.natAbs ((k : Int) * g.val p - p * g.val (k : Int)) ≤
        Int.natAbs (f.val p) * (Int.natAbs p * g.bound) + k * Int.natAbs p * (3 * M * g.bound) := by
      have h4' := Nat.mul_le_mul_left (Int.natAbs (f.val p)) h4
      rw [Nat.add_mul, Nat.mul_add] at h4'
      have h4b : Int.natAbs (f.val p) * (3 * k * g.bound) ≤ k * Int.natAbs p * (3 * M * g.bound) := by
        have hm := Nat.mul_le_mul_right (3 * k * g.bound) hfp
        have hcomm : Int.natAbs p * M * (3 * k * g.bound) = k * Int.natAbs p * (3 * M * g.bound) := by
          calc Int.natAbs p * M * (3 * k * g.bound)
              = Int.natAbs p * M * (k * (3 * g.bound)) := by rw [Nat.mul_comm 3 k, Nat.mul_assoc k 3 g.bound]
            _ = k * (Int.natAbs p * M * (3 * g.bound)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (Int.natAbs p * M) k, Nat.mul_assoc]
            _ = k * Int.natAbs p * (M * (3 * g.bound)) := by simp only [Nat.mul_assoc]
            _ = k * Int.natAbs p * (3 * M * g.bound) := by
                rw [← Nat.mul_assoc M 3 g.bound, Nat.mul_comm M 3]
        omega
      omega
    have htot : (k * Int.natAbs p) * Int.natAbs (f.val (g.val p) - g.val (f.val p)) ≤
        (k * Int.natAbs p) * B0 + R := by
      have hB0 : (k * Int.natAbs p) * B0 =
          k * Int.natAbs p * (3 * f.bound) + k * Int.natAbs p * (3 * g.bound) +
          k * Int.natAbs p * (3 * N * f.bound) + k * Int.natAbs p * (3 * M * g.bound) := by
        simp only [B0, Nat.mul_add]
      have hR : R =
          Int.natAbs p * (Int.natAbs (g.val p) * f.bound) +
          Int.natAbs p * (Int.natAbs (f.val p) * g.bound) +
          Int.natAbs (g.val p) * (Int.natAbs p * f.bound) +
          Int.natAbs (f.val p) * (Int.natAbs p * g.bound) := by
        simp only [R, Nat.mul_add]
      omega
    have hRk : R < k * Int.natAbs p := by
      have h1 : k ≤ k * Int.natAbs p := by
        calc k = k * 1 := (Nat.mul_one k).symm
          _ ≤ k * Int.natAbs p := Nat.mul_le_mul_left k hp_pos
      omega
    have hleB0 := nat_le_of_mul_le_add hRk htot
    omega

/-! ### Part 3: Equivalence Relation on Slopes & `Quot.exact` without Choice -/

private theorem slopeEquiv_refl (f : Slope) : SlopeEquiv f f :=
  ⟨0, fun p => by simp⟩

private theorem slopeEquiv_symm {f g : Slope} (h : SlopeEquiv f g) : SlopeEquiv g f := by
  rcases h with ⟨B, hB⟩
  exact ⟨B, fun p => by have := hB p; omega⟩

private theorem slopeEquiv_trans {f g h : Slope}
    (h1 : SlopeEquiv f g) (h2 : SlopeEquiv g h) : SlopeEquiv f h := by
  rcases h1 with ⟨B1, hB1⟩
  rcases h2 with ⟨B2, hB2⟩
  exact ⟨B1 + B2, fun p => by have := hB1 p; have := hB2 p; omega⟩

private theorem toEudoxus_eq_iff (f g : Slope) :
    toEudoxus f = toEudoxus g ↔ SlopeEquiv f g := by
  constructor
  · intro heq
    let P : EudoxusReal → Prop :=
      Quot.lift (fun x => SlopeEquiv f x)
        (fun x y hxy => propext ⟨fun h => slopeEquiv_trans h hxy,
          fun h => slopeEquiv_trans h (slopeEquiv_symm hxy)⟩)
    have hf : P (toEudoxus f) := slopeEquiv_refl f
    rw [heq] at hf
    exact hf
  · exact Quot.sound

private theorem apart_implies_ne {f g : Slope} (h : SlopeApart f g) :
    toEudoxus f ≠ toEudoxus g := by
  intro heq
  rcases (toEudoxus_eq_iff f g).mp heq with ⟨B, hB⟩
  rcases h B with ⟨p, hp⟩
  have := hB p
  omega

/-! ### Part 4: Clause (1) — Constructive Base-5 Cantor Diagonalization on Slopes -/

private def diagQ (s : Nat → Slope) (n : Nat) : Nat :=
  4 * 5 ^ (n + 1) * ((s n).bound + 1)

private def diagPrefix (s : Nat → Slope) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let prev := diagPrefix s n
      let q := diagQ s n
      let d := if (q : Int) * (10 * (prev : Int) + 5) ≤ 2 * (5 ^ (n + 1) : Int) * (s n).val (q : Int)
               then 1 else 3
      5 * prev + d

private def diagDigit (s : Nat → Slope) (n : Nat) : Nat :=
  let prev := diagPrefix s n
  let q := diagQ s n
  if (q : Int) * (10 * (prev : Int) + 5) ≤ 2 * (5 ^ (n + 1) : Int) * (s n).val (q : Int)
  then 1 else 3

private theorem diagPrefix_succ (s : Nat → Slope) (n : Nat) :
    diagPrefix s (n + 1) = 5 * diagPrefix s n + diagDigit s n := rfl

private theorem diagDigit_bounds (s : Nat → Slope) (n : Nat) :
    diagDigit s n = 1 ∨ diagDigit s n = 3 := by
  unfold diagDigit
  dsimp only
  split <;> simp

private theorem pow5_pos (n : Nat) : 0 < 5 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      omega

private theorem nat_le_pow5 (n : Nat) : n ≤ 5 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      have h := pow5_pos k
      omega

private theorem diagPrefix_step_bounds (s : Nat → Slope) (k d : Nat) :
    5 ^ d * diagPrefix s k ≤ diagPrefix s (k + d) ∧
    4 * (diagPrefix s (k + d) - 5 ^ d * diagPrefix s k) ≤ 3 * (5 ^ d - 1) := by
  induction d with
  | zero =>
      simp
  | succ m ih =>
      rcases ih with ⟨ih1, ih2⟩
      have hsucc : diagPrefix s (k + (m + 1)) = 5 * diagPrefix s (k + m) + diagDigit s (k + m) := by
        rw [← Nat.add_assoc]; rfl
      have hd : diagDigit s (k + m) ≤ 3 := by
        rcases diagDigit_bounds s (k + m) with h | h <;> omega
      have hpow : 5 ^ (m + 1) = 5 * 5 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hp5 : 1 ≤ 5 ^ m := pow5_pos m
      rw [hsucc, hpow]
      constructor
      · rw [Nat.mul_assoc]
        have := Nat.mul_le_mul_left 5 ih1
        omega
      · rw [Nat.mul_assoc]
        have h1 : 5 * diagPrefix s (k + m) + diagDigit s (k + m) - 5 * (5 ^ m * diagPrefix s k) =
            5 * (diagPrefix s (k + m) - 5 ^ m * diagPrefix s k) + diagDigit s (k + m) := by
          have := Nat.mul_le_mul_left 5 ih1
          omega
        rw [h1]
        have h2 : 4 * (5 * (diagPrefix s (k + m) - 5 ^ m * diagPrefix s k) + diagDigit s (k + m)) =
            5 * (4 * (diagPrefix s (k + m) - 5 ^ m * diagPrefix s k)) + 4 * diagDigit s (k + m) := by
          omega
        rw [h2]
        have h3 := Nat.mul_le_mul_left 5 ih2
        omega

private theorem diagPrefix_le_pow5 (s : Nat → Slope) (k : Nat) :
    diagPrefix s k ≤ 5 ^ k := by
  have h := (diagPrefix_step_bounds s 0 k).2
  simp only [Nat.zero_add, diagPrefix, Nat.mul_zero, Nat.sub_zero] at h
  have hp5 := pow5_pos k
  omega

private theorem diagVal_pos_approx (s : Nat → Slope) (p m : Nat) (hpm : p ≤ m) :
    let valP : Int := ((p : Int) * (diagPrefix s p : Int)) / (5 ^ p : Int)
    let numM : Int := (p : Int) * (diagPrefix s m : Int)
    Int.natAbs (valP * (5 ^ m : Int) - numM) ≤ 2 * 5 ^ m := by
  intro valP numM
  have hdiv : valP * (5 ^ p : Int) ≤ (p : Int) * (diagPrefix s p : Int) ∧
      (p : Int) * (diagPrefix s p : Int) < valP * (5 ^ p : Int) + (5 ^ p : Int) := by
    have hpos : (0 : Int) < (5 ^ p : Int) := by exact_mod_cast pow5_pos p
    have h1 := Int.mul_ediv_add_emod ((p : Int) * (diagPrefix s p : Int)) (5 ^ p : Int)
    change (5 ^ p : Int) * valP + _ = _ at h1
    have h2 := Int.emod_nonneg ((p : Int) * (diagPrefix s p : Int)) (by omega : (5 ^ p : Int) ≠ 0)
    have h3 := Int.emod_lt_of_pos ((p : Int) * (diagPrefix s p : Int)) hpos
    have hcomm : (5 ^ p : Int) * valP = valP * (5 ^ p : Int) := Int.mul_comm _ _
    omega
  have hd_eq : p + (m - p) = m := Nat.add_sub_of_le hpm
  have hstep := diagPrefix_step_bounds s p (m - p)
  rw [hd_eq] at hstep
  rcases hstep with ⟨hs1, hs2⟩
  have hpow : (5 ^ m : Int) = (5 ^ p : Int) * (5 ^ (m - p) : Int) := by
    have : 5 ^ m = 5 ^ p * 5 ^ (m - p) := by rw [← Nat.pow_add, hd_eq]
    exact_mod_cast this
  have hdiff_nat : diagPrefix s m - 5 ^ (m - p) * diagPrefix s p ≤ 5 ^ (m - p) := by
    have := pow5_pos (m - p)
    omega
  have hgap : (0 : Int) ≤ (diagPrefix s m : Int) - (5 ^ (m - p) : Int) * (diagPrefix s p : Int) ∧
      (diagPrefix s m : Int) - (5 ^ (m - p) : Int) * (diagPrefix s p : Int) ≤ (5 ^ (m - p) : Int) := by
    constructor
    · have : (5 ^ (m - p) : Int) * (diagPrefix s p : Int) ≤ (diagPrefix s m : Int) := by
        exact_mod_cast hs1
      omega
    · have h1 : (diagPrefix s m : Int) ≤ (5 ^ (m - p) : Int) * (diagPrefix s p : Int) + (5 ^ (m - p) : Int) := by
        have : diagPrefix s m ≤ 5 ^ (m - p) * diagPrefix s p + 5 ^ (m - p) := by omega
        exact_mod_cast this
      omega
  have hmul_gap : (0 : Int) ≤ numM - (p : Int) * ((5 ^ (m - p) : Int) * (diagPrefix s p : Int)) ∧
      numM - (p : Int) * ((5 ^ (m - p) : Int) * (diagPrefix s p : Int)) ≤ (p : Int) * (5 ^ (m - p) : Int) := by
    have hmul : numM - (p : Int) * ((5 ^ (m - p) : Int) * (diagPrefix s p : Int)) =
        (p : Int) * ((diagPrefix s m : Int) - (5 ^ (m - p) : Int) * (diagPrefix s p : Int)) := by
      rw [Int.mul_sub]
    rw [hmul]
    constructor
    · exact Int.mul_nonneg (Int.natCast_nonneg p) hgap.1
    · exact Int.mul_le_mul_of_nonneg_left hgap.2 (Int.natCast_nonneg p)
  have hp5 : (p : Int) * (5 ^ (m - p) : Int) ≤ (5 ^ m : Int) := by
    have : p * 5 ^ (m - p) ≤ 5 ^ p * 5 ^ (m - p) := Nat.mul_le_mul_right _ (nat_le_pow5 p)
    have : p * 5 ^ (m - p) ≤ 5 ^ m := by rw [← Nat.pow_add, hd_eq] at this; exact this
    exact_mod_cast this
  have hdiv_scaled : valP * (5 ^ m : Int) ≤ (p : Int) * ((5 ^ (m - p) : Int) * (diagPrefix s p : Int)) ∧
      (p : Int) * ((5 ^ (m - p) : Int) * (diagPrefix s p : Int)) ≤ valP * (5 ^ m : Int) + (5 ^ m : Int) := by
    have hpos : (0 : Int) ≤ (5 ^ (m - p) : Int) := Int.natCast_nonneg _
    have h1 := Int.mul_le_mul_of_nonneg_right hdiv.1 hpos
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hdiv.2) hpos
    have e1 : valP * (5 ^ p : Int) * (5 ^ (m - p) : Int) = valP * (5 ^ m : Int) := by
      rw [Int.mul_assoc, ← hpow]
    have e2 : (valP * (5 ^ p : Int) + (5 ^ p : Int)) * (5 ^ (m - p) : Int) =
        valP * (5 ^ m : Int) + (5 ^ m : Int) := by
      rw [Int.add_mul, e1, ← hpow]
    have e3 : (p : Int) * (diagPrefix s p : Int) * (5 ^ (m - p) : Int) =
        (p : Int) * ((5 ^ (m - p) : Int) * (diagPrefix s p : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (diagPrefix s p : Int) (5 ^ (m - p) : Int)]
    rw [e1, e3] at h1
    rw [e2, e3] at h2
    exact ⟨h1, h2⟩
  have hfinal : -(2 * (5 ^ m : Int)) ≤ valP * (5 ^ m : Int) - numM ∧
      valP * (5 ^ m : Int) - numM ≤ (2 * (5 ^ m : Int)) := by
    have hposm : (0 : Int) ≤ (5 ^ m : Int) := Int.natCast_nonneg _
    omega
  have hcast : (2 * (5 ^ m : Int)) = ((2 * 5 ^ m : Nat) : Int) := by push_cast; rfl
  omega

private def diagVal (s : Nat → Slope) (p : Int) : Int :=
  if 0 ≤ p then
    ((p.toNat : Int) * (diagPrefix s p.toNat : Int)) / (5 ^ p.toNat : Int)
  else
    -(((((-p).toNat : Int) * (diagPrefix s (-p).toNat : Int)) / (5 ^ (-p).toNat : Int)))

private theorem diagVal_nat (s : Nat → Slope) (n : Nat) :
    diagVal s (n : Int) = ((n : Int) * (diagPrefix s n : Int)) / (5 ^ n : Int) := by
  unfold diagVal
  have h : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  simp [h]

private theorem diagVal_neg (s : Nat → Slope) (p : Int) :
    diagVal s (-p) = -diagVal s p := by
  rcases Decidable.em (p = 0) with hp | hp
  · subst hp; unfold diagVal; simp
  · rcases Decidable.em (0 < p) with hpos | hpos
    · have h1 : 0 ≤ p := by omega
      have h2 : ¬ (0 ≤ -p) := by omega
      unfold diagVal
      rw [if_neg h2, if_pos h1, Int.neg_neg]
    · have h1 : ¬ (0 ≤ p) := by omega
      have h2 : 0 ≤ -p := by omega
      unfold diagVal
      rw [if_pos h2, if_neg h1, Int.neg_neg]

private theorem diagVal_defect_nat (s : Nat → Slope) (a b : Nat) :
    Int.natAbs (diagVal s ((a + b : Nat) : Int) - diagVal s (a : Int) - diagVal s (b : Int)) ≤ 5 := by
  let m := a + b
  have ha := diagVal_pos_approx s a m (by omega)
  have hb := diagVal_pos_approx s b m (by omega)
  have hm := diagVal_pos_approx s m m (by omega)
  rw [diagVal_nat, diagVal_nat, diagVal_nat]
  let va := ((a : Int) * (diagPrefix s a : Int)) / (5 ^ a : Int)
  let vb := ((b : Int) * (diagPrefix s b : Int)) / (5 ^ b : Int)
  let vm := ((m : Int) * (diagPrefix s m : Int)) / (5 ^ m : Int)
  have hcomb : (vm - va - vb) * (5 ^ m : Int) =
      (vm * (5 ^ m : Int) - (m : Int) * (diagPrefix s m : Int)) -
      (va * (5 ^ m : Int) - (a : Int) * (diagPrefix s m : Int)) -
      (vb * (5 ^ m : Int) - (b : Int) * (diagPrefix s m : Int)) := by
    have h1 : (vm - va - vb) * (5 ^ m : Int) =
        vm * (5 ^ m : Int) - va * (5 ^ m : Int) - vb * (5 ^ m : Int) := by
      rw [Int.sub_mul, Int.sub_mul]
    have h2 : (m : Int) * (diagPrefix s m : Int) =
        (a : Int) * (diagPrefix s m : Int) + (b : Int) * (diagPrefix s m : Int) := by
      have : (m : Int) = (a : Int) + (b : Int) := by omega
      rw [this, Int.add_mul]
    omega
  have hprod : Int.natAbs (vm - va - vb) * 5 ^ m ≤ 5 * 5 ^ m + 5 ^ m - 1 := by
    have h1 : Int.natAbs ((vm - va - vb) * (5 ^ m : Int)) = Int.natAbs (vm - va - vb) * 5 ^ m := by
      have hc : (5 ^ m : Int) = ((5 ^ m : Nat) : Int) := by push_cast; rfl
      rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
    -- Actually `hm` is tighter (≤ 1 * 5^m), wait: ha + hb + hm gives ≤ 6 * 5^m! Let's bound by 6!
    -- Even better: hm has m = m so diff = 0, so `|vm * 5^m - m * diagPrefix s m| < 5^m`!
    have hpos : (0 : Int) < (5 ^ m : Int) := by exact_mod_cast pow5_pos m
    have hmod1 := Int.mul_ediv_add_emod ((m : Int) * (diagPrefix s m : Int)) (5 ^ m : Int)
    change (5 ^ m : Int) * vm + _ = _ at hmod1
    have hmod2 := Int.emod_nonneg ((m : Int) * (diagPrefix s m : Int)) (by omega : (5 ^ m : Int) ≠ 0)
    have hmod3 := Int.emod_lt_of_pos ((m : Int) * (diagPrefix s m : Int)) hpos
    have hcomm : (5 ^ m : Int) * vm = vm * (5 ^ m : Int) := Int.mul_comm _ _
    have h5c : ((5 ^ m : Nat) : Int) = (5 ^ m : Int) := by push_cast; rfl
    have hm_tight : Int.natAbs (vm * (5 ^ m : Int) - (m : Int) * (diagPrefix s m : Int)) < 5 ^ m := by
      omega
    change Int.natAbs (va * (5 ^ m : Int) - (a : Int) * (diagPrefix s m : Int)) ≤ 2 * 5 ^ m at ha
    change Int.natAbs (vb * (5 ^ m : Int) - (b : Int) * (diagPrefix s m : Int)) ≤ 2 * 5 ^ m at hb
    rw [← h1, hcomb]
    have hp5 := pow5_pos m
    omega
  have hp5 := pow5_pos m
  have hmul : 5 ^ m * Int.natAbs (vm - va - vb) ≤ 5 ^ m * 5 + (5 ^ m - 1) := by
    rw [Nat.mul_comm (5 ^ m) (Int.natAbs _), Nat.mul_comm (5 ^ m) 5]
    omega
  exact nat_le_of_mul_le_add (by omega) hmul

private def diagSlope (s : Nat → Slope) : Slope where
  val := diagVal s
  bound := 5
  defect := fun p q => by
    rcases Decidable.em (0 ≤ p) with hp | hp
    · rcases Decidable.em (0 ≤ q) with hq | hq
      · have hp' : p = (p.toNat : Int) := by omega
        have hq' : q = (q.toNat : Int) := by omega
        rw [hp', hq']
        have hadd : (p.toNat : Int) + (q.toNat : Int) = ((p.toNat + q.toNat : Nat) : Int) := by omega
        rw [hadd]
        exact diagVal_defect_nat s p.toNat q.toNat
      · rcases Decidable.em (0 ≤ p + q) with hpq | hpq
        · have h1 := diagVal_defect_nat s (p + q).toNat (-q).toNat
          have e1 : (((p + q).toNat + (-q).toNat : Nat) : Int) = p := by omega
          have e2 : ((p + q).toNat : Int) = p + q := by omega
          have e3 : ((-q).toNat : Int) = -q := by omega
          rw [e1, e2, e3, diagVal_neg] at h1
          have heq : diagVal s (p + q) - diagVal s p - diagVal s q =
              -(diagVal s p - diagVal s (p + q) - -diagVal s q) := by omega
          rw [heq, Int.natAbs_neg]; exact h1
        · have h1 := diagVal_defect_nat s (-(p + q)).toNat p.toNat
          have e1 : (((-(p + q)).toNat + p.toNat : Nat) : Int) = -q := by omega
          have e2 : ((-(p + q)).toNat : Int) = -(p + q) := by omega
          have e3 : (p.toNat : Int) = p := by omega
          rw [e1, e2, e3, diagVal_neg, diagVal_neg] at h1
          have heq : diagVal s (p + q) - diagVal s p - diagVal s q =
              -diagVal s q - -diagVal s (p + q) - diagVal s p := by omega
          rw [heq]; exact h1
    · rcases Decidable.em (0 ≤ q) with hq | hq
      · rcases Decidable.em (0 ≤ p + q) with hpq | hpq
        · have h1 := diagVal_defect_nat s (p + q).toNat (-p).toNat
          have e1 : (((p + q).toNat + (-p).toNat : Nat) : Int) = q := by omega
          have e2 : ((p + q).toNat : Int) = p + q := by omega
          have e3 : ((-p).toNat : Int) = -p := by omega
          rw [e1, e2, e3, diagVal_neg] at h1
          have heq : diagVal s (p + q) - diagVal s p - diagVal s q =
              -(diagVal s q - diagVal s (p + q) - -diagVal s p) := by omega
          rw [heq, Int.natAbs_neg]; exact h1
        · have h1 := diagVal_defect_nat s (-(p + q)).toNat q.toNat
          have e1 : (((-(p + q)).toNat + q.toNat : Nat) : Int) = -p := by omega
          have e2 : ((-(p + q)).toNat : Int) = -(p + q) := by omega
          have e3 : (q.toNat : Int) = q := by omega
          rw [e1, e2, e3, diagVal_neg, diagVal_neg] at h1
          have heq : diagVal s (p + q) - diagVal s p - diagVal s q =
              -diagVal s p - -diagVal s (p + q) - diagVal s q := by omega
          rw [heq]; exact h1
      · have h1 := diagVal_defect_nat s (-p).toNat (-q).toNat
        have e1 : (((-p).toNat + (-q).toNat : Nat) : Int) = -(p + q) := by omega
        have e2 : ((-p).toNat : Int) = -p := by omega
        have e3 : ((-q).toNat : Int) = -q := by omega
        rw [e1, e2, e3, diagVal_neg, diagVal_neg, diagVal_neg] at h1
        have heq : diagVal s (p + q) - diagVal s p - diagVal s q =
            -(-diagVal s (p + q) - -diagVal s p - -diagVal s q) := by omega
        rw [heq, Int.natAbs_neg]; exact h1

/-- Explicit separation of `diagSlope s` from `s n` for every `n : Nat`. -/
private theorem diagSlope_apart (s : Nat → Slope) (n : Nat) :
    SlopeApart (diagSlope s) (s n) := by
  intro B
  let P5 : Nat := 5 ^ (n + 1)
  have hP5 : 0 < P5 := pow5_pos (n + 1)
  let q : Nat := diagQ s n
  have hq_def : q = 4 * P5 * ((s n).bound + 1) := rfl
  have hq_pos : 0 < q := by
    have : 1 ≤ P5 := hP5
    have : 1 ≤ (s n).bound + 1 := Nat.succ_pos _
    have h1 : 1 ≤ 4 * P5 := by omega
    have h2 : 1 * 1 ≤ (4 * P5) * ((s n).bound + 1) := Nat.mul_le_mul h1 this
    omega
  -- Choose m large enough: m = 8 * P5 * (B + (s n).bound + 10) + (n + 1)
  let m : Nat := 8 * P5 * (B + (s n).bound + 10) + (n + 1)
  refine ⟨(m : Int), ?_⟩
  have hm_ge : n + 1 ≤ m := by omega
  -- 1. Bound `diagVal s m` in terms of `diagPrefix s (n + 1)`
  have hstep := diagPrefix_step_bounds s (n + 1) (m - (n + 1))
  have hm_eq : (n + 1) + (m - (n + 1)) = m := Nat.add_sub_of_le hm_ge
  rw [hm_eq] at hstep
  have happrox := diagVal_pos_approx s m m (Nat.le_refl m)
  -- `diagVal s m = (m * diagPrefix s m) / 5^m`, so:
  -- `0 ≤ m * diagPrefix s m - diagVal s m * 5^m < 5^m`
  have hdiv : (diagSlope s).val (m : Int) * (5 ^ m : Int) ≤ (m : Int) * (diagPrefix s m : Int) ∧
      (m : Int) * (diagPrefix s m : Int) < (diagSlope s).val (m : Int) * (5 ^ m : Int) + (5 ^ m : Int) := by
    change diagVal s (m : Int) * (5 ^ m : Int) ≤ (m : Int) * (diagPrefix s m : Int) ∧
      (m : Int) * (diagPrefix s m : Int) < diagVal s (m : Int) * (5 ^ m : Int) + (5 ^ m : Int)
    rw [diagVal_nat]
    have hpos : (0 : Int) < (5 ^ m : Int) := by exact_mod_cast pow5_pos m
    have h1 := Int.mul_ediv_add_emod ((m : Int) * (diagPrefix s m : Int)) (5 ^ m : Int)
    have h2 := Int.emod_nonneg ((m : Int) * (diagPrefix s m : Int)) (by omega : (5 ^ m : Int) ≠ 0)
    have h3 := Int.emod_lt_of_pos ((m : Int) * (diagPrefix s m : Int)) hpos
    have hcomm : (5 ^ m : Int) * (((m : Int) * (diagPrefix s m : Int)) / (5 ^ m : Int)) =
        (((m : Int) * (diagPrefix s m : Int)) / (5 ^ m : Int)) * (5 ^ m : Int) := Int.mul_comm _ _
    omega
  -- Scale by 4 to use `4 * (diagPrefix s m - 5^(m-(n+1)) * diagPrefix s (n+1)) ≤ 3 * 5^(m-(n+1))`:
  have hpow : (5 ^ m : Int) = (P5 : Int) * (5 ^ (m - (n + 1)) : Int) := by
    have : 5 ^ m = 5 ^ (n + 1) * 5 ^ (m - (n + 1)) := by rw [← Nat.pow_add, hm_eq]
    exact_mod_cast this
  have hpref_lo : (5 ^ (m - (n + 1)) : Int) * (diagPrefix s (n + 1) : Int) ≤ (diagPrefix s m : Int) := by
    exact_mod_cast hstep.1
  have hpref_hi : 4 * (diagPrefix s m : Int) ≤
      (5 ^ (m - (n + 1)) : Int) * (4 * (diagPrefix s (n + 1) : Int) + 3) := by
    have h1 : 4 * diagPrefix s m ≤ 5 ^ (m - (n + 1)) * (4 * diagPrefix s (n + 1) + 3) := by
      have h2 := hstep.2
      have hp5 := pow5_pos (m - (n + 1))
      have h3 : 4 * (diagPrefix s m - 5 ^ (m - (n + 1)) * diagPrefix s (n + 1)) +
          4 * (5 ^ (m - (n + 1)) * diagPrefix s (n + 1)) = 4 * diagPrefix s m := by
        have := Nat.mul_le_mul_left 4 hstep.1
        omega
      have h4 : 5 ^ (m - (n + 1)) * (4 * diagPrefix s (n + 1) + 3) =
          4 * (5 ^ (m - (n + 1)) * diagPrefix s (n + 1)) + 3 * 5 ^ (m - (n + 1)) := by
        rw [Nat.mul_add, Nat.mul_comm 3, ← Nat.mul_assoc, Nat.mul_comm (5 ^ (m - (n + 1))) 4, Nat.mul_assoc]
      omega
    exact_mod_cast h1
  -- Deduce exact bounds on `4 * P5 * diagSlope(m)` relative to `m * (4 * diagPrefix(n+1) + {0,3})`:
  have hpos_rem : (0 : Int) < (5 ^ (m - (n + 1)) : Int) := by exact_mod_cast pow5_pos (m - (n + 1))
  have hg_lo : (m : Int) * (4 * (diagPrefix s (n + 1) : Int)) - 4 * (P5 : Int) ≤
      4 * (P5 : Int) * (diagSlope s).val (m : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hpref_lo (by omega : (0 : Int) ≤ 4 * (m : Int))
    -- 4 * m * 5^(m-(n+1)) * diagPrefix(n+1) ≤ 4 * m * diagPrefix(m) ≤ 4 * diagSlope(m) * 5^m + 4 * 5^m
    have h2 : (5 ^ (m - (n + 1)) : Int) * ((m : Int) * (4 * (diagPrefix s (n + 1) : Int)) - 4 * (P5 : Int)) ≤
        (5 ^ (m - (n + 1)) : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int)) := by
      have e1 : (5 ^ (m - (n + 1)) : Int) * ((m : Int) * (4 * (diagPrefix s (n + 1) : Int)) - 4 * (P5 : Int)) =
          4 * (m : Int) * ((5 ^ (m - (n + 1)) : Int) * (diagPrefix s (n + 1) : Int)) - 4 * (5 ^ m : Int) := by
        rw [Int.mul_sub, hpow]
        have a1 : (5 ^ (m - (n + 1)) : Int) * ((m : Int) * (4 * (diagPrefix s (n + 1) : Int))) =
            4 * (m : Int) * ((5 ^ (m - (n + 1)) : Int) * (diagPrefix s (n + 1) : Int)) := by
          calc (5 ^ (m - (n + 1)) : Int) * ((m : Int) * (4 * (diagPrefix s (n + 1) : Int)))
              = (5 ^ (m - (n + 1)) : Int) * ((4 * (m : Int)) * (diagPrefix s (n + 1) : Int)) := by
                rw [← Int.mul_assoc (m : Int) 4, Int.mul_comm (m : Int) 4]
            _ = (4 * (m : Int)) * ((5 ^ (m - (n + 1)) : Int) * (diagPrefix s (n + 1) : Int)) := by
                rw [← Int.mul_assoc, Int.mul_comm (5 ^ (m - (n + 1)) : Int) (4 * (m : Int)), Int.mul_assoc]
        have a2 : (5 ^ (m - (n + 1)) : Int) * (4 * (P5 : Int)) = 4 * ((P5 : Int) * (5 ^ (m - (n + 1)) : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm (5 ^ (m - (n + 1)) : Int) 4, Int.mul_assoc, Int.mul_comm (5 ^ (m - (n + 1)) : Int)]
        rw [a1, a2]
      have e2 : (5 ^ (m - (n + 1)) : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int)) =
          4 * ((diagSlope s).val (m : Int) * (5 ^ m : Int)) := by
        rw [hpow]
        calc (5 ^ (m - (n + 1)) : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int))
            = 4 * ((P5 : Int) * (5 ^ (m - (n + 1)) : Int) * (diagSlope s).val (m : Int)) := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (5 ^ (m - (n + 1)) : Int) 4,
                  Int.mul_assoc 4, Int.mul_comm (5 ^ (m - (n + 1)) : Int) (P5 : Int), Int.mul_assoc]
          _ = 4 * ((diagSlope s).val (m : Int) * ((P5 : Int) * (5 ^ (m - (n + 1)) : Int))) := by
              rw [Int.mul_comm _ ((diagSlope s).val (m : Int))]
      rw [e1, e2]
      have hdiv2 : 4 * ((m : Int) * (diagPrefix s m : Int)) ≤
          4 * ((diagSlope s).val (m : Int) * (5 ^ m : Int)) + 4 * (5 ^ m : Int) := by omega
      have h4m : 4 * (m : Int) * (diagPrefix s m : Int) = 4 * ((m : Int) * (diagPrefix s m : Int)) :=
        Int.mul_assoc _ _ _
      omega
    exact Int.le_of_mul_le_mul_left h2 hpos_rem
  have hg_hi : 4 * (P5 : Int) * (diagSlope s).val (m : Int) ≤
      (m : Int) * (4 * (diagPrefix s (n + 1) : Int) + 3) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hpref_hi (Int.natCast_nonneg m)
    have h2 : (5 ^ (m - (n + 1)) : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int)) ≤
        (5 ^ (m - (n + 1)) : Int) * ((m : Int) * (4 * (diagPrefix s (n + 1) : Int) + 3)) := by
      have e1 : (5 ^ (m - (n + 1)) : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int)) =
          4 * ((diagSlope s).val (m : Int) * (5 ^ m : Int)) := by
        rw [hpow]
        calc (5 ^ (m - (n + 1)) : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int))
            = 4 * ((P5 : Int) * (5 ^ (m - (n + 1)) : Int) * (diagSlope s).val (m : Int)) := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (5 ^ (m - (n + 1)) : Int) 4,
                  Int.mul_assoc 4, Int.mul_comm (5 ^ (m - (n + 1)) : Int) (P5 : Int), Int.mul_assoc]
          _ = 4 * ((diagSlope s).val (m : Int) * ((P5 : Int) * (5 ^ (m - (n + 1)) : Int))) := by
              rw [Int.mul_comm _ ((diagSlope s).val (m : Int))]
      have e2 : (5 ^ (m - (n + 1)) : Int) * ((m : Int) * (4 * (diagPrefix s (n + 1) : Int) + 3)) =
          (m : Int) * ((5 ^ (m - (n + 1)) : Int) * (4 * (diagPrefix s (n + 1) : Int) + 3)) := by
        rw [← Int.mul_assoc, Int.mul_comm (5 ^ (m - (n + 1)) : Int) (m : Int), Int.mul_assoc]
      have e3 : (m : Int) * (4 * (diagPrefix s m : Int)) = 4 * ((m : Int) * (diagPrefix s m : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (m : Int) 4, Int.mul_assoc]
      rw [e1, e2]
      omega
    exact Int.le_of_mul_le_mul_left h2 hpos_rem
  -- 2. Now relate `s n` at `m` and `q` via `slope_ratio_nat`:
  have hrat := slope_ratio_nat (s n) m q
  have hrat_bound : (m + q) * (s n).bound ≤ (m + q) * ((s n).bound + 1) :=
    Nat.mul_le_mul_left (m + q) (Nat.le_succ _)
  -- Scale by `4 * P5`:
  -- `|4 * P5 * q * (s n).val m - 4 * P5 * m * (s n).val q| ≤ 4 * P5 * (m + q) * (s n).bound`
  -- Note `4 * P5 * (s n).bound < q`, so `4 * P5 * m * (s n).bound ≤ q * m`!
  have hq_ge : 4 * P5 * (s n).bound + 4 * P5 = q := by
    rw [hq_def, Nat.mul_add, Nat.mul_one]
  have hrat_scaled : Int.natAbs ((4 * (P5 : Int) * (q : Int)) * (s n).val (m : Int) -
      (4 * (P5 : Int) * (m : Int)) * (s n).val (q : Int)) ≤
      (m + q) * q := by
    have heq : (4 * (P5 : Int) * (q : Int)) * (s n).val (m : Int) -
        (4 * (P5 : Int) * (m : Int)) * (s n).val (q : Int) =
        ((4 * P5 : Nat) : Int) * ((q : Int) * (s n).val (m : Int) - (m : Int) * (s n).val (q : Int)) := by
      have hc : ((4 * P5 : Nat) : Int) = 4 * (P5 : Int) := by push_cast; rfl
      rw [hc, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
    rw [heq, natAbs_mul_nat]
    have h1 := Nat.mul_le_mul_left (4 * P5) hrat
    have h2 : 4 * P5 * ((m + q) * (s n).bound) ≤ (m + q) * q := by
      have : 4 * P5 * ((m + q) * (s n).bound) = (m + q) * (4 * P5 * (s n).bound) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 * P5) (m + q), Nat.mul_assoc]
      rw [this]
      exact Nat.mul_le_mul_left (m + q) (by omega)
    omega
  -- 3. Case split on the diagonal decision at step `n`!
  let prev := diagPrefix s n
  have hsucc : diagPrefix s (n + 1) = 5 * prev + diagDigit s n := rfl
  have hq_int_pos : (0 : Int) < (q : Int) := by exact_mod_cast hq_pos
  have hP5_int_pos : (0 : Int) < (P5 : Int) := by exact_mod_cast hP5
  have hm_int_pos : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  -- Notice `4 * P5 * q * (s n).val m` vs `4 * P5 * q * (diagSlope s).val m`:
  rcases Decidable.em ((q : Int) * (10 * (prev : Int) + 5) ≤ 2 * (P5 : Int) * (s n).val (q : Int)) with hcond | hcond
  · -- Branch 1: `diagDigit s n = 1`, so `4 * diagPrefix (n+1) + 3 = 20 * prev + 7`,
    -- while `4 * P5 * (s n).val q ≥ q * (20 * prev + 10)`!
    -- Gap = `q * (3 * m) - (m + q) * q = q * (2 * m - q) > 4 * P5 * q * B`!
    have hdig : diagDigit s n = 1 := by
      unfold diagDigit; exact if_pos hcond
    have hpref1 : (4 * (diagPrefix s (n + 1) : Int) + 3) = 20 * (prev : Int) + 7 := by
      rw [hsucc, hdig]; push_cast; omega
    have hg_hi' : 4 * (P5 : Int) * (q : Int) * (diagSlope s).val (m : Int) ≤
        (q : Int) * (m : Int) * (20 * (prev : Int) + 7) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hg_hi (Int.le_of_lt hq_int_pos)
      rw [hpref1] at h1
      have e1 : (q : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int)) =
          4 * (P5 : Int) * (q : Int) * (diagSlope s).val (m : Int) := by
        rw [← Int.mul_assoc (q : Int) (4 * (P5 : Int)), Int.mul_comm (q : Int) (4 * (P5 : Int))]
      have e2 : (q : Int) * ((m : Int) * (20 * (prev : Int) + 7)) =
          (q : Int) * (m : Int) * (20 * (prev : Int) + 7) := (Int.mul_assoc _ _ _).symm
      rw [e1, e2] at h1; exact h1
    have hsn_lo : (q : Int) * (m : Int) * (20 * (prev : Int) + 10) ≤
        4 * (P5 : Int) * (m : Int) * (s n).val (q : Int) := by
      have h1 : (q : Int) * (20 * (prev : Int) + 10) ≤ 4 * (P5 : Int) * (s n).val (q : Int) := by
        have h2 := Int.mul_le_mul_of_nonneg_left hcond (by decide : (0 : Int) ≤ 2)
        have lhs : 2 * ((q : Int) * (10 * (prev : Int) + 5)) = (q : Int) * (20 * (prev : Int) + 10) := by
          rw [← Int.mul_assoc, Int.mul_comm 2 (q : Int), Int.mul_assoc]; congr 1; omega
        have rhs : 2 * (2 * (P5 : Int) * (s n).val (q : Int)) = 4 * (P5 : Int) * (s n).val (q : Int) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]; congr 2
        rw [lhs, rhs] at h2; exact h2
      have h2 := Int.mul_le_mul_of_nonneg_right h1 hm_int_pos
      have e1 : (q : Int) * (20 * (prev : Int) + 10) * (m : Int) =
          (q : Int) * (m : Int) * (20 * (prev : Int) + 10) := by
        rw [Int.mul_assoc, Int.mul_comm (20 * (prev : Int) + 10) (m : Int), ← Int.mul_assoc]
      have e2 : 4 * (P5 : Int) * (s n).val (q : Int) * (m : Int) =
          4 * (P5 : Int) * (m : Int) * (s n).val (q : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((s n).val (q : Int)) (m : Int), ← Int.mul_assoc]
      rw [e1, e2] at h2; exact h2
    -- Combine with `hrat_scaled`:
    have hdiff_lo : (q : Int) * (2 * (m : Int) - (q : Int)) ≤
        4 * (P5 : Int) * (q : Int) * ((s n).val (m : Int) - (diagSlope s).val (m : Int)) := by
      have hrat_lo : (4 * (P5 : Int) * (m : Int)) * (s n).val (q : Int) - ((m + q : Nat) : Int) * (q : Int) ≤
          (4 * (P5 : Int) * (q : Int)) * (s n).val (m : Int) := by
        have hcast : (((m + q) * q : Nat) : Int) = ((m + q : Nat) : Int) * (q : Int) := by push_cast; rfl
        omega
      have e3 : 4 * (P5 : Int) * (q : Int) * ((s n).val (m : Int) - (diagSlope s).val (m : Int)) =
          (4 * (P5 : Int) * (q : Int)) * (s n).val (m : Int) - 4 * (P5 : Int) * (q : Int) * (diagSlope s).val (m : Int) :=
        Int.mul_sub _ _ _
      have e4 : (q : Int) * (m : Int) * (20 * (prev : Int) + 10) - (q : Int) * (m : Int) * (20 * (prev : Int) + 7) =
          3 * ((q : Int) * (m : Int)) := by
        rw [← Int.mul_sub]; omega
      have e5 : ((m + q : Nat) : Int) * (q : Int) = (q : Int) * (m : Int) + (q : Int) * (q : Int) := by
        push_cast; rw [Int.add_mul, Int.mul_comm (m : Int) (q : Int)]
      have e6 : (q : Int) * (2 * (m : Int) - (q : Int)) = 2 * ((q : Int) * (m : Int)) - (q : Int) * (q : Int) := by
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (q : Int) 2, Int.mul_assoc]
      omega
    -- Show `4 * P5 * q * B < q * (2 * m - q)`!
    have hB_lt : 4 * (P5 : Int) * (q : Int) * (B : Int) < (q : Int) * (2 * (m : Int) - (q : Int)) := by
      have h1 : 4 * P5 * B + q < 2 * m := by
        have hm_expand : 2 * m = 16 * P5 * (B + (s n).bound + 10) + 2 * (n + 1) := by
          show 2 * (8 * P5 * (B + (s n).bound + 10) + (n + 1)) = _
          have h28 : 2 * (8 * P5) = 16 * P5 := by omega
          rw [Nat.mul_add, ← Nat.mul_assoc, h28]
        have hq_expand : q = 4 * P5 * ((s n).bound + 1) := hq_def
        have h16 : 16 * P5 * (B + (s n).bound + 10) =
            16 * P5 * B + 16 * P5 * (s n).bound + 16 * P5 * 10 := by
          rw [Nat.mul_add, Nat.mul_add]
        have h4 : 4 * P5 * ((s n).bound + 1) = 4 * P5 * (s n).bound + 4 * P5 := by
          rw [Nat.mul_add, Nat.mul_one]
        have h4le : 4 * P5 * B ≤ 16 * P5 * B := Nat.mul_le_mul_right B (by omega)
        have h4s : 4 * P5 * (s n).bound ≤ 16 * P5 * (s n).bound := Nat.mul_le_mul_right _ (by omega)
        omega
      have h1i : 4 * (P5 : Int) * (B : Int) < 2 * (m : Int) - (q : Int) := by
        have : ((4 * P5 * B + q : Nat) : Int) < ((2 * m : Nat) : Int) := by exact_mod_cast h1
        push_cast at this; omega
      have h2 := Int.mul_lt_mul_of_pos_left h1i hq_int_pos
      have e1 : (q : Int) * (4 * (P5 : Int) * (B : Int)) = 4 * (P5 : Int) * (q : Int) * (B : Int) := by
        rw [← Int.mul_assoc (q : Int) (4 * (P5 : Int)), Int.mul_comm (q : Int) (4 * (P5 : Int))]
      rw [e1] at h2; exact h2
    have hpos4 : (0 : Int) < 4 * (P5 : Int) * (q : Int) := by
      exact Int.mul_pos (Int.mul_pos (by decide) hP5_int_pos) hq_int_pos
    have hlt_int : (B : Int) < (s n).val (m : Int) - (diagSlope s).val (m : Int) :=
      Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le hB_lt hdiff_lo) (Int.le_of_lt hpos4)
    omega
  · -- Branch 2: `diagDigit s n = 3`, so `4 * diagPrefix (n+1) = 20 * prev + 12`,
    -- while `4 * P5 * (s n).val q < q * (20 * prev + 10)`!
    -- Gap = `q * (2 * m - 4 * P5) - (m + q) * q = q * (m - q - 4 * P5) > 4 * P5 * q * B`!
    have hdig : diagDigit s n = 3 := by
      unfold diagDigit; exact if_neg hcond
    have hpref3 : 4 * (diagPrefix s (n + 1) : Int) = 20 * (prev : Int) + 12 := by
      rw [hsucc, hdig]; push_cast; omega
    have hg_lo' : (q : Int) * (m : Int) * (20 * (prev : Int) + 12) - 4 * (P5 : Int) * (q : Int) ≤
        4 * (P5 : Int) * (q : Int) * (diagSlope s).val (m : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hg_lo (Int.le_of_lt hq_int_pos)
      rw [hpref3] at h1
      have e1 : (q : Int) * (4 * (P5 : Int) * (diagSlope s).val (m : Int)) =
          4 * (P5 : Int) * (q : Int) * (diagSlope s).val (m : Int) := by
        rw [← Int.mul_assoc (q : Int) (4 * (P5 : Int)), Int.mul_comm (q : Int) (4 * (P5 : Int))]
      have e2 : (q : Int) * ((m : Int) * (20 * (prev : Int) + 12) - 4 * (P5 : Int)) =
          (q : Int) * (m : Int) * (20 * (prev : Int) + 12) - 4 * (P5 : Int) * (q : Int) := by
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (q : Int) (4 * (P5 : Int))]
      rw [e1, e2] at h1; exact h1
    have hsn_hi : 4 * (P5 : Int) * (m : Int) * (s n).val (q : Int) ≤
        (q : Int) * (m : Int) * (20 * (prev : Int) + 10) := by
      have h1 : 4 * (P5 : Int) * (s n).val (q : Int) ≤ (q : Int) * (20 * (prev : Int) + 10) := by
        have hlt : 2 * (P5 : Int) * (s n).val (q : Int) ≤ (q : Int) * (10 * (prev : Int) + 5) := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left hlt (by decide : (0 : Int) ≤ 2)
        have lhs : 2 * (2 * (P5 : Int) * (s n).val (q : Int)) = 4 * (P5 : Int) * (s n).val (q : Int) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]; congr 2
        have rhs : 2 * ((q : Int) * (10 * (prev : Int) + 5)) = (q : Int) * (20 * (prev : Int) + 10) := by
          rw [← Int.mul_assoc, Int.mul_comm 2 (q : Int), Int.mul_assoc]; congr 1; omega
        rw [lhs, rhs] at h2; exact h2
      have h2 := Int.mul_le_mul_of_nonneg_right h1 hm_int_pos
      have e1 : (q : Int) * (20 * (prev : Int) + 10) * (m : Int) =
          (q : Int) * (m : Int) * (20 * (prev : Int) + 10) := by
        rw [Int.mul_assoc, Int.mul_comm (20 * (prev : Int) + 10) (m : Int), ← Int.mul_assoc]
      have e2 : 4 * (P5 : Int) * (s n).val (q : Int) * (m : Int) =
          4 * (P5 : Int) * (m : Int) * (s n).val (q : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((s n).val (q : Int)) (m : Int), ← Int.mul_assoc]
      rw [e1, e2] at h2; exact h2
    have hdiff_lo : (q : Int) * ((m : Int) - (q : Int) - 4 * (P5 : Int)) ≤
        4 * (P5 : Int) * (q : Int) * ((diagSlope s).val (m : Int) - (s n).val (m : Int)) := by
      have hrat_hi : (4 * (P5 : Int) * (q : Int)) * (s n).val (m : Int) ≤
          (4 * (P5 : Int) * (m : Int)) * (s n).val (q : Int) + ((m + q : Nat) : Int) * (q : Int) := by
        have hcast : (((m + q) * q : Nat) : Int) = ((m + q : Nat) : Int) * (q : Int) := by push_cast; rfl
        omega
      have e3 : 4 * (P5 : Int) * (q : Int) * ((diagSlope s).val (m : Int) - (s n).val (m : Int)) =
          4 * (P5 : Int) * (q : Int) * (diagSlope s).val (m : Int) - (4 * (P5 : Int) * (q : Int)) * (s n).val (m : Int) :=
        Int.mul_sub _ _ _
      have e4 : (q : Int) * (m : Int) * (20 * (prev : Int) + 12) - (q : Int) * (m : Int) * (20 * (prev : Int) + 10) =
          2 * ((q : Int) * (m : Int)) := by
        rw [← Int.mul_sub]; omega
      have e5 : ((m + q : Nat) : Int) * (q : Int) = (q : Int) * (m : Int) + (q : Int) * (q : Int) := by
        push_cast; rw [Int.add_mul, Int.mul_comm (m : Int) (q : Int)]
      have e6 : (q : Int) * ((m : Int) - (q : Int) - 4 * (P5 : Int)) =
          (q : Int) * (m : Int) - (q : Int) * (q : Int) - 4 * (P5 : Int) * (q : Int) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_comm (q : Int) (4 * (P5 : Int))]
      omega
    have hB_lt : 4 * (P5 : Int) * (q : Int) * (B : Int) <
        (q : Int) * ((m : Int) - (q : Int) - 4 * (P5 : Int)) := by
      have h1 : 4 * P5 * B + q + 4 * P5 < m := by
        have h8 : 8 * P5 * (B + (s n).bound + 10) =
            8 * P5 * B + 8 * P5 * (s n).bound + 8 * P5 * 10 := by
          rw [Nat.mul_add, Nat.mul_add]
        have h4 : 4 * P5 * ((s n).bound + 1) = 4 * P5 * (s n).bound + 4 * P5 := by
          rw [Nat.mul_add, Nat.mul_one]
        have h4le : 4 * P5 * B ≤ 8 * P5 * B := Nat.mul_le_mul_right B (by omega)
        have h4s : 4 * P5 * (s n).bound ≤ 8 * P5 * (s n).bound := Nat.mul_le_mul_right _ (by omega)
        omega
      have h1i : 4 * (P5 : Int) * (B : Int) < (m : Int) - (q : Int) - 4 * (P5 : Int) := by
        have : ((4 * P5 * B + q + 4 * P5 : Nat) : Int) < (m : Int) := by exact_mod_cast h1
        push_cast at this; omega
      have h2 := Int.mul_lt_mul_of_pos_left h1i hq_int_pos
      have e1 : (q : Int) * (4 * (P5 : Int) * (B : Int)) = 4 * (P5 : Int) * (q : Int) * (B : Int) := by
        rw [← Int.mul_assoc (q : Int) (4 * (P5 : Int)), Int.mul_comm (q : Int) (4 * (P5 : Int))]
      rw [e1] at h2; exact h2
    have hpos4 : (0 : Int) < 4 * (P5 : Int) * (q : Int) := by
      exact Int.mul_pos (Int.mul_pos (by decide) hP5_int_pos) hq_int_pos
    have hlt_int : (B : Int) < (diagSlope s).val (m : Int) - (s n).val (m : Int) :=
      Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le hB_lt hdiff_lo) (Int.le_of_lt hpos4)
    omega

/-! ### Part 5: Clause (3) — Constructive Bijection `EudoxusReal ≃ DyadicCauchyReal` -/

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem nat_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      have := pow2_pos k
      omega

/-- Map a Eudoxus slope `f` to a dyadic Cauchy sequence `k ↦ f(2^k · (C + 1)) / (C + 1)`. -/
private def slopeToDyadic (f : Slope) : DyadicCauchy where
  seq := fun k => f.val (((2 ^ k * (f.bound + 1) : Nat) : Int)) / ((f.bound + 1 : Nat) : Int)
  modulus := 3
  cauchy := fun k l hkl => by
    let d : Nat := f.bound + 1
    have hd_pos : (0 : Int) < (d : Int) := by exact_mod_cast Nat.succ_pos f.bound
    let mk : Nat := 2 ^ k * d
    let ml : Nat := 2 ^ l * d
    have hml : (ml : Int) = ((2 ^ (l - k) : Nat) : Int) * (mk : Int) := by
      have : ml = 2 ^ (l - k) * mk := by
        calc ml = 2 ^ l * d := rfl
          _ = 2 ^ ((l - k) + k) * d := by rw [Nat.sub_add_cancel hkl]
          _ = (2 ^ (l - k) * 2 ^ k) * d := by rw [Nat.pow_add]
          _ = 2 ^ (l - k) * (2 ^ k * d) := Nat.mul_assoc _ _ _
      exact_mod_cast this
    have hmul := slope_mul_nat_pos f (2 ^ (l - k)) (mk : Int) (pow2_pos (l - k))
    rw [← hml] at hmul
    -- `f.val mk = d * seq k + rk` with `0 ≤ rk < d`, and `f.val ml = d * seq l + rl` with `0 ≤ rl < d`
    let sk := f.val (mk : Int) / (d : Int)
    let sl := f.val (ml : Int) / (d : Int)
    have hk1 := Int.mul_ediv_add_emod (f.val (mk : Int)) (d : Int)
    change (d : Int) * sk + _ = _ at hk1
    have hk2 := Int.emod_nonneg (f.val (mk : Int)) (by omega : (d : Int) ≠ 0)
    have hk3 := Int.emod_lt_of_pos (f.val (mk : Int)) hd_pos
    have hl1 := Int.mul_ediv_add_emod (f.val (ml : Int)) (d : Int)
    change (d : Int) * sl + _ = _ at hl1
    have hl2 := Int.emod_nonneg (f.val (ml : Int)) (by omega : (d : Int) ≠ 0)
    have hl3 := Int.emod_lt_of_pos (f.val (ml : Int)) hd_pos
    have h2 : (2 ^ (l - k) : Int) = ((2 ^ (l - k) : Nat) : Int) := by push_cast; rfl
    have hsplit : (d : Int) * ((2 ^ (l - k) : Int) * sk - sl) =
        ((2 ^ (l - k) : Int) * f.val (mk : Int) - f.val (ml : Int)) -
        (2 ^ (l - k) : Int) * (f.val (mk : Int) % (d : Int)) +
        (f.val (ml : Int) % (d : Int)) := by
      have e1 : (d : Int) * ((2 ^ (l - k) : Int) * sk - sl) =
          (2 ^ (l - k) : Int) * ((d : Int) * sk) - (d : Int) * sl := by
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (d : Int) (2 ^ (l - k) : Int), Int.mul_assoc]
      have e2 : (2 ^ (l - k) : Int) * f.val (mk : Int) =
          (2 ^ (l - k) : Int) * ((d : Int) * sk) + (2 ^ (l - k) : Int) * (f.val (mk : Int) % (d : Int)) := by
        rw [← Int.mul_add, hk1]
      omega
    have hrem : (2 ^ (l - k) : Int) * (f.val (mk : Int) % (d : Int)) ≤ (2 ^ (l - k) : Int) * (d : Int) ∧
        0 ≤ (2 ^ (l - k) : Int) * (f.val (mk : Int) % (d : Int)) := by
      constructor
      · exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hk3) (by rw [h2]; exact Int.natCast_nonneg _)
      · exact Int.mul_nonneg (by rw [h2]; exact Int.natCast_nonneg _) hk2
    have hbound_d : d * Int.natAbs ((2 ^ (l - k) : Int) * sk - sl) ≤ d * (3 * 2 ^ (l - k)) := by
      have h1 : Int.natAbs ((d : Int) * ((2 ^ (l - k) : Int) * sk - sl)) =
          d * Int.natAbs ((2 ^ (l - k) : Int) * sk - sl) := natAbs_mul_nat d _
      rw [← h1, hsplit]
      have hp2 := pow2_pos (l - k)
      have hc1 : (2 ^ (l - k) - 1) * f.bound ≤ 2 ^ (l - k) * d := by
        exact Nat.mul_le_mul (by omega) (by omega)
      have hc2 : (2 ^ (l - k) : Int) * (d : Int) = ((2 ^ (l - k) * d : Nat) : Int) := by push_cast; rfl
      have hc3 : d * (3 * 2 ^ (l - k)) = 2 ^ (l - k) * d + 2 ^ (l - k) * d + 2 ^ (l - k) * d := by
        rw [Nat.mul_comm d (3 * 2 ^ (l - k)), Nat.mul_assoc, Nat.mul_comm 3]; omega
      have hc4 : d ≤ 2 ^ (l - k) * d := by
        calc d = 1 * d := (Nat.one_mul d).symm
          _ ≤ 2 ^ (l - k) * d := Nat.mul_le_mul_right d hp2
      rw [h2] at hsplit hrem ⊢
      have hmul' : Int.natAbs (((2 ^ (l - k) : Nat) : Int) * f.val (mk : Int) - f.val (ml : Int)) ≤
          (2 ^ (l - k) - 1) * f.bound := by
        have : ((2 ^ (l - k) : Nat) : Int) * f.val (mk : Int) - f.val (ml : Int) =
            -(f.val (ml : Int) - ((2 ^ (l - k) : Nat) : Int) * f.val (mk : Int)) := by omega
        rw [this, Int.natAbs_neg]; exact hmul
      omega
    exact Nat.le_of_mul_le_mul_left hbound_d (Nat.succ_pos f.bound)

/-- Map a dyadic Cauchy sequence `a` to a Eudoxus slope `p ↦ (p · a(|p|)) / 2^|p|` (odd-extended). -/
private def dyadicVal (a : DyadicCauchy) (p : Int) : Int :=
  if 0 ≤ p then
    ((p.toNat : Int) * a.seq p.toNat) / (2 ^ p.toNat : Int)
  else
    -(((((-p).toNat : Int) * a.seq (-p).toNat) / (2 ^ (-p).toNat : Int)))

private theorem dyadicVal_nat (a : DyadicCauchy) (n : Nat) :
    dyadicVal a (n : Int) = ((n : Int) * a.seq n) / (2 ^ n : Int) := by
  unfold dyadicVal
  have h : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  simp [h]

private theorem dyadicVal_neg (a : DyadicCauchy) (p : Int) :
    dyadicVal a (-p) = -dyadicVal a p := by
  rcases Decidable.em (p = 0) with hp | hp
  · subst hp; unfold dyadicVal; simp
  · rcases Decidable.em (0 < p) with hpos | hpos
    · have h1 : 0 ≤ p := by omega
      have h2 : ¬ (0 ≤ -p) := by omega
      unfold dyadicVal; rw [if_neg h2, if_pos h1, Int.neg_neg]
    · have h1 : ¬ (0 ≤ p) := by omega
      have h2 : 0 ≤ -p := by omega
      unfold dyadicVal; rw [if_pos h2, if_neg h1, Int.neg_neg]

private theorem dyadicVal_pos_approx (a : DyadicCauchy) (p m : Nat) (hpm : p ≤ m) :
    let valP : Int := ((p : Int) * a.seq p) / (2 ^ p : Int)
    Int.natAbs (valP * (2 ^ m : Int) - (p : Int) * a.seq m) ≤ (a.modulus + 1) * 2 ^ m := by
  intro valP
  have hpos : (0 : Int) < (2 ^ p : Int) := by exact_mod_cast pow2_pos p
  have h1 := Int.mul_ediv_add_emod ((p : Int) * a.seq p) (2 ^ p : Int)
  change (2 ^ p : Int) * valP + _ = _ at h1
  have h2 := Int.emod_nonneg ((p : Int) * a.seq p) (by omega : (2 ^ p : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos ((p : Int) * a.seq p) hpos
  have hcomm : (2 ^ p : Int) * valP = valP * (2 ^ p : Int) := Int.mul_comm _ _
  have hcau := a.cauchy p m hpm
  have hpow : (2 ^ m : Int) = (2 ^ p : Int) * (2 ^ (m - p) : Int) := by
    have : 2 ^ m = 2 ^ p * 2 ^ (m - p) := by rw [← Nat.pow_add, Nat.add_sub_of_le hpm]
    exact_mod_cast this
  have hsplit : valP * (2 ^ m : Int) - (p : Int) * a.seq m =
      (valP * (2 ^ p : Int) - (p : Int) * a.seq p) * (2 ^ (m - p) : Int) +
      (p : Int) * ((2 ^ (m - p) : Int) * a.seq p - a.seq m) := by
    have e1 : (valP * (2 ^ p : Int) - (p : Int) * a.seq p) * (2 ^ (m - p) : Int) =
        valP * (2 ^ m : Int) - (p : Int) * ((2 ^ (m - p) : Int) * a.seq p) := by
      rw [Int.sub_mul, Int.mul_assoc, ← hpow, Int.mul_assoc, Int.mul_comm (a.seq p) (2 ^ (m - p) : Int)]
    have e2 : (p : Int) * ((2 ^ (m - p) : Int) * a.seq p - a.seq m) =
        (p : Int) * ((2 ^ (m - p) : Int) * a.seq p) - (p : Int) * a.seq m := Int.mul_sub _ _ _
    omega
  rw [hsplit]
  have ha1 : Int.natAbs ((valP * (2 ^ p : Int) - (p : Int) * a.seq p) * (2 ^ (m - p) : Int)) ≤ 2 ^ m := by
    have h2' : Int.natAbs (2 ^ (m - p) : Int) = 2 ^ (m - p) := by
      have : (2 ^ (m - p) : Int) = ((2 ^ (m - p) : Nat) : Int) := by push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rw [Int.natAbs_mul, h2']
    have hlt : Int.natAbs (valP * (2 ^ p : Int) - (p : Int) * a.seq p) ≤ 2 ^ p := by
      have h2c : ((2 ^ p : Nat) : Int) = (2 ^ p : Int) := by push_cast; rfl
      omega
    have := Nat.mul_le_mul_right (2 ^ (m - p)) hlt
    rw [← Nat.pow_add, Nat.add_sub_of_le hpm] at this
    exact this
  have ha2 : Int.natAbs ((p : Int) * ((2 ^ (m - p) : Int) * a.seq p - a.seq m)) ≤ a.modulus * 2 ^ m := by
    rw [natAbs_mul_nat]
    have h1' := Nat.mul_le_mul_left p hcau
    have h2' : p * (a.modulus * 2 ^ (m - p)) ≤ a.modulus * 2 ^ m := by
      have : p * (a.modulus * 2 ^ (m - p)) = a.modulus * (p * 2 ^ (m - p)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p a.modulus, Nat.mul_assoc]
      rw [this]
      have hp2 : p * 2 ^ (m - p) ≤ 2 ^ m := by
        have := Nat.mul_le_mul_right (2 ^ (m - p)) (nat_le_pow2 p)
        rw [← Nat.pow_add, Nat.add_sub_of_le hpm] at this
        exact this
      exact Nat.mul_le_mul_left a.modulus hp2
    omega
  have htri := natAbs_add_le
    ((valP * (2 ^ p : Int) - (p : Int) * a.seq p) * (2 ^ (m - p) : Int))
    ((p : Int) * ((2 ^ (m - p) : Int) * a.seq p - a.seq m))
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem dyadicVal_defect_nat (a : DyadicCauchy) (x y : Nat) :
    Int.natAbs (dyadicVal a ((x + y : Nat) : Int) - dyadicVal a (x : Int) - dyadicVal a (y : Int)) ≤
      2 * a.modulus + 3 := by
  let m := x + y
  have hx := dyadicVal_pos_approx a x m (by omega)
  have hy := dyadicVal_pos_approx a y m (by omega)
  rw [dyadicVal_nat, dyadicVal_nat, dyadicVal_nat]
  let vx := ((x : Int) * a.seq x) / (2 ^ x : Int)
  let vy := ((y : Int) * a.seq y) / (2 ^ y : Int)
  let vm := ((m : Int) * a.seq m) / (2 ^ m : Int)
  have hpos : (0 : Int) < (2 ^ m : Int) := by exact_mod_cast pow2_pos m
  have h1 := Int.mul_ediv_add_emod ((m : Int) * a.seq m) (2 ^ m : Int)
  change (2 ^ m : Int) * vm + _ = _ at h1
  have h2 := Int.emod_nonneg ((m : Int) * a.seq m) (by omega : (2 ^ m : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos ((m : Int) * a.seq m) hpos
  have hcomm : (2 ^ m : Int) * vm = vm * (2 ^ m : Int) := Int.mul_comm _ _
  have h2c : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := by push_cast; rfl
  have hm_tight : Int.natAbs (vm * (2 ^ m : Int) - (m : Int) * a.seq m) < 2 ^ m := by omega
  have hcomb : (vm - vx - vy) * (2 ^ m : Int) =
      (vm * (2 ^ m : Int) - (m : Int) * a.seq m) -
      (vx * (2 ^ m : Int) - (x : Int) * a.seq m) -
      (vy * (2 ^ m : Int) - (y : Int) * a.seq m) := by
    have e1 : (vm - vx - vy) * (2 ^ m : Int) =
        vm * (2 ^ m : Int) - vx * (2 ^ m : Int) - vy * (2 ^ m : Int) := by
      rw [Int.sub_mul, Int.sub_mul]
    have e2 : (m : Int) * a.seq m = (x : Int) * a.seq m + (y : Int) * a.seq m := by
      have : (m : Int) = (x : Int) + (y : Int) := by omega
      rw [this, Int.add_mul]
    omega
  have hp2 := pow2_pos m
  have hprod : 2 ^ m * Int.natAbs (vm - vx - vy) ≤ 2 ^ m * (2 * a.modulus + 3) + (2 ^ m - 1) := by
    have h1' : Int.natAbs ((vm - vx - vy) * (2 ^ m : Int)) = 2 ^ m * Int.natAbs (vm - vx - vy) := by
      have hcast : (2 ^ m : Int) = ((2 ^ m : Nat) : Int) := by push_cast; rfl
      rw [hcast, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    have hsum : 2 ^ m * (2 * a.modulus + 3) =
        (a.modulus + 1) * 2 ^ m + (a.modulus + 1) * 2 ^ m + 2 ^ m := by
      rw [Nat.mul_comm (2 ^ m) (2 * a.modulus + 3), Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    change Int.natAbs (vx * (2 ^ m : Int) - (x : Int) * a.seq m) ≤ (a.modulus + 1) * 2 ^ m at hx
    change Int.natAbs (vy * (2 ^ m : Int) - (y : Int) * a.seq m) ≤ (a.modulus + 1) * 2 ^ m at hy
    rw [← h1', hcomb]
    omega
  exact nat_le_of_mul_le_add (by omega) hprod

private def dyadicToSlope (a : DyadicCauchy) : Slope where
  val := dyadicVal a
  bound := 2 * a.modulus + 3
  defect := fun p q => by
    rcases Decidable.em (0 ≤ p) with hp | hp
    · rcases Decidable.em (0 ≤ q) with hq | hq
      · have hp' : p = (p.toNat : Int) := by omega
        have hq' : q = (q.toNat : Int) := by omega
        rw [hp', hq']
        have hadd : (p.toNat : Int) + (q.toNat : Int) = ((p.toNat + q.toNat : Nat) : Int) := by omega
        rw [hadd]
        exact dyadicVal_defect_nat a p.toNat q.toNat
      · rcases Decidable.em (0 ≤ p + q) with hpq | hpq
        · have h1 := dyadicVal_defect_nat a (p + q).toNat (-q).toNat
          have e1 : (((p + q).toNat + (-q).toNat : Nat) : Int) = p := by omega
          have e2 : ((p + q).toNat : Int) = p + q := by omega
          have e3 : ((-q).toNat : Int) = -q := by omega
          rw [e1, e2, e3, dyadicVal_neg] at h1
          have heq : dyadicVal a (p + q) - dyadicVal a p - dyadicVal a q =
              -(dyadicVal a p - dyadicVal a (p + q) - -dyadicVal a q) := by omega
          rw [heq, Int.natAbs_neg]; exact h1
        · have h1 := dyadicVal_defect_nat a (-(p + q)).toNat p.toNat
          have e1 : (((-(p + q)).toNat + p.toNat : Nat) : Int) = -q := by omega
          have e2 : ((-(p + q)).toNat : Int) = -(p + q) := by omega
          have e3 : (p.toNat : Int) = p := by omega
          rw [e1, e2, e3, dyadicVal_neg, dyadicVal_neg] at h1
          have heq : dyadicVal a (p + q) - dyadicVal a p - dyadicVal a q =
              -dyadicVal a q - -dyadicVal a (p + q) - dyadicVal a p := by omega
          rw [heq]; exact h1
    · rcases Decidable.em (0 ≤ q) with hq | hq
      · rcases Decidable.em (0 ≤ p + q) with hpq | hpq
        · have h1 := dyadicVal_defect_nat a (p + q).toNat (-p).toNat
          have e1 : (((p + q).toNat + (-p).toNat : Nat) : Int) = q := by omega
          have e2 : ((p + q).toNat : Int) = p + q := by omega
          have e3 : ((-p).toNat : Int) = -p := by omega
          rw [e1, e2, e3, dyadicVal_neg] at h1
          have heq : dyadicVal a (p + q) - dyadicVal a p - dyadicVal a q =
              -(dyadicVal a q - dyadicVal a (p + q) - -dyadicVal a p) := by omega
          rw [heq, Int.natAbs_neg]; exact h1
        · have h1 := dyadicVal_defect_nat a (-(p + q)).toNat q.toNat
          have e1 : (((-(p + q)).toNat + q.toNat : Nat) : Int) = -p := by omega
          have e2 : ((-(p + q)).toNat : Int) = -(p + q) := by omega
          have e3 : (q.toNat : Int) = q := by omega
          rw [e1, e2, e3, dyadicVal_neg, dyadicVal_neg] at h1
          have heq : dyadicVal a (p + q) - dyadicVal a p - dyadicVal a q =
              -dyadicVal a p - -dyadicVal a (p + q) - dyadicVal a q := by omega
          rw [heq]; exact h1
      · have h1 := dyadicVal_defect_nat a (-p).toNat (-q).toNat
        have e1 : (((-p).toNat + (-q).toNat : Nat) : Int) = -(p + q) := by omega
        have e2 : ((-p).toNat : Int) = -p := by omega
        have e3 : ((-q).toNat : Int) = -q := by omega
        rw [e1, e2, e3, dyadicVal_neg, dyadicVal_neg, dyadicVal_neg] at h1
        have heq : dyadicVal a (p + q) - dyadicVal a p - dyadicVal a q =
            -(-dyadicVal a (p + q) - -dyadicVal a p - -dyadicVal a q) := by omega
        rw [heq, Int.natAbs_neg]; exact h1

private theorem slopeToDyadic_resp {f g : Slope} (h : SlopeEquiv f g) :
    DyadicEquiv (slopeToDyadic f) (slopeToDyadic g) := by
  rcases h with ⟨B, hB⟩
  let df := f.bound + 1
  let dg := g.bound + 1
  refine ⟨B + 4, fun k => ?_⟩
  let mf := 2 ^ k * df
  let mg := 2 ^ k * dg
  -- Compare `df * dg * (f(mf)/df - g(mg)/dg)` via `f(2^k * df * dg)` and `g(2^k * df * dg)`!
  have hdf_pos : (0 : Int) < (df : Int) := by exact_mod_cast Nat.succ_pos f.bound
  have hdg_pos : (0 : Int) < (dg : Int) := by exact_mod_cast Nat.succ_pos g.bound
  have h1 := slope_mul_nat_pos f dg (mf : Int) (Nat.succ_pos g.bound)
  have h2 := slope_mul_nat_pos g df (mg : Int) (Nat.succ_pos f.bound)
  have hcomm : (dg : Int) * (mf : Int) = (df : Int) * (mg : Int) := by
    have : dg * mf = df * mg := by
      calc dg * (2 ^ k * df) = 2 ^ k * (df * dg) := by
            rw [← Nat.mul_assoc, Nat.mul_comm dg (2 ^ k), Nat.mul_assoc, Nat.mul_comm dg df]
        _ = df * (2 ^ k * dg) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) df, Nat.mul_assoc]
    exact_mod_cast this
  rw [hcomm] at h1
  have hfg := hB ((df : Int) * (mg : Int))
  have hrf1 := Int.mul_ediv_add_emod (f.val (mf : Int)) (df : Int)
  have hrf2 := Int.emod_nonneg (f.val (mf : Int)) (by omega : (df : Int) ≠ 0)
  have hrf3 := Int.emod_lt_of_pos (f.val (mf : Int)) hdf_pos
  have hrg1 := Int.mul_ediv_add_emod (g.val (mg : Int)) (dg : Int)
  have hrg2 := Int.emod_nonneg (g.val (mg : Int)) (by omega : (dg : Int) ≠ 0)
  have hrg3 := Int.emod_lt_of_pos (g.val (mg : Int)) hdg_pos
  let sf := (slopeToDyadic f).seq k
  let sg := (slopeToDyadic g).seq k
  have hsplit : ((df * dg : Nat) : Int) * (sf - sg) =
      ((dg : Int) * f.val (mf : Int) - f.val ((df : Int) * (mg : Int))) +
      (f.val ((df : Int) * (mg : Int)) - g.val ((df : Int) * (mg : Int))) +
      (g.val ((df : Int) * (mg : Int)) - (df : Int) * g.val (mg : Int)) -
      (dg : Int) * (f.val (mf : Int) % (df : Int)) +
      (df : Int) * (g.val (mg : Int) % (dg : Int)) := by
    have e0 : ((df * dg : Nat) : Int) * (sf - sg) =
        (dg : Int) * ((df : Int) * sf) - (df : Int) * ((dg : Int) * sg) := by
      have hc : ((df * dg : Nat) : Int) = (df : Int) * (dg : Int) := by push_cast; rfl
      rw [hc, Int.mul_sub, Int.mul_assoc (df : Int) (dg : Int) sg,
          Int.mul_comm (df : Int) (dg : Int), Int.mul_assoc (dg : Int) (df : Int) sf]
    have ef : (dg : Int) * f.val (mf : Int) =
        (dg : Int) * ((df : Int) * sf) + (dg : Int) * (f.val (mf : Int) % (df : Int)) := by
      rw [← Int.mul_add]; exact congrArg (Int.mul (dg : Int)) hrf1.symm
    have eg : (df : Int) * g.val (mg : Int) =
        (df : Int) * ((dg : Int) * sg) + (df : Int) * (g.val (mg : Int) % (dg : Int)) := by
      rw [← Int.mul_add]; exact congrArg (Int.mul (df : Int)) hrg1.symm
    omega
  have hr1 : 0 ≤ (dg : Int) * (f.val (mf : Int) % (df : Int)) ∧
      (dg : Int) * (f.val (mf : Int) % (df : Int)) ≤ ((df * dg : Nat) : Int) := by
    constructor
    · exact Int.mul_nonneg (Int.le_of_lt hdg_pos) hrf2
    · have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hrf3) (Int.le_of_lt hdg_pos)
      have hc : (dg : Int) * (df : Int) = ((df * dg : Nat) : Int) := by
        push_cast; exact Int.mul_comm _ _
      omega
  have hr2 : 0 ≤ (df : Int) * (g.val (mg : Int) % (dg : Int)) ∧
      (df : Int) * (g.val (mg : Int) % (dg : Int)) ≤ ((df * dg : Nat) : Int) := by
    constructor
    · exact Int.mul_nonneg (Int.le_of_lt hdf_pos) hrg2
    · have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hrg3) (Int.le_of_lt hdf_pos)
      have hc : (df : Int) * (dg : Int) = ((df * dg : Nat) : Int) := by push_cast; rfl
      omega
  have hdfdg_pos : 0 < df * dg := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hprod : (df * dg) * Int.natAbs (sf - sg) ≤ (df * dg) * (B + 4) := by
    have hmul_abs : Int.natAbs (((df * dg : Nat) : Int) * (sf - sg)) = (df * dg) * Int.natAbs (sf - sg) :=
      natAbs_mul_nat (df * dg) (sf - sg)
    rw [← hmul_abs, hsplit]
    have h1' : Int.natAbs ((dg : Int) * f.val (mf : Int) - f.val ((df : Int) * (mg : Int))) ≤ df * dg := by
      have : (dg : Int) * f.val (mf : Int) - f.val ((df : Int) * (mg : Int)) =
          -(f.val ((df : Int) * (mg : Int)) - (dg : Int) * f.val (mf : Int)) := by omega
      rw [this, Int.natAbs_neg]
      have : (dg - 1) * f.bound ≤ df * dg := by
        rw [Nat.mul_comm df dg]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have h2' : (df - 1) * g.bound ≤ df * dg := Nat.mul_le_mul (by omega) (by omega)
    have hB' : B ≤ (df * dg) * B := by
      calc B = 1 * B := (Nat.one_mul B).symm
        _ ≤ (df * dg) * B := Nat.mul_le_mul_right B hdfdg_pos
    have h4 : (df * dg) * (B + 4) = (df * dg) * B + (df * dg) + (df * dg) + (df * dg) + (df * dg) := by
      rw [Nat.mul_add]; omega
    omega
  exact Nat.le_of_mul_le_mul_left hprod hdfdg_pos

private theorem dyadicToSlope_resp {a b : DyadicCauchy} (h : DyadicEquiv a b) :
    SlopeEquiv (dyadicToSlope a) (dyadicToSlope b) := by
  rcases h with ⟨K, hK⟩
  refine ⟨K + 2, fun p => ?_⟩
  have hnat : ∀ n : Nat, Int.natAbs (dyadicVal a (n : Int) - dyadicVal b (n : Int)) ≤ K + 2 := by
    intro n
    rw [dyadicVal_nat, dyadicVal_nat]
    have hpos : (0 : Int) < (2 ^ n : Int) := by exact_mod_cast pow2_pos n
    let va := ((n : Int) * a.seq n) / (2 ^ n : Int)
    let vb := ((n : Int) * b.seq n) / (2 ^ n : Int)
    have ha1 := Int.mul_ediv_add_emod ((n : Int) * a.seq n) (2 ^ n : Int)
    change (2 ^ n : Int) * va + _ = _ at ha1
    have ha2 := Int.emod_nonneg ((n : Int) * a.seq n) (by omega : (2 ^ n : Int) ≠ 0)
    have ha3 := Int.emod_lt_of_pos ((n : Int) * a.seq n) hpos
    have hb1 := Int.mul_ediv_add_emod ((n : Int) * b.seq n) (2 ^ n : Int)
    change (2 ^ n : Int) * vb + _ = _ at hb1
    have hb2 := Int.emod_nonneg ((n : Int) * b.seq n) (by omega : (2 ^ n : Int) ≠ 0)
    have hb3 := Int.emod_lt_of_pos ((n : Int) * b.seq n) hpos
    have hKn := hK n
    have hprod : 2 ^ n * Int.natAbs (va - vb) ≤ 2 ^ n * (K + 2) := by
      have hmul_abs : Int.natAbs (((2 ^ n : Nat) : Int) * (va - vb)) = 2 ^ n * Int.natAbs (va - vb) :=
        natAbs_mul_nat (2 ^ n) (va - vb)
      rw [← hmul_abs]
      have hcast : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by push_cast; rfl
      have hsplit : (2 ^ n : Int) * (va - vb) =
          (n : Int) * (a.seq n - b.seq n) - ((n : Int) * a.seq n % (2 ^ n : Int)) +
          ((n : Int) * b.seq n % (2 ^ n : Int)) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      rw [hcast, hsplit]
      have hna : Int.natAbs ((n : Int) * (a.seq n - b.seq n)) ≤ 2 ^ n * K := by
        rw [natAbs_mul_nat]
        exact Nat.mul_le_mul (nat_le_pow2 n) hKn
      have hsum : 2 ^ n * (K + 2) = 2 ^ n * K + 2 ^ n + 2 ^ n := by rw [Nat.mul_add]; omega
      omega
    exact Nat.le_of_mul_le_mul_left hprod (pow2_pos n)
  rcases Decidable.em (0 ≤ p) with hp | hp
  · have hEq : p = (p.toNat : Int) := by omega
    change Int.natAbs (dyadicVal a p - dyadicVal b p) ≤ K + 2
    rw [hEq]; exact hnat p.toNat
  · have hEq : -p = ((-p).toNat : Int) := by omega
    change Int.natAbs (dyadicVal a p - dyadicVal b p) ≤ K + 2
    have hneg := hnat (-p).toNat
    rw [← hEq, dyadicVal_neg, dyadicVal_neg] at hneg
    have : -dyadicVal a p - -dyadicVal b p = -(dyadicVal a p - dyadicVal b p) := by omega
    rw [this, Int.natAbs_neg] at hneg
    exact hneg

/-- Left inverse: `dyadicToSlope (slopeToDyadic f) ∼ f`. -/
private theorem dyadicToSlope_slopeToDyadic (f : Slope) :
    SlopeEquiv (dyadicToSlope (slopeToDyadic f)) f := by
  let d : Nat := f.bound + 1
  refine ⟨3 * f.bound + 4, fun p => ?_⟩
  have hnat : ∀ n : Nat, Int.natAbs (dyadicVal (slopeToDyadic f) (n : Int) - f.val (n : Int)) ≤
      f.bound + 4 := by
    intro n
    rw [dyadicVal_nat]
    let m : Nat := 2 ^ n * d
    let sn : Int := f.val (m : Int) / (d : Int)
    let vn : Int := ((n : Int) * sn) / (2 ^ n : Int)
    have hd_pos : (0 : Int) < (d : Int) := by exact_mod_cast Nat.succ_pos f.bound
    have hp2_pos : (0 : Int) < (2 ^ n : Int) := by exact_mod_cast pow2_pos n
    have hdiv_d := Int.mul_ediv_add_emod (f.val (m : Int)) (d : Int)
    have hmod_d1 := Int.emod_nonneg (f.val (m : Int)) (by omega : (d : Int) ≠ 0)
    have hmod_d2 := Int.emod_lt_of_pos (f.val (m : Int)) hd_pos
    have hdiv_2 := Int.mul_ediv_add_emod ((n : Int) * sn) (2 ^ n : Int)
    have hmod_21 := Int.emod_nonneg ((n : Int) * sn) (by omega : (2 ^ n : Int) ≠ 0)
    have hmod_22 := Int.emod_lt_of_pos ((n : Int) * sn) hp2_pos
    have hrat := slope_ratio_nat f m n
    -- `m * (vn - f n) = (n * f m - m * f n) - n * (f m % d) - d * ((n * sn) % 2^n)`
    have hsplit : (m : Int) * (vn - f.val (n : Int)) =
        ((n : Int) * f.val (m : Int) - (m : Int) * f.val (n : Int)) -
        (n : Int) * (f.val (m : Int) % (d : Int)) -
        (d : Int) * (((n : Int) * sn) % (2 ^ n : Int)) := by
      have hm_cast : (m : Int) = (2 ^ n : Int) * (d : Int) := by
        show ((2 ^ n * d : Nat) : Int) = _; push_cast; rfl
      have e1 : (m : Int) * vn = (d : Int) * ((2 ^ n : Int) * vn) := by
        rw [hm_cast, Int.mul_comm (2 ^ n : Int) (d : Int), Int.mul_assoc]
      have e2 : (n : Int) * f.val (m : Int) =
          (d : Int) * ((n : Int) * sn) + (n : Int) * (f.val (m : Int) % (d : Int)) := by
        have : (n : Int) * ((d : Int) * sn) = (d : Int) * ((n : Int) * sn) := by
          rw [← Int.mul_assoc, Int.mul_comm (n : Int) (d : Int), Int.mul_assoc]
        rw [← this, ← Int.mul_add, hdiv_d]
      have e3 : (d : Int) * ((n : Int) * sn) =
          (d : Int) * ((2 ^ n : Int) * vn) + (d : Int) * (((n : Int) * sn) % (2 ^ n : Int)) := by
        rw [← Int.mul_add, hdiv_2]
      rw [Int.mul_sub, e1]
      omega
    have hm_pos : 0 < m := Nat.mul_pos (pow2_pos n) (Nat.succ_pos f.bound)
    have hprod : m * Int.natAbs (vn - f.val (n : Int)) ≤ m * (f.bound + 4) := by
      have hmul_abs : Int.natAbs ((m : Int) * (vn - f.val (n : Int))) =
          m * Int.natAbs (vn - f.val (n : Int)) := natAbs_mul_nat m _
      rw [← hmul_abs, hsplit]
      have hr1 : Int.natAbs ((n : Int) * (f.val (m : Int) % (d : Int))) ≤ m := by
        rw [natAbs_mul_nat]
        have : Int.natAbs (f.val (m : Int) % (d : Int)) ≤ d := by omega
        exact Nat.mul_le_mul (nat_le_pow2 n) this
      have hr2 : Int.natAbs ((d : Int) * (((n : Int) * sn) % (2 ^ n : Int))) ≤ m := by
        rw [natAbs_mul_nat]
        have h2c : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by push_cast; rfl
        have : Int.natAbs (((n : Int) * sn) % (2 ^ n : Int)) ≤ 2 ^ n := by omega
        have := Nat.mul_le_mul_left d this
        rw [Nat.mul_comm d (2 ^ n)] at this; exact this
      have hrat' : (m + n) * f.bound ≤ m * (f.bound + 1) := by
        have hn_le_m : n ≤ m := by
          calc n ≤ 2 ^ n := nat_le_pow2 n
            _ = 2 ^ n * 1 := (Nat.mul_one _).symm
            _ ≤ 2 ^ n * d := Nat.mul_le_mul_left _ (Nat.succ_pos _)
        have hfb_le_m : n * f.bound ≤ m * 1 := by
          have := Nat.mul_le_mul (nat_le_pow2 n) (Nat.le_succ f.bound)
          simpa [m, d] using this
        rw [Nat.add_mul, Nat.mul_add]
        omega
      have hm4 : m * (f.bound + 4) = m * (f.bound + 1) + m + m + m := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      omega
    exact Nat.le_of_mul_le_mul_left hprod hm_pos
  rcases Decidable.em (0 ≤ p) with hp | hp
  · have hEq : p = (p.toNat : Int) := by omega
    change Int.natAbs (dyadicVal (slopeToDyadic f) p - f.val p) ≤ 3 * f.bound + 4
    rw [hEq]; have := hnat p.toNat; omega
  · have hEq : -p = ((-p).toNat : Int) := by omega
    change Int.natAbs (dyadicVal (slopeToDyadic f) p - f.val p) ≤ 3 * f.bound + 4
    have h1 := hnat (-p).toNat
    rw [← hEq, dyadicVal_neg] at h1
    have hneg := slope_neg f p
    omega

/-- Right inverse: `slopeToDyadic (dyadicToSlope a) ∼ a`. -/
private theorem slopeToDyadic_dyadicToSlope (a : DyadicCauchy) :
    DyadicEquiv (slopeToDyadic (dyadicToSlope a)) a := by
  let g := dyadicToSlope a
  let d : Nat := g.bound + 1
  refine ⟨2 * a.modulus + 4, fun k => ?_⟩
  let m : Nat := 2 ^ k * d
  have hkm : k ≤ m := by
    calc k ≤ 2 ^ k := nat_le_pow2 k
      _ = 2 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ k * d := Nat.mul_le_mul_left _ (Nat.succ_pos _)
  have hd_pos : (0 : Int) < (d : Int) := by exact_mod_cast Nat.succ_pos g.bound
  have hpm_pos : (0 : Int) < (2 ^ m : Int) := by exact_mod_cast pow2_pos m
  let gm : Int := g.val (m : Int)
  let sk : Int := gm / (d : Int)
  -- `gm = ((m : Int) * a.seq m) / (2 ^ m : Int)`
  have hgm_eq : gm = ((m : Int) * a.seq m) / (2 ^ m : Int) := dyadicVal_nat a m
  have hdiv_d := Int.mul_ediv_add_emod gm (d : Int)
  have hmod_d1 := Int.emod_nonneg gm (by omega : (d : Int) ≠ 0)
  have hmod_d2 := Int.emod_lt_of_pos gm hd_pos
  have hdiv_2 := Int.mul_ediv_add_emod ((m : Int) * a.seq m) (2 ^ m : Int)
  have hmod_21 := Int.emod_nonneg ((m : Int) * a.seq m) (by omega : (2 ^ m : Int) ≠ 0)
  have hmod_22 := Int.emod_lt_of_pos ((m : Int) * a.seq m) hpm_pos
  have hcau := a.cauchy k m hkm
  have hpow : (2 ^ m : Int) = (2 ^ k : Int) * (2 ^ (m - k) : Int) := by
    have : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hkm]
    exact_mod_cast this
  -- Multiply `sk - a.seq k` by `d * 2^m`:
  -- `d * 2^m * sk = 2^m * gm - 2^m * (gm % d) = m * a.seq m - ((m * a.seq m) % 2^m) - 2^m * (gm % d)`
  -- `d * 2^m * a.seq k = d * 2^k * (2^(m-k) * a.seq k) = m * (2^(m-k) * a.seq k)`
  -- Wait: `m * (a.seq m - 2^(m-k) * a.seq k)` has `natAbs ≤ m * a.modulus * 2^(m-k) = d * 2^m * a.modulus`!
  have hsplit : ((d * 2 ^ m : Nat) : Int) * (sk - a.seq k) =
      (m : Int) * (a.seq m - (2 ^ (m - k) : Int) * a.seq k) -
      (((m : Int) * a.seq m) % (2 ^ m : Int)) -
      (2 ^ m : Int) * (gm % (d : Int)) := by
    have e0 : ((d * 2 ^ m : Nat) : Int) = (d : Int) * (2 ^ m : Int) := by push_cast; rfl
    have e1 : (d : Int) * (2 ^ m : Int) * sk = (2 ^ m : Int) * ((d : Int) * sk) := by
      rw [Int.mul_comm (d : Int) (2 ^ m : Int), Int.mul_assoc]
    have e2 : (2 ^ m : Int) * gm = (2 ^ m : Int) * ((d : Int) * sk) + (2 ^ m : Int) * (gm % (d : Int)) := by
      rw [← Int.mul_add, hdiv_d]
    have e3 : (2 ^ m : Int) * gm = (m : Int) * a.seq m - (((m : Int) * a.seq m) % (2 ^ m : Int)) := by
      rw [hgm_eq]; omega
    have e4 : (d : Int) * (2 ^ m : Int) * a.seq k = (m : Int) * ((2 ^ (m - k) : Int) * a.seq k) := by
      have hm_cast : (m : Int) = (2 ^ k : Int) * (d : Int) := by
        show ((2 ^ k * d : Nat) : Int) = _; push_cast; rfl
      rw [hpow, hm_cast]
      calc (d : Int) * ((2 ^ k : Int) * (2 ^ (m - k) : Int)) * a.seq k
          = (d : Int) * (2 ^ k : Int) * (2 ^ (m - k) : Int) * a.seq k := by rw [← Int.mul_assoc]
        _ = (2 ^ k : Int) * (d : Int) * ((2 ^ (m - k) : Int) * a.seq k) := by
            rw [Int.mul_comm (d : Int) (2 ^ k : Int), Int.mul_assoc]
    rw [e0, Int.mul_sub, e1, e4, Int.mul_sub]
    omega
  have hd2m_pos : 0 < d * 2 ^ m := Nat.mul_pos (Nat.succ_pos g.bound) (pow2_pos m)
  have hprod : (d * 2 ^ m) * Int.natAbs (sk - a.seq k) ≤ (d * 2 ^ m) * (2 * a.modulus + 4) := by
    have hmul_abs : Int.natAbs (((d * 2 ^ m : Nat) : Int) * (sk - a.seq k)) =
        (d * 2 ^ m) * Int.natAbs (sk - a.seq k) := natAbs_mul_nat (d * 2 ^ m) _
    rw [← hmul_abs, hsplit]
    have h1 : Int.natAbs ((m : Int) * (a.seq m - (2 ^ (m - k) : Int) * a.seq k)) ≤ (d * 2 ^ m) * a.modulus := by
      rw [natAbs_mul_nat]
      have hneg : Int.natAbs (a.seq m - (2 ^ (m - k) : Int) * a.seq k) ≤ a.modulus * 2 ^ (m - k) := by
        have : a.seq m - (2 ^ (m - k) : Int) * a.seq k = -((2 ^ (m - k) : Int) * a.seq k - a.seq m) := by omega
        rw [this, Int.natAbs_neg]; exact hcau
      have hle := Nat.mul_le_mul_left m hneg
      have heq : m * (a.modulus * 2 ^ (m - k)) = (d * 2 ^ m) * a.modulus := by
        calc m * (a.modulus * 2 ^ (m - k))
            = (2 ^ k * d) * (2 ^ (m - k) * a.modulus) := by rw [Nat.mul_comm a.modulus]
          _ = (d * (2 ^ k * 2 ^ (m - k))) * a.modulus := by
              rw [Nat.mul_comm (2 ^ k) d, ← Nat.mul_assoc, Nat.mul_assoc d (2 ^ k)]
          _ = (d * 2 ^ m) * a.modulus := by rw [← Nat.pow_add, Nat.add_sub_of_le hkm]
      omega
    have h2 : Int.natAbs (((m : Int) * a.seq m) % (2 ^ m : Int)) ≤ d * 2 ^ m := by
      have h2c : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := by push_cast; rfl
      have : 2 ^ m ≤ d * 2 ^ m := by
        calc 2 ^ m = 1 * 2 ^ m := (Nat.one_mul _).symm
          _ ≤ d * 2 ^ m := Nat.mul_le_mul_right _ (Nat.succ_pos _)
      omega
    have h3 : Int.natAbs ((2 ^ m : Int) * (gm % (d : Int))) ≤ d * 2 ^ m := by
      have hcast : (2 ^ m : Int) = ((2 ^ m : Nat) : Int) := by push_cast; rfl
      rw [hcast, natAbs_mul_nat]
      have : Int.natAbs (gm % (d : Int)) ≤ d := by omega
      have := Nat.mul_le_mul_left (2 ^ m) this
      rw [Nat.mul_comm (2 ^ m) d] at this; exact this
    have htot : (d * 2 ^ m) * (2 * a.modulus + 4) =
        (d * 2 ^ m) * (2 * a.modulus) + (d * 2 ^ m) * 4 := Nat.mul_add _ _ _
    have hma : (d * 2 ^ m) * a.modulus ≤ (d * 2 ^ m) * (2 * a.modulus) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  exact Nat.le_of_mul_le_mul_left hprod hd2m_pos

private def eudoxusEquivDyadic : EudoxusReal ≃ DyadicCauchyReal where
  toFun := Quot.lift (fun f => Quot.mk DyadicEquiv (slopeToDyadic f))
    (fun _ _ h => Quot.sound (slopeToDyadic_resp h))
  invFun := Quot.lift (fun a => Quot.mk SlopeEquiv (dyadicToSlope a))
    (fun _ _ h => Quot.sound (dyadicToSlope_resp h))
  left_inv := fun x => Quot.inductionOn x (fun f => Quot.sound (dyadicToSlope_slopeToDyadic f))
  right_inv := fun y => Quot.inductionOn y (fun a => Quot.sound (slopeToDyadic_dyadicToSlope a))

/-! ### Part 6: Concrete Positive & Negative Witnesses -/

private theorem thirdSlope_witness :
    thirdSlope.val (1 + 2) ≠ thirdSlope.val 1 + thirdSlope.val 2 ∧
    SlopeEquiv (addSlope thirdSlope (addSlope thirdSlope thirdSlope)) oneSlope ∧
    SlopeApart thirdSlope zeroSlope ∧
    SlopeApart thirdSlope oneSlope := by
  refine ⟨by decide, ⟨2, fun p => ?_⟩, fun B => ⟨3 * ((B : Int) + 1), ?_⟩,
    fun B => ⟨3 * ((B : Int) + 1), ?_⟩⟩
  · change Int.natAbs (p / 3 + (p / 3 + p / 3) - p) ≤ 2
    omega
  · change B < Int.natAbs (3 * ((B : Int) + 1) / 3 - 0)
    omega
  · change B < Int.natAbs (3 * ((B : Int) + 1) / 3 - 3 * ((B : Int) + 1))
    omega

private theorem quadFn_not_slope :
    ¬ ∃ C : Nat, ∀ p q : Int, Int.natAbs (quadFn (p + q) - quadFn p - quadFn q) ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC ((C : Int) + 1) 1
  unfold quadFn at h
  have heq : ((C : Int) + 1 + 1) * ((C : Int) + 1 + 1) - ((C : Int) + 1) * ((C : Int) + 1) - 1 * 1 =
      2 * ((C : Int) + 1) := by
    have a1 : ((C : Int) + 1 + 1) * ((C : Int) + 1 + 1) =
        ((C : Int) + 1) * ((C : Int) + 1) + 2 * ((C : Int) + 1) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
    omega
  rw [heq] at h
  omega

end OMA.P_mo_468881

/-- Complete constructive solution to `OMA.S_mo_468881.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_468881.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨OMA.P_mo_468881.diagSlope s, fun n =>
      ⟨OMA.P_mo_468881.diagSlope_apart s n,
        OMA.P_mo_468881.apart_implies_ne (OMA.P_mo_468881.diagSlope_apart s n)⟩⟩
  · exact OMA.P_mo_468881.slope_ratio_nat
  · exact ⟨OMA.P_mo_468881.eudoxusEquivDyadic⟩
  · intro f g
    exact ⟨OMA.P_mo_468881.comp_is_slope f g,
      OMA.P_mo_468881.comp_comm f g,
      fun f' g' hf hg => OMA.P_mo_468881.comp_respects_equiv f g f' g' hf hg⟩
  · exact OMA.P_mo_468881.thirdSlope_witness
  · exact OMA.P_mo_468881.quadFn_not_slope

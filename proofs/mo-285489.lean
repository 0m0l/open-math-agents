import OMAStatements.S_mo_285489
import Mathlib.Init

open OMA.S_mo_285489

/-!
# Proof of MO-285489: Combinatorial Spin^C Structures on Oriented 2-Complexes

Pure `Mathlib.Init`, with choice for the new classification map only, all
helpers `private` and 100% reachable from `OMA.solution`.
-/

/-! ### Section 0: Constructive Mod-2 & Finite-Sum Algebra -/

private theorem red2_zero : red2 0 = false := by decide

private theorem red2_liftBit (b : Bool) : red2 (liftBit b) = b := by
  cases b <;> decide

private theorem red2_add (x y : Int) : red2 (x + y) = xor (red2 x) (red2 y) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  simp only [red2]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hxy : (x + y) % 2 = 0 := by omega
    rw [hx, hy, hxy]; decide
  · have hxy : (x + y) % 2 = 1 := by omega
    rw [hx, hy, hxy]; decide
  · have hxy : (x + y) % 2 = 1 := by omega
    rw [hx, hy, hxy]; decide
  · have hxy : (x + y) % 2 = 0 := by omega
    rw [hx, hy, hxy]; decide

private theorem red2_sub (x y : Int) : red2 (x - y) = xor (red2 x) (red2 y) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  simp only [red2]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hxy : (x - y) % 2 = 0 := by omega
    rw [hx, hy, hxy]; decide
  · have hxy : (x - y) % 2 = 1 := by omega
    rw [hx, hy, hxy]; decide
  · have hxy : (x - y) % 2 = 1 := by omega
    rw [hx, hy, hxy]; decide
  · have hxy : (x - y) % 2 = 0 := by omega
    rw [hx, hy, hxy]; decide

private theorem red2_neg (x : Int) : red2 (-x) = red2 x := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  simp only [red2]
  rcases hx with hx | hx
  · have hnx : (-x) % 2 = 0 := by omega
    rw [hx, hnx]
  · have hnx : (-x) % 2 = 1 := by omega
    rw [hx, hnx]

private theorem red2_two_mul (x : Int) : red2 (2 * x) = false := by
  simp only [red2]
  have h : (2 * x) % 2 = 0 := by omega
  rw [h]; decide

private theorem red2_mul (x y : Int) : red2 (x * y) = (red2 x && red2 y) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  simp only [red2]
  rw [Int.mul_emod]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide

private theorem emod2_eq_zero_of_red2_false {x : Int} (h : red2 x = false) : x % 2 = 0 := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hx | hx
  · exact hx
  · simp only [red2, hx] at h
    cases h

private theorem two_mul_ediv_of_red2_false {x : Int} (h : red2 x = false) :
    2 * (x / 2) = x := by
  have hm := emod2_eq_zero_of_red2_false h
  omega

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]; omega

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem finSum_swap {m n : Nat} (M : Fin m → Fin n → Int) :
    finSum (fun i : Fin m => finSum (fun j : Fin n => M i j)) =
    finSum (fun j : Fin n => finSum (fun i : Fin m => M i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => M i.castSucc j)]
    rw [← finSum_add]

private theorem finXor_congr {n : Nat} {a b : Fin n → Bool} (h : ∀ i, a i = b i) :
    finXor a = finXor b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finXor]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finXor_false {n : Nat} : finXor (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finXor]
    rw [ih]; rfl

private theorem finXor_xor {n : Nat} (a b : Fin n → Bool) :
    finXor (fun i => xor (a i) (b i)) = xor (finXor a) (finXor b) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finXor]
    rw [ih (fun i => a i.castSucc) (fun i => b i.castSucc)]
    cases finXor (fun i : Fin k => a i.castSucc) <;>
    cases finXor (fun i : Fin k => b i.castSucc) <;>
    cases a ⟨k, Nat.lt_succ_self k⟩ <;>
    cases b ⟨k, Nat.lt_succ_self k⟩ <;> rfl

private theorem red2_finSum {n : Nat} (f : Fin n → Int) :
    red2 (finSum f) = finXor (fun i => red2 (f i)) := by
  induction n with
  | zero => exact red2_zero
  | succ k ih =>
    simp only [finSum, finXor]
    rw [red2_add, ih (fun i => f i.castSucc)]

private theorem d1_zero (K : OrientedComplex2) (t : Fin K.numF) :
    d1 K (fun _ => 0) t = 0 := by
  simp only [d1]
  have h : (fun e : Fin K.numE => K.incFE t e * 0) = (fun _ => 0) :=
    funext (fun e => Int.mul_zero (K.incFE t e))
  rw [h]; exact finSum_zero

private theorem d1_add (K : OrientedComplex2) (g₁ g₂ : Fin K.numE → Int) (t : Fin K.numF) :
    d1 K (fun e => g₁ e + g₂ e) t = d1 K g₁ t + d1 K g₂ t := by
  simp only [d1]
  rw [finSum_congr (fun e => Int.mul_add (K.incFE t e) (g₁ e) (g₂ e))]
  exact finSum_add _ _

private theorem d1_sub (K : OrientedComplex2) (g₁ g₂ : Fin K.numE → Int) (t : Fin K.numF) :
    d1 K (fun e => g₁ e - g₂ e) t = d1 K g₁ t - d1 K g₂ t := by
  simp only [d1]
  rw [finSum_congr (fun e => Int.mul_sub (K.incFE t e) (g₁ e) (g₂ e))]
  exact finSum_sub _ _

private theorem d1_neg (K : OrientedComplex2) (g : Fin K.numE → Int) (t : Fin K.numF) :
    d1 K (fun e => -g e) t = -d1 K g t := by
  simp only [d1]
  rw [finSum_congr (fun e => Int.mul_neg (K.incFE t e) (g e))]
  exact finSum_neg _

private theorem d1_mul_const (K : OrientedComplex2) (c : Int) (g : Fin K.numE → Int) (t : Fin K.numF) :
    d1 K (fun e => c * g e) t = c * d1 K g t := by
  simp only [d1]
  have h : ∀ e : Fin K.numE, K.incFE t e * (c * g e) = c * (K.incFE t e * g e) := by
    intro e
    rw [← Int.mul_assoc, Int.mul_comm (K.incFE t e) c, Int.mul_assoc]
  rw [finSum_congr h]
  exact finSum_mul_left c _

private theorem d0Mod2_false (K : OrientedComplex2) (e : Fin K.numE) :
    d0Mod2 K (fun _ => false) e = false := by
  simp only [d0Mod2]
  rw [finXor_congr (fun v => Bool.and_false (red2 (K.incEV e v)))]
  exact finXor_false

private theorem d0Mod2_xor (K : OrientedComplex2) (η₁ η₂ : Fin K.numV → Bool) (e : Fin K.numE) :
    d0Mod2 K (fun v => xor (η₁ v) (η₂ v)) e = xor (d0Mod2 K η₁ e) (d0Mod2 K η₂ e) := by
  simp only [d0Mod2]
  have h : ∀ v : Fin K.numV,
      (red2 (K.incEV e v) && xor (η₁ v) (η₂ v)) =
      xor (red2 (K.incEV e v) && η₁ v) (red2 (K.incEV e v) && η₂ v) := by
    intro v
    cases red2 (K.incEV e v) <;> cases η₁ v <;> cases η₂ v <;> rfl
  rw [finXor_congr h]
  exact finXor_xor _ _

private theorem d1Mod2_false (K : OrientedComplex2) (t : Fin K.numF) :
    d1Mod2 K (fun _ => false) t = false := by
  simp only [d1Mod2]
  rw [finXor_congr (fun e => Bool.and_false (red2 (K.incFE t e)))]
  exact finXor_false

private theorem d1Mod2_xor (K : OrientedComplex2) (a b : Fin K.numE → Bool) (t : Fin K.numF) :
    d1Mod2 K (fun e => xor (a e) (b e)) t = xor (d1Mod2 K a t) (d1Mod2 K b t) := by
  simp only [d1Mod2]
  have h : ∀ e : Fin K.numE,
      (red2 (K.incFE t e) && xor (a e) (b e)) =
      xor (red2 (K.incFE t e) && a e) (red2 (K.incFE t e) && b e) := by
    intro e
    cases red2 (K.incFE t e) <;> cases a e <;> cases b e <;> rfl
  rw [finXor_congr h]
  exact finXor_xor _ _

/-! ### Section 1: Pillar 1 (`Spin^C(2)` Exact Sequence) -/

private theorem emod_N_of_emod_2N {N : Nat} {a b : Int}
    (h : a % (2 * (N : Int)) = b % (2 * (N : Int))) :
    a % (N : Int) = b % (N : Int) := by
  have hdvd : (N : Int) ∣ (2 * (N : Int)) := ⟨2, Int.mul_comm 2 (N : Int)⟩
  rw [← Int.emod_emod_of_dvd a hdvd, ← Int.emod_emod_of_dvd b hdvd, h]

private theorem emod_N_of_shift_emod_2N {N : Nat} {a b : Int}
    (h : (a + (N : Int)) % (2 * (N : Int)) = b % (2 * (N : Int))) :
    a % (N : Int) = b % (N : Int) := by
  have h1 := emod_N_of_emod_2N h
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod] at h1
  exact h1

private theorem mul_N_emod_2N {N : Nat} (hN : 0 < N) (q : Int) :
    ((N : Int) * q) % (2 * (N : Int)) = if q % 2 = 0 then 0 else (N : Int) := by
  have hNpos : (0 : Int) < (N : Int) := by omega
  have hq : q = 2 * (q / 2) + q % 2 := by omega
  have hqp : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hqp with h0 | h1
  · rw [if_pos h0]
    have hmul : (N : Int) * q = (2 * (N : Int)) * (q / 2) := by
      calc (N : Int) * q = (N : Int) * (2 * (q / 2) + 0) := by rw [← h0, ← hq]
        _ = (N : Int) * (2 * (q / 2)) := by rw [Int.add_zero]
        _ = (2 * (N : Int)) * (q / 2) := by rw [← Int.mul_assoc, Int.mul_comm (N : Int) 2, Int.mul_assoc]
    rw [hmul, Int.mul_emod_right]
  · have hne : q % 2 ≠ 0 := by omega
    rw [if_neg hne]
    have hmul : (N : Int) * q = (N : Int) + (2 * (N : Int)) * (q / 2) := by
      calc (N : Int) * q = (N : Int) * (2 * (q / 2) + 1) := by rw [← h1, ← hq]
        _ = (N : Int) * (2 * (q / 2)) + (N : Int) * 1 := Int.mul_add _ _ _
        _ = (2 * (N : Int)) * (q / 2) + (N : Int) := by
            rw [Int.mul_one, ← Int.mul_assoc, Int.mul_comm (N : Int) 2, Int.mul_assoc]
        _ = (N : Int) + (2 * (N : Int)) * (q / 2) := Int.add_comm _ _
    rw [hmul, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem prove_pillar1 : Pillar1SpinC2ExactSeq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Injectivity of spinCLatticeProj
    intro p₁ p₂ h
    simp only [spinCLatticeProj, Prod.mk.injEq] at h
    rcases p₁ with ⟨u₁, v₁⟩
    rcases p₂ with ⟨u₂, v₂⟩
    simp only at h
    have hu : u₁ = u₂ := by omega
    have hv : v₁ = v₂ := by omega
    rw [hu, hv]
  · -- Image = kernel of spinCLatticeObstruction
    intro q
    rcases q with ⟨a, b⟩
    constructor
    · rintro ⟨⟨u, v⟩, h⟩
      simp only [spinCLatticeProj, Prod.mk.injEq] at h
      simp only [spinCLatticeObstruction, red2]
      have hsub : (a - b) % 2 = 0 := by omega
      rw [hsub]; decide
    · intro h
      have hsub : (a - b) % 2 = 0 := emod2_eq_zero_of_red2_false h
      refine ⟨((a + b) / 2, (a - b) / 2), ?_⟩
      simp only [spinCLatticeProj, Prod.mk.injEq]
      constructor <;> omega
  · -- Surjectivity of spinCLatticeObstruction
    intro b
    cases b
    · exact ⟨(0, 0), by decide⟩
    · exact ⟨(1, 0), by decide⟩
  · -- Finite torsion-level exact sequence for all N > 0
    intro N hN
    have hNpos : (0 : Int) < (N : Int) := by omega
    have hNmod : (N : Int) % (2 * (N : Int)) = (N : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h0mod : (0 : Int) % (2 * (N : Int)) = 0 := Int.zero_emod _
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Well-definedness of spinCCoverMod under spinCEqMod
      intro p q hpq
      simp only [spinCCoverMod, Prod.mk.injEq]
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨emod_N_of_emod_2N h1, emod_N_of_emod_2N h2⟩
      · exact ⟨emod_N_of_shift_emod_2N h1, emod_N_of_shift_emod_2N h2⟩
    · -- Kernel characterization: exact order 2
      intro p
      rcases p with ⟨a, b⟩
      constructor
      · intro hcov
        simp only [spinCCoverMod, Prod.mk.injEq] at hcov
        rcases hcov with ⟨ha0, hb0⟩
        let qa : Int := a / (N : Int)
        let qb : Int := b / (N : Int)
        have ha : a = (N : Int) * qa := by
          have hdiv := Int.mul_ediv_add_emod a (N : Int)
          rw [ha0, Int.add_zero] at hdiv
          exact hdiv.symm
        have hb : b = (N : Int) * qb := by
          have hdiv := Int.mul_ediv_add_emod b (N : Int)
          rw [hb0, Int.add_zero] at hdiv
          exact hdiv.symm
        have hqa : qa % 2 = 0 ∨ qa % 2 = 1 := by omega
        have hqb : qb % 2 = 0 ∨ qb % 2 = 1 := by omega
        have ha_mod : a % (2 * (N : Int)) = if qa % 2 = 0 then 0 else (N : Int) := by
          rw [ha]; exact mul_N_emod_2N hN qa
        have hb_mod : b % (2 * (N : Int)) = if qb % 2 = 0 then 0 else (N : Int) := by
          rw [hb]; exact mul_N_emod_2N hN qb
        have has_mod : (a + (N : Int)) % (2 * (N : Int)) = if (qa + 1) % 2 = 0 then 0 else (N : Int) := by
          have hsh : a + (N : Int) = (N : Int) * (qa + 1) := by rw [ha, Int.mul_add, Int.mul_one]
          rw [hsh]; exact mul_N_emod_2N hN (qa + 1)
        have hbs_mod : (b + (N : Int)) % (2 * (N : Int)) = if (qb + 1) % 2 = 0 then 0 else (N : Int) := by
          have hsh : b + (N : Int) = (N : Int) * (qb + 1) := by rw [hb, Int.mul_add, Int.mul_one]
          rw [hsh]; exact mul_N_emod_2N hN (qb + 1)
        rcases hqa with hqa0 | hqa1 <;> rcases hqb with hqb0 | hqb1
        · left; left
          rw [ha_mod, hb_mod, if_pos hqa0, if_pos hqb0, h0mod]
          exact ⟨rfl, rfl⟩
        · right; right
          have hqa1' : (qa + 1) % 2 ≠ 0 := by omega
          have hqb1' : (qb + 1) % 2 = 0 := by omega
          rw [has_mod, hbs_mod, if_neg hqa1', if_pos hqb1', hNmod, h0mod]
          exact ⟨rfl, rfl⟩
        · right; left
          have hqa1' : qa % 2 ≠ 0 := by omega
          rw [ha_mod, hb_mod, if_neg hqa1', if_pos hqb0, hNmod, h0mod]
          exact ⟨rfl, rfl⟩
        · left; right
          have hqa1' : (qa + 1) % 2 = 0 := by omega
          have hqb1' : (qb + 1) % 2 = 0 := by omega
          rw [has_mod, hbs_mod, if_pos hqa1', if_pos hqb1', h0mod]
          exact ⟨rfl, rfl⟩
      · intro hker
        simp only [spinCCoverMod, Prod.mk.injEq]
        rcases hker with h0 | hN0
        · rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by simpa [Int.zero_emod] using emod_N_of_emod_2N h1,
                   by simpa [Int.zero_emod] using emod_N_of_emod_2N h2⟩
          · exact ⟨by simpa [Int.zero_emod] using emod_N_of_shift_emod_2N h1,
                   by simpa [Int.zero_emod] using emod_N_of_shift_emod_2N h2⟩
        · rcases hN0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by simpa [Int.emod_self] using emod_N_of_emod_2N h1,
                   by simpa [Int.zero_emod] using emod_N_of_emod_2N h2⟩
          · exact ⟨by simpa [Int.emod_self] using emod_N_of_shift_emod_2N h1,
                   by simpa [Int.zero_emod] using emod_N_of_shift_emod_2N h2⟩
    · -- Non-triviality of the generator (N, 0)
      intro heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hNmod, h0mod] at h1; omega
      · rw [Int.zero_add, hNmod, h0mod] at h2; omega
    · -- Order 2 of the generator (N, 0)
      left
      have h2N : ((N : Int) + (N : Int)) % (2 * (N : Int)) = 0 := by
        have hsum : (N : Int) + (N : Int) = 2 * (N : Int) := by omega
        rw [hsum, Int.emod_self]
      rw [h2N, h0mod]
      exact ⟨rfl, rfl⟩

/-! ### Section 2: Pillar 2 (Oriented 2-Complexes & Bockstein Exact Sequence) -/

private theorem d1_d0_zero (K : OrientedComplex2) (f : Fin K.numV → Int) (t : Fin K.numF) :
    d1 K (d0 K f) t = 0 := by
  simp only [d1, d0]
  have h1 : ∀ e : Fin K.numE,
      K.incFE t e * finSum (fun v : Fin K.numV => K.incEV e v * f v) =
      finSum (fun v : Fin K.numV => (K.incFE t e * K.incEV e v) * f v) := by
    intro e
    rw [← finSum_mul_left]
    exact finSum_congr (fun v => (Int.mul_assoc (K.incFE t e) (K.incEV e v) (f v)).symm)
  rw [finSum_congr h1, finSum_swap]
  have h2 : ∀ v : Fin K.numV,
      finSum (fun e : Fin K.numE => (K.incFE t e * K.incEV e v) * f v) = 0 := by
    intro v
    rw [finSum_mul_right, K.bd_sq_zero t v, Int.zero_mul]
  rw [finSum_congr h2]
  exact finSum_zero

private theorem red2_d0 (K : OrientedComplex2) (f : Fin K.numV → Int) (e : Fin K.numE) :
    red2 (d0 K f e) = d0Mod2 K (fun v => red2 (f v)) e := by
  simp only [d0, d0Mod2]
  rw [red2_finSum]
  exact finXor_congr (fun v => red2_mul (K.incEV e v) (f v))

private theorem red2_d1 (K : OrientedComplex2) (g : Fin K.numE → Int) (t : Fin K.numF) :
    red2 (d1 K g t) = d1Mod2 K (fun e => red2 (g e)) t := by
  simp only [d1, d1Mod2]
  rw [red2_finSum]
  exact finXor_congr (fun e => red2_mul (K.incFE t e) (g e))

private theorem d1Mod2_d0Mod2_zero (K : OrientedComplex2) (f : Fin K.numV → Bool) (t : Fin K.numF) :
    d1Mod2 K (d0Mod2 K f) t = false := by
  have h0 : (fun e : Fin K.numE => red2 (d0 K (fun v => liftBit (f v)) e)) = d0Mod2 K f := by
    funext e
    rw [red2_d0]
    exact finXor_congr (fun v => by dsimp only; rw [red2_liftBit])
  rw [← h0, ← red2_d1, d1_d0_zero]
  exact red2_zero

private theorem two_mul_bockstein (K : OrientedComplex2) (z : Fin K.numE → Bool)
    (hz : IsCocycle1Mod2 K z) (t : Fin K.numF) :
    2 * bockstein K z t = d1 K (fun e => liftBit (z e)) t := by
  simp only [bockstein]
  apply two_mul_ediv_of_red2_false
  rw [red2_d1]
  have hfun : (fun e : Fin K.numE => red2 (liftBit (z e))) = z := funext (fun _ => red2_liftBit _)
  rw [hfun]
  exact hz t

private theorem prove_pillar2 : Pillar2Bockstein2D := by
  intro K
  refine ⟨d1_d0_zero K, d1Mod2_d0Mod2_zero K, red2_d0 K, red2_d1 K,
          two_mul_bockstein K, ?_, ?_, ?_, ?_, ?_⟩
  · -- Bockstein descends to cohomology H^1(K; Z/2Z) → H^2(K; Z)
    intro z₁ z₂ hz₁ hz₂ hcohom
    rcases hcohom with ⟨η, hη⟩
    let diff : Fin K.numE → Int :=
      fun e => liftBit (z₁ e) - liftBit (z₂ e) - d0 K (fun v => liftBit (η v)) e
    have hdiff_even : ∀ e : Fin K.numE, red2 (diff e) = false := by
      intro e
      simp only [diff]
      rw [red2_sub, red2_sub, red2_liftBit, red2_liftBit, red2_d0]
      have hfun : (fun v : Fin K.numV => red2 (liftBit (η v))) = η := funext (fun _ => red2_liftBit _)
      rw [hfun, hη e]
      cases d0Mod2 K η e <;> rfl
    let μ : Fin K.numE → Int := fun e => diff e / 2
    refine ⟨μ, fun t => ?_⟩
    have h2μ : ∀ e : Fin K.numE, 2 * μ e = diff e :=
      fun e => two_mul_ediv_of_red2_false (hdiff_even e)
    have hstep : 2 * d1 K μ t = d1 K diff t := by
      rw [← d1_mul_const]
      simp only [d1]
      exact finSum_congr (fun e => by rw [h2μ e])
    have hd1_diff : d1 K diff t =
        d1 K (fun e => liftBit (z₁ e)) t - d1 K (fun e => liftBit (z₂ e)) t := by
      have hsub1 := d1_sub K (fun e => liftBit (z₁ e) - liftBit (z₂ e))
                             (d0 K (fun v => liftBit (η v))) t
      have hsub2 := d1_sub K (fun e => liftBit (z₁ e)) (fun e => liftBit (z₂ e)) t
      have hd0z := d1_d0_zero K (fun v => liftBit (η v)) t
      change d1 K (fun e => (liftBit (z₁ e) - liftBit (z₂ e)) - d0 K (fun v => liftBit (η v)) e) t = _
      rw [hsub1, hsub2, hd0z, Int.sub_zero]
    have hb1 := two_mul_bockstein K z₁ hz₁ t
    have hb2 := two_mul_bockstein K z₂ hz₂ t
    dsimp only; omega
  · -- Exactness at H^1(K; Z/2Z)
    intro z hz
    constructor
    · rintro ⟨μ, hμ⟩
      refine ⟨fun e => liftBit (z e) - 2 * μ e, ?_, ?_⟩
      · intro t
        rw [d1_sub, d1_mul_const, hμ t, two_mul_bockstein K z hz t]
        omega
      · intro e
        rw [red2_sub, red2_liftBit, red2_two_mul]
        cases z e <;> rfl
    · rintro ⟨g, hg, hred⟩
      let diff : Fin K.numE → Int := fun e => liftBit (z e) - g e
      have heven : ∀ e, red2 (diff e) = false := by
        intro e
        simp only [diff]
        rw [red2_sub, red2_liftBit, hred e]
        cases z e <;> rfl
      refine ⟨fun e => diff e / 2, fun t => ?_⟩
      have h2 : 2 * d1 K (fun e => diff e / 2) t = d1 K diff t := by
        rw [← d1_mul_const]
        simp only [d1]
        exact finSum_congr (fun e => by rw [two_mul_ediv_of_red2_false (heven e)])
      have hdd : d1 K diff t = d1 K (fun e => liftBit (z e)) t - d1 K g t :=
        d1_sub K (fun e => liftBit (z e)) g t
      have hb := two_mul_bockstein K z hz t
      have hgt := hg t
      omega
  · -- Exactness at H^2(K; Z) for multiplication by 2
    intro h
    constructor
    · rintro ⟨β, hβ⟩
      let z : Fin K.numE → Bool := fun e => red2 (β e)
      have hz : IsCocycle1Mod2 K z := by
        intro t
        have := red2_d1 K β t
        rw [hβ t, red2_two_mul] at this
        exact this.symm
      let diff : Fin K.numE → Int := fun e => β e - liftBit (z e)
      have heven : ∀ e, red2 (diff e) = false := by
        intro e
        simp only [diff, z]
        rw [red2_sub, red2_liftBit]
        cases red2 (β e) <;> rfl
      refine ⟨z, hz, fun e => diff e / 2, fun t => ?_⟩
      have h2 : 2 * d1 K (fun e => diff e / 2) t = d1 K diff t := by
        rw [← d1_mul_const]
        simp only [d1]
        exact finSum_congr (fun e => by rw [two_mul_ediv_of_red2_false (heven e)])
      have hdd : d1 K diff t = d1 K β t - d1 K (fun e => liftBit (z e)) t :=
        d1_sub K β (fun e => liftBit (z e)) t
      have hβt := hβ t
      have hb := two_mul_bockstein K z hz t
      dsimp only at *; omega
    · rintro ⟨z, hz, μ, hμ⟩
      refine ⟨fun e => 2 * μ e + liftBit (z e), fun t => ?_⟩
      rw [d1_add, d1_mul_const, hμ t, ← two_mul_bockstein K z hz t]
      dsimp only; omega
  · -- Exactness at H^2(K; Z) for mod-2 reduction
    intro h
    constructor
    · rintro ⟨α, hα⟩
      let β : Fin K.numE → Int := fun e => liftBit (α e)
      have heven : ∀ t, red2 (h t - d1 K β t) = false := by
        intro t
        rw [red2_sub, red2_d1]
        have hfun : (fun e : Fin K.numE => red2 (β e)) = α := funext (fun _ => red2_liftBit _)
        rw [hfun, hα t]; dsimp only
        cases red2 (h t) <;> rfl
      refine ⟨fun t => (h t - d1 K β t) / 2, β, fun t => ?_⟩
      have h2 := two_mul_ediv_of_red2_false (heven t)
      dsimp only; omega
    · rintro ⟨h', β, hβ⟩
      refine ⟨fun e => red2 (β e), fun t => ?_⟩
      rw [← red2_d1, hβ t]; dsimp only; rw [red2_sub, red2_two_mul]
      cases red2 (h t) <;> rfl
  · -- Universal 2-dimensional surjectivity (W_3 = 0)
    intro w
    exact ⟨fun t => liftBit (w t), fun t => red2_liftBit (w t)⟩

/-! ### Section 3: Pillar 3 (Combinatorial Spin Structures / Kasteleyn Orientations) -/

private theorem prove_pillar3 : Pillar3CombSpin := by
  intro K w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Existence ↔ [w] = 0 ∈ H^2(K; Z/2Z)
    constructor
    · rintro ⟨s⟩
      exact ⟨s.alpha, s.kasteleyn⟩
    · rintro ⟨α, hα⟩
      exact ⟨⟨α, hα⟩⟩
  · -- Reflexive
    intro s
    refine ⟨fun _ => false, fun e => ?_⟩
    rw [d0Mod2_false]
    cases s.alpha e <;> rfl
  · -- Symmetric
    intro s₁ s₂ ⟨η, hη⟩
    refine ⟨η, fun e => ?_⟩
    rw [← hη e]
    cases s₁.alpha e <;> cases s₂.alpha e <;> rfl
  · -- Transitive
    intro s₁ s₂ s₃ ⟨η₁, h₁⟩ ⟨η₂, h₂⟩
    refine ⟨fun v => xor (η₁ v) (η₂ v), fun e => ?_⟩
    rw [d0Mod2_xor, ← h₁ e, ← h₂ e]
    cases s₁.alpha e <;> cases s₂.alpha e <;> cases s₃.alpha e <;> rfl
  · -- Transitivity of H^1(K; Z/2Z) action
    intro s₁ s₂
    let z : Fin K.numE → Bool := fun e => xor (s₁.alpha e) (s₂.alpha e)
    have hz : IsCocycle1Mod2 K z := by
      intro t
      simp only [z]
      rw [d1Mod2_xor, s₁.kasteleyn t, s₂.kasteleyn t]
      cases w t <;> rfl
    refine ⟨z, hz, fun _ => false, fun e => ?_⟩
    rw [d0Mod2_false]
    show xor (xor (s₁.alpha e) (xor (s₁.alpha e) (s₂.alpha e))) (s₂.alpha e) = false
    cases s₁.alpha e <;> cases s₂.alpha e <;> rfl
  · -- Freeness of H^1(K; Z/2Z) action
    intro s z hz
    constructor
    · rintro ⟨η, hη⟩
      refine ⟨η, fun e => ?_⟩
      have he := hη e
      simp only [actSpin] at he
      have : xor (xor (s.alpha e) (z e)) (s.alpha e) = xor (z e) false := by
        cases s.alpha e <;> cases z e <;> rfl
      rw [← this, he]
    · rintro ⟨η, hη⟩
      refine ⟨η, fun e => ?_⟩
      simp only [actSpin]
      have he := hη e
      have : xor (xor (s.alpha e) (z e)) (s.alpha e) = xor (z e) false := by
        cases s.alpha e <;> cases z e <;> rfl
      rw [this, he]

/-! ### Section 4: Pillar 4 (Combinatorial `Spin^C` Structures as `H^2(K; Z)`-Torsor) -/

private theorem spinCEquiv_refl (K : OrientedComplex2) {w : Fin K.numF → Bool}
    (s : CombSpinC K w) : SpinCEquiv K s s := by
  refine ⟨fun _ => false, fun _ => 0, fun e => ?_, fun t => ?_⟩
  · rw [d0Mod2_false, red2_zero]
    cases s.alpha e <;> rfl
  · rw [d1_zero]; omega

private theorem spinCEquiv_symm (K : OrientedComplex2) {w : Fin K.numF → Bool}
    {s₁ s₂ : CombSpinC K w} (h : SpinCEquiv K s₁ s₂) : SpinCEquiv K s₂ s₁ := by
  rcases h with ⟨η, β, hα, hc⟩
  refine ⟨η, fun e => -β e, fun e => ?_, fun t => ?_⟩
  · rw [hα e, red2_neg]
    cases s₁.alpha e <;> cases d0Mod2 K η e <;> cases red2 (β e) <;> rfl
  · rw [hc t, d1_neg]; omega

private theorem spinCEquiv_trans (K : OrientedComplex2) {w : Fin K.numF → Bool}
    {s₁ s₂ s₃ : CombSpinC K w} (h₁ : SpinCEquiv K s₁ s₂) (h₂ : SpinCEquiv K s₂ s₃) :
    SpinCEquiv K s₁ s₃ := by
  rcases h₁ with ⟨η₁, β₁, hα₁, hc₁⟩
  rcases h₂ with ⟨η₂, β₂, hα₂, hc₂⟩
  refine ⟨fun v => xor (η₁ v) (η₂ v), fun e => β₁ e + β₂ e, fun e => ?_, fun t => ?_⟩
  · rw [hα₂ e, hα₁ e, d0Mod2_xor, red2_add]
    cases s₁.alpha e <;> cases d0Mod2 K η₁ e <;> cases d0Mod2 K η₂ e <;>
    cases red2 (β₁ e) <;> cases red2 (β₂ e) <;> rfl
  · rw [hc₂ t, hc₁ t, d1_add]; omega

private theorem spinCEquiv_actSpinC_trans (K : OrientedComplex2) {w : Fin K.numF → Bool}
    (s₁ s₂ : CombSpinC K w) :
    ∃ h : Fin K.numF → Int, SpinCEquiv K (actSpinC K h s₁) s₂ := by
  let β : Fin K.numE → Int := fun e => liftBit (xor (s₁.alpha e) (s₂.alpha e))
  have heven : ∀ t : Fin K.numF,
      red2 (s₂.chern t - s₁.chern t + d1 K β t) = false := by
    intro t
    rw [red2_add, red2_sub, red2_d1]
    have hfun : (fun e : Fin K.numE => red2 (β e)) =
        (fun e => xor (s₁.alpha e) (s₂.alpha e)) := funext (fun e => red2_liftBit _)
    rw [hfun, d1Mod2_xor]
    have hp1 := s₁.parity t
    have hp2 := s₂.parity t
    revert hp1 hp2
    cases d1Mod2 K s₁.alpha t <;> cases d1Mod2 K s₂.alpha t <;>
    cases red2 (s₁.chern t) <;> cases red2 (s₂.chern t) <;> cases w t <;> decide
  let h : Fin K.numF → Int := fun t => (s₂.chern t - s₁.chern t + d1 K β t) / 2
  refine ⟨h, fun _ => false, β, fun e => ?_, fun t => ?_⟩
  · simp only [actSpinC, β]
    rw [d0Mod2_false, red2_liftBit]
    cases s₁.alpha e <;> cases s₂.alpha e <;> rfl
  · simp only [actSpinC, h]
    have h2 := two_mul_ediv_of_red2_false (heven t)
    omega

private theorem spinCEquiv_actSpinC_free (K : OrientedComplex2) {w : Fin K.numF → Bool}
    (s : CombSpinC K w) (h : Fin K.numF → Int) :
    SpinCEquiv K (actSpinC K h s) s ↔ IsCoboundary2Int K h := by
  constructor
  · rintro ⟨η, β, hα, hc⟩
    simp only [actSpinC] at hα hc
    have hβ_parity : ∀ e : Fin K.numE, red2 (β e) = d0Mod2 K η e := by
      intro e
      have he := hα e
      revert he
      cases s.alpha e <;> cases d0Mod2 K η e <;> cases red2 (β e) <;> decide
    let diff : Fin K.numE → Int := fun e => β e - d0 K (fun v => liftBit (η v)) e
    have heven : ∀ e : Fin K.numE, red2 (diff e) = false := by
      intro e
      simp only [diff]
      rw [red2_sub, red2_d0, hβ_parity e]
      have hfun : (fun v : Fin K.numV => red2 (liftBit (η v))) = η := funext (fun _ => red2_liftBit _)
      rw [hfun]
      cases d0Mod2 K η e <;> rfl
    refine ⟨fun e => diff e / 2, fun t => ?_⟩
    have h2 : 2 * d1 K (fun e => diff e / 2) t = d1 K diff t := by
      rw [← d1_mul_const]
      simp only [d1]
      exact finSum_congr (fun e => by rw [two_mul_ediv_of_red2_false (heven e)])
    have hdd : d1 K diff t = d1 K β t := by
      have hsub := d1_sub K β (d0 K (fun v => liftBit (η v))) t
      have hd0z := d1_d0_zero K (fun v => liftBit (η v)) t
      change d1 K (fun e => β e - d0 K (fun v => liftBit (η v)) e) t = d1 K β t
      rw [hsub, hd0z, Int.sub_zero]
    have hct := hc t
    omega
  · rintro ⟨μ, hμ⟩
    refine ⟨fun _ => false, fun e => 2 * μ e, fun e => ?_, fun t => ?_⟩
    · simp only [actSpinC]
      rw [d0Mod2_false, red2_two_mul]
      cases s.alpha e <;> rfl
    · simp only [actSpinC]
      rw [d1_mul_const, hμ t]
      omega

private theorem spinToSpinC_bockstein_equiv (K : OrientedComplex2) {w : Fin K.numF → Bool}
    (s : CombSpin K w) (z : Fin K.numE → Bool) (hz : IsCocycle1Mod2 K z) :
    SpinCEquiv K (spinToSpinC K (actSpin K z hz s))
                 (actSpinC K (bockstein K z) (spinToSpinC K s)) := by
  refine ⟨fun _ => false, fun e => -liftBit (z e), fun e => ?_, fun t => ?_⟩
  · simp only [spinToSpinC, actSpin, actSpinC]
    rw [d0Mod2_false, red2_neg, red2_liftBit]
    cases s.alpha e <;> cases z e <;> rfl
  · simp only [spinToSpinC, actSpinC]
    rw [d1_neg, two_mul_bockstein K z hz t]
    omega

private theorem prove_pillar4 : Pillar4CombSpinC := by
  intro K w
  refine ⟨?_, spinCEquiv_refl K, fun _ _ => spinCEquiv_symm K,
          fun _ _ _ => spinCEquiv_trans K, ?_, ?_, ?_,
          spinCEquiv_actSpinC_trans K, spinCEquiv_actSpinC_free K, ?_,
          spinToSpinC_bockstein_equiv K, ?_⟩
  · -- Universal existence (W_3 = 0)
    refine ⟨⟨fun _ => false, fun t => liftBit (w t), fun t => ?_⟩⟩
    rw [d1Mod2_false, red2_liftBit]
    cases w t <;> rfl
  · -- Well-definedness of H^2(K; Z) action
    intro h₁ h₂ s₁ s₂ ⟨μ, hμ⟩ ⟨η, β, hα, hc⟩
    refine ⟨η, fun e => β e + 2 * μ e, fun e => ?_, fun t => ?_⟩
    · simp only [actSpinC]
      rw [red2_add, red2_two_mul, hα e]
      cases s₁.alpha e <;> cases d0Mod2 K η e <;> cases red2 (β e) <;> rfl
    · simp only [actSpinC]
      rw [d1_add, d1_mul_const, hμ t, hc t]
      dsimp only; omega
  · -- Identity law: 0 · s ~ s
    intro s
    refine ⟨fun _ => false, fun _ => 0, fun e => ?_, fun t => ?_⟩
    · simp only [actSpinC]
      rw [d0Mod2_false, red2_zero]
      cases s.alpha e <;> rfl
    · simp only [actSpinC]
      rw [d1_zero]; omega
  · -- Associativity law: (h₁ + h₂) · s ~ h₁ · (h₂ · s)
    intro h₁ h₂ s
    refine ⟨fun _ => false, fun _ => 0, fun e => ?_, fun t => ?_⟩
    · simp only [actSpinC]
      rw [d0Mod2_false, red2_zero]
      cases s.alpha e <;> rfl
    · simp only [actSpinC]
      rw [d1_zero]; omega
  · -- Determinant class invariance
    intro s₁ s₂ ⟨_, β, _, hc⟩
    refine ⟨β, fun t => ?_⟩
    have hct := hc t
    dsimp only; omega
  · -- Kernel of Spin → Spin^C characterized by Bockstein
    intro s₁ s₂
    let z : Fin K.numE → Bool := fun e => xor (s₁.alpha e) (s₂.alpha e)
    have hz : IsCocycle1Mod2 K z := by
      intro t
      simp only [z]
      rw [d1Mod2_xor, s₁.kasteleyn t, s₂.kasteleyn t]
      cases w t <;> rfl
    have hact_eq : actSpin K z hz s₁ = s₂ := by
      cases s₁ with
      | mk a₁ k₁ =>
        cases s₂ with
        | mk a₂ k₂ =>
          have ha : (fun e => xor (a₁ e) (xor (a₁ e) (a₂ e))) = a₂ := by
            funext e
            cases a₁ e <;> cases a₂ e <;> rfl
          simp only [actSpin, z]
          congr 1
    have hstep := spinToSpinC_bockstein_equiv K s₁ z hz
    rw [hact_eq] at hstep
    constructor
    · intro h12
      have hself : SpinCEquiv K (actSpinC K (bockstein K z) (spinToSpinC K s₁))
                                (spinToSpinC K s₁) :=
        spinCEquiv_trans K (spinCEquiv_symm K hstep) (spinCEquiv_symm K h12)
      exact (spinCEquiv_actSpinC_free K (spinToSpinC K s₁) (bockstein K z)).mp hself
    · intro hcob
      have hself := (spinCEquiv_actSpinC_free K (spinToSpinC K s₁) (bockstein K z)).mpr hcob
      exact spinCEquiv_symm K (spinCEquiv_trans K hstep hself)

/-! ### Section 5: Pillar 5 (Concrete Surfaces: Tetrahedron `S^2` & `RP^2`) -/

private theorem finSum_fin4 (f : Fin 4 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  simp only [finSum, Fin.castSucc, Fin.castAdd, Fin.castLE]
  omega

private theorem tet_d1_eval (β : Fin 6 → Int) :
    d1 tetComplex β ⟨0, by decide⟩ = β ⟨3, by decide⟩ - β ⟨4, by decide⟩ + β ⟨5, by decide⟩ ∧
    d1 tetComplex β ⟨1, by decide⟩ = -β ⟨1, by decide⟩ + β ⟨2, by decide⟩ - β ⟨5, by decide⟩ ∧
    d1 tetComplex β ⟨2, by decide⟩ = β ⟨0, by decide⟩ - β ⟨2, by decide⟩ + β ⟨4, by decide⟩ ∧
    d1 tetComplex β ⟨3, by decide⟩ = -β ⟨0, by decide⟩ + β ⟨1, by decide⟩ - β ⟨3, by decide⟩ := by
  simp only [d1, tetComplex, tetIncFE, finSum, Fin.castSucc, Fin.castAdd, Fin.castLE]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem tet_coboundary_iff (h : Fin 4 → Int) :
    IsCoboundary2Int tetComplex h ↔ finSum h = 0 := by
  constructor
  · rintro ⟨β, hβ⟩
    have hb0 : d1 tetComplex β ⟨0, by decide⟩ = h ⟨0, by decide⟩ := hβ ⟨0, by decide⟩
    have hb1 : d1 tetComplex β ⟨1, by decide⟩ = h ⟨1, by decide⟩ := hβ ⟨1, by decide⟩
    have hb2 : d1 tetComplex β ⟨2, by decide⟩ = h ⟨2, by decide⟩ := hβ ⟨2, by decide⟩
    have hb3 : d1 tetComplex β ⟨3, by decide⟩ = h ⟨3, by decide⟩ := hβ ⟨3, by decide⟩
    rw [finSum_fin4, ← hb0, ← hb1, ← hb2, ← hb3]
    rcases tet_d1_eval β with ⟨e0, e1, e2, e3⟩
    rw [e0, e1, e2, e3]
    omega
  · intro hsum
    rw [finSum_fin4] at hsum
    let β : Fin 6 → Int := fun e =>
      match e.val with
      | 0 => h ⟨1, by decide⟩ + h ⟨2, by decide⟩
      | 2 => h ⟨1, by decide⟩
      | 3 => h ⟨0, by decide⟩
      | _ => 0
    refine ⟨β, fun t => ?_⟩
    rcases tet_d1_eval β with ⟨e0, e1, e2, e3⟩
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ =>
      change d1 tetComplex β ⟨0, by decide⟩ = h ⟨0, by decide⟩
      rw [e0]; simp only [β]; omega
    | 1, _ =>
      change d1 tetComplex β ⟨1, by decide⟩ = h ⟨1, by decide⟩
      rw [e1]; simp only [β]; omega
    | 2, _ =>
      change d1 tetComplex β ⟨2, by decide⟩ = h ⟨2, by decide⟩
      rw [e2]; simp only [β]; omega
    | 3, _ =>
      change d1 tetComplex β ⟨3, by decide⟩ = h ⟨3, by decide⟩
      rw [e3]; simp only [β]; omega

private def tetKasteleyn : CombSpin tetComplex (kasteleynParity tetComplex) where
  alpha := fun e => decide (e.val = 0 ∨ e.val = 5)
  kasteleyn := by decide

private theorem tet_d1Mod2_sum_false (α : Fin tetComplex.numE → Bool) :
    finXor (fun t : Fin tetComplex.numF => d1Mod2 tetComplex α t) = false := by
  let g : Fin tetComplex.numE → Int := fun e => liftBit (α e)
  have h1 : finXor (fun t : Fin tetComplex.numF => d1Mod2 tetComplex α t) =
      red2 (finSum (fun t : Fin tetComplex.numF => d1 tetComplex g t)) := by
    rw [red2_finSum]
    refine finXor_congr (fun t => ?_)
    rw [red2_d1]
    have hfun : (fun e : Fin tetComplex.numE => red2 (g e)) = α :=
      funext (fun e => red2_liftBit (α e))
    rw [hfun]
  rw [h1]
  have h0 : finSum (fun t : Fin tetComplex.numF => d1 tetComplex g t) = 0 :=
    (tet_coboundary_iff (d1 tetComplex g)).mp ⟨g, fun _ => rfl⟩
  rw [h0]
  exact red2_zero

private theorem prove_pillar5 : Pillar5ConcreteSurfaces := by
  refine ⟨by decide, ⟨tetKasteleyn⟩, tet_coboundary_iff, ?_, ?_, ?_, ?_⟩
  · -- Even total flux on S^2
    intro s
    apply emod2_eq_zero_of_red2_false
    rw [red2_finSum]
    have hpar : ∀ t : Fin tetComplex.numF,
        red2 (s.chern t) = xor (d1Mod2 tetComplex s.alpha t) true := by
      intro t
      have hp := s.parity t
      simp only [kasteleynParity] at hp
      revert hp
      cases d1Mod2 tetComplex s.alpha t <;> cases red2 (s.chern t) <;> decide
    rw [finXor_congr hpar, finXor_xor, tet_d1Mod2_sum_false s.alpha]
    decide
  · -- SpinCEquiv on S^2 ↔ equal total flux
    intro s₁ s₂
    constructor
    · rintro ⟨_, β, _, hc⟩
      have hcob : IsCoboundary2Int tetComplex (fun t => s₁.chern t - s₂.chern t) :=
        ⟨β, fun t => by have ht := hc t; dsimp only; omega⟩
      have h0 : finSum (fun t : Fin tetComplex.numF => s₁.chern t - s₂.chern t) = 0 :=
        (tet_coboundary_iff _).mp hcob
      rw [finSum_sub s₁.chern s₂.chern] at h0
      omega
    · intro hsum
      rcases spinCEquiv_actSpinC_trans tetComplex s₁ s₂ with ⟨h, heq⟩
      have hcob_diff : IsCoboundary2Int tetComplex
          (fun t => (actSpinC tetComplex h s₁).chern t - s₂.chern t) := by
        rcases heq with ⟨_, β, _, hc⟩
        exact ⟨β, fun t => by have ht := hc t; dsimp only; omega⟩
      have hdiff0 : finSum (fun t : Fin tetComplex.numF => (actSpinC tetComplex h s₁).chern t - s₂.chern t) = 0 :=
        (tet_coboundary_iff _).mp hcob_diff
      simp only [actSpinC] at hdiff0
      rw [finSum_sub (fun t => s₁.chern t + 2 * h t) s₂.chern,
          finSum_add s₁.chern (fun t => 2 * h t),
          finSum_mul_left 2 h] at hdiff0
      have hh0 : finSum h = 0 := by omega
      have hcob_h : IsCoboundary2Int tetComplex h := (tet_coboundary_iff h).mpr hh0
      have hself := (spinCEquiv_actSpinC_free tetComplex s₁ h).mpr hcob_h
      exact spinCEquiv_trans tetComplex (spinCEquiv_symm tetComplex hself) heq
  · -- Every even total flux 2k is realized on S^2
    intro k
    let h : Fin tetComplex.numF → Int := fun t => if t.val = 0 then k else 0
    refine ⟨actSpinC tetComplex h (spinToSpinC tetComplex tetKasteleyn), ?_⟩
    change finSum (fun t : Fin 4 => (0 : Int) + 2 * (if t.val = 0 then k else 0)) = 2 * k
    rw [finSum_fin4]
    simp only [ite_true]
    omega
  · -- Non-trivial Bockstein 2-torsion witness on RP^2
    let s₁ : CombSpin rp2Complex (fun _ => false) :=
      ⟨fun _ => false, by decide⟩
    let s₂ : CombSpin rp2Complex (fun _ => false) :=
      ⟨fun _ => true, by decide⟩
    refine ⟨s₁, s₂, ?_, ⟨fun _ => 0, fun t => by simp [spinToSpinC, d1_zero]⟩⟩
    rintro ⟨η, β, hα, hc⟩
    have hα0 := hα ⟨0, by decide⟩
    have hc0 := hc ⟨0, by decide⟩
    have hβ_val : d1 rp2Complex β ⟨0, by decide⟩ = 2 * β ⟨0, by decide⟩ := by
      simp only [d1, rp2Complex, finSum]
      omega
    have hβ0 : β ⟨0, by decide⟩ = 0 := by
      simp only [spinToSpinC, s₁, s₂] at hc0
      rw [hβ_val] at hc0
      omega
    have hd0_val : d0Mod2 rp2Complex η ⟨0, by decide⟩ = false := by
      simp only [d0Mod2, rp2Complex, finXor, red2_zero, Bool.false_and, Bool.false_xor]
    simp only [spinToSpinC, s₁, s₂] at hα0
    rw [hd0_val, hβ0, red2_zero] at hα0
    cases hα0

private theorem orbit_iff (K : OrientedComplex2) {w : Fin K.numF → Bool}
    (s : CombSpinC K w) (h k : Fin K.numF → Int) :
    SpinCEquiv K (actSpinC K h s) (actSpinC K k s) ↔ Cohom2Int K h k := by
  unfold Cohom2Int
  rw [← spinCEquiv_actSpinC_free K s]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨a, b, ha, fun t => ?_⟩
    have e := hb t
    simp only [actSpinC] at e ⊢
    omega
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨a, b, ha, fun t => ?_⟩
    have e := hb t
    simp only [actSpinC] at e ⊢
    omega

theorem OMA.solution : type_of% @OMA.S_mo_285489.main := by
  refine ⟨prove_pillar1, prove_pillar2, prove_pillar3, prove_pillar4, prove_pillar5, ?_⟩
  intro K w X orbit onto classify origin
  let rep := fun s => Classical.choose (spinCEquiv_actSpinC_trans K origin s)
  have eqv (s : CombSpinC K w) : SpinCEquiv K (actSpinC K (rep s) origin) s :=
    Classical.choose_spec (spinCEquiv_actSpinC_trans K origin s)
  have dec (h : Fin K.numF → Int) :
      orbit (rep (actSpinC K h origin)) = orbit h :=
    (classify _ _).mpr ((orbit_iff K origin _ _).mp (eqv _))
  refine ⟨fun s => orbit (rep s), dec, ?_, ?_⟩
  · intro x
    obtain ⟨h, hx⟩ := onto x
    exact ⟨actSpinC K h origin, (dec h).trans hx⟩
  · intro s t
    change orbit (rep s) = orbit (rep t) ↔ _
    rw [classify, ← orbit_iff K origin]
    exact ⟨fun e => spinCEquiv_trans K (spinCEquiv_symm K (eqv s))
        (spinCEquiv_trans K e (eqv t)),
      fun e => spinCEquiv_trans K (eqv s)
        (spinCEquiv_trans K e (spinCEquiv_symm K (eqv t)))⟩

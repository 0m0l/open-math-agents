import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R2

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R2.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R2
-- Credit: @para1lel

namespace PneNPRoundAvg

open Finset
open scoped BigOperators

/-- Expect over Fin L written as sum over range L divided by L. -/
private lemma expect_fin_eq_sum_range_div (L : ℕ) (f : ℕ → ℚ) :
    (𝔼 u : Fin L, f u.val) = (∑ i ∈ range L, f i) / (L : ℚ) := by
  rw [Finset.expect_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  simp [NNRat.smul_def, div_eq_inv_mul]

/-- Product-type expectation equals iterated expectation. -/
private lemma expect_prod_type {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Finset.expect_univ, Fintype.card_prod, Fintype.sum_prod_type,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Nat.cast_mul, mul_inv,
    Finset.mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  push_cast
  ring

/-- One-dimensional shift TV bound on Fin L. -/
private lemma expect_shift_sub_le {q L : ℕ} [NeZero q] (hL : 0 < L) (r : ℕ)
    (a : ZMod q) (f : ZMod q → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (𝔼 u : Fin L, f (a + ((r + u.val : ℕ) : ZMod q))) -
      (𝔼 u : Fin L, f (a + (u.val : ZMod q))) ≤ (r : ℚ) / (L : ℚ) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hLq : (0 : ℚ) < (L : ℚ) := by positivity
  by_cases hLr : L ≤ r
  · have h1 : (𝔼 u : Fin L, f (a + ((r + u.val : ℕ) : ZMod q))) ≤ 1 := by
      calc
        _ ≤ 𝔼 _u : Fin L, (1 : ℚ) := expect_le_expect (fun u _ => (hf _).2)
        _ = 1 := Fintype.expect_const _
    have h2 : 0 ≤ (𝔼 u : Fin L, f (a + (u.val : ZMod q))) :=
      expect_nonneg (fun u _ => (hf _).1)
    have h3 : (1 : ℚ) ≤ (r : ℚ) / (L : ℚ) := by
      rw [le_div_iff₀ hLq, one_mul]
      exact_mod_cast hLr
    linarith
  · have hrL : r < L := by omega
    let h : ℕ → ℚ := fun t => f (a + (t : ZMod q))
    have hh : ∀ t, 0 ≤ h t ∧ h t ≤ 1 := fun t => hf _
    rw [expect_fin_eq_sum_range_div L (fun t => h (r + t)),
        expect_fin_eq_sum_range_div L h, ← sub_div, div_le_div_iff_of_pos_right hLq]
    have hsum1 : ∑ i ∈ range L, h i =
        (∑ i ∈ range r, h i) + ∑ i ∈ range (L - r), h (r + i) := by
      conv_lhs => rw [show L = r + (L - r) by omega, Finset.sum_range_add]
    have hsum2 : ∑ i ∈ range L, h (r + i) =
        (∑ i ∈ range (L - r), h (r + i)) + ∑ i ∈ range r, h (r + ((L - r) + i)) := by
      conv_lhs => rw [show L = (L - r) + r by omega, Finset.sum_range_add]
    rw [hsum2, hsum1]
    have htop : ∑ i ∈ range r, h (r + ((L - r) + i)) ≤ (r : ℚ) := by
      calc
        _ ≤ ∑ _i ∈ range r, (1 : ℚ) := sum_le_sum (fun i _ => (hh _).2)
        _ = (r : ℚ) := by simp
    have hbot : 0 ≤ ∑ i ∈ range r, h i := sum_nonneg (fun i _ => (hh _).1)
    linarith

/-- Bijection between ZMod (p * W) and Fin p x Fin W via Euclidean division by W. -/
private def zmodProdEquiv {q p W : ℕ} [NeZero q] (hW : 0 < W) (_hp : 0 < p) (hq : q = p * W) :
    ZMod q ≃ Fin p × Fin W where
  toFun b :=
    (⟨b.val / W, (Nat.div_lt_iff_lt_mul hW).mpr (by rw [← hq]; exact b.val_lt)⟩,
     ⟨b.val % W, Nat.mod_lt _ hW⟩)
  invFun yr := ((yr.1.val * W + yr.2.val : ℕ) : ZMod q)
  left_inv b := by
    dsimp only
    have h : b.val / W * W + b.val % W = b.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod b.val W
    rw [h, ZMod.natCast_zmod_val]
  right_inv yr := by
    rcases yr with ⟨y, r⟩
    have hlt : y.val * W + r.val < q := by
      rw [hq]
      have hy : y.val + 1 ≤ p := y.isLt
      have hr : r.val < W := r.isLt
      have hmul : (y.val + 1) * W ≤ p * W := Nat.mul_le_mul_right W hy
      linarith
    have hval : (((y.val * W + r.val : ℕ) : ZMod q)).val = y.val * W + r.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · simp only [hval]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt r.isLt, zero_add]
    · simp only [hval]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- Cyclic shift on Fin p shifting y by 1 mod p. -/
private def finSuccEquiv (p : ℕ) (hp : 0 < p) : Fin p ≃ Fin p where
  toFun y := if h : y.val + 1 < p then ⟨y.val + 1, h⟩ else ⟨0, hp⟩
  invFun y := if h : y.val = 0 then ⟨p - 1, by omega⟩ else ⟨y.val - 1, by omega⟩
  left_inv y := by
    ext
    by_cases h : y.val + 1 < p
    · simp only [h, ↓reduceDIte]
      have hne : y.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have : y.val = p - 1 := by have := y.isLt; omega
      simp only [this]
  right_inv y := by
    ext
    by_cases h : y.val = 0
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ (p - 1 + 1 < p) := by omega
      simp only [hnot, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt : y.val - 1 + 1 < p := by have := y.isLt; omega
      simp only [hlt, ↓reduceDIte]
      omega

/-- Periodicity of the averaged grid function in the offset coordinate modulo W. -/
private lemma grid_expect_add_W {q p W : ℕ} [NeZero q] (hp : 0 < p) (hq : q = p * W)
    (f : ZMod q → ℚ) (r : ℕ) :
    (𝔼 y : Fin p, f (((y.val * W : ℕ) : ZMod q) + ((r + W : ℕ) : ZMod q))) =
      (𝔼 y : Fin p, f (((y.val * W : ℕ) : ZMod q) + (r : ZMod q))) := by
  let τ := finSuccEquiv p hp
  refine Fintype.expect_equiv τ _ _ ?_
  intro y
  congr 1
  have hterm : (((τ y).val * W : ℕ) : ZMod q) =
      (((y.val * W : ℕ) : ZMod q) + (W : ZMod q)) := by
    simp only [τ, finSuccEquiv, Equiv.coe_fn_mk]
    by_cases h : y.val + 1 < p
    · simp only [h, ↓reduceDIte]
      push_cast
      ring
    · simp only [h, ↓reduceDIte, zero_mul, Nat.cast_zero]
      have hy : y.val + 1 = p := by have := y.isLt; omega
      have hqeq : ((y.val * W + W : ℕ) : ZMod q) = 0 := by
        have hmul : y.val * W + W = q := by
          rw [hq]
          calc
            y.val * W + W = (y.val + 1) * W := by ring
            _ = p * W := congrArg (· * W) hy
        rw [hmul, ZMod.natCast_self]
      rw [Nat.cast_add] at hqeq
      exact hqeq.symm
  rw [Nat.cast_add, hterm]
  ring

private lemma grid_expect_add_mul_W {q p W : ℕ} [NeZero q] (hp : 0 < p) (hq : q = p * W)
    (f : ZMod q → ℚ) (k r : ℕ) :
    (𝔼 y : Fin p, f (((y.val * W : ℕ) : ZMod q) + ((k * W + r : ℕ) : ZMod q))) =
      (𝔼 y : Fin p, f (((y.val * W : ℕ) : ZMod q) + (r : ZMod q))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1) * W + r = (k * W + r) + W := by ring
    rw [hstep, grid_expect_add_W hp hq f (k * W + r), ih]

/-- Sum of a W-periodic function over range (Q * W) equals Q times its sum over range W. -/
private lemma sum_range_mul_periodic (W Q : ℕ) (g : ℕ → ℚ)
    (hper : ∀ k r, g (k * W + r) = g r) :
    (∑ t ∈ range (Q * W), g t) = (Q : ℚ) * ∑ r ∈ range W, g r := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have htail : ∑ r ∈ range W, g (Q * W + r) = ∑ r ∈ range W, g r :=
      sum_congr rfl (fun r _ => hper Q r)
    rw [htail]
    push_cast
    ring

/-- One-dimensional grid-vs-uniform TV bound on ZMod (p * W). -/
private lemma expect_grid_sub_uniform_le {q L W p : ℕ} [NeZero q]
    (hL : 0 < L) (hW : 0 < W) (hp : 0 < p) (hq : q = p * W)
    (f : ZMod q → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (𝔼 e : Fin L, 𝔼 y : Fin p, f (((y.val * W : ℕ) : ZMod q) + (e.val : ZMod q))) -
      (𝔼 b : ZMod q, f b) ≤ ((W - 1 : ℕ) : ℚ) / (L : ℚ) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  let g : ℕ → ℚ := fun r => 𝔼 y : Fin p, f (((y.val * W : ℕ) : ZMod q) + (r : ZMod q))
  have hg_bounds : ∀ r, 0 ≤ g r ∧ g r ≤ 1 := by
    intro r
    refine ⟨expect_nonneg (fun y _ => (hf _).1), ?_⟩
    calc
      g r ≤ 𝔼 _y : Fin p, (1 : ℚ) := expect_le_expect (fun y _ => (hf _).2)
      _ = 1 := Fintype.expect_const _
  have hper : ∀ k r, g (k * W + r) = g r := fun k r => grid_expect_add_mul_W hp hq f k r
  have hunif : (𝔼 b : ZMod q, f b) = (∑ r ∈ range W, g r) / (W : ℚ) := by
    have heq := Fintype.expect_equiv (zmodProdEquiv hW hp hq) f
      (fun yr : Fin p × Fin W => f (((yr.1.val * W + yr.2.val : ℕ) : ZMod q))) (by
        intro b
        simp only [zmodProdEquiv, Equiv.coe_fn_mk]
        have h : b.val / W * W + b.val % W = b.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod b.val W
        rw [h, ZMod.natCast_zmod_val])
    rw [heq, expect_prod_type, Finset.expect_comm]
    have hcast : (𝔼 r : Fin W, 𝔼 y : Fin p, f (((y.val * W + r.val : ℕ) : ZMod q))) =
        𝔼 r : Fin W, g r.val := by
      refine expect_congr rfl (fun r _ => expect_congr rfl (fun y _ => ?_))
      congr 1
      push_cast
      rfl
    rw [hcast, expect_fin_eq_sum_range_div W g]
  have hWq : (0 : ℚ) < (W : ℚ) := by positivity
  have hLq : (0 : ℚ) < (L : ℚ) := by positivity
  have hsumW : (∑ r ∈ range W, g r) = (W : ℚ) * (𝔼 b : ZMod q, f b) := by
    rw [hunif, mul_div_cancel₀ _ hWq.ne']
  have hL_eq : 𝔼 e : Fin L, g e.val = (∑ t ∈ range L, g t) / (L : ℚ) :=
    expect_fin_eq_sum_range_div L g
  change (𝔼 e : Fin L, g e.val) - (𝔼 b : ZMod q, f b) ≤ ((W - 1 : ℕ) : ℚ) / (L : ℚ)
  rw [hL_eq]
  rw [sub_le_iff_le_add, div_le_iff₀ hLq]
  let Q := L / W
  let R := L % W
  have hLdecomp : Q * W + R = L := by
    dsimp only [Q, R]; rw [Nat.mul_comm]; exact Nat.div_add_mod L W
  have hRle : R ≤ W - 1 := by
    have := Nat.mod_lt L hW
    dsimp only [R]; omega
  have hsumL : (∑ t ∈ range L, g t) =
      (Q : ℚ) * (W : ℚ) * (𝔼 b : ZMod q, f b) + ∑ j ∈ range R, g (Q * W + j) := by
    rw [← hLdecomp, Finset.sum_range_add, sum_range_mul_periodic W Q g hper, hsumW]
    ring
  have hRtop : ∑ j ∈ range R, g (Q * W + j) ≤ (R : ℚ) := by
    calc
      _ ≤ ∑ _j ∈ range R, (1 : ℚ) := sum_le_sum (fun j _ => (hg_bounds _).2)
      _ = (R : ℚ) := by simp
  have hE_nonneg : 0 ≤ (𝔼 b : ZMod q, f b) := expect_nonneg (fun b _ => (hf _).1)
  have hRq : (R : ℚ) ≤ ((W - 1 : ℕ) : ℚ) := by exact_mod_cast hRle
  have hLq_decomp : (L : ℚ) = (Q : ℚ) * (W : ℚ) + (R : ℚ) := by exact_mod_cast hLdecomp.symm
  have hR_nonneg : (0 : ℚ) ≤ (R : ℚ) := by positivity
  rw [hsumL, add_mul, div_mul_cancel₀ _ hLq.ne', hLq_decomp]
  nlinarith

/-- Generic m-coordinate hybrid telescoping bound for product expectations. -/
private lemma expect_pi_sub_le {A B C : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {m : ℕ} (φ : Fin m → A → C) (ψ : Fin m → B → C) (ε : ℚ)
    (h1d : ∀ (i : Fin m) (f : C → ℚ), (∀ c, 0 ≤ f c ∧ f c ≤ 1) →
      (𝔼 a : A, f (φ i a)) - (𝔼 b : B, f (ψ i b)) ≤ ε)
    (v : (Fin m → C) → ℚ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    (𝔼 a : Fin m → A, v (fun i => φ i (a i))) -
      (𝔼 b : Fin m → B, v (fun i => ψ i (b i))) ≤ (m : ℚ) * ε := by
  induction m with
  | zero =>
    have ha : (𝔼 a : Fin 0 → A, v (fun i => φ i (a i))) = v Fin.elim0 := by
      have hcongr : (𝔼 a : Fin 0 → A, v (fun i => φ i (a i))) = 𝔼 _a : Fin 0 → A, v Fin.elim0 :=
        expect_congr rfl (fun a _ => congrArg v (funext fun i => i.elim0))
      rw [hcongr, Fintype.expect_const]
    have hb : (𝔼 b : Fin 0 → B, v (fun i => ψ i (b i))) = v Fin.elim0 := by
      have hcongr : (𝔼 b : Fin 0 → B, v (fun i => ψ i (b i))) = 𝔼 _b : Fin 0 → B, v Fin.elim0 :=
        expect_congr rfl (fun b _ => congrArg v (funext fun i => i.elim0))
      rw [hcongr, Fintype.expect_const]
    rw [ha, hb]
    simp
  | succ m ih =>
    let eA : A × (Fin m → A) ≃ (Fin (m + 1) → A) := (Fin.consEquiv (fun _ => A))
    let eB : B × (Fin m → B) ≃ (Fin (m + 1) → B) := (Fin.consEquiv (fun _ => B))
    have hA : (𝔼 a : Fin (m + 1) → A, v (fun i => φ i (a i))) =
        𝔼 a' : Fin m → A, 𝔼 a0 : A, v (Fin.cons (φ 0 a0) (fun i => φ i.succ (a' i))) := by
      rw [← Fintype.expect_equiv eA
        (fun p : A × (Fin m → A) => v (fun i => φ i (eA p i)))
        (fun a : Fin (m + 1) → A => v (fun i => φ i (a i))) (fun _ => rfl)]
      rw [expect_prod_type, Finset.expect_comm]
      refine expect_congr rfl (fun a' _ => expect_congr rfl (fun a0 _ => congrArg v ?_))
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [eA]
    have hB : (𝔼 b : Fin (m + 1) → B, v (fun i => ψ i (b i))) =
        𝔼 b0 : B, 𝔼 b' : Fin m → B, v (Fin.cons (ψ 0 b0) (fun i => ψ i.succ (b' i))) := by
      rw [← Fintype.expect_equiv eB
        (fun p : B × (Fin m → B) => v (fun i => ψ i (eB p i)))
        (fun b : Fin (m + 1) → B => v (fun i => ψ i (b i))) (fun _ => rfl)]
      rw [expect_prod_type]
      refine expect_congr rfl (fun b0 _ => expect_congr rfl (fun b' _ => congrArg v ?_))
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [eB]
    let H : ℚ := 𝔼 b0 : B, 𝔼 a' : Fin m → A, v (Fin.cons (ψ 0 b0) (fun i => φ i.succ (a' i)))
    have hstep1 : (𝔼 a' : Fin m → A, 𝔼 a0 : A, v (Fin.cons (φ 0 a0) (fun i => φ i.succ (a' i)))) - H ≤ ε := by
      have hH : H = 𝔼 a' : Fin m → A, 𝔼 b0 : B, v (Fin.cons (ψ 0 b0) (fun i => φ i.succ (a' i))) := by
        dsimp only [H]; rw [Finset.expect_comm]
      rw [hH, ← expect_sub_distrib]
      calc
        _ ≤ 𝔼 _a' : Fin m → A, ε :=
          expect_le_expect (fun a' _ => h1d 0 (fun c => v (Fin.cons c (fun i => φ i.succ (a' i))))
            (fun c => hv _))
        _ = ε := Fintype.expect_const _
    have hstep2 : H - (𝔼 b0 : B, 𝔼 b' : Fin m → B, v (Fin.cons (ψ 0 b0) (fun i => ψ i.succ (b' i)))) ≤
        (m : ℚ) * ε := by
      dsimp only [H]
      rw [← expect_sub_distrib]
      calc
        _ ≤ 𝔼 _b0 : B, ((m : ℚ) * ε) :=
          expect_le_expect (fun b0 _ => ih (fun i => φ i.succ) (fun i => ψ i.succ)
            (fun i f hf => h1d i.succ f hf)
            (fun x => v (Fin.cons (ψ 0 b0) x)) (fun x => hv _))
        _ = (m : ℚ) * ε := Fintype.expect_const _
    rw [hA, hB]
    push_cast
    linarith

/-- Averaging pigeonhole: some element attains at least the expectation. -/
private lemma exists_expect_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    ∃ a : α, (𝔼 x : α, f x) ≤ f a := by
  by_contra h
  push Not at h
  have hlt : (𝔼 x : α, f x) < 𝔼 _x : α, (𝔼 y : α, f y) := by
    apply Finset.expect_lt_expect
    · intro x _; exact le_of_lt (h x)
    · obtain ⟨a⟩ := ‹Nonempty α›
      exact ⟨a, Finset.mem_univ a, h a⟩
  rw [Fintype.expect_const] at hlt
  exact lt_irrefl _ hlt

end PneNPRoundAvg

open Finset in
open scoped BigOperators in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R2.H1 := by
  intro Z _ _ q L W p m _ hL hW hp hq v hv c
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  let ε : ℚ := ((W - 1 : ℕ) : ℚ) / (L : ℚ)
  let grid : (Fin m → Fin L) → (Fin m → ℕ) → Fin m → ZMod q :=
    fun e y i => ((y i * W : ℕ) : ZMod q) + ((e i).val : ZMod q)
  have hterm1 : ∀ (z : Z) (s : ZMod q),
      (𝔼 u : Fin m → Fin L, v z (fun i => c z s i + ((u i).val : ZMod q))) -
        (𝔼 e : Fin m → Fin L, v z (grid e (fun i => (c z s i).val / W))) ≤ (m : ℚ) * ε := by
    intro z s
    have hphi : ∀ (u : Fin m → Fin L),
        (fun i => c z s i + ((u i).val : ZMod q)) =
          (fun i => (((c z s i).val / W * W : ℕ) : ZMod q) +
            (((c z s i).val % W + (u i).val : ℕ) : ZMod q)) := by
      intro u
      funext i
      have hdiv : (c z s i).val / W * W + (c z s i).val % W = (c z s i).val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (c z s i).val W
      have hc : c z s i =
          (((c z s i).val / W * W : ℕ) : ZMod q) + (((c z s i).val % W : ℕ) : ZMod q) := by
        rw [← Nat.cast_add, hdiv, ZMod.natCast_zmod_val]
      conv_lhs => rw [hc]
      push_cast
      ring
    have hrew : (𝔼 u : Fin m → Fin L, v z (fun i => c z s i + ((u i).val : ZMod q))) =
        𝔼 u : Fin m → Fin L, v z (fun i => (((c z s i).val / W * W : ℕ) : ZMod q) +
          (((c z s i).val % W + (u i).val : ℕ) : ZMod q)) :=
      expect_congr rfl (fun u _ => congrArg (v z) (hphi u))
    rw [hrew]
    apply PneNPRoundAvg.expect_pi_sub_le
      (fun i (u : Fin L) => (((c z s i).val / W * W : ℕ) : ZMod q) +
        (((c z s i).val % W + u.val : ℕ) : ZMod q))
      (fun i (e : Fin L) => (((c z s i).val / W * W : ℕ) : ZMod q) + ((e.val : ℕ) : ZMod q))
      ε _ (v z) (hv z)
    intro i f hf
    have hmod : (c z s i).val % W ≤ W - 1 := by
      have := Nat.mod_lt (c z s i).val hW; omega
    have hstep := PneNPRoundAvg.expect_shift_sub_le hL ((c z s i).val % W)
      (((c z s i).val / W * W : ℕ) : ZMod q) f hf
    have hle : (((c z s i).val % W : ℕ) : ℚ) / (L : ℚ) ≤ ε := by
      dsimp only [ε]
      gcongr
    exact hstep.trans hle
  have hterm2 : ∀ (z : Z),
      (𝔼 e : Fin m → Fin L, 𝔼 y : Fin m → Fin p, v z (grid e (fun i => (y i).val))) -
        (𝔼 b : Fin m → ZMod q, v z b) ≤ (m : ℚ) * ε := by
    intro z
    let equivEY : (Fin m → Fin L × Fin p) ≃ (Fin m → Fin L) × (Fin m → Fin p) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrew : (𝔼 e : Fin m → Fin L, 𝔼 y : Fin m → Fin p, v z (grid e (fun i => (y i).val))) =
        𝔼 ey : Fin m → Fin L × Fin p,
          v z (fun i => (((ey i).2.val * W : ℕ) : ZMod q) + (((ey i).1.val : ℕ) : ZMod q)) := by
      rw [← PneNPRoundAvg.expect_prod_type (fun p : (Fin m → Fin L) × (Fin m → Fin p) =>
        v z (grid p.1 (fun i => (p.2 i).val)))]
      symm
      exact Fintype.expect_equiv equivEY _ _ (fun _ => rfl)
    rw [hrew]
    apply PneNPRoundAvg.expect_pi_sub_le
      (fun _ (ey : Fin L × Fin p) => ((ey.2.val * W : ℕ) : ZMod q) + ((ey.1.val : ℕ) : ZMod q))
      (fun _ (b : ZMod q) => b)
      ε _ (v z) (hv z)
    intro _ f hf
    rw [PneNPRoundAvg.expect_prod_type]
    exact PneNPRoundAvg.expect_grid_sub_uniform_le hL hW hp hq f hf
  let F : (Fin m → Fin L) → ℚ := fun e =>
    𝔼 z : Z, ((𝔼 s : ZMod q, v z (grid e (fun i => (c z s i).val / W))) -
      (𝔼 y : Fin m → Fin p, v z (grid e (fun i => (y i).val))))
  have havg :
      (𝔼 z : Z, ((𝔼 s : ZMod q, 𝔼 u : Fin m → Fin L, v z (fun i => c z s i + ((u i).val : ZMod q))) -
        (𝔼 b : Fin m → ZMod q, v z b))) ≤
        (𝔼 e : Fin m → Fin L, F e) + 2 * (m : ℚ) * ε := by
    have hF_swap : (𝔼 e : Fin m → Fin L, F e) =
        𝔼 z : Z, ((𝔼 s : ZMod q, 𝔼 e : Fin m → Fin L, v z (grid e (fun i => (c z s i).val / W))) -
          (𝔼 e : Fin m → Fin L, 𝔼 y : Fin m → Fin p, v z (grid e (fun i => (y i).val)))) := by
      dsimp only [F]
      rw [Finset.expect_comm]
      refine expect_congr rfl (fun z _ => ?_)
      rw [expect_sub_distrib, Finset.expect_comm]
    rw [hF_swap]
    have hconst : 2 * (m : ℚ) * ε = 𝔼 _z : Z, (2 * (m : ℚ) * ε) := (Fintype.expect_const _).symm
    rw [hconst, ← expect_add_distrib]
    refine expect_le_expect (fun z _ => ?_)
    have h1 : (𝔼 s : ZMod q, 𝔼 u : Fin m → Fin L, v z (fun i => c z s i + ((u i).val : ZMod q))) -
        (𝔼 s : ZMod q, 𝔼 e : Fin m → Fin L, v z (grid e (fun i => (c z s i).val / W))) ≤
          (m : ℚ) * ε := by
      rw [← expect_sub_distrib]
      calc
        _ ≤ 𝔼 _s : ZMod q, ((m : ℚ) * ε) := expect_le_expect (fun s _ => hterm1 z s)
        _ = (m : ℚ) * ε := Fintype.expect_const _
    have h2 := hterm2 z
    linarith
  obtain ⟨e, he⟩ := PneNPRoundAvg.exists_expect_le F
  exact ⟨e, havg.trans (by dsimp only [F, grid, ε] at he ⊢; linarith)⟩

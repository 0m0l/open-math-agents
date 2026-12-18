import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-!
# Proof of `Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1`

Proves the crossing-rank decomposition bound `r + s ≤ C * 2 ^ n * (2 ^ k) ^ n` for the
four-site matching source tensor `X = make 0 1 2 3 k C n`:
- `V = wire 0 2 ⊗ wire 1 3` has `(02|13)`-rank `1` and `(03|12)`-rank `4`;
  symmetrically `W = wire 0 3 ⊗ wire 1 2` has `(02|13)`-rank `4` and `(03|12)`-rank `1`.
- By multiplicativity of cut-rank under tensor product (`mul`), `V^k` has ranks `(1, 4^k)`
  and `W^k` has ranks `(4^k, 1)`.
- Expanding `(V^k ⊕ W^k)^n` over all `2^n` binary choices `σ : Fin n → Bool`, each branch
  has either `2 * #W ≤ n` (yielding `(02|13)`-rank `(4^k)^(#W) ≤ (2^k)^n`) or
  `2 * #V ≤ n` (yielding `(03|12)`-rank `(4^k)^(#V) ≤ (2^k)^n`).
- Summing over all `2^n` branches and lifting through `C` direct-sum copies gives
  `r + s ≤ C * 2 ^ n * (2 ^ k) ^ n`.
-/

namespace Erdos20CrossingAux

open Finset

private abbrev T4 := Σ d : Fin 4 → ℕ, (∀ j, Fin (d j)) → ℂ

private abbrev tOne : T4 := ⟨fun _ => 1, fun _ => 1⟩

private abbrev tZero : T4 := ⟨fun _ => 1, fun _ => 0⟩

private abbrev mulFn {d₁ d₂ : Fin 4 → ℕ}
    (F₁ : (∀ j, Fin (d₁ j)) → ℂ) (F₂ : (∀ j, Fin (d₂ j)) → ℂ) :
    (∀ j, Fin (d₁ j * d₂ j)) → ℂ :=
  fun z =>
    F₁ (fun j => (finProdFinEquiv.symm (z j)).1) *
    F₂ (fun j => (finProdFinEquiv.symm (z j)).2)

private abbrev tMul (X Y : T4) : T4 :=
  ⟨fun j => X.1 j * Y.1 j, mulFn X.2 Y.2⟩

private abbrev tAddGen {J : Type} [Fintype J]
    (X Y : Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ) :
    Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ :=
  ⟨fun j => X.1 j + Y.1 j, fun z =>
    if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
    else if h' : ∀ j, X.1 j ≤ z j then
      Y.2 (fun j => ⟨z j - X.1 j, by
        have : (z j : ℕ) < X.1 j + Y.1 j := (z j).2
        have := h' j
        omega⟩) else 0⟩

private abbrev tAdd (X Y : T4) : T4 := tAddGen X Y

private def leftExt (X Y : T4) : (∀ j, Fin (X.1 j + Y.1 j)) → ℂ :=
  fun z => if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩) else 0

private def rightExt (X Y : T4) : (∀ j, Fin (X.1 j + Y.1 j)) → ℂ :=
  fun z =>
    if h' : ∀ j, X.1 j ≤ z j then
      Y.2 (fun j => ⟨z j - X.1 j, by
        have : (z j : ℕ) < X.1 j + Y.1 j := (z j).2
        have := h' j
        omega⟩)
    else 0

private lemma tAdd_val_eq (X Y : T4) (z : ∀ j, Fin (X.1 j + Y.1 j)) :
    (tAdd X Y).2 z = leftExt X Y z + rightExt X Y z := by
  unfold leftExt rightExt
  dsimp only
  by_cases h : ∀ j, (z j : ℕ) < X.1 j
  · have hnot : ¬ ∀ j, X.1 j ≤ (z j : ℕ) := fun h' => by
      have h0 := h 0
      have h0' := h' 0
      omega
    rw [dif_pos h, dif_pos h, dif_neg hnot, add_zero]
  · rw [dif_neg h, dif_neg h, zero_add]
    by_cases h' : ∀ j, X.1 j ≤ (z j : ℕ)
    · rw [dif_pos h', dif_pos h']
    · rw [dif_neg h', dif_neg h']

private abbrev tWireGen {J : Type} [DecidableEq J] (a b : J) :
    Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ :=
  ⟨fun j => if j = a ∨ j = b then 2 else 1,
    fun z => if (z a : ℕ) = z b then 1 else 0⟩

private abbrev tWire (a b : Fin 4) : T4 := tWireGen a b

private abbrev tPow (X : T4) (n : ℕ) : T4 :=
  Nat.rec tOne (fun _ Z => tMul Z X) n

private abbrev tCopies (X : T4) (c : ℕ) : T4 :=
  Nat.rec tZero (fun _ Z => tAdd Z X) c

private def HasCutA (d : Fin 4 → ℕ) (F : (∀ j, Fin (d j)) → ℂ) (r : ℕ) : Prop :=
  ∃ (f : Fin r → Fin (d 0) → Fin (d 2) → ℂ) (g : Fin r → Fin (d 1) → Fin (d 3) → ℂ),
    ∀ z, F z = ∑ i : Fin r, f i (z 0) (z 2) * g i (z 1) (z 3)

private def HasCutB (d : Fin 4 → ℕ) (F : (∀ j, Fin (d j)) → ℂ) (s : ℕ) : Prop :=
  ∃ (u : Fin s → Fin (d 0) → Fin (d 3) → ℂ) (v : Fin s → Fin (d 1) → Fin (d 2) → ℂ),
    ∀ z, F z = ∑ i : Fin s, u i (z 0) (z 3) * v i (z 1) (z 2)

private abbrev HasCrossing (d : Fin 4 → ℕ) (F : (∀ j, Fin (d j)) → ℂ) (r s : ℕ) : Prop :=
  ∃ (f : Fin r → Fin (d 0) → Fin (d 2) → ℂ) (g : Fin r → Fin (d 1) → Fin (d 3) → ℂ)
    (u : Fin s → Fin (d 0) → Fin (d 3) → ℂ) (v : Fin s → Fin (d 1) → Fin (d 2) → ℂ),
    ∀ z, F z = (∑ i, f i (z 0) (z 2) * g i (z 1) (z 3)) +
      ∑ i, u i (z 0) (z 3) * v i (z 1) (z 2)

private lemma hasCrossing_zero (d : Fin 4 → ℕ) :
    HasCrossing d (fun _ => 0) 0 0 :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => by simp⟩

private lemma hasCrossing_of_cutA {d : Fin 4 → ℕ} {F : (∀ j, Fin (d j)) → ℂ} {r : ℕ}
    (h : HasCutA d F r) : HasCrossing d F r 0 := by
  rcases h with ⟨f, g, hfg⟩
  exact ⟨f, g, Fin.elim0, Fin.elim0, fun z => by simp [hfg z]⟩

private lemma hasCrossing_of_cutB {d : Fin 4 → ℕ} {F : (∀ j, Fin (d j)) → ℂ} {s : ℕ}
    (h : HasCutB d F s) : HasCrossing d F 0 s := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨Fin.elim0, Fin.elim0, u, v, fun z => by simp [huv z]⟩

private lemma hasCrossing_add {d : Fin 4 → ℕ} {F₁ F₂ : (∀ j, Fin (d j)) → ℂ}
    {r₁ s₁ r₂ s₂ : ℕ}
    (h₁ : HasCrossing d F₁ r₁ s₁) (h₂ : HasCrossing d F₂ r₂ s₂) :
    HasCrossing d (fun z => F₁ z + F₂ z) (r₁ + r₂) (s₁ + s₂) := by
  rcases h₁ with ⟨f₁, g₁, u₁, v₁, h₁⟩
  rcases h₂ with ⟨f₂, g₂, u₂, v₂, h₂⟩
  refine ⟨Fin.addCases f₁ f₂, Fin.addCases g₁ g₂, Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, ?_⟩
  intro z
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [h₁ z, h₂ z]
  ring

private lemma hasCrossing_finset_sum {α : Type*} [DecidableEq α] {d : Fin 4 → ℕ}
    (t : Finset α) (G : α → (∀ j, Fin (d j)) → ℂ) (M : ℕ)
    (hG : ∀ x ∈ t, ∃ r s, r + s ≤ M ∧ HasCrossing d (G x) r s) :
    ∃ r s, r + s ≤ t.card * M ∧ HasCrossing d (fun z => ∑ x ∈ t, G x z) r s := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simp, ?_⟩
    simpa only [Finset.sum_empty] using hasCrossing_zero d
  | @insert a s ha ih =>
    rcases hG a (Finset.mem_insert_self a s) with ⟨ra, sa, hba, hca⟩
    rcases ih (fun x hx => hG x (Finset.mem_insert_of_mem hx)) with ⟨rs, ss, hbs, hcs⟩
    refine ⟨ra + rs, sa + ss, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
      omega
    · have hadd := hasCrossing_add hca hcs
      simpa only [Finset.sum_insert ha] using hadd

private lemma hasCutA_one : HasCutA tOne.1 tOne.2 1 :=
  ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ => by simp⟩

private lemma hasCutB_one : HasCutB tOne.1 tOne.2 1 :=
  ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ => by simp⟩

private lemma hasCutA_mul {d₁ d₂ : Fin 4 → ℕ}
    {F₁ : (∀ j, Fin (d₁ j)) → ℂ} {F₂ : (∀ j, Fin (d₂ j)) → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasCutA d₁ F₁ r₁) (h₂ : HasCutA d₂ F₂ r₂) :
    HasCutA (fun j => d₁ j * d₂ j) (mulFn F₁ F₂) (r₁ * r₂) := by
  rcases h₁ with ⟨f₁, g₁, h₁⟩
  rcases h₂ with ⟨f₂, g₂, h₂⟩
  refine ⟨fun i z0 z2 =>
      f₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm z0).1 (finProdFinEquiv.symm z2).1 *
      f₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm z0).2 (finProdFinEquiv.symm z2).2,
    fun i z1 z3 =>
      g₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm z1).1 (finProdFinEquiv.symm z3).1 *
      g₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm z1).2 (finProdFinEquiv.symm z3).2, ?_⟩
  intro z
  unfold mulFn
  rw [h₁, h₂, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => ?_
  dsimp only
  ring

private lemma hasCutB_mul {d₁ d₂ : Fin 4 → ℕ}
    {F₁ : (∀ j, Fin (d₁ j)) → ℂ} {F₂ : (∀ j, Fin (d₂ j)) → ℂ} {s₁ s₂ : ℕ}
    (h₁ : HasCutB d₁ F₁ s₁) (h₂ : HasCutB d₂ F₂ s₂) :
    HasCutB (fun j => d₁ j * d₂ j) (mulFn F₁ F₂) (s₁ * s₂) := by
  rcases h₁ with ⟨u₁, v₁, h₁⟩
  rcases h₂ with ⟨u₂, v₂, h₂⟩
  refine ⟨fun i z0 z3 =>
      u₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm z0).1 (finProdFinEquiv.symm z3).1 *
      u₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm z0).2 (finProdFinEquiv.symm z3).2,
    fun i z1 z2 =>
      v₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm z1).1 (finProdFinEquiv.symm z2).1 *
      v₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm z1).2 (finProdFinEquiv.symm z2).2, ?_⟩
  intro z
  unfold mulFn
  rw [h₁, h₂, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => ?_
  dsimp only
  ring

private lemma hasCutA_pow (X : T4) (r : ℕ) (hX : HasCutA X.1 X.2 r) (k : ℕ) :
    HasCutA (tPow X k).1 (tPow X k).2 (r ^ k) := by
  induction k with
  | zero => exact hasCutA_one
  | succ k ih =>
    rw [pow_succ]
    exact hasCutA_mul ih hX

private lemma hasCutB_pow (X : T4) (s : ℕ) (hX : HasCutB X.1 X.2 s) (k : ℕ) :
    HasCutB (tPow X k).1 (tPow X k).2 (s ^ k) := by
  induction k with
  | zero => exact hasCutB_one
  | succ k ih =>
    rw [pow_succ]
    exact hasCutB_mul ih hX

private lemma fin2_delta_sum (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (if a = b then (1 : ℂ) else 0) =
      ∑ i : Fin 2, (if a = i.1 then (1 : ℂ) else 0) * (if b = i.1 then (1 : ℂ) else 0) := by
  rw [Fin.sum_univ_two]
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp

private lemma hasCutA_wire02 : HasCutA (tWire 0 2).1 (tWire 0 2).2 1 :=
  ⟨fun _ z0 z2 => if (z0 : ℕ) = z2 then 1 else 0, fun _ _ _ => 1, fun z => by simp⟩

private lemma hasCutA_wire13 : HasCutA (tWire 1 3).1 (tWire 1 3).2 1 :=
  ⟨fun _ _ _ => 1, fun _ z1 z3 => if (z1 : ℕ) = z3 then 1 else 0, fun z => by simp⟩

private lemma hasCutB_wire02 : HasCutB (tWire 0 2).1 (tWire 0 2).2 2 := by
  refine ⟨fun i z0 _ => if (z0 : ℕ) = i.1 then 1 else 0,
    fun i _ z2 => if (z2 : ℕ) = i.1 then 1 else 0, ?_⟩
  intro z
  have h0 : (z 0 : ℕ) < 2 := (z 0).2
  have h2 : (z 2 : ℕ) < 2 := (z 2).2
  exact fin2_delta_sum (z 0) (z 2) h0 h2

private lemma hasCutB_wire13 : HasCutB (tWire 1 3).1 (tWire 1 3).2 2 := by
  refine ⟨fun i _ z3 => if (z3 : ℕ) = i.1 then 1 else 0,
    fun i z1 _ => if (z1 : ℕ) = i.1 then 1 else 0, ?_⟩
  intro z
  have h1 : (z 1 : ℕ) < 2 := (z 1).2
  have h3 : (z 3 : ℕ) < 2 := (z 3).2
  simpa [mul_comm] using fin2_delta_sum (z 1) (z 3) h1 h3

private lemma hasCutB_wire03 : HasCutB (tWire 0 3).1 (tWire 0 3).2 1 :=
  ⟨fun _ z0 z3 => if (z0 : ℕ) = z3 then 1 else 0, fun _ _ _ => 1, fun z => by simp⟩

private lemma hasCutB_wire12 : HasCutB (tWire 1 2).1 (tWire 1 2).2 1 :=
  ⟨fun _ _ _ => 1, fun _ z1 z2 => if (z1 : ℕ) = z2 then 1 else 0, fun z => by simp⟩

private lemma hasCutA_wire03 : HasCutA (tWire 0 3).1 (tWire 0 3).2 2 := by
  refine ⟨fun i z0 _ => if (z0 : ℕ) = i.1 then 1 else 0,
    fun i _ z3 => if (z3 : ℕ) = i.1 then 1 else 0, ?_⟩
  intro z
  have h0 : (z 0 : ℕ) < 2 := (z 0).2
  have h3 : (z 3 : ℕ) < 2 := (z 3).2
  exact fin2_delta_sum (z 0) (z 3) h0 h3

private lemma hasCutA_wire12 : HasCutA (tWire 1 2).1 (tWire 1 2).2 2 := by
  refine ⟨fun i _ z2 => if (z2 : ℕ) = i.1 then 1 else 0,
    fun i z1 _ => if (z1 : ℕ) = i.1 then 1 else 0, ?_⟩
  intro z
  have h1 : (z 1 : ℕ) < 2 := (z 1).2
  have h2 : (z 2 : ℕ) < 2 := (z 2).2
  simpa [mul_comm] using fin2_delta_sum (z 1) (z 2) h1 h2

private lemma forall_fin4_iff_02_13 (P : Fin 4 → Prop) :
    (∀ j : Fin 4, P j) ↔ (P 0 ∧ P 2) ∧ (P 1 ∧ P 3) := by
  constructor
  · intro h; exact ⟨⟨h 0, h 2⟩, ⟨h 1, h 3⟩⟩
  · rintro ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩ j
    fin_cases j <;> assumption

private lemma forall_fin4_iff_03_12 (P : Fin 4 → Prop) :
    (∀ j : Fin 4, P j) ↔ (P 0 ∧ P 3) ∧ (P 1 ∧ P 2) := by
  constructor
  · intro h; exact ⟨⟨h 0, h 3⟩, ⟨h 1, h 2⟩⟩
  · rintro ⟨⟨h0, h3⟩, ⟨h1, h2⟩⟩ j
    fin_cases j <;> assumption

private lemma hasCutA_leftExt (X Y : T4) (r : ℕ) (hX : HasCutA X.1 X.2 r) :
    HasCutA (fun j => X.1 j + Y.1 j) (leftExt X Y) r := by
  rcases hX with ⟨f, g, hfg⟩
  refine ⟨fun i z0 z2 =>
      if h : (z0 : ℕ) < X.1 0 ∧ (z2 : ℕ) < X.1 2 then f i ⟨z0, h.1⟩ ⟨z2, h.2⟩ else 0,
    fun i z1 z3 =>
      if h : (z1 : ℕ) < X.1 1 ∧ (z3 : ℕ) < X.1 3 then g i ⟨z1, h.1⟩ ⟨z3, h.2⟩ else 0, ?_⟩
  intro z
  unfold leftExt
  by_cases h : ∀ j, (z j : ℕ) < X.1 j
  · have h02 : (z 0 : ℕ) < X.1 0 ∧ (z 2 : ℕ) < X.1 2 := ⟨h 0, h 2⟩
    have h13 : (z 1 : ℕ) < X.1 1 ∧ (z 3 : ℕ) < X.1 3 := ⟨h 1, h 3⟩
    rw [dif_pos h]
    simpa only [dif_pos h02, dif_pos h13] using hfg (fun j => ⟨z j, h j⟩)
  · rw [dif_neg h]
    rw [forall_fin4_iff_02_13 (fun j => (z j : ℕ) < X.1 j)] at h
    by_cases h02 : (z 0 : ℕ) < X.1 0 ∧ (z 2 : ℕ) < X.1 2
    · have h13 : ¬ ((z 1 : ℕ) < X.1 1 ∧ (z 3 : ℕ) < X.1 3) := fun h13 => h ⟨h02, h13⟩
      simp [h13]
    · simp [h02]

private lemma hasCutB_leftExt (X Y : T4) (s : ℕ) (hX : HasCutB X.1 X.2 s) :
    HasCutB (fun j => X.1 j + Y.1 j) (leftExt X Y) s := by
  rcases hX with ⟨u, v, huv⟩
  refine ⟨fun i z0 z3 =>
      if h : (z0 : ℕ) < X.1 0 ∧ (z3 : ℕ) < X.1 3 then u i ⟨z0, h.1⟩ ⟨z3, h.2⟩ else 0,
    fun i z1 z2 =>
      if h : (z1 : ℕ) < X.1 1 ∧ (z2 : ℕ) < X.1 2 then v i ⟨z1, h.1⟩ ⟨z2, h.2⟩ else 0, ?_⟩
  intro z
  unfold leftExt
  by_cases h : ∀ j, (z j : ℕ) < X.1 j
  · have h03 : (z 0 : ℕ) < X.1 0 ∧ (z 3 : ℕ) < X.1 3 := ⟨h 0, h 3⟩
    have h12 : (z 1 : ℕ) < X.1 1 ∧ (z 2 : ℕ) < X.1 2 := ⟨h 1, h 2⟩
    rw [dif_pos h]
    simpa only [dif_pos h03, dif_pos h12] using huv (fun j => ⟨z j, h j⟩)
  · rw [dif_neg h]
    rw [forall_fin4_iff_03_12 (fun j => (z j : ℕ) < X.1 j)] at h
    by_cases h03 : (z 0 : ℕ) < X.1 0 ∧ (z 3 : ℕ) < X.1 3
    · have h12 : ¬ ((z 1 : ℕ) < X.1 1 ∧ (z 2 : ℕ) < X.1 2) := fun h12 => h ⟨h03, h12⟩
      simp [h12]
    · simp [h03]

private lemma hasCutA_rightExt (X Y : T4) (r : ℕ) (hY : HasCutA Y.1 Y.2 r) :
    HasCutA (fun j => X.1 j + Y.1 j) (rightExt X Y) r := by
  rcases hY with ⟨f, g, hfg⟩
  refine ⟨fun i z0 z2 =>
      if h : X.1 0 ≤ (z0 : ℕ) ∧ X.1 2 ≤ (z2 : ℕ) then
        f i ⟨z0 - X.1 0, by have hz0 : (z0 : ℕ) < X.1 0 + Y.1 0 := z0.2; omega⟩
            ⟨z2 - X.1 2, by have hz2 : (z2 : ℕ) < X.1 2 + Y.1 2 := z2.2; omega⟩
      else 0,
    fun i z1 z3 =>
      if h : X.1 1 ≤ (z1 : ℕ) ∧ X.1 3 ≤ (z3 : ℕ) then
        g i ⟨z1 - X.1 1, by have hz1 : (z1 : ℕ) < X.1 1 + Y.1 1 := z1.2; omega⟩
            ⟨z3 - X.1 3, by have hz3 : (z3 : ℕ) < X.1 3 + Y.1 3 := z3.2; omega⟩
      else 0, ?_⟩
  intro z
  unfold rightExt
  by_cases h : ∀ j, X.1 j ≤ (z j : ℕ)
  · have h02 : X.1 0 ≤ (z 0 : ℕ) ∧ X.1 2 ≤ (z 2 : ℕ) := ⟨h 0, h 2⟩
    have h13 : X.1 1 ≤ (z 1 : ℕ) ∧ X.1 3 ≤ (z 3 : ℕ) := ⟨h 1, h 3⟩
    rw [dif_pos h]
    simpa only [dif_pos h02, dif_pos h13] using
      hfg (fun j => ⟨z j - X.1 j, by have hzj : (z j : ℕ) < X.1 j + Y.1 j := (z j).2; have := h j; omega⟩)
  · rw [dif_neg h]
    rw [forall_fin4_iff_02_13 (fun j => X.1 j ≤ (z j : ℕ))] at h
    by_cases h02 : X.1 0 ≤ (z 0 : ℕ) ∧ X.1 2 ≤ (z 2 : ℕ)
    · have h13 : ¬ (X.1 1 ≤ (z 1 : ℕ) ∧ X.1 3 ≤ (z 3 : ℕ)) := fun h13 => h ⟨h02, h13⟩
      simp [h13]
    · simp [h02]

private lemma hasCutB_rightExt (X Y : T4) (s : ℕ) (hY : HasCutB Y.1 Y.2 s) :
    HasCutB (fun j => X.1 j + Y.1 j) (rightExt X Y) s := by
  rcases hY with ⟨u, v, huv⟩
  refine ⟨fun i z0 z3 =>
      if h : X.1 0 ≤ (z0 : ℕ) ∧ X.1 3 ≤ (z3 : ℕ) then
        u i ⟨z0 - X.1 0, by have hz0 : (z0 : ℕ) < X.1 0 + Y.1 0 := z0.2; omega⟩
            ⟨z3 - X.1 3, by have hz3 : (z3 : ℕ) < X.1 3 + Y.1 3 := z3.2; omega⟩
      else 0,
    fun i z1 z2 =>
      if h : X.1 1 ≤ (z1 : ℕ) ∧ X.1 2 ≤ (z2 : ℕ) then
        v i ⟨z1 - X.1 1, by have hz1 : (z1 : ℕ) < X.1 1 + Y.1 1 := z1.2; omega⟩
            ⟨z2 - X.1 2, by have hz2 : (z2 : ℕ) < X.1 2 + Y.1 2 := z2.2; omega⟩
      else 0, ?_⟩
  intro z
  unfold rightExt
  by_cases h : ∀ j, X.1 j ≤ (z j : ℕ)
  · have h03 : X.1 0 ≤ (z 0 : ℕ) ∧ X.1 3 ≤ (z 3 : ℕ) := ⟨h 0, h 3⟩
    have h12 : X.1 1 ≤ (z 1 : ℕ) ∧ X.1 2 ≤ (z 2 : ℕ) := ⟨h 1, h 2⟩
    rw [dif_pos h]
    simpa only [dif_pos h03, dif_pos h12] using
      huv (fun j => ⟨z j - X.1 j, by have hzj : (z j : ℕ) < X.1 j + Y.1 j := (z j).2; have := h j; omega⟩)
  · rw [dif_neg h]
    rw [forall_fin4_iff_03_12 (fun j => X.1 j ≤ (z j : ℕ))] at h
    by_cases h03 : X.1 0 ≤ (z 0 : ℕ) ∧ X.1 3 ≤ (z 3 : ℕ)
    · have h12 : ¬ (X.1 1 ≤ (z 1 : ℕ) ∧ X.1 2 ≤ (z 2 : ℕ)) := fun h12 => h ⟨h03, h12⟩
      simp [h12]
    · simp [h03]

private lemma hasCrossing_tAdd (X Y : T4) {r₁ s₁ r₂ s₂ : ℕ}
    (hX : HasCrossing X.1 X.2 r₁ s₁) (hY : HasCrossing Y.1 Y.2 r₂ s₂) :
    HasCrossing (tAdd X Y).1 (tAdd X Y).2 (r₁ + r₂) (s₁ + s₂) := by
  rcases hX with ⟨f₁, g₁, u₁, v₁, hX⟩
  rcases hY with ⟨f₂, g₂, u₂, v₂, hY⟩
  let X1 : T4 := ⟨X.1, fun z => ∑ i, f₁ i (z 0) (z 2) * g₁ i (z 1) (z 3)⟩
  let X2 : T4 := ⟨X.1, fun z => ∑ i, u₁ i (z 0) (z 3) * v₁ i (z 1) (z 2)⟩
  let Y1 : T4 := ⟨Y.1, fun z => ∑ i, f₂ i (z 0) (z 2) * g₂ i (z 1) (z 3)⟩
  let Y2 : T4 := ⟨Y.1, fun z => ∑ i, u₂ i (z 0) (z 3) * v₂ i (z 1) (z 2)⟩
  rcases hasCutA_leftExt X1 Y r₁ ⟨f₁, g₁, fun _ => rfl⟩ with ⟨f₁', g₁', hf₁'⟩
  rcases hasCutB_leftExt X2 Y s₁ ⟨u₁, v₁, fun _ => rfl⟩ with ⟨u₁', v₁', hu₁'⟩
  rcases hasCutA_rightExt X Y1 r₂ ⟨f₂, g₂, fun _ => rfl⟩ with ⟨f₂', g₂', hf₂'⟩
  rcases hasCutB_rightExt X Y2 s₂ ⟨u₂, v₂, fun _ => rfl⟩ with ⟨u₂', v₂', hu₂'⟩
  refine ⟨Fin.addCases f₁' f₂', Fin.addCases g₁' g₂', Fin.addCases u₁' u₂', Fin.addCases v₁' v₂', ?_⟩
  intro z
  rw [tAdd_val_eq, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hL : leftExt X Y z = leftExt X1 Y z + leftExt X2 Y z := by
    unfold leftExt
    by_cases h : ∀ j, (z j : ℕ) < X.1 j
    · simp [h, hX, X1, X2]
    · simp [h, X1, X2]
  have hR : rightExt X Y z = rightExt X Y1 z + rightExt X Y2 z := by
    unfold rightExt
    by_cases h : ∀ j, X.1 j ≤ (z j : ℕ)
    · simp [h, hY, Y1, Y2]
    · simp [h, Y1, Y2]
  rw [hL, hR, hf₁', hu₁', hf₂', hu₂']
  ring

private lemma hasCrossing_tCopies (X : T4) {r s : ℕ} (hX : HasCrossing X.1 X.2 r s) (C : ℕ) :
    HasCrossing (tCopies X C).1 (tCopies X C).2 (C * r) (C * s) := by
  induction C with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact hasCrossing_zero (fun _ => 1)
  | succ c ih =>
    have h := hasCrossing_tAdd (tCopies X c) X ih hX
    simpa [Nat.succ_mul] using h

private def branchFn (A : T4) (F₀ F₁ : (∀ j, Fin (A.1 j)) → ℂ) :
    (n : ℕ) → (Fin n → Bool) → (∀ j, Fin ((tPow A n).1 j)) → ℂ
  | 0, _ => tOne.2
  | n + 1, σ =>
    mulFn (branchFn A F₀ F₁ n (fun i => σ i.castSucc))
          (if σ (Fin.last n) then F₁ else F₀)

private def splitLastEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun σ := (fun i => σ i.castSucc, σ (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv σ := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext i
    · simp
    · simp

private lemma tPow_eq_sum_branches (A : T4) (F₀ F₁ : (∀ j, Fin (A.1 j)) → ℂ)
    (hA : ∀ z, A.2 z = F₀ z + F₁ z) (n : ℕ) (z : ∀ j, Fin ((tPow A n).1 j)) :
    (tPow A n).2 z = ∑ σ : Fin n → Bool, branchFn A F₀ F₁ n σ z := by
  induction n with
  | zero =>
    simp [branchFn]
  | succ n ih =>
    let z1 : ∀ j, Fin ((tPow A n).1 j) := fun j => (finProdFinEquiv.symm (z j)).1
    let z2 : ∀ j, Fin (A.1 j) := fun j => (finProdFinEquiv.symm (z j)).2
    change (tPow A n).2 z1 * A.2 z2 = ∑ σ : Fin (n + 1) → Bool, branchFn A F₀ F₁ (n + 1) σ z
    rw [ih z1, hA z2, Finset.sum_mul]
    symm
    rw [Fintype.sum_equiv (splitLastEquiv n) _
      (fun p : (Fin n → Bool) × Bool =>
        branchFn A F₀ F₁ n p.1 z1 * (if p.2 then F₁ else F₀) z2)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    · intro σ
      rfl

private def cntTrue {n : ℕ} (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => σ i = true).card

private def cntFalse {n : ℕ} (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => σ i = false).card

private lemma cntTrue_add_cntFalse {n : ℕ} (σ : Fin n → Bool) :
    cntTrue σ + cntFalse σ = n := by
  unfold cntTrue cntFalse
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => σ i = true)
      (Finset.univ.filter fun i : Fin n => σ i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i : Fin n => σ i = true) ∪
      (Finset.univ.filter fun i : Fin n => σ i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases σ i <;> simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

private lemma cntTrue_succ {n : ℕ} (σ : Fin (n + 1) → Bool) :
    cntTrue σ = cntTrue (fun i : Fin n => σ i.castSucc) + if σ (Fin.last n) = true then 1 else 0 := by
  unfold cntTrue
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]

private lemma cntFalse_succ {n : ℕ} (σ : Fin (n + 1) → Bool) :
    cntFalse σ = cntFalse (fun i : Fin n => σ i.castSucc) + if σ (Fin.last n) = false then 1 else 0 := by
  unfold cntFalse
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]

private lemma branchFn_hasCutA (A : T4) (F₀ F₁ : (∀ j, Fin (A.1 j)) → ℂ) (R : ℕ)
    (h0 : HasCutA A.1 F₀ 1) (h1 : HasCutA A.1 F₁ R) (n : ℕ) (σ : Fin n → Bool) :
    HasCutA (tPow A n).1 (branchFn A F₀ F₁ n σ) (R ^ cntTrue σ) := by
  induction n with
  | zero =>
    have hc : cntTrue σ = 0 := by simp [cntTrue]
    rw [hc, pow_zero]
    exact hasCutA_one
  | succ n ih =>
    rw [cntTrue_succ]
    have ih' := ih (fun i => σ i.castSucc)
    cases hlast : σ (Fin.last n) with
    | false =>
      have hm := hasCutA_mul ih' h0
      simpa [branchFn, hlast] using hm
    | true =>
      have hm := hasCutA_mul ih' h1
      simpa [branchFn, hlast, pow_succ] using hm

private lemma branchFn_hasCutB (A : T4) (F₀ F₁ : (∀ j, Fin (A.1 j)) → ℂ) (R : ℕ)
    (h0 : HasCutB A.1 F₀ R) (h1 : HasCutB A.1 F₁ 1) (n : ℕ) (σ : Fin n → Bool) :
    HasCutB (tPow A n).1 (branchFn A F₀ F₁ n σ) (R ^ cntFalse σ) := by
  induction n with
  | zero =>
    have hc : cntFalse σ = 0 := by simp [cntFalse]
    rw [hc, pow_zero]
    exact hasCutB_one
  | succ n ih =>
    rw [cntFalse_succ]
    have ih' := ih (fun i => σ i.castSucc)
    cases hlast : σ (Fin.last n) with
    | false =>
      have hm := hasCutB_mul ih' h0
      simpa [branchFn, hlast, pow_succ] using hm
    | true =>
      have hm := hasCutB_mul ih' h1
      simpa [branchFn, hlast] using hm

private lemma four_pow_k_pow_le (k m n : ℕ) (h : 2 * m ≤ n) :
    (4 ^ k) ^ m ≤ (2 ^ k) ^ n := by
  have h4 : 4 ^ k = (2 ^ k) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm, pow_mul]
  rw [h4, ← pow_mul]
  exact Nat.pow_le_pow_right (Nat.one_le_pow k 2 (by decide)) h

private theorem main_aux (k C n : ℕ) :
    let V := tMul (tWire 0 2) (tWire 1 3)
    let W := tMul (tWire 0 3) (tWire 1 2)
    let X := tCopies (tPow (tAdd (tPow V k) (tPow W k)) n) C
    ∃ r s : ℕ, r + s ≤ C * 2 ^ n * (2 ^ k) ^ n ∧ HasCrossing X.1 X.2 r s := by
  intro V W X
  have hVA : HasCutA V.1 V.2 1 := hasCutA_mul hasCutA_wire02 hasCutA_wire13
  have hVB : HasCutB V.1 V.2 4 := hasCutB_mul hasCutB_wire02 hasCutB_wire13
  have hWA : HasCutA W.1 W.2 4 := hasCutA_mul hasCutA_wire03 hasCutA_wire12
  have hWB : HasCutB W.1 W.2 1 := hasCutB_mul hasCutB_wire03 hasCutB_wire12
  let P := tPow V k
  let Q := tPow W k
  let A := tAdd P Q
  have hPA : HasCutA P.1 P.2 1 := by simpa [P] using hasCutA_pow V 1 hVA k
  have hPB : HasCutB P.1 P.2 (4 ^ k) := hasCutB_pow V 4 hVB k
  have hQA : HasCutA Q.1 Q.2 (4 ^ k) := hasCutA_pow W 4 hWA k
  have hQB : HasCutB Q.1 Q.2 1 := by simpa [Q] using hasCutB_pow W 1 hWB k
  have hF0A : HasCutA A.1 (leftExt P Q) 1 := hasCutA_leftExt P Q 1 hPA
  have hF0B : HasCutB A.1 (leftExt P Q) (4 ^ k) := hasCutB_leftExt P Q (4 ^ k) hPB
  have hF1A : HasCutA A.1 (rightExt P Q) (4 ^ k) := hasCutA_rightExt P Q (4 ^ k) hQA
  have hF1B : HasCutB A.1 (rightExt P Q) 1 := hasCutB_rightExt P Q 1 hQB
  have hbranch : ∀ σ ∈ (Finset.univ : Finset (Fin n → Bool)),
      ∃ r s, r + s ≤ (2 ^ k) ^ n ∧
        HasCrossing (tPow A n).1 (branchFn A (leftExt P Q) (rightExt P Q) n σ) r s := by
    intro σ _
    have hsum := cntTrue_add_cntFalse σ
    by_cases hle : 2 * cntTrue σ ≤ n
    · refine ⟨(4 ^ k) ^ cntTrue σ, 0, ?_,
        hasCrossing_of_cutA (branchFn_hasCutA A (leftExt P Q) (rightExt P Q) (4 ^ k) hF0A hF1A n σ)⟩
      simpa using four_pow_k_pow_le k (cntTrue σ) n hle
    · have hle' : 2 * cntFalse σ ≤ n := by omega
      refine ⟨0, (4 ^ k) ^ cntFalse σ, ?_,
        hasCrossing_of_cutB (branchFn_hasCutB A (leftExt P Q) (rightExt P Q) (4 ^ k) hF0B hF1B n σ)⟩
      simpa using four_pow_k_pow_le k (cntFalse σ) n hle'
  rcases hasCrossing_finset_sum (Finset.univ : Finset (Fin n → Bool))
      (fun σ => branchFn A (leftExt P Q) (rightExt P Q) n σ) ((2 ^ k) ^ n) hbranch with
    ⟨r, s, hrs, hcross⟩
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp
  rw [hcard] at hrs
  have hpow : HasCrossing (tPow A n).1 (tPow A n).2 r s := by
    rcases hcross with ⟨f, g, u, v, hfg⟩
    refine ⟨f, g, u, v, fun z => ?_⟩
    rw [tPow_eq_sum_branches A (leftExt P Q) (rightExt P Q) (tAdd_val_eq P Q) n z]
    exact hfg z
  refine ⟨C * r, C * s, ?_, hasCrossing_tCopies (tPow A n) hpow C⟩
  calc C * r + C * s = C * (r + s) := by ring
    _ ≤ C * (2 ^ n * (2 ^ k) ^ n) := Nat.mul_le_mul_left C hrs
    _ = C * 2 ^ n * (2 ^ k) ^ n := by ring

end Erdos20CrossingAux

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro k C n _ _ _
  exact Erdos20CrossingAux.main_aux k C n

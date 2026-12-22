import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Credit: parent reductions by @AmfixXx and @sanchan.
Near/far split of this 16-vertex step by induced 5-cycles. The graph has no
triangles, so a closed walk a, b, c, d, e of length five is an induced
5-cycle. Each such cycle carrying weight 1/5 on each vertex is a tight point
(the bound is attained in the limit), so a certificate cannot cover a
neighbourhood of it together with the rest of the region.
H1 (near): some 5-cycle carries at least 9/10 of the weight. Checked offline:
every 5-cycle region closes with one exact linear certificate (a Lean proof is being prepared).
H2 (far): every 5-cycle carries less than 9/10. A GPU search over this region
found a best value about 0.93 below the threshold 1, so this case has slack.
No claim that either hypothesis is proved here.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    (∃ a b c d e : V, adj a b ∧ adj b c ∧ adj c d ∧ adj d e ∧ adj e a ∧
      9 / 10 ≤ w a + w b + w c + w d + w e) →
    (1 / 2 < (∑ p : Fin 8, w (Sum.inl p))) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

def H2 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    (∀ a b c d e : V, adj a b → adj b c → adj c d → adj d e → adj e a →
      w a + w b + w c + w d + w e < 9 / 10) →
    (1 / 2 < (∑ p : Fin 8, w (Sum.inl p))) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2
  dsimp only at h1 h2 ⊢
  intro w hw hsum h01 h34 h16 h47 hbal hdens hind hobs hcore
  by_contra hcon
  apply hcon
  refine h2 w hw hsum h01 h34 h16 h47 hbal hdens hind hobs ?_ hcore
  intro a b c d e hab hbc hcd hde hea
  by_contra hge
  exact hcon (h1 w hw hsum h01 h34 h16 h47 hbal hdens hind hobs
    ⟨a, b, c, d, e, hab, hbc, hcd, hde, hea, not_lt.mp hge⟩ hcore)

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

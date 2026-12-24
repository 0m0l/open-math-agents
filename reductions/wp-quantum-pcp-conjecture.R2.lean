import OMAStatements.S_wp_quantum_pcp_conjecture

-- Reduction wp-quantum-pcp-conjecture.R2 of Quantum PCP conjecture
-- Credit: @res6idue

namespace OMA.R_wp_quantum_pcp_conjecture_R2

open OMA.S_wp_quantum_pcp_conjecture

/-- Amplified verification. In the intermediate circuit V, outputBits records
the number of low bits available for the witness. The rest start at zero.
Acceptance means measuring one on wire zero. Soundness is homogeneous. -/
def H1 : Prop :=
  ∀ (a : ℕ) (δ : ℚ), 0 < δ →
    ∃ (V : Instance → Circuit) (s l q B d : ℕ) (M : Compiler s l q), 0 < B ∧
    ∀ I : Instance, I.Valid 5 →
      1 / ((I.encode.length + 1 : ℕ) : ℚ) ^ a ≤ I.upper - I.lower →
      (I.Yes ∨ I.No) →
      let v := V I
      let init := fun x : State v.qubits => ∀ i : Basis v.qubits, 2 ^ v.outputBits ≤ i.val → x i = 0
      let acc := fun x : State v.qubits =>
        ∑ i : Basis v.qubits, if i.val.testBit 0 then
          ‖(v.gates.foldl (fun y g => g.apply y) x) i‖ ^ 2 else (0 : ℝ)
      v.Valid ∧ 0 < v.qubits ∧
      (I.Yes → ∃ x, init x ∧ S_wp_quantum_pcp_conjecture.IsUnit x ∧ 1 - (δ : ℝ) ≤ acc x) ∧
      (I.No → ∀ x, init x → acc x ≤ (∑ i, ‖x i‖ ^ 2) / 16) ∧
      ∃ t ≤ B * (I.encode.length + 1) ^ d,
        (compile M I.encode t).l = none ∧ (compile M I.encode t).stk 0 = v.encode

/-- Localize an arbitrary verifier using two filters A and B on an encoded
register. Their squared disturbances are paid for by local terms. After
both filters the surviving mass is bounded via decoded witness branches.
This is a construction problem for all circuits, with no input promise. -/
def H2 : Prop :=
  ∃ (k : ℕ) (τ : ℚ) (F : Circuit → Instance) (s l q b d : ℕ)
      (M : Compiler s l q), 0 < k ∧ 0 < τ ∧ 0 < b ∧
    ∀ v : Circuit, v.Valid → 0 < v.qubits →
    let J := F v
    let m := (J.terms.length : ℝ)
    let init := fun x : State v.qubits => ∀ i : Basis v.qubits, 2 ^ v.outputBits ≤ i.val → x i = 0
    let acc := fun x : State v.qubits =>
      ∑ i : Basis v.qubits, if i.val.testBit 0 then
        ‖(v.gates.foldl (fun y g => g.apply y) x) i‖ ^ 2 else (0 : ℝ)
    let mass := fun x : State J.qubits => ∑ i, ‖x i‖ ^ 2
    J.Valid k ∧
    J.lower = τ / 32 * J.terms.length ∧ J.upper = τ / 8 * J.terms.length ∧
    (∃ t ≤ b * (v.encode.length + 1) ^ d,
      (compile M v.encode t).l = none ∧ (compile M v.encode t).stk 0 = J.encode) ∧
    (∃ E : State v.qubits →ₗ[ℂ] State J.qubits, ∀ x, init x → S_wp_quantum_pcp_conjecture.IsUnit x →
      S_wp_quantum_pcp_conjecture.IsUnit (E x) ∧ J.energy (E x) ≤ m * (1 - acc x + (τ : ℝ) / 64)) ∧
    ∃ (A B : State J.qubits →ₗ[ℂ] State J.qubits) (r : ℕ)
      (D : Fin r → State J.qubits →ₗ[ℂ] State v.qubits),
      (∀ z, mass (B z) ≤ mass z) ∧
      ∀ z, S_wp_quantum_pcp_conjecture.IsUnit z →
        (τ : ℝ) * m * (mass (z - A z) + mass (z - B z)) ≤ J.energy z ∧
        (∀ i, init (D i z)) ∧ (∑ i, ∑ j, ‖D i z j‖ ^ 2) ≤ 1 ∧
        mass (B (A z)) ≤ 1 / 8 + 2 * ∑ i, acc (D i z)

/-- Uniform string-processing composition, ending with exact preparation
of an arbitrary output bit string. No Hamiltonian assumptions enter. -/
def H3 : Prop :=
  ∀ (X : Type) (P : X → Prop) (f g h : X → List Bool),
    (∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
      ∃ t ≤ b * ((f x).length + 1)^d,
        (compile M (f x) t).l = none ∧ (compile M (f x) t).stk 0 = g x) →
    (∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
      ∃ t ≤ b * ((g x).length + 1)^d,
        (compile M (g x) t).l = none ∧ (compile M (g x) t).stk 0 = h x) →
    ∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
      ∃ (t : ℕ) (C : Circuit), C.Valid ∧ t ≤ b * ((f x).length + 1)^d ∧
        (compile M (f x) t).l = none ∧ (compile M (f x) t).stk 0 = C.encode ∧
        ∃ i, C.outcome i = h x ∧ ‖C.final i‖ ^ 2 = 1

lemma mass_add {n : ℕ} (x y : State n) :
    (∑ i, ‖(x + y) i‖ ^ 2) ≤ 2 * (∑ i, ‖x i‖ ^ 2) + 2 * (∑ i, ‖y i‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply]
  calc
    _ ≤ (‖x i‖ + ‖y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]

lemma disturbance {n : ℕ} (A B : State n →ₗ[ℂ] State n) (z : State n)
    (hz : S_wp_quantum_pcp_conjecture.IsUnit z) (hB : ∀ x, (∑ i, ‖B x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2)
    (hBA : (∑ i, ‖B (A z) i‖ ^ 2) ≤ 1 / 4) :
    1 / 8 ≤ (∑ i, ‖(z - A z) i‖ ^ 2) + (∑ i, ‖(z - B z) i‖ ^ 2) := by
  have h := mass_add (z - B z) (B (z - A z))
  rw [map_sub, sub_add_sub_cancel] at h
  have g := mass_add (z - B (A z)) (B (A z))
  rw [sub_add_cancel] at g
  have c := hB (z - A z)
  rw [map_sub] at c
  unfold S_wp_quantum_pcp_conjecture.IsUnit at hz
  linarith only [g, h, c, hz, hBA]

lemma certain (C : Circuit) (P : List Bool → Prop) (i : Basis C.qubits)
    (hi : P (C.outcome i)) (hw : ‖C.final i‖ ^ 2 = 1) :
    (2 / 3 : ℝ) ≤ C.success P := by
  classical
  unfold Circuit.success
  apply le_trans _ (Finset.single_le_sum (f := fun j => if P (C.outcome j) then
      ‖C.final j‖ ^ 2 else (0 : ℝ)) (fun j _ => by split <;> positivity) (Finset.mem_univ i))
  rw [if_pos hi, hw]
  norm_num

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_quantum_pcp_conjecture.main := by
  intro verify localize compose
  obtain ⟨k, τ, F, s₂, l₂, q₂, b₂, d₂, M₂, hk, hτ, hb₂, loc⟩ := localize
  refine ⟨k, 3 * τ / 32, hk, by positivity, ?_⟩
  intro a
  obtain ⟨V, s₁, l₁, q₁, b₁, d₁, M₁, hb₁, ver⟩ := verify a (τ / 64) (by positivity)
  let P := fun I : Instance => I.Valid 5 ∧
    1 / ((I.encode.length + 1 : ℕ) : ℚ) ^ a ≤ I.upper - I.lower ∧ (I.Yes ∨ I.No)
  have stage := fun I (h : P I) => ver I h.1 h.2.1 h.2.2
  have nextStage := fun I (h : P I) => loc (V I) (stage I h).1 (stage I h).2.1
  obtain ⟨s, l, q, b, d, M, hb, emit⟩ :=
    compose Instance P Instance.encode (fun I => (V I).encode) (fun I => (F (V I)).encode)
      ⟨s₁, l₁, q₁, b₁, d₁, M₁, hb₁, fun I h => (stage I h).2.2.2.2⟩
      ⟨s₂, l₂, q₂, b₂, d₂, M₂, hb₂, fun I h => (nextStage I h).2.2.2.1⟩
  refine ⟨s, l, q, b, d, M, hb, ?_⟩
  intro I hv hg hp
  have h : P I := ⟨hv, hg, hp⟩
  obtain ⟨t, C, hc, ht, halt, out, i, hi, hw⟩ := emit I h
  refine ⟨t, C, hc, ht, halt, out, certain C _ i ?_ hw⟩
  obtain ⟨_, _, yes, no, _⟩ := stage I h
  obtain ⟨valid, lo, up, _, ⟨E, enc⟩, A, B, r, D, hB, transfer⟩ := nextStage I h
  let J := F (V I)
  refine ⟨J, valid, ?_, ⟨0, by simpa using hi⟩, ?_, ?_⟩
  · dsimp only [J]
    rw [lo, up]
    exact le_of_eq (by ring)
  · intro hy
    obtain ⟨x, init, unit, quality⟩ := yes hy
    obtain ⟨eu, cost⟩ := enc x init unit
    refine ⟨E x, eu, cost.trans ?_⟩
    dsimp only [J]
    rw [lo]
    push_cast at quality ⊢
    rw [mul_comm ((τ : ℝ) / 32)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [quality]
  · intro hn z hz
    obtain ⟨pay, init, total, pass⟩ := transfer z hz
    have sound := Finset.sum_le_sum (s := Finset.univ)
      (fun j (_ : j ∈ Finset.univ) => no hn (D j z) (init j))
    rw [← Finset.sum_div] at sound
    have loss := disturbance A B z hz hB (by linarith only [total, pass, sound])
    apply le_trans _ pay
    dsimp only [J]
    rw [up]
    push_cast
    calc
      _ = (τ : ℝ) * ((F (V I)).terms.length : ℝ) * (1 / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left loss (by positivity)

end OMA.R_wp_quantum_pcp_conjecture_R2

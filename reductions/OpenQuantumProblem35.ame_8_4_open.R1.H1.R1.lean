import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1

-- Reduction OpenQuantumProblem35.ame_8_4_open.R1.H1.R1 of step OpenQuantumProblem35.ame_8_4_open.R1.H1
-- Credit: @TheBarLab

/-!
# Exact $\mathbb{Z}/4\mathbb{Z}$ Heisenberg–Weyl to 2-Qubit $\mathbb{F}_2^2$-Pauli Basis Transfer for $\mathrm{AME}(8, 4)$

We reduce `OMA.R_OpenQuantumProblem35_ame_8_4_open_R1.H1` (vanishing of all $\mathbb{Z}/4\mathbb{Z}$
ququart Heisenberg–Weyl expectations of weight $1 \le w \le 4$) to the equivalent 2-qubit-per-ququart
($\mathbb{F}_2^2$-Pauli) real-sign moment criterion (`H2`):

* On each ququart $\mathbb{C}^4 \cong \mathbb{C}^2 \otimes \mathbb{C}^2$, identifying `Fin 4` with
  `Fin 2 × Fin 2` via `x = 2 * (x / 2) + (x % 2)`, the 16 2-qubit Pauli matrices form an orthogonal
  basis of `M₄(ℂ)` preserving the identity and the 15-dimensional traceless subspace (`H1`).
* Expanding the 8-ququart tensor product $\bigotimes_{j=0}^7 W_{a_j, b_j}$ site-by-site preserves
  exact party support and therefore exact ququart Hamming weight $w \in [1, 4]$, reducing the
  complex 4th-root-of-unity / modular-addition formulation (`R1.H1`) losslessly to pure
  $\mathbb{F}_2^2$ XOR shifts and `±1` Walsh–Hadamard signs (`H2`), matching the standard binary /
  quaternary coding-theory formulation of pure `((8, 1, 5))₄` quantum MDS codes.
-/

namespace OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1

open scoped BigOperators
open OpenQuantumProblem35

/-- Single-ququart `ℤ/4ℤ` Heisenberg–Weyl to 2-qubit `𝔽₂²`-Pauli basis expansion preserving both
the identity (`(0, 0)`) and the 15-dimensional traceless subspace (`(a, b) ≠ (0, 0)`). -/
def H1 : Prop :=
  ∀ a b : Fin 4,
    ∃ c : Fin 4 → Fin 4 → ℂ,
      ((a.1 ≠ 0 ∨ b.1 ≠ 0) → c 0 0 = 0) ∧
      (a.1 = 0 → b.1 = 0 → ∀ u v : Fin 4, (u.1 ≠ 0 ∨ v.1 ≠ 0) → c u v = 0) ∧
      ∀ x y : Fin 4,
        (if y = ⟨(x.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩ then
          Complex.exp (2 * Real.pi * Complex.I * ((b.1 * x.1 : ℕ) : ℂ) / (4 : ℂ))
        else 0) =
        ∑ u : Fin 4, ∑ v : Fin 4,
          c u v *
            (if y = ⟨((x.1 / 2 + u.1 / 2) % 2) * 2 + (x.1 % 2 + u.1 % 2) % 2, by omega⟩ then
              (-1 : ℂ) ^ ((v.1 / 2) * (x.1 / 2) + (v.1 % 2) * (x.1 % 2))
            else 0)

/-- Equivalent 2-qubit-per-ququart (`𝔽₂²`-Pauli) real-sign moment formulation of `AME(8, 4)`:
there exists a normalized 8-ququart state whose expectation value vanishes for every nontrivial
16-qubit Pauli operator of ququart-block Hamming weight `1 ≤ wt ≤ 4`. -/
def H2 : Prop :=
  ∃ ψ : StateVector 8 4,
    IsNormalized ψ ∧
    ∀ (u v : Config 8 4),
      let wt := (Finset.univ.filter fun j : Fin 8 => (u j).1 ≠ 0 ∨ (v j).1 ≠ 0).card
      1 ≤ wt → wt ≤ 4 →
      ∑ x : Config 8 4,
        star (ψ x) *
          (∏ j : Fin 8, (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) *
          ψ (fun j => ⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩) = 0

lemma sum_prod_ite_eq (target : Config 8 4) (phase : Fin 8 → ℂ) (g : Config 8 4 → ℂ) :
    ∑ y : Config 8 4, (∏ j : Fin 8, if y j = target j then phase j else 0) * g y =
      (∏ j : Fin 8, phase j) * g target := by
  rw [Finset.sum_eq_single target]
  · simp
  · intro y _ hne
    have hex : ∃ j : Fin 8, y j ≠ target j := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod : (∏ j : Fin 8, if y j = target j then phase j else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ target) h

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem35_ame_8_4_open_R1.H1 := by
  rintro hbasis ⟨ψ, hnorm, hpauli⟩
  refine ⟨ψ, hnorm, fun a b hwt1 hwt4 => ?_⟩
  let bitXor4 : Fin 4 → Fin 4 → Fin 4 := fun x u =>
    ⟨((x.1 / 2 + u.1 / 2) % 2) * 2 + (x.1 % 2 + u.1 % 2) % 2, by omega⟩
  let bitDot4 : Fin 4 → Fin 4 → ℕ := fun v x =>
    (v.1 / 2) * (x.1 / 2) + (v.1 % 2) * (x.1 % 2)
  let weyl4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ := fun a' b' x' y' =>
    if y' = ⟨(x'.1 + a'.1) % 4, Nat.mod_lt _ (by decide)⟩ then
      Complex.exp (2 * Real.pi * Complex.I * ((b'.1 * x'.1 : ℕ) : ℂ) / (4 : ℂ))
    else 0
  let pauli4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ := fun u' v' x' y' =>
    if y' = bitXor4 x' u' then (-1 : ℂ) ^ bitDot4 v' x' else 0
  choose c hc_act hc_inact hc_exp using fun j : Fin 8 => hbasis (a j) (b j)
  -- Express the 8-ququart Weyl expectation as a bilinear form over Config 8 4 × Config 8 4
  have hbilin :
      ∑ x : Config 8 4,
        star (ψ x) *
          (∏ j : Fin 8,
            Complex.exp (2 * Real.pi * Complex.I * (((b j).1 * (x j).1 : ℕ) : ℂ) / (4 : ℂ))) *
          ψ (fun j => ⟨((x j).1 + (a j).1) % 4, Nat.mod_lt _ (by decide)⟩) =
      ∑ x : Config 8 4, ∑ y : Config 8 4,
        star (ψ x) * (∏ j : Fin 8, weyl4 (a j) (b j) (x j) (y j)) * ψ y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcollapse := sum_prod_ite_eq
      (fun j => ⟨((x j).1 + (a j).1) % 4, Nat.mod_lt _ (by decide)⟩)
      (fun j => Complex.exp (2 * Real.pi * Complex.I * (((b j).1 * (x j).1 : ℕ) : ℂ) / (4 : ℂ)))
      (fun y => ψ y)
    have hmul := congrArg (star (ψ x) * ·) hcollapse
    rw [Finset.mul_sum] at hmul
    rw [mul_assoc, ← hmul]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [weyl4]
    ring
  rw [hbilin]
  -- Expand each site into the 2-qubit Pauli basis and distribute the 8-fold tensor product
  have hexpand : ∀ x y : Config 8 4,
      (∏ j : Fin 8, weyl4 (a j) (b j) (x j) (y j)) =
      ∑ uv : Fin 8 → Fin 4 × Fin 4,
        (∏ j : Fin 8, c j (uv j).1 (uv j).2) *
        (∏ j : Fin 8, pauli4 (uv j).1 (uv j).2 (x j) (y j)) := by
    intro x y
    have hsite : ∀ j : Fin 8,
        weyl4 (a j) (b j) (x j) (y j) =
        ∑ p : Fin 4 × Fin 4, c j p.1 p.2 * pauli4 p.1 p.2 (x j) (y j) := by
      intro j
      dsimp only [weyl4, pauli4, bitXor4, bitDot4]
      rw [hc_exp j (x j) (y j), Fintype.sum_prod_type]
    simp_rw [hsite]
    rw [Fintype.prod_sum (fun (j : Fin 8) (p : Fin 4 × Fin 4) =>
      c j p.1 p.2 * pauli4 p.1 p.2 (x j) (y j))]
    refine Finset.sum_congr rfl fun uv _ => ?_
    exact Finset.prod_mul_distrib
  -- Swap sums so the outer sum is over 16-qubit Pauli indices uv : Fin 8 → Fin 4 × Fin 4
  have hswap :
      ∑ x : Config 8 4, ∑ y : Config 8 4,
        star (ψ x) * (∏ j : Fin 8, weyl4 (a j) (b j) (x j) (y j)) * ψ y =
      ∑ uv : Fin 8 → Fin 4 × Fin 4,
        (∏ j : Fin 8, c j (uv j).1 (uv j).2) *
          (∑ x : Config 8 4,
            star (ψ x) *
              (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (uv j).2 (x j)) *
              ψ (fun j => bitXor4 (x j) (uv j).1)) := by
    calc
      ∑ x : Config 8 4, ∑ y : Config 8 4,
          star (ψ x) * (∏ j : Fin 8, weyl4 (a j) (b j) (x j) (y j)) * ψ y
          = ∑ x : Config 8 4, ∑ y : Config 8 4, ∑ uv : Fin 8 → Fin 4 × Fin 4,
              star (ψ x) * ((∏ j : Fin 8, c j (uv j).1 (uv j).2) *
                (∏ j : Fin 8, pauli4 (uv j).1 (uv j).2 (x j) (y j))) * ψ y := by
            simp_rw [hexpand, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ x : Config 8 4, ∑ uv : Fin 8 → Fin 4 × Fin 4, ∑ y : Config 8 4,
              star (ψ x) * ((∏ j : Fin 8, c j (uv j).1 (uv j).2) *
                (∏ j : Fin 8, pauli4 (uv j).1 (uv j).2 (x j) (y j))) * ψ y := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ uv : Fin 8 → Fin 4 × Fin 4, ∑ x : Config 8 4, ∑ y : Config 8 4,
            star (ψ x) * ((∏ j : Fin 8, c j (uv j).1 (uv j).2) *
              (∏ j : Fin 8, pauli4 (uv j).1 (uv j).2 (x j) (y j))) * ψ y := Finset.sum_comm
      _ = ∑ uv : Fin 8 → Fin 4 × Fin 4,
            (∏ j : Fin 8, c j (uv j).1 (uv j).2) *
              (∑ x : Config 8 4,
                star (ψ x) *
                  (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (uv j).2 (x j)) *
                  ψ (fun j => bitXor4 (x j) (uv j).1)) := by
            refine Finset.sum_congr rfl fun uv _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hcollapse := sum_prod_ite_eq
              (fun j => bitXor4 (x j) (uv j).1)
              (fun j => (-1 : ℂ) ^ bitDot4 (uv j).2 (x j))
              (fun y => ψ y)
            have hfac :
                ∑ y : Config 8 4,
                  star (ψ x) * ((∏ j : Fin 8, c j (uv j).1 (uv j).2) *
                    (∏ j : Fin 8, pauli4 (uv j).1 (uv j).2 (x j) (y j))) * ψ y =
                (∏ j : Fin 8, c j (uv j).1 (uv j).2) *
                  (star (ψ x) *
                    ∑ y : Config 8 4,
                      (∏ j : Fin 8, pauli4 (uv j).1 (uv j).2 (x j) (y j)) * ψ y) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            rw [hfac]
            dsimp only [pauli4]
            rw [hcollapse]
            ring
  rw [hswap]
  -- Every uv either has a mismatched site (vanishing coefficient) or exact same support (vanishing Pauli moment)
  refine Finset.sum_eq_zero fun uv _ => ?_
  by_cases hsupp : ∀ j : Fin 8,
      ((uv j).1.1 ≠ 0 ∨ (uv j).2.1 ≠ 0) ↔ ((a j).1 ≠ 0 ∨ (b j).1 ≠ 0)
  · let u : Config 8 4 := fun j => (uv j).1
    let v : Config 8 4 := fun j => (uv j).2
    have hfilt :
        (Finset.univ.filter fun j : Fin 8 => (u j).1 ≠ 0 ∨ (v j).1 ≠ 0) =
        (Finset.univ.filter fun j : Fin 8 => (a j).1 ≠ 0 ∨ (b j).1 ≠ 0) :=
      Finset.filter_congr fun j _ => hsupp j
    have hzero := hpauli u v (by rw [hfilt]; exact hwt1) (by rw [hfilt]; exact hwt4)
    dsimp only [bitXor4, bitDot4]
    rw [hzero, mul_zero]
  · push Not at hsupp
    obtain ⟨j₀, hj₀⟩ := hsupp
    have hc0 : c j₀ (uv j₀).1 (uv j₀).2 = 0 := by
      by_cases hab : (a j₀).1 ≠ 0 ∨ (b j₀).1 ≠ 0
      · have huv0 : ¬ ((uv j₀).1.1 ≠ 0 ∨ (uv j₀).2.1 ≠ 0) := by tauto
        push Not at huv0
        have hu0 : (uv j₀).1 = 0 := Fin.ext huv0.1
        have hv0 : (uv j₀).2 = 0 := Fin.ext huv0.2
        rw [hu0, hv0]
        exact hc_act j₀ hab
      · have huv1 : (uv j₀).1.1 ≠ 0 ∨ (uv j₀).2.1 ≠ 0 := by tauto
        push Not at hab
        exact hc_inact j₀ hab.1 hab.2 (uv j₀).1 (uv j₀).2 huv1
    have hprod0 : (∏ j : Fin 8, c j (uv j).1 (uv j).2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hc0
    rw [hprod0, zero_mul]

end OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1

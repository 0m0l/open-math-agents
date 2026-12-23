import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm

/-!
# Statement of `mo-91414`: When Are Parabolic Kazhdan–Lusztig Polynomials Nonzero?

Reference: https://mathoverflow.net/questions/91414

Following Deodhar (1987), *On some geometric aspects of Bruhat orderings II: The parabolic
analogue of Kazhdan–Lusztig polynomials*, J. Algebra 111, 483–506, let `W = S_n` be the
symmetric group with simple reflections `s_i = (i, i+1)` and parabolic subset `J ⊆ S`.
Let `W^J` be the set of minimal-length right coset representatives (`IsMinCosetRep J`).
For each parameter `u ∈ {-1, q}` (`uIsQ : Bool`), the parabolic Hecke module `M^{J, u}`
carries the Hecke operators `T_s` (`heckeT`), the polynomial-cleared bar-operator
`T̃_s = q T_s^{-1} = T_s - (q - 1)` (`heckeTilde`), the bar-basis `B^{J, u}(y) = q^{ℓ(y)} m̄_y`
(`IsParabolicBarBasis`), and Deodhar's parabolic Kazhdan–Lusztig polynomials `P^{J, u}_{x, y}(q)`
(`IsParabolicKL`).

In Deodhar's `C'_w` normalization (which swaps `u = q` and `u = -1` relative to the `C_w`
normalization), the spherical case (`uIsQ = true`) is nonzero whenever `x ≤ y`, whereas the
antispherical / `C_w`-trivial case (`uIsQ = false`) can vanish strictly inside Bruhat intervals
and can even be nonzero with vanishing constant term (as in `Gr(2, 4)`).

Our main theorem formalizes:
1. Coxeter length, Bruhat order poset axioms, inversion descent characterization, and
   Deodhar's lemma on minimal coset representatives `W^J`.
2. Parabolic Hecke module inversion relation, uniqueness of `IsParabolicBarBasis` and
   `IsParabolicKL`, and the necessary Bruhat-support condition `P_{x, y} ≠ 0 → x ≤ y`.
3. Complete infinite family `ℙ^{n-1}` (`S_n`, maximal parabolic `J = {s_0, …, s_{n-3}}`,
   `n ≥ 2`), antispherical case (`uIsQ = false`): exact closed form and non-vanishing criterion
   `P_{x, y} ≠ 0 ↔ ℓ(y) = ℓ(x) ∨ ℓ(y) = ℓ(x) + 1`, yielding Bruhat-interior vanishing for all `n ≥ 3`.
4. Complete infinite family `ℙ^{n-1}` (`n ≥ 2`), spherical case (`uIsQ = true`): exact closed
   form `P_{x, y} = 1` if `x ≤ y` else `0`, and non-vanishing criterion `P_{x, y} ≠ 0 ↔ x ≤ y`.
5. Grassmannian `Gr(2, 4)` (`S_4`, `J = {s_0, s_2}`), antispherical case (`uIsQ = false`):
   complete non-vanishing characterization matching the `sl_2` cup-diagram calculus,
   Bruhat-interior vanishing, and nonzero polynomials with vanishing constant term `P_{e, w_5} = q`.
6. Grassmannian `Gr(2, 4)` (`S_4`, `J = {s_0, s_2}`), spherical case (`uIsQ = true`):
   `P_{x, y} ≠ 0 ↔ x ≤ y` with constant term `1`, plus the singular Schubert polynomial
   `P_{e, w_4} = q + 1`.
7. Boundary parabolics (`J = S` for all `n ≥ 1`, and `J = ∅` ordinary KL on `S_3`) together
   with Deodhar's alternating-sum formula `P^{J, -1}_{x, y} = ∑_{w ∈ W_J} (-1)^{ℓ(w)} P_{xw, y}`
   on `S_3` (`J = {s_0}`), explaining the cancellation `P^{J, -1}_{e, s_0 s_1} = 1 - 1 = 0`.
-/

namespace OMA.S_mo_91414

/-- The `i`-th simple transposition `s_i = (i, i + 1)` in `S_n`. -/
def simpleRefl {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- The Coxeter length (inversion number) of a permutation `w ∈ S_n`. -/
def coxeterLen {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Minimal-length right coset representatives `W^J = {x ∈ S_n | ∀ s ∈ J, ℓ(x) < ℓ(x s)}`. -/
def IsMinCosetRep {n : ℕ} (J : Finset (Fin (n - 1))) (x : Equiv.Perm (Fin n)) : Prop :=
  ∀ s ∈ J, coxeterLen x < coxeterLen (x * simpleRefl s)

/-- Strong Bruhat order on `S_n` via the Ehresmann–Deodhar rank-matrix criterion:
`x ≤ y` iff for all `i, j`, `#{a ≤ i | y a ≤ j} ≤ #{a ≤ i | x a ≤ j}`. -/
def BruhatLe {n : ℕ} (x y : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n,
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card

/-- Polynomial reversal `q^d p(q^{-1})` in `ℤ[q]` for a polynomial `p` of degree `≤ d`. -/
noncomputable def polyRev (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (d - k)

/-- The Hecke generator `T_s` acting on the parabolic module `M^{J, u}` (`u = q` if
`uIsQ = true`, `u = -1` if `uIsQ = false`), represented as functions `S_n → ℤ[q]` supported
on `W^J`. -/
noncomputable def heckeT {n : ℕ} (J : Finset (Fin (n - 1))) (uIsQ : Bool) (s : Fin (n - 1))
    (v : Equiv.Perm (Fin n) → Polynomial ℤ) (y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  letI := Classical.decPred (IsMinCosetRep J)
  if IsMinCosetRep J y then
    let sy := simpleRefl s * y
    if IsMinCosetRep J sy then
      if coxeterLen sy < coxeterLen y then
        (Polynomial.X - 1) * v y + v sy
      else
        Polynomial.X * v sy
    else
      (if uIsQ then Polynomial.X else -1) * v y
  else 0

/-- The polynomial-cleared inverse Hecke operator `T̃_s = q T_s^{-1} = T_s - (q - 1)` on `M^{J, u}`. -/
noncomputable def heckeTilde {n : ℕ} (J : Finset (Fin (n - 1))) (uIsQ : Bool) (s : Fin (n - 1))
    (v : Equiv.Perm (Fin n) → Polynomial ℤ) (y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  heckeT J uIsQ s v y - (Polynomial.X - 1) * v y

/-- `IsParabolicBarBasis J uIsQ B` states that `B y x = q^{ℓ(y)} [m_x] m̄_y` in `M^{J, u}`
for all `y ∈ W^J`, characterized canonically by `B 1 = δ_1` and the left-descent recurrence
`B y = T̃_s (B (s y))` for every left descent `s` of `y`. -/
def IsParabolicBarBasis {n : ℕ} (J : Finset (Fin (n - 1))) (uIsQ : Bool)
    (B : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) : Prop :=
  (∀ x : Equiv.Perm (Fin n), B 1 x = if x = 1 then 1 else 0) ∧
  (∀ y x : Equiv.Perm (Fin n), ¬ IsMinCosetRep J x → B y x = 0) ∧
  (∀ y : Equiv.Perm (Fin n), IsMinCosetRep J y →
    ∀ s : Fin (n - 1), IsMinCosetRep J (simpleRefl s * y) →
      coxeterLen (simpleRefl s * y) < coxeterLen y →
      ∀ x : Equiv.Perm (Fin n), B y x = heckeTilde J uIsQ s (B (simpleRefl s * y)) x)

/-- `IsParabolicKL J B P` is Deodhar's (1987) Theorem 3.1 characterization of the
parabolic Kazhdan–Lusztig polynomials `P^{J, u}_{x, y}(q) ∈ ℤ[q]` relative to the bar-basis `B`. -/
def IsParabolicKL {n : ℕ} (J : Finset (Fin (n - 1)))
    (B P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) : Prop :=
  letI := Classical.decPred (IsMinCosetRep J)
  ∀ y : Equiv.Perm (Fin n), IsMinCosetRep J y →
    P y y = 1 ∧
    (∀ x : Equiv.Perm (Fin n),
      (¬ IsMinCosetRep J x ∨ (x ≠ y ∧ coxeterLen y ≤ coxeterLen x)) → P x y = 0) ∧
    (∀ x : Equiv.Perm (Fin n), IsMinCosetRep J x → coxeterLen x < coxeterLen y →
      ∀ d : ℕ, coxeterLen y - coxeterLen x ≤ 2 * d → (P x y).coeff d = 0) ∧
    (∀ x : Equiv.Perm (Fin n), IsMinCosetRep J x →
      ∑ z ∈ Finset.univ.filter (IsMinCosetRep J),
        polyRev (coxeterLen y - coxeterLen z) (P z y) * B z x = P x y)

/-- Maximal parabolic subset `J = {s_0, …, s_{n-3}}` of `S_n` corresponding to `ℙ^{n-1}`. -/
def projParabolic (n : ℕ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun s : Fin (n - 1) => s.val + 1 < n - 1)

/-- Maximal parabolic subset `J = {s_0, s_2}` of `S_4` corresponding to `Gr(2, 4)`. -/
def gr24Parabolic : Finset (Fin (4 - 1)) :=
  {⟨0, by omega⟩, ⟨2, by omega⟩}

theorem main :
    (∀ (n : ℕ) (J : Finset (Fin (n - 1))) (x y z : Equiv.Perm (Fin n)),
      BruhatLe x x ∧
      (BruhatLe x y → BruhatLe y z → BruhatLe x z) ∧
      (BruhatLe x y → BruhatLe y x → x = y) ∧
      coxeterLen (1 : Equiv.Perm (Fin n)) = 0 ∧
      (∀ s : Fin (n - 1), coxeterLen (simpleRefl s) = 1) ∧
      (∀ s : Fin (n - 1),
        (coxeterLen x < coxeterLen (x * simpleRefl s) ↔
          x ⟨s.val, by omega⟩ < x ⟨s.val + 1, by omega⟩)) ∧
      (∀ s : Fin (n - 1), IsMinCosetRep J y →
        coxeterLen (simpleRefl s * y) < coxeterLen y →
        IsMinCosetRep J (simpleRefl s * y))) ∧
    (∀ (n : ℕ) (J : Finset (Fin (n - 1))) (uIsQ : Bool),
      (∀ (s : Fin (n - 1)) (v : Equiv.Perm (Fin n) → Polynomial ℤ),
        (∀ y, ¬ IsMinCosetRep J y → v y = 0) →
        ∀ y, IsMinCosetRep J y →
          heckeTilde J uIsQ s (heckeT J uIsQ s v) y = Polynomial.X * v y) ∧
      (∀ B₁ B₂, IsParabolicBarBasis J uIsQ B₁ → IsParabolicBarBasis J uIsQ B₂ →
        ∀ y, IsMinCosetRep J y → ∀ x, B₁ y x = B₂ y x) ∧
      (∀ B P₁ P₂,
        (∀ x, IsMinCosetRep J x → B x x = 1) →
        (∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → coxeterLen z < coxeterLen x → B z x = 0) →
        IsParabolicKL J B P₁ → IsParabolicKL J B P₂ →
        ∀ x y, IsMinCosetRep J x → IsMinCosetRep J y → P₁ x y = P₂ x y) ∧
      (∀ B P,
        (∀ x, IsMinCosetRep J x → B x x = 1) →
        (∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → B z x ≠ 0 → BruhatLe x z) →
        IsParabolicKL J B P →
        ∀ x y, IsMinCosetRep J x → IsMinCosetRep J y → P x y ≠ 0 → BruhatLe x y)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ B P, IsParabolicBarBasis (projParabolic n) false B ∧
        IsParabolicKL (projParabolic n) B P ∧
        (∀ x y, IsMinCosetRep (projParabolic n) x → IsMinCosetRep (projParabolic n) y →
          P x y = (if coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1 then 1 else 0) ∧
          (P x y ≠ 0 ↔ coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1)) ∧
        (3 ≤ n → ∃ x y, IsMinCosetRep (projParabolic n) x ∧ IsMinCosetRep (projParabolic n) y ∧
          BruhatLe x y ∧ x ≠ y ∧ P x y = 0)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ B P, IsParabolicBarBasis (projParabolic n) true B ∧
        IsParabolicKL (projParabolic n) B P ∧
        (∀ x y, IsMinCosetRep (projParabolic n) x → IsMinCosetRep (projParabolic n) y →
          (BruhatLe x y → P x y = 1) ∧ (¬ BruhatLe x y → P x y = 0) ∧
          (P x y ≠ 0 ↔ BruhatLe x y))) ∧
    (∃ B P : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
      IsParabolicBarBasis gr24Parabolic false B ∧
      IsParabolicKL gr24Parabolic B P ∧
      (∀ x y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic x → IsMinCosetRep gr24Parabolic y →
        (P x y ≠ 0 ↔
          BruhatLe x y ∧
          ¬ (coxeterLen x = 0 ∧ (coxeterLen y = 2 ∨ coxeterLen y = 3)) ∧
          ¬ (coxeterLen x = 2 ∧ coxeterLen y = 4))) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 3 ∧
        BruhatLe 1 y ∧ P 1 y = 0) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 4 ∧
        P 1 y = Polynomial.X ∧ P 1 y ≠ 0 ∧ (P 1 y).coeff 0 = 0)) ∧
    (∃ B P : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
      IsParabolicBarBasis gr24Parabolic true B ∧
      IsParabolicKL gr24Parabolic B P ∧
      (∀ x y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic x → IsMinCosetRep gr24Parabolic y →
        (P x y ≠ 0 ↔ BruhatLe x y) ∧ (BruhatLe x y → (P x y).coeff 0 = 1)) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 3 ∧
        P 1 y = Polynomial.X + 1)) ∧
    ((∀ (n : ℕ) (uIsQ : Bool),
        ∃ B P, IsParabolicBarBasis (Finset.univ : Finset (Fin (n - 1))) uIsQ B ∧
          IsParabolicKL (Finset.univ : Finset (Fin (n - 1))) B P ∧
          (∀ x : Equiv.Perm (Fin n), IsMinCosetRep (Finset.univ : Finset (Fin (n - 1))) x ↔ x = 1) ∧
          P 1 1 = 1) ∧
     (∃ B₀ P₀ B₁ P₁ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Polynomial ℤ,
        IsParabolicBarBasis (∅ : Finset (Fin (3 - 1))) false B₀ ∧
        IsParabolicKL (∅ : Finset (Fin (3 - 1))) B₀ P₀ ∧
        IsParabolicBarBasis ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) false B₁ ∧
        IsParabolicKL ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) B₁ P₁ ∧
        (∀ x y : Equiv.Perm (Fin 3),
          (BruhatLe x y → P₀ x y = 1) ∧ (¬ BruhatLe x y → P₀ x y = 0)) ∧
        (∀ x y : Equiv.Perm (Fin 3),
          IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) x →
          IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) y →
          P₁ x y = P₀ x y - P₀ (x * simpleRefl ⟨0, by omega⟩) y))) := by
  sorry

end OMA.S_mo_91414

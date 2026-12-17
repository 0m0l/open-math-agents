import OMAStatements.S_mo_438553
import Mathlib

/-!
# Proof of mo-438553: Normalized adjacency gap of the generalized Rubik's cube

Assembled from:
- Statement `statements/mo-438553.lean` (credit: @ryouiki)
- Reduction `reductions/mo-438553.R1.lean` (credit: @ryouiki)
- `proofs/mo-438553.R1.H2.lean` (credit: @ryouiki)
- PR #216963 (`proofs/mo-438553.R1.H1.lean`, credit: @Cameron-Lyons, Apache-2.0)

Source: https://mathoverflow.net/questions/438553
-/

-- === Reduction R1 (by @ryouiki) ===
/-!
Credit: @ryouiki

The lower bound is a uniform Poincaré inequality for the fixed-center walks.
For the upper bound, a signed coordinate of a marked corner gives an exact
adjacency mode. Each of the two transverse slices through the corner loses
four times that coordinate in the sum over the three nonidentity turn powers.
An earlier contributor suggested the tagged-corner test in desk note #864657.
https://lefttosolve.com/p/mo-438553
-/

open scoped BigOperators
open Filter OMA.S_mo_438553
open OMA.S_mo_438553.RubikCorner OMA.S_mo_438553.RubikCube

namespace OMA.R_mo_438553_R1

/-- A matching-order lower bound for the normalized gap. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ≤ gap n

/-- A nonzero marked-corner mode with unnormalized adjacency eigenvalue d − 8. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ f : cubeGroup (fixedFrameLayers n) → ℝ,
    (∃ g, f g ≠ 0) ∧ ∀ g, ∑ i, f (generator i * g) =
      ((Fintype.card (Generator (fixedFrameLayers n)) : ℝ) - 8) * f g

theorem rayleigh_nonneg {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (step : S → G) (f : G → ℝ) : 0 ≤ rayleigh step f := by
  unfold rayleigh
  positivity

/-- Left multiplication by a move permutes the group vertices. -/
theorem sum_over_moves {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (step : S → G) (h : G → ℝ) :
    (∑ g : G, ∑ i : S, h (step i * g)) = (Fintype.card S : ℝ) * ∑ g : G, h g := by
  rw [Finset.sum_comm]
  have hinv (i : S) : (∑ g : G, h (step i * g)) = ∑ g : G, h g :=
    Equiv.sum_comp (Equiv.mulLeft (step i)) h
  simp [hinv]

/-- A nonconstant mode separated from the top eigenvalue by δ divided by the
degree bounds the gap. Summing the eigenfunction equation supplies mean zero. -/
theorem gap_le_of_sum_eigen {G S : Type*} [Group G] [Fintype G] [Fintype S] [Nonempty S]
    (step : S → G) (f : G → ℝ) (δ : ℝ) (hδ : δ ≠ 0) (hf : ∃ g, f g ≠ 0)
    (eig : ∀ g, ∑ i : S, f (step i * g) = ((Fintype.card S : ℝ) - δ) * f g) :
    normalizedGap step ≤ δ / (Fintype.card S : ℝ) := by
  classical
  let d : ℝ := Fintype.card S
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos
  have mean : (∑ g : G, f g) = 0 := by
    have hsum := sum_over_moves step f
    simp_rw [eig] at hsum
    rw [← Finset.mul_sum] at hsum
    have hz : δ * (∑ g : G, f g) = 0 := by nlinarith only [hsum]
    exact (mul_eq_zero.mp hz).resolve_left hδ
  let mass : ℝ := ∑ g : G, f g ^ 2
  have hm : 0 < mass := by
    obtain ⟨g, hg⟩ := hf
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨g, Finset.mem_univ _, sq_pos_of_ne_zero hg⟩
  have squareSum : (∑ g : G, ∑ i : S, f (step i * g) ^ 2) = d * mass :=
    sum_over_moves step (fun x => f x ^ 2)
  have cross (g : G) :
      (∑ i : S, f (step i * g) * f g) = (d - δ) * (f g ^ 2) := by
    rw [← Finset.sum_mul, eig, pow_two]
    dsimp [d]
    ring
  have energy : (∑ g : G, ∑ i : S, (f (step i * g) - f g) ^ 2) = 2 * δ * mass := by
    have expand (x y : ℝ) : (x-y)^2 = x^2 - 2*(x*y) + y^2 := by ring
    simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cross]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [squareSum]
    simp_rw [← Finset.mul_sum]
    change d * mass - 2 * ((d - δ) * mass) + d * mass = 2 * δ * mass
    ring
  have rate : rayleigh step f = δ / d := by
    unfold rayleigh
    rw [energy]
    change 2 * δ * mass / (2 * d * mass) = δ / d
    field_simp [hd.ne', hm.ne']
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨u, _, _, rfl⟩
    exact rayleigh_nonneg step u
  · exact ⟨f, mean, hf, rate.symm⟩

theorem generator_count {n : ℕ} (L : Finset (Fin n)) :
    Fintype.card (Generator L) = 9 * L.card := by
  simp [Generator, Axis, Turn, Fintype.card_prod]
  omega

theorem fixedFrame_count (n : ℕ) : (fixedFrameLayers n).card = n - n % 2 := by
  classical
  by_cases he : n % 2 = 0
  · have eqv : fixedFrameLayers n = Finset.univ := by
      ext i
      simp [fixedFrameLayers]
      omega
    simp [eqv, he]
  · have ho : n % 2 = 1 := by omega
    let mid : Fin n := ⟨n/2, by omega⟩
    have eqv : fixedFrameLayers n = Finset.univ.erase mid := by
      ext i
      simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      apply not_congr
      rw [Fin.ext_iff]
      dsimp [mid]
      omega
    simp [eqv, ho]

/-- The single-coordinate mode supplies the explicit upper bound for every n ≥ 2. -/
theorem fixedFrame_upper (mode : H2) (n : ℕ) (hn : 2 ≤ n) :
    gap n ≤ 8 / (9 * ((n - n % 2 : ℕ) : ℝ)) := by
  obtain ⟨f, hf, eig⟩ := mode n hn
  have zeroLayer : (⟨0, by omega⟩ : Fin n) ∈ fixedFrameLayers n := by
    simp [fixedFrameLayers]
    omega
  let _ : Nonempty (Generator (fixedFrameLayers n)) :=
    ⟨(0, ⟨⟨0, by omega⟩, zeroLayer⟩, 0)⟩
  have bound := gap_le_of_sum_eigen generator f 8 (by norm_num) hf eig
  rw [generator_count, fixedFrame_count] at bound
  simpa only [gap, Nat.cast_mul, Nat.cast_ofNat] using bound

theorem main : H1 → H2 → type_of% @OMA.S_mo_438553.main := by
  rintro ⟨c, hc, lower⟩ mode
  refine ⟨c, 1, hc, zero_lt_one, ?_⟩
  filter_upwards [lower, eventually_ge_atTop 9] with n hl hn
  refine ⟨hl, (fixedFrame_upper mode n (by omega)).trans ?_⟩
  have pos : 0 < n - n % 2 := by omega
  have realPos : 0 < ((n - n % 2 : ℕ) : ℝ) := by exact_mod_cast pos
  have realN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_div_iff₀ (by positivity) realN).2
  rw [one_mul]
  exact_mod_cast (show 8 * n ≤ 9 * (n - n % 2) by omega)

end OMA.R_mo_438553_R1

-- === H2 (by @ryouiki) ===
section H2_Part
/-!
Credit: @ryouiki

A marked corner has signed first coordinate x. On its transverse slice the
two quarter turns have opposite first coordinates, and the half turn gives −x.
Summing over both transverse axes gives the adjacency eigenvalue d − 8.
An earlier contributor suggested the tagged-corner test in desk note #864657.
https://lefttosolve.com/p/mo-438553
-/

namespace OMA.R_mo_438553_R1

open OMA.S_mo_438553
open RubikCorner RubikCube

private theorem moveSticker_cubie {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (s : Sticker n) :
    cubie (moveSticker a i k s) = positionStep a i k (cubie s) := by
  unfold moveSticker positionStep
  split <;> rfl

private theorem generator_cubie {n : ℕ} {layers : Finset (Fin n)} (m : Generator layers)
    (s : Sticker n) :
    cubie ((generator m).val s) = positionStep m.1 m.2.1.val m.2.2 (cubie s) :=
  moveSticker_cubie _ _ _ _

/-- Summing the three turns of either transverse layer changes the signed-coordinate
sum by four times its original value. The sum over both transverse axes loses eight. -/
private theorem sum_coordinate {n : ℕ} (layers : Finset (Fin n)) (p : Pos n)
    (hy : p.2.1 ∈ layers) (hz : p.2.2 ∈ layers)
    (σ : Fin n → ℝ) (hσ : ∀ i, σ i.rev = -σ i) :
    ∑ m : Generator layers, σ (positionStep m.1 m.2.1 m.2.2 p).1 =
      ((Fintype.card (Generator layers) : ℝ) - 8) * σ p.1 := by
  classical
  have turn_x (i : ↥layers) :
      ∑ k : Turn, σ (positionStep 0 i k p).1 = 3 * σ p.1 := by
    by_cases eqv : p.1 = i.val <;>
      simp [Fin.sum_univ_three, positionStep, coord, eqv, rotate]
    ring
  have turn_y (i : ↥layers) :
      ∑ k : Turn, σ (positionStep 1 i k p).1 =
        3 * σ p.1 - (if i = ⟨p.2.1, hy⟩ then 4 * σ p.1 else 0) := by
    by_cases eqv : p.2.1 = i.val
    · have ei : i = ⟨p.2.1, hy⟩ := Subtype.ext eqv.symm
      subst i
      simp [Fin.sum_univ_three, positionStep, coord, rotate, hσ]
      ring
    · have ei : i ≠ ⟨p.2.1, hy⟩ := fun h => eqv (congrArg Subtype.val h).symm
      simp [positionStep, coord, eqv, ei]
  have turn_z (i : ↥layers) :
      ∑ k : Turn, σ (positionStep 2 i k p).1 =
        3 * σ p.1 - (if i = ⟨p.2.2, hz⟩ then 4 * σ p.1 else 0) := by
    by_cases eqv : p.2.2 = i.val
    · have ei : i = ⟨p.2.2, hz⟩ := Subtype.ext eqv.symm
      subst i
      simp [Fin.sum_univ_three, positionStep, coord, rotate, hσ]
      ring
    · have ei : i ≠ ⟨p.2.2, hz⟩ := fun h => eqv (congrArg Subtype.val h).symm
      simp [positionStep, coord, eqv, ei]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_three]
  simp_rw [turn_x, turn_y, turn_z]
  simp [Finset.sum_sub_distrib, Fintype.card_prod, Generator, Axis, Turn]
  ring

/-- Layer membership in all three directions is invariant under cube moves
whenever the allowed layers are closed under coordinate reversal. -/
private theorem preserves_layers {n : ℕ} (L : Finset (Fin n))
    (hL : ∀ i : Fin n, i.rev ∈ L ↔ i ∈ L)
    (g : cubeGroup L) (s : Sticker n) :
    ((cubie (g.val s)).1 ∈ L ∧ (cubie (g.val s)).2.1 ∈ L ∧ (cubie (g.val s)).2.2 ∈ L) ↔
      ((cubie s).1 ∈ L ∧ (cubie s).2.1 ∈ L ∧ (cubie s).2.2 ∈ L) := by
  let P (p : Pos n) := p.1 ∈ L ∧ p.2.1 ∈ L ∧ p.2.2 ∈ L
  have stable (a : Axis) (i : Fin n) (k : Turn) (p : Pos n) :
      P (positionStep a i k p) ↔ P p := by
    unfold positionStep
    split
    · fin_cases a <;> fin_cases k <;> simp [P, rotate, hL, and_comm, and_left_comm, and_assoc]
    · rfl
  let H : Subgroup (Equiv.Perm (Sticker n)) :=
    { carrier := {u | ∀ t, P (cubie (u t)) ↔ P (cubie t)}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun {u v} hu hv t => (hu (v t)).trans (hv t)
      inv_mem' := by
        intro u hu t
        simpa using (hu (u.symm t)).symm }
  have hle : cubeGroup L ≤ H := by
    apply (Subgroup.closure_le (K := H)).mpr
    rintro _ ⟨m, rfl⟩ t
    change P (cubie (moveSticker m.1 m.2.1.val m.2.2 t)) ↔ _
    rw [moveSticker_cubie, stable]
  exact hle g.property s

/-- The marked corner gives the eigenvalue equal to the move count minus eight. -/
theorem fixedFrame_mode (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : cubeGroup (fixedFrameLayers n) → ℝ, (∃ g, f g ≠ 0) ∧
      ∀ g, ∑ i, f (generator i * g) =
        ((Fintype.card (Generator (fixedFrameLayers n)) : ℝ) - 8) * f g := by
  let o : Fin n := ⟨0, by omega⟩
  let s : Sticker n := ⟨((o, o, o), (0, 1, 1)), by simp [IsSticker, IsNormal, Fits, o]⟩
  let mark (g : cubeGroup (fixedFrameLayers n)) : Pos n := cubie (g.val s)
  let σ (i : Fin n) : ℝ := (i.val : ℝ) - i.rev.val
  have hσ (i : Fin n) : σ i.rev = -σ i := by simp [σ]
  have ho : o ∈ fixedFrameLayers n := by
    simp [fixedFrameLayers, o]
    omega
  have hL (i : Fin n) : i.rev ∈ fixedFrameLayers n ↔ i ∈ fixedFrameLayers n := by
    simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and]
    change (2 * (n - (i.val + 1)) + 1 ≠ n) ↔ (2 * i.val + 1 ≠ n)
    have hi := i.isLt
    omega
  refine ⟨fun g => σ (mark g).1, ⟨1, ?_⟩, ?_⟩
  · change (o.val : ℝ) - (o.rev.val : ℝ) ≠ 0
    have ho' : (o.val : ℝ) = 0 := by simp [o]
    have hpos : 0 < o.rev.val := by change 0 < n - (0 + 1); omega
    have hpos' : 0 < (o.rev.val : ℝ) := by exact_mod_cast hpos
    linarith
  · intro g
    have hp := (preserves_layers _ hL g s).mpr ⟨ho, ho, ho⟩
    have step (i : Generator (fixedFrameLayers n)) :
        mark (generator i * g) = positionStep i.1 i.2.1.val i.2.2 (mark g) :=
      generator_cubie i (g.val s)
    simpa only [step] using sum_coordinate _ (mark g) hp.2.1 hp.2.2 σ hσ

end OMA.R_mo_438553_R1

end H2_Part

-- === H1 (from PR #216963 by @Cameron-Lyons) ===
section H1_Part
/-!
# Proof of mo-438553.R1.H1

Uniform lower bound `gap n ≥ c / n` for the fixed-center single-slice Rubik's cube random walk
on the `n × n × n` cube for all sufficiently large `n`.

The proof proceeds in six self-contained stages:
1. Elementary Hilbert/Rayleigh translation-cost bounds (`transCost`) on finite groups.
2. Simultaneous same-axis layer turns cost at most `energy generator f`, proved by an
   elementary real orthogonal decomposition on `(ZMod 4)^L`.
3. Rectangle-walk spectral gap on `(ZMod 3)^(P_n)` via Plancherel and a 4-point mixed difference.
4. Rigid cube rotation group `O`, orbit decomposition of `Sticker n` into `U_0`, `U_r`, and
   24-element chiral generic orbits `O_{r, s}`, plus `Fin.rev`-preserving embeddings of `Fin 4`,
   `Fin 5`, and `Fin 6`.
5. The 10-turn commutator `W_ρ(X, Y)` realizing isolated 3-cycles on `O_{r, s}` for `(r, s) ∈ X × Y`,
   explicit generation of `Alt(24)` by the 24 conjugates of `c_0`, and uniform `O(E(f))` cost for
   every element of `K = ∏ Alt(O_{r, s})`.
6. Exact sign formula on `O_{r, s}` and bounded-length simultaneous-turn realization of `G / K`,
   yielding a uniform Poincaré inequality `transCost f g ≤ M * energy generator f` for all `g ∈ G`
   and hence `gap n ≥ c / n` for all `n ≥ 6`.
-/

open scoped BigOperators
open Filter OMA.S_mo_438553 OMA.S_mo_438553.RubikCorner OMA.S_mo_438553.RubikCube

namespace Mo438553H1

/- ## Section 1: Abstract Translation Cost and Rayleigh Bound -/

section AbstractPoincare

variable {G S : Type*} [Group G] [Fintype G] [Fintype S]

noncomputable def transCost (f : G → ℝ) (h : G) : ℝ :=
  ∑ g : G, (f (h * g) - f g) ^ 2

noncomputable def dirichletEnergy (step : S → G) (f : G → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : S, transCost f (step i)

lemma transCost_nonneg (f : G → ℝ) (h : G) : 0 ≤ transCost f h :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dirichletEnergy_nonneg (step : S → G) (f : G → ℝ) : 0 ≤ dirichletEnergy step f := by
  unfold dirichletEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => transCost_nonneg f _)

lemma transCost_one (f : G → ℝ) : transCost f 1 = 0 := by
  simp [transCost]

lemma transCost_inv (f : G → ℝ) (h : G) : transCost f h⁻¹ = transCost f h := by
  unfold transCost
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (f (h⁻¹ * (h * g)) - f (h * g)) ^ 2 = (f (h * g) - f g) ^ 2
  rw [inv_mul_cancel_left]
  ring

lemma transCost_mul_le (f : G → ℝ) (h₁ h₂ : G) :
    transCost f (h₁ * h₂) ≤ 2 * transCost f h₁ + 2 * transCost f h₂ := by
  unfold transCost
  have hshift : ∑ g : G, (f (h₁ * (h₂ * g)) - f (h₂ * g)) ^ 2 =
      ∑ g : G, (f (h₁ * g) - f g) ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft h₂) (fun x => (f (h₁ * x) - f x) ^ 2)
  rw [← hshift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [mul_assoc]
  have hsq : 0 ≤ ((f (h₁ * (h₂ * g)) - f (h₂ * g)) - (f (h₂ * g) - f g)) ^ 2 := sq_nonneg _
  nlinarith

lemma transCost_listProd_le (f : G → ℝ) :
    ∀ l : List G, transCost f l.prod ≤ (l.length : ℝ) * (l.map (transCost f)).sum
  | [] => by simp [transCost_one]
  | h :: t => by
    have ih := transCost_listProd_le f t
    cases t with
    | nil => simp
    | cons h₂ t₂ =>
      set l' := h₂ :: t₂
      have hl' : (0 : ℝ) < (l'.length : ℝ) := by
        have : 0 < l'.length := by simp [l']
        exact_mod_cast this
      have hlen : ((h :: l').length : ℝ) = 1 + (l'.length : ℝ) := by
        simp [Nat.cast_add, add_comm]
      have hstep : transCost f (h * l'.prod) ≤
          (1 + (l'.length : ℝ)) * transCost f h +
          (1 + 1 / (l'.length : ℝ)) * transCost f l'.prod := by
        unfold transCost
        have hshift : ∑ g : G, (f (h * (l'.prod * g)) - f (l'.prod * g)) ^ 2 =
            ∑ g : G, (f (h * g) - f g) ^ 2 :=
          Equiv.sum_comp (Equiv.mulLeft l'.prod) (fun x => (f (h * x) - f x) ^ 2)
        rw [← hshift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun g _ => ?_
        rw [mul_assoc]
        set a := f (h * (l'.prod * g)) - f (l'.prod * g)
        set b := f (l'.prod * g) - f g
        set m : ℝ := (l'.length : ℝ)
        have hm : 0 < m := hl'
        have hcs : 0 ≤ (m * a - b) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (m * a - b) ^ 2 / m := div_nonneg hcs hm.le
        have hident : (1 + m) * a ^ 2 + (1 + 1 / m) * b ^ 2 - (a + b) ^ 2 =
            (m * a - b) ^ 2 / m := by
          field_simp [hm.ne']
          ring
        have hadd : a + b = f (h * (l'.prod * g)) - f g := by dsimp [a, b]; ring
        rw [← hadd]
        linarith
      calc transCost f (h :: l').prod
          = transCost f (h * l'.prod) := rfl
        _ ≤ (1 + (l'.length : ℝ)) * transCost f h +
              (1 + 1 / (l'.length : ℝ)) * transCost f l'.prod := hstep
        _ ≤ (1 + (l'.length : ℝ)) * transCost f h +
              (1 + 1 / (l'.length : ℝ)) * ((l'.length : ℝ) * (l'.map (transCost f)).sum) := by
            gcongr
        _ = (1 + (l'.length : ℝ)) * (transCost f h + (l'.map (transCost f)).sum) := by
            have hm : (l'.length : ℝ) ≠ 0 := hl'.ne'
            field_simp [hm]
            ring
        _ = ((h :: l').length : ℝ) * ((h :: l').map (transCost f)).sum := by
            rw [hlen]; simp

lemma transCost_listProd_le_uniform (f : G → ℝ) (B : ℝ) (l : List G)
    (hl : ∀ h ∈ l, transCost f h ≤ B) :
    transCost f l.prod ≤ (l.length : ℝ) ^ 2 * B := by
  have h1 := transCost_listProd_le f l
  have h2 : (l.map (transCost f)).sum ≤ (l.length : ℝ) * B := by
    clear h1
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : transCost f a ≤ B := hl a (by simp)
      have ht : (t.map (transCost f)).sum ≤ (t.length : ℝ) * B :=
        ih fun x hx => hl x (by simp [hx])
      linarith
  have hlen : (0 : ℝ) ≤ (l.length : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma sum_transCost_eq_of_mean_zero (f : G → ℝ) (hmean : ∑ g : G, f g = 0) :
    ∑ h : G, transCost f h = 2 * (Fintype.card G : ℝ) * ∑ g : G, f g ^ 2 := by
  unfold transCost
  have hexp : ∀ h g : G, (f (h * g) - f g) ^ 2 = f (h * g) ^ 2 - 2 * (f (h * g) * f g) + f g ^ 2 :=
    fun _ _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ h : G, ∑ g : G, f (h * g) ^ 2 = (Fintype.card G : ℝ) * ∑ g : G, f g ^ 2 := by
    have hin : ∀ h : G, ∑ g : G, f (h * g) ^ 2 = ∑ g : G, f g ^ 2 := fun h =>
      Equiv.sum_comp (Equiv.mulLeft h) (fun x => f x ^ 2)
    simp [hin]
  have h2 : ∑ h : G, ∑ g : G, 2 * (f (h * g) * f g) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hshift : ∑ h : G, f (h * g) = ∑ h : G, f h :=
      Equiv.sum_comp (Equiv.mulRight g) f
    calc ∑ h : G, 2 * (f (h * g) * f g)
        = (2 * f g) * ∑ h : G, f (h * g) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      _ = (2 * f g) * 0 := by rw [hshift, hmean]
      _ = 0 := mul_zero _
  have h3 : ∑ _h : G, ∑ g : G, f g ^ 2 = (Fintype.card G : ℝ) * ∑ g : G, f g ^ 2 := by
    simp
  rw [h1, h2, h3]
  ring

lemma rayleigh_eq_energy_div (step : S → G) (f : G → ℝ) :
    rayleigh step f =
      dirichletEnergy step f / ((Fintype.card S : ℝ) * ∑ g : G, f g ^ 2) := by
  unfold rayleigh dirichletEnergy transCost
  rw [Finset.sum_comm]
  ring

lemma normalizedGap_ge_of_uniform_transCost [Nonempty S] (step : S → G) (M : ℝ) (hM : 0 < M)
    (hG : 2 ≤ Fintype.card G)
    (hunif : ∀ (f : G → ℝ) (h : G), transCost f h ≤ M * dirichletEnergy step f) :
    (2 : ℝ) / (M * (Fintype.card S : ℝ)) ≤ normalizedGap step := by
  classical
  unfold normalizedGap
  have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := by omega
    exact_mod_cast this
  have hne : {x : ℝ | ∃ f : G → ℝ, (∑ g, f g) = 0 ∧ (∃ g, f g ≠ 0) ∧ x = rayleigh step f}.Nonempty := by
    have hgt : 1 < Fintype.card G := by omega
    obtain ⟨g₁, g₂, hne12⟩ := Fintype.exists_pair_of_one_lt_card hgt
    let f0 : G → ℝ := fun g => if g = g₁ then 1 else if g = g₂ then -1 else 0
    refine ⟨rayleigh step f0, f0, ?_, ⟨g₁, ?_⟩, rfl⟩
    · have hsum : ∑ g : G, f0 g = (1 : ℝ) + (-1 : ℝ) := by
        calc ∑ g : G, f0 g
            = ∑ g : G, ((if g = g₁ then (1 : ℝ) else 0) + (if g = g₂ then (-1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              dsimp [f0]
              by_cases h1 : g = g₁
              · subst h1; simp [hne12]
              · simp [h1]
          _ = (∑ g : G, if g = g₁ then (1 : ℝ) else 0) + (∑ g : G, if g = g₂ then (-1 : ℝ) else 0) :=
              Finset.sum_add_distrib
          _ = 1 + (-1) := by simp
      linarith
    · simp [f0]
  refine le_csInf hne ?_
  rintro x ⟨f, hmean, ⟨g₀, hg₀⟩, rfl⟩
  rw [rayleigh_eq_energy_div]
  have hmass : 0 < ∑ g : G, f g ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨g₀, Finset.mem_univ _, sq_pos_of_ne_zero hg₀⟩
  have hsum_le : ∑ h : G, transCost f h ≤ (Fintype.card G : ℝ) * (M * dirichletEnergy step f) := by
    calc ∑ h : G, transCost f h
        ≤ ∑ _h : G, (M * dirichletEnergy step f) := Finset.sum_le_sum fun h _ => hunif f h
      _ = (Fintype.card G : ℝ) * (M * dirichletEnergy step f) := by simp
  rw [sum_transCost_eq_of_mean_zero f hmean] at hsum_le
  have hE : 2 * ∑ g : G, f g ^ 2 ≤ M * dirichletEnergy step f := by
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end AbstractPoincare

/- ## Section 2: Simultaneous Same-Axis Turns -/

section SimTurnBound

/-- One-coordinate real orthogonal decomposition on `ZMod 4`. -/
lemma zmod4_single_bound (φ : ZMod 4 → ℝ) (k : ZMod 4) :
    ∑ u : ZMod 4, (φ (u + k) - φ u) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ t : Turn, ∑ u : ZMod 4, (φ (u + ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2 := by
  set avg : ℝ := (∑ u : ZMod 4, φ u) / 4
  set ψ : ZMod 4 → ℝ := fun u => φ u - avg
  have hψsum : ∑ u : ZMod 4, ψ u = 0 := by
    simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, avg]
    ring
  have hdiff : ∀ a b : ZMod 4, φ a - φ b = ψ a - ψ b := fun a b => by dsimp [ψ]; ring
  have hshift : ∀ a : ZMod 4, ∑ u : ZMod 4, ψ (u + a) ^ 2 = ∑ u : ZMod 4, ψ u ^ 2 := fun a =>
    Equiv.sum_comp (Equiv.addRight a) (fun x => ψ x ^ 2)
  have hshift1 : ∀ a : ZMod 4, ∑ u : ZMod 4, ψ (u + a) = 0 := fun a =>
    (Equiv.sum_comp (Equiv.addRight a) ψ).trans hψsum
  have hlhs : ∑ u : ZMod 4, (φ (u + k) - φ u) ^ 2 ≤ 4 * ∑ u : ZMod 4, ψ u ^ 2 := by
    calc ∑ u : ZMod 4, (φ (u + k) - φ u) ^ 2
        = ∑ u : ZMod 4, (ψ (u + k) - ψ u) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => by rw [hdiff]
      _ ≤ ∑ u : ZMod 4, (2 * ψ (u + k) ^ 2 + 2 * ψ u ^ 2) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hsq : 0 ≤ (ψ (u + k) + ψ u) ^ 2 := sq_nonneg _
            nlinarith
      _ = 2 * (∑ u : ZMod 4, ψ (u + k) ^ 2) + 2 * (∑ u : ZMod 4, ψ u ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ∑ u : ZMod 4, ψ u ^ 2 := by rw [hshift]; ring
  have hrhs : ∑ t : Turn, ∑ u : ZMod 4, (φ (u + ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2 =
      8 * ∑ u : ZMod 4, ψ u ^ 2 := by
    have hall : ∑ a : ZMod 4, ∑ u : ZMod 4, (ψ (u + a) - ψ u) ^ 2 =
        8 * ∑ u : ZMod 4, ψ u ^ 2 := by
      have hexp : ∀ a u : ZMod 4, (ψ (u + a) - ψ u) ^ 2 =
          ψ (u + a) ^ 2 - 2 * (ψ (u + a) * ψ u) + ψ u ^ 2 := fun _ _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcross : ∑ a : ZMod 4, ∑ u : ZMod 4, 2 * (ψ (u + a) * ψ u) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hsu : ∑ a : ZMod 4, ψ (u + a) = 0 :=
          (Equiv.sum_comp (Equiv.addLeft u) ψ).trans hψsum
        calc ∑ a : ZMod 4, 2 * (ψ (u + a) * ψ u)
            = (2 * ψ u) * ∑ a : ZMod 4, ψ (u + a) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [hsu, mul_zero]
      simp only [hshift, hcross, sub_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
      ring
    have hsplit : ∑ a : ZMod 4, ∑ u : ZMod 4, (ψ (u + a) - ψ u) ^ 2 =
        ∑ t : Turn, ∑ u : ZMod 4, (ψ (u + ((t.val + 1 : ℕ) : ZMod 4)) - ψ u) ^ 2 := by
      rw [Fin.sum_univ_three]
      have hz4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [hz4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
        show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 2 by decide,
        show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
        or_self, not_false_eq_true, add_zero, sub_self, sq, mul_zero,
        zero_add, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      norm_num
      ring
    rw [← hall, hsplit]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by rw [hdiff]
  linarith

/-- Product-of-`ZMod 4` orthogonal decomposition: every shift `k : Fin m → ZMod 4`
has `L²` translation cost bounded by `(1/2)` times the sum of all single-coordinate
nonidentity shift costs. -/
lemma zmod4_pi_bound : ∀ (m : ℕ) (φ : (Fin m → ZMod 4) → ℝ) (k : Fin m → ZMod 4),
    ∑ u : Fin m → ZMod 4, (φ (u + k) - φ u) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ t : Turn,
        ∑ u : Fin m → ZMod 4,
          (φ (u + Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2
  | 0, φ, k => by
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have h0 : ∀ u : Fin 0 → ZMod 4, u + 0 = u := fun u => add_zero u
    simp_rw [h0, sub_self]
    simp
  | m + 1, φ, k => by
    classical
    let e : (Fin (m + 1) → ZMod 4) ≃ (Fin m → ZMod 4) × ZMod 4 :=
      { toFun := fun u => (Fin.init u, u (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => Fin.snoc_init_self u
        right_inv := fun p => by
          rcases p with ⟨v, x⟩
          apply Prod.ext
          · ext i; simp [Fin.init, Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    let φ' : (Fin m → ZMod 4) → ZMod 4 → ℝ := fun v x => φ (Fin.snoc v x)
    let bar : (Fin m → ZMod 4) → ℝ := fun v => (∑ x : ZMod 4, φ' v x) / 4
    let ψ : (Fin m → ZMod 4) → ZMod 4 → ℝ := fun v x => φ' v x - bar v
    have hψsum : ∀ v, ∑ x : ZMod 4, ψ v x = 0 := fun v => by
      simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, bar]
      ring
    have hpyth : ∀ (v₁ v₂ : Fin m → ZMod 4) (c : ZMod 4),
        ∑ x : ZMod 4, (φ' v₁ (x + c) - φ' v₂ x) ^ 2 =
          4 * (bar v₁ - bar v₂) ^ 2 + ∑ x : ZMod 4, (ψ v₁ (x + c) - ψ v₂ x) ^ 2 := by
      intro v₁ v₂ c
      have hdecomp : ∀ x : ZMod 4, φ' v₁ (x + c) - φ' v₂ x =
          (bar v₁ - bar v₂) + (ψ v₁ (x + c) - ψ v₂ x) := fun x => by dsimp [ψ]; ring
      simp_rw [hdecomp]
      have hexp : ∀ x : ZMod 4,
          ((bar v₁ - bar v₂) + (ψ v₁ (x + c) - ψ v₂ x)) ^ 2 =
          (bar v₁ - bar v₂) ^ 2 + 2 * (bar v₁ - bar v₂) * (ψ v₁ (x + c) - ψ v₂ x) +
          (ψ v₁ (x + c) - ψ v₂ x) ^ 2 := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have hcross : ∑ x : ZMod 4, 2 * (bar v₁ - bar v₂) * (ψ v₁ (x + c) - ψ v₂ x) = 0 := by
        have hsh : ∑ x : ZMod 4, ψ v₁ (x + c) = 0 :=
          (Equiv.sum_comp (Equiv.addRight c) (ψ v₁)).trans (hψsum v₁)
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsh, hψsum v₂, sub_self, mul_zero]
      simp only [hcross, add_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    have hsnoc_add : ∀ (v₁ v₂ : Fin m → ZMod 4) (x₁ x₂ : ZMod 4),
        Fin.snoc (α := fun _ => ZMod 4) v₁ x₁ + Fin.snoc (α := fun _ => ZMod 4) v₂ x₂ =
          Fin.snoc (α := fun _ => ZMod 4) (v₁ + v₂) (x₁ + x₂) := by
      intro v₁ v₂ x₁ x₂
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc]
    have hsum_e : ∀ F : (Fin (m + 1) → ZMod 4) → ℝ,
        ∑ u : Fin (m + 1) → ZMod 4, F u =
          ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, F (Fin.snoc v x) := fun F => by
      rw [← Equiv.sum_comp e.symm F, Fintype.sum_prod_type]
      rfl
    let k' : Fin m → ZMod 4 := Fin.init k
    let km : ZMod 4 := k (Fin.last m)
    have hk_snoc : k = Fin.snoc k' km := (Fin.snoc_init_self k).symm
    -- Step 1: Split LHS via Pythagoras
    have hlhs : ∑ u : Fin (m + 1) → ZMod 4, (φ (u + k) - φ u) ^ 2 =
        4 * (∑ v : Fin m → ZMod 4, (bar (v + k') - bar v) ^ 2) +
        ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, (ψ (v + k') (x + km) - ψ v x) ^ 2 := by
      rw [hsum_e]
      have hrew : ∀ v : Fin m → ZMod 4,
          ∑ x : ZMod 4, (φ (Fin.snoc v x + k) - φ (Fin.snoc v x)) ^ 2 =
          4 * (bar (v + k') - bar v) ^ 2 + ∑ x : ZMod 4, (ψ (v + k') (x + km) - ψ v x) ^ 2 := by
        intro v
        have : ∀ x : ZMod 4, φ (Fin.snoc v x + k) = φ' (v + k') (x + km) := fun x => by
          rw [hk_snoc, hsnoc_add]
        simp_rw [this]
        exact hpyth (v + k') v km
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Step 2: Bound the bar part by IH and Pythagoras
    have hih := zmod4_pi_bound m bar k'
    have hbar_le : ∀ (i : Fin m) (t : Turn),
        4 * ∑ v : Fin m → ZMod 4, (bar (v + Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) - bar v) ^ 2 ≤
          ∑ u : Fin (m + 1) → ZMod 4,
            (φ (u + Pi.single i.castSucc ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2 := by
      intro i t
      rw [hsum_e, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hs : Pi.single (M := fun _ => ZMod 4) i.castSucc ((t.val + 1 : ℕ) : ZMod 4) =
          Fin.snoc (Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) 0 := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last, Fin.castSucc_ne_last]
        · intro r
          simp only [Fin.snoc_castSucc, Pi.single_apply]
          by_cases hri : r = i
          · subst hri; simp
          · have : r.castSucc ≠ i.castSucc := fun h => hri (Fin.castSucc_injective m h)
            simp [hri, this]
      have hrew : ∀ x : ZMod 4,
          φ (Fin.snoc v x + Pi.single i.castSucc ((t.val + 1 : ℕ) : ZMod 4)) =
          φ' (v + Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) (x + 0) := fun x => by
        rw [hs, hsnoc_add]
      simp_rw [hrew]
      rw [hpyth]
      have hnn : 0 ≤ ∑ x : ZMod 4, (ψ (v + Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) (x + 0) - ψ v x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hpart1 : 4 * (∑ v : Fin m → ZMod 4, (bar (v + k') - bar v) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ t : Turn,
          ∑ u : Fin (m + 1) → ZMod 4,
            (φ (u + Pi.single i.castSucc ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2 := by
      calc 4 * (∑ v : Fin m → ZMod 4, (bar (v + k') - bar v) ^ 2)
          ≤ 4 * ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ t : Turn,
              ∑ v : Fin m → ZMod 4,
                (bar (v + Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) - bar v) ^ 2) := by
            linarith [hih]
        _ = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ t : Turn,
              4 * ∑ v : Fin m → ZMod 4,
                (bar (v + Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) - bar v) ^ 2 := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ (1 / 2 : ℝ) * ∑ i : Fin m, ∑ t : Turn,
              ∑ u : Fin (m + 1) → ZMod 4,
                (φ (u + Pi.single i.castSucc ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2 := by
            gcongr with i _ t _
            exact hbar_le i t
    -- Step 3: Bound the ψ part by the last coordinate's single-turn cost
    have hpart2 : ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, (ψ (v + k') (x + km) - ψ v x) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ t : Turn, ∑ u : Fin (m + 1) → ZMod 4,
          (φ (u + Pi.single (Fin.last m) ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2 := by
      have hψbound : ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, (ψ (v + k') (x + km) - ψ v x) ^ 2 ≤
          4 * ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, ψ v x ^ 2 := by
        have hshift_v : ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, ψ (v + k') (x + km) ^ 2 =
            ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, ψ v x ^ 2 := by
          have h1 : ∀ v, ∑ x : ZMod 4, ψ (v + k') (x + km) ^ 2 = ∑ x : ZMod 4, ψ (v + k') x ^ 2 :=
            fun v => Equiv.sum_comp (Equiv.addRight km) (fun x => ψ (v + k') x ^ 2)
          simp_rw [h1]
          exact Equiv.sum_comp (Equiv.addRight k') (fun v => ∑ x : ZMod 4, ψ v x ^ 2)
        calc ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, (ψ (v + k') (x + km) - ψ v x) ^ 2
            ≤ ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, (2 * ψ (v + k') (x + km) ^ 2 + 2 * ψ v x ^ 2) := by
              refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => ?_
              have hsq : 0 ≤ (ψ (v + k') (x + km) + ψ v x) ^ 2 := sq_nonneg _
              nlinarith
          _ = 2 * (∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, ψ (v + k') (x + km) ^ 2) +
              2 * (∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, ψ v x ^ 2) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 4 * ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, ψ v x ^ 2 := by rw [hshift_v]; ring
      have hlast_eq : ∑ t : Turn, ∑ u : Fin (m + 1) → ZMod 4,
            (φ (u + Pi.single (Fin.last m) ((t.val + 1 : ℕ) : ZMod 4)) - φ u) ^ 2 =
          8 * ∑ v : Fin m → ZMod 4, ∑ x : ZMod 4, ψ v x ^ 2 := by
        have hs : ∀ t : Turn,
            Pi.single (M := fun _ => ZMod 4) (Fin.last m) ((t.val + 1 : ℕ) : ZMod 4) =
            Fin.snoc 0 ((t.val + 1 : ℕ) : ZMod 4) := by
          intro t
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last]
          · intro r
            simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
        simp_rw [hsum_e]
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hrew : ∀ (t : Turn) (x : ZMod 4),
            φ (Fin.snoc v x + Pi.single (Fin.last m) ((t.val + 1 : ℕ) : ZMod 4)) -
              φ (Fin.snoc v x) =
            ψ v (x + ((t.val + 1 : ℕ) : ZMod 4)) - ψ v x := by
          intro t x
          rw [hs t, hsnoc_add, add_zero]
          dsimp [ψ, φ']
          ring
        simp_rw [hrew]
        -- Reuse the exact 1D sum = 8 * ∑ ψ² calculation
        have hall : ∑ a : ZMod 4, ∑ x : ZMod 4, (ψ v (x + a) - ψ v x) ^ 2 =
            8 * ∑ x : ZMod 4, ψ v x ^ 2 := by
          have hexp : ∀ a x : ZMod 4, (ψ v (x + a) - ψ v x) ^ 2 =
              ψ v (x + a) ^ 2 - 2 * (ψ v (x + a) * ψ v x) + ψ v x ^ 2 := fun _ _ => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hsh : ∀ a : ZMod 4, ∑ x : ZMod 4, ψ v (x + a) ^ 2 = ∑ x : ZMod 4, ψ v x ^ 2 :=
            fun a => Equiv.sum_comp (Equiv.addRight a) (fun x => ψ v x ^ 2)
          have hcross : ∑ a : ZMod 4, ∑ x : ZMod 4, 2 * (ψ v (x + a) * ψ v x) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hsu : ∑ a : ZMod 4, ψ v (x + a) = 0 :=
              (Equiv.sum_comp (Equiv.addLeft x) (ψ v)).trans (hψsum v)
            calc ∑ a : ZMod 4, 2 * (ψ v (x + a) * ψ v x)
                = (2 * ψ v x) * ∑ a : ZMod 4, ψ v (x + a) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
              _ = 0 := by rw [hsu, mul_zero]
          simp only [hsh, hcross, sub_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
            nsmul_eq_mul]
          ring
        rw [← hall]
        have hz4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
        rw [Fin.sum_univ_three, hz4]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
          show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 2 by decide,
          show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
          or_self, not_false_eq_true, add_zero, sub_self, sq, mul_zero,
          zero_add, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_add,
          Nat.cast_one, Nat.cast_ofNat]
        norm_num
        ring
      linarith
    -- Step 4: Combine part1 + part2 via Fin.sum_univ_castSucc
    rw [Fin.sum_univ_castSucc, mul_add]
    linarith

/-- Transfer `zmod4_pi_bound` to any homomorphism from `ι → ZMod 4` into a finite group `G`. -/
lemma transCost_zmod4_hom_le {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ZMod 4) → G) (hΦ : ∀ u v, Φ (u + v) = Φ u * Φ v)
    (f : G → ℝ) (k : ι → ZMod 4) :
    transCost f (Φ k) ≤
      (1 / 2 : ℝ) * ∑ i : ι, ∑ t : Turn,
        transCost f (Φ (Pi.single i ((t.val + 1 : ℕ) : ZMod 4))) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m := Fintype.card ι
  let Ψ : (Fin m → ZMod 4) → G := fun v => Φ (fun i => v (e i))
  have hΨ : ∀ u v, Ψ (u + v) = Ψ u * Ψ v := fun u v => hΦ _ _
  have havg : ∀ w : Fin m → ZMod 4,
      (Fintype.card (Fin m → ZMod 4) : ℝ) * transCost f (Ψ w) =
        ∑ g : G, ∑ u : Fin m → ZMod 4, (f (Ψ (u + w) * g) - f (Ψ u * g)) ^ 2 := by
    intro w
    rw [Finset.sum_comm]
    have hin : ∀ u : Fin m → ZMod 4,
        ∑ g : G, (f (Ψ (u + w) * g) - f (Ψ u * g)) ^ 2 = transCost f (Ψ w) := by
      intro u
      have hcomm : Ψ (u + w) = Ψ w * Ψ u := by rw [add_comm, hΨ]
      simp_rw [hcomm, mul_assoc]
      exact Equiv.sum_comp (Equiv.mulLeft (Ψ u)) (fun x => (f (Ψ w * x) - f x) ^ 2)
    simp [hin]
  let k' : Fin m → ZMod 4 := fun j => k (e.symm j)
  have hk' : Ψ k' = Φ k := by
    dsimp [Ψ, k']
    congr 1; ext i; simp
  have hsingle : ∀ (j : Fin m) (t : Turn),
      Ψ (Pi.single j ((t.val + 1 : ℕ) : ZMod 4)) =
        Φ (Pi.single (e.symm j) ((t.val + 1 : ℕ) : ZMod 4)) := by
    intro j t
    dsimp [Ψ]
    congr 1; ext i
    simp only [Pi.single_apply]
    by_cases h : e i = j
    · have hi : i = e.symm j := by rw [← h, Equiv.symm_apply_apply]
      simp [hi]
    · have hi : i ≠ e.symm j := fun hi => h (by rw [hi, Equiv.apply_symm_apply])
      simp [h, hi]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin m → ZMod 4) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → ZMod 4)
  have hineq :
      (Fintype.card (Fin m → ZMod 4) : ℝ) * transCost f (Ψ k') ≤
        (Fintype.card (Fin m → ZMod 4) : ℝ) *
          ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ t : Turn,
            transCost f (Ψ (Pi.single j ((t.val + 1 : ℕ) : ZMod 4)))) := by
    rw [havg k']
    calc ∑ g : G, ∑ u : Fin m → ZMod 4, (f (Ψ (u + k') * g) - f (Ψ u * g)) ^ 2
        ≤ ∑ g : G, (1 / 2 : ℝ) * ∑ j : Fin m, ∑ t : Turn,
            ∑ u : Fin m → ZMod 4,
              (f (Ψ (u + Pi.single j ((t.val + 1 : ℕ) : ZMod 4)) * g) - f (Ψ u * g)) ^ 2 := by
          refine Finset.sum_le_sum fun g _ => ?_
          exact zmod4_pi_bound m (fun u => f (Ψ u * g)) k'
      _ = (1 / 2 : ℝ) * ∑ j : Fin m, ∑ t : Turn,
            ∑ g : G, ∑ u : Fin m → ZMod 4,
              (f (Ψ (u + Pi.single j ((t.val + 1 : ℕ) : ZMod 4)) * g) - f (Ψ u * g)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = (Fintype.card (Fin m → ZMod 4) : ℝ) *
            ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ t : Turn,
              transCost f (Ψ (Pi.single j ((t.val + 1 : ℕ) : ZMod 4)))) := by
          simp_rw [← havg]
          simp_rw [← Finset.mul_sum]
          ring
  have hcancel : transCost f (Ψ k') ≤
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ t : Turn,
        transCost f (Ψ (Pi.single j ((t.val + 1 : ℕ) : ZMod 4))) :=
    le_of_mul_le_mul_left hineq hcard_pos
  rw [hk'] at hcancel
  simp_rw [hsingle] at hcancel
  have hsum_eq : ∑ j : Fin m, ∑ t : Turn,
      transCost f (Φ (Pi.single (e.symm j) ((t.val + 1 : ℕ) : ZMod 4))) =
      ∑ i : ι, ∑ t : Turn, transCost f (Φ (Pi.single i ((t.val + 1 : ℕ) : ZMod 4))) :=
    Equiv.sum_comp e.symm (fun i => ∑ t : Turn, transCost f (Φ (Pi.single i ((t.val + 1 : ℕ) : ZMod 4))))
  rwa [hsum_eq] at hcancel

/-- Powers of a single quarter-turn `turnPerm a i 0` reproduce all three `Turn` values and have order 4. -/
lemma rotate_comp_self {n : ℕ} (a : Axis) (p : Pos n) :
    rotate a 0 (rotate a 0 p) = rotate a 1 p ∧
    rotate a 0 (rotate a 1 p) = rotate a 2 p ∧
    rotate a 0 (rotate a 2 p) = p := by
  fin_cases a <;> simp [rotate]

lemma rotateSticker_comp_self {n : ℕ} (a : Axis) (s : Sticker n) :
    rotateSticker a 0 (rotateSticker a 0 s) = rotateSticker a 1 s ∧
    rotateSticker a 0 (rotateSticker a 1 s) = rotateSticker a 2 s ∧
    rotateSticker a 0 (rotateSticker a 2 s) = s := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp [rotateSticker, (rotate_comp_self a _).1]
  · simp [rotateSticker, (rotate_comp_self a _).2.1]
  · simp [rotateSticker, (rotate_comp_self a _).2.2]

lemma coord_rotate {n : ℕ} (a : Axis) (k : Turn) (p : Pos n) :
    coord a (rotate a k p) = coord a p := by
  fin_cases a <;> fin_cases k <;> rfl

lemma coord_moveSticker {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (s : Sticker n) :
    coord a (cubie (moveSticker a i k s)) = coord a (cubie s) := by
  unfold moveSticker
  split_ifs with h
  · exact coord_rotate a k s.val.1
  · rfl

lemma turnPerm_apply {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (s : Sticker n) :
    turnPerm a i k s = moveSticker a i k s := rfl

lemma turnPerm_mul_zero {n : ℕ} (a : Axis) (i : Fin n) :
    turnPerm a i 0 * turnPerm a i 0 = turnPerm a i 1 ∧
    turnPerm a i 0 * turnPerm a i 1 = turnPerm a i 2 ∧
    turnPerm a i 0 * turnPerm a i 2 = 1 := by
  refine ⟨Equiv.ext fun s => ?_, Equiv.ext fun s => ?_, Equiv.ext fun s => ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, turnPerm_apply]
    have hc := coord_moveSticker a i 0 s
    unfold moveSticker at hc ⊢
    by_cases h : coord a (cubie s) = i
    · rw [if_pos h] at hc ⊢
      rw [if_pos (hc.trans h), if_pos h]
      exact (rotateSticker_comp_self a s).1
    · rw [if_neg h, if_neg h, if_neg h]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, turnPerm_apply]
    have hc := coord_moveSticker a i 1 s
    unfold moveSticker at hc ⊢
    by_cases h : coord a (cubie s) = i
    · rw [if_pos h] at hc ⊢
      rw [if_pos (hc.trans h), if_pos h]
      exact (rotateSticker_comp_self a s).2.1
    · rw [if_neg h, if_neg h, if_neg h]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq, turnPerm_apply]
    have hc := coord_moveSticker a i 2 s
    unfold moveSticker at hc ⊢
    by_cases h : coord a (cubie s) = i
    · rw [if_pos h] at hc ⊢
      rw [if_pos (hc.trans h)]
      exact (rotateSticker_comp_self a s).2.2
    · rw [if_neg h, if_neg h]

lemma turnPerm_pow_four {n : ℕ} (a : Axis) (i : Fin n) :
    (turnPerm a i 0) ^ 4 = 1 := by
  have ⟨h1, h2, h3⟩ := turnPerm_mul_zero a i
  calc (turnPerm a i 0) ^ 4
      = turnPerm a i 0 * (turnPerm a i 0 * (turnPerm a i 0 * turnPerm a i 0)) := by
        simp [pow_succ, mul_assoc]
    _ = 1 := by rw [h1, h2, h3]

lemma moveSticker_of_eq {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (s : Sticker n)
    (h : coord a (cubie s) = i) : moveSticker a i k s = rotateSticker a k s := by
  unfold moveSticker; exact if_pos h

lemma moveSticker_of_ne {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (s : Sticker n)
    (h : coord a (cubie s) ≠ i) : moveSticker a i k s = s := by
  unfold moveSticker; exact if_neg h

lemma turnPerm_comm_same_axis {n : ℕ} (a : Axis) {i j : Fin n} (hij : i ≠ j) (k₁ k₂ : Turn) :
    turnPerm a i k₁ * turnPerm a j k₂ = turnPerm a j k₂ * turnPerm a i k₁ := by
  apply Equiv.ext
  intro s
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, turnPerm_apply]
  by_cases hi : coord a (cubie s) = i
  · have hj : coord a (cubie s) ≠ j := by rw [hi]; exact hij
    have hj1 : coord a (cubie (rotateSticker a k₁ s)) ≠ j := by
      have : coord a (cubie (rotateSticker a k₁ s)) = coord a (cubie s) := coord_rotate a k₁ s.val.1
      rw [this, hi]; exact hij
    rw [moveSticker_of_ne a j k₂ s hj, moveSticker_of_eq a i k₁ s hi,
      moveSticker_of_ne a j k₂ _ hj1]
  · by_cases hj : coord a (cubie s) = j
    · have hi2 : coord a (cubie (rotateSticker a k₂ s)) ≠ i := by
        have : coord a (cubie (rotateSticker a k₂ s)) = coord a (cubie s) := coord_rotate a k₂ s.val.1
        rw [this, hj]; exact hij.symm
      rw [moveSticker_of_eq a j k₂ s hj, moveSticker_of_ne a i k₁ s hi,
        moveSticker_of_ne a i k₁ _ hi2, moveSticker_of_eq a j k₂ s hj]
    · rw [moveSticker_of_ne a j k₂ s hj, moveSticker_of_ne a i k₁ s hi,
        moveSticker_of_ne a j k₂ s hj]

/-- Simultaneous turn on a single axis `a`, turning each layer `i ∈ L` by `k i : ZMod 4` quarter-turns. -/
def layerPow {n : ℕ} {L : Finset (Fin n)} (a : Axis) (i : ↥L) (z : ZMod 4) : cubeGroup L :=
  (generator (a, i, 0)) ^ z.val

lemma layerPow_zero {n : ℕ} {L : Finset (Fin n)} (a : Axis) (i : ↥L) :
    layerPow a i 0 = 1 := by
  simp [layerPow]

lemma layerPow_add {n : ℕ} {L : Finset (Fin n)} (a : Axis) (i : ↥L) (x y : ZMod 4) :
    layerPow a i (x + y) = layerPow a i x * layerPow a i y := by
  have h4 : (generator (layers := L) (a, i, 0)) ^ 4 = 1 := by
    apply Subtype.ext
    simpa [generator, generatorPerm] using turnPerm_pow_four a i.1
  unfold layerPow
  rw [← pow_add, ZMod.val_add]
  have hmod : ∀ m : ℕ, (generator (layers := L) (a, i, 0)) ^ (m % 4) =
      (generator (layers := L) (a, i, 0)) ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h4, one_pow, one_mul]
  exact hmod (x.val + y.val)

lemma layerPow_comm {n : ℕ} {L : Finset (Fin n)} (a : Axis) (i j : ↥L) (x y : ZMod 4) :
    layerPow a i x * layerPow a j y = layerPow a j y * layerPow a i x := by
  by_cases hij : i = j
  · subst hij; rw [← layerPow_add, ← layerPow_add, add_comm]
  · have hcomm : generator (layers := L) (a, i, 0) * generator (layers := L) (a, j, 0) =
        generator (layers := L) (a, j, 0) * generator (layers := L) (a, i, 0) := by
      apply Subtype.ext
      exact turnPerm_comm_same_axis a (fun h => hij (Subtype.ext h)) 0 0
    exact Commute.pow_pow hcomm x.val y.val

lemma layerPow_turn {n : ℕ} {L : Finset (Fin n)} (a : Axis) (i : ↥L) (t : Turn) :
    layerPow a i ((t.val + 1 : ℕ) : ZMod 4) = generator (a, i, t) := by
  have ⟨h1, h2, _⟩ := turnPerm_mul_zero a i.1
  apply Subtype.ext
  fin_cases t
  · change (turnPerm a i.1 0) ^ (1 : ZMod 4).val = turnPerm a i.1 0
    rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
  · change (turnPerm a i.1 0) ^ (2 : ZMod 4).val = turnPerm a i.1 1
    rw [show (2 : ZMod 4).val = 2 by decide, sq, h1]
  · change (turnPerm a i.1 0) ^ (3 : ZMod 4).val = turnPerm a i.1 2
    rw [show (3 : ZMod 4).val = 3 by decide, pow_succ, sq, h1]
    have hc : turnPerm a i.1 1 * turnPerm a i.1 0 = turnPerm a i.1 0 * turnPerm a i.1 1 := by
      rw [← h1, mul_assoc]
    rw [hc, h2]

/-- Product of `layerPow a i (k i)` over any subset `T : Finset ↥L`. -/
noncomputable def simTurnOn {n : ℕ} {L : Finset (Fin n)} (a : Axis) (T : Finset ↥L)
    (k : ↥L → ZMod 4) : cubeGroup L :=
  T.noncommProd (fun i => layerPow a i (k i)) (fun i _ j _ _ => layerPow_comm a i j _ _)

noncomputable def simTurn {n : ℕ} {L : Finset (Fin n)} (a : Axis) (k : ↥L → ZMod 4) : cubeGroup L :=
  simTurnOn a Finset.univ k

lemma simTurnOn_empty {n : ℕ} {L : Finset (Fin n)} (a : Axis) (k : ↥L → ZMod 4) :
    simTurnOn a ∅ k = 1 :=
  Finset.noncommProd_empty _ _

lemma simTurnOn_insert {n : ℕ} {L : Finset (Fin n)} (a : Axis) (j : ↥L) (T : Finset ↥L)
    (hj : j ∉ T) (k : ↥L → ZMod 4) :
    simTurnOn a (insert j T) k = layerPow a j (k j) * simTurnOn a T k :=
  Finset.noncommProd_insert_of_notMem T j _ _ hj

lemma simTurnOn_add {n : ℕ} {L : Finset (Fin n)} (a : Axis) (T : Finset ↥L)
    (k₁ k₂ : ↥L → ZMod 4) :
    simTurnOn a T (k₁ + k₂) = simTurnOn a T k₁ * simTurnOn a T k₂ := by
  induction T using Finset.induction_on with
  | empty => simp [simTurnOn_empty]
  | insert j T hj ih =>
    rw [simTurnOn_insert _ _ _ hj, simTurnOn_insert _ _ _ hj, simTurnOn_insert _ _ _ hj,
      ih, Pi.add_apply, layerPow_add]
    have hcomm : simTurnOn a T k₁ * layerPow a j (k₂ j) = layerPow a j (k₂ j) * simTurnOn a T k₁ := by
      clear ih hj
      induction T using Finset.induction_on with
      | empty => simp [simTurnOn_empty]
      | insert m T' hm ih' =>
        rw [simTurnOn_insert _ _ _ hm, mul_assoc, ih', ← mul_assoc,
          layerPow_comm a m j, mul_assoc]
    calc layerPow a j (k₁ j) * layerPow a j (k₂ j) * (simTurnOn a T k₁ * simTurnOn a T k₂)
        = layerPow a j (k₁ j) * (layerPow a j (k₂ j) * simTurnOn a T k₁) * simTurnOn a T k₂ := by
          simp [mul_assoc]
      _ = layerPow a j (k₁ j) * (simTurnOn a T k₁ * layerPow a j (k₂ j)) * simTurnOn a T k₂ := by
          rw [hcomm]
      _ = layerPow a j (k₁ j) * simTurnOn a T k₁ * (layerPow a j (k₂ j) * simTurnOn a T k₂) := by
          simp [mul_assoc]

lemma simTurn_add {n : ℕ} {L : Finset (Fin n)} (a : Axis) (k₁ k₂ : ↥L → ZMod 4) :
    simTurn a (k₁ + k₂) = simTurn a k₁ * simTurn a k₂ :=
  simTurnOn_add a Finset.univ k₁ k₂

lemma simTurnOn_eq_one_of_zero {n : ℕ} {L : Finset (Fin n)} (a : Axis) (T : Finset ↥L)
    (k : ↥L → ZMod 4) (hk : ∀ j ∈ T, k j = 0) : simTurnOn a T k = 1 := by
  induction T using Finset.induction_on with
  | empty => exact simTurnOn_empty a k
  | insert j T hj ih =>
    rw [simTurnOn_insert _ _ _ hj, hk j (Finset.mem_insert_self j T), layerPow_zero, one_mul]
    exact ih fun m hm => hk m (Finset.mem_insert_of_mem hm)

lemma simTurn_single {n : ℕ} {L : Finset (Fin n)} (a : Axis) (i : ↥L) (z : ZMod 4) :
    simTurn a (Pi.single i z) = layerPow a i z := by
  unfold simTurn
  have huniv : (Finset.univ : Finset ↥L) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  rw [huniv, simTurnOn_insert _ _ _ (Finset.notMem_erase i _)]
  have hrest : simTurnOn a (Finset.univ.erase i) (Pi.single i z) = 1 :=
    simTurnOn_eq_one_of_zero a _ _ fun j hj => by
      simp [(Finset.mem_erase.mp hj).1]
  rw [hrest, mul_one, Pi.single_eq_same]

lemma simTurn_apply_sticker {n : ℕ} {L : Finset (Fin n)} (a : Axis) (k : ↥L → ZMod 4)
    (s : Sticker n) :
    (simTurn a k).val s =
      if h : coord a (cubie s) ∈ L then
        (layerPow a ⟨coord a (cubie s), h⟩ (k ⟨coord a (cubie s), h⟩)).val s
      else s := by
  have hmem_finset : ∀ (T : Finset ↥L),
      (simTurnOn a T k).val s =
        if h : ∃ i ∈ T, i.1 = coord a (cubie s) then
          (layerPow a h.choose (k h.choose)).val s
        else s := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [simTurnOn_empty]
    | insert j T hj ih =>
      rw [simTurnOn_insert _ _ _ hj]
      simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      have hz4_cases : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
        intro z; fin_cases z
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hcoord_layer : ∀ (m : ↥L) (z : ZMod 4) (u : Sticker n),
          coord a (cubie ((layerPow a m z).val u)) = coord a (cubie u) := by
        intro m z u
        rcases hz4_cases z with rfl | rfl | rfl | rfl
        · rw [layerPow_zero]; rfl
        · have h1 := layerPow_turn a m 0
          rw [show (((0 : Turn).val + 1 : ℕ) : ZMod 4) = 1 by decide] at h1
          rw [h1]; exact coord_moveSticker a m.1 0 u
        · have h2 := layerPow_turn a m 1
          rw [show (((1 : Turn).val + 1 : ℕ) : ZMod 4) = 2 by decide] at h2
          rw [h2]; exact coord_moveSticker a m.1 1 u
        · have h3 := layerPow_turn a m 2
          rw [show (((2 : Turn).val + 1 : ℕ) : ZMod 4) = 3 by decide] at h3
          rw [h3]; exact coord_moveSticker a m.1 2 u
      have hfix_layer : ∀ (m : ↥L) (z : ZMod 4) (u : Sticker n),
          coord a (cubie u) ≠ m.1 → (layerPow a m z).val u = u := by
        intro m z u hne
        rcases hz4_cases z with rfl | rfl | rfl | rfl
        · rw [layerPow_zero]; rfl
        · have h1 := layerPow_turn a m 0
          rw [show (((0 : Turn).val + 1 : ℕ) : ZMod 4) = 1 by decide] at h1
          rw [h1]; change moveSticker a m.1 0 u = u; simp [moveSticker, hne]
        · have h2 := layerPow_turn a m 1
          rw [show (((1 : Turn).val + 1 : ℕ) : ZMod 4) = 2 by decide] at h2
          rw [h2]; change moveSticker a m.1 1 u = u; simp [moveSticker, hne]
        · have h3 := layerPow_turn a m 2
          rw [show (((2 : Turn).val + 1 : ℕ) : ZMod 4) = 3 by decide] at h3
          rw [h3]; change moveSticker a m.1 2 u = u; simp [moveSticker, hne]
      rw [ih]
      by_cases hT : ∃ i ∈ T, i.1 = coord a (cubie s)
      · rw [dif_pos hT]
        have hjne : coord a (cubie s) ≠ j.1 := by
          intro heq
          have hi_eq : hT.choose = j := Subtype.ext (hT.choose_spec.2.trans heq)
          exact hj (hi_eq ▸ hT.choose_spec.1)
        have hc' : coord a (cubie ((layerPow a hT.choose (k hT.choose)).val s)) ≠ j.1 := by
          rw [hcoord_layer]; exact hjne
        rw [hfix_layer j (k j) _ hc']
        have hT' : ∃ i ∈ insert j T, i.1 = coord a (cubie s) :=
          ⟨hT.choose, Finset.mem_insert_of_mem hT.choose_spec.1, hT.choose_spec.2⟩
        rw [dif_pos hT']
        have heq_ch : hT'.choose = hT.choose := Subtype.ext (hT'.choose_spec.2.trans hT.choose_spec.2.symm)
        rw [heq_ch]
      · rw [dif_neg hT]
        by_cases hjc : j.1 = coord a (cubie s)
        · have hT' : ∃ i ∈ insert j T, i.1 = coord a (cubie s) := ⟨j, Finset.mem_insert_self j T, hjc⟩
          rw [dif_pos hT']
          have heq_ch : hT'.choose = j := Subtype.ext (hT'.choose_spec.2.trans hjc.symm)
          rw [heq_ch]
        · rw [hfix_layer j (k j) s (Ne.symm hjc)]
          have hT' : ¬ ∃ i ∈ insert j T, i.1 = coord a (cubie s) := by
            rintro ⟨i, hi, hic⟩
            rcases Finset.mem_insert.mp hi with rfl | hiT
            · exact hjc hic
            · exact hT ⟨i, hiT, hic⟩
          rw [dif_neg hT']
  rw [simTurn, hmem_finset]
  by_cases h : coord a (cubie s) ∈ L
  · have hex : ∃ i ∈ (Finset.univ : Finset ↥L), i.1 = coord a (cubie s) :=
      ⟨⟨coord a (cubie s), h⟩, Finset.mem_univ _, rfl⟩
    rw [dif_pos hex, dif_pos h]
    have heq : hex.choose = ⟨coord a (cubie s), h⟩ := Subtype.ext hex.choose_spec.2
    rw [heq]
  · have hnex : ¬ ∃ i ∈ (Finset.univ : Finset ↥L), i.1 = coord a (cubie s) := by
      rintro ⟨i, _, hi⟩; exact h (hi ▸ i.2)
    rw [dif_neg hnex, dif_neg h]

/-- Every simultaneous same-axis turn has translation cost at most `dirichletEnergy generator f`. -/
lemma transCost_simTurn_le {n : ℕ} {L : Finset (Fin n)} (a : Axis) (k : ↥L → ZMod 4)
    (f : cubeGroup L → ℝ) :
    transCost f (simTurn a k) ≤ dirichletEnergy generator f := by
  have h1 := transCost_zmod4_hom_le (simTurn (L := L) a) (simTurn_add a) f k
  have hrew : ∀ (i : ↥L) (t : Turn),
      simTurn a (Pi.single i ((t.val + 1 : ℕ) : ZMod 4)) = generator (a, i, t) := fun i t => by
    rw [simTurn_single, layerPow_turn]
  simp_rw [hrew] at h1
  refine h1.trans ?_
  unfold dirichletEnergy
  gcongr
  have hsplit : ∑ g : Generator L, transCost f (generator g) =
      ∑ a' : Axis, ∑ i : ↥L, ∑ t : Turn, transCost f (generator (a', i, t)) := by
    simp only [Generator, Fintype.sum_prod_type]
  rw [hsplit]
  exact Finset.single_le_sum (f := fun a' : Axis => ∑ i : ↥L, ∑ t : Turn, transCost f (generator (a', i, t)))
    (fun a' _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => transCost_nonneg f _)
    (Finset.mem_univ a)

abbrev SimStep {n : ℕ} (L : Finset (Fin n)) := Axis × (↥L → ZMod 4)
abbrev SimWord {n : ℕ} (L : Finset (Fin n)) := List (SimStep L)

noncomputable def evalSimWord {n : ℕ} {L : Finset (Fin n)} (w : SimWord L) : cubeGroup L :=
  (w.map fun s => simTurn s.1 s.2).prod

lemma transCost_evalSimWord_le {n : ℕ} {L : Finset (Fin n)} (w : SimWord L)
    (f : cubeGroup L → ℝ) :
    transCost f (evalSimWord w) ≤ (w.length : ℝ) ^ 2 * dirichletEnergy generator f := by
  unfold evalSimWord
  have h := transCost_listProd_le_uniform f (dirichletEnergy generator f)
    (w.map fun s => simTurn s.1 s.2) fun g hg => by
      rcases List.mem_map.mp hg with ⟨s, _, rfl⟩
      exact transCost_simTurn_le s.1 s.2 f
  simpa [List.length_map] using h

end SimTurnBound

/- ## Section 3: Rectangle-Walk Spectral Gap on `(ZMod 3)^P` -/

section RectSpectralGap

noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma omega3_ne_one : omega3 ≠ 1 := by
  unfold omega3
  intro h
  have hre : (Complex.exp (2 * ↑Real.pi * Complex.I / 3)).re = (1 : ℂ).re := congrArg Complex.re h
  have harg : (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  linarith

lemma omega3_sum_zero : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hfac : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    calc (omega3 - 1) * (1 + omega3 + omega3 ^ 2)
        = omega3 ^ 3 - 1 := by ring
      _ = 0 := by rw [omega3_pow_three, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega3_ne_one)

lemma omega3_conj : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  have h1 : starRingEnd ℂ omega3 = Complex.exp (-(2 * ↑Real.pi * Complex.I / 3)) := by
    unfold omega3
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [h1]
  have hmul : Complex.exp (-(2 * ↑Real.pi * Complex.I / 3)) * omega3 = 1 := by
    unfold omega3
    rw [← Complex.exp_add]
    simp
  have h2 : omega3 ^ 2 * omega3 = 1 := by
    calc omega3 ^ 2 * omega3 = omega3 ^ 3 := by ring
      _ = 1 := omega3_pow_three
  exact mul_right_cancel₀ (show omega3 ≠ 0 from Complex.exp_ne_zero _) (hmul.trans h2.symm)

noncomputable def chi3 (z : ZMod 3) : ℂ := omega3 ^ z.val

lemma chi3_zero : chi3 0 = 1 := by simp [chi3]

lemma chi3_add (x y : ZMod 3) : chi3 (x + y) = chi3 x * chi3 y := by
  unfold chi3
  rw [← pow_add, ZMod.val_add]
  have hmod : ∀ m : ℕ, omega3 ^ (m % 3) = omega3 ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, omega3_pow_three, one_pow, one_mul]
  exact hmod (x.val + y.val)

lemma chi3_neg (x : ZMod 3) : chi3 (-x) = starRingEnd ℂ (chi3 x) := by
  have hmul : chi3 (-x) * chi3 x = 1 := by rw [← chi3_add, neg_add_cancel, chi3_zero]
  have hconj : starRingEnd ℂ (chi3 x) * chi3 x = 1 := by
    unfold chi3
    rw [map_pow, omega3_conj, ← pow_mul, ← pow_add]
    have : 2 * x.val + x.val = 3 * x.val := by ring
    rw [this, pow_mul, omega3_pow_three, one_pow]
  have hne : chi3 x ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma sum_chi3 (a : ZMod 3) :
    ∑ u : ZMod 3, chi3 (a * u) = if a = 0 then (3 : ℂ) else 0 := by
  have hz3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hz3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp [chi3]; norm_num
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h0 : ((1 : ZMod 3) * 0).val = 0 := by decide
    have h1 : ((1 : ZMod 3) * 1).val = 1 := by decide
    have h2 : ((1 : ZMod 3) * 2).val = 2 := by decide
    rw [if_neg h10]
    unfold chi3
    rw [h0, h1, h2]
    linear_combination omega3_sum_zero
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h0 : ((2 : ZMod 3) * 0).val = 0 := by decide
    have h1 : ((2 : ZMod 3) * 1).val = 2 := by decide
    have h2 : ((2 : ZMod 3) * 2).val = 1 := by decide
    rw [if_neg h20]
    unfold chi3
    rw [h0, h1, h2]
    linear_combination omega3_sum_zero

lemma norm_sq_one_sub_chi3 (z : ZMod 3) :
    ‖(1 : ℂ) - chi3 z‖ ^ 2 = if z = 0 then 0 else 3 := by
  have hsq : ‖(1 : ℂ) - chi3 z‖ ^ 2 =
      (((1 : ℂ) - chi3 z) * starRingEnd ℂ ((1 : ℂ) - chi3 z)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hsq, map_sub, map_one, ← chi3_neg]
  rcases zmod3_cases z with rfl | rfl | rfl
  · simp [chi3]
  · rw [if_neg (by decide : (1 : ZMod 3) ≠ 0)]
    have h1 : ((1 : ℂ) - chi3 1) * (1 - chi3 (-1)) = 3 := by
      have hneg : (-1 : ZMod 3) = 2 := by decide
      rw [hneg]
      unfold chi3
      rw [show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide]
      linear_combination -omega3_sum_zero + omega3_pow_three
    rw [h1]; simp
  · rw [if_neg (by decide : (2 : ZMod 3) ≠ 0)]
    have h2 : ((1 : ℂ) - chi3 2) * (1 - chi3 (-2)) = 3 := by
      have hneg : (-2 : ZMod 3) = 1 := by decide
      rw [hneg]
      unfold chi3
      rw [show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide]
      linear_combination -omega3_sum_zero + omega3_pow_three
    rw [h2]; simp

/-- Dot product on `P → ZMod 3`. -/
def zmod3Dot {P : Type*} [Fintype P] (a u : P → ZMod 3) : ZMod 3 :=
  ∑ p : P, a p * u p

lemma zmod3Dot_add_right {P : Type*} [Fintype P] (a u v : P → ZMod 3) :
    zmod3Dot a (u + v) = zmod3Dot a u + zmod3Dot a v := by
  simp [zmod3Dot, mul_add, Finset.sum_add_distrib]

lemma zmod3Dot_sub_left {P : Type*} [Fintype P] (a b u : P → ZMod 3) :
    zmod3Dot (a - b) u = zmod3Dot a u - zmod3Dot b u := by
  simp [zmod3Dot, sub_mul, Finset.sum_sub_distrib]

lemma sum_chi3_zmod3Dot {P : Type*} [Fintype P] [DecidableEq P] (a : P → ZMod 3) :
    ∑ u : P → ZMod 3, chi3 (zmod3Dot a u) =
      if a = 0 then (Fintype.card (P → ZMod 3) : ℂ) else 0 := by
  have hprod : ∀ u : P → ZMod 3, chi3 (zmod3Dot a u) = ∏ p : P, chi3 (a p * u p) := fun u => by
    unfold zmod3Dot
    induction (Finset.univ : Finset P) using Finset.induction_on with
    | empty => simp [chi3_zero]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.prod_insert hp, chi3_add, ih]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun p (x : ZMod 3) => chi3 (a p * x))]
  simp_rw [sum_chi3]
  by_cases ha : a = 0
  · subst ha
    simp [Fintype.card_pi, ZMod.card]
  · rw [if_neg ha]
    have hex : ∃ p : P, a p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    obtain ⟨p₀, hp₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (if_neg hp₀)

/-- Plancherel identity for finite differences on `P → ZMod 3`. -/
lemma zmod3_plancherel_diff {P : Type*} [Fintype P] [DecidableEq P]
    (φ : (P → ZMod 3) → ℝ) (w : P → ZMod 3) :
    (Fintype.card (P → ZMod 3) : ℝ) * ∑ u : P → ZMod 3, (φ (u + w) - φ u) ^ 2 =
      ∑ a : P → ZMod 3,
        ‖∑ u : P → ZMod 3, (φ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2 *
          ‖(1 : ℂ) - chi3 (zmod3Dot a w)‖ ^ 2 := by
  let V := P → ZMod 3
  let hat : V → ℂ := fun a => ∑ u : V, (φ u : ℂ) * chi3 (-(zmod3Dot a u))
  have hstep : ∀ a : V,
      ∑ u : V, ((φ (u + w) - φ u : ℝ) : ℂ) * chi3 (-(zmod3Dot a u)) =
        hat a * (chi3 (zmod3Dot a w) - 1) := by
    intro a
    have hshift : ∑ u : V, (φ (u + w) : ℂ) * chi3 (-(zmod3Dot a u)) =
        hat a * chi3 (zmod3Dot a w) := by
      calc ∑ u : V, (φ (u + w) : ℂ) * chi3 (-(zmod3Dot a u))
          = ∑ u : V, (φ (u + w) : ℂ) * chi3 (-(zmod3Dot a (u + w))) * chi3 (zmod3Dot a w) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [mul_assoc, ← chi3_add, zmod3Dot_add_right]
            ring_nf
        _ = (∑ u : V, (φ (u + w) : ℂ) * chi3 (-(zmod3Dot a (u + w)))) * chi3 (zmod3Dot a w) := by
            rw [Finset.sum_mul]
        _ = hat a * chi3 (zmod3Dot a w) := by
            congr 1
            exact Equiv.sum_comp (Equiv.addRight w) (fun v => (φ v : ℂ) * chi3 (-(zmod3Dot a v)))
    calc ∑ u : V, ((φ (u + w) - φ u : ℝ) : ℂ) * chi3 (-(zmod3Dot a u))
        = (∑ u : V, (φ (u + w) : ℂ) * chi3 (-(zmod3Dot a u))) -
            (∑ u : V, (φ u : ℂ) * chi3 (-(zmod3Dot a u))) := by
          simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      _ = hat a * chi3 (zmod3Dot a w) - hat a := by rw [hshift]
      _ = hat a * (chi3 (zmod3Dot a w) - 1) := by ring
  let ψ : V → ℝ := fun u => φ (u + w) - φ u
  have hplanch : ((Fintype.card V : ℝ) * ∑ u : V, ψ u ^ 2 : ℂ) =
      ∑ a : V, ((‖∑ u : V, (ψ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm, map_sum, map_mul, Complex.conj_ofReal, ← chi3_neg, neg_neg]
    calc ((Fintype.card V : ℝ) * ∑ u : V, ψ u ^ 2 : ℂ)
        = ∑ u : V, ∑ v : V, (ψ u : ℂ) * (ψ v : ℂ) *
            (if v - u = 0 then (Fintype.card V : ℂ) else 0) := by
          simp only [Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single u]
          · simp [sq]; ring
          · intro v _ hvu
            have : v - u ≠ 0 := sub_ne_zero.mpr hvu
            simp [this]
          · intro hu; exact absurd (Finset.mem_univ u) hu
      _ = ∑ u : V, ∑ v : V, (ψ u : ℂ) * (ψ v : ℂ) *
            (∑ a : V, chi3 (zmod3Dot (v - u) a)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [sum_chi3_zmod3Dot]
      _ = ∑ a : V, (∑ u : V, (ψ u : ℂ) * chi3 (-(zmod3Dot a u))) *
            (∑ v : V, (ψ v : ℂ) * chi3 (zmod3Dot a v)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext u
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hdot : zmod3Dot (v - u) a = zmod3Dot a v + -(zmod3Dot a u) := by
            rw [zmod3Dot_sub_left, sub_eq_add_neg]
            congr 1
            · exact Finset.sum_congr rfl fun p _ => mul_comm (v p) (a p)
            · congr 1; exact Finset.sum_congr rfl fun p _ => mul_comm (u p) (a p)
          rw [hdot, chi3_add]
          ring
  have hreal : (Fintype.card V : ℝ) * ∑ u : V, ψ u ^ 2 =
      ∑ a : V, ‖∑ u : V, (ψ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2 := by
    have hre := congrArg Complex.re hplanch
    have hl : (((Fintype.card V : ℝ) * ∑ u : V, ψ u ^ 2 : ℝ) : ℂ).re =
        (Fintype.card V : ℝ) * ∑ u : V, ψ u ^ 2 := Complex.ofReal_re _
    have hr : (∑ a : V, ((‖∑ u : V, (ψ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2 : ℝ) : ℂ)).re =
        ∑ a : V, ‖∑ u : V, (ψ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Complex.ofReal_re _
    have hcast : ((Fintype.card V : ℝ) * ∑ u : V, ψ u ^ 2 : ℂ) =
        (((Fintype.card V : ℝ) * ∑ u : V, ψ u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast] at hre
    rw [← hl, ← hr]
    exact hre
  rw [hreal]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hstep a, norm_mul, mul_pow, norm_sub_rev]

/-- Rectangle indicator vector on ordered pairs `P := {p : I × I // p.1 ≠ p.2}`. -/
def rectVec {I : Type*} (χ : I → Fin 3) : {p : I × I // p.1 ≠ p.2} → ZMod 3 :=
  fun p => if χ p.1.1 = 1 ∧ χ p.1.2 = 2 then 1 else 0

/-- 4-point mixed-difference lower bound: for any nonzero `a : P → ZMod 3`, at least `1/9` of all
colorings `χ : I → Fin 3` have `zmod3Dot a (rectVec χ) ≠ 0`. -/
lemma rectVec_nonzero_count {I : Type*} [Fintype I] [DecidableEq I]
    (a : {p : I × I // p.1 ≠ p.2} → ZMod 3) (ha : a ≠ 0) :
    (Fintype.card (I → Fin 3) : ℝ) ≤
      9 * ((Finset.univ.filter fun χ : I → Fin 3 => zmod3Dot a (rectVec χ) ≠ 0).card : ℝ) := by
  classical
  have hex : ∃ p₀ : {p : I × I // p.1 ≠ p.2}, a p₀ ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  obtain ⟨⟨⟨r₀, s₀⟩, hrs⟩, ha₀⟩ := hex
  let J := {t : I // t ≠ r₀ ∧ t ≠ s₀}
  let split : (I → Fin 3) ≃ (J → Fin 3) × (Fin 3 × Fin 3) :=
    { toFun := fun χ => (fun t => χ t.1, (χ r₀, χ s₀))
      invFun := fun p t =>
        if hr : t = r₀ then p.2.1
        else if hs : t = s₀ then p.2.2
        else p.1 ⟨t, hr, hs⟩
      left_inv := fun χ => by
        ext t
        by_cases hr : t = r₀
        · subst hr; simp
        · by_cases hs : t = s₀
          · subst hs; simp [hr]
          · simp [hr, hs]
      right_inv := fun ⟨rest, c₁, c₂⟩ => by
        ext
        · rename_i t
          simp [t.2.1, t.2.2]
        · simp
        · simp [hrs.symm] }
  have h1 : ∀ rest : J → Fin 3,
      ∃ c : Fin 3 × Fin 3, zmod3Dot a (rectVec (split.symm (rest, c))) ≠ 0 := by
    intro rest
    let χ : Fin 3 → Fin 3 → I → Fin 3 := fun c₁ c₂ => split.symm (rest, (c₁, c₂))
    let Z : Fin 3 → Fin 3 → ZMod 3 := fun c₁ c₂ => zmod3Dot a (rectVec (χ c₁ c₂))
    have hmixed : Z 1 2 - Z 1 0 - Z 0 2 + Z 0 0 = a ⟨(r₀, s₀), hrs⟩ := by
      simp only [Z, zmod3Dot, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single ⟨(r₀, s₀), hrs⟩]
      · simp only [rectVec, χ, split, Equiv.coe_fn_symm_mk, dite_true, hrs.symm, dite_false,
          show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero]
      · rintro ⟨⟨r, s⟩, hne⟩ _ hpair
        have hpair' : r ≠ r₀ ∨ s ≠ s₀ := by
          by_contra h
          push Not at h
          exact hpair (Subtype.ext (Prod.ext h.1 h.2))
        by_cases hrr : r = r₀
        · subst hrr
          have hss : s ≠ s₀ := hpair'.resolve_left (not_not.mpr rfl)
          simp only [rectVec, χ, split, Equiv.coe_fn_symm_mk, dite_true, hss, hne.symm, dite_false]
          ring
        · by_cases hrs' : r = s₀
          · subst hrs'
            simp only [rectVec, χ, split, Equiv.coe_fn_symm_mk, hrs.symm, dite_false, dite_true,
              show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
              false_and, ↓reduceIte, mul_zero, sub_zero, add_zero]
          · by_cases hsr : s = r₀
            · subst hsr
              simp only [rectVec, χ, split, Equiv.coe_fn_symm_mk, hrr, hrs', dite_false, dite_true,
                show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide,
                and_false, ↓reduceIte, mul_zero, sub_zero, add_zero]
            · by_cases hss : s = s₀
              · subst hss
                simp only [rectVec, χ, split, Equiv.coe_fn_symm_mk, hrr, hrs', hrs.symm,
                  dite_false, dite_true]
                ring
              · simp only [rectVec, χ, split, Equiv.coe_fn_symm_mk, hrr, hrs', hsr, hss, dite_false]
                ring
      · intro h; exact absurd (Finset.mem_univ _) h
    by_contra hall
    push Not at hall
    have h12 : Z 1 2 = 0 := hall (1, 2)
    have h10 : Z 1 0 = 0 := hall (1, 0)
    have h02 : Z 0 2 = 0 := hall (0, 2)
    have h00 : Z 0 0 = 0 := hall (0, 0)
    rw [h12, h10, h02, h00] at hmixed
    simp only [sub_zero, add_zero] at hmixed
    exact ha₀ hmixed.symm
  -- Count via the equivalence `split`
  have hcard_eq : Fintype.card (I → Fin 3) = 9 * Fintype.card (J → Fin 3) := by
    rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  have hgood_ge : Fintype.card (J → Fin 3) ≤
      (Finset.univ.filter fun χ : I → Fin 3 => zmod3Dot a (rectVec χ) ≠ 0).card := by
    let f : (J → Fin 3) → (I → Fin 3) := fun rest => split.symm (rest, (h1 rest).choose)
    have hfinj : Function.Injective f := by
      intro r₁ r₂ h
      have h' := congrArg split h
      simp only [f, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
      exact h'.1
    calc Fintype.card (J → Fin 3)
        = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (Finset.univ.filter fun χ : I → Fin 3 => zmod3Dot a (rectVec χ) ≠ 0).card := by
          refine Finset.card_le_card fun χ hχ => ?_
          rcases Finset.mem_image.mp hχ with ⟨rest, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h1 rest).choose_spec⟩
  have hnat : Fintype.card (I → Fin 3) ≤
      9 * (Finset.univ.filter fun χ : I → Fin 3 => zmod3Dot a (rectVec χ) ≠ 0).card := by
    omega
  exact_mod_cast hnat

/-- Transfer the rectangle-walk spectral gap to any homomorphism `Φ : (P → ZMod 3) → G`. -/
lemma transCost_rect_hom_le {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (Φ : ({p : I × I // p.1 ≠ p.2} → ZMod 3) → G)
    (hΦ : ∀ u v, Φ (u + v) = Φ u * Φ v)
    (f : G → ℝ) (B : ℝ)
    (hB : ∀ χ : I → Fin 3, transCost f (Φ (rectVec χ)) ≤ B)
    (w : {p : I × I // p.1 ≠ p.2} → ZMod 3) :
    transCost f (Φ w) ≤ 9 * B := by
  classical
  let P := {p : I × I // p.1 ≠ p.2}
  let V := P → ZMod 3
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hCpos : (0 : ℝ) < (Fintype.card (I → Fin 3) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := I → Fin 3)
  have havg : ∀ v : V,
      (Fintype.card V : ℝ) * transCost f (Φ v) =
        ∑ g : G, ∑ u : V, (f (Φ (u + v) * g) - f (Φ u * g)) ^ 2 := by
    intro v
    rw [Finset.sum_comm]
    have hin : ∀ u : V, ∑ g : G, (f (Φ (u + v) * g) - f (Φ u * g)) ^ 2 = transCost f (Φ v) := by
      intro u
      have hcomm : Φ (u + v) = Φ v * Φ u := by rw [add_comm, hΦ]
      simp_rw [hcomm, mul_assoc]
      exact Equiv.sum_comp (Equiv.mulLeft (Φ u)) (fun x => (f (Φ v * x) - f x) ^ 2)
    simp [hin]
  -- Pointwise Plancherel bound for each g : G
  have hpt : ∀ g : G,
      (Fintype.card (I → Fin 3) : ℝ) *
        ((Fintype.card V : ℝ) * ∑ u : V, (f (Φ (u + w) * g) - f (Φ u * g)) ^ 2) ≤
      9 * ∑ χ : I → Fin 3,
        ((Fintype.card V : ℝ) * ∑ u : V, (f (Φ (u + rectVec χ) * g) - f (Φ u * g)) ^ 2) := by
    intro g
    let φ : V → ℝ := fun u => f (Φ u * g)
    have hL : (Fintype.card V : ℝ) * ∑ u : V, (φ (u + w) - φ u) ^ 2 =
        ∑ a : V, ‖∑ u : V, (φ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2 *
          ‖(1 : ℂ) - chi3 (zmod3Dot a w)‖ ^ 2 := zmod3_plancherel_diff φ w
    have hR : ∀ χ : I → Fin 3,
        (Fintype.card V : ℝ) * ∑ u : V, (φ (u + rectVec χ) - φ u) ^ 2 =
        ∑ a : V, ‖∑ u : V, (φ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2 *
          ‖(1 : ℂ) - chi3 (zmod3Dot a (rectVec χ))‖ ^ 2 := fun χ =>
      zmod3_plancherel_diff φ (rectVec χ)
    change (Fintype.card (I → Fin 3) : ℝ) * ((Fintype.card V : ℝ) * ∑ u : V, (φ (u + w) - φ u) ^ 2) ≤
      9 * ∑ χ : I → Fin 3, ((Fintype.card V : ℝ) * ∑ u : V, (φ (u + rectVec χ) - φ u) ^ 2)
    rw [hL]
    simp_rw [hR]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    set coeff : ℝ := ‖∑ u : V, (φ u : ℂ) * chi3 (-(zmod3Dot a u))‖ ^ 2
    have hcoeff : 0 ≤ coeff := sq_nonneg _
    rw [← Finset.mul_sum]
    have hlhs_r : (Fintype.card (I → Fin 3) : ℝ) * (coeff * ‖(1 : ℂ) - chi3 (zmod3Dot a w)‖ ^ 2) =
        coeff * ((Fintype.card (I → Fin 3) : ℝ) * ‖(1 : ℂ) - chi3 (zmod3Dot a w)‖ ^ 2) := by ring
    have hrhs_r : 9 * (coeff * ∑ χ : I → Fin 3, ‖(1 : ℂ) - chi3 (zmod3Dot a (rectVec χ))‖ ^ 2) =
        coeff * (9 * ∑ χ : I → Fin 3, ‖(1 : ℂ) - chi3 (zmod3Dot a (rectVec χ))‖ ^ 2) := by ring
    rw [hlhs_r, hrhs_r]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    by_cases ha : a = 0
    · subst ha
      have hz0 : ∀ v : V, zmod3Dot 0 v = 0 := fun v => by
        simp [zmod3Dot]
      simp_rw [hz0, norm_sq_one_sub_chi3]
      simp
    · have hleft : ‖(1 : ℂ) - chi3 (zmod3Dot a w)‖ ^ 2 ≤ 3 := by
        rw [norm_sq_one_sub_chi3]; split_ifs <;> norm_num
      have hright : ∑ χ : I → Fin 3, ‖(1 : ℂ) - chi3 (zmod3Dot a (rectVec χ))‖ ^ 2 =
          3 * ((Finset.univ.filter fun χ : I → Fin 3 => zmod3Dot a (rectVec χ) ≠ 0).card : ℝ) := by
        simp_rw [norm_sq_one_sub_chi3]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.filter fun χ : I → Fin 3 => ¬ zmod3Dot a (rectVec χ) = 0) =
            Finset.univ.filter fun χ : I → Fin 3 => zmod3Dot a (rectVec χ) ≠ 0 := rfl
        rw [hfilt]; ring
      rw [hright]
      have hcnt := rectVec_nonzero_count a ha
      nlinarith
  -- Sum hpt over g : G
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G)) fun g _ => hpt g
  have hsumL : ∑ g : G, (Fintype.card (I → Fin 3) : ℝ) *
      ((Fintype.card V : ℝ) * ∑ u : V, (f (Φ (u + w) * g) - f (Φ u * g)) ^ 2) =
      (Fintype.card (I → Fin 3) : ℝ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * transCost f (Φ w))) := by
    simp_rw [← Finset.mul_sum, ← havg w]
  have hsumR : ∑ g : G, 9 * ∑ χ : I → Fin 3,
      ((Fintype.card V : ℝ) * ∑ u : V, (f (Φ (u + rectVec χ) * g) - f (Φ u * g)) ^ 2) =
      9 * ((Fintype.card V : ℝ) * ∑ χ : I → Fin 3, (Fintype.card V : ℝ) * transCost f (Φ (rectVec χ))) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.mul_sum, ← havg (rectVec χ)]
  rw [hsumL, hsumR] at hsum
  have hsumB : ∑ χ : I → Fin 3, (Fintype.card V : ℝ) * transCost f (Φ (rectVec χ)) ≤
      (Fintype.card (I → Fin 3) : ℝ) * ((Fintype.card V : ℝ) * B) := by
    calc ∑ χ : I → Fin 3, (Fintype.card V : ℝ) * transCost f (Φ (rectVec χ))
        ≤ ∑ _χ : I → Fin 3, (Fintype.card V : ℝ) * B :=
          Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left (hB χ) hVpos.le
      _ = (Fintype.card (I → Fin 3) : ℝ) * ((Fintype.card V : ℝ) * B) := by simp
  have htot : (Fintype.card (I → Fin 3) : ℝ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * transCost f (Φ w))) ≤
      (Fintype.card (I → Fin 3) : ℝ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (9 * B))) := by
    nlinarith
  have h1 := le_of_mul_le_mul_left htot hCpos
  have h2 := le_of_mul_le_mul_left h1 hVpos
  exact le_of_mul_le_mul_left h2 hVpos

end RectSpectralGap

/- ## Section 4: Cube Geometry, Rigid Rotations, and Generic Orbit Embeddings -/

section CubeGeometry

/-- Strictly inner coordinate magnitudes `1 ≤ r < (n - 1) / 2`. -/
abbrev InnerMag (n : ℕ) := {r : Fin n // 0 < r.val ∧ 2 * r.val + 1 < n}

/-- Ordered pairs of distinct inner magnitudes. -/
abbrev GenPair (n : ℕ) := {p : InnerMag n × InnerMag n // p.1 ≠ p.2}

def coordMag {n : ℕ} (i : Fin n) : ℕ := min i.val i.rev.val

lemma coordMag_rev {n : ℕ} (i : Fin n) : coordMag i.rev = coordMag i := by
  simp [coordMag, min_comm]

lemma mem_fixedFrame_of_rev {n : ℕ} {i : Fin n} (hi : i ∈ fixedFrameLayers n) :
    i.rev ∈ fixedFrameLayers n := by
  simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
  have := i.isLt
  omega

lemma innerMag_mem_fixedFrame {n : ℕ} (r : InnerMag n) : r.1 ∈ fixedFrameLayers n := by
  simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and]
  have := r.2.2
  omega

lemma innerMag_rev_mem_fixedFrame {n : ℕ} (r : InnerMag n) : r.1.rev ∈ fixedFrameLayers n :=
  mem_fixedFrame_of_rev (innerMag_mem_fixedFrame r)

lemma zero_mem_fixedFrame {n : ℕ} (hn : 2 ≤ n) : (⟨0, by omega⟩ : Fin n) ∈ fixedFrameLayers n := by
  simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma last_mem_fixedFrame {n : ℕ} (hn : 2 ≤ n) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ fixedFrameLayers n := by
  simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma innerMag_coordMag {n : ℕ} (r : InnerMag n) : coordMag r.1 = r.1.val := by
  unfold coordMag
  have hlt := r.1.isLt
  have h2 := r.2.2
  simp only [Fin.val_rev]
  omega

lemma innerMag_rev_ne {n : ℕ} (r : InnerMag n) : r.1.rev ≠ r.1 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_rev] at hv
  have h2 := r.2.2
  omega

lemma innerMag_eq_of_coordMag {n : ℕ} {r s : InnerMag n} (h : coordMag r.1 = coordMag s.1) :
    r = s := by
  rw [innerMag_coordMag, innerMag_coordMag] at h
  exact Subtype.ext (Fin.ext h)

/-- Single rigid whole-cube rotation as a permutation of `Sticker n`. -/
def rotStepPerm {n : ℕ} (a : Axis) (k : Turn) : Equiv.Perm (Sticker n) where
  toFun := rotateSticker a k
  invFun := rotateSticker a k.rev
  left_inv s := by
    apply Subtype.ext
    have undo {m : ℕ} (p : Pos m) : rotate a k.rev (rotate a k p) = p := by
      fin_cases a <;> fin_cases k <;>
        simp [rotate, show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
          show (2 : Fin 3).rev = 0 from rfl]
    simp [rotateSticker, undo]
  right_inv s := by
    apply Subtype.ext
    have undo {m : ℕ} (p : Pos m) : rotate a k (rotate a k.rev p) = p := by
      fin_cases a <;> fin_cases k <;>
        simp [rotate, show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
          show (2 : Fin 3).rev = 0 from rfl]
    simp [rotateSticker, undo]

/-- Rigid cube rotation induced by a word of quarter-turns around axes in `w : List Axis`. -/
def rotWordPerm {n : ℕ} (w : List Axis) : Equiv.Perm (Sticker n) :=
  (w.map fun a => rotStepPerm a 0).prod

/-- The 24 canonical words generating the proper cube rotation group `O`. -/
def rotWord24 (idx : Fin 24) : List Axis :=
  match idx.val with
  | 0  => []
  | 1  => [0]
  | 2  => [1]
  | 3  => [0, 0]
  | 4  => [1, 0]
  | 5  => [0, 1]
  | 6  => [1, 1]
  | 7  => [0, 0, 0]
  | 8  => [1, 0, 0]
  | 9  => [0, 1, 0]
  | 10 => [1, 1, 0]
  | 11 => [0, 0, 1]
  | 12 => [0, 1, 1]
  | 13 => [1, 1, 1]
  | 14 => [1, 0, 0, 0]
  | 15 => [0, 1, 0, 0]
  | 16 => [1, 1, 0, 0]
  | 17 => [0, 0, 1, 0]
  | 18 => [1, 1, 1, 0]
  | 19 => [0, 0, 0, 1]
  | 20 => [0, 1, 1, 1]
  | 21 => [0, 1, 0, 0, 0]
  | 22 => [0, 0, 0, 1, 0]
  | _  => [0, 1, 1, 1, 0]

/-- Action of `rotate a₀ 0` on a slice axis: returns `(newAxis, flipSign)`. -/
def conjAxisStep (a₀ a : Axis) : Axis × Bool :=
  match a₀, a with
  | 0, 0 => (0, false)
  | 0, 1 => (2, false)
  | 0, 2 => (1, true)
  | 1, 0 => (2, true)
  | 1, 1 => (1, false)
  | 1, 2 => (0, false)
  | 2, 0 => (1, false)
  | 2, 1 => (0, true)
  | 2, 2 => (2, false)

lemma coord_rotate_conjStep {n : ℕ} (a₀ a : Axis) (p : Pos n) :
    let (a', fl) := conjAxisStep a₀ a
    coord a' (rotate a₀ 0 p) = if fl then (coord a p).rev else coord a p := by
  fin_cases a₀ <;> fin_cases a <;> rfl

lemma rotate_conj_step {n : ℕ} (a₀ a : Axis) (k : Turn) (p : Pos n) :
    let (a', fl) := conjAxisStep a₀ a
    rotate a₀ 0 (rotate a k (rotate a₀ 2 p)) = rotate a' (if fl then k.rev else k) p := by
  fin_cases a₀ <;> fin_cases a <;> fin_cases k <;>
    simp [conjAxisStep, rotate, show (0 : Fin 3).rev = 2 from rfl,
      show (1 : Fin 3).rev = 1 from rfl, show (2 : Fin 3).rev = 0 from rfl]

lemma rotStepPerm_conj_turnPerm {n : ℕ} (a₀ a : Axis) (i : Fin n) (k : Turn) :
    let (a', fl) := conjAxisStep a₀ a
    rotStepPerm a₀ 0 * turnPerm a i k * (rotStepPerm a₀ 0)⁻¹ =
      turnPerm a' (if fl then i.rev else i) (if fl then k.rev else k) := by
  dsimp only
  set a' := (conjAxisStep a₀ a).1
  set fl := (conjAxisStep a₀ a).2
  apply Equiv.ext
  intro s
  have hinv : ((rotStepPerm a₀ 0)⁻¹ : Equiv.Perm (Sticker n)) s = rotateSticker a₀ 2 s := rfl
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hinv, turnPerm_apply]
  change rotateSticker a₀ 0 (moveSticker a i k (rotateSticker a₀ 2 s)) =
    moveSticker a' (if fl then i.rev else i) (if fl then k.rev else k) s
  have hc : coord a (cubie (rotateSticker a₀ 2 s)) = i ↔
      coord a' (cubie s) = if fl then i.rev else i := by
    have hr := coord_rotate_conjStep a₀ a (cubie (rotateSticker a₀ 2 s))
    dsimp only at hr
    have hback : rotate a₀ 0 (cubie (rotateSticker a₀ 2 s)) = cubie s := by
      exact (rotate_comp_self a₀ (cubie s)).2.2
    rw [hback] at hr
    change coord a' (cubie s) = if fl then (coord a (cubie (rotateSticker a₀ 2 s))).rev
      else coord a (cubie (rotateSticker a₀ 2 s)) at hr
    rw [hr]
    cases fl
    · simp
    · simp [Fin.rev_eq_iff]
  by_cases h : coord a (cubie (rotateSticker a₀ 2 s)) = i
  · have h' := hc.mp h
    rw [moveSticker_of_eq a i k _ h, moveSticker_of_eq a' _ _ s h']
    apply Subtype.ext
    simp only [rotateSticker, Prod.mk.injEq]
    exact ⟨rotate_conj_step a₀ a k s.val.1, rotate_conj_step a₀ a k s.val.2⟩
  · have h' : coord a' (cubie s) ≠ if fl then i.rev else i := fun he => h (hc.mpr he)
    rw [moveSticker_of_ne a i k _ h, moveSticker_of_ne a' _ _ s h']
    exact (rotateSticker_comp_self a₀ s).2.2

/-- Conjugate a simultaneous same-axis step by `rotStepPerm a₀ 0`. -/
def conjSimStepOne {n : ℕ} (a₀ : Axis) (step : SimStep (fixedFrameLayers n)) :
    SimStep (fixedFrameLayers n) :=
  let (a', fl) := conjAxisStep a₀ step.1
  (a', fun j =>
    let j0 : ↥(fixedFrameLayers n) :=
      if fl then ⟨j.1.rev, mem_fixedFrame_of_rev j.2⟩ else j
    if fl then -(step.2 j0) else step.2 j0)

lemma rotStepPerm_conj_layerPow {n : ℕ} (a₀ a : Axis) (i : ↥(fixedFrameLayers n)) (z : ZMod 4) :
    let (a', fl) := conjAxisStep a₀ a
    let i' : ↥(fixedFrameLayers n) :=
      if fl then ⟨i.1.rev, mem_fixedFrame_of_rev i.2⟩ else i
    rotStepPerm a₀ 0 * (layerPow a i z).val * (rotStepPerm a₀ 0)⁻¹ =
      (layerPow a' i' (if fl then -z else z)).val := by
  dsimp only
  set a' := (conjAxisStep a₀ a).1
  set fl := (conjAxisStep a₀ a).2
  set i' : ↥(fixedFrameLayers n) := if fl then ⟨i.1.rev, mem_fixedFrame_of_rev i.2⟩ else i
  have hz4 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hz4 with rfl | rfl | rfl | rfl
  · simp [layerPow_zero]
  · have h1 : layerPow a i 1 = generator (a, i, 0) := by
      simpa [show (((0 : Turn).val + 1 : ℕ) : ZMod 4) = 1 by decide] using layerPow_turn a i 0
    rw [h1]
    have hconj := rotStepPerm_conj_turnPerm a₀ a i.1 0
    dsimp only at hconj
    change rotStepPerm a₀ 0 * turnPerm a i.1 0 * (rotStepPerm a₀ 0)⁻¹ = _
    rw [hconj]
    change turnPerm a' (if fl then i.1.rev else i.1) (if fl then (0 : Turn).rev else 0) = _
    cases hfl : fl
    · simp only [Bool.false_eq_true, ↓reduceIte, i', hfl]
      have h1' : layerPow a' i 1 = generator (a', i, 0) := by
        simpa [show (((0 : Turn).val + 1 : ℕ) : ZMod 4) = 1 by decide] using layerPow_turn a' i 0
      rw [h1']; rfl
    · simp only [↓reduceIte, i', hfl]
      have hneg1 : (-1 : ZMod 4) = (((2 : Turn).val + 1 : ℕ) : ZMod 4) := by decide
      rw [hneg1, layerPow_turn]
      rfl
  · have h2 : layerPow a i 2 = generator (a, i, 1) := by
      simpa [show (((1 : Turn).val + 1 : ℕ) : ZMod 4) = 2 by decide] using layerPow_turn a i 1
    rw [h2]
    have hconj := rotStepPerm_conj_turnPerm a₀ a i.1 1
    dsimp only at hconj
    change rotStepPerm a₀ 0 * turnPerm a i.1 1 * (rotStepPerm a₀ 0)⁻¹ = _
    rw [hconj]
    change turnPerm a' (if fl then i.1.rev else i.1) (if fl then (1 : Turn).rev else 1) = _
    cases hfl : fl
    · simp only [Bool.false_eq_true, ↓reduceIte, i', hfl]
      have h2' : layerPow a' i 2 = generator (a', i, 1) := by
        simpa [show (((1 : Turn).val + 1 : ℕ) : ZMod 4) = 2 by decide] using layerPow_turn a' i 1
      rw [h2']; rfl
    · simp only [↓reduceIte, i', hfl]
      have hneg2 : (-2 : ZMod 4) = (((1 : Turn).val + 1 : ℕ) : ZMod 4) := by decide
      rw [hneg2, layerPow_turn]
      rfl
  · have h3 : layerPow a i 3 = generator (a, i, 2) := by
      simpa [show (((2 : Turn).val + 1 : ℕ) : ZMod 4) = 3 by decide] using layerPow_turn a i 2
    rw [h3]
    have hconj := rotStepPerm_conj_turnPerm a₀ a i.1 2
    dsimp only at hconj
    change rotStepPerm a₀ 0 * turnPerm a i.1 2 * (rotStepPerm a₀ 0)⁻¹ = _
    rw [hconj]
    change turnPerm a' (if fl then i.1.rev else i.1) (if fl then (2 : Turn).rev else 2) = _
    cases hfl : fl
    · simp only [Bool.false_eq_true, ↓reduceIte, i', hfl]
      have h3' : layerPow a' i 3 = generator (a', i, 2) := by
        simpa [show (((2 : Turn).val + 1 : ℕ) : ZMod 4) = 3 by decide] using layerPow_turn a' i 2
      rw [h3']; rfl
    · simp only [↓reduceIte, i', hfl]
      have hneg3 : (-3 : ZMod 4) = (((0 : Turn).val + 1 : ℕ) : ZMod 4) := by decide
      rw [hneg3, layerPow_turn]
      rfl

lemma rotStepPerm_conj_simTurn {n : ℕ} (a₀ : Axis) (step : SimStep (fixedFrameLayers n)) :
    rotStepPerm a₀ 0 * (simTurn step.1 step.2).val * (rotStepPerm a₀ 0)⁻¹ =
      (simTurn (conjSimStepOne a₀ step).1 (conjSimStepOne a₀ step).2).val := by
  rcases step with ⟨a, k⟩
  set a' := (conjAxisStep a₀ a).1
  set fl := (conjAxisStep a₀ a).2
  apply Equiv.ext
  intro s
  have hinv : ((rotStepPerm a₀ 0)⁻¹ : Equiv.Perm (Sticker n)) s = rotateSticker a₀ 2 s := rfl
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hinv]
  rw [simTurn_apply_sticker, simTurn_apply_sticker]
  change rotateSticker a₀ 0 (if h : coord a (cubie (rotateSticker a₀ 2 s)) ∈ fixedFrameLayers n then
      (layerPow a ⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩
        (k ⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩)).val (rotateSticker a₀ 2 s)
    else rotateSticker a₀ 2 s) =
    if h' : coord a' (cubie s) ∈ fixedFrameLayers n then
      (layerPow a' ⟨coord a' (cubie s), h'⟩
        ((conjSimStepOne a₀ (a, k)).2 ⟨coord a' (cubie s), h'⟩)).val s
    else s
  have hrel : coord a' (cubie s) =
      if fl then (coord a (cubie (rotateSticker a₀ 2 s))).rev
      else coord a (cubie (rotateSticker a₀ 2 s)) := by
    have hr := coord_rotate_conjStep a₀ a (cubie (rotateSticker a₀ 2 s))
    dsimp only at hr
    have hback : rotate a₀ 0 (cubie (rotateSticker a₀ 2 s)) = cubie s :=
      (rotate_comp_self a₀ (cubie s)).2.2
    rw [hback] at hr
    exact hr
  have hmem_iff : coord a (cubie (rotateSticker a₀ 2 s)) ∈ fixedFrameLayers n ↔
      coord a' (cubie s) ∈ fixedFrameLayers n := by
    rw [hrel]
    cases fl
    · simp
    · simp only [↓reduceIte]
      exact ⟨mem_fixedFrame_of_rev, fun h => by simpa using mem_fixedFrame_of_rev h⟩
  by_cases h : coord a (cubie (rotateSticker a₀ 2 s)) ∈ fixedFrameLayers n
  · have h' : coord a' (cubie s) ∈ fixedFrameLayers n := hmem_iff.mp h
    rw [dif_pos h, dif_pos h']
    have hcl := rotStepPerm_conj_layerPow a₀ a ⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩
      (k ⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩)
    dsimp only at hcl
    have hpt := congrArg (fun p : Equiv.Perm (Sticker n) => p s) hcl
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hinv] at hpt
    change rotateSticker a₀ 0 ((layerPow a ⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩
      (k ⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩)).val (rotateSticker a₀ 2 s)) = _ at hpt
    rw [hpt]
    dsimp [conjSimStepOne]
    cases hfl : fl
    · have hc_eq : coord a' (cubie s) = coord a (cubie (rotateSticker a₀ 2 s)) := by
        simpa [hfl] using hrel
      have hsub : (⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩ : ↥(fixedFrameLayers n)) =
          ⟨coord a' (cubie s), h'⟩ := Subtype.ext hc_eq.symm
      simp [a', fl, hfl, hsub]
    · have hc_eq : coord a' (cubie s) = (coord a (cubie (rotateSticker a₀ 2 s))).rev := by
        simpa [hfl] using hrel
      have hsub : (⟨(coord a (cubie (rotateSticker a₀ 2 s))).rev, mem_fixedFrame_of_rev h⟩ :
          ↥(fixedFrameLayers n)) = ⟨coord a' (cubie s), h'⟩ := Subtype.ext hc_eq.symm
      have hsub2 : (⟨(coord a' (cubie s)).rev, mem_fixedFrame_of_rev h'⟩ :
          ↥(fixedFrameLayers n)) = ⟨coord a (cubie (rotateSticker a₀ 2 s)), h⟩ := by
        apply Subtype.ext; simp [hc_eq]
      simp [a', fl, hfl, hsub, hsub2]
  · have h' : coord a' (cubie s) ∉ fixedFrameLayers n := fun hm => h (hmem_iff.mpr hm)
    rw [dif_neg h, dif_neg h']
    exact (rotateSticker_comp_self a₀ s).2.2

/-- Conjugate a `SimWord` by a rotation word `w : List Axis`. -/
def conjSimWord {n : ℕ} (w : List Axis) (sw : SimWord (fixedFrameLayers n)) :
    SimWord (fixedFrameLayers n) :=
  w.foldr (fun a₀ acc => acc.map (conjSimStepOne a₀)) sw

lemma conjSimWord_length {n : ℕ} (w : List Axis) (sw : SimWord (fixedFrameLayers n)) :
    (conjSimWord w sw).length = sw.length := by
  unfold conjSimWord
  induction w with
  | nil => rfl
  | cons a₀ t ih => simp [List.length_map, ih]

lemma rotWordPerm_conj_evalSimWord {n : ℕ} (w : List Axis) (sw : SimWord (fixedFrameLayers n)) :
    rotWordPerm w * (evalSimWord sw).val * (rotWordPerm w)⁻¹ =
      (evalSimWord (conjSimWord w sw)).val := by
  induction w with
  | nil => simp [rotWordPerm, conjSimWord]
  | cons a₀ t ih =>
    have hstep : ∀ sw' : SimWord (fixedFrameLayers n),
        rotStepPerm a₀ 0 * (evalSimWord sw').val * (rotStepPerm a₀ 0)⁻¹ =
          (evalSimWord (sw'.map (conjSimStepOne a₀))).val := by
      intro sw'
      induction sw' with
      | nil => simp [evalSimWord]
      | cons st rest ihs =>
        have hcons1 : evalSimWord (st :: rest) = simTurn st.1 st.2 * evalSimWord rest := rfl
        have hcons2 : evalSimWord ((st :: rest).map (conjSimStepOne a₀)) =
            simTurn (conjSimStepOne a₀ st).1 (conjSimStepOne a₀ st).2 *
              evalSimWord (rest.map (conjSimStepOne a₀)) := rfl
        rw [hcons1, hcons2, Subgroup.coe_mul, Subgroup.coe_mul]
        calc rotStepPerm a₀ 0 * ((simTurn st.1 st.2).val * (evalSimWord rest).val) *
              (rotStepPerm a₀ 0)⁻¹
            = (rotStepPerm a₀ 0 * (simTurn st.1 st.2).val * (rotStepPerm a₀ 0)⁻¹) *
              (rotStepPerm a₀ 0 * (evalSimWord rest).val * (rotStepPerm a₀ 0)⁻¹) := by
              group
          _ = (simTurn (conjSimStepOne a₀ st).1 (conjSimStepOne a₀ st).2).val *
              (evalSimWord (rest.map (conjSimStepOne a₀))).val := by
              rw [rotStepPerm_conj_simTurn a₀ st, ihs]
    have hrot : rotWordPerm (n := n) (a₀ :: t) = rotStepPerm (n := n) a₀ 0 * rotWordPerm (n := n) t := by
      simp [rotWordPerm]
    rw [hrot]
    calc (rotStepPerm a₀ 0 * rotWordPerm t) * (evalSimWord sw).val *
          (rotStepPerm a₀ 0 * rotWordPerm t)⁻¹
        = rotStepPerm a₀ 0 * (rotWordPerm t * (evalSimWord sw).val * (rotWordPerm t)⁻¹) *
          (rotStepPerm a₀ 0)⁻¹ := by group
      _ = rotStepPerm a₀ 0 * (evalSimWord (conjSimWord t sw)).val * (rotStepPerm a₀ 0)⁻¹ := by
          rw [ih]
      _ = (evalSimWord (conjSimWord (a₀ :: t) sw)).val := hstep (conjSimWord t sw)

/- ### `Fin 6` Embedding for Generic Center Orbits `(r, s)` -/

/-- `Fin.rev`-preserving embedding `Fin 6 → Fin n` sending
`(0, 1, 2, 3, 4, 5) ↦ (0, r, s, s.rev, r.rev, n-1)`. -/
def emb6Fin {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) : Fin 6 → Fin n
  | 0 => ⟨0, by omega⟩
  | 1 => r.1
  | 2 => s.1
  | 3 => s.1.rev
  | 4 => r.1.rev
  | 5 => ⟨n - 1, by omega⟩

lemma emb6Fin_rev {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (j : Fin 6) :
    emb6Fin hn r s j.rev = (emb6Fin hn r s j).rev := by
  fin_cases j
  · apply Fin.ext; simp [emb6Fin, Fin.val_rev]
  · simp [emb6Fin, show (1 : Fin 6).rev = 4 from rfl]
  · simp [emb6Fin, show (2 : Fin 6).rev = 3 from rfl]
  · simp [emb6Fin, show (3 : Fin 6).rev = 2 from rfl]
  · simp [emb6Fin, show (4 : Fin 6).rev = 1 from rfl]
  · apply Fin.ext; simp [emb6Fin, Fin.val_rev]; omega

lemma emb6Fin_injective {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s) :
    Function.Injective (emb6Fin hn r s) := by
  have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
  have hs1 := s.2.1; have hs2 := s.2.2; have hslt := s.1.isLt
  have hrs_val : r.1.val ≠ s.1.val := fun h => hrs (Subtype.ext (Fin.ext h))
  intro i j hij
  have hv := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> simp [emb6Fin, Fin.val_rev] at hv <;> first | rfl | omega

def emb6Pos {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (p : Pos 6) : Pos n :=
  (emb6Fin hn r s p.1, emb6Fin hn r s p.2.1, emb6Fin hn r s p.2.2)

lemma emb6Pos_rotate {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (a : Axis) (k : Turn) (p : Pos 6) :
    emb6Pos hn r s (rotate a k p) = rotate a k (emb6Pos hn r s p) := by
  fin_cases a <;> fin_cases k <;> simp [emb6Pos, rotate, emb6Fin_rev]

lemma emb6Fin_fits {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (j : Fin 6) (d : Fin 3) :
    Fits (emb6Fin hn r s j) d ↔ Fits j d := by
  have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
  have hs1 := s.2.1; have hs2 := s.2.2; have hslt := s.1.isLt
  fin_cases j <;> fin_cases d <;> simp [Fits, emb6Fin, Fin.val_rev] <;> omega

def emb6Sticker {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (st : Sticker 6) : Sticker n :=
  ⟨(emb6Pos hn r s st.1.1, st.1.2), by
    rcases st.2 with ⟨hnor, hx, hy, hz⟩
    exact ⟨hnor, (emb6Fin_fits hn r s _ _).2 hx, (emb6Fin_fits hn r s _ _).2 hy,
      (emb6Fin_fits hn r s _ _).2 hz⟩⟩

lemma emb6Sticker_injective {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s) :
    Function.Injective (emb6Sticker hn r s) := by
  have hinj := emb6Fin_injective hn hrs
  intro u v h
  have h1 := congrArg (fun x : Sticker n => x.1.1.1) h
  have h2 := congrArg (fun x : Sticker n => x.1.1.2.1) h
  have h3 := congrArg (fun x : Sticker n => x.1.1.2.2) h
  have h4 := congrArg (fun x : Sticker n => x.1.2) h
  apply Subtype.ext
  apply Prod.ext
  · exact Prod.ext (hinj h1) (Prod.ext (hinj h2) (hinj h3))
  · exact h4

lemma emb6Sticker_rotate {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (a : Axis) (k : Turn)
    (st : Sticker 6) :
    emb6Sticker hn r s (rotateSticker a k st) = rotateSticker a k (emb6Sticker hn r s st) := by
  apply Subtype.ext
  simp [emb6Sticker, rotateSticker, emb6Pos_rotate]

lemma emb6Sticker_rotWordPerm {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (w : List Axis)
    (st : Sticker 6) :
    emb6Sticker hn r s (rotWordPerm w st) = rotWordPerm w (emb6Sticker hn r s st) := by
  induction w generalizing st with
  | nil => simp [rotWordPerm]
  | cons a t ih =>
    have h1 : ∀ {m : ℕ} (u : Sticker m), rotWordPerm (a :: t) u = rotateSticker a 0 (rotWordPerm t u) :=
      fun _ => rfl
    rw [h1, h1, emb6Sticker_rotate, ih]

lemma emb6Sticker_coord {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (a : Axis) (st : Sticker 6) :
    coord a (cubie (emb6Sticker hn r s st)) = emb6Fin hn r s (coord a (cubie st)) := by
  fin_cases a <;> rfl

lemma emb6Sticker_move_mem {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s)
    (a : Axis) (j : Fin 6) (k : Turn) (st : Sticker 6) :
    moveSticker a (emb6Fin hn r s j) k (emb6Sticker hn r s st) =
      emb6Sticker hn r s (moveSticker a j k st) := by
  by_cases h : coord a (cubie st) = j
  · have h' : coord a (cubie (emb6Sticker hn r s st)) = emb6Fin hn r s j := by
      rw [emb6Sticker_coord, h]
    rw [moveSticker_of_eq a _ k _ h', moveSticker_of_eq a j k st h, emb6Sticker_rotate]
  · have h' : coord a (cubie (emb6Sticker hn r s st)) ≠ emb6Fin hn r s j := by
      rw [emb6Sticker_coord]; exact fun he => h (emb6Fin_injective hn hrs he)
    rw [moveSticker_of_ne a _ k _ h', moveSticker_of_ne a j k st h]

lemma emb6Sticker_move_notMem {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n)
    (a : Axis) (i : Fin n) (hi : ∀ j : Fin 6, emb6Fin hn r s j ≠ i)
    (k : Turn) (st : Sticker 6) :
    moveSticker a i k (emb6Sticker hn r s st) = emb6Sticker hn r s st := by
  apply moveSticker_of_ne
  rw [emb6Sticker_coord]
  exact hi (coord a (cubie st))

/-- Reference generic center sticker on the `6 × 6 × 6` model cube. -/
def base6 : Sticker 6 :=
  ⟨((1, 2, 5), (1, 1, 2)), by decide⟩

/-- The 24 stickers of the canonical chiral generic orbit on `Sticker 6`. -/
def orbit6 (idx : Fin 24) : Sticker 6 :=
  rotWordPerm (rotWord24 idx) base6

lemma orbit6_injective : Function.Injective orbit6 := by
  decide

/-- The 24 stickers of `O_{r, s}` inside `Sticker n`. -/
def orbitRS {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (idx : Fin 24) : Sticker n :=
  emb6Sticker hn r s (orbit6 idx)

lemma orbitRS_injective {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s) :
    Function.Injective (orbitRS hn r s) :=
  (emb6Sticker_injective hn hrs).comp orbit6_injective

lemma rotAct24_nonempty (a : Axis) (k : Turn) (idx : Fin 24) :
    (Finset.univ.filter fun j : Fin 24 => orbit6 j = rotateSticker a k (orbit6 idx)).Nonempty := by
  have hex : ∀ (a : Axis) (k : Turn) (idx : Fin 24),
      ∃ j : Fin 24, orbit6 j = rotateSticker a k (orbit6 idx) := by decide
  obtain ⟨j, hj⟩ := hex a k idx
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Action of `rotateSticker a k` on `Fin 24` via `orbit6` (verified by `decide`). -/
def rotAct24_aux (a : Axis) (k : Turn) (idx : Fin 24) : Fin 24 :=
  (Finset.univ.filter fun j : Fin 24 => orbit6 j = rotateSticker a k (orbit6 idx)).min'
    (rotAct24_nonempty a k idx)

lemma orbit6_rotate (a : Axis) (k : Turn) (idx : Fin 24) :
    rotateSticker a k (orbit6 idx) = orbit6 (rotAct24_aux a k idx) := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun j : Fin 24 =>
    orbit6 j = rotateSticker a k (orbit6 idx)) (rotAct24_nonempty a k idx)
  exact (Finset.mem_filter.mp hmem).2.symm

lemma orbit6_rotWordPerm (w : List Axis) (idx : Fin 24) :
    ∃ j : Fin 24, rotWordPerm w (orbit6 idx) = orbit6 j := by
  induction w generalizing idx with
  | nil => exact ⟨idx, by simp [rotWordPerm]⟩
  | cons a t ih =>
    obtain ⟨j₁, hj₁⟩ := ih idx
    refine ⟨rotAct24_aux a 0 j₁, ?_⟩
    change rotateSticker a 0 (rotWordPerm t (orbit6 idx)) = orbit6 (rotAct24_aux a 0 j₁)
    rw [hj₁, orbit6_rotate]

lemma orbitRS_closed_turnPerm {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n}
    (a : Axis) (i : Fin n) (k : Turn) (idx : Fin 24) :
    ∃ j : Fin 24, turnPerm a i k (orbitRS hn r s idx) = orbitRS hn r s j := by
  by_cases h : coord a (cubie (orbitRS hn r s idx)) = i
  · refine ⟨rotAct24_aux a k idx, ?_⟩
    rw [turnPerm_apply, moveSticker_of_eq a i k _ h]
    unfold orbitRS
    rw [← emb6Sticker_rotate, orbit6_rotate]
  · exact ⟨idx, by rw [turnPerm_apply, moveSticker_of_ne a i k _ h]⟩

lemma orbitRS_closed_cubeGroup {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s)
    (g : cubeGroup (fixedFrameLayers n)) (idx : Fin 24) :
    ∃ j : Fin 24, g.val (orbitRS hn r s idx) = orbitRS hn r s j := by
  rcases g with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction generalizing idx with
  | mem x hx =>
    rcases hx with ⟨⟨a, i, k⟩, rfl⟩
    exact orbitRS_closed_turnPerm hn a i.1 k idx
  | one => exact ⟨idx, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨j₁, hj₁⟩ := ihy idx
    obtain ⟨j₂, hj₂⟩ := ihx j₁
    exact ⟨j₂, by simp only [Equiv.Perm.coe_mul, Function.comp_apply, hj₁, hj₂]⟩
  | inv x _ ihx =>
    have hsurj : Function.Surjective (fun i : Fin 24 => (ihx i).choose) := by
      apply Finite.injective_iff_surjective.mp
      intro i₁ i₂ h
      have h1 := (ihx i₁).choose_spec
      have h2 := (ihx i₂).choose_spec
      change (ihx i₁).choose = (ihx i₂).choose at h
      rw [h] at h1
      exact orbitRS_injective hn hrs (x.injective (h1.trans h2.symm))
    obtain ⟨j, hj⟩ := hsurj idx
    refine ⟨j, ?_⟩
    have hj' := (ihx j).choose_spec
    change (ihx j).choose = idx at hj
    rw [hj] at hj'
    exact (Equiv.symm_apply_eq x).mpr hj'.symm

/-- Induced permutation of `Fin 24` by `g ∈ cubeGroup` acting on `O_{r, s}`. -/
noncomputable def restrictOrbitRS {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s)
    (g : cubeGroup (fixedFrameLayers n)) : Equiv.Perm (Fin 24) :=
  Equiv.ofBijective (fun idx => (orbitRS_closed_cubeGroup hn hrs g idx).choose) (by
    have hinj : Function.Injective (fun idx => (orbitRS_closed_cubeGroup hn hrs g idx).choose) := by
      intro i₁ i₂ h
      have h1 := (orbitRS_closed_cubeGroup hn hrs g i₁).choose_spec
      have h2 := (orbitRS_closed_cubeGroup hn hrs g i₂).choose_spec
      change (orbitRS_closed_cubeGroup hn hrs g i₁).choose =
        (orbitRS_closed_cubeGroup hn hrs g i₂).choose at h
      rw [h] at h1
      exact orbitRS_injective hn hrs (g.val.injective (h1.trans h2.symm))
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

lemma restrictOrbitRS_spec {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s)
    (g : cubeGroup (fixedFrameLayers n)) (idx : Fin 24) :
    g.val (orbitRS hn r s idx) = orbitRS hn r s (restrictOrbitRS hn hrs g idx) :=
  (orbitRS_closed_cubeGroup hn hrs g idx).choose_spec

lemma restrictOrbitRS_one {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s) :
    restrictOrbitRS hn hrs 1 = 1 := by
  apply Equiv.ext; intro idx
  apply orbitRS_injective hn hrs
  rw [← restrictOrbitRS_spec]; rfl

lemma restrictOrbitRS_mul {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s)
    (g₁ g₂ : cubeGroup (fixedFrameLayers n)) :
    restrictOrbitRS hn hrs (g₁ * g₂) = restrictOrbitRS hn hrs g₁ * restrictOrbitRS hn hrs g₂ := by
  apply Equiv.ext; intro idx
  apply orbitRS_injective hn hrs
  rw [← restrictOrbitRS_spec]
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [restrictOrbitRS_spec, restrictOrbitRS_spec]

/-- Homomorphism `cubeGroup →* Equiv.Perm (Fin 24)` given by restriction to `O_{r, s}`. -/
noncomputable def restrictOrbitRSHom {n : ℕ} (hn : 6 ≤ n) {r s : InnerMag n} (hrs : r ≠ s) :
    cubeGroup (fixedFrameLayers n) →* Equiv.Perm (Fin 24) where
  toFun := restrictOrbitRS hn hrs
  map_one' := restrictOrbitRS_one hn hrs
  map_mul' := restrictOrbitRS_mul hn hrs

/-- The 3 coordinate magnitudes of any `orbit6 idx` are `{0, 1, 2}` (verified by `decide`). -/
lemma orbit6_mags : ∀ idx : Fin 24,
    ({coordMag (orbit6 idx).1.1.1, coordMag (orbit6 idx).1.1.2.1,
      coordMag (orbit6 idx).1.1.2.2} : Finset ℕ) = {0, 1, 2} := by
  decide

lemma emb6Fin_coordMag {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (j : Fin 6) :
    coordMag (emb6Fin hn r s j) =
      if coordMag j = 0 then 0 else if coordMag j = 1 then r.1.val else s.1.val := by
  have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
  have hs1 := s.2.1; have hs2 := s.2.2; have hslt := s.1.isLt
  fin_cases j <;> simp [emb6Fin, coordMag, Fin.val_rev] <;> omega

lemma orbitRS_mags {n : ℕ} (hn : 6 ≤ n) (r s : InnerMag n) (idx : Fin 24) :
    ({coordMag (orbitRS hn r s idx).1.1.1, coordMag (orbitRS hn r s idx).1.1.2.1,
      coordMag (orbitRS hn r s idx).1.1.2.2} : Finset ℕ) = {0, r.1.val, s.1.val} := by
  have hm := orbit6_mags idx
  let f : ℕ → ℕ := fun m => if m = 0 then 0 else if m = 1 then r.1.val else s.1.val
  have himg : ({coordMag (orbit6 idx).1.1.1, coordMag (orbit6 idx).1.1.2.1,
      coordMag (orbit6 idx).1.1.2.2} : Finset ℕ).image f = ({0, 1, 2} : Finset ℕ).image f :=
    congrArg (Finset.image f) hm
  simp only [Finset.image_insert, Finset.image_singleton, f, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at himg
  have h1 : coordMag (orbitRS hn r s idx).1.1.1 = f (coordMag (orbit6 idx).1.1.1) :=
    emb6Fin_coordMag hn r s _
  have h2 : coordMag (orbitRS hn r s idx).1.1.2.1 = f (coordMag (orbit6 idx).1.1.2.1) :=
    emb6Fin_coordMag hn r s _
  have h3 : coordMag (orbitRS hn r s idx).1.1.2.2 = f (coordMag (orbit6 idx).1.1.2.2) :=
    emb6Fin_coordMag hn r s _
  rw [h1, h2, h3]
  exact himg

/-- Swapping magnitudes `1` and `2` in `Fin 6` never maps `orbit6` into `orbit6` (chiral disjointness!). -/
def swap12Fin6 : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3
  | 5 => 5

lemma orbit6_chiral_disjoint :
    ∀ i j : Fin 24,
      (swap12Fin6 (orbit6 j).1.1.1, swap12Fin6 (orbit6 j).1.1.2.1, swap12Fin6 (orbit6 j).1.1.2.2) ≠
        (orbit6 i).1.1 ∨ (orbit6 j).1.2 ≠ (orbit6 i).1.2 := by
  decide

lemma orbitRS_disjoint {n : ℕ} (hn : 6 ≤ n) {r₁ s₁ r₂ s₂ : InnerMag n}
    (h1 : r₁ ≠ s₁) (_h2 : r₂ ≠ s₂) (hne : (r₁, s₁) ≠ (r₂, s₂))
    (i j : Fin 24) : orbitRS hn r₁ s₁ i ≠ orbitRS hn r₂ s₂ j := by
  intro heq
  have hm1 := orbitRS_mags hn r₁ s₁ i
  have hm2 := orbitRS_mags hn r₂ s₂ j
  rw [heq] at hm1
  have hset : ({0, r₁.1.val, s₁.1.val} : Finset ℕ) = {0, r₂.1.val, s₂.1.val} := hm1.symm.trans hm2
  have hr1_in : r₁.1.val ∈ ({0, r₂.1.val, s₂.1.val} : Finset ℕ) := by rw [← hset]; simp
  have hs1_in : s₁.1.val ∈ ({0, r₂.1.val, s₂.1.val} : Finset ℕ) := by rw [← hset]; simp
  have hr1_ne0 : r₁.1.val ≠ 0 := Nat.ne_of_gt r₁.2.1
  have hs1_ne0 : s₁.1.val ≠ 0 := Nat.ne_of_gt s₁.2.1
  simp only [Finset.mem_insert, Finset.mem_singleton, hr1_ne0, hs1_ne0, false_or] at hr1_in hs1_in
  have hr1s1 : r₁.1.val ≠ s₁.1.val := fun h => h1 (Subtype.ext (Fin.ext h))
  rcases hr1_in with hrr | hrs
  · rcases hs1_in with hsr | hss
    · exact hr1s1 (hrr.trans hsr.symm)
    · exact hne (Prod.ext (Subtype.ext (Fin.ext hrr)) (Subtype.ext (Fin.ext hss)))
  · rcases hs1_in with hsr | hss
    · have hr2_eq : r₂ = s₁ := Subtype.ext (Fin.ext hsr.symm)
      have hs2_eq : s₂ = r₁ := Subtype.ext (Fin.ext hrs.symm)
      rw [hr2_eq, hs2_eq] at heq
      have hswap : ∀ k : Fin 6, emb6Fin hn s₁ r₁ k = emb6Fin hn r₁ s₁ (swap12Fin6 k) := by
        intro k; fin_cases k <;> rfl
      have hpos : emb6Pos hn r₁ s₁ (orbit6 i).1.1 =
          emb6Pos hn r₁ s₁ (swap12Fin6 (orbit6 j).1.1.1, swap12Fin6 (orbit6 j).1.1.2.1,
            swap12Fin6 (orbit6 j).1.1.2.2) := by
        have hp := congrArg (fun st : Sticker n => st.1.1) heq
        simpa [orbitRS, emb6Sticker, emb6Pos, hswap] using hp
      have hnor : (orbit6 i).1.2 = (orbit6 j).1.2 := congrArg (fun st : Sticker n => st.1.2) heq
      have hinj := emb6Fin_injective hn h1
      have h1' := hinj (congrArg Prod.fst hpos)
      have h2' := hinj (congrArg (fun p : Pos n => p.2.1) hpos)
      have h3' := hinj (congrArg (fun p : Pos n => p.2.2) hpos)
      rcases orbit6_chiral_disjoint i j with hneq | hneq
      · exact hneq (Prod.ext h1'.symm (Prod.ext h2'.symm h3'.symm))
      · exact hneq hnor.symm
    · exact hr1s1 (hrs.trans hss.symm)

end CubeGeometry

/- ## Section 5: Isolated 3-Cycle Commutator, `Alt(24)` Generation, and Uniform `K`-Bound -/

section CommutatorAndK

/-- Explicit 3-cycle `(a, b, c)` on `Fin 24`. -/
def cyc3 (a b c : Fin 24) : Equiv.Perm (Fin 24) :=
  Equiv.swap a b * Equiv.swap b c

lemma cyc3_apply_of_ne {a b c x : Fin 24} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cyc3 a b c a = b ∧ cyc3 a b c b = c ∧ cyc3 a b c c = a ∧
    (x ≠ a → x ≠ b → x ≠ c → cyc3 a b c x = x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cyc3, Equiv.swap_apply_of_ne_of_ne hab hac]
  · simp [cyc3, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · simp [cyc3]
  · intro ha hb hc
    simp [cyc3, Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- The base 3-cycle `(0, 7, 21)` on `Fin 24`. -/
def c0Perm : Equiv.Perm (Fin 24) := cyc3 0 7 21

/-- Fast lookup tables for `rotateSticker 0 0`, `rotateSticker 0 2`, `rotateSticker 1 0`,
and `rotateSticker 1 2` acting on `Fin 24` via `orbit6`. -/
def rot0_0_24 (idx : Fin 24) : Fin 24 :=
  (#[1, 3, 5, 7, 9, 11, 12, 0, 15, 17, 6, 19, 16, 20, 21, 13, 10, 22, 23, 2, 8, 18, 4, 14] :
    Array (Fin 24))[idx.val]'(by have := idx.isLt; exact this)

def rot0_2_24 (idx : Fin 24) : Fin 24 :=
  (#[7, 0, 19, 1, 22, 2, 10, 3, 20, 4, 16, 5, 6, 15, 23, 8, 12, 9, 21, 11, 13, 14, 17, 18] :
    Array (Fin 24))[idx.val]'(by have := idx.isLt; exact this)

def rot1_0_24 (idx : Fin 24) : Fin 24 :=
  (#[2, 4, 6, 8, 10, 9, 13, 14, 16, 15, 18, 3, 17, 0, 12, 21, 11, 7, 1, 23, 22, 5, 19, 20] :
    Array (Fin 24))[idx.val]'(by have := idx.isLt; exact this)

def rot1_2_24 (idx : Fin 24) : Fin 24 :=
  (#[13, 18, 0, 11, 1, 21, 2, 17, 3, 5, 4, 16, 14, 6, 7, 9, 8, 12, 10, 22, 23, 15, 20, 19] :
    Array (Fin 24))[idx.val]'(by have := idx.isLt; exact this)

def rotAxis0_24 (a : Axis) (idx : Fin 24) : Fin 24 :=
  match a.val with
  | 0 => rot0_0_24 idx
  | 1 => rot1_0_24 idx
  | _ => idx

def rotAxis2_24 (a : Axis) (idx : Fin 24) : Fin 24 :=
  match a.val with
  | 0 => rot0_2_24 idx
  | 1 => rot1_2_24 idx
  | _ => idx

lemma orbit6_rot0_0 : ∀ idx : Fin 24, rotateSticker 0 0 (orbit6 idx) = orbit6 (rot0_0_24 idx) := by
  decide

lemma orbit6_rot0_2 : ∀ idx : Fin 24, rotateSticker 0 2 (orbit6 idx) = orbit6 (rot0_2_24 idx) := by
  decide

lemma orbit6_rot1_0 : ∀ idx : Fin 24, rotateSticker 1 0 (orbit6 idx) = orbit6 (rot1_0_24 idx) := by
  decide

lemma orbit6_rot1_2 : ∀ idx : Fin 24, rotateSticker 1 2 (orbit6 idx) = orbit6 (rot1_2_24 idx) := by
  decide

lemma rotWord24_axes : ∀ ρ : Fin 24, ∀ a ∈ rotWord24 ρ, a = 0 ∨ a = 1 := by
  decide

/-- Action of `rotWord24 ρ` and its inverse on `Fin 24` via `orbit6` (fast lookup-based). -/
def rotAct24Word (w : List Axis) (idx : Fin 24) : Fin 24 :=
  w.foldr (fun a acc => rotAxis0_24 a acc) idx

def rotAct24WordInv (w : List Axis) (idx : Fin 24) : Fin 24 :=
  w.foldl (fun acc a => rotAxis2_24 a acc) idx

lemma orbit6_rotAct24Word (w : List Axis) (hw : ∀ a ∈ w, a = 0 ∨ a = 1) (idx : Fin 24) :
    rotWordPerm w (orbit6 idx) = orbit6 (rotAct24Word w idx) := by
  induction w generalizing idx with
  | nil => simp [rotWordPerm, rotAct24Word]
  | cons a t ih =>
    have ha : a = 0 ∨ a = 1 := hw a (by simp)
    have ht : ∀ b ∈ t, b = 0 ∨ b = 1 := fun b hb => hw b (by simp [hb])
    change rotateSticker a 0 (rotWordPerm t (orbit6 idx)) =
      orbit6 (rotAxis0_24 a (rotAct24Word t idx))
    rw [ih ht idx]
    rcases ha with rfl | rfl
    · exact orbit6_rot0_0 _
    · exact orbit6_rot1_0 _

lemma orbit6_rotAct24WordInv (w : List Axis) (hw : ∀ a ∈ w, a = 0 ∨ a = 1) (idx : Fin 24) :
    (rotWordPerm w)⁻¹ (orbit6 idx) = orbit6 (rotAct24WordInv w idx) := by
  induction w generalizing idx with
  | nil => simp [rotWordPerm, rotAct24WordInv]
  | cons a t ih =>
    have ha : a = 0 ∨ a = 1 := hw a (by simp)
    have ht : ∀ b ∈ t, b = 0 ∨ b = 1 := fun b hb => hw b (by simp [hb])
    have hcons : (rotWordPerm (n := 6) (a :: t))⁻¹ =
        (rotWordPerm (n := 6) t)⁻¹ * (rotStepPerm (n := 6) a 0)⁻¹ := by
      change (rotStepPerm (n := 6) a 0 * rotWordPerm (n := 6) t)⁻¹ = _
      exact mul_inv_rev _ _
    rw [hcons, Equiv.Perm.coe_mul, Function.comp_apply]
    change (rotWordPerm (n := 6) t)⁻¹ (rotateSticker a 2 (orbit6 idx)) =
      orbit6 (rotAct24WordInv t (rotAxis2_24 a idx))
    rcases ha with rfl | rfl
    · rw [orbit6_rot0_2, ih ht]; rfl
    · rw [orbit6_rot1_2, ih ht]; rfl

def rotAct24Perm (ρ : Fin 24) : Equiv.Perm (Fin 24) where
  toFun := rotAct24Word (rotWord24 ρ)
  invFun := rotAct24WordInv (rotWord24 ρ)
  left_inv idx := by
    apply orbit6_injective
    rw [← orbit6_rotAct24WordInv _ (rotWord24_axes ρ), ← orbit6_rotAct24Word _ (rotWord24_axes ρ)]
    exact Equiv.symm_apply_apply (rotWordPerm (n := 6) (rotWord24 ρ)) (orbit6 idx)
  right_inv idx := by
    apply orbit6_injective
    rw [← orbit6_rotAct24Word _ (rotWord24_axes ρ), ← orbit6_rotAct24WordInv _ (rotWord24_axes ρ)]
    exact Equiv.apply_symm_apply (rotWordPerm (n := 6) (rotWord24 ρ)) (orbit6 idx)

/-- The 24 conjugated 3-cycles `c_ρ = ρ * c0 * ρ⁻¹` on `Fin 24`. -/
def cRhoPerm (ρ : Fin 24) : Equiv.Perm (Fin 24) :=
  rotAct24Perm ρ * c0Perm * (rotAct24Perm ρ)⁻¹

lemma cRhoPerm_pow_three (ρ : Fin 24) : cRhoPerm ρ ^ 3 = 1 := by
  have hc0 : c0Perm ^ 3 = 1 := by decide
  unfold cRhoPerm
  rw [conj_pow, hc0, mul_one, mul_inv_cancel]

lemma cRhoPerm_sign (ρ : Fin 24) : Equiv.Perm.sign (cRhoPerm ρ) = 1 := by
  have hc0 : Equiv.Perm.sign c0Perm = 1 := by decide
  unfold cRhoPerm
  simp [map_mul, hc0]

/-- Concrete 10-turn commutator `W6 = [V⁻¹ D V D⁻¹, F]` on `Sticker 6`. -/
def W6Perm : Equiv.Perm (Sticker 6) :=
  turnPerm 0 1 2 * turnPerm 1 2 0 * turnPerm 0 1 0 * turnPerm 1 2 2 *
  turnPerm 2 5 0 *
  turnPerm 1 2 0 * turnPerm 0 1 2 * turnPerm 1 2 2 * turnPerm 0 1 0 *
  turnPerm 2 5 2

lemma W6Perm_on_orbit6 : ∀ idx : Fin 24, W6Perm (orbit6 idx) = orbit6 (c0Perm idx) := by
  decide

/-- Explicit enumeration of all 216 stickers of the `6 × 6 × 6` cube by `(face, u, v)`. -/
def faceSticker6 (f u v : Fin 6) : Sticker 6 :=
  match f.val with
  | 0 => ⟨((0, u, v), (0, 1, 1)), by simp [IsSticker, IsNormal, Fits]⟩
  | 1 => ⟨((5, u, v), (2, 1, 1)), by simp [IsSticker, IsNormal, Fits, Fin.val_rev]⟩
  | 2 => ⟨((u, 0, v), (1, 0, 1)), by simp [IsSticker, IsNormal, Fits]⟩
  | 3 => ⟨((u, 5, v), (1, 2, 1)), by simp [IsSticker, IsNormal, Fits, Fin.val_rev]⟩
  | 4 => ⟨((u, v, 0), (1, 1, 0)), by simp [IsSticker, IsNormal, Fits]⟩
  | _ => ⟨((u, v, 5), (1, 1, 2)), by simp [IsSticker, IsNormal, Fits, Fin.val_rev]⟩

lemma faceSticker6_surj (st : Sticker 6) :
    ∃ f u v : Fin 6, faceSticker6 f u v = st := by
  rcases st with ⟨⟨⟨x, y, z⟩, ⟨dx, dy, dz⟩⟩, hnor, hx, hy, hz⟩
  dsimp only [IsNormal, Fits] at hnor hx hy hz
  rcases hnor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h2; subst h3
    have hdx : dx = 0 ∨ dx = 2 := by fin_cases dx <;> simp_all
    rcases hdx with rfl | rfl
    · refine ⟨0, y, z, Subtype.ext ?_⟩
      have hx0 : x = 0 := Fin.ext (hx.1 rfl)
      subst hx0; rfl
    · refine ⟨1, y, z, Subtype.ext ?_⟩
      have hx5 : x = 5 := Fin.ext (by have := hx.2 rfl; simp [Fin.val_rev] at this; omega)
      subst hx5; rfl
  · subst h1; subst h3
    have hdy : dy = 0 ∨ dy = 2 := by fin_cases dy <;> simp_all
    rcases hdy with rfl | rfl
    · refine ⟨2, x, z, Subtype.ext ?_⟩
      have hy0 : y = 0 := Fin.ext (hy.1 rfl)
      subst hy0; rfl
    · refine ⟨3, x, z, Subtype.ext ?_⟩
      have hy5 : y = 5 := Fin.ext (by have := hy.2 rfl; simp [Fin.val_rev] at this; omega)
      subst hy5; rfl
  · subst h1; subst h2
    have hdz : dz = 0 ∨ dz = 2 := by fin_cases dz <;> simp_all
    rcases hdz with rfl | rfl
    · refine ⟨4, x, y, Subtype.ext ?_⟩
      have hz0 : z = 0 := Fin.ext (hz.1 rfl)
      subst hz0; rfl
    · refine ⟨5, x, y, Subtype.ext ?_⟩
      have hz5 : z = 5 := Fin.ext (by have := hz.2 rfl; simp [Fin.val_rev] at this; omega)
      subst hz5; rfl

lemma W6Perm_off_orbit6_aux :
    ∀ f u v : Fin 6, (∀ idx : Fin 24, faceSticker6 f u v ≠ orbit6 idx) →
      W6Perm (faceSticker6 f u v) = faceSticker6 f u v := by
  decide

lemma W6Perm_off_orbit6 (st : Sticker 6) (h : ∀ idx : Fin 24, st ≠ orbit6 idx) :
    W6Perm st = st := by
  obtain ⟨f, u, v, rfl⟩ := faceSticker6_surj st
  exact W6Perm_off_orbit6_aux f u v h

/-- The subgroup of `Equiv.Perm (Fin 24)` generated by `{cRhoPerm ρ | ρ : Fin 24}` contains
every 3-cycle `(0, 1, x)` for `x ≥ 2`, hence equals `alternatingGroup (Fin 24)`. -/
def cRhoSubgroup : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure (Set.range cRhoPerm)

lemma cRhoPerm_mem (ρ : Fin 24) : cRhoPerm ρ ∈ cRhoSubgroup :=
  Subgroup.subset_closure ⟨ρ, rfl⟩

lemma cRhoSubgroup_conj_gen (ρ : Fin 24) (pos : Bool) {h : Equiv.Perm (Fin 24)}
    (hh : h ∈ cRhoSubgroup) :
    (if pos then cRhoPerm ρ else (cRhoPerm ρ)⁻¹) * h *
      (if pos then cRhoPerm ρ else (cRhoPerm ρ)⁻¹)⁻¹ ∈ cRhoSubgroup := by
  cases pos
  · exact cRhoSubgroup.mul_mem (cRhoSubgroup.mul_mem (cRhoSubgroup.inv_mem (cRhoPerm_mem ρ)) hh)
      (by simpa using cRhoPerm_mem ρ)
  · exact cRhoSubgroup.mul_mem (cRhoSubgroup.mul_mem (cRhoPerm_mem ρ) hh)
      (cRhoSubgroup.inv_mem (cRhoPerm_mem ρ))

lemma cyc3_01x_mem : ∀ x : Fin 24, x ≠ 0 → x ≠ 1 → cyc3 0 1 x ∈ cRhoSubgroup := by
  have gen_eq (ρ : Fin 24) (pos : Bool) (a b c : Fin 24)
      (h : (if pos then cRhoPerm ρ else (cRhoPerm ρ)⁻¹) = cyc3 a b c) :
      cyc3 a b c ∈ cRhoSubgroup := by
    rw [← h]
    cases pos
    · exact cRhoSubgroup.inv_mem (cRhoPerm_mem ρ)
    · exact cRhoPerm_mem ρ
  have conj_eq (ρ : Fin 24) (pos : Bool) (a b c a' b' c' : Fin 24)
      (hm : cyc3 a b c ∈ cRhoSubgroup)
      (h : (if pos then cRhoPerm ρ else (cRhoPerm ρ)⁻¹) * cyc3 a b c *
        (if pos then cRhoPerm ρ else (cRhoPerm ρ)⁻¹)⁻¹ = cyc3 a' b' c') :
      cyc3 a' b' c' ∈ cRhoSubgroup := by
    rw [← h]
    exact cRhoSubgroup_conj_gen ρ pos hm
  have m_0_1_18 := gen_eq 1 false 0 1 18 (by decide)
  have m_0_2_18 := conj_eq 4 false 0 1 18 0 2 18 m_0_1_18 (by decide)
  have m_0_1_2  := conj_eq 1 false 0 2 18 0 1 2 m_0_2_18 (by decide)
  have m_0_3_18 := conj_eq 3 false 0 1 18 0 3 18 m_0_1_18 (by decide)
  have m_0_1_3  := conj_eq 1 false 0 3 18 0 1 3 m_0_3_18 (by decide)
  have m_0_4_18 := conj_eq 4 true 0 1 18 0 4 18 m_0_1_18 (by decide)
  have m_0_1_4  := conj_eq 1 false 0 4 18 0 1 4 m_0_4_18 (by decide)
  have m_0_1_11 := conj_eq 11 false 0 1 18 0 1 11 m_0_1_18 (by decide)
  have m_0_1_5  := conj_eq 5 true 0 1 11 0 1 5 m_0_1_11 (by decide)
  have m_0_1_10 := conj_eq 18 false 0 1 18 0 1 10 m_0_1_18 (by decide)
  have m_0_1_6  := conj_eq 10 true 0 1 10 0 1 6 m_0_1_10 (by decide)
  have m_0_21_7 := gen_eq 0 false 0 21 7 (by decide)
  have m_1_21_7 := conj_eq 1 false 0 21 7 1 21 7 m_0_21_7 (by decide)
  have m_0_1_7  := conj_eq 0 false 1 21 7 0 1 7 m_1_21_7 (by decide)
  have m_0_1_8  := conj_eq 8 false 0 1 4 0 1 8 m_0_1_4 (by decide)
  have m_0_1_9  := conj_eq 9 true 0 1 3 0 1 9 m_0_1_3 (by decide)
  have m_0_1_17 := conj_eq 17 false 0 1 11 0 1 17 m_0_1_11 (by decide)
  have m_0_1_12 := conj_eq 12 true 0 1 17 0 1 12 m_0_1_17 (by decide)
  have m_0_1_13 := conj_eq 18 true 0 1 18 0 1 13 m_0_1_18 (by decide)
  have m_3_14_7 := gen_eq 7 true 3 14 7 (by decide)
  have m_0_3_14 := conj_eq 0 false 3 14 7 0 3 14 m_3_14_7 (by decide)
  have m_0_1_14 := conj_eq 3 true 0 3 14 0 1 14 m_0_3_14 (by decide)
  have m_0_1_15 := conj_eq 13 false 0 1 13 0 1 15 m_0_1_13 (by decide)
  have m_0_1_16 := conj_eq 16 false 0 1 10 0 1 16 m_0_1_10 (by decide)
  have m_0_1_19 := conj_eq 11 true 0 1 18 0 1 19 m_0_1_18 (by decide)
  have m_0_1_20 := conj_eq 20 true 0 1 13 0 1 20 m_0_1_13 (by decide)
  have m_0_7_21 := gen_eq 0 true 0 7 21 (by decide)
  have m_1_7_21 := conj_eq 1 false 0 7 21 1 7 21 m_0_7_21 (by decide)
  have m_0_1_21 := conj_eq 0 true 1 7 21 0 1 21 m_1_7_21 (by decide)
  have m_0_18_1 := gen_eq 1 true 0 18 1 (by decide)
  have m_0_19_1 := conj_eq 11 true 0 18 1 0 19 1 m_0_18_1 (by decide)
  have m_0_1_22 := conj_eq 22 true 0 19 1 0 1 22 m_0_19_1 (by decide)
  have m_0_23_18 := conj_eq 3 true 0 1 18 0 23 18 m_0_1_18 (by decide)
  have m_0_1_23 := conj_eq 1 false 0 23 18 0 1 23 m_0_23_18 (by decide)
  intro x h0 h1
  fin_cases x
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact m_0_1_2
  · exact m_0_1_3
  · exact m_0_1_4
  · exact m_0_1_5
  · exact m_0_1_6
  · exact m_0_1_7
  · exact m_0_1_8
  · exact m_0_1_9
  · exact m_0_1_10
  · exact m_0_1_11
  · exact m_0_1_12
  · exact m_0_1_13
  · exact m_0_1_14
  · exact m_0_1_15
  · exact m_0_1_16
  · exact m_0_1_17
  · exact m_0_1_18
  · exact m_0_1_19
  · exact m_0_1_20
  · exact m_0_1_21
  · exact m_0_1_22
  · exact m_0_1_23

/-- Every even permutation of `Fin 24` belongs to `cRhoSubgroup`. -/
lemma even_mem_cRhoSubgroup (π : Equiv.Perm (Fin 24)) (hπ : Equiv.Perm.sign π = 1) :
    π ∈ cRhoSubgroup := by
  have hswap01_eq : ∀ a : Fin 24, a ≠ 0 → a ≠ 1 →
      Equiv.swap (0 : Fin 24) a * Equiv.swap 0 1 = cyc3 0 1 a := by decide
  have hswap_conj_eq : ∀ x y : Fin 24, x ≠ 0 → y ≠ 0 → x ≠ y →
      Equiv.swap x y = Equiv.swap 0 x * Equiv.swap 0 y * Equiv.swap 0 x := by decide
  have hswap01 : ∀ a : Fin 24, a ≠ 0 → Equiv.swap 0 a * Equiv.swap 0 1 ∈ cRhoSubgroup := by
    intro a ha0
    by_cases ha1 : a = 1
    · subst ha1; simp [cRhoSubgroup.one_mem]
    · rw [hswap01_eq a ha0 ha1]
      exact cyc3_01x_mem a ha0 ha1
  have hswap_pair : ∀ x y : Fin 24, x ≠ y → Equiv.swap x y * Equiv.swap 0 1 ∈ cRhoSubgroup := by
    intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0; exact hswap01 y hxy.symm
    · by_cases hy0 : y = 0
      · subst hy0; rw [Equiv.swap_comm]; exact hswap01 x hx0
      · have hdecomp : Equiv.swap x y * Equiv.swap 0 1 =
            (Equiv.swap 0 x * Equiv.swap 0 1) * (Equiv.swap 0 y * Equiv.swap 0 1)⁻¹ *
              (Equiv.swap 0 x * Equiv.swap 0 1) := by
          rw [hswap_conj_eq x y hx0 hy0 hxy]
          simp only [mul_inv_rev, Equiv.swap_inv, mul_assoc]
          have hsq : Equiv.swap (0 : Fin 24) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self _ _
          calc Equiv.swap 0 x * (Equiv.swap 0 y * (Equiv.swap 0 x * Equiv.swap 0 1))
              = Equiv.swap 0 x * (1 * (Equiv.swap 0 y * (Equiv.swap 0 x * Equiv.swap 0 1))) := by simp
            _ = Equiv.swap 0 x * ((Equiv.swap 0 1 * Equiv.swap 0 1) *
                  (Equiv.swap 0 y * (Equiv.swap 0 x * Equiv.swap 0 1))) := by rw [hsq]
            _ = Equiv.swap 0 x * (Equiv.swap 0 1 * (Equiv.swap 0 1 *
                  (Equiv.swap 0 y * (Equiv.swap 0 x * Equiv.swap 0 1)))) := by simp
        rw [hdecomp]
        exact cRhoSubgroup.mul_mem
          (cRhoSubgroup.mul_mem (hswap01 x hx0) (cRhoSubgroup.inv_mem (hswap01 y hy0)))
          (hswap01 x hx0)
  have hgen : ∀ σ : Equiv.Perm (Fin 24),
      (Equiv.Perm.sign σ = 1 → σ ∈ cRhoSubgroup) ∧
      (Equiv.Perm.sign σ = -1 → Equiv.swap 0 1 * σ ∈ cRhoSubgroup) := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      refine ⟨fun _ => cRhoSubgroup.one_mem, fun h => by simp at h⟩
    | swap_mul f x y hxy ih =>
      have hsign : Equiv.Perm.sign (Equiv.swap x y * f) = -Equiv.Perm.sign f := by
        rw [map_mul, Equiv.Perm.sign_swap hxy, neg_one_mul]
      have hcases := Int.units_eq_one_or (Equiv.Perm.sign f)
      constructor
      · intro h1
        rw [hsign] at h1
        have hf : Equiv.Perm.sign f = -1 := by
          rcases hcases with h | h
          · rw [h] at h1; exact absurd h1 (by decide)
          · exact h
        have hmul : Equiv.swap x y * f =
            (Equiv.swap x y * Equiv.swap 0 1) * (Equiv.swap 0 1 * f) := by
          rw [mul_assoc, ← mul_assoc (Equiv.swap 0 1), Equiv.swap_mul_self, one_mul]
        rw [hmul]
        exact cRhoSubgroup.mul_mem (hswap_pair x y hxy) (ih.2 hf)
      · intro hm1
        rw [hsign] at hm1
        have hf : Equiv.Perm.sign f = 1 := by
          rcases hcases with h | h
          · exact h
          · rw [h] at hm1; exact absurd hm1 (by decide)
        have hinv : Equiv.swap (0 : Fin 24) 1 * Equiv.swap x y ∈ cRhoSubgroup := by
          have heq : Equiv.swap (0 : Fin 24) 1 * Equiv.swap x y =
              (Equiv.swap x y * Equiv.swap 0 1)⁻¹ := by
            simp [mul_inv_rev]
          rw [heq]
          exact cRhoSubgroup.inv_mem (hswap_pair x y hxy)
        rw [← mul_assoc]
        exact cRhoSubgroup.mul_mem hinv (ih.1 hf)
  exact (hgen π).1 hπ

def repeatList {A : Type*} (l : List A) : ℕ → List A
  | 0 => []
  | m + 1 => l ++ repeatList l m

/-- General finite-group uniform schedule lemma: if a finite subgroup `H ≤ G` is generated as a
monoid by a finite alphabet `gen : A → G`, then there is a fixed finite list `sched : Fin L → A`
such that every `g ∈ H` is a `Bool`-masked subword product of `sched`. -/
lemma exists_finite_schedule {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]
    (gen : A → G) (H : Subgroup G)
    (hgen : ∀ g ∈ H, ∃ l : List A, g = (l.map gen).prod) :
    ∃ (L : ℕ) (sched : Fin L → A),
      ∀ g ∈ H, ∃ e : Fin L → Bool,
        g = (List.ofFn fun j : Fin L => if e j then gen (sched j) else 1).prod := by
  classical
  let allA : List A := (Finset.univ : Finset A).toList
  have hallA_nodup : allA.Nodup := Finset.nodup_toList _
  have hallA_mem : ∀ a : A, a ∈ allA := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have hrep_false : ∀ l : List A,
      ((l.zip (List.replicate l.length false)).map
        fun p : A × Bool => if p.2 then gen p.1 else 1).prod = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons c t ih =>
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, List.prod_cons]
      simpa using ih
  have hpick_one : ∀ a : A, ∃ mask : List Bool, mask.length = allA.length ∧
      ((allA.zip mask).map fun p => if p.2 then gen p.1 else 1).prod = gen a := by
    intro a
    have haux : ∀ (l : List A), l.Nodup → a ∈ l →
        ∃ mask : List Bool, mask.length = l.length ∧
          ((l.zip mask).map fun p => if p.2 then gen p.1 else 1).prod = gen a := by
      intro l hnd ha
      induction l with
      | nil => cases ha
      | cons b t ih =>
        rw [List.nodup_cons] at hnd
        by_cases hab : a = b
        · subst hab
          refine ⟨true :: List.replicate t.length false, by simp, ?_⟩
          simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, ↓reduceIte, hrep_false t,
            mul_one]
        · have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left hab
          obtain ⟨m, hml, hmp⟩ := ih hnd.2 hat
          exact ⟨false :: m, by simp [hml], by simp [hmp]⟩
    exact haux allA hallA_nodup (hallA_mem a)
  have hpick_zero : ∃ mask : List Bool, mask.length = allA.length ∧
      ((allA.zip mask).map fun p => if p.2 then gen p.1 else 1).prod = 1 :=
    ⟨List.replicate allA.length false, by simp, hrep_false allA⟩
  have hsched_words : ∀ (m : ℕ) (l : List A), l.length ≤ m →
      ∃ mask : List Bool, mask.length = (repeatList allA m).length ∧
        (((repeatList allA m).zip mask).map fun p => if p.2 then gen p.1 else 1).prod =
          (l.map gen).prod := by
    intro m
    induction m with
    | zero =>
      intro l hl
      cases l with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil =>
        obtain ⟨m1, hm1l, hm1p⟩ := hpick_zero
        obtain ⟨m2, hm2l, hm2p⟩ := ih [] (Nat.zero_le m)
        refine ⟨m1 ++ m2, by simp [repeatList, hm1l, hm2l], ?_⟩
        rw [repeatList, List.zip_append hm1l.symm, List.map_append, List.prod_append,
          hm1p, hm2p, one_mul]
      | cons a t =>
        have ht : t.length ≤ m := by simp at hl; omega
        obtain ⟨m1, hm1l, hm1p⟩ := hpick_one a
        obtain ⟨m2, hm2l, hm2p⟩ := ih t ht
        refine ⟨m1 ++ m2, by simp [repeatList, hm1l, hm2l], ?_⟩
        rw [repeatList, List.zip_append hm1l.symm, List.map_append, List.prod_append,
          hm1p, hm2p]
        rfl
  let elems : Finset G := Finset.univ.filter fun g => g ∈ H
  let wordOf (g : G) : List A := if h : g ∈ H then (hgen g h).choose else []
  let M : ℕ := elems.sup fun g => (wordOf g).length
  let S := repeatList allA M
  refine ⟨S.length, fun j => S[j], ?_⟩
  intro g hg
  have hw_eq : g = ((wordOf g).map gen).prod := by
    simpa [wordOf, hg] using (hgen g hg).choose_spec
  have hw_len : (wordOf g).length ≤ M := Finset.le_sup (f := fun x => (wordOf x).length)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩)
  obtain ⟨mask, hml, hmp⟩ := hsched_words M (wordOf g) hw_len
  refine ⟨fun j => mask[j.val]'(hml.symm ▸ j.isLt), ?_⟩
  rw [hw_eq, ← hmp]
  congr 1
  apply List.ext_getElem
  · simp [S, hml]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rfl

/-- Existence of a fixed finite schedule `schedK : Fin L → Fin 24` (independent of `n`) such that
every even permutation of `Fin 24` is a subword product `∏ j, (cRhoPerm (schedK j))^(e j)`. -/
lemma exists_alt24_schedule :
    ∃ (L : ℕ) (sched : Fin L → Fin 24),
      ∀ π : Equiv.Perm (Fin 24), Equiv.Perm.sign π = 1 →
        ∃ e : Fin L → ZMod 3,
          π = (List.ofFn fun j : Fin L => cRhoPerm (sched j) ^ (e j).val).prod := by
  have hword : ∀ π : Equiv.Perm (Fin 24), π ∈ cRhoSubgroup →
      ∃ l : List (Fin 24), π = (l.map cRhoPerm).prod := by
    intro π hπ
    induction hπ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨ρ, rfl⟩
      exact ⟨[ρ], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨lx, rfl⟩
      rcases ihy with ⟨ly, rfl⟩
      exact ⟨lx ++ ly, by simp⟩
    | inv x _ ihx =>
      rcases ihx with ⟨lx, rfl⟩
      have hinv : ∀ l : List (Fin 24), ∃ l' : List (Fin 24),
          (l.map cRhoPerm).prod⁻¹ = (l'.map cRhoPerm).prod := by
        intro l
        induction l with
        | nil => exact ⟨[], by simp⟩
        | cons ρ t iht =>
          rcases iht with ⟨t', ht'⟩
          refine ⟨t' ++ [ρ, ρ], ?_⟩
          simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.map_append, List.prod_append,
            List.map_nil, List.prod_nil, mul_one, ht']
          congr 1
          have h3 := cRhoPerm_pow_three ρ
          calc (cRhoPerm ρ)⁻¹ = (cRhoPerm ρ)⁻¹ * (cRhoPerm ρ ^ 3) := by rw [h3, mul_one]
            _ = cRhoPerm ρ * cRhoPerm ρ := by
                rw [pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hinv lx
  obtain ⟨L, sched, hsched⟩ := exists_finite_schedule cRhoPerm cRhoSubgroup hword
  refine ⟨L, sched, fun π hπ => ?_⟩
  obtain ⟨e, he⟩ := hsched π (even_mem_cRhoSubgroup π hπ)
  refine ⟨fun j => if e j then 1 else 0, ?_⟩
  rw [he]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    cases e ⟨i, by simpa using h1⟩
    · simp
    · simp [show (1 : ZMod 3).val = 1 by decide]

/- ### The 10-Turn Rectangle Commutator `rectWord` in `cubeGroup (fixedFrameLayers n)` -/

/-- Simultaneous turn on axis `a`, turning layers in `S ⊆ fixedFrameLayers n` by `z : ZMod 4`. -/
def maskStep {n : ℕ} (a : Axis) (S : Finset (Fin n)) (z : ZMod 4) :
    SimStep (fixedFrameLayers n) :=
  (a, fun i => if i.1 ∈ S then z else 0)

/-- The 10-turn commutator `[V(X)⁻¹ D(Y) V(X) D(Y)⁻¹, F]` in `SimWord (fixedFrameLayers n)`. -/
def rectWord {n : ℕ} (hn : 6 ≤ n) (X Y : Finset (InnerMag n)) :
    SimWord (fixedFrameLayers n) :=
  let SX : Finset (Fin n) := X.image Subtype.val
  let SY : Finset (Fin n) := Y.image Subtype.val
  let SF : Finset (Fin n) := {⟨n - 1, by omega⟩}
  [ maskStep 0 SX 3, maskStep 1 SY 1, maskStep 0 SX 1, maskStep 1 SY 3,
    maskStep 2 SF 1,
    maskStep 1 SY 1, maskStep 0 SX 3, maskStep 1 SY 3, maskStep 0 SX 1,
    maskStep 2 SF 3 ]

lemma rectWord_length {n : ℕ} (hn : 6 ≤ n) (X Y : Finset (InnerMag n)) :
    (rectWord hn X Y).length = 10 := rfl

lemma simTurn_maskStep_apply {n : ℕ} (a : Axis) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, i ∈ fixedFrameLayers n) (t : Turn) (st : Sticker n) :
    (simTurn a (maskStep a S ((t.val + 1 : ℕ) : ZMod 4)).2).val st =
      if coord a (cubie st) ∈ S then rotateSticker a t st else st := by
  rw [simTurn_apply_sticker]
  dsimp [maskStep]
  by_cases hmem : coord a (cubie st) ∈ S
  · have hL : coord a (cubie st) ∈ fixedFrameLayers n := hS _ hmem
    rw [dif_pos hL, if_pos hmem, if_pos hmem, layerPow_turn]
    change moveSticker a (coord a (cubie st)) t st = rotateSticker a t st
    exact moveSticker_of_eq a _ t st rfl
  · rw [if_neg hmem]
    split_ifs with hL
    · rw [layerPow_zero]; rfl
    · rfl

lemma sticker_mags_rotate {n : ℕ} (a : Axis) (k : Turn) (st : Sticker n) :
    ({coordMag (rotateSticker a k st).1.1.1, coordMag (rotateSticker a k st).1.1.2.1,
      coordMag (rotateSticker a k st).1.1.2.2} : Finset ℕ) =
    ({coordMag st.1.1.1, coordMag st.1.1.2.1, coordMag st.1.1.2.2} : Finset ℕ) := by
  fin_cases a <;> fin_cases k <;>
    simp only [rotateSticker, rotate, coordMag_rev] <;>
    ext x <;> simp [or_comm, or_left_comm, or_assoc]

lemma sticker_has_outer {n : ℕ} (st : Sticker n) :
    (0 : ℕ) ∈ ({coordMag st.1.1.1, coordMag st.1.1.2.1, coordMag st.1.1.2.2} : Finset ℕ) := by
  rcases st.2 with ⟨hnor, hx, hy, hz⟩
  have hfit0 : ∀ (i : Fin n) (d : Fin 3), d ≠ 1 → Fits i d → coordMag i = 0 := by
    intro i d hd hf
    have h02 : d = 0 ∨ d = 2 := by fin_cases d <;> simp_all
    rcases h02 with rfl | rfl
    · have hi := hf.1 rfl; simp [coordMag, hi]
    · have hi := hf.2 rfl
      unfold coordMag; omega
  rcases hnor with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
  · simp [hfit0 _ _ h1 hx]
  · simp [hfit0 _ _ h2 hy]
  · simp [hfit0 _ _ h3 hz]

/-- Exact permutation action of `evalSimWord (rectWord hn X Y)` for disjoint `X, Y : Finset (InnerMag n)`. -/
lemma rectWord_action {n : ℕ} (hn : 6 ≤ n) {X Y : Finset (InnerMag n)} (hXY : Disjoint X Y) :
    (∀ r ∈ X, ∀ s ∈ Y, ∀ idx : Fin 24,
      (evalSimWord (rectWord hn X Y)).val (orbitRS hn r s idx) = orbitRS hn r s (c0Perm idx)) ∧
    (∀ st : Sticker n,
      (∀ r ∈ X, ∀ s ∈ Y, ∀ idx : Fin 24, st ≠ orbitRS hn r s idx) →
      (evalSimWord (rectWord hn X Y)).val st = st) := by
  set SX : Finset (Fin n) := X.image Subtype.val
  set SY : Finset (Fin n) := Y.image Subtype.val
  set SF : Finset (Fin n) := {⟨n - 1, by omega⟩}
  have hSX : ∀ i ∈ SX, i ∈ fixedFrameLayers n := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact innerMag_mem_fixedFrame r
  have hSY : ∀ i ∈ SY, i ∈ fixedFrameLayers n := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩; exact innerMag_mem_fixedFrame s
  have hSF : ∀ i ∈ SF, i ∈ fixedFrameLayers n := by
    intro i hi; rw [Finset.mem_singleton.mp hi]; exact last_mem_fixedFrame (by omega)
  let VX  := simTurn (L := fixedFrameLayers n) 0 (maskStep 0 SX 1).2
  let VXi := simTurn (L := fixedFrameLayers n) 0 (maskStep 0 SX 3).2
  let DY  := simTurn (L := fixedFrameLayers n) 1 (maskStep 1 SY 1).2
  let DYi := simTurn (L := fixedFrameLayers n) 1 (maskStep 1 SY 3).2
  let F   := simTurn (L := fixedFrameLayers n) 2 (maskStep 2 SF 1).2
  let Fi  := simTurn (L := fixedFrameLayers n) 2 (maskStep 2 SF 3).2
  have hVX_inv : VXi * VX = 1 := by
    dsimp [VXi, VX]; rw [← simTurn_add]
    have h0 : (maskStep (n := n) 0 SX 3).2 + (maskStep (n := n) 0 SX 1).2 = 0 := by
      ext i; dsimp [maskStep]; split_ifs <;> decide
    rw [h0]; exact simTurnOn_eq_one_of_zero _ _ _ fun _ _ => rfl
  have hDY_inv : DYi * DY = 1 := by
    dsimp [DYi, DY]; rw [← simTurn_add]
    have h0 : (maskStep (n := n) 1 SY 3).2 + (maskStep (n := n) 1 SY 1).2 = 0 := by
      ext i; dsimp [maskStep]; split_ifs <;> decide
    rw [h0]; exact simTurnOn_eq_one_of_zero _ _ _ fun _ _ => rfl
  have hDY_inv' : DY * DYi = 1 := by
    dsimp [DYi, DY]; rw [← simTurn_add]
    have h0 : (maskStep (n := n) 1 SY 1).2 + (maskStep (n := n) 1 SY 3).2 = 0 := by
      ext i; dsimp [maskStep]; split_ifs <;> decide
    rw [h0]; exact simTurnOn_eq_one_of_zero _ _ _ fun _ _ => rfl
  have hF_inv : F * Fi = 1 := by
    dsimp [F, Fi]; rw [← simTurn_add]
    have h0 : (maskStep (n := n) 2 SF 1).2 + (maskStep (n := n) 2 SF 3).2 = 0 := by
      ext i; dsimp [maskStep]; split_ifs <;> decide
    rw [h0]; exact simTurnOn_eq_one_of_zero _ _ _ fun _ _ => rfl
  have hW_eq : evalSimWord (rectWord hn X Y) =
      VXi * (DY * (VX * (DYi * (F * (DY * (VXi * (DYi * (VX * Fi)))))))) := by
    simp only [evalSimWord, rectWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    rfl
  -- Helper: action on emb6Sticker r s for r ∈ X, s ∈ Y
  have h_on_emb : ∀ r ∈ X, ∀ s ∈ Y, ∀ st6 : Sticker 6,
      (evalSimWord (rectWord hn X Y)).val (emb6Sticker hn r s st6) =
        emb6Sticker hn r s (W6Perm st6) := by
    intro r hr s hs st6
    have hrs : r ≠ s := fun he => Finset.disjoint_left.mp hXY hr (he ▸ hs)
    have hVX_emb : ∀ (t : Turn) (u : Sticker 6),
        (simTurn 0 (maskStep 0 SX ((t.val + 1 : ℕ) : ZMod 4)).2).val (emb6Sticker hn r s u) =
          emb6Sticker hn r s (turnPerm 0 1 t u) := by
      intro t u
      rw [simTurn_maskStep_apply 0 SX hSX t]
      have hiff : coord 0 (cubie (emb6Sticker hn r s u)) ∈ SX ↔ coord 0 (cubie u) = 1 := by
        rw [emb6Sticker_coord]
        constructor
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨r', hr', heq⟩
          have hr's : r' ≠ s := fun he => Finset.disjoint_left.mp hXY hr' (he ▸ hs)
          have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
          have hs1 := s.2.1; have hs2 := s.2.2; have hslt := s.1.isLt
          have hr'1 := r'.2.1; have hr'2 := r'.2.2; have hr'lt := r'.1.isLt
          have hval := congrArg Fin.val heq
          have hr's_val : r'.1.val ≠ s.1.val := fun h => hr's (Subtype.ext (Fin.ext h))
          generalize hc : coord 0 (cubie u) = j at hval ⊢
          fin_cases j <;> simp [emb6Fin, Fin.val_rev] at hval <;> first | rfl | omega
        · intro h1
          rw [h1]
          exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
      by_cases h1 : coord 0 (cubie u) = 1
      · rw [if_pos (hiff.mpr h1), turnPerm_apply, moveSticker_of_eq 0 1 t u h1, emb6Sticker_rotate]
      · rw [if_neg (fun h => h1 (hiff.mp h)), turnPerm_apply, moveSticker_of_ne 0 1 t u h1]
    have hDY_emb : ∀ (t : Turn) (u : Sticker 6),
        (simTurn 1 (maskStep 1 SY ((t.val + 1 : ℕ) : ZMod 4)).2).val (emb6Sticker hn r s u) =
          emb6Sticker hn r s (turnPerm 1 2 t u) := by
      intro t u
      rw [simTurn_maskStep_apply 1 SY hSY t]
      have hiff : coord 1 (cubie (emb6Sticker hn r s u)) ∈ SY ↔ coord 1 (cubie u) = 2 := by
        rw [emb6Sticker_coord]
        constructor
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨s', hs', heq⟩
          have hs'r : r ≠ s' := fun he => Finset.disjoint_left.mp hXY hr (he ▸ hs')
          have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
          have hs1 := s.2.1; have hs2 := s.2.2; have hslt := s.1.isLt
          have hs'1 := s'.2.1; have hs'2 := s'.2.2; have hs'lt := s'.1.isLt
          have hval := congrArg Fin.val heq
          have hs'r_val : r.1.val ≠ s'.1.val := fun h => hs'r (Subtype.ext (Fin.ext h))
          generalize hc : coord 1 (cubie u) = j at hval ⊢
          fin_cases j <;> simp [emb6Fin, Fin.val_rev] at hval <;> first | rfl | omega
        · intro h2
          rw [h2]
          exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
      by_cases h2 : coord 1 (cubie u) = 2
      · rw [if_pos (hiff.mpr h2), turnPerm_apply, moveSticker_of_eq 1 2 t u h2, emb6Sticker_rotate]
      · rw [if_neg (fun h => h2 (hiff.mp h)), turnPerm_apply, moveSticker_of_ne 1 2 t u h2]
    have hF_emb : ∀ (t : Turn) (u : Sticker 6),
        (simTurn 2 (maskStep 2 SF ((t.val + 1 : ℕ) : ZMod 4)).2).val (emb6Sticker hn r s u) =
          emb6Sticker hn r s (turnPerm 2 5 t u) := by
      intro t u
      rw [simTurn_maskStep_apply 2 SF hSF t]
      have hiff : coord 2 (cubie (emb6Sticker hn r s u)) ∈ SF ↔ coord 2 (cubie u) = 5 := by
        rw [emb6Sticker_coord]
        constructor
        · intro hmem
          have heq : emb6Fin hn r s (coord 2 (cubie u)) = ⟨n - 1, by omega⟩ :=
            Finset.mem_singleton.mp hmem
          have h5 : (⟨n - 1, by omega⟩ : Fin n) = emb6Fin hn r s 5 := rfl
          exact emb6Fin_injective hn hrs (heq.trans h5)
        · intro h5; rw [h5]; exact Finset.mem_singleton.mpr rfl
      by_cases h5 : coord 2 (cubie u) = 5
      · rw [if_pos (hiff.mpr h5), turnPerm_apply, moveSticker_of_eq 2 5 t u h5, emb6Sticker_rotate]
      · rw [if_neg (fun h => h5 (hiff.mp h)), turnPerm_apply, moveSticker_of_ne 2 5 t u h5]
    rw [hW_eq]
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    change VXi.val (DY.val (VX.val (DYi.val (F.val (DY.val (VXi.val (DYi.val (VX.val
      (Fi.val (emb6Sticker hn r s st6)))))))))) = _
    have eVX1 := fun u => hVX_emb 0 u
    have eVX3 := fun u => hVX_emb 2 u
    have eDY1 := fun u => hDY_emb 0 u
    have eDY3 := fun u => hDY_emb 2 u
    have eF1  := fun u => hF_emb 0 u
    have eF3  := fun u => hF_emb 2 u
    simp only [show (((0 : Turn).val + 1 : ℕ) : ZMod 4) = 1 by decide,
      show (((2 : Turn).val + 1 : ℕ) : ZMod 4) = 3 by decide] at eVX1 eVX3 eDY1 eDY3 eF1 eF3
    rw [eF3, eVX1, eDY3, eVX3, eDY1, eF1, eDY3, eVX1, eDY1, eVX3]
    simp only [W6Perm, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · intro r hr s hs idx
    unfold orbitRS
    rw [h_on_emb r hr s hs (orbit6 idx), W6Perm_on_orbit6]
  · intro st hnot
    let M : Sticker n → Finset ℕ := fun u =>
      {coordMag u.1.1.1, coordMag u.1.1.2.1, coordMag u.1.1.2.2}
    have hM_sim : ∀ (a : Axis) (S : Finset (Fin n)) (hS : ∀ i ∈ S, i ∈ fixedFrameLayers n)
        (t : Turn) (u : Sticker n),
        M ((simTurn a (maskStep a S ((t.val + 1 : ℕ) : ZMod 4)).2).val u) = M u := by
      intro a S hS t u
      rw [simTurn_maskStep_apply a S hS t]
      split_ifs
      · exact sticker_mags_rotate a t u
      · rfl
    have hM_VX : ∀ u, M (VX.val u) = M u := fun u => hM_sim 0 SX hSX 0 u
    have hM_VXi : ∀ u, M (VXi.val u) = M u := fun u => hM_sim 0 SX hSX 2 u
    have hM_DY : ∀ u, M (DY.val u) = M u := fun u => hM_sim 1 SY hSY 0 u
    have hM_DYi : ∀ u, M (DYi.val u) = M u := fun u => hM_sim 1 SY hSY 2 u
    have hM_F : ∀ u, M (F.val u) = M u := fun u => hM_sim 2 SF hSF 0 u
    have hM_Fi : ∀ u, M (Fi.val u) = M u := fun u => hM_sim 2 SF hSF 2 u
    by_cases hX : ∃ r ∈ X, r.1.val ∈ M st
    · by_cases hY : ∃ s ∈ Y, s.1.val ∈ M st
      · obtain ⟨r, hr, hrM⟩ := hX
        obtain ⟨s, hs, hsM⟩ := hY
        have hrs : r ≠ s := fun he => Finset.disjoint_left.mp hXY hr (he ▸ hs)
        have h0M : (0 : ℕ) ∈ M st := sticker_has_outer st
        have hsub : ({0, r.1.val, s.1.val} : Finset ℕ) ⊆ M st := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({0, r.1.val, s.1.val} : Finset ℕ).card = 3 := by
          have hr0 : (0 : ℕ) ≠ r.1.val := Nat.ne_of_lt r.2.1
          have hs0 : (0 : ℕ) ≠ s.1.val := Nat.ne_of_lt s.2.1
          have hrs_val : r.1.val ≠ s.1.val := fun h => hrs (Subtype.ext (Fin.ext h))
          rw [Finset.card_insert_of_notMem (by simp [hr0, hs0]),
            Finset.card_insert_of_notMem (by simp [hrs_val]), Finset.card_singleton]
        have hcardM : (M st).card ≤ 3 := by
          calc (M st).card ≤ ({coordMag st.1.1.2.1, coordMag st.1.1.2.2} : Finset ℕ).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({coordMag st.1.1.2.2} : Finset ℕ).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp
        have hMeq : M st = {0, r.1.val, s.1.val} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        -- Every coordinate of st lies in Set.range (emb6Fin hn r s)
        have hcoord_mem : ∀ i : Fin n, coordMag i ∈ ({0, r.1.val, s.1.val} : Finset ℕ) →
            ∃ j : Fin 6, emb6Fin hn r s j = i := by
          intro i hi
          have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
          have hs1 := s.2.1; have hs2 := s.2.2; have hslt := s.1.isLt
          have hilt := i.isLt
          simp only [Finset.mem_insert, Finset.mem_singleton, coordMag, Fin.val_rev] at hi
          rcases hi with h0 | hr' | hs'
          · by_cases hi0 : i.val = 0
            · exact ⟨0, Fin.ext hi0.symm⟩
            · refine ⟨5, Fin.ext ?_⟩; dsimp [emb6Fin]; omega
          · by_cases hir : i.val = r.1.val
            · exact ⟨1, Fin.ext hir.symm⟩
            · refine ⟨4, Fin.ext ?_⟩; simp [emb6Fin, Fin.val_rev]; omega
          · by_cases his : i.val = s.1.val
            · exact ⟨2, Fin.ext his.symm⟩
            · refine ⟨3, Fin.ext ?_⟩; simp [emb6Fin, Fin.val_rev]; omega
        obtain ⟨jx, hjx⟩ := hcoord_mem st.1.1.1 (by rw [← hMeq]; simp [M])
        obtain ⟨jy, hjy⟩ := hcoord_mem st.1.1.2.1 (by rw [← hMeq]; simp [M])
        obtain ⟨jz, hjz⟩ := hcoord_mem st.1.1.2.2 (by rw [← hMeq]; simp [M])
        let st6 : Sticker 6 := ⟨((jx, jy, jz), st.1.2), by
          rcases st.2 with ⟨hnor, hx, hy, hz⟩
          refine ⟨hnor, ?_, ?_, ?_⟩
          · exact (emb6Fin_fits hn r s jx _).1 (by rwa [hjx])
          · exact (emb6Fin_fits hn r s jy _).1 (by rwa [hjy])
          · exact (emb6Fin_fits hn r s jz _).1 (by rwa [hjz])⟩
        have hst_eq : emb6Sticker hn r s st6 = st := by
          apply Subtype.ext; apply Prod.ext
          · exact Prod.ext hjx (Prod.ext hjy hjz)
          · rfl
        rw [← hst_eq, h_on_emb r hr s hs st6]
        have hnot6 : ∀ idx : Fin 24, st6 ≠ orbit6 idx := by
          intro idx heq
          apply hnot r hr s hs idx
          rw [← hst_eq, heq]; rfl
        rw [W6Perm_off_orbit6 st6 hnot6]
      · -- Case 2: Y misses M st -> DY and DYi act as id on every u with M u = M st!
        push Not at hY
        have hfixDY : ∀ (t : Turn) (u : Sticker n), M u = M st →
            (simTurn 1 (maskStep 1 SY ((t.val + 1 : ℕ) : ZMod 4)).2).val u = u := by
          intro t u hMu
          rw [simTurn_maskStep_apply 1 SY hSY t]
          rw [if_neg]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨s, hs, hs_eq⟩
          have hm : s.1.val ∈ M st := by
            rw [← hMu, ← innerMag_coordMag s, hs_eq]
            simp [M, coord, cubie]
          exact hY s hs hm
        have hDY_id := fun u hMu => hfixDY 0 u hMu
        have hDYi_id := fun u hMu => hfixDY 2 u hMu
        simp only [show (((0 : Turn).val + 1 : ℕ) : ZMod 4) = 1 by decide,
          show (((2 : Turn).val + 1 : ℕ) : ZMod 4) = 3 by decide] at hDY_id hDYi_id
        rw [hW_eq]
        simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
        have h1 : DYi.val (VX.val (Fi.val st)) = VX.val (Fi.val st) :=
          hDYi_id _ (by rw [hM_VX, hM_Fi])
        have h2 : VXi.val (VX.val (Fi.val st)) = Fi.val st := by
          have := congrArg (fun g : cubeGroup (fixedFrameLayers n) => g.val (Fi.val st)) hVX_inv
          simpa using this
        have h3 : DY.val (Fi.val st) = Fi.val st := hDY_id _ (hM_Fi st)
        have h4 : F.val (Fi.val st) = st := by
          have := congrArg (fun g : cubeGroup (fixedFrameLayers n) => g.val st) hF_inv
          simpa using this
        have h5 : DYi.val st = st := hDYi_id _ rfl
        have h6 : DY.val (VX.val st) = VX.val st := hDY_id _ (hM_VX st)
        have h7 : VXi.val (VX.val st) = st := by
          have := congrArg (fun g : cubeGroup (fixedFrameLayers n) => g.val st) hVX_inv
          simpa using this
        rw [h1, h2, h3, h4, h5, h6, h7]
    · -- Case 1: X misses M st -> VX and VXi act as id on every u with M u = M st!
      push Not at hX
      have hfixVX : ∀ (t : Turn) (u : Sticker n), M u = M st →
          (simTurn 0 (maskStep 0 SX ((t.val + 1 : ℕ) : ZMod 4)).2).val u = u := by
        intro t u hMu
        rw [simTurn_maskStep_apply 0 SX hSX t]
        rw [if_neg]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨r, hr, hr_eq⟩
        have hm : r.1.val ∈ M st := by
          rw [← hMu, ← innerMag_coordMag r, hr_eq]
          simp [M, coord, cubie]
        exact hX r hr hm
      have hVX_id := fun u hMu => hfixVX 0 u hMu
      have hVXi_id := fun u hMu => hfixVX 2 u hMu
      simp only [show (((0 : Turn).val + 1 : ℕ) : ZMod 4) = 1 by decide,
        show (((2 : Turn).val + 1 : ℕ) : ZMod 4) = 3 by decide] at hVX_id hVXi_id
      rw [hW_eq]
      simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      have h1 : VX.val (Fi.val st) = Fi.val st := hVX_id _ (hM_Fi st)
      have h2 : VXi.val (DYi.val (Fi.val st)) = DYi.val (Fi.val st) :=
        hVXi_id _ (by rw [hM_DYi, hM_Fi])
      have h3 : DY.val (DYi.val (Fi.val st)) = Fi.val st := by
        have := congrArg (fun g : cubeGroup (fixedFrameLayers n) => g.val (Fi.val st)) hDY_inv'
        simpa using this
      have h4 : F.val (Fi.val st) = st := by
        have := congrArg (fun g : cubeGroup (fixedFrameLayers n) => g.val st) hF_inv
        simpa using this
      have h5 : VX.val (DYi.val st) = DYi.val st := hVX_id _ (hM_DYi st)
      have h6 : DY.val (DYi.val st) = st := by
        have := congrArg (fun g : cubeGroup (fixedFrameLayers n) => g.val st) hDY_inv'
        simpa using this
      have h7 : VXi.val st = st := hVXi_id _ rfl
      rw [h1, h2, h3, h4, h5, h6, h7]

/-- Conjugated 10-turn rectangle commutator for any `ρ : Fin 24`. -/
def rectWordRot {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (X Y : Finset (InnerMag n)) :
    SimWord (fixedFrameLayers n) :=
  conjSimWord (rotWord24 ρ) (rectWord hn X Y)

lemma rectWordRot_length {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (X Y : Finset (InnerMag n)) :
    (rectWordRot hn ρ X Y).length = 10 := by
  unfold rectWordRot
  rw [conjSimWord_length, rectWord_length]

lemma rectWordRot_action {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24)
    {X Y : Finset (InnerMag n)} (hXY : Disjoint X Y) :
    (∀ r ∈ X, ∀ s ∈ Y, ∀ idx : Fin 24,
      (evalSimWord (rectWordRot hn ρ X Y)).val (orbitRS hn r s idx) =
        orbitRS hn r s (cRhoPerm ρ idx)) ∧
    (∀ st : Sticker n,
      (∀ r ∈ X, ∀ s ∈ Y, ∀ idx : Fin 24, st ≠ orbitRS hn r s idx) →
      (evalSimWord (rectWordRot hn ρ X Y)).val st = st) := by
  have hconj := rotWordPerm_conj_evalSimWord (rotWord24 ρ) (rectWord hn X Y)
  have hact := rectWord_action hn hXY
  have hrot_orbit : ∀ (r s : InnerMag n) (idx : Fin 24),
      rotWordPerm (rotWord24 ρ) (orbitRS hn r s idx) = orbitRS hn r s (rotAct24Perm ρ idx) := by
    intro r s idx
    unfold orbitRS
    rw [← emb6Sticker_rotWordPerm, orbit6_rotAct24Word _ (rotWord24_axes ρ)]
    rfl
  have hrot_inv_orbit : ∀ (r s : InnerMag n) (idx : Fin 24),
      (rotWordPerm (rotWord24 ρ))⁻¹ (orbitRS hn r s idx) =
        orbitRS hn r s ((rotAct24Perm ρ)⁻¹ idx) := by
    intro r s idx
    apply (rotWordPerm (n := n) (rotWord24 ρ)).injective
    have h1 : (rotWordPerm (n := n) (rotWord24 ρ)) ((rotWordPerm (n := n) (rotWord24 ρ))⁻¹ (orbitRS hn r s idx)) =
        orbitRS hn r s idx := Equiv.apply_symm_apply _ _
    have h2 : (rotAct24Perm ρ) ((rotAct24Perm ρ)⁻¹ idx) = idx := Equiv.apply_symm_apply _ _
    rw [h1, hrot_orbit, h2]
  refine ⟨?_, ?_⟩
  · intro r hr s hs idx
    change (evalSimWord (conjSimWord (rotWord24 ρ) (rectWord hn X Y))).val (orbitRS hn r s idx) = _
    rw [← hconj]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hrot_inv_orbit, hact.1 r hr s hs, hrot_orbit]
    rfl
  · intro st hnot
    change (evalSimWord (conjSimWord (rotWord24 ρ) (rectWord hn X Y))).val st = st
    rw [← hconj]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hnot' : ∀ r ∈ X, ∀ s ∈ Y, ∀ idx : Fin 24,
        (rotWordPerm (rotWord24 ρ))⁻¹ st ≠ orbitRS hn r s idx := by
      intro r hr s hs idx heq
      apply hnot r hr s hs (rotAct24Perm ρ idx)
      have := congrArg (rotWordPerm (n := n) (rotWord24 ρ)) heq
      simpa [hrot_orbit] using this
    rw [hact.2 _ hnot']
    exact Equiv.apply_symm_apply _ _

/-- Elementary abelian 3-group homomorphism `A_ρ : (GenPair n → ZMod 3) → cubeGroup (fixedFrameLayers n)`
mapping `v` to the disjoint product `∏_{(r,s)} W_ρ({r}, {s})^(v (r,s))`. -/
noncomputable def elem3Cycle {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (p : GenPair n) :
    cubeGroup (fixedFrameLayers n) :=
  evalSimWord (rectWordRot hn ρ {p.1.1} {p.1.2})

lemma elem3Cycle_action {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (p : GenPair n) :
    (∀ idx : Fin 24, (elem3Cycle hn ρ p).val (orbitRS hn p.1.1 p.1.2 idx) =
      orbitRS hn p.1.1 p.1.2 (cRhoPerm ρ idx)) ∧
    (∀ st : Sticker n, (∀ idx : Fin 24, st ≠ orbitRS hn p.1.1 p.1.2 idx) →
      (elem3Cycle hn ρ p).val st = st) := by
  have hdisj : Disjoint ({p.1.1} : Finset (InnerMag n)) {p.1.2} :=
    Finset.disjoint_singleton.mpr p.2
  have h := rectWordRot_action hn ρ hdisj
  refine ⟨fun idx => h.1 p.1.1 (Finset.mem_singleton_self _) p.1.2 (Finset.mem_singleton_self _) idx,
    fun st hst => h.2 st fun r hr s hs idx => ?_⟩
  rw [Finset.mem_singleton.mp hr, Finset.mem_singleton.mp hs]
  exact hst idx

lemma elem3Cycle_pow_three {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (p : GenPair n) :
    elem3Cycle hn ρ p ^ 3 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro st
  have hact := elem3Cycle_action hn ρ p
  have hpow : (elem3Cycle hn ρ p ^ 3).val st =
      (elem3Cycle hn ρ p).val ((elem3Cycle hn ρ p).val ((elem3Cycle hn ρ p).val st)) := by
    rw [pow_succ, pow_succ, pow_one, Subgroup.coe_mul, Subgroup.coe_mul]
    rfl
  rw [hpow]
  by_cases h : ∃ idx : Fin 24, st = orbitRS hn p.1.1 p.1.2 idx
  · rcases h with ⟨idx, rfl⟩
    rw [hact.1, hact.1, hact.1]
    have h3 := congrArg (fun q : Equiv.Perm (Fin 24) => q idx) (cRhoPerm_pow_three ρ)
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.Perm.coe_one, id_eq] at h3
    rw [h3]; rfl
  · push Not at h
    have hfix1 := hact.2 st h
    rw [hfix1, hfix1, hfix1]; rfl

lemma elem3Cycle_comm {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (p₁ p₂ : GenPair n) :
    elem3Cycle hn ρ p₁ * elem3Cycle hn ρ p₂ = elem3Cycle hn ρ p₂ * elem3Cycle hn ρ p₁ := by
  by_cases hp : p₁ = p₂
  · subst hp; rfl
  · have hne : (p₁.1.1, p₁.1.2) ≠ (p₂.1.1, p₂.1.2) := fun h => hp (Subtype.ext h)
    have ha1 := elem3Cycle_action hn ρ p₁
    have ha2 := elem3Cycle_action hn ρ p₂
    apply Subtype.ext; apply Equiv.ext; intro st
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : ∃ idx : Fin 24, st = orbitRS hn p₁.1.1 p₁.1.2 idx
    · rcases h1 with ⟨idx, rfl⟩
      have hnot2 : ∀ j : Fin 24, orbitRS hn p₁.1.1 p₁.1.2 idx ≠ orbitRS hn p₂.1.1 p₂.1.2 j :=
        fun j => orbitRS_disjoint hn p₁.2 p₂.2 hne idx j
      have hnot2' : ∀ j : Fin 24, orbitRS hn p₁.1.1 p₁.1.2 (cRhoPerm ρ idx) ≠
          orbitRS hn p₂.1.1 p₂.1.2 j :=
        fun j => orbitRS_disjoint hn p₁.2 p₂.2 hne (cRhoPerm ρ idx) j
      rw [ha2.2 _ hnot2, ha1.1, ha2.2 _ hnot2']
    · by_cases h2 : ∃ idx : Fin 24, st = orbitRS hn p₂.1.1 p₂.1.2 idx
      · rcases h2 with ⟨idx, rfl⟩
        have hnot1 : ∀ j : Fin 24, orbitRS hn p₂.1.1 p₂.1.2 idx ≠ orbitRS hn p₁.1.1 p₁.1.2 j :=
          fun j => (orbitRS_disjoint hn p₁.2 p₂.2 hne j idx).symm
        have hnot1' : ∀ j : Fin 24, orbitRS hn p₂.1.1 p₂.1.2 (cRhoPerm ρ idx) ≠
            orbitRS hn p₁.1.1 p₁.1.2 j :=
          fun j => (orbitRS_disjoint hn p₁.2 p₂.2 hne j (cRhoPerm ρ idx)).symm
        rw [ha1.2 _ hnot1, ha2.1, ha1.2 _ hnot1']
      · push Not at h1 h2
        rw [ha1.2 st h1, ha2.2 st h2, ha1.2 st h1]

noncomputable def elem3Pow {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (p : GenPair n) (z : ZMod 3) :
    cubeGroup (fixedFrameLayers n) :=
  elem3Cycle hn ρ p ^ z.val

lemma elem3Pow_add {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (p : GenPair n) (x y : ZMod 3) :
    elem3Pow hn ρ p (x + y) = elem3Pow hn ρ p x * elem3Pow hn ρ p y := by
  unfold elem3Pow
  rw [← pow_add, ZMod.val_add]
  have h3 := elem3Cycle_pow_three hn ρ p
  have hmod : ∀ m : ℕ, elem3Cycle hn ρ p ^ (m % 3) = elem3Cycle hn ρ p ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, h3, one_pow, one_mul]
  exact hmod (x.val + y.val)

lemma elem3Pow_comm {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (p₁ p₂ : GenPair n) (x y : ZMod 3) :
    elem3Pow hn ρ p₁ x * elem3Pow hn ρ p₂ y = elem3Pow hn ρ p₂ y * elem3Pow hn ρ p₁ x :=
  Commute.pow_pow (elem3Cycle_comm hn ρ p₁ p₂) x.val y.val

noncomputable def elem3HomOn {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (T : Finset (GenPair n))
    (v : GenPair n → ZMod 3) : cubeGroup (fixedFrameLayers n) :=
  T.noncommProd (fun p => elem3Pow hn ρ p (v p)) (fun p₁ _ p₂ _ _ => elem3Pow_comm hn ρ p₁ p₂ _ _)

noncomputable def elem3Hom {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (v : GenPair n → ZMod 3) :
    cubeGroup (fixedFrameLayers n) :=
  elem3HomOn hn ρ Finset.univ v

lemma elem3HomOn_empty {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (v : GenPair n → ZMod 3) :
    elem3HomOn hn ρ ∅ v = 1 := Finset.noncommProd_empty _ _

lemma elem3HomOn_insert {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (q : GenPair n) (T : Finset (GenPair n))
    (hq : q ∉ T) (v : GenPair n → ZMod 3) :
    elem3HomOn hn ρ (insert q T) v = elem3Pow hn ρ q (v q) * elem3HomOn hn ρ T v :=
  Finset.noncommProd_insert_of_notMem T q _ _ hq

lemma elem3HomOn_add {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (T : Finset (GenPair n))
    (u v : GenPair n → ZMod 3) :
    elem3HomOn hn ρ T (u + v) = elem3HomOn hn ρ T u * elem3HomOn hn ρ T v := by
  induction T using Finset.induction_on with
  | empty => simp [elem3HomOn_empty]
  | insert q T hq ih =>
    rw [elem3HomOn_insert _ _ _ _ hq, elem3HomOn_insert _ _ _ _ hq, elem3HomOn_insert _ _ _ _ hq,
      ih, Pi.add_apply, elem3Pow_add]
    have hcomm : elem3HomOn hn ρ T u * elem3Pow hn ρ q (v q) =
        elem3Pow hn ρ q (v q) * elem3HomOn hn ρ T u := by
      clear ih hq
      induction T using Finset.induction_on with
      | empty => simp [elem3HomOn_empty]
      | insert m T' hm ih' =>
        rw [elem3HomOn_insert _ _ _ _ hm, mul_assoc, ih', ← mul_assoc, elem3Pow_comm, mul_assoc]
    calc elem3Pow hn ρ q (u q) * elem3Pow hn ρ q (v q) * (elem3HomOn hn ρ T u * elem3HomOn hn ρ T v)
        = elem3Pow hn ρ q (u q) * (elem3Pow hn ρ q (v q) * elem3HomOn hn ρ T u) * elem3HomOn hn ρ T v := by
          simp [mul_assoc]
      _ = elem3Pow hn ρ q (u q) * (elem3HomOn hn ρ T u * elem3Pow hn ρ q (v q)) * elem3HomOn hn ρ T v := by
          rw [hcomm]
      _ = elem3Pow hn ρ q (u q) * elem3HomOn hn ρ T u * (elem3Pow hn ρ q (v q) * elem3HomOn hn ρ T v) := by
          simp [mul_assoc]

lemma elem3Hom_add {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (u v : GenPair n → ZMod 3) :
    elem3Hom hn ρ (u + v) = elem3Hom hn ρ u * elem3Hom hn ρ v :=
  elem3HomOn_add hn ρ Finset.univ u v

lemma elem3Hom_action {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (v : GenPair n → ZMod 3) :
    (∀ p : GenPair n, ∀ idx : Fin 24,
      (elem3Hom hn ρ v).val (orbitRS hn p.1.1 p.1.2 idx) =
        orbitRS hn p.1.1 p.1.2 ((cRhoPerm ρ ^ (v p).val) idx)) ∧
    (∀ st : Sticker n,
      (∀ p : GenPair n, ∀ idx : Fin 24, st ≠ orbitRS hn p.1.1 p.1.2 idx) →
      (elem3Hom hn ρ v).val st = st) := by
  have hpow_act : ∀ (q : GenPair n) (m : ℕ),
      (∀ idx : Fin 24, ((elem3Cycle hn ρ q ^ m).val (orbitRS hn q.1.1 q.1.2 idx)) =
        orbitRS hn q.1.1 q.1.2 ((cRhoPerm ρ ^ m) idx)) ∧
      (∀ st : Sticker n, (∀ idx : Fin 24, st ≠ orbitRS hn q.1.1 q.1.2 idx) →
        (elem3Cycle hn ρ q ^ m).val st = st) := by
    intro q m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := elem3Cycle_action hn ρ q
      refine ⟨fun idx => ?_, fun st hst => ?_⟩
      · simp only [pow_succ, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          ih.1, h1.1]
      · simp only [pow_succ, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          h1.2 st hst, ih.2 st hst]
  have hT : ∀ T : Finset (GenPair n),
      (∀ p : GenPair n, ∀ idx : Fin 24,
        (elem3HomOn hn ρ T v).val (orbitRS hn p.1.1 p.1.2 idx) =
          orbitRS hn p.1.1 p.1.2 (if p ∈ T then (cRhoPerm ρ ^ (v p).val) idx else idx)) ∧
      (∀ st : Sticker n,
        (∀ p : GenPair n, ∀ idx : Fin 24, st ≠ orbitRS hn p.1.1 p.1.2 idx) →
        (elem3HomOn hn ρ T v).val st = st) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun p idx => by simp [elem3HomOn_empty], fun st _ => by simp [elem3HomOn_empty]⟩
    | insert q T hq ih =>
      rw [elem3HomOn_insert _ _ _ _ hq]
      refine ⟨fun p idx => ?_, fun st hst => ?_⟩
      · simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, ih.1]
        by_cases hpq : p = q
        · subst hpq
          rw [if_neg hq, if_pos (Finset.mem_insert_self p T)]
          exact (hpow_act p (v p).val).1 idx
        · have hne : (p.1.1, p.1.2) ≠ (q.1.1, q.1.2) := fun h => hpq (Subtype.ext h)
          have hmem_iff : (p ∈ insert q T) ↔ (p ∈ T) := by simp [hpq]
          have hite : (if p ∈ insert q T then (cRhoPerm ρ ^ (v p).val) idx else idx) =
              (if p ∈ T then (cRhoPerm ρ ^ (v p).val) idx else idx) := by
            by_cases hpT : p ∈ T
            · rw [if_pos (hmem_iff.mpr hpT), if_pos hpT]
            · rw [if_neg (fun h => hpT (hmem_iff.mp h)), if_neg hpT]
          rw [hite]
          apply (hpow_act q (v q).val).2
          intro j
          exact orbitRS_disjoint hn p.2 q.2 hne _ j
      · simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, ih.2 st hst]
        exact (hpow_act q (v q).val).2 st (hst q)
  have hall := hT Finset.univ
  exact ⟨fun p idx => by simpa [elem3Hom] using hall.1 p idx, fun st hst => hall.2 st hst⟩

lemma elem3Hom_rectVec {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24) (χ : InnerMag n → Fin 3) :
    elem3Hom hn ρ (rectVec χ) =
      evalSimWord (rectWordRot hn ρ
        (Finset.univ.filter fun r => χ r = 1)
        (Finset.univ.filter fun s => χ s = 2)) := by
  let X := Finset.univ.filter fun r : InnerMag n => χ r = 1
  let Y := Finset.univ.filter fun s : InnerMag n => χ s = 2
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro r hrX hrY
    have h1 := (Finset.mem_filter.mp hrX).2
    have h2 := (Finset.mem_filter.mp hrY).2
    rw [h1] at h2; exact absurd h2 (by decide)
  have hL := elem3Hom_action hn ρ (rectVec χ)
  have hR := rectWordRot_action hn ρ hXY
  apply Subtype.ext; apply Equiv.ext; intro st
  by_cases h : ∃ (p : GenPair n) (idx : Fin 24), st = orbitRS hn p.1.1 p.1.2 idx
  · rcases h with ⟨p, idx, rfl⟩
    rw [hL.1 p idx]
    by_cases hmem : p.1.1 ∈ X ∧ p.1.2 ∈ Y
    · have hv : rectVec χ p = 1 := by
        simp [rectVec, X, Y] at hmem ⊢; exact hmem
      rw [hv, show (1 : ZMod 3).val = 1 by decide, pow_one]
      exact (hR.1 p.1.1 hmem.1 p.1.2 hmem.2 idx).symm
    · have hv : rectVec χ p = 0 := by
        unfold rectVec
        rw [if_neg]
        intro h12
        exact hmem ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12.2⟩⟩
      rw [hv, ZMod.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq]
      symm
      apply hR.2
      intro r hr s hs j heq
      by_cases hp : (p.1.1, p.1.2) = (r, s)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        exact hmem ⟨hr, hs⟩
      · have hrs : r ≠ s := fun he => Finset.disjoint_left.mp hXY hr (he ▸ hs)
        exact orbitRS_disjoint hn p.2 hrs hp idx j heq
  · push Not at h
    rw [hL.2 st h, hR.2 st]
    intro r hr s hs idx
    have hrs : r ≠ s := fun he => Finset.disjoint_left.mp hXY hr (he ▸ hs)
    exact h ⟨(r, s), hrs⟩ idx

lemma transCost_elem3Hom_le {n : ℕ} (hn : 6 ≤ n) (ρ : Fin 24)
    (f : cubeGroup (fixedFrameLayers n) → ℝ) (v : GenPair n → ZMod 3) :
    transCost f (elem3Hom hn ρ v) ≤ 900 * dirichletEnergy generator f := by
  have hB : ∀ χ : InnerMag n → Fin 3,
      transCost f (elem3Hom hn ρ (rectVec χ)) ≤ 100 * dirichletEnergy generator f := by
    intro χ
    rw [elem3Hom_rectVec]
    have h := transCost_evalSimWord_le
      (rectWordRot hn ρ (Finset.univ.filter fun r => χ r = 1)
        (Finset.univ.filter fun s => χ s = 2)) f
    rw [rectWordRot_length] at h
    have h10 : ((10 : ℕ) : ℝ) ^ 2 = 100 := by norm_num
    rwa [h10] at h
  have h := transCost_rect_hom_le (elem3Hom hn ρ) (elem3Hom_add hn ρ) f
    (100 * dirichletEnergy generator f) hB v
  linarith

/-- Predicate `InK g`: `g` fixes all non-generic stickers and acts as an even permutation
on every 24-element generic orbit `O_{r, s}`. -/
def InK {n : ℕ} (hn : 6 ≤ n) (g : cubeGroup (fixedFrameLayers n)) : Prop :=
  (∀ st : Sticker n, (∀ p : GenPair n, ∀ idx : Fin 24, st ≠ orbitRS hn p.1.1 p.1.2 idx) →
    g.val st = st) ∧
  (∀ p : GenPair n, Equiv.Perm.sign (restrictOrbitRS hn p.2 g) = 1)

/-- Uniform `O(E(f))` translation-cost bound for EVERY element of `K`, with an absolute constant
`C_K` completely independent of `n`. -/
lemma exists_uniform_K_bound :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (n : ℕ) (hn : 6 ≤ n) (f : cubeGroup (fixedFrameLayers n) → ℝ)
      (k : cubeGroup (fixedFrameLayers n)), InK hn k →
        transCost f k ≤ C_K * dirichletEnergy generator f := by
  obtain ⟨L, sched, hsched⟩ := exists_alt24_schedule
  refine ⟨900 * ((L : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro n hn f k ⟨hk_fix, hk_even⟩
  -- For each generic pair p, choose exponents e_p : Fin L → ZMod 3
  let expOf (p : GenPair n) : Fin L → ZMod 3 :=
    (hsched (restrictOrbitRS hn p.2 k) (hk_even p)).choose
  have hexp_spec (p : GenPair n) :
      restrictOrbitRS hn p.2 k =
        (List.ofFn fun j : Fin L => cRhoPerm (sched j) ^ (expOf p j).val).prod :=
    (hsched (restrictOrbitRS hn p.2 k) (hk_even p)).choose_spec
  -- Build the list of L elements of A_{sched j}
  let factors : List (cubeGroup (fixedFrameLayers n)) :=
    List.ofFn fun j : Fin L => elem3Hom hn (sched j) (fun p => expOf p j)
  have hk_eq : k = factors.prod := by
    apply Subtype.ext; apply Equiv.ext; intro st
    by_cases h : ∃ (p : GenPair n) (idx : Fin 24), st = orbitRS hn p.1.1 p.1.2 idx
    · rcases h with ⟨p, idx, rfl⟩
      rw [restrictOrbitRS_spec hn p.2 k idx, hexp_spec p]
      -- Induction on list of factors to show (List.ofFn ...).prod acts on orbitRS p as the Fin 24 product
      have hact_list : ∀ (m : ℕ) (s : Fin m → Fin 24) (e : Fin m → GenPair n → ZMod 3) (idx : Fin 24),
          ((List.ofFn fun j : Fin m => elem3Hom hn (s j) (e j)).prod).val (orbitRS hn p.1.1 p.1.2 idx) =
            orbitRS hn p.1.1 p.1.2
              ((List.ofFn fun j : Fin m => cRhoPerm (s j) ^ (e j p).val).prod idx) := by
        intro m
        induction m with
        | zero => intro _ _ _; simp
        | succ m ihm =>
          intro s e idx
          rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
          simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
          rw [ihm (fun j => s j.succ) (fun j => e j.succ) idx, (elem3Hom_action hn (s 0) (e 0)).1 p]
      exact (hact_list L sched (fun j p => expOf p j) idx).symm
    · push Not at h
      rw [hk_fix st h]
      have hfix_list : ∀ (l : List (cubeGroup (fixedFrameLayers n))),
          (∀ g ∈ l, g.val st = st) → l.prod.val st = st := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [List.prod_cons, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
            iht fun g hg => hl g (by simp [hg]), hl a (by simp)]
      symm
      apply hfix_list factors
      intro g hg
      rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
      exact (elem3Hom_action hn (sched j) _).2 st h
  rw [hk_eq]
  have hcost := transCost_listProd_le_uniform f (900 * dirichletEnergy generator f) factors fun g hg => by
    rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
    exact transCost_elem3Hom_le hn (sched j) f _
  have hlen : (factors.length : ℝ) = (L : ℝ) := by simp [factors]
  rw [hlen] at hcost
  have hE : 0 ≤ dirichletEnergy generator f := dirichletEnergy_nonneg generator f
  have hL : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  nlinarith

end CommutatorAndK

/- ## Section 6: Exact Sign Formula and Quotient `G / K` Collapse in `O(1)` Simultaneous Turns -/

section QuotientCollapse

/-- Sign of a quarter-turn (`k = 0, 2`) or half-turn (`k = 1`) on every affected generic orbit. -/
def turnSign (k : Turn) : ℤˣ := if k = 1 then 1 else -1

lemma turnSign_rev (k : Turn) : turnSign k.rev = turnSign k := by
  fin_cases k <;> decide

/-- Explicit 4-cycle `swap x₀ x₁ * swap x₁ x₂ * swap x₂ x₃` on `Fin 24`. -/
def cyc4 (x₀ x₁ x₂ x₃ : Fin 24) : Equiv.Perm (Fin 24) :=
  Equiv.swap x₀ x₁ * Equiv.swap x₁ x₂ * Equiv.swap x₂ x₃

lemma cyc4_sign {x₀ x₁ x₂ x₃ : Fin 24} (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) :
    Equiv.Perm.sign (cyc4 x₀ x₁ x₂ x₃) = -1 := by
  unfold cyc4
  rw [map_mul, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12,
    Equiv.Perm.sign_swap h23]
  decide

/-- The 18 exact 4-cycles realized by `turnPerm (n := 6) a j 0` on `orbit6`. -/
def turn6Cyc4 (a : Axis) (j : Fin 6) : Fin 24 × Fin 24 × Fin 24 × Fin 24 :=
  match a.val, j.val with
  | 0, 0 => (8, 15, 13, 20)
  | 0, 1 => (0, 1, 3, 7)
  | 0, 2 => (4, 9, 17, 22)
  | 0, 3 => (14, 21, 18, 23)
  | 0, 4 => (6, 12, 16, 10)
  | 0, 5 => (2, 5, 11, 19)
  | 1, 0 => (1, 4, 10, 18)
  | 1, 1 => (5, 9, 15, 21)
  | 1, 2 => (0, 2, 6, 13)
  | 1, 3 => (3, 8, 16, 11)
  | 1, 4 => (19, 23, 20, 22)
  | 1, 5 => (7, 14, 12, 17)
  | 2, 0 => (3, 9, 6, 23)
  | 2, 1 => (11, 17, 13, 18)
  | 2, 2 => (1, 5, 12, 20)
  | 2, 3 => (7, 15, 10, 19)
  | 2, 4 => (2, 14, 8, 4)
  | _, _ => (0, 21, 16, 22)

lemma turn6Cyc4_action : ∀ (a : Axis) (j : Fin 6) (idx : Fin 24),
    let q := turn6Cyc4 a j
    turnPerm (n := 6) a j 0 (orbit6 idx) = orbit6 (cyc4 q.1 q.2.1 q.2.2.1 q.2.2.2 idx) := by
  decide

lemma turn6Cyc4_distinct : ∀ (a : Axis) (j : Fin 6),
    let q := turn6Cyc4 a j
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 := by
  decide

/-- Exact sign of any generator `turnPerm a i k` restricted to any generic orbit `O_{r, s}`. -/
lemma sign_restrictOrbitRS_generator {n : ℕ} (hn : 6 ≤ n) (p : GenPair n)
    (a : Axis) (i : ↥(fixedFrameLayers n)) (k : Turn) :
    Equiv.Perm.sign (restrictOrbitRS hn p.2 (generator (a, i, k))) =
      if ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = i.1 then turnSign k else 1 := by
  by_cases hmem : ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = i.1
  · rw [if_pos hmem]
    rcases hmem with ⟨j, hj⟩
    set q := turn6Cyc4 a j
    have h0 : restrictOrbitRS hn p.2 (generator (a, i, 0)) = cyc4 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      apply Equiv.ext; intro idx
      apply orbitRS_injective hn p.2
      rw [← restrictOrbitRS_spec hn p.2]
      change turnPerm a i.1 0 (orbitRS hn p.1.1 p.1.2 idx) = _
      rw [← hj, turnPerm_apply, orbitRS, emb6Sticker_move_mem hn p.2]
      change emb6Sticker hn p.1.1 p.1.2 (turnPerm (n := 6) a j 0 (orbit6 idx)) = _
      rw [turn6Cyc4_action a j idx]
      rfl
    have hdist := turn6Cyc4_distinct a j
    have hs0 : Equiv.Perm.sign (restrictOrbitRS hn p.2 (generator (a, i, 0))) = -1 := by
      rw [h0]; exact cyc4_sign hdist.1 hdist.2.1 hdist.2.2
    have hpow : restrictOrbitRS hn p.2 (generator (a, i, k)) =
        restrictOrbitRS hn p.2 (generator (a, i, 0)) ^ (k.val + 1) := by
      have hgen_pow : generator (layers := fixedFrameLayers n) (a, i, k) =
          generator (a, i, 0) ^ (k.val + 1) := by
        have hlt := layerPow_turn a i k
        have hval : (((k.val + 1 : ℕ) : ZMod 4)).val = k.val + 1 := by
          fin_cases k <;> decide
        unfold layerPow at hlt
        rw [hval] at hlt
        exact hlt.symm
      rw [hgen_pow]
      exact map_pow (restrictOrbitRSHom hn p.2) _ _
    rw [hpow, map_pow, hs0]
    fin_cases k <;> decide
  · rw [if_neg hmem]
    have hid : restrictOrbitRS hn p.2 (generator (a, i, k)) = 1 := by
      apply Equiv.ext; intro idx
      apply orbitRS_injective hn p.2
      rw [← restrictOrbitRS_spec hn p.2]
      change turnPerm a i.1 k (orbitRS hn p.1.1 p.1.2 idx) = orbitRS hn p.1.1 p.1.2 idx
      rw [turnPerm_apply]
      apply emb6Sticker_move_notMem hn p.1.1 p.1.2 a i.1
      intro j hj
      exact hmem ⟨j, hj⟩
    rw [hid, map_one]

/-- Helper: every `Sticker 6` with magnitude set `{0, 1, 2}` lies in either `orbit6` or its
chiral twin `swap12 ∘ orbit6`. -/
lemma faceSticker6_mags_012 :
    ∀ f u v : Fin 6,
      ({coordMag (faceSticker6 f u v).1.1.1, coordMag (faceSticker6 f u v).1.1.2.1,
        coordMag (faceSticker6 f u v).1.1.2.2} : Finset ℕ) = {0, 1, 2} →
      (∃ idx : Fin 24, faceSticker6 f u v = orbit6 idx) ∨
      (∃ idx : Fin 24,
        (faceSticker6 f u v).1.1 =
          (swap12Fin6 (orbit6 idx).1.1.1, swap12Fin6 (orbit6 idx).1.1.2.1,
           swap12Fin6 (orbit6 idx).1.1.2.2) ∧
        (faceSticker6 f u v).1.2 = (orbit6 idx).1.2) := by
  decide

/- ### Fixed-Size Model Cube (`m0 = 4` for even `n`, `m0 = 5` for odd `n`) -/

def m0 (hasMid : Bool) : ℕ := if hasMid then 5 else 4

/-- `Fin.rev`-preserving embedding `Fin (m0 hasMid) → Fin n` for any inner depth `r : InnerMag n`. -/
def embModFin {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (r : InnerMag n) (j : Fin (m0 hasMid)) : Fin n :=
  match hasMid, j with
  | false, j =>
    match j.val with
    | 0 => ⟨0, by omega⟩
    | 1 => r.1
    | 2 => r.1.rev
    | _ => ⟨n - 1, by omega⟩
  | true, j =>
    match j.val with
    | 0 => ⟨0, by omega⟩
    | 1 => r.1
    | 2 => ⟨n / 2, by omega⟩
    | 3 => r.1.rev
    | _ => ⟨n - 1, by omega⟩

lemma embModFin_rev {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (r : InnerMag n) (j : Fin (m0 hasMid)) :
    embModFin hasMid hn hpar r j.rev = (embModFin hasMid hn hpar r j).rev := by
  cases hasMid
  · fin_cases j
    · apply Fin.ext; simp [embModFin, m0, Fin.val_rev]
    · simp [embModFin, m0]
    · simp [embModFin, m0]
    · apply Fin.ext; simp [embModFin, m0, Fin.val_rev]; omega
  · have hodd : n % 2 = 1 := hpar.mpr rfl
    fin_cases j
    · apply Fin.ext; simp [embModFin, m0, Fin.val_rev]
    · simp [embModFin, m0]
    · apply Fin.ext; simp [embModFin, m0, Fin.val_rev]; omega
    · simp [embModFin, m0]
    · apply Fin.ext; simp [embModFin, m0, Fin.val_rev]; omega

lemma embModFin_injective {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (r : InnerMag n) : Function.Injective (embModFin hasMid hn hpar r) := by
  have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
  cases hasMid
  · intro i j hij
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [embModFin, Fin.val_rev] at hv <;> first | rfl | omega
  · have hodd : n % 2 = 1 := hpar.mpr rfl
    intro i j hij
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [embModFin, Fin.val_rev] at hv <;> first | rfl | omega

lemma embModFin_fits {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (r : InnerMag n) (j : Fin (m0 hasMid)) (d : Fin 3) :
    Fits (embModFin hasMid hn hpar r j) d ↔ Fits j d := by
  have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
  cases hasMid
  · fin_cases j <;> fin_cases d <;> simp [Fits, embModFin, m0, Fin.val_rev] <;> omega
  · have hodd : n % 2 = 1 := hpar.mpr rfl
    fin_cases j <;> fin_cases d <;> simp [Fits, embModFin, m0, Fin.val_rev] <;> omega

def embModPos {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (r : InnerMag n) (p : Pos (m0 hasMid)) : Pos n :=
  (embModFin hasMid hn hpar r p.1, embModFin hasMid hn hpar r p.2.1, embModFin hasMid hn hpar r p.2.2)

lemma embModPos_rotate {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (r : InnerMag n) (a : Axis) (k : Turn) (p : Pos (m0 hasMid)) :
    embModPos hasMid hn hpar r (rotate a k p) = rotate a k (embModPos hasMid hn hpar r p) := by
  fin_cases a <;> fin_cases k <;> simp [embModPos, rotate, embModFin_rev]

def embModSticker {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (r : InnerMag n) (st : Sticker (m0 hasMid)) : Sticker n :=
  ⟨(embModPos hasMid hn hpar r st.1.1, st.1.2), by
    rcases st.2 with ⟨hnor, hx, hy, hz⟩
    exact ⟨hnor, (embModFin_fits hasMid hn hpar r _ _).2 hx,
      (embModFin_fits hasMid hn hpar r _ _).2 hy,
      (embModFin_fits hasMid hn hpar r _ _).2 hz⟩⟩

lemma embModSticker_rotate {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (r : InnerMag n) (a : Axis) (k : Turn)
    (st : Sticker (m0 hasMid)) :
    embModSticker hasMid hn hpar r (rotateSticker a k st) =
      rotateSticker a k (embModSticker hasMid hn hpar r st) := by
  apply Subtype.ext
  simp [embModSticker, rotateSticker, embModPos_rotate]

lemma embModSticker_coord {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (r : InnerMag n) (a : Axis) (st : Sticker (m0 hasMid)) :
    coord a (cubie (embModSticker hasMid hn hpar r st)) =
      embModFin hasMid hn hpar r (coord a (cubie st)) := by
  fin_cases a <;> rfl

lemma embModSticker_move_mem {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (r : InnerMag n) (a : Axis)
    (j : Fin (m0 hasMid)) (k : Turn) (st : Sticker (m0 hasMid)) :
    moveSticker a (embModFin hasMid hn hpar r j) k (embModSticker hasMid hn hpar r st) =
      embModSticker hasMid hn hpar r (moveSticker a j k st) := by
  by_cases h : coord a (cubie st) = j
  · have h' : coord a (cubie (embModSticker hasMid hn hpar r st)) =
        embModFin hasMid hn hpar r j := by
      rw [embModSticker_coord, h]
    rw [moveSticker_of_eq a _ k _ h', moveSticker_of_eq a j k st h, embModSticker_rotate]
  · have h' : coord a (cubie (embModSticker hasMid hn hpar r st)) ≠
        embModFin hasMid hn hpar r j := by
      rw [embModSticker_coord]; exact fun he => h (embModFin_injective hasMid hn hpar r he)
    rw [moveSticker_of_ne a _ k _ h', moveSticker_of_ne a j k st h]

lemma embModSticker_move_notMem {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (r : InnerMag n) (a : Axis)
    (i : Fin n) (hi : ∀ j : Fin (m0 hasMid), embModFin hasMid hn hpar r j ≠ i)
    (k : Turn) (st : Sticker (m0 hasMid)) :
    moveSticker a i k (embModSticker hasMid hn hpar r st) = embModSticker hasMid hn hpar r st := by
  apply moveSticker_of_ne
  rw [embModSticker_coord]
  exact hi (coord a (cubie st))

/-- Every non-generic sticker of `Sticker n` lies in the image of `embModSticker` for some `r : InnerMag n`. -/
lemma nonGeneric_mem_embModSticker {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (st : Sticker n)
    (hnot : ∀ p : GenPair n, ∀ idx : Fin 24, st ≠ orbitRS hn p.1.1 p.1.2 idx) :
    ∃ (r : InnerMag n) (st0 : Sticker (m0 hasMid)), embModSticker hasMid hn hpar r st0 = st := by
  -- Classify each coordinate i : Fin n: either outer/mid (not inner), or has a unique r : InnerMag n
  have hcoord_class : ∀ i : Fin n,
      (coordMag i = 0 ∨ 2 * i.val + 1 = n) ∨
      ∃ r : InnerMag n, i = r.1 ∨ i = r.1.rev := by
    intro i
    have hilt := i.isLt
    by_cases h0 : coordMag i = 0
    · exact Or.inl (Or.inl h0)
    · by_cases hm : 2 * i.val + 1 = n
      · exact Or.inl (Or.inr hm)
      · right
        by_cases hlt : 2 * i.val + 1 < n
        · have hi0 : 0 < i.val := by
            unfold coordMag at h0; simp only [Fin.val_rev] at h0; omega
          exact ⟨⟨i, hi0, hlt⟩, Or.inl rfl⟩
        · have hir0 : 0 < i.rev.val := by
            unfold coordMag at h0; simp only [Fin.val_rev] at h0 ⊢; omega
          have hirlt : 2 * i.rev.val + 1 < n := by simp only [Fin.val_rev]; omega
          exact ⟨⟨i.rev, hir0, hirlt⟩, Or.inr (by simp)⟩
  -- Helper: lift a single coordinate i into Fin (m0 hasMid) given that its inner mag (if any) equals r
  have hlift : ∀ (r : InnerMag n) (i : Fin n),
      (coordMag i = 0 ∨ 2 * i.val + 1 = n ∨ i = r.1 ∨ i = r.1.rev) →
      ∃ j : Fin (m0 hasMid), embModFin hasMid hn hpar r j = i := by
    intro r i hi
    have hilt := i.isLt
    rcases hi with h0 | hm | hr1 | hr2
    · unfold coordMag at h0; simp only [Fin.val_rev] at h0
      by_cases hi0 : i.val = 0
      · cases hasMid
        · refine ⟨⟨0, by decide⟩, Fin.ext ?_⟩; simp [embModFin, hi0]
        · refine ⟨⟨0, by decide⟩, Fin.ext ?_⟩; simp [embModFin, hi0]
      · have hilast : i.val = n - 1 := by omega
        cases hasMid
        · refine ⟨⟨3, by decide⟩, Fin.ext ?_⟩; simp [embModFin, hilast]
        · refine ⟨⟨4, by decide⟩, Fin.ext ?_⟩; simp [embModFin, hilast]
    · cases hasMid
      · exfalso
        have hne : ¬ (n % 2 = 1) := by intro h; exact absurd (hpar.mp h) (by decide)
        omega
      · refine ⟨⟨2, by decide⟩, Fin.ext ?_⟩
        simp [embModFin]; omega
    · subst hr1
      cases hasMid
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
    · subst hr2
      cases hasMid
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
  -- Helper: if all 3 coordinates of st belong to embModFin r, build st0
  have hbuild : ∀ (r : InnerMag n),
      (coordMag st.1.1.1 = 0 ∨ 2 * st.1.1.1.val + 1 = n ∨ st.1.1.1 = r.1 ∨ st.1.1.1 = r.1.rev) →
      (coordMag st.1.1.2.1 = 0 ∨ 2 * st.1.1.2.1.val + 1 = n ∨ st.1.1.2.1 = r.1 ∨ st.1.1.2.1 = r.1.rev) →
      (coordMag st.1.1.2.2 = 0 ∨ 2 * st.1.1.2.2.val + 1 = n ∨ st.1.1.2.2 = r.1 ∨ st.1.1.2.2 = r.1.rev) →
      ∃ st0 : Sticker (m0 hasMid), embModSticker hasMid hn hpar r st0 = st := by
    intro r hx hy hz
    obtain ⟨jx, hjx⟩ := hlift r st.1.1.1 hx
    obtain ⟨jy, hjy⟩ := hlift r st.1.1.2.1 hy
    obtain ⟨jz, hjz⟩ := hlift r st.1.1.2.2 hz
    refine ⟨⟨((jx, jy, jz), st.1.2), ?_⟩, ?_⟩
    · rcases st.2 with ⟨hnor, fx, fy, fz⟩
      exact ⟨hnor,
        (embModFin_fits hasMid hn hpar r jx _).1 (by rwa [hjx]),
        (embModFin_fits hasMid hn hpar r jy _).1 (by rwa [hjy]),
        (embModFin_fits hasMid hn hpar r jz _).1 (by rwa [hjz])⟩
    · apply Subtype.ext; apply Prod.ext
      · exact Prod.ext hjx (Prod.ext hjy hjz)
      · rfl
  -- Rule out two distinct inner magnitudes r ≠ s appearing among the 3 coordinates of st!
  have hno_two : ∀ (r s : InnerMag n), r ≠ s →
      r.1.val ∈ ({coordMag st.1.1.1, coordMag st.1.1.2.1, coordMag st.1.1.2.2} : Finset ℕ) →
      s.1.val ∈ ({coordMag st.1.1.1, coordMag st.1.1.2.1, coordMag st.1.1.2.2} : Finset ℕ) →
      False := by
    intro r s hrs hrM hsM
    let M : Finset ℕ := {coordMag st.1.1.1, coordMag st.1.1.2.1, coordMag st.1.1.2.2}
    have h0M : (0 : ℕ) ∈ M := sticker_has_outer st
    have hsub : ({0, r.1.val, s.1.val} : Finset ℕ) ⊆ M := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({0, r.1.val, s.1.val} : Finset ℕ).card = 3 := by
      have hr0 : (0 : ℕ) ≠ r.1.val := Nat.ne_of_lt r.2.1
      have hs0 : (0 : ℕ) ≠ s.1.val := Nat.ne_of_lt s.2.1
      have hrs_val : r.1.val ≠ s.1.val := fun h => hrs (Subtype.ext (Fin.ext h))
      rw [Finset.card_insert_of_notMem (by simp [hr0, hs0]),
        Finset.card_insert_of_notMem (by simp [hrs_val]), Finset.card_singleton]
    have hcardM : M.card ≤ 3 := by
      calc M.card ≤ ({coordMag st.1.1.2.1, coordMag st.1.1.2.2} : Finset ℕ).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({coordMag st.1.1.2.2} : Finset ℕ).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hMeq : M = {0, r.1.val, s.1.val} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hcoord6 : ∀ i : Fin n, coordMag i ∈ ({0, r.1.val, s.1.val} : Finset ℕ) →
        ∃ j : Fin 6, emb6Fin hn r s j = i := by
      intro i hi
      have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
      have hs1 := s.2.1; have hs2 := s.2.2; have hslt := s.1.isLt
      have hilt := i.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, coordMag, Fin.val_rev] at hi
      rcases hi with h0 | hr' | hs'
      · by_cases hi0 : i.val = 0
        · exact ⟨0, Fin.ext hi0.symm⟩
        · refine ⟨5, Fin.ext ?_⟩; dsimp [emb6Fin]; omega
      · by_cases hir : i.val = r.1.val
        · exact ⟨1, Fin.ext hir.symm⟩
        · refine ⟨4, Fin.ext ?_⟩; simp [emb6Fin, Fin.val_rev]; omega
      · by_cases his : i.val = s.1.val
        · exact ⟨2, Fin.ext his.symm⟩
        · refine ⟨3, Fin.ext ?_⟩; simp [emb6Fin, Fin.val_rev]; omega
    obtain ⟨jx, hjx⟩ := hcoord6 st.1.1.1 (by rw [← hMeq]; simp [M])
    obtain ⟨jy, hjy⟩ := hcoord6 st.1.1.2.1 (by rw [← hMeq]; simp [M])
    obtain ⟨jz, hjz⟩ := hcoord6 st.1.1.2.2 (by rw [← hMeq]; simp [M])
    let st6 : Sticker 6 := ⟨((jx, jy, jz), st.1.2), by
      rcases st.2 with ⟨hnor, fx, fy, fz⟩
      exact ⟨hnor,
        (emb6Fin_fits hn r s jx _).1 (by rwa [hjx]),
        (emb6Fin_fits hn r s jy _).1 (by rwa [hjy]),
        (emb6Fin_fits hn r s jz _).1 (by rwa [hjz])⟩⟩
    have hst6_eq : emb6Sticker hn r s st6 = st := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext hjx (Prod.ext hjy hjz)
      · rfl
    obtain ⟨f, u, v, hface⟩ := faceSticker6_surj st6
    have hm6 : ({coordMag (faceSticker6 f u v).1.1.1, coordMag (faceSticker6 f u v).1.1.2.1,
        coordMag (faceSticker6 f u v).1.1.2.2} : Finset ℕ) = {0, 1, 2} := by
      rw [hface]
      -- Each of 0, 1, 2 must appear since their images 0, r.val, s.val are distinct and equal M!
      have hsub6 : ∀ k : Fin 6, coordMag k ∈ ({0, 1, 2} : Finset ℕ) := by decide
      have hm_sub : ({coordMag st6.1.1.1, coordMag st6.1.1.2.1, coordMag st6.1.1.2.2} : Finset ℕ) ⊆
          {0, 1, 2} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hsub6 _
      have himg_eq : ({coordMag st6.1.1.1, coordMag st6.1.1.2.1, coordMag st6.1.1.2.2} : Finset ℕ).image
          (fun m => if m = 0 then 0 else if m = 1 then r.1.val else s.1.val) = M := by
        simp only [Finset.image_insert, Finset.image_singleton, M]
        rw [← emb6Fin_coordMag hn r s jx, ← emb6Fin_coordMag hn r s jy, ← emb6Fin_coordMag hn r s jz,
          hjx, hjy, hjz]
      have hcard_ge : 3 ≤ ({coordMag st6.1.1.1, coordMag st6.1.1.2.1, coordMag st6.1.1.2.2} : Finset ℕ).card := by
        calc 3 = M.card := by rw [hMeq, hcard3]
          _ ≤ _ := by rw [← himg_eq]; exact Finset.card_image_le
      exact Finset.eq_of_subset_of_card_le hm_sub (by simp; omega)
    rcases faceSticker6_mags_012 f u v hm6 with ⟨idx, hidx⟩ | ⟨idx, hpos, hnor⟩
    · apply hnot ⟨(r, s), hrs⟩ idx
      rw [← hst6_eq, ← hface, hidx]; rfl
    · apply hnot ⟨(s, r), hrs.symm⟩ idx
      have hswap : ∀ k : Fin 6, emb6Fin hn s r k = emb6Fin hn r s (swap12Fin6 k) := by
        intro k; fin_cases k <;> rfl
      rw [← hst6_eq, ← hface]
      apply Subtype.ext; apply Prod.ext
      · change emb6Pos hn r s (faceSticker6 f u v).1.1 = emb6Pos hn s r (orbit6 idx).1.1
        rw [hpos]
        simp [emb6Pos, hswap]
      · exact hnor
  -- Default inner magnitude r_def = 1 (exists since 6 ≤ n!)
  let r_def : InnerMag n := ⟨⟨1, by omega⟩, by simp, by simp; omega⟩
  have hmem_M_of_eq : ∀ (r : InnerMag n) (i : Fin n),
      (i = r.1 ∨ i = r.1.rev) → coordMag i = r.1.val := by
    intro r i hi
    rcases hi with rfl | rfl
    · exact innerMag_coordMag r
    · rw [coordMag_rev, innerMag_coordMag]
  rcases hcoord_class st.1.1.1 with hx | ⟨rx, hrx⟩
  · rcases hcoord_class st.1.1.2.1 with hy | ⟨ry, hry⟩
    · rcases hcoord_class st.1.1.2.2 with hz | ⟨rz, hrz⟩
      · obtain ⟨st0, hst0⟩ := hbuild r_def (hx.imp id Or.inl) (hy.imp id Or.inl) (hz.imp id Or.inl)
        exact ⟨r_def, st0, hst0⟩
      · obtain ⟨st0, hst0⟩ := hbuild rz (hx.imp id Or.inl) (hy.imp id Or.inl) (Or.inr (Or.inr hrz))
        exact ⟨rz, st0, hst0⟩
    · rcases hcoord_class st.1.1.2.2 with hz | ⟨rz, hrz⟩
      · obtain ⟨st0, hst0⟩ := hbuild ry (hx.imp id Or.inl) (Or.inr (Or.inr hry)) (hz.imp id Or.inl)
        exact ⟨ry, st0, hst0⟩
      · have hyz : ry = rz := by
          by_contra hne
          exact hno_two ry rz hne
            (by rw [← hmem_M_of_eq ry _ hry]; simp)
            (by rw [← hmem_M_of_eq rz _ hrz]; simp)
        subst hyz
        obtain ⟨st0, hst0⟩ := hbuild ry (hx.imp id Or.inl) (Or.inr (Or.inr hry)) (Or.inr (Or.inr hrz))
        exact ⟨ry, st0, hst0⟩
  · rcases hcoord_class st.1.1.2.1 with hy | ⟨ry, hry⟩
    · rcases hcoord_class st.1.1.2.2 with hz | ⟨rz, hrz⟩
      · obtain ⟨st0, hst0⟩ := hbuild rx (Or.inr (Or.inr hrx)) (hy.imp id Or.inl) (hz.imp id Or.inl)
        exact ⟨rx, st0, hst0⟩
      · have hxz : rx = rz := by
          by_contra hne
          exact hno_two rx rz hne
            (by rw [← hmem_M_of_eq rx _ hrx]; simp)
            (by rw [← hmem_M_of_eq rz _ hrz]; simp)
        subst hxz
        obtain ⟨st0, hst0⟩ := hbuild rx (Or.inr (Or.inr hrx)) (hy.imp id Or.inl) (Or.inr (Or.inr hrz))
        exact ⟨rx, st0, hst0⟩
    · have hxy : rx = ry := by
        by_contra hne
        exact hno_two rx ry hne
          (by rw [← hmem_M_of_eq rx _ hrx]; simp)
          (by rw [← hmem_M_of_eq ry _ hry]; simp)
      subst hxy
      rcases hcoord_class st.1.1.2.2 with hz | ⟨rz, hrz⟩
      · obtain ⟨st0, hst0⟩ := hbuild rx (Or.inr (Or.inr hrx)) (Or.inr (Or.inr hry)) (hz.imp id Or.inl)
        exact ⟨rx, st0, hst0⟩
      · have hxz : rx = rz := by
          by_contra hne
          exact hno_two rx rz hne
            (by rw [← hmem_M_of_eq rx _ hrx]; simp)
            (by rw [← hmem_M_of_eq rz _ hrz]; simp)
        subst hxz
        obtain ⟨st0, hst0⟩ := hbuild rx (Or.inr (Or.inr hrx)) (Or.inr (Or.inr hry)) (Or.inr (Or.inr hrz))
        exact ⟨rx, st0, hst0⟩

/- ### Finite Quotient Groups `BMod` and `HMod` and Simultaneous-Turn Collapse -/

abbrev OuterMove := Axis × Bool × Turn
abbrev InnerMove := Axis × Bool × Turn

def outerLayerMod (hasMid : Bool) (side : Bool) : Fin (m0 hasMid) :=
  match hasMid, side with
  | false, false => ⟨0, by decide⟩
  | false, true  => ⟨3, by decide⟩
  | true,  false => ⟨0, by decide⟩
  | true,  true  => ⟨4, by decide⟩

def innerLayerMod (hasMid : Bool) (side : Bool) : Fin (m0 hasMid) :=
  match hasMid, side with
  | false, false => ⟨1, by decide⟩
  | false, true  => ⟨2, by decide⟩
  | true,  false => ⟨1, by decide⟩
  | true,  true  => ⟨3, by decide⟩

def outerLayerN {n : ℕ} (hn : 6 ≤ n) (side : Bool) : ↥(fixedFrameLayers n) :=
  if side then ⟨⟨n - 1, by omega⟩, last_mem_fixedFrame (by omega)⟩
  else ⟨⟨0, by omega⟩, zero_mem_fixedFrame (by omega)⟩

def innerLayerN {n : ℕ} (r : InnerMag n) (side : Bool) : ↥(fixedFrameLayers n) :=
  if side then ⟨r.1.rev, innerMag_rev_mem_fixedFrame r⟩
  else ⟨r.1, innerMag_mem_fixedFrame r⟩

lemma embModFin_outerLayer {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (r : InnerMag n) (side : Bool) :
    embModFin hasMid hn hpar r (outerLayerMod hasMid side) = (outerLayerN hn side).1 := by
  cases hasMid <;> cases side <;> rfl

lemma embModFin_innerLayer {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (r : InnerMag n) (side : Bool) :
    embModFin hasMid hn hpar r (innerLayerMod hasMid side) = (innerLayerN r side).1 := by
  cases hasMid <;> cases side <;> rfl

abbrev ModAmbient (hasMid : Bool) := Equiv.Perm (Sticker (m0 hasMid)) × ℤˣ

def outerGenMod (hasMid : Bool) (om : OuterMove) : ModAmbient hasMid :=
  (turnPerm om.1 (outerLayerMod hasMid om.2.1) om.2.2, turnSign om.2.2)

def innerGenMod (hasMid : Bool) (im : InnerMove) : ModAmbient hasMid :=
  (turnPerm im.1 (innerLayerMod hasMid im.2.1) im.2.2, turnSign im.2.2)

noncomputable instance (hasMid : Bool) : Fintype (ModAmbient hasMid) := Fintype.ofFinite _

def BMod (hasMid : Bool) : Subgroup (ModAmbient hasMid) :=
  Subgroup.closure (Set.range (outerGenMod hasMid))

noncomputable instance (hasMid : Bool) : Fintype (BMod hasMid) := Fintype.ofFinite _

abbrev HAlpha (hasMid : Bool) := ↥(BMod hasMid) × InnerMove

def hGenMod (hasMid : Bool) (α : HAlpha hasMid) : ModAmbient hasMid :=
  α.1.1 * innerGenMod hasMid α.2 * α.1.1⁻¹

def HMod (hasMid : Bool) : Subgroup (ModAmbient hasMid) :=
  Subgroup.closure (Set.range (hGenMod hasMid))

lemma turnPerm_inv_eq {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) :
    (turnPerm a i k)⁻¹ = turnPerm a i k.rev :=
  Equiv.ext fun _ => rfl

lemma outerGenMod_inv (hasMid : Bool) (om : OuterMove) :
    (outerGenMod hasMid om)⁻¹ = outerGenMod hasMid (om.1, om.2.1, om.2.2.rev) := by
  apply Prod.ext
  · exact turnPerm_inv_eq om.1 (outerLayerMod hasMid om.2.1) om.2.2
  · simp [outerGenMod, turnSign_rev, Int.units_inv_eq_self]

lemma innerGenMod_inv (hasMid : Bool) (im : InnerMove) :
    (innerGenMod hasMid im)⁻¹ = innerGenMod hasMid (im.1, im.2.1, im.2.2.rev) := by
  apply Prod.ext
  · exact turnPerm_inv_eq im.1 (innerLayerMod hasMid im.2.1) im.2.2
  · simp [innerGenMod, turnSign_rev, Int.units_inv_eq_self]

lemma hGenMod_inv (hasMid : Bool) (α : HAlpha hasMid) :
    (hGenMod hasMid α)⁻¹ = hGenMod hasMid (α.1, (α.2.1, α.2.2.1, α.2.2.2.rev)) := by
  unfold hGenMod
  rw [mul_inv_rev, mul_inv_rev, inv_inv, innerGenMod_inv, mul_assoc]

lemma BMod_conj_HMod (hasMid : Bool) {b u : ModAmbient hasMid}
    (hb : b ∈ BMod hasMid) (hu : u ∈ HMod hasMid) :
    b * u * b⁻¹ ∈ HMod hasMid := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨b', im⟩, rfl⟩
    have hbb' : b * b'.1 ∈ BMod hasMid := (BMod hasMid).mul_mem hb b'.2
    have heq : b * hGenMod hasMid (b', im) * b⁻¹ = hGenMod hasMid (⟨b * b'.1, hbb'⟩, im) := by
      unfold hGenMod; group
    rw [heq]
    exact Subgroup.subset_closure ⟨(⟨b * b'.1, hbb'⟩, im), rfl⟩
  | one => simp [(HMod hasMid).one_mem]
  | mul x y _ _ ihx ihy =>
    have heq : b * (x * y) * b⁻¹ = (b * x * b⁻¹) * (b * y * b⁻¹) := by group
    rw [heq]; exact (HMod hasMid).mul_mem ihx ihy
  | inv x _ ihx =>
    have heq : b * x⁻¹ * b⁻¹ = (b * x * b⁻¹)⁻¹ := by group
    rw [heq]; exact (HMod hasMid).inv_mem ihx

lemma exists_BMod_words (hasMid : Bool) :
    ∃ (L_B : ℕ) (wordB : ↥(BMod hasMid) → List OuterMove),
      ∀ b : ↥(BMod hasMid),
        (wordB b).length ≤ L_B ∧ b.1 = ((wordB b).map (outerGenMod hasMid)).prod := by
  classical
  have hex : ∀ b : ↥(BMod hasMid), ∃ l : List OuterMove,
      b.1 = (l.map (outerGenMod hasMid)).prod := by
    rintro ⟨b, hb⟩
    induction hb using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨om, rfl⟩
      exact ⟨[om], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨lx, rfl⟩
      rcases ihy with ⟨ly, rfl⟩
      exact ⟨lx ++ ly, by simp⟩
    | inv x _ ihx =>
      rcases ihx with ⟨lx, rfl⟩
      refine ⟨lx.reverse.map (fun om => (om.1, om.2.1, om.2.2.rev)), ?_⟩
      have hrev : ∀ l : List OuterMove,
          (l.map (outerGenMod hasMid)).prod⁻¹ =
            ((l.reverse.map fun om => (om.1, om.2.1, om.2.2.rev)).map (outerGenMod hasMid)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons om t iht =>
          simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
            List.map_append, List.prod_append, iht, outerGenMod_inv]
          simp
      exact hrev lx
  let wordB : ↥(BMod hasMid) → List OuterMove := fun b => (hex b).choose
  let L_B : ℕ := (Finset.univ : Finset ↥(BMod hasMid)).sup fun b => (wordB b).length
  exact ⟨L_B, wordB, fun b => ⟨Finset.le_sup (f := fun x => (wordB x).length) (Finset.mem_univ b),
    (hex b).choose_spec⟩⟩

lemma exists_HMod_schedule (hasMid : Bool) :
    ∃ (L_H : ℕ) (schedH : Fin L_H → HAlpha hasMid),
      ∀ u : ↥(HMod hasMid), ∃ e : Fin L_H → Bool,
        u.1 = (List.ofFn fun t : Fin L_H => if e t then hGenMod hasMid (schedH t) else 1).prod := by
  classical
  have hgen : ∀ u ∈ HMod hasMid, ∃ l : List (HAlpha hasMid), u = (l.map (hGenMod hasMid)).prod := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨α, rfl⟩
      exact ⟨[α], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨lx, rfl⟩
      rcases ihy with ⟨ly, rfl⟩
      exact ⟨lx ++ ly, by simp⟩
    | inv x _ ihx =>
      rcases ihx with ⟨lx, rfl⟩
      refine ⟨lx.reverse.map (fun α => (α.1, (α.2.1, α.2.2.1, α.2.2.2.rev))), ?_⟩
      have hrev : ∀ l : List (HAlpha hasMid),
          (l.map (hGenMod hasMid)).prod⁻¹ =
            ((l.reverse.map fun α => (α.1, (α.2.1, α.2.2.1, α.2.2.2.rev))).map (hGenMod hasMid)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons α t iht =>
          simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
            List.map_append, List.prod_append, iht, hGenMod_inv]
          simp
      exact hrev lx
  obtain ⟨L_H, schedH, hsched⟩ := exists_finite_schedule (hGenMod hasMid) (HMod hasMid) hgen
  exact ⟨L_H, schedH, fun u => hsched u.1 u.2⟩

/-- Convert an `OuterMove` into a single-layer `SimStep` on `fixedFrameLayers n`. -/
def outerMoveStep {n : ℕ} (hn : 6 ≤ n) (om : OuterMove) : SimStep (fixedFrameLayers n) :=
  (om.1, Pi.single (outerLayerN hn om.2.1) ((om.2.2.val + 1 : ℕ) : ZMod 4))

def outerWordToSim {n : ℕ} (hn : 6 ≤ n) (w : List OuterMove) : SimWord (fixedFrameLayers n) :=
  w.map (outerMoveStep hn)

def invOuterWord (w : List OuterMove) : List OuterMove :=
  w.reverse.map fun om => (om.1, om.2.1, om.2.2.rev)

lemma evalSimWord_outerMoveStep {n : ℕ} (hn : 6 ≤ n) (om : OuterMove) :
    simTurn (outerMoveStep hn om).1 (outerMoveStep hn om).2 =
      generator (om.1, outerLayerN hn om.2.1, om.2.2) := by
  dsimp [outerMoveStep]
  rw [simTurn_single, layerPow_turn]

lemma evalSimWord_outerWordToSim_inv {n : ℕ} (hn : 6 ≤ n) (w : List OuterMove) :
    evalSimWord (outerWordToSim hn (invOuterWord w)) = (evalSimWord (outerWordToSim hn w))⁻¹ := by
  induction w with
  | nil => simp [invOuterWord, outerWordToSim, evalSimWord]
  | cons om t ih =>
    have hcons : evalSimWord (outerWordToSim hn (om :: t)) =
        generator (om.1, outerLayerN hn om.2.1, om.2.2) *
          evalSimWord (outerWordToSim hn t) := by
      simp only [outerWordToSim, evalSimWord, List.map_cons, List.prod_cons,
        evalSimWord_outerMoveStep]
    have hrev : invOuterWord (om :: t) = invOuterWord t ++ [(om.1, om.2.1, om.2.2.rev)] := by
      simp [invOuterWord]
    rw [hrev, outerWordToSim, List.map_append, evalSimWord, List.map_append, List.prod_append]
    change evalSimWord (outerWordToSim hn (invOuterWord t)) *
        (simTurn (outerMoveStep hn (om.1, om.2.1, om.2.2.rev)).1
          (outerMoveStep hn (om.1, om.2.1, om.2.2.rev)).2 * 1) = _
    rw [mul_one, evalSimWord_outerMoveStep, ih, hcons, mul_inv_rev]
    congr 1
    apply Subtype.ext
    exact (turnPerm_inv_eq om.1 (outerLayerN hn om.2.1).1 om.2.2).symm

/-- Action of `evalSimWord (outerWordToSim hn w)` on `embModSticker` and on `sign (restrictOrbitRS)`. -/
lemma outerWordToSim_action {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (w : List OuterMove) :
    let m : ModAmbient hasMid := (w.map (outerGenMod hasMid)).prod
    (∀ (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
      (evalSimWord (outerWordToSim hn w)).val (embModSticker hasMid hn hpar r st0) =
        embModSticker hasMid hn hpar r (m.1 st0)) ∧
    (∀ p : GenPair n,
      Equiv.Perm.sign (restrictOrbitRS hn p.2 (evalSimWord (outerWordToSim hn w))) = m.2) := by
  induction w with
  | nil =>
    refine ⟨fun r st0 => by simp [outerWordToSim, evalSimWord],
      fun p => by simp [outerWordToSim, evalSimWord, restrictOrbitRS_one]⟩
  | cons om t ih =>
    have hcons : evalSimWord (outerWordToSim hn (om :: t)) =
        generator (om.1, outerLayerN hn om.2.1, om.2.2) *
          evalSimWord (outerWordToSim hn t) := by
      simp only [outerWordToSim, evalSimWord, List.map_cons, List.prod_cons,
        evalSimWord_outerMoveStep]
    refine ⟨fun r st0 => ?_, fun p => ?_⟩
    · rw [hcons, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, ih.1 r st0]
      change moveSticker om.1 (outerLayerN hn om.2.1).1 om.2.2 _ = _
      rw [← embModFin_outerLayer hasMid hn hpar r om.2.1, embModSticker_move_mem]
      rfl
    · rw [hcons, restrictOrbitRS_mul, map_mul, ih.2 p]
      have hsign := sign_restrictOrbitRS_generator hn p om.1 (outerLayerN hn om.2.1) om.2.2
      have hmem : ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = (outerLayerN hn om.2.1).1 := by
        cases om.2.1
        · exact ⟨0, rfl⟩
        · exact ⟨5, rfl⟩
      rw [if_pos hmem] at hsign
      rw [hsign]
      rfl

/-- Quotient decomposition of EVERY `g ∈ cubeGroup (fixedFrameLayers n)` via `Subgroup.closure_induction`. -/
lemma quotient_decomp {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n) (hpar : n % 2 = 1 ↔ hasMid = true)
    (g : cubeGroup (fixedFrameLayers n)) :
    ∃ (b₀ : ↥(BMod hasMid)) (u : InnerMag n → ↥(HMod hasMid)),
      (∀ (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
        g.val (embModSticker hasMid hn hpar r st0) =
          embModSticker hasMid hn hpar r (((u r).1.1 * b₀.1.1) st0)) ∧
      (∀ p : GenPair n,
        Equiv.Perm.sign (restrictOrbitRS hn p.2 g) = b₀.1.2 * (u p.1.1).1.2 * (u p.1.2).1.2) := by
  have hcl : ∀ (x : Equiv.Perm (Sticker n)) (hx : x ∈ cubeGroup (fixedFrameLayers n)),
      ∃ (b₀ : ↥(BMod hasMid)) (u : InnerMag n → ↥(HMod hasMid)),
        (∀ (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
          x (embModSticker hasMid hn hpar r st0) =
            embModSticker hasMid hn hpar r (((u r).1.1 * b₀.1.1) st0)) ∧
        (∀ p : GenPair n,
          Equiv.Perm.sign (restrictOrbitRS hn p.2 ⟨x, hx⟩) =
            b₀.1.2 * (u p.1.1).1.2 * (u p.1.2).1.2) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx_gen =>
      rcases hx_gen with ⟨⟨a, i, k⟩, rfl⟩
      have hi_mem := i.2
      simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      have hilt := i.1.isLt
      -- Either i is outer (0 or n-1) or inner (r₀ or r₀.rev)
      by_cases hi0 : i.1.val = 0
      · let b : ↥(BMod hasMid) := ⟨outerGenMod hasMid (a, false, k),
          Subgroup.subset_closure ⟨(a, false, k), rfl⟩⟩
        refine ⟨b, fun _ => 1, ?_, ?_⟩
        · intro r st0
          have hi_eq : i.1 = embModFin hasMid hn hpar r (outerLayerMod hasMid false) := by
            rw [embModFin_outerLayer]; exact Fin.ext hi0
          change moveSticker a i.1 k _ = _
          rw [hi_eq, embModSticker_move_mem]
          simp [b, outerGenMod, turnPerm_apply]
        · intro p
          have hsign := sign_restrictOrbitRS_generator hn p a i k
          have hmem : ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = i.1 := ⟨0, Fin.ext hi0.symm⟩
          rw [if_pos hmem] at hsign
          have hsub : (⟨generatorPerm (a, i, k), Subgroup.subset_closure ⟨(a, i, k), rfl⟩⟩ :
              cubeGroup (fixedFrameLayers n)) = generator (a, i, k) := rfl
          rw [hsub]
          simpa [b, outerGenMod] using hsign
      · by_cases hilast : i.1.val = n - 1
        · let b : ↥(BMod hasMid) := ⟨outerGenMod hasMid (a, true, k),
            Subgroup.subset_closure ⟨(a, true, k), rfl⟩⟩
          refine ⟨b, fun _ => 1, ?_, ?_⟩
          · intro r st0
            have hi_eq : i.1 = embModFin hasMid hn hpar r (outerLayerMod hasMid true) := by
              rw [embModFin_outerLayer]; exact Fin.ext hilast
            change moveSticker a i.1 k _ = _
            rw [hi_eq, embModSticker_move_mem]
            simp [b, outerGenMod, turnPerm_apply]
          · intro p
            have hsign := sign_restrictOrbitRS_generator hn p a i k
            have hmem : ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = i.1 := ⟨5, Fin.ext hilast.symm⟩
            rw [if_pos hmem] at hsign
            have hsub : (⟨generatorPerm (a, i, k), Subgroup.subset_closure ⟨(a, i, k), rfl⟩⟩ :
                cubeGroup (fixedFrameLayers n)) = generator (a, i, k) := rfl
            rw [hsub]
            simpa [b, outerGenMod] using hsign
        · -- Inner layer! Find unique r₀ : InnerMag n and side : Bool with i.1 = (innerLayerN r₀ side).1
          have hinner : ∃ (r₀ : InnerMag n) (side : Bool), i.1 = (innerLayerN r₀ side).1 := by
            by_cases hlt : 2 * i.1.val + 1 < n
            · exact ⟨⟨i.1, by omega, hlt⟩, false, rfl⟩
            · refine ⟨⟨i.1.rev, by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega⟩, true, ?_⟩
              simp [innerLayerN]
          obtain ⟨r₀, side, hi_eq⟩ := hinner
          let h0 : ↥(HMod hasMid) := ⟨hGenMod hasMid (1, (a, side, k)),
            Subgroup.subset_closure ⟨(1, (a, side, k)), rfl⟩⟩
          refine ⟨1, fun r => if r = r₀ then h0 else 1, ?_, ?_⟩
          · intro r st0
            by_cases hrr : r = r₀
            · subst hrr
              have hi_mod : i.1 = embModFin hasMid hn hpar r (innerLayerMod hasMid side) := by
                rw [embModFin_innerLayer]; exact hi_eq
              change moveSticker a i.1 k _ = _
              rw [hi_mod, embModSticker_move_mem]
              simp [h0, hGenMod, innerGenMod, turnPerm_apply]
            · simp only [if_neg hrr, Subgroup.coe_one, Prod.fst_one, mul_one, Equiv.Perm.coe_one,
                id_eq]
              change moveSticker a i.1 k _ = _
              apply embModSticker_move_notMem
              intro j hj
              have hv := congrArg Fin.val (hj.trans hi_eq)
              have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
              have hr01 := r₀.2.1; have hr02 := r₀.2.2; have hr0lt := r₀.1.isLt
              have hne_val : r.1.val ≠ r₀.1.val := fun h => hrr (Subtype.ext (Fin.ext h))
              cases hasMid
              · cases side <;> fin_cases j <;> simp [embModFin, innerLayerN, Fin.val_rev] at hv <;> omega
              · have hodd : n % 2 = 1 := hpar.mpr rfl
                cases side <;> fin_cases j <;> simp [embModFin, innerLayerN, Fin.val_rev] at hv <;> omega
          · intro p
            have hsign := sign_restrictOrbitRS_generator hn p a i k
            have hmem_iff : (∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = i.1) ↔
                (p.1.1 = r₀ ∨ p.1.2 = r₀) := by
              constructor
              · rintro ⟨j, hj⟩
                have hv := congrArg Fin.val (hj.trans hi_eq)
                have h1 := p.1.1.2.1; have h2 := p.1.1.2.2; have hl1 := p.1.1.1.isLt
                have h3 := p.1.2.2.1; have h4 := p.1.2.2.2; have hl2 := p.1.2.1.isLt
                have hr01 := r₀.2.1; have hr02 := r₀.2.2; have hr0lt := r₀.1.isLt
                cases side <;> fin_cases j <;>
                  simp [emb6Fin, innerLayerN, Fin.val_rev] at hv <;>
                  first | omega | (left; exact Subtype.ext (Fin.ext (by omega))) |
                    (right; exact Subtype.ext (Fin.ext (by omega)))
              · rintro (h1 | h2)
                · rw [h1, hi_eq]
                  cases side
                  · exact ⟨1, rfl⟩
                  · exact ⟨4, rfl⟩
                · rw [h2, hi_eq]
                  cases side
                  · exact ⟨2, rfl⟩
                  · exact ⟨3, rfl⟩
            have hsub : (⟨generatorPerm (a, i, k), Subgroup.subset_closure ⟨(a, i, k), rfl⟩⟩ :
                cubeGroup (fixedFrameLayers n)) = generator (a, i, k) := rfl
            rw [hsub]
            by_cases hp1 : p.1.1 = r₀
            · have hp2 : p.1.2 ≠ r₀ := fun h => p.2 (hp1.trans h.symm)
              rw [if_pos (hmem_iff.mpr (Or.inl hp1))] at hsign
              simpa [hp1, hp2, h0, hGenMod, innerGenMod] using hsign
            · by_cases hp2 : p.1.2 = r₀
              · rw [if_pos (hmem_iff.mpr (Or.inr hp2))] at hsign
                simpa [hp1, hp2, h0, hGenMod, innerGenMod] using hsign
              · rw [if_neg (fun h => by rcases hmem_iff.mp h with h1 | h2; exact hp1 h1; exact hp2 h2)] at hsign
                simpa [hp1, hp2] using hsign
    | one =>
      refine ⟨1, fun _ => 1, fun r st0 => by simp, fun p => by
        change Equiv.Perm.sign (restrictOrbitRS hn p.2 1) = _
        rw [restrictOrbitRS_one, map_one]; simp⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨b₁, u₁, hact₁, hsign₁⟩ := ihx
      obtain ⟨b₂, u₂, hact₂, hsign₂⟩ := ihy
      refine ⟨b₁ * b₂,
        fun r => ⟨(u₁ r).1 * (b₁.1 * (u₂ r).1 * b₁.1⁻¹),
          (HMod hasMid).mul_mem (u₁ r).2 (BMod_conj_HMod hasMid b₁.2 (u₂ r).2)⟩, ?_, ?_⟩
      · intro r st0
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, hact₂ r st0, hact₁ r]
        congr 1
        have hperm : ((u₁ r).1.1 * (b₁.1.1 * (u₂ r).1.1 * b₁.1.1⁻¹)) * (b₁.1.1 * b₂.1.1) =
            ((u₁ r).1.1 * b₁.1.1) * ((u₂ r).1.1 * b₂.1.1) := by group
        change ((u₁ r).1.1 * b₁.1.1) (((u₂ r).1.1 * b₂.1.1) st0) =
          (((u₁ r).1.1 * (b₁.1.1 * (u₂ r).1.1 * b₁.1.1⁻¹)) * (b₁.1.1 * b₂.1.1)) st0
        rw [hperm]; rfl
      · intro p
        have hmul_sub : (⟨x * y, (cubeGroup (fixedFrameLayers n)).mul_mem hx hy⟩ :
            cubeGroup (fixedFrameLayers n)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [hmul_sub, restrictOrbitRS_mul, map_mul, hsign₁ p, hsign₂ p]
        change (b₁.1.2 * (u₁ p.1.1).1.2 * (u₁ p.1.2).1.2) *
            (b₂.1.2 * (u₂ p.1.1).1.2 * (u₂ p.1.2).1.2) =
          (b₁.1.2 * b₂.1.2) * ((u₁ p.1.1).1.2 * (b₁.1.2 * (u₂ p.1.1).1.2 * b₁.1.2⁻¹)) *
            ((u₁ p.1.2).1.2 * (b₁.1.2 * (u₂ p.1.2).1.2 * b₁.1.2⁻¹))
        have hcc : ∀ z : ℤˣ, b₁.1.2 * z * b₁.1.2⁻¹ = z := fun z => by
          rw [mul_comm b₁.1.2 z, mul_assoc, mul_inv_cancel, mul_one]
        rw [hcc, hcc]
        ac_rfl
    | inv x hx ihx =>
      obtain ⟨b₀, u, hact, hsign⟩ := ihx
      refine ⟨b₀⁻¹,
        fun r => ⟨b₀.1⁻¹ * (u r).1⁻¹ * b₀.1,
          BMod_conj_HMod hasMid ((BMod hasMid).inv_mem b₀.2) ((HMod hasMid).inv_mem (u r).2)⟩,
        ?_, ?_⟩
      · intro r st0
        apply x.injective
        have hxx : x (x⁻¹ (embModSticker hasMid hn hpar r st0)) =
            embModSticker hasMid hn hpar r st0 := Equiv.apply_symm_apply x _
        rw [hxx, hact r]
        congr 1
        have hperm : ((u r).1.1 * b₀.1.1) * ((b₀.1.1⁻¹ * (u r).1.1⁻¹ * b₀.1.1) * b₀.1.1⁻¹) = 1 := by
          group
        symm
        change ((u r).1.1 * b₀.1.1) (((b₀.1.1⁻¹ * (u r).1.1⁻¹ * b₀.1.1) * b₀.1.1⁻¹) st0) = st0
        have hst0 := congrArg (fun p : Equiv.Perm (Sticker (m0 hasMid)) => p st0) hperm
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq] at hst0
        exact hst0
      · intro p
        have hinv_sub : (⟨x⁻¹, (cubeGroup (fixedFrameLayers n)).inv_mem hx⟩ :
            cubeGroup (fixedFrameLayers n)) = (⟨x, hx⟩ : cubeGroup (fixedFrameLayers n))⁻¹ := rfl
        rw [hinv_sub, show restrictOrbitRS hn p.2 (⟨x, hx⟩ : cubeGroup (fixedFrameLayers n))⁻¹ =
            (restrictOrbitRS hn p.2 ⟨x, hx⟩)⁻¹ from map_inv (restrictOrbitRSHom hn p.2) _,
          map_inv, hsign p]
        change (b₀.1.2 * (u p.1.1).1.2 * (u p.1.2).1.2)⁻¹ =
          b₀.1.2⁻¹ * (b₀.1.2⁻¹ * (u p.1.1).1.2⁻¹ * b₀.1.2) *
            (b₀.1.2⁻¹ * (u p.1.2).1.2⁻¹ * b₀.1.2)
        have hcc : ∀ z : ℤˣ, b₀.1.2⁻¹ * z * b₀.1.2 = z := fun z => by
          rw [mul_comm b₀.1.2⁻¹ z, mul_assoc, inv_mul_cancel, mul_one]
        rw [hcc, hcc, mul_inv_rev, mul_inv_rev]
        ac_rfl
  exact hcl g.1 g.2

/-- Simultaneous inner turn across all depths `r ∈ InnerMag n` with `mask r = true`, applying
the same `InnerMove` `im = (a, side, k)`. -/
def innerSimStep {n : ℕ} (im : InnerMove) (mask : InnerMag n → Bool) :
    SimStep (fixedFrameLayers n) :=
  (im.1, fun i =>
    if ∃ r : InnerMag n, mask r = true ∧ (innerLayerN r im.2.1).1 = i.1 then
      ((im.2.2.val + 1 : ℕ) : ZMod 4)
    else 0)

lemma innerSimStep_action {n : ℕ} (hasMid : Bool) (hn : 6 ≤ n)
    (hpar : n % 2 = 1 ↔ hasMid = true) (im : InnerMove) (mask : InnerMag n → Bool) :
    let g := simTurn (innerSimStep im mask).1 (innerSimStep im mask).2
    (∀ (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
      g.val (embModSticker hasMid hn hpar r st0) =
        embModSticker hasMid hn hpar r (if mask r then (innerGenMod hasMid im).1 st0 else st0)) ∧
    (∀ p : GenPair n,
      Equiv.Perm.sign (restrictOrbitRS hn p.2 g) =
        (if mask p.1.1 then (innerGenMod hasMid im).2 else 1) *
        (if mask p.1.2 then (innerGenMod hasMid im).2 else 1)) := by
  dsimp only
  set g := simTurn (innerSimStep im mask).1 (innerSimStep im mask).2
  refine ⟨?_, ?_⟩
  · intro r st0
    dsimp [g, innerSimStep]
    rw [simTurn_apply_sticker]
    by_cases hcoord : coord im.1 (cubie (embModSticker hasMid hn hpar r st0)) ∈ fixedFrameLayers n
    · rw [dif_pos hcoord]
      have hiff : (∃ r' : InnerMag n, mask r' = true ∧
          (innerLayerN r' im.2.1).1 = coord im.1 (cubie (embModSticker hasMid hn hpar r st0))) ↔
          (mask r = true ∧ coord im.1 (cubie st0) = innerLayerMod hasMid im.2.1) := by
        rw [embModSticker_coord]
        constructor
        · rintro ⟨r', hmr', heq⟩
          have hv := congrArg Fin.val heq
          have hr1 := r.2.1; have hr2 := r.2.2; have hrlt := r.1.isLt
          have hr'1 := r'.2.1; have hr'2 := r'.2.2; have hr'lt := r'.1.isLt
          generalize hj : coord im.1 (cubie st0) = j at hv ⊢
          cases hasMid
          · cases hsd : im.2.1 <;> fin_cases j <;>
              simp [embModFin, innerLayerN, innerLayerMod, Fin.val_rev, hsd] at hv ⊢ <;>
              first | omega |
                (have hrr : r' = r := Subtype.ext (Fin.ext (by omega)); subst hrr; exact hmr')
          · have hodd : n % 2 = 1 := hpar.mpr rfl
            cases hsd : im.2.1 <;> fin_cases j <;>
              simp [embModFin, innerLayerN, innerLayerMod, Fin.val_rev, hsd] at hv ⊢ <;>
              first | omega |
                (have hrr : r' = r := Subtype.ext (Fin.ext (by omega)); subst hrr; exact hmr')
        · rintro ⟨hmr, hj⟩
          refine ⟨r, hmr, ?_⟩
          rw [hj, embModFin_innerLayer]
      by_cases hcond : mask r = true ∧ coord im.1 (cubie st0) = innerLayerMod hasMid im.2.1
      · rw [if_pos (hiff.mpr hcond), layerPow_turn, if_pos hcond.1]
        change moveSticker im.1 (coord im.1 (cubie (embModSticker hasMid hn hpar r st0))) im.2.2 _ = _
        rw [moveSticker_of_eq im.1 _ im.2.2 _ rfl, ← embModSticker_rotate]
        congr 1
        exact (moveSticker_of_eq im.1 (innerLayerMod hasMid im.2.1) im.2.2 st0 hcond.2).symm
      · rw [if_neg (fun h => hcond (hiff.mp h)), layerPow_zero]
        change embModSticker hasMid hn hpar r st0 = _
        by_cases hmr : mask r = true
        · have hjne : coord im.1 (cubie st0) ≠ innerLayerMod hasMid im.2.1 :=
            fun hj => hcond ⟨hmr, hj⟩
          rw [if_pos hmr]
          congr 1
          exact (moveSticker_of_ne im.1 (innerLayerMod hasMid im.2.1) im.2.2 st0 hjne).symm
        · simp [hmr]
    · rw [dif_neg hcoord]
      by_cases hmr : mask r = true
      · rw [if_pos hmr]
        have hjne : coord im.1 (cubie st0) ≠ innerLayerMod hasMid im.2.1 := by
          intro hj
          apply hcoord
          rw [embModSticker_coord, hj, embModFin_innerLayer]
          exact (innerLayerN r im.2.1).2
        congr 1
        exact (moveSticker_of_ne im.1 (innerLayerMod hasMid im.2.1) im.2.2 st0 hjne).symm
      · simp [hmr]
  · intro p
    -- Write g = simTurnOn im.1 Finset.univ k as product of layerPows; only innerLayerN p.1.1 and p.1.2 contribute!
    have hsign_on : ∀ T : Finset ↥(fixedFrameLayers n),
        Equiv.Perm.sign (restrictOrbitRS hn p.2 (simTurnOn im.1 T (innerSimStep im mask).2)) =
          ∏ i ∈ T, Equiv.Perm.sign (restrictOrbitRS hn p.2
            (layerPow im.1 i ((innerSimStep im mask).2 i))) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [simTurnOn_empty, restrictOrbitRS_one, map_one, Finset.prod_empty]
      | insert j T hj ih =>
        rw [simTurnOn_insert _ _ _ hj, restrictOrbitRS_mul, map_mul, ih,
          Finset.prod_insert hj]
    change Equiv.Perm.sign (restrictOrbitRS hn p.2 (simTurnOn im.1 Finset.univ (innerSimStep im mask).2)) = _
    rw [hsign_on]
    set i₁ : ↥(fixedFrameLayers n) := innerLayerN p.1.1 im.2.1
    set i₂ : ↥(fixedFrameLayers n) := innerLayerN p.1.2 im.2.1
    have hi12 : i₁ ≠ i₂ := by
      intro heq
      have hv := congrArg (fun x : ↥(fixedFrameLayers n) => x.1.val) heq
      have h1 := p.1.1.2.1; have h2 := p.1.1.2.2; have hl1 := p.1.1.1.isLt
      have h3 := p.1.2.2.1; have h4 := p.1.2.2.2; have hl2 := p.1.2.1.isLt
      apply p.2
      cases hsd : im.2.1 <;> simp [i₁, i₂, innerLayerN, Fin.val_rev, hsd] at hv
      · exact Subtype.ext (Fin.ext hv)
      · exact Subtype.ext (Fin.ext (by omega))
    have hother : ∀ i : ↥(fixedFrameLayers n), i ≠ i₁ → i ≠ i₂ →
        Equiv.Perm.sign (restrictOrbitRS hn p.2
          (layerPow im.1 i ((innerSimStep im mask).2 i))) = 1 := by
      intro i hi1 hi2
      dsimp [innerSimStep]
      split_ifs with hex
      · rw [layerPow_turn, sign_restrictOrbitRS_generator]
        rw [if_neg]
        rintro ⟨j, hj⟩
        rcases hex with ⟨r', _, hr'eq⟩
        have hv := congrArg Fin.val (hj.trans hr'eq.symm)
        have h1 := p.1.1.2.1; have h2 := p.1.1.2.2; have hl1 := p.1.1.1.isLt
        have h3 := p.1.2.2.1; have h4 := p.1.2.2.2; have hl2 := p.1.2.1.isLt
        have hr'1 := r'.2.1; have hr'2 := r'.2.2; have hr'lt := r'.1.isLt
        cases hsd : im.2.1 <;> fin_cases j <;>
          simp [emb6Fin, innerLayerN, Fin.val_rev, hsd] at hv <;>
          first | omega |
            (have hr'p : r' = p.1.1 := Subtype.ext (Fin.ext (by omega))
             exact hi1 (Subtype.ext (hr'eq.symm.trans (by simp [i₁, hr'p])))) |
            (have hr'p : r' = p.1.2 := Subtype.ext (Fin.ext (by omega))
             exact hi2 (Subtype.ext (hr'eq.symm.trans (by simp [i₂, hr'p]))))
      · rw [layerPow_zero, restrictOrbitRS_one, map_one]
    have hprod_two : ∏ i : ↥(fixedFrameLayers n),
        Equiv.Perm.sign (restrictOrbitRS hn p.2
          (layerPow im.1 i ((innerSimStep im mask).2 i))) =
        Equiv.Perm.sign (restrictOrbitRS hn p.2
          (layerPow im.1 i₁ ((innerSimStep im mask).2 i₁))) *
        Equiv.Perm.sign (restrictOrbitRS hn p.2
          (layerPow im.1 i₂ ((innerSimStep im mask).2 i₂))) := by
      rw [← Finset.prod_subset (s₁ := {i₁, i₂}) (Finset.subset_univ _)]
      · rw [Finset.prod_pair hi12]
      · intro i _ hi_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
        exact hother i hi_not.1 hi_not.2
    rw [hprod_two]
    have hval_i : ∀ (r : InnerMag n) (hj : ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = (innerLayerN r im.2.1).1),
        Equiv.Perm.sign (restrictOrbitRS hn p.2
          (layerPow im.1 (innerLayerN r im.2.1) ((innerSimStep im mask).2 (innerLayerN r im.2.1)))) =
        if mask r then (innerGenMod hasMid im).2 else 1 := by
      intro r hj
      have huniq : ∀ r' : InnerMag n, (innerLayerN r' im.2.1).1 = (innerLayerN r im.2.1).1 → r' = r := by
        intro r' heq
        have hv := congrArg Fin.val heq
        have h1 := r.1.isLt; have h2 := r'.1.isLt
        cases hsd : im.2.1 <;> simp [innerLayerN, Fin.val_rev, hsd] at hv
        · exact Subtype.ext (Fin.ext hv)
        · exact Subtype.ext (Fin.ext (by omega))
      dsimp [innerSimStep]
      by_cases hmr : mask r = true
      · rw [if_pos ⟨r, hmr, rfl⟩, layerPow_turn, sign_restrictOrbitRS_generator, if_pos hj, if_pos hmr]
        rfl
      · have hno : ¬ ∃ r' : InnerMag n, mask r' = true ∧ (innerLayerN r' im.2.1).1 = (innerLayerN r im.2.1).1 := by
          rintro ⟨r', hmr', heq⟩
          rw [huniq r' heq] at hmr'
          exact hmr hmr'
        rw [if_neg hno, layerPow_zero, restrictOrbitRS_one, map_one, if_neg hmr]
    have hj1 : ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = i₁.1 := by
      cases hsd : im.2.1
      · exact ⟨1, by simp [i₁, innerLayerN, emb6Fin, hsd]⟩
      · exact ⟨4, by simp [i₁, innerLayerN, emb6Fin, hsd]⟩
    have hj2 : ∃ j : Fin 6, emb6Fin hn p.1.1 p.1.2 j = i₂.1 := by
      cases hsd : im.2.1
      · exact ⟨2, by simp [i₂, innerLayerN, emb6Fin, hsd]⟩
      · exact ⟨3, by simp [i₂, innerLayerN, emb6Fin, hsd]⟩
    rw [hval_i p.1.1 hj1, hval_i p.1.2 hj2]

/-- Bounded-length simultaneous-turn realization of `G / K` for fixed parity `hasMid`. -/
lemma exists_uniform_quotient_bound (hasMid : Bool) :
    ∃ M_Q : ℕ, ∀ (n : ℕ) (hn : 6 ≤ n), (n % 2 = 1 ↔ hasMid = true) →
      ∀ (g : cubeGroup (fixedFrameLayers n)),
      ∃ sw : SimWord (fixedFrameLayers n),
        sw.length ≤ M_Q ∧ InK hn (g * (evalSimWord sw)⁻¹) := by
  obtain ⟨L_B, wordB, hwordB⟩ := exists_BMod_words hasMid
  obtain ⟨L_H, schedH, hschedH⟩ := exists_HMod_schedule hasMid
  refine ⟨L_H * (2 * L_B + 1) + L_B, ?_⟩
  intro n hn hpar g
  obtain ⟨b₀, u, hg_act, hg_sign⟩ := quotient_decomp hasMid hn hpar g
  let eOf (r : InnerMag n) : Fin L_H → Bool := (hschedH (u r)).choose
  have heOf_spec (r : InnerMag n) :
      (u r).1 = (List.ofFn fun t : Fin L_H =>
        if eOf r t then hGenMod hasMid (schedH t) else 1).prod :=
    (hschedH (u r)).choose_spec
  -- For each slot t : Fin L_H, build the conjugated simultaneous turn word of length ≤ 2 * L_B + 1
  let slotWord (t : Fin L_H) : SimWord (fixedFrameLayers n) :=
    outerWordToSim hn (wordB (schedH t).1) ++
      [innerSimStep (schedH t).2 (fun r => eOf r t)] ++
      outerWordToSim hn (invOuterWord (wordB (schedH t).1))
  have hslot_len (t : Fin L_H) : (slotWord t).length ≤ 2 * L_B + 1 := by
    have hlb := (hwordB (schedH t).1).1
    simp only [slotWord, List.length_append, List.length_singleton, outerWordToSim, invOuterWord,
      List.length_map, List.length_reverse]
    omega
  let sw : SimWord (fixedFrameLayers n) :=
    (List.ofFn slotWord).flatten ++ outerWordToSim hn (wordB b₀)
  have hsw_len : sw.length ≤ L_H * (2 * L_B + 1) + L_B := by
    have hflat : (List.ofFn slotWord).flatten.length ≤ L_H * (2 * L_B + 1) := by
      have hsum_le : ∀ (l : List (SimWord (fixedFrameLayers n))),
          (∀ x ∈ l, x.length ≤ 2 * L_B + 1) → l.flatten.length ≤ l.length * (2 * L_B + 1) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
          have ha := hl a (by simp)
          have ht := ih fun x hx => hl x (by simp [hx])
          omega
      have h := hsum_le (List.ofFn slotWord) fun x hx => by
        rcases List.mem_ofFn.mp hx with ⟨t, rfl⟩
        exact hslot_len t
      simpa using h
    have hb0 := (hwordB b₀).1
    simp only [sw, List.length_append, outerWordToSim, List.length_map]
    omega
  refine ⟨sw, hsw_len, ?_⟩
  -- Compute the action of each slotWord t on embModSticker and on sign (restrictOrbitRS)
  have hslot_act : ∀ (t : Fin L_H) (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
      (evalSimWord (slotWord t)).val (embModSticker hasMid hn hpar r st0) =
        embModSticker hasMid hn hpar r
          ((if eOf r t then hGenMod hasMid (schedH t) else 1).1 st0) := by
    intro t r st0
    set bt := (schedH t).1
    set imt := (schedH t).2
    have hbt_eq : bt.1 = ((wordB bt).map (outerGenMod hasMid)).prod := (hwordB bt).2
    have hbt_inv_eq : bt.1⁻¹ = ((invOuterWord (wordB bt)).map (outerGenMod hasMid)).prod := by
      have hprod : ((invOuterWord (wordB bt)).map (outerGenMod hasMid)).prod =
          ((wordB bt).map (outerGenMod hasMid)).prod⁻¹ := by
        induction (wordB bt) with
        | nil => simp [invOuterWord]
        | cons om rest ih =>
          simp only [invOuterWord, List.reverse_cons, List.map_append, List.prod_append,
            List.map_cons, List.prod_cons, mul_inv_rev] at ih ⊢
          rw [ih, outerGenMod_inv]
          simp
      rw [hprod, ← hbt_eq]
    have houter1 := (outerWordToSim_action hasMid hn hpar (wordB bt)).1 r
    have houter2 := (outerWordToSim_action hasMid hn hpar (invOuterWord (wordB bt))).1 r
    have hinner := (innerSimStep_action hasMid hn hpar imt (fun r' => eOf r' t)).1 r
    have hmul : evalSimWord (slotWord t) =
        evalSimWord (outerWordToSim hn (wordB bt)) *
        simTurn (innerSimStep imt (fun r' => eOf r' t)).1 (innerSimStep imt (fun r' => eOf r' t)).2 *
        evalSimWord (outerWordToSim hn (invOuterWord (wordB bt))) := by
      simp [slotWord, evalSimWord, mul_assoc]; rfl
    rw [hmul, Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
      Function.comp_apply, Function.comp_apply]
    rw [houter2 st0, ← hbt_inv_eq, hinner, houter1, ← hbt_eq]
    congr 1
    cases eOf r t
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_one, Equiv.Perm.coe_one, id_eq]
      change (bt.1.1 * bt.1.1⁻¹) st0 = st0
      simp
    · simp only [↓reduceIte, hGenMod]
      rfl
  have hslot_sign : ∀ (t : Fin L_H) (p : GenPair n),
      Equiv.Perm.sign (restrictOrbitRS hn p.2 (evalSimWord (slotWord t))) =
        (if eOf p.1.1 t then hGenMod hasMid (schedH t) else 1).2 *
        (if eOf p.1.2 t then hGenMod hasMid (schedH t) else 1).2 := by
    intro t p
    set bt := (schedH t).1
    set imt := (schedH t).2
    have hmul : evalSimWord (slotWord t) =
        evalSimWord (outerWordToSim hn (wordB bt)) *
        simTurn (innerSimStep imt (fun r' => eOf r' t)).1 (innerSimStep imt (fun r' => eOf r' t)).2 *
        (evalSimWord (outerWordToSim hn (wordB bt)))⁻¹ := by
      rw [← evalSimWord_outerWordToSim_inv hn (wordB bt)]
      simp [slotWord, evalSimWord, mul_assoc]; rfl
    rw [hmul, restrictOrbitRS_mul, restrictOrbitRS_mul,
      show restrictOrbitRS hn p.2 (evalSimWord (outerWordToSim hn (wordB bt)))⁻¹ =
        (restrictOrbitRS hn p.2 (evalSimWord (outerWordToSim hn (wordB bt))))⁻¹ from
        map_inv (restrictOrbitRSHom hn p.2) _,
      map_mul, map_mul, map_inv]
    have hcc : ∀ (a b : ℤˣ), a * b * a⁻¹ = b := fun a b => by
      rw [mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]
    rw [hcc, (innerSimStep_action hasMid hn hpar imt (fun r' => eOf r' t)).2 p]
    have hgen_snd : (hGenMod hasMid (schedH t)).2 = (innerGenMod hasMid imt).2 := by
      unfold hGenMod; exact hcc bt.1.2 (innerGenMod hasMid imt).2
    cases eOf p.1.1 t <;> cases eOf p.1.2 t <;> simp [hgen_snd]
  -- Combine all L_H slots by induction on m ≤ L_H
  have hslots_comb : ∀ (m : ℕ) (f_sw : Fin m → SimWord (fixedFrameLayers n))
      (f_m : Fin m → InnerMag n → ModAmbient hasMid)
      (hact : ∀ (t : Fin m) (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
        (evalSimWord (f_sw t)).val (embModSticker hasMid hn hpar r st0) =
          embModSticker hasMid hn hpar r ((f_m t r).1 st0))
      (hsign : ∀ (t : Fin m) (p : GenPair n),
        Equiv.Perm.sign (restrictOrbitRS hn p.2 (evalSimWord (f_sw t))) =
          (f_m t p.1.1).2 * (f_m t p.1.2).2),
      (∀ (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
        (evalSimWord (List.ofFn f_sw).flatten).val (embModSticker hasMid hn hpar r st0) =
          embModSticker hasMid hn hpar r (((List.ofFn fun t => f_m t r).prod).1 st0)) ∧
      (∀ p : GenPair n,
        Equiv.Perm.sign (restrictOrbitRS hn p.2 (evalSimWord (List.ofFn f_sw).flatten)) =
          ((List.ofFn fun t => f_m t p.1.1).prod).2 * ((List.ofFn fun t => f_m t p.1.2).prod).2) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _
      refine ⟨fun r st0 => by simp [evalSimWord], fun p => by
        simp [evalSimWord, restrictOrbitRS_one]⟩
    | succ m ihm =>
      intro f_sw f_m hact hsign
      have hih := ihm (fun t => f_sw t.succ) (fun t => f_m t.succ)
        (fun t => hact t.succ) (fun t => hsign t.succ)
      have hflat : evalSimWord (List.ofFn f_sw).flatten =
          evalSimWord (f_sw 0) * evalSimWord (List.ofFn fun t : Fin m => f_sw t.succ).flatten := by
        simp [List.ofFn_succ, List.flatten_cons, evalSimWord]
      refine ⟨fun r st0 => ?_, fun p => ?_⟩
      · rw [hflat, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, hih.1 r st0,
          hact 0 r, List.ofFn_succ, List.prod_cons]
        rfl
      · rw [hflat, restrictOrbitRS_mul, map_mul, hsign 0 p, hih.2 p,
          List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
        change (f_m 0 p.1.1).2 * (f_m 0 p.1.2).2 *
            (((List.ofFn fun t : Fin m => f_m t.succ p.1.1).prod).2 *
             ((List.ofFn fun t : Fin m => f_m t.succ p.1.2).prod).2) =
          ((f_m 0 p.1.1).2 * ((List.ofFn fun t : Fin m => f_m t.succ p.1.1).prod).2) *
          ((f_m 0 p.1.2).2 * ((List.ofFn fun t : Fin m => f_m t.succ p.1.2).prod).2)
        ac_rfl
  have hslots := hslots_comb L_H slotWord
    (fun t r => if eOf r t then hGenMod hasMid (schedH t) else 1) hslot_act hslot_sign
  have hsw_eq : evalSimWord sw =
      evalSimWord (List.ofFn slotWord).flatten * evalSimWord (outerWordToSim hn (wordB b₀)) := by
    simp [sw, evalSimWord]
  have hb0_act := outerWordToSim_action hasMid hn hpar (wordB b₀)
  have hb0_eq : b₀.1 = ((wordB b₀).map (outerGenMod hasMid)).prod := (hwordB b₀).2
  -- Verify q = evalSimWord sw agrees with g on all embModSticker and on all signs!
  have hq_act : ∀ (r : InnerMag n) (st0 : Sticker (m0 hasMid)),
      (evalSimWord sw).val (embModSticker hasMid hn hpar r st0) =
        g.val (embModSticker hasMid hn hpar r st0) := by
    intro r st0
    rw [hsw_eq, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      hb0_act.1 r st0, ← hb0_eq, hslots.1 r, ← heOf_spec r, hg_act r st0]
    rfl
  have hq_sign : ∀ p : GenPair n,
      Equiv.Perm.sign (restrictOrbitRS hn p.2 (evalSimWord sw)) =
        Equiv.Perm.sign (restrictOrbitRS hn p.2 g) := by
    intro p
    rw [hsw_eq, restrictOrbitRS_mul, map_mul, hslots.2 p, hb0_act.2 p, ← hb0_eq,
      ← heOf_spec p.1.1, ← heOf_spec p.1.2, hg_sign p]
    ac_rfl
  -- Conclude InK hn (g * (evalSimWord sw)⁻¹)
  refine ⟨?_, ?_⟩
  · intro st hnot
    obtain ⟨r, st0, rfl⟩ := nonGeneric_mem_embModSticker hasMid hn hpar st hnot
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply]
    have hq_inv : (evalSimWord sw).val⁻¹ (embModSticker hasMid hn hpar r st0) =
        embModSticker hasMid hn hpar r (((u r).1.1 * b₀.1.1)⁻¹ st0) := by
      apply (evalSimWord sw).val.injective
      have hqq : (evalSimWord sw).val ((evalSimWord sw).val⁻¹ (embModSticker hasMid hn hpar r st0)) =
          embModSticker hasMid hn hpar r st0 := Equiv.apply_symm_apply _ _
      rw [hqq, hq_act, hg_act]
      congr 1
      symm
      change (((u r).1.1 * b₀.1.1) * ((u r).1.1 * b₀.1.1)⁻¹) st0 = st0
      simp
    rw [hq_inv, hg_act]
    congr 1
    change (((u r).1.1 * b₀.1.1) * ((u r).1.1 * b₀.1.1)⁻¹) st0 = st0
    simp
  · intro p
    rw [restrictOrbitRS_mul,
      show restrictOrbitRS hn p.2 (evalSimWord sw)⁻¹ = (restrictOrbitRS hn p.2 (evalSimWord sw))⁻¹
        from map_inv (restrictOrbitRSHom hn p.2) _,
      map_mul, map_inv, hq_sign p, mul_inv_cancel]

end QuotientCollapse

/- ## Section 7: Final Assembly -/

section FinalAssembly

lemma cubeGroup_card_ge_two {n : ℕ} (hn : 6 ≤ n) :
    2 ≤ Fintype.card (cubeGroup (fixedFrameLayers n)) := by
  let i0 : ↥(fixedFrameLayers n) := ⟨⟨0, by omega⟩, zero_mem_fixedFrame (by omega)⟩
  let g0 : cubeGroup (fixedFrameLayers n) := generator (0, i0, 0)
  have hne : (1 : cubeGroup (fixedFrameLayers n)) ≠ g0 := by
    intro heq
    let st : Sticker n := ⟨((⟨0, by omega⟩, ⟨0, by omega⟩, ⟨n - 1, by omega⟩), (1, 1, 2)), by
      simp [IsSticker, IsNormal, Fits, Fin.val_rev]; omega⟩
    have hpt := congrArg (fun g : cubeGroup (fixedFrameLayers n) => g.val st) heq
    change st = moveSticker 0 ⟨0, by omega⟩ 0 st at hpt
    rw [moveSticker_of_eq 0 ⟨0, by omega⟩ 0 st rfl] at hpt
    have hnor := congrArg (fun u : Sticker n => u.1.2.2.2) hpt
    simp [st, rotateSticker, rotate] at hnor
  have h1lt : 1 < Fintype.card (cubeGroup (fixedFrameLayers n)) :=
    Fintype.one_lt_card_iff.mpr ⟨1, g0, hne⟩
  omega

/-- Main theorem `OMA.R_mo_438553_R1.H1`: uniform `Ω(1/n)` lower bound on `gap n`. -/
theorem h1_solution : OMA.R_mo_438553_R1.H1 := by
  obtain ⟨C_K, hCK, hK_bound⟩ := exists_uniform_K_bound
  obtain ⟨M_even, hQ_even⟩ := exists_uniform_quotient_bound false
  obtain ⟨M_odd, hQ_odd⟩ := exists_uniform_quotient_bound true
  let M_Q : ℕ := max M_even M_odd
  let M : ℝ := 2 * C_K + 2 * (M_Q : ℝ) ^ 2
  have hM : 0 < M := by positivity
  refine ⟨2 / (9 * M), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hunif : ∀ (f : cubeGroup (fixedFrameLayers n) → ℝ)
      (g : cubeGroup (fixedFrameLayers n)),
      transCost f g ≤ M * dirichletEnergy generator f := by
    intro f g
    have hQ : ∃ sw : SimWord (fixedFrameLayers n),
        sw.length ≤ M_Q ∧ InK hn (g * (evalSimWord sw)⁻¹) := by
      by_cases hodd : n % 2 = 1
      · obtain ⟨sw, hlen, hk⟩ := hQ_odd n hn (by simp [hodd]) g
        exact ⟨sw, hlen.trans (le_max_right _ _), hk⟩
      · obtain ⟨sw, hlen, hk⟩ := hQ_even n hn (by simp [hodd]) g
        exact ⟨sw, hlen.trans (le_max_left _ _), hk⟩
    obtain ⟨sw, hlen, hk⟩ := hQ
    have hdecomp : g = (g * (evalSimWord sw)⁻¹) * evalSimWord sw := by group
    rw [hdecomp]
    have hmul := transCost_mul_le f (g * (evalSimWord sw)⁻¹) (evalSimWord sw)
    have h1 := hK_bound n hn f (g * (evalSimWord sw)⁻¹) hk
    have h2 := transCost_evalSimWord_le sw f
    have hlen_sq : (sw.length : ℝ) ^ 2 ≤ (M_Q : ℝ) ^ 2 := by
      have : (sw.length : ℝ) ≤ (M_Q : ℝ) := by exact_mod_cast hlen
      nlinarith
    have hE : 0 ≤ dirichletEnergy generator f := dirichletEnergy_nonneg generator f
    dsimp [M]
    nlinarith
  have : Nonempty (Generator (fixedFrameLayers n)) :=
    ⟨(0, ⟨⟨0, by omega⟩, zero_mem_fixedFrame (by omega)⟩, 0)⟩
  have hgap := normalizedGap_ge_of_uniform_transCost
    (step := generator (layers := fixedFrameLayers n)) M hM (cubeGroup_card_ge_two hn) hunif
  change (2 : ℝ) / (9 * M) / (n : ℝ) ≤ normalizedGap (generator (layers := fixedFrameLayers n))
  refine le_trans ?_ hgap
  have hcard : Fintype.card (Generator (fixedFrameLayers n)) = 9 * (n - n % 2) := by
    rw [OMA.R_mo_438553_R1.generator_count, OMA.R_mo_438553_R1.fixedFrame_count]
  have hcard_le : (Fintype.card (Generator (fixedFrameLayers n)) : ℝ) ≤ 9 * (n : ℝ) := by
    rw [hcard]
    have : 9 * (n - n % 2) ≤ 9 * n := by omega
    exact_mod_cast this
  have hSpos : (0 : ℝ) < (Fintype.card (Generator (fixedFrameLayers n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Generator (fixedFrameLayers n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end FinalAssembly

end Mo438553H1

end H1_Part

theorem OMA.solution : type_of% @OMA.S_mo_438553.main :=
  OMA.R_mo_438553_R1.main Mo438553H1.h1_solution OMA.R_mo_438553_R1.fixedFrame_mode

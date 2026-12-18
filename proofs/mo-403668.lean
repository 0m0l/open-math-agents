import OMAStatements.S_mo_403668
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions

open OMA.S_mo_403668

private lemma strictMono_perm_eq_refl {n : ℕ} (e : Equiv.Perm (Fin n)) (he : StrictMono e) :
    e = Equiv.refl _ := by
  have hle : ∀ (f : Equiv.Perm (Fin n)), StrictMono f → ∀ k : ℕ, (hk : k < n) → k ≤ (f ⟨k, hk⟩).val := by
    intro f hf k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.lt_of_succ_lt hk)
      have hlt : f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hprev hlt)
  have hsymm : StrictMono e.symm := by
    intro a b hab
    by_contra h
    have hba : e.symm b ≤ e.symm a := not_lt.mp h
    have := he.monotone hba
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this hab
  ext i
  have h1 : i.val ≤ (e i).val := hle e he i.val i.isLt
  have h2 : (e i).val ≤ (e.symm (e i)).val := hle e.symm hsymm (e i).val (e i).isLt
  simp only [Equiv.symm_apply_apply] at h2
  exact le_antisymm h2 h1

private lemma strictMono_comp_unique {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {p q : Equiv.Perm (Fin n)} (hp : StrictMono (x ∘ p)) (hq : StrictMono (x ∘ q)) : p = q := by
  have hsm : StrictMono (q⁻¹ * p) := by
    intro a b hab
    by_contra h
    have hba : (q⁻¹ * p) b ≤ (q⁻¹ * p) a := not_lt.mp h
    have hle := hq.monotone hba
    simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] at hle
    exact not_lt_of_ge hle (hp hab)
  have h1 : q⁻¹ * p = 1 := strictMono_perm_eq_refl (q⁻¹ * p) hsm
  exact (eq_of_inv_mul_eq_one h1).symm

private noncomputable def permMat {n : ℕ} (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = p j then 1 else 0

private lemma permMat_mul_inv {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permMat p * permMat p⁻¹ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.one_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (p.symm i)]
  · by_cases h : i = j
    · subst h; simp
    · have hne : p.symm i ≠ p.symm j := fun heq => h (p.symm.injective heq)
      simp [h, hne]
  · intro k _ hk
    have : i ≠ p k := fun heq => hk (by simp [heq])
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_mo_403668.main := by
  intro n _
  let π : Config n → Equiv.Perm (Fin n) := fun x => Tuple.sort x.1
  have hπ_sm : ∀ x : Config n, StrictMono (x.1 ∘ π x) := fun x =>
    (Tuple.monotone_sort x.1).strictMono_of_injective (x.2.comp (π x).injective)
  let A : Config n → Matrix (Fin n) (Fin n) ℂ := fun x => permMat (π x)⁻¹
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x
    have hmul : (A x).det * (permMat (π x)).det = 1 := by
      rw [← Matrix.det_mul]
      have : A x * permMat (π x) = 1 := by
        simpa [A, inv_inv] using permMat_mul_inv (π x)⁻¹
      rw [this, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨(permMat (π x)).det, hmul⟩
  · intro σ x
    let σx : Config n := ⟨fun i => x.1 (σ⁻¹ i), x.2.comp σ⁻¹.injective⟩
    have hsm : StrictMono (σx.1 ∘ (σ * π x)) := by
      have heq : σx.1 ∘ (σ * π x) = x.1 ∘ π x := by
        funext i
        simp [σx, Function.comp_apply, Equiv.Perm.coe_mul]
      rw [heq]
      exact hπ_sm x
    have hπ_eq : π σx = σ * π x := strictMono_comp_unique σx.2 (hπ_sm σx) hsm
    ext i j
    change A σx i j = A x i (σ⁻¹ j)
    simp only [A, permMat, hπ_eq, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
  · intro x
    let U : Set (Config n) := {y : Config n | ∀ i j : Fin n, x.1 i < x.1 j → y.1 i < y.1 j}
    refine ⟨U, ?_, ?_, ?_⟩
    · have hU : U = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : x.1 i < x.1 j),
          {y : Config n | y.1 i < y.1 j} := by
        ext y
        simp [U]
      rw [hU]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt ((continuous_apply i).comp continuous_subtype_val)
        ((continuous_apply j).comp continuous_subtype_val)
    · intro i j hij
      exact hij
    · intro y hy
      have hsm : StrictMono (y.1 ∘ π x) := fun i j hij => hy _ _ (hπ_sm x hij)
      have hπ_eq : π y = π x := strictMono_comp_unique y.2 (hπ_sm y) hsm
      simp [A, hπ_eq]

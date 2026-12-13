import OMAStatements.S_mo_50940
import Mathlib

theorem Y50940_model (t : ℚˣ) :
    OMA.S_mo_50940.branchModel 0 1 (-1) t = ⟨0, 0, 0, -(t : ℚ) ^ 2, 0⟩ := by
  simp only [OMA.S_mo_50940.branchModel]
  congr 1 <;> ring

theorem Y50940_c4 (t : ℚˣ) : (OMA.S_mo_50940.branchModel 0 1 (-1) t).c₄ = 48 * (t : ℚ) ^ 2 := by
  rw [Y50940_model]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem Y50940_ell (t : ℚˣ) : (OMA.S_mo_50940.branchModel 0 1 (-1) t).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  rw [Y50940_model]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  have : (t : ℚ) ≠ 0 := t.ne_zero
  have h : (64 : ℚ) * (t : ℚ) ^ 6 ≠ 0 := by positivity
  convert h using 1
  ring

theorem Y50940_val (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (w : ℚ) (hw : w ≠ 0) :
    (p : ℚ) ≠ w ^ 2 * q ∧ (p : ℚ) ≠ -(w ^ 2 * q) := by
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have key : padicValRat p (w ^ 2 * q) = 2 * padicValRat p w := by
    rw [padicValRat.mul (pow_ne_zero 2 hw) hq0, padicValRat.pow w, padicValRat.of_nat,
      padicValNat_primes hpq]
    simp
  have hpp : padicValRat p (p : ℚ) = 1 := by
    rw [padicValRat.of_nat, padicValNat_self]; simp
  constructor
  · intro h
    have := congrArg (padicValRat p) h
    rw [hpp, key] at this
    omega
  · intro h
    have := congrArg (padicValRat p) h
    rw [hpp, padicValRat.neg, key] at this
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro h
  have hfin := h 0 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  let T : {p : ℕ // p.Prime} → ℚˣ := fun p => Units.mk0 (p.1 : ℚ) (by exact_mod_cast p.2.ne_zero)
  let F : {p : ℕ // p.Prime} → OMA.S_mo_50940.CurveClass :=
    fun p => OMA.S_mo_50940.curveClass (OMA.S_mo_50940.branchModel 0 1 (-1) (T p))
  have hsub : Set.range F ⊆ OMA.S_mo_50940.fixedBranchClasses 0 1 (-1) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨T p, Y50940_ell _, rfl⟩
  have hinj : Function.Injective F := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hFq
    by_contra hne
    have hpq : p ≠ q := fun e => hne (Subtype.ext e)
    have hrel := Quotient.exact hFq
    obtain ⟨C, hC⟩ := hrel
    have hc := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄, Y50940_c4, Y50940_c4] at hc
    simp only [T, Units.val_mk0] at hc
    set w : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hwdef
    have hw : w ≠ 0 := Units.ne_zero _
    have hsq : (p : ℚ) ^ 2 = (w ^ 2 * q) ^ 2 := by
      linear_combination (-1/48 : ℚ) * hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
    · exact (Y50940_val p q hp hq hpq w hw).1 h1
    · exact (Y50940_val p q hp hq hpq w hw).2 h1
  haveI : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

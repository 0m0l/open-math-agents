import OMAReductions.R_Schinzel_schinzel_conjecture_R1
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.ChineseRemainder

/-! A Chinese remainder translation moves all small-prime obstructions away from the
constant terms, and a second translation supplies arbitrarily large arguments. -/

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2
open Polynomial

private theorem buny_translate {f : ℤ[X]} (h : BunyakovskyCondition f) (s : ℤ) :
    BunyakovskyCondition (taylor s f) := by
  have irr : Irreducible (taylorEquiv s f) := (MulEquiv.irreducible_iff _).mpr h.2.1
  exact ⟨by simpa only [degree_taylor] using h.1, irr,
    by simpa only [leadingCoeff_taylor] using h.2.2⟩

private theorem admissible_translate {fs : Finset ℤ[X]} (h : SchinzelCondition fs) (s : ℕ) :
    SchinzelCondition (fs.image (taylor (s : ℤ))) := by
  classical
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := h p hp
  let x : ZMod p := n - s
  refine ⟨x.val, ?_⟩
  intro g hg
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  intro divisor
  apply hn f hf
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr divisor
  rw [taylor_eval] at z
  have e (k : ℤ) : ((f.eval k : ℤ) : ZMod p) =
      (f.map (Int.castRingHom (ZMod p))).eval (k : ZMod p) := by simp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [e] at z ⊢
  simpa [x] using z

/-- It suffices to find a single input for each admissible family in this step. -/
private theorem one_witness_iff : OMA.R_Schinzel_schinzel_conjecture_R1.H2 ↔
    ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
      ¬ (fs.card ≤ 1 ∧ ∀ f ∈ fs, f.natDegree = 1) →
      ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime := by
  classical
  constructor
  · intro step fs hf ha hrest
    have inf := step fs hf ha hrest
    obtain ⟨n, hn⟩ := (Set.infinite_coe_iff.mp inf).nonempty
    exact ⟨n, hn⟩
  · intro one fs hf ha hrest
    apply Set.infinite_coe_iff.mpr
    apply Set.infinite_of_forall_exists_gt
    intro bound
    let s := bound + 1
    let translate := taylor (s : ℤ)
    let gs := fs.image translate
    have good : ∀ g ∈ gs, BunyakovskyCondition g := by
      intro g hg
      obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hg
      exact buny_translate (hf f hf') _
    have rest : ¬ (gs.card ≤ 1 ∧ ∀ g ∈ gs, g.natDegree = 1) := by
      rintro ⟨card, linear⟩
      apply hrest
      constructor
      · simpa only [gs, translate, Finset.card_image_of_injective _ (taylor_injective (s : ℤ))] using card
      · intro f hf'
        simpa [translate] using linear _ (Finset.mem_image_of_mem translate hf')
    obtain ⟨k, hk⟩ := one gs good (admissible_translate ha s) rest
    refine ⟨k+s, ?_, by dsimp [s]; omega⟩
    intro f hf'
    simpa [translate, taylor_eval] using hk _ (Finset.mem_image_of_mem translate hf')


/-- Dickson's linear case with all constant terms simultaneously free of small prime factors. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1) →
    (∀ p ≤ ∑ f ∈ fs, f.natDegree, p.Prime → ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.coeff 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

/-- One simultaneous prime argument for a normalized tuple containing a nonlinear member. -/
def H2 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) →
    (∃ f ∈ fs, 2 ≤ f.natDegree) →
    (∀ p ≤ ∑ f ∈ fs, f.natDegree, p.Prime → ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.coeff 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

theorem common_residue {fs : Finset ℤ[X]} (ha : SchinzelCondition fs) (D : ℕ) :
    ∃ r : ℕ, ∀ p ≤ D, p.Prime → ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
  classical
  let P := (Finset.range (D + 1)).filter Nat.Prime
  let a (p : ℕ) := if hp : p.Prime then (ha p hp).choose else 0
  have prime {p : ℕ} (h : p ∈ P) : p.Prime := (Finset.mem_filter.mp h).2
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset a id P
    (fun p h => (prime h).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (prime hi) (prime hj)).mpr hij)
  refine ⟨r, ?_⟩
  intro p hd hp f hf divisor
  have hP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have eq := (ZMod.natCast_eq_natCast_iff r (a p) p).mpr (hr p hP)
  have no : ¬ (p : ℤ) ∣ f.eval (a p : ℤ) := by simpa [a, hp] using (ha p hp).choose_spec f hf
  apply no
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have e (k : ℕ) : ((f.eval (k : ℤ) : ℤ) : ZMod p) =
      (f.map (Int.castRingHom (ZMod p))).eval (k : ZMod p) := by simp
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr divisor
  rwa [e, eq, ← e] at zero

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1.H2 := by
  classical
  intro linear nonlinear
  apply one_witness_iff.mpr
  intro fs hf ha hrest
  obtain ⟨r, hr⟩ := common_residue ha (∑ f ∈ fs, f.natDegree)
  let t := taylor (r : ℤ)
  let gs := fs.image t
  have good : ∀ g ∈ gs, BunyakovskyCondition g := by
    intro g hg
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hg
    exact buny_translate (hf f hf') _
  have bound : (∑ g ∈ gs, g.natDegree) = ∑ f ∈ fs, f.natDegree := by
    simp [gs, t, Finset.sum_image (taylor_injective (r : ℤ)).injOn]
  have constant : ∀ p ≤ ∑ g ∈ gs, g.natDegree, p.Prime → ∀ g ∈ gs, ¬ (p : ℤ) ∣ g.coeff 0 := by
    intro p hd hp g hg
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hg
    simpa [t, taylor_coeff_zero] using hr p (bound ▸ hd) hp f hf'
  have witness : ∃ k : ℕ, ∀ g ∈ gs, (g.eval (k : ℤ)).natAbs.Prime := by
    by_cases lin : ∀ f ∈ fs, f.natDegree = 1
    · have hcard : 2 ≤ fs.card := by by_contra! h; exact hrest ⟨by omega, lin⟩
      apply linear gs good _ _ constant
      · simpa [gs, t, Finset.card_image_of_injective _ (taylor_injective (r : ℤ))] using hcard
      · intro g hg
        obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hg
        simpa [t] using lin f hf'
    · apply nonlinear gs good _ constant
      push Not at lin
      obtain ⟨f, hf', hne⟩ := lin
      have pos := natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by decide) (hf f hf').1)
      exact ⟨t f, Finset.mem_image_of_mem t hf', by simp [t]; omega⟩
  obtain ⟨k, hk⟩ := witness
  exact ⟨k+r, fun f hf' => by
    simpa [t, taylor_eval] using hk _ (Finset.mem_image_of_mem t hf')⟩

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2

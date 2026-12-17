import OMAReductions.R_mo_199797_R1
import Mathlib.Tactic

namespace OMA.R_mo_199797_R1_H1_R1
open OMA.S_mo_199797

/-!
Separate the sampler from the numerical routine at their bit-string interface.
The counter returns the inverse error, the block length, and a positive-denominator
rational estimate. The first three fields encode the inverse error, block length,
and numerator width in unary. The numerator and denominator use little-endian bits.
-/

/-- Produce a rational count estimate on a sufficiently large set of tapes. -/
def H1 : Prop := by
  classical
  exact ∃ (count : List Bool → List Bool) (randomBits : Polynomial ℕ),
    bitPolynomialTime count ∧
    ∀ (A : InputNFA) (k s : ℕ), 0 < A.alphabetSize → 2 ≤ k → 1 ≤ s →
      let u := fun p : Fin A.stateCount =>
        (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
        (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
      let B : InputNFA :=
        { stateCount := A.stateCount
          alphabetSize := A.alphabetSize
          initial := fun p => decide (u p)
          final := fun p => decide (u p)
          transition := fun p a q => decide (A.transition p a q = true ∧
            ∃ w, Nonempty (A.toNFA.Path q p w)) }
      let m := 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1))
      let r := randomBits.eval (encodeInstance A k s).length
      ∃ G : Finset (Fin r → Bool), (2^s-1)*2^r ≤ 2^s*G.card ∧ ∀ t ∈ G,
        let out := count (encodeInstance A k s ++ List.ofFn t)
        let k' := (out.takeWhile id).length
        let tail := out.drop (k'+1)
        let m' := (tail.takeWhile id).length
        let fields := tail.drop (m'+1)
        let width := (fields.takeWhile id).length
        let bits := fields.drop (width+1)
        let n := decodeNat (bits.take width)
        let d := decodeNat (bits.drop width)
        k' = k ∧ m' = m ∧ 0 < d ∧
        if wordCount B 1 = 0 then n = 0 else
          (3/4 : ℝ)*wordCount B m ≤ (n : ℝ)/d ∧ (n : ℝ)/d ≤ (5/4 : ℝ)*wordCount B m

/-- Convert a nonnegative rational's positive-degree root to a dyadic. -/
def H2 : Prop :=
  ∃ round : List Bool → List Bool, bitPolynomialTime round ∧
    ∀ out : List Bool,
      let k := (out.takeWhile id).length
      let tail := out.drop (k+1)
      let m := (tail.takeWhile id).length
      let fields := tail.drop (m+1)
      let width := (fields.takeWhile id).length
      let bits := fields.drop (width+1)
      let n := decodeNat (bits.take width)
      let d := decodeNat (bits.drop width)
      let z := decodeOutput (round out)
      2 ≤ k → 0 < m → 0 < d →
        (n = 0 → z = 0) ∧ |z-((n : ℝ)/d)^(1/(m : ℝ))| ≤ 1/(2*(k : ℝ))

/-- Sequential composition of finite-alphabet polynomial-time machines on bits. -/
def H3 : Prop :=
  ∀ f g : List Bool → List Bool,
    bitPolynomialTime f → bitPolynomialTime g → bitPolynomialTime (g ∘ f)

theorem main : H1 → H2 → H3 → OMA.R_mo_199797_R1.H1 := by
  classical
  intro hc hr hcomp
  obtain ⟨count, randomBits, hcount, hsamples⟩ := hc
  obtain ⟨round, hround, hcorrect⟩ := hr
  refine ⟨round ∘ count, randomBits, hcomp count round hcount hround, ?_⟩
  intro A k s ha hk hs
  obtain ⟨G, hG, hgood⟩ := hsamples A k s ha hk hs
  refine ⟨G, fun t => ?_, hG, ?_⟩
  · let out := count (encodeInstance A k s ++ List.ofFn t)
    let tail := out.drop ((out.takeWhile id).length+1)
    let fields := tail.drop ((tail.takeWhile id).length+1)
    let width := (fields.takeWhile id).length
    let bits := fields.drop (width+1)
    exact (decodeNat (bits.take width) : ℝ) / decodeNat (bits.drop width)
  · intro t ht
    obtain ⟨hK, hM, hD, hestimate⟩ := hgood t ht
    have hm : 0 < 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1)) := by
      have hk' : 0 < k := by omega
      positivity
    obtain ⟨hz, he⟩ := hcorrect (count (encodeInstance A k s ++ List.ofFn t))
      (hK.symm ▸ hk) (hM.symm ▸ hm) hD
    dsimp only [Function.comp_apply]
    split at hestimate
    · rename_i hzero
      rw [if_pos hzero]
      exact hz hestimate
    · rename_i hnonzero
      rw [if_neg hnonzero]
      have hExponent := congrArg (fun n : ℕ => 1 / (n : ℝ)) hM
      have hTolerance := congrArg (fun n : ℕ => 1 / (2 * (n : ℝ))) hK
      rw [hExponent, hTolerance] at he
      exact ⟨hestimate.1, hestimate.2, he⟩

end OMA.R_mo_199797_R1_H1_R1

import OMAReductions.R_oeis_a261176_R2

-- Step oeis-a261176.R2.H1: hypothesis H1 of reduction oeis-a261176.R2
-- Credit: @survexman
-- The witness is the 11 x 11 layout of Al Zimmermann's Delacorte Numbers contest
-- (archived final report), as quoted in issue #186846; its cost is 429647.
-- Cells are packed with 7 bits each in row-major order; the inverse table gives
-- the zero-based cell of each label 1..121. Evaluated with cost_indexed from R2.

namespace OMA.A261176R2H1

open Finset OMA.S_oeis_a261176 OMA.DelacorteMoments

theorem encode_inj {n : ℕ} {f : Fin n × Fin n → ℕ} {idx : ℕ → ℕ}
    (h : ∀ p, idx (f p) = n*p.1.val + p.2.val) : Function.Injective f := by
  intro p q he
  have hidx := congrArg idx he
  rw [h p, h q] at hidx
  apply (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).injective
  apply Fin.ext
  change p.2.val + n*p.1.val = q.2.val + n*q.1.val
  simpa [add_comm] using hidx

theorem packed {n : ℕ} (hn : 0 < n) (bits grid inverse bound : ℕ)
    (hr : ∀ p : Fin n × Fin n, let x := (grid >>> (bits*(n*p.1.val + p.2.val))) &&& (2^bits-1)
      1 ≤ x ∧ x ≤ n^2)
    (hi : ∀ p : Fin n × Fin n, let x := (grid >>> (bits*(n*p.1.val + p.2.val))) &&& (2^bits-1)
      (inverse >>> (bits*(x-1))) &&& (2^bits-1) = n*p.1.val + p.2.val)
    (hc : let idx := fun x : ℕ => (inverse >>> (bits*(x-1))) &&& (2^bits-1)
      (∑ d ∈ Icc 1 (n^2), ((((d / ∏ p ∈ d.primeFactors, p) * ∏ p ∈ d.primeFactors, (p-1) : ℕ) : ℤ)) *
        (((n^2/d : ℕ) : ℤ) *
        (∑ j ∈ Icc 1 (n^2/d), (((idx (d*j)/n : ℕ) : ℤ)^2 + ((idx (d*j)%n : ℕ) : ℤ)^2)) -
        (∑ j ∈ Icc 1 (n^2/d), ((idx (d*j)/n : ℕ) : ℤ))^2 -
        (∑ j ∈ Icc 1 (n^2/d), ((idx (d*j)%n : ℕ) : ℤ))^2)) ≤ (bound : ℤ)) :
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n^2) ∧ cost n f ≤ bound := by
  let f (p : Fin n × Fin n) := (grid >>> (bits*(n*p.1.val + p.2.val))) &&& (2^bits-1)
  let idx (x : ℕ) := (inverse >>> (bits*(x-1))) &&& (2^bits-1)
  refine ⟨f, encode_inj (idx := idx) hi, hr, ?_⟩
  apply Int.ofNat_le.mp
  rw [cost_indexed hn f idx hr hi]
  simpa only [← Nat.totient_eq_div_primeFactors_mul] using hc

end OMA.A261176R2H1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a261176_R2.H1 :=
  OMA.A261176R2H1.packed (by decide) 7 0x6593b48f7621ddb5e3667c39a8a2621ddb529d7e6ab34798ab8394ab2b16596588cab81008097b7dd0b4d07f52008b77908ac851430c083474746596379e241818d0d1d0b2c79eb5b12419d5c6f35d716926c1baa77cf4bc5bf33951377651fc34f3937298483de940c7
    0x6265d331970808efa20e5f64d8f2c97226f787ed340b764e10e3d0d3eea88ace18c2ad1091b51eb24a86f76202994d3b25248b1cb9667c5b87b930df05d81af37934f9dab629647a603024b7f541743142cb63d6b66056b5d7c20e75a0a73a15f5e00589c8d2b9e12701 429647
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

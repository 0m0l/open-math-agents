import OMAStatements.S_oeis_a256480

-- Chai Wah Wu's conjecture. The original covering system and 96-digit
-- counterexample are from PR #9829. PR #25336 shortened the divisor proof,
-- and PR #156416 used one modulus. Here the period is doubled. Drop
-- 5070721 and 5882353 from the original system and use 97, 353, 449, 641
-- with normalized suffix residues 15, 160, 414, 214 respectively.
-- The new modulus is the product of the retained and replacement factors.
-- Multiplication of the normalized residue by 10^87 gives this 87-digit
-- suffix modulo the new modulus.
namespace WuCover

open OMA.S_oeis_a256480

private abbrev modulus : ℕ :=
  31204297354170630186243028314777777777777777777777777777777746573480423607147591534749463
private abbrev seed : ℕ :=
  615715440462146872841218749110064373284133498133175871586427045455925914704490201504019
private def residue := seed * 10 ^ 393 % modulus
-- Swapping two of the residue assignments gives an eligible 88-digit witness.
private abbrev nextSeed : ℕ :=
  7093946650832378076213953019211754843952446092442869826975380628878124047246665324385773
private def classes := [residue, nextSeed * 10 ^ 392 % modulus]
private def block (d k : ℕ) := Nat.ofDigits 10 (List.replicate k d)

set_option maxRecDepth 10000 in
private theorem periodic (d : ℕ) (hd : d < 10) :
    Function.Periodic (fun k => block d k % modulus) 480 := by
  have zero : ∀ i < 10, block i 480 ≡ 0 [MOD modulus] := by decide +kernel
  intro k
  change block d (k+480) ≡ block d k [MOD modulus]
  simp only [block, List.replicate_add, Nat.ofDigits_append, List.length_replicate]
  simpa [block] using ((zero d hd).mul_left (10^k)).add_left (block d k)

set_option maxRecDepth 10000 in
private theorem cover : ∀ r ∈ classes, ∀ k < 480, ∀ d < 10, 0 < d →
    let g := (r + block d k).gcd modulus
    1 < g ∧ g ≤ 27097290271 := by decide +kernel

-- The seeds give lengths 87 and 88. For every t ≥ 0, 100*seed*10^t + modulus
-- is in the first normalized class, ends in 3, and has length 89+t, since
-- 10^88 ≤ 100*seed ≤ 100*seed + modulus < 10^89.
private theorem zeroTerm {n r : ℕ} (hr : r ∈ classes) (hn : 27097290271 < n)
    (h : n ≡ 10^(Nat.digits 10 n).length * r [MOD modulus]) : ZeroTerm n := by
  intro d hd hd' k _ hp
  let b := 10^(Nat.digits 10 n).length
  let x := r + block d (k%480)
  have form : prep n d k = n + b * block d k := by
    rw [prep, Nat.ofDigits_append, Nat.ofDigits_digits, block]
  have hb : block d k ≡ block d (k%480) [MOD modulus] :=
    ((periodic d (by omega)).map_mod_nat k).symm
  have cong : prep n d k ≡ b*x [MOD modulus] := by
    rw [form, show b*x = b*r + b*block d (k%480) by dsimp [x]; ring]
    exact h.add (hb.mul_left b)
  have hg := cover r hr (k%480) (Nat.mod_lt _ (by decide)) d (by omega) hd
  have hdvd := (cong.dvd_iff (Nat.gcd_dvd_right x modulus)).mpr
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x modulus) b)
  rcases hp.eq_one_or_self_of_dvd _ hdvd with he | he <;>
    dsimp only [x] at he <;> omega

end WuCover

open WuCover in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256480.main) := by
  intro claim
  apply claim seed (by decide) (by decide) (zeroTerm (r := residue) (List.mem_cons_self) (by decide) ?_)
  have len : (Nat.digits 10 seed).length = 87 := by
    rw [Nat.length_digits 10 seed (by decide) (by decide),
      Nat.log_eq_of_pow_le_of_lt_pow (m := 86) (by decide +kernel) (by decide +kernel)]
  rw [len]
  decide +kernel

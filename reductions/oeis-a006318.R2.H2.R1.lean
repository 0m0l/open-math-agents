import OMAReductions.R_oeis_a006318_R2
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdjoinRoot

/-!
# Checked modular certificates for Schröder polynomial irreducibility

Credit: @kimihiro64. The abstract degree and Rabin lemmas are adapted
with attribution from @Alewawa's merged A006318.R1 reduction, PR #175412.
The rows are checked in the kernel by polynomial multiplication replay.
-/

namespace OMA.R_oeis_a006318_R2_H2_R1

open Polynomial

namespace SchroderCert

variable {R : Type*} [CommRing R]

/-- Replay one explicit polynomial multiplication with its remainder. -/
theorem replayMul {f a b q r : R[X]} (h : a * b = f * q + r) :
    AdjoinRoot.mk f a * AdjoinRoot.mk f b = AdjoinRoot.mk f r := by
  rw [← map_mul, h, map_add, map_mul,
    (AdjoinRoot.mk_eq_zero).2 (dvd_refl f), zero_mul, zero_add]

/-- A remainder inverse in the quotient certifies polynomial coprimality. -/
theorem coprimeOfInverse {f a b : R[X]}
    (h : AdjoinRoot.mk f a * AdjoinRoot.mk f b = 1) : IsCoprime f a := by
  have hd : f ∣ a * b - 1 := by
    apply AdjoinRoot.mk_eq_mk.mp
    simpa only [map_mul, map_one] using h
  obtain ⟨q, hq⟩ := hd
  refine ⟨-q, b, ?_⟩
  linear_combination hq

/-- Convert a verified root congruence to the exact Rabin divisibility premise. -/
theorem dvdOfFrobenius {f : R[X]} {e : ℕ}
    (h : AdjoinRoot.mk f X ^ e = AdjoinRoot.mk f X) : f ∣ X ^ e - X := by
  exact AdjoinRoot.mk_eq_mk.mp (by simpa only [map_pow] using h)

end SchroderCert

open Polynomial

namespace SchroderCert

variable {R : Type*} [CommRing R]

/-- Constant-first coefficients, interpreted by Horner evaluation. -/
private noncomputable def coeffRow : List R → R[X]
  | [] => 0
  | a :: as => C a + X * coeffRow as

/-- A replay step adds the exposed exponents without constructing a giant monomial. -/
theorem replayExponent {f a b q r : R[X]} {i j : ℕ}
    (ha : AdjoinRoot.mk f a = AdjoinRoot.mk f X ^ i)
    (hb : AdjoinRoot.mk f b = AdjoinRoot.mk f X ^ j)
    (hm : a * b = f * q + r) :
    AdjoinRoot.mk f r = AdjoinRoot.mk f X ^ (i + j) := by
  rw [← replayMul hm, ha, hb, ← pow_add]

/-- The trace stores only an exponent label and the current bounded residue. -/
private abbrev Entry (R : Type*) := ℕ × List R

/-- Row semantics in the quotient; the exponents need not be small. -/
private def Valid (f : R[X]) (entry : Entry R) : Prop :=
  AdjoinRoot.mk f (coeffRow entry.2) = AdjoinRoot.mk f X ^ entry.1

/-- Adjoin a checked multiplication to the list of earlier exponent labels. -/
theorem appendEntry {f : R[X]} {entries : List (Entry R)}
    (he : ∀ e ∈ entries, Valid f e)
    (a b : Entry R) (ha : a ∈ entries) (hb : b ∈ entries)
    (q r : List R) (hr : coeffRow a.2 * coeffRow b.2 = f * coeffRow q + coeffRow r) :
    ∀ e ∈ (a.1 + b.1, r) :: entries, Valid f e := by
  intro e hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact replayExponent (he a ha) (he b hb) hr
  · exact he e hm

end SchroderCert

open Polynomial
namespace SchroderCert

variable {R : Type*} [CommRing R]

/-- Add finite coefficient rows, padding the shorter row with zeros. -/
private def addRows : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addRows as bs

theorem coeffRow_addRows (a b : List R) : coeffRow (addRows a b) = coeffRow a + coeffRow b := by
  induction a generalizing b with
  | nil => simp [addRows, coeffRow]
  | cons a as ih =>
      cases b with
      | nil => simp [addRows, coeffRow]
      | cons b bs => simp only [addRows, coeffRow, ih, map_add]; ring

theorem coeffRow_scale (c : R) (a : List R) : coeffRow (a.map (c * ·)) = C c * coeffRow a := by
  induction a with
  | nil => simp [coeffRow]
  | cons a as ih => simp only [List.map_cons, coeffRow, ih, map_mul]; ring

/-- Multiply coefficient rows by the same recurrence as Horner evaluation. -/
private def mulRows : List R → List R → List R
  | [], _ => []
  | a :: as, bs => addRows (bs.map (a * ·)) (0 :: mulRows as bs)

theorem coeffRow_mulRows (a b : List R) : coeffRow (mulRows a b) = coeffRow a * coeffRow b := by
  induction a with
  | nil => simp [mulRows, coeffRow]
  | cons a as ih =>
      simp only [mulRows, coeffRow_addRows, coeffRow_scale, coeffRow, ih, map_zero, zero_add]
      ring

/-- Pad coefficient rows to the same length without changing the polynomial. -/
theorem coeffRow_pad (a : List R) (k : ℕ) :
    coeffRow (a ++ List.replicate k 0) = coeffRow a := by
  have hz : coeffRow (List.replicate k (0 : R)) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, coeffRow, ih]
  induction a with
  | nil => simpa [coeffRow] using hz
  | cons a as ih => simp [coeffRow, ih]

/-- Kernel-friendly row equality supplies the exact polynomial multiplication certificate. -/
theorem verifyMul (a b f q r : List R) (u v : ℕ)
    (h : mulRows a b ++ List.replicate u 0 =
      addRows (mulRows f q) r ++ List.replicate v 0) :
    coeffRow a * coeffRow b = coeffRow f * coeffRow q + coeffRow r := by
  simpa only [coeffRow_pad, coeffRow_mulRows, coeffRow_addRows] using congrArg coeffRow h

end SchroderCert

namespace SchroderCert

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Indices refer to earlier entries, most recent first. -/
private structure Operation (R : Type*) where
  left : ℕ
  right : ℕ
  quotient : List R
  remainder : List R
  padLeft : ℕ
  padRight : ℕ

private def runStep (f : List R) (rows : List (Entry R)) (op : Operation R) : Option (List (Entry R)) := do
  let a ← rows[op.left]?
  let b ← rows[op.right]?
  if mulRows a.2 b.2 ++ List.replicate op.padLeft 0 =
      addRows (mulRows f op.quotient) op.remainder ++ List.replicate op.padRight 0 then
    some ((a.1 + b.1, op.remainder) :: rows)
  else none

theorem runStep_sound (f : List R) (rows out : List (Entry R)) (op : Operation R)
    (hrows : ∀ e ∈ rows, Valid (coeffRow f) e) (h : runStep f rows op = some out) :
    ∀ e ∈ out, Valid (coeffRow f) e := by
  cases ha : rows[op.left]? with
  | none => simp [runStep, ha] at h
  | some a =>
    cases hb : rows[op.right]? with
    | none => simp [runStep, ha, hb] at h
    | some b =>
      by_cases hc : mulRows a.2 b.2 ++ List.replicate op.padLeft 0 =
          addRows (mulRows f op.quotient) op.remainder ++ List.replicate op.padRight 0
      · have ho : (a.1 + b.1, op.remainder) :: rows = out := by
          simpa [runStep, ha, hb, hc] using h
        rw [← ho]
        exact appendEntry hrows a b (List.mem_of_getElem? ha) (List.mem_of_getElem? hb)
          op.quotient op.remainder (verifyMul _ _ _ _ _ _ _ hc)
      · simp [runStep, ha, hb, hc] at h

private def runTrace (f : List R) (rows : List (Entry R)) : List (Operation R) → Option (List (Entry R))
  | [] => some rows
  | op :: ops => (runStep f rows op).bind fun ys => runTrace f ys ops

theorem runTrace_sound (f : List R) (steps : List (Operation R)) (rows out : List (Entry R))
    (hrows : ∀ e ∈ rows, Valid (coeffRow f) e) (h : runTrace f rows steps = some out) :
    ∀ e ∈ out, Valid (coeffRow f) e := by
  induction steps generalizing rows with
  | nil =>
      have he : rows = out := by simpa [runTrace] using h
      simpa [he] using hrows
  | cons op ops ih =>
      cases hs : runStep f rows op with
      | none => simp [runTrace, hs] at h
      | some ys => exact ih ys (runStep_sound f rows ys op hrows hs) (by simpa [runTrace, hs] using h)

omit [DecidableEq R] in
theorem baseRows_valid (f : List R) :
    ∀ e ∈ ([(1, [0, 1]), (0, [1])] : List (Entry R)), Valid (coeffRow f) e := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [Valid, coeffRow]

theorem selectTrace_sound (f : List R) (steps : List (Operation R)) (i : ℕ) (e : Entry R)
    (h : ((runTrace f [(1, [0, 1]), (0, [1])] steps).bind fun rows => rows[i]?) = some e) :
    Valid (coeffRow f) e := by
  cases ht : runTrace f [(1, [0, 1]), (0, [1])] steps with
  | none => simp [ht] at h
  | some rows =>
      have he : rows[i]? = some e := by simpa [ht] using h
      exact runTrace_sound f steps _ rows (baseRows_valid f) ht e (List.mem_of_getElem? he)

end SchroderCert

open Polynomial
namespace SchroderCert

variable {R : Type*} [CommRing R]

theorem coeffRow_add_eq (a b c : List R) (u v : ℕ)
    (h : addRows a b ++ List.replicate u 0 = c ++ List.replicate v 0) :
    coeffRow a + coeffRow b = coeffRow c := by
  simpa only [coeffRow_pad, coeffRow_addRows] using congrArg coeffRow h

theorem coprimeFromRows (f result diff q inverse : List R) (e : ℕ)
    (hresult : Valid (coeffRow f) (e, result))
    (hdiff : coeffRow diff + X = coeffRow result)
    (hinverse : coeffRow diff * coeffRow inverse = coeffRow f * coeffRow q + 1) :
    IsCoprime (coeffRow f) (X ^ e - X) := by
  have hp : coeffRow diff = coeffRow result - X := eq_sub_of_add_eq hdiff
  apply coprimeOfInverse (b := coeffRow inverse)
  have hmk : AdjoinRoot.mk (coeffRow f) (X ^ e - X) = AdjoinRoot.mk (coeffRow f) (coeffRow diff) := by
    rw [hp, map_sub, map_sub, map_pow]
    exact congrArg (fun x => x - AdjoinRoot.mk (coeffRow f) X) hresult.symm
  rw [hmk, replayMul hinverse, map_one]

end SchroderCert

open Polynomial Finset OMA.S_oeis_a006318
namespace SchroderCert

private def chooseFast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private theorem chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

private def schroderFast (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), chooseFast (n + k) (2 * k) * (chooseFast (2 * k) k / (k + 1))

private theorem schroderFast_eq (n : ℕ) : schroderFast n = schroder n := by
  simp [schroderFast, schroder, chooseFast_eq, catalan_eq_centralBinom_div, Nat.centralBinom]

private def inputRow (p : ℕ) : ℕ → List (ZMod p)
  | 0 => [schroderFast 0]
  | n + 1 => schroderFast (n + 1) :: inputRow p n

theorem coeffRow_inputRow (p n : ℕ) : coeffRow (inputRow p n) = schroderPoly p n := by
  induction n with
  | zero => simp [inputRow, coeffRow, schroderPoly, schroderFast_eq]
  | succ n ih =>
    rw [inputRow, coeffRow, ih, schroderFast_eq]
    change C (↑(schroder (n + 1)) : ZMod p) +
      X * (∑ k ∈ range (n + 1), C (↑(schroder k) : ZMod p) * X ^ (n - k)) =
      ∑ k ∈ range ((n + 1) + 1), C (↑(schroder k) : ZMod p) * X ^ (n + 1 - k)
    rw [sum_range_succ (f := fun k => C (↑(schroder k) : ZMod p) * X ^ (n + 1 - k))]
    simp only [Nat.sub_self, pow_zero, mul_one, mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.succ_sub hk', pow_succ]
    ring

end SchroderCert

/-! Local prototype. The following degree and Rabin proofs are adapted verbatim
from @Alewawa's merged reduction `oeis-a006318.R1`, PR #175412.
They are not publicly accessible from that module because they were private. -/

open Finset Polynomial OMA.S_oeis_a006318
namespace SchroderCert

theorem schroder_degree (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).natDegree = n := by
  unfold schroderPoly
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [schroder]
    · intro k hk hne
      have hkn : k < n + 1 := mem_range.mp hk
      have h : n ≠ n - k := by omega
      simp [h]
    · simp

theorem irreducible_of_full_degree_factor {K : Type*} [Field K]
    {f g : K[X]} (hf : f ≠ 0) (hg : Irreducible g)
    (hd : g ∣ f) (hdeg : g.natDegree = f.natDegree) : Irreducible f := by
  obtain ⟨u, rfl⟩ := hd
  have hu : u ≠ 0 := by rintro rfl; simp at hf
  rw [natDegree_mul hg.ne_zero hu] at hdeg
  have hzero : u.natDegree = 0 := by omega
  have hunit : IsUnit u := by
    rw [eq_C_of_natDegree_eq_zero hzero]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro he
      exact hu ((eq_C_of_natDegree_eq_zero hzero).trans (by simp [he]))))
  exact (irreducible_mul_isUnit hunit).mpr hg

/-- Rabin's test, with one coprimality check for each prime divisor of the degree. -/
theorem rabin {p n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hn : 0 < n) (hdeg : f.natDegree = n) :
    Irreducible f ↔
      f ∣ X ^ (p^n) - X ∧
      ∀ r : ℕ, r.Prime → r ∣ n → IsCoprime f (X ^ (p^(n/r)) - X) := by
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcriterion {g : (ZMod p)[X]} (hg : Irreducible g) (d : ℕ) :
      g.natDegree ∣ d ↔ g ∣ X ^ (p^d) - X := by
    simpa only [hcard] using hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
  constructor
  · intro hf
    refine ⟨(hcriterion hf n).mp (hdeg ▸ dvd_rfl), ?_⟩
    intro r hr hrd
    rcases hf.isCoprime_or_dvd (X ^ (p^(n/r)) - X) with hc | hd
    · exact hc
    · have h := (hcriterion hf (n/r)).mpr hd
      rw [hdeg] at h
      have hpos : 0 < n/r := Nat.div_pos (Nat.le_of_dvd hn hrd) hr.pos
      exact (not_le_of_gt (Nat.div_lt_self hn hr.one_lt) (Nat.le_of_dvd hpos h)).elim
  · rintro ⟨hfull, hcop⟩
    have hfpos : 0 < f.natDegree := hdeg ▸ hn
    have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hfpos
    obtain ⟨g, hg, hgf⟩ := exists_irreducible_of_natDegree_pos hfpos
    have hd : g.natDegree ∣ n := (hcriterion hg n).mpr (hgf.trans hfull)
    apply irreducible_of_full_degree_factor hf0 hg hgf
    rw [hdeg]
    obtain ⟨s, hs⟩ := hd
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; omega
    by_cases hs1 : s = 1
    · simpa [hs1] using hs.symm
    obtain ⟨r, hr, hrD⟩ := Nat.exists_prime_and_dvd hs1
    have hrN : r ∣ n := hs ▸ dvd_mul_of_dvd_right hrD _
    have hd' : g.natDegree ∣ n/r := by
      rw [hs, Nat.mul_div_assoc _ hrD]
      exact dvd_mul_right _ _
    exact (hg.not_isUnit ((hcop r hr hrN).isUnit_of_dvd' hgf
      ((hcriterion hg (n/r)).mp hd'))).elim


end SchroderCert

open Polynomial OMA.S_oeis_a006318
namespace SchroderCert

private structure GCDWitness (p : ℕ) where
  index : ℕ
  result : List (ZMod p)
  difference : List (ZMod p)
  quotient : List (ZMod p)
  inverse : List (ZMod p)
  mulPadLeft : ℕ
  mulPadRight : ℕ
  addPadLeft : ℕ
  addPadRight : ℕ

private def select {p : ℕ} (f : List (ZMod p)) (trace : List (Operation (ZMod p))) (i : ℕ) :
    Option (Entry (ZMod p)) :=
  (runTrace f [(1, [0, 1]), (0, [1])] trace).bind fun rows => rows[i]?

private def checkGCD {p : ℕ} (f : List (ZMod p)) (trace : List (Operation (ZMod p)))
    (e : ℕ) (g : GCDWitness p) : Bool :=
  decide (select f trace g.index = some (e, g.result) ∧
    addRows g.difference [0, 1] ++ List.replicate g.addPadLeft 0 =
      g.result ++ List.replicate g.addPadRight 0 ∧
    mulRows g.difference g.inverse ++ List.replicate g.mulPadLeft 0 =
      addRows (mulRows f g.quotient) [1] ++ List.replicate g.mulPadRight 0)

theorem checkGCD_sound {p : ℕ} (f : List (ZMod p)) (trace : List (Operation (ZMod p)))
    (e : ℕ) (g : GCDWitness p) (h : checkGCD f trace e g = true) :
    IsCoprime (coeffRow f) (X ^ e - X) := by
  unfold checkGCD at h
  have hh := of_decide_eq_true h
  obtain ⟨hselect, hadd, hmul⟩ := hh
  apply coprimeFromRows f g.result g.difference g.quotient g.inverse e
  · exact selectTrace_sound f trace g.index (e, g.result) hselect
  · simpa [coeffRow] using coeffRow_add_eq _ _ _ _ _ hadd
  · simpa [coeffRow] using verifyMul _ _ _ _ _ _ _ hmul

theorem irreducibleFromTrace {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (f : List (ZMod p)) (trace : List (Operation (ZMod p))) (i : ℕ)
    (hf : f = inputRow p n)
    (hfull : select f trace i = some (p ^ n, [0, 1]))
    (hcop : ∀ r ∈ n.primeFactors, ∃ g : GCDWitness p, checkGCD f trace (p ^ (n / r)) g = true) :
    Irreducible (schroderPoly p n) := by
  let : Fact p.Prime := ⟨hp⟩
  have he : coeffRow f = schroderPoly p n := hf ▸ coeffRow_inputRow p n
  apply (rabin hn (schroder_degree p n)).mpr
  constructor
  · rw [← he]
    apply dvdOfFrobenius
    have h := selectTrace_sound f trace i (p ^ n, [0, 1]) hfull
    simpa [Valid, coeffRow] using h.symm
  · intro r hr hd
    rw [← he]
    obtain ⟨g, hg⟩ := hcop r (Nat.mem_primeFactors.mpr ⟨hr, hd, hn.ne'⟩)
    exact checkGCD_sound f trace _ g hg

end SchroderCert

open SchroderCert Polynomial


private def f5 : List (ZMod 7) := [2, 6, 1, 6, 2, 1]
private def rows5 : List (Operation (ZMod 7)) := [
  ⟨1, 0, [], [0, 1], 4, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 3, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 2, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 1, 0⟩,
  ⟨1, 0, [5, 5, 1], [4, 2, 5, 1, 1], 0, 0⟩,
  ⟨6, 0, [], [4, 2, 5, 1, 1], 1, 0⟩,
  ⟨1, 1, [3, 5, 0, 1], [3, 2, 4, 3, 2], 0, 0⟩,
  ⟨1, 0, [4, 3, 1, 2], [4, 5, 4, 3], 0, 0⟩,
  ⟨1, 1, [4, 0, 4, 4], [1, 2, 2, 6, 4], 0, 0⟩,
  ⟨1, 0, [0, 3, 5], [4, 0, 1, 5, 2], 0, 0⟩,
  ⟨11, 0, [], [4, 0, 1, 5, 2], 1, 0⟩,
  ⟨1, 1, [0, 2, 5, 4], [2, 3, 0, 0, 4], 0, 0⟩,
  ⟨1, 0, [1, 4, 4, 1], [6, 5, 4, 5, 6], 0, 0⟩,
  ⟨1, 1, [5, 3, 3, 2], [1, 4, 1, 1, 1], 0, 0⟩,
  ⟨1, 0, [6, 2, 6, 6], [1, 3, 0, 2, 3], 0, 0⟩,
  ⟨16, 0, [], [1, 3, 0, 2, 3], 1, 0⟩,
  ⟨1, 1, [2, 4, 1, 2], [4, 0, 2, 6, 5], 0, 0⟩,
  ⟨1, 0, [5, 2, 5, 1], [1, 6, 3, 5, 2], 0, 0⟩,
  ⟨1, 1, [6, 5, 3, 4], [4, 3, 2, 2, 3], 0, 0⟩,
  ⟨1, 0, [4, 1, 0, 6], [3, 1, 1, 6, 1], 0, 0⟩,
  ⟨21, 0, [], [3, 1, 1, 6, 1], 1, 0⟩,
  ⟨1, 1, [6, 5, 3, 1], [4, 2, 0, 5, 3], 0, 0⟩,
  ⟨1, 0, [6, 2, 3, 3], [0, 5, 3, 0, 6], 0, 0⟩,
  ⟨1, 1, [2, 3, 5, 2], [5, 5, 2, 5, 5], 0, 0⟩,
  ⟨1, 0, [0, 5, 5, 2], [0, 1], 0, 0⟩]

private def selected5 : Option (Entry (ZMod 7)) :=
  select f5 rows5 0

theorem selected5_eq : selected5 = some (7^5, [0, 1]) := by
  decide +kernel


theorem irreducible5 : Irreducible (OMA.S_oeis_a006318.schroderPoly 7 5) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f5 rows5 0
  · decide +kernel
  · exact selected5_eq
  intro r hr
  have hs : (5 : ℕ).primeFactors = {5} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  subst r
  · exact ⟨⟨20, [4, 2, 5, 1, 1], [4, 1, 5, 1, 1], [5, 0, 6, 2], [1, 2, 6, 1, 2], 0, 0, 0, 0⟩, by decide +kernel⟩


private def f6 : List (ZMod 19) := [1, 14, 14, 3, 6, 2, 1]
private def rows6 : List (Operation (ZMod 19)) := [
  ⟨1, 0, [], [0, 1], 5, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 4, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 3, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 2, 0⟩,
  ⟨0, 0, [17, 17, 1], [2, 11, 17, 1, 4, 13], 0, 0⟩,
  ⟨0, 0, [18, 18, 9, 13, 17], [5, 2, 18, 9, 11, 1], 0, 0⟩,
  ⟨3, 0, [4, 9, 1], [15, 11, 7, 5, 13, 10], 0, 0⟩,
  ⟨8, 0, [], [15, 11, 7, 5, 13, 10], 1, 0⟩,
  ⟨1, 1, [16, 18, 5, 3, 5], [0, 12, 2, 7, 16, 9], 0, 0⟩,
  ⟨1, 0, [4, 15, 7, 2, 14], [15, 14, 3, 3, 11, 12], 0, 0⟩,
  ⟨1, 1, [0, 11, 5, 12, 5], [0, 8, 4, 2, 10, 17], 0, 0⟩,
  ⟨0, 0, [10, 10, 12, 9, 4], [9, 2, 0, 2, 2, 11], 0, 0⟩,
  ⟨0, 0, [12, 10, 3, 11, 7], [12, 10, 16, 16, 5, 13], 0, 0⟩,
  ⟨3, 0, [4, 9, 5, 5, 4], [5, 6, 1, 13, 10, 13], 0, 0⟩,
  ⟨15, 0, [], [5, 6, 1, 13, 10, 13], 1, 0⟩,
  ⟨1, 1, [3, 4, 17, 17, 17], [3, 14, 7, 12, 0, 4], 0, 0⟩,
  ⟨1, 0, [7, 15, 5, 12, 14], [8, 13, 18, 13, 9, 9], 0, 0⟩,
  ⟨1, 1, [18, 15, 7, 6, 16], [10, 7, 16, 14, 15, 3], 0, 0⟩,
  ⟨0, 0, [2, 6, 16, 15, 9], [3, 11, 13, 4, 13, 9], 0, 0⟩,
  ⟨0, 0, [8, 4, 10, 15, 5], [1, 7, 2, 18, 15, 18], 0, 0⟩,
  ⟨3, 0, [5, 9, 12, 11, 10], [3, 9, 12, 8, 6, 6], 0, 0⟩,
  ⟨22, 0, [], [3, 9, 12, 8, 6, 6], 1, 0⟩,
  ⟨1, 1, [1, 15, 11, 0, 17], [8, 6, 13, 11, 7, 11], 0, 0⟩,
  ⟨1, 0, [3, 12, 0, 14, 9], [2, 17, 17, 0, 18, 16], 0, 0⟩,
  ⟨1, 1, [4, 2, 7, 7, 7], [3, 0, 1, 16, 9, 5], 0, 0⟩,
  ⟨0, 0, [6, 18, 11, 2, 6], [3, 12, 1, 12, 5, 6], 0, 0⟩,
  ⟨0, 0, [7, 9, 15, 7, 17], [2, 3, 6, 17, 1, 16], 0, 0⟩,
  ⟨3, 0, [10, 2, 6, 1, 9], [13, 12, 18, 6, 9, 6], 0, 0⟩,
  ⟨29, 0, [], [13, 12, 18, 6, 9, 6], 1, 0⟩,
  ⟨1, 1, [10, 4, 17, 17, 17], [7, 16, 0, 0, 4, 17], 0, 0⟩,
  ⟨1, 0, [6, 0, 17, 11, 7], [9, 18, 8, 6, 4, 7], 0, 0⟩,
  ⟨1, 1, [7, 14, 2, 14, 4], [4, 17, 17, 7, 10, 10], 0, 0⟩,
  ⟨0, 0, [12, 7, 1, 0, 5], [4, 18, 6, 11, 1, 6], 0, 0⟩,
  ⟨0, 0, [0, 6, 18, 16, 17], [16, 5, 4, 9, 5, 6], 0, 0⟩,
  ⟨3, 0, [11, 9, 12, 13, 4], [0, 18, 0, 6, 0, 3], 0, 0⟩,
  ⟨36, 0, [], [0, 18, 0, 6, 0, 3], 1, 0⟩,
  ⟨1, 1, [7, 7, 18, 1, 9], [12, 9, 15, 8, 11, 16], 0, 0⟩,
  ⟨1, 0, [15, 11, 15, 13, 10], [4, 14, 11, 15, 15, 13], 0, 0⟩,
  ⟨1, 1, [11, 18, 16, 11, 9], [0, 6, 0, 18, 12, 3], 0, 0⟩,
  ⟨0, 0, [15, 15, 14, 16, 9], [4, 3, 1, 8, 13, 12], 0, 0⟩,
  ⟨0, 0, [16, 17, 0, 5, 11], [0, 11, 11, 7, 1, 3], 0, 0⟩,
  ⟨3, 0, [0, 5, 14, 18, 1], [0, 1], 0, 0⟩]

private def selected6 : Option (Entry (ZMod 19)) :=
  select f6 rows6 0

theorem selected6_eq : selected6 = some (19^6, [0, 1]) := by
  decide +kernel


theorem irreducible6 : Irreducible (OMA.S_oeis_a006318.schroderPoly 19 6) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f6 rows6 0
  · decide +kernel
  · exact selected6_eq
  intro r hr
  have hs : (6 : ℕ).primeFactors = {2, 3} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨21, [3, 9, 12, 8, 6, 6], [3, 8, 12, 8, 6, 6], [15, 13, 3, 10, 10], [18, 1, 0, 3, 16, 8], 0, 0, 0, 0⟩, by decide +kernel⟩
  · exact ⟨⟨28, [5, 6, 1, 13, 10, 13], [5, 5, 1, 13, 10, 13], [8, 18, 11, 4], [17, 9, 17, 1, 12], 0, 0, 0, 0⟩, by decide +kernel⟩


private def f7 : List (ZMod 3) := [2, 0, 1, 0, 1, 0, 2, 1]
private def rows7 : List (Operation (ZMod 3)) := [
  ⟨1, 0, [], [0, 1], 6, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 5, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 4, 0⟩,
  ⟨4, 0, [], [0, 0, 0, 1], 4, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 1], 1, 0⟩,
  ⟨1, 0, [1, 1, 1], [1, 1, 0, 2, 1, 2], 0, 0⟩,
  ⟨7, 0, [], [1, 1, 0, 2, 1, 2], 2, 0⟩,
  ⟨1, 1, [2, 2, 2, 1], [0, 1, 1, 0, 2, 0, 2], 0, 0⟩,
  ⟨1, 0, [2, 0, 2, 0, 1], [2, 1, 2, 1, 1, 2, 1], 0, 0⟩,
  ⟨10, 0, [], [2, 1, 2, 1, 1, 2, 1], 1, 0⟩,
  ⟨1, 1, [2, 2, 1, 2, 2, 1], [0, 0, 2, 2, 0, 2], 0, 0⟩,
  ⟨1, 0, [2, 1, 1, 0, 2], [2, 1, 0, 2, 2, 0, 2], 0, 0⟩,
  ⟨13, 0, [], [2, 1, 0, 2, 2, 0, 2], 1, 0⟩,
  ⟨1, 1, [0, 1, 1, 0, 1, 1], [1, 2, 2, 1, 0, 1, 1], 0, 0⟩,
  ⟨1, 0, [2, 0, 1, 0, 1, 2], [1, 2, 2, 0, 2, 0, 2], 0, 0⟩,
  ⟨16, 0, [], [1, 2, 2, 0, 2, 0, 2], 1, 0⟩,
  ⟨1, 1, [2, 1, 2, 0, 1, 1], [0, 2, 2, 1, 2, 2, 2], 0, 0⟩,
  ⟨1, 0, [1, 1, 0, 1, 2, 1], [1, 0, 2, 0, 0, 2, 1], 0, 0⟩,
  ⟨19, 0, [], [1, 0, 2, 0, 0, 2, 1], 1, 0⟩,
  ⟨1, 1, [2, 1, 2, 0, 2, 1], [0, 1, 1, 2, 2, 1], 0, 0⟩,
  ⟨1, 0, [0, 0, 2, 2, 1], [0, 1], 0, 0⟩]

private def selected7 : Option (Entry (ZMod 3)) :=
  select f7 rows7 0

theorem selected7_eq : selected7 = some (3^7, [0, 1]) := by
  decide +kernel


theorem irreducible7 : Irreducible (OMA.S_oeis_a006318.schroderPoly 3 7) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f7 rows7 0
  · decide +kernel
  · exact selected7_eq
  intro r hr
  have hs : (7 : ℕ).primeFactors = {7} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  subst r
  · exact ⟨⟨18, [0, 0, 0, 1], [0, 2, 0, 1], [1, 2, 2], [2, 1, 0, 1, 1, 0, 2], 0, 0, 0, 0⟩, by decide +kernel⟩


private def f8 : List (ZMod 19) := [14, 8, 1, 14, 14, 3, 6, 2, 1]
private def rows8 : List (Operation (ZMod 19)) := [
  ⟨1, 0, [], [0, 1], 7, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 6, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 5, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 4, 0⟩,
  ⟨0, 0, [1], [5, 11, 18, 5, 5, 16, 13, 17], 0, 0⟩,
  ⟨0, 0, [6, 7, 6, 0, 11, 16, 4], [17, 2, 3, 3, 9, 14, 9, 10], 0, 0⟩,
  ⟨3, 0, [14, 8, 10], [13, 4, 10, 18, 7, 13, 2, 17], 0, 0⟩,
  ⟨8, 0, [], [13, 4, 10, 18, 7, 13, 2, 17], 1, 0⟩,
  ⟨1, 1, [14, 1, 0, 17, 17, 3, 4], [11, 16, 7, 18, 13, 9, 8, 7], 0, 0⟩,
  ⟨1, 0, [12, 9, 8, 17, 7, 7, 5], [13, 11, 12, 8, 7, 0, 6, 18], 0, 0⟩,
  ⟨1, 1, [16, 11, 1, 17, 1, 14, 11], [11, 13, 7, 6, 2, 11, 18, 17], 0, 0⟩,
  ⟨0, 0, [16, 11, 13, 5, 17, 15, 4], [11, 4, 18, 0, 17, 4, 1, 15], 0, 0⟩,
  ⟨0, 0, [8, 1, 7, 6, 10, 17, 16], [9, 10, 13, 5, 16, 11, 6, 13], 0, 0⟩,
  ⟨3, 0, [3, 4, 6, 6, 2, 3, 6], [18, 16, 2, 13, 2, 17, 2, 9], 0, 0⟩,
  ⟨15, 0, [], [18, 16, 2, 13, 2, 17, 2, 9], 1, 0⟩,
  ⟨1, 1, [14, 2, 4, 9, 0, 7, 5], [14, 18, 14, 5, 2, 1, 15, 17], 0, 0⟩,
  ⟨1, 0, [1, 4, 2, 12, 7, 15, 1], [10, 9, 13, 7, 7, 18, 1, 17], 0, 0⟩,
  ⟨1, 1, [16, 5, 17, 18, 10, 8, 4], [10, 2, 4, 8, 8, 16, 15, 6], 0, 0⟩,
  ⟨0, 0, [18, 1, 2, 2, 4, 13, 17], [0, 15, 11, 12, 1, 9, 17, 3], 0, 0⟩,
  ⟨0, 0, [17, 6, 5, 14, 7, 8, 9], [9, 8, 14, 2, 1, 2, 5, 7], 0, 0⟩,
  ⟨3, 0, [0, 13, 6, 13, 9, 6, 5], [14, 17, 8, 13, 6, 12, 9, 11], 0, 0⟩,
  ⟨22, 0, [], [14, 17, 8, 13, 6, 12, 9, 11], 1, 0⟩,
  ⟨1, 1, [4, 10, 14, 18, 11, 13, 7], [7, 0, 5, 16, 14, 17, 1, 16], 0, 0⟩,
  ⟨1, 0, [1, 18, 12, 2, 11, 12, 5], [8, 11, 3, 16, 7, 15, 17, 13], 0, 0⟩,
  ⟨1, 1, [8, 7, 0, 15, 7, 14, 9], [13, 9, 6, 9, 2, 9, 0, 10], 0, 0⟩,
  ⟨0, 0, [11, 0, 15, 11, 18, 9, 5], [15, 13, 16, 9, 7, 6, 0, 15], 0, 0⟩,
  ⟨0, 0, [13, 14, 10, 1, 15, 6, 16], [5, 14, 4, 16, 18, 13, 14, 4], 0, 0⟩,
  ⟨3, 0, [3, 11, 11, 11, 15, 13, 14], [17, 8, 13, 18, 10, 14, 5, 14], 0, 0⟩,
  ⟨29, 0, [], [17, 8, 13, 18, 10, 14, 5, 14], 1, 0⟩,
  ⟨1, 1, [8, 14, 16, 11, 11, 14, 6], [6, 12, 10, 13, 3, 4, 18, 2], 0, 0⟩,
  ⟨1, 0, [10, 1, 1, 16, 12, 16, 9], [0, 6, 8, 2, 15, 4, 0, 18], 0, 0⟩,
  ⟨1, 1, [18, 7, 13, 11, 17, 7, 4], [12, 16, 8, 12, 6, 10, 4, 9], 0, 0⟩,
  ⟨0, 0, [15, 17, 4, 2, 4, 5, 5], [10, 7, 13, 10, 11, 10, 13, 14], 0, 0⟩,
  ⟨0, 0, [3, 16, 2, 8, 13, 10, 6], [1, 6, 17, 6, 15, 6, 4, 7], 0, 0⟩,
  ⟨3, 0, [1, 7, 14, 17, 6, 10, 12], [5, 14, 0, 9, 5, 11, 17, 11], 0, 0⟩,
  ⟨36, 0, [], [5, 14, 0, 9, 5, 11, 17, 11], 1, 0⟩,
  ⟨1, 1, [5, 11, 13, 0, 16, 18, 7], [12, 3, 16, 0, 12, 13, 18, 16], 0, 0⟩,
  ⟨1, 0, [14, 6, 3, 7, 17, 4, 5], [16, 6, 18, 8, 7, 5, 0, 4], 0, 0⟩,
  ⟨1, 1, [0, 3, 14, 9, 7, 7, 9], [11, 11, 2, 7, 14, 2, 13, 13], 0, 0⟩,
  ⟨0, 0, [6, 17, 9, 13, 5, 0, 17], [18, 13, 11, 14, 18, 2, 6], 0, 0⟩,
  ⟨0, 0, [5, 11, 5, 9, 17], [7, 8, 3, 11, 5, 8, 14, 2], 0, 0⟩,
  ⟨3, 0, [16, 17, 2, 12, 9, 2, 8], [2, 13, 4, 7, 7, 7, 12, 15], 0, 0⟩,
  ⟨43, 0, [], [2, 13, 4, 7, 7, 7, 12, 15], 1, 0⟩,
  ⟨1, 1, [8, 3, 4, 13, 1, 5, 16], [6, 3, 2, 12, 7, 15, 3, 18], 0, 0⟩,
  ⟨1, 0, [13, 0, 17, 5, 9, 6, 4], [1, 18, 6, 1, 9, 17, 16, 2], 0, 0⟩,
  ⟨1, 1, [0, 17, 14, 10, 8, 11, 1], [17, 7, 5, 1, 1, 7, 10, 9], 0, 0⟩,
  ⟨0, 0, [11, 5, 10, 0, 8, 18, 5], [2, 4, 9, 17, 12, 7, 6], 0, 0⟩,
  ⟨0, 0, [2, 1, 10, 12, 17], [14, 5, 16, 15, 12, 8, 17, 3], 0, 0⟩,
  ⟨3, 0, [2, 17, 5, 8, 11, 13, 6], [5, 3, 1, 17, 1, 2, 10, 18], 0, 0⟩,
  ⟨50, 0, [], [5, 3, 1, 17, 1, 2, 10, 18], 1, 0⟩,
  ⟨1, 1, [5, 3, 10, 13, 1, 16, 1], [12, 5, 2, 12, 6, 17, 13], 0, 0⟩,
  ⟨1, 0, [5, 14, 4, 9, 6, 6], [9, 15, 16, 14, 5, 17, 17, 4], 0, 0⟩,
  ⟨1, 1, [13, 8, 2, 9, 17], [0, 18, 6, 14, 4, 2, 16, 12], 0, 0⟩,
  ⟨0, 0, [15, 3, 15, 10, 8, 1, 11], [18, 9, 18, 9, 5, 3, 1, 12], 0, 0⟩,
  ⟨0, 0, [1, 6, 2, 18, 3, 2, 11], [6, 4, 6, 18, 0, 14, 7, 11], 0, 0⟩,
  ⟨3, 0, [12, 17, 18, 1, 15, 13, 6], [0, 1], 0, 0⟩]

private def selected8 : Option (Entry (ZMod 19)) :=
  select f8 rows8 0

theorem selected8_eq : selected8 = some (19^8, [0, 1]) := by
  decide +kernel


theorem irreducible8 : Irreducible (OMA.S_oeis_a006318.schroderPoly 19 8) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f8 rows8 0
  · decide +kernel
  · exact selected8_eq
  intro r hr
  have hs : (8 : ℕ).primeFactors = {2} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  subst r
  · exact ⟨⟨28, [17, 8, 13, 18, 10, 14, 5, 14], [17, 7, 13, 18, 10, 14, 5, 14], [5, 2, 15, 11, 10, 7], [12, 8, 0, 6, 11, 9, 10], 0, 0, 0, 0⟩, by decide +kernel⟩


private def f9 : List (ZMod 53) := [34, 34, 25, 4, 23, 37, 22, 6, 2, 1]
private def rows9 : List (Operation (ZMod 53)) := [
  ⟨1, 0, [], [0, 1], 8, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 7, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 5, 0⟩,
  ⟨2, 0, [], [0, 0, 0, 0, 0, 1], 4, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 0⟩,
  ⟨0, 0, [49, 30, 16, 31, 47, 51, 51, 1], [30, 17, 20, 0, 47, 4, 44, 22, 28], 0, 0⟩,
  ⟨2, 0, [51, 22, 50, 19, 28], [15, 9, 40, 27, 25, 38, 24, 11, 22], 0, 0⟩,
  ⟨1, 1, [47, 32, 36, 45, 14, 29, 35, 42], [44, 30, 16, 12, 6, 24, 17, 40, 12], 0, 0⟩,
  ⟨1, 0, [7, 12, 37, 19, 29, 34, 7, 52], [51, 41, 5, 3, 35, 24, 40, 16, 19], 0, 0⟩,
  ⟨10, 0, [], [51, 41, 5, 3, 35, 24, 40, 16, 19], 1, 0⟩,
  ⟨1, 1, [51, 3, 42, 19, 28, 50, 45, 43], [19, 14, 22, 6, 8, 44, 43, 23], 0, 0⟩,
  ⟨0, 0, [10, 20, 35, 25, 19, 52], [21, 42, 25, 13, 24, 6, 47, 46, 12], 0, 0⟩,
  ⟨2, 0, [12, 8, 5, 40, 46, 51, 27, 16], [27, 44, 28, 24, 22, 48, 40, 45, 29], 0, 0⟩,
  ⟨1, 1, [11, 13, 33, 10, 49, 6, 21, 38], [14, 47, 21, 20, 13, 13, 23, 52], 0, 0⟩,
  ⟨0, 0, [20, 50, 23, 10, 5, 1], [46, 49, 27, 29, 39, 43, 6, 6, 14], 0, 0⟩,
  ⟨2, 0, [37, 28, 51, 28, 34, 15, 45, 35], [37, 24, 32, 12, 26, 19, 6, 22, 27], 0, 0⟩,
  ⟨1, 1, [5, 14, 2, 42, 45, 6, 41, 37], [38, 46, 29, 3, 5, 3, 14, 39, 15], 0, 0⟩,
  ⟨1, 0, [7, 29, 46, 39, 3, 29, 43, 34], [2, 12, 32, 46, 29, 3, 10, 10, 4], 0, 0⟩,
  ⟨19, 0, [], [2, 12, 32, 46, 29, 3, 10, 10, 4], 1, 0⟩,
  ⟨1, 1, [50, 32, 1, 24, 32, 41, 48, 16], [0, 16, 20, 3, 44, 47, 28, 20, 22], 0, 0⟩,
  ⟨0, 0, [52, 1, 29, 20, 30, 17, 18, 7], [34, 0, 3, 13, 51, 17, 41, 43, 37], 0, 0⟩,
  ⟨2, 0, [37, 40, 50, 45, 34, 8, 34, 42], [29, 16, 24, 4, 50, 23, 9, 43, 52], 0, 0⟩,
  ⟨1, 1, [3, 12, 17, 12, 50, 21, 20, 44], [47, 20, 44, 10, 32, 26, 41, 52, 36], 0, 0⟩,
  ⟨0, 0, [26, 25, 25, 22, 18, 28, 39, 24], [0, 40, 13, 2, 11, 5, 7, 6, 2], 0, 0⟩,
  ⟨2, 0, [34, 36, 17, 11, 28, 7, 31, 51], [10, 52, 8, 33, 1, 21, 3, 19, 13], 0, 0⟩,
  ⟨1, 1, [7, 15, 14, 9, 10, 8, 16, 4], [27, 47, 15, 14, 13, 18, 41, 42, 2], 0, 0⟩,
  ⟨1, 0, [42, 3, 33, 38, 45, 11, 2, 26], [8, 26, 6, 7, 51, 12, 12, 23, 51], 0, 0⟩,
  ⟨28, 0, [], [8, 26, 6, 7, 51, 12, 12, 23, 51], 1, 0⟩,
  ⟨1, 1, [12, 16, 28, 46, 20, 21, 6, 4], [27, 47, 36, 4, 52, 43, 18, 30, 14], 0, 0⟩,
  ⟨0, 0, [35, 1, 1, 34, 12, 21, 24, 37], [16, 42, 30, 19, 15, 17, 42, 52], 0, 0⟩,
  ⟨2, 0, [34, 50, 30, 10, 17, 48, 2], [32, 16, 31, 34, 49, 51, 0, 42, 18], 0, 0⟩,
  ⟨1, 1, [8, 30, 8, 41, 20, 1], [37, 52, 13, 44, 27, 28, 10, 13], 0, 0⟩,
  ⟨0, 0, [6, 6, 33, 23, 28, 10], [52, 48, 17, 39, 47, 8, 17, 17, 5], 0, 0⟩,
  ⟨2, 0, [46, 7, 38, 1, 45, 20, 18, 37], [47, 36, 32, 17, 2, 51, 50, 35, 34], 0, 0⟩,
  ⟨1, 1, [41, 45, 49, 36, 45, 16, 14, 25], [38, 1, 10, 25, 3, 47, 43, 18, 25], 0, 0⟩,
  ⟨1, 0, [8, 16, 37, 18, 7, 46, 52, 2], [30, 16, 38, 17, 14, 43, 0, 3, 38], 0, 0⟩,
  ⟨37, 0, [], [30, 16, 38, 17, 14, 43, 0, 3, 38], 1, 0⟩,
  ⟨1, 1, [2, 52, 1, 4, 13, 4, 43, 13], [37, 25, 48, 16, 10, 36, 18, 0, 20], 0, 0⟩,
  ⟨0, 0, [42, 33, 6, 6, 38, 26, 48, 29], [47, 42, 52, 10, 40, 37, 6, 24, 24], 0, 0⟩,
  ⟨2, 0, [0, 12, 21, 33, 34, 6, 8, 11], [32, 14, 34, 13, 2, 4, 14, 37, 32], 0, 0⟩,
  ⟨1, 1, [2, 21, 44, 22, 35, 5, 0, 46], [21, 39, 46, 40, 2, 41, 37, 3, 20], 0, 0⟩,
  ⟨0, 0, [11, 13, 43, 48, 7, 25, 9, 29], [14, 27, 2, 3, 3, 7, 15, 44, 23], 0, 0⟩,
  ⟨2, 0, [26, 11, 41, 42, 42, 44, 45, 47], [41, 14, 37, 37, 37, 27, 2, 33, 28], 0, 0⟩,
  ⟨1, 1, [29, 44, 48, 37, 33, 11, 12, 52], [5, 23, 6, 8, 14, 18, 40, 29, 4], 0, 0⟩,
  ⟨1, 0, [33, 0, 27, 29, 30, 26, 31, 6], [37, 50, 17, 48, 41, 17, 44, 28, 7], 0, 0⟩,
  ⟨46, 0, [], [37, 50, 17, 48, 41, 17, 44, 28, 7], 1, 0⟩,
  ⟨1, 1, [30, 37, 11, 43, 43, 41, 29, 49], [31, 44, 51, 39, 5, 47, 42, 30, 30], 0, 0⟩,
  ⟨0, 0, [28, 14, 45, 12, 47, 34, 0, 52], [9, 28, 7, 1, 21, 37, 36, 5, 19], 0, 0⟩,
  ⟨2, 0, [20, 47, 1, 25, 19, 40, 36, 27], [24, 3, 51, 4, 13, 41, 21, 17, 47], 0, 0⟩,
  ⟨1, 1, [47, 13, 39, 49, 38, 26, 51, 43], [20, 1, 34, 32, 28, 24, 19, 35, 12], 0, 0⟩,
  ⟨0, 0, [46, 22, 46, 51, 28, 31, 22, 38], [2, 7, 19, 19, 8, 10, 1, 49, 19], 0, 0⟩,
  ⟨2, 0, [17, 45, 12, 23, 45, 18, 45, 45], [0, 27, 18, 32, 50, 21, 51, 35, 29], 0, 0⟩,
  ⟨1, 1, [29, 42, 12, 28, 45, 7, 27, 43], [25, 52, 2, 42, 10, 29, 29, 1, 38], 0, 0⟩,
  ⟨1, 0, [25, 14, 13, 12, 43, 12, 3, 42], [51, 38, 46, 13, 39, 4, 25, 49, 35], 0, 0⟩,
  ⟨55, 0, [], [51, 38, 46, 13, 39, 4, 25, 49, 35], 1, 0⟩,
  ⟨1, 1, [16, 7, 40, 13, 40, 35, 26, 6], [43, 20, 4, 25, 15, 38, 46, 47, 26], 0, 0⟩,
  ⟨0, 0, [20, 36, 0, 21, 26, 4, 32, 40], [3, 28, 27, 33, 51, 1, 0, 27, 46], 0, 0⟩,
  ⟨2, 0, [33, 12, 2, 52, 30, 10, 32, 20], [38, 12, 6, 19, 25, 2, 27, 34, 3], 0, 0⟩,
  ⟨1, 1, [25, 28, 45, 1, 50, 9, 1, 49], [7, 9, 12, 35, 26, 16, 2, 10, 15], 0, 0⟩,
  ⟨0, 0, [1, 6, 44, 43, 52, 11, 9, 13], [15, 47, 8, 32, 47, 31, 29, 37, 9], 0, 0⟩,
  ⟨2, 0, [28, 42, 42, 28, 44, 11, 45, 27], [42, 10, 52, 33, 24, 35, 44, 34, 22], 0, 0⟩,
  ⟨1, 1, [1, 40, 4, 37, 19, 26, 27, 28], [32, 16, 27, 3, 16, 47, 4, 50, 33], 0, 0⟩,
  ⟨1, 0, [6, 25, 26, 8, 4, 47, 28, 37], [27, 44, 14, 2, 39, 48, 7, 32, 16], 0, 0⟩,
  ⟨64, 0, [], [27, 44, 14, 2, 39, 48, 7, 32, 16], 1, 0⟩,
  ⟨1, 1, [16, 11, 10, 15, 38, 13, 35, 44], [26, 27, 41, 45, 14, 12, 0, 52, 41], 0, 0⟩,
  ⟨0, 0, [42, 42, 50, 29, 17, 36, 1, 38], [43, 32, 8, 14, 43, 35, 37, 21], 0, 0⟩,
  ⟨2, 0, [33, 19, 43, 49, 16, 9, 18], [39, 34, 35, 20, 40, 18, 8, 6, 34], 0, 0⟩,
  ⟨1, 1, [52, 13, 13, 15, 36, 17], [28, 12, 5, 19, 26, 50, 35, 23, 37], 0, 0⟩,
  ⟨0, 0, [35, 0, 44, 42, 15, 51, 24, 44], [18, 12, 14, 28, 2, 15, 19, 27, 48], 0, 0⟩,
  ⟨2, 0, [26, 34, 39, 0, 48, 21, 9, 42], [30, 47, 42, 15, 40, 8, 27, 49, 14], 0, 0⟩,
  ⟨1, 1, [7, 45, 33, 27, 29, 22, 51, 25], [33, 42, 47, 6, 43, 28, 19, 23, 29], 0, 0⟩,
  ⟨1, 0, [29, 37, 4, 11, 11, 51, 30, 35], [4, 37, 1, 23, 17, 8, 21, 51, 42], 0, 0⟩,
  ⟨73, 0, [], [4, 37, 1, 23, 17, 8, 21, 51, 42], 1, 0⟩,
  ⟨1, 1, [17, 27, 6, 29, 1, 7, 14, 15], [21, 19, 42, 21, 11, 51, 17, 10, 6], 0, 0⟩,
  ⟨0, 0, [5, 31, 51, 14, 47, 45, 48, 36], [6, 51, 7, 3, 19, 9, 3, 47, 21], 0, 0⟩,
  ⟨2, 0, [32, 8, 28, 23, 11, 39, 9, 34], [49, 20, 3, 41, 11, 24, 40, 41, 50], 0, 0⟩,
  ⟨1, 1, [12, 30, 11, 34, 49, 49, 32, 17], [52, 32, 37, 12, 5, 14, 45, 24, 38], 0, 0⟩,
  ⟨0, 0, [20, 15, 8, 38, 39, 4, 49, 13], [10, 18, 39, 7, 8, 36, 21, 4, 11], 0, 0⟩,
  ⟨2, 0, [52, 19, 15, 27, 51, 47, 28, 20], [47, 46, 4, 6, 7, 45, 5, 27, 23], 0, 0⟩,
  ⟨1, 1, [24, 30, 8, 33, 3, 7, 5, 15], [26, 8, 7, 46, 49, 51, 5, 23, 1], 0, 0⟩,
  ⟨1, 0, [11, 43, 13, 28, 8, 7, 33, 23], [0, 1], 0, 0⟩]

private def selected9 : Option (Entry (ZMod 53)) :=
  select f9 rows9 0

theorem selected9_eq : selected9 = some (53^9, [0, 1]) := by
  decide +kernel


theorem irreducible9 : Irreducible (OMA.S_oeis_a006318.schroderPoly 53 9) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f9 rows9 0
  · decide +kernel
  · exact selected9_eq
  intro r hr
  have hs : (9 : ℕ).primeFactors = {3} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  subst r
  · exact ⟨⟨54, [8, 26, 6, 7, 51, 12, 12, 23, 51], [8, 25, 6, 7, 51, 12, 12, 23, 51], [3, 40, 50, 27, 1, 34, 35, 17], [46, 39, 50, 16, 48, 16, 41, 40, 18], 0, 0, 0, 0⟩, by decide +kernel⟩


private def f10 : List (ZMod 109) := [38, 88, 57, 56, 62, 67, 90, 22, 6, 2, 1]
private def rows10 : List (Operation (ZMod 109)) := [
  ⟨1, 0, [], [0, 1], 9, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 8, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 6, 0⟩,
  ⟨2, 0, [], [0, 0, 0, 0, 0, 1], 5, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 2, 0⟩,
  ⟨1, 0, [103, 107, 107, 1], [10, 59, 49, 43, 74, 36, 88, 57, 84, 87], 0, 0⟩,
  ⟨1, 1, [42, 19, 87, 103, 107, 107, 1], [39, 51, 40, 37, 43, 14, 60, 4, 38, 47], 0, 0⟩,
  ⟨0, 0, [14, 61, 68, 108, 13, 0, 68, 26, 29], [8, 101, 23, 29, 53, 22, 47, 45, 84, 50], 0, 0⟩,
  ⟨2, 0, [1, 69, 78, 38, 68, 31, 90, 83, 99], [42, 80, 104, 93, 107, 56, 90, 98, 5, 108], 0, 0⟩,
  ⟨1, 1, [72, 79, 98, 26, 26, 76, 2, 21, 102], [53, 17, 40, 43, 58, 7, 108, 40, 91, 100], 0, 0⟩,
  ⟨1, 0, [77, 68, 19, 40, 16, 87, 5, 64, 9], [63, 63, 73, 105, 7, 44, 50, 12, 82, 46], 0, 0⟩,
  ⟨12, 0, [], [63, 63, 73, 105, 7, 44, 50, 12, 82, 46], 1, 0⟩,
  ⟨1, 1, [94, 77, 1, 58, 21, 79, 62, 42, 45], [70, 10, 14, 19, 72, 74, 54, 15, 12, 106], 0, 0⟩,
  ⟨0, 0, [29, 34, 89, 98, 41, 18, 71, 19, 9], [92, 63, 28, 30, 92, 68, 22, 53, 4, 42], 0, 0⟩,
  ⟨2, 0, [86, 66, 47, 8, 54, 103, 107, 91, 79], [21, 16, 62, 99, 19, 53, 92, 83, 89, 46], 0, 0⟩,
  ⟨1, 1, [28, 94, 77, 81, 64, 65, 50, 78, 20], [97, 106, 33, 7, 107, 68, 63, 41, 69, 66], 0, 0⟩,
  ⟨1, 0, [54, 10, 59, 101, 48, 41, 19, 33, 93], [94, 63, 23, 84, 67, 38, 54, 86, 63, 2], 0, 0⟩,
  ⟨1, 1, [67, 21, 102, 66, 100, 70, 31, 69, 105], [105, 27, 29, 96, 72, 21, 93, 28, 42, 61], 0, 0⟩,
  ⟨0, 0, [17, 95, 73, 82, 98, 85, 25, 80, 15], [24, 19, 57, 42, 106, 64, 84, 83, 80, 47], 0, 0⟩,
  ⟨2, 0, [56, 104, 106, 23, 102, 86, 93, 99, 94], [19, 86, 0, 100, 29, 98, 27, 106, 70, 35], 0, 0⟩,
  ⟨1, 1, [39, 80, 103, 91, 83, 12, 85, 50, 29], [75, 108, 57, 67, 63, 97, 99, 53, 92, 53], 0, 0⟩,
  ⟨1, 0, [80, 34, 84, 29, 77, 95, 49, 59, 2], [20, 61, 63, 71, 79, 104, 46, 21, 16, 35], 0, 0⟩,
  ⟨23, 0, [], [20, 61, 63, 71, 79, 104, 46, 21, 16, 35], 1, 0⟩,
  ⟨1, 1, [108, 5, 28, 40, 39, 6, 88, 87, 26], [2, 49, 107, 100, 37, 60, 23, 97, 5, 75], 0, 0⟩,
  ⟨0, 0, [25, 56, 6, 10, 94, 79, 81, 73, 66], [35, 10, 63, 45, 36, 91, 42, 89, 7, 90], 0, 0⟩,
  ⟨2, 0, [0, 13, 37, 35, 19, 74, 25, 72, 98], [46, 97, 108, 24, 19, 75, 34, 48, 48, 98], 0, 0⟩,
  ⟨1, 1, [68, 68, 34, 60, 76, 104, 74, 102, 34], [58, 89, 7, 65, 50, 14, 27, 16, 46, 74], 0, 0⟩,
  ⟨1, 0, [85, 8, 107, 65, 69, 13, 30, 96, 58], [92, 83, 45, 78, 70, 84, 94, 73, 99, 108], 0, 0⟩,
  ⟨1, 1, [2, 85, 45, 68, 59, 59, 81, 107, 26], [18, 51, 83, 10, 0, 48, 68, 83, 31, 70], 0, 0⟩,
  ⟨0, 0, [25, 63, 63, 36, 76, 38, 96, 99, 104], [28, 76, 41, 84, 51, 9, 77, 103, 98, 28], 0, 0⟩,
  ⟨2, 0, [54, 70, 96, 2, 55, 51, 29, 5, 81], [88, 51, 89, 107, 69, 30, 83, 75, 3, 4], 0, 0⟩,
  ⟨1, 1, [25, 71, 12, 40, 53, 94, 103, 105, 21], [52, 12, 52, 79, 2, 59, 4, 79, 5, 108], 0, 0⟩,
  ⟨1, 0, [84, 33, 27, 87, 37, 23, 12, 25, 105], [76, 76, 8, 45, 81, 40, 4, 33, 54, 61], 0, 0⟩,
  ⟨34, 0, [], [76, 76, 8, 45, 81, 40, 4, 33, 54, 61], 1, 0⟩,
  ⟨1, 1, [87, 105, 8, 78, 36, 10, 58, 18, 15], [72, 15, 10, 71, 17, 75, 77, 107, 97, 47], 0, 0⟩,
  ⟨0, 0, [104, 53, 36, 28, 13, 82, 83, 13, 29], [33, 41, 60, 63, 62, 54, 53, 60, 21, 47], 0, 0⟩,
  ⟨2, 0, [36, 106, 30, 82, 46, 17, 58, 47, 33], [50, 63, 107, 72, 16, 8, 102, 8, 64, 67], 0, 0⟩,
  ⟨1, 1, [41, 55, 12, 91, 30, 47, 4, 63, 29], [76, 60, 79, 5, 20, 93, 13, 34, 45, 9], 0, 0⟩,
  ⟨1, 0, [86, 25, 84, 26, 40, 69, 3, 96, 58], [96, 33, 9, 100, 85, 56, 64, 101, 14, 94], 0, 0⟩,
  ⟨1, 1, [29, 31, 104, 92, 102, 56, 92, 103, 81], [96, 49, 81, 87, 1, 9, 75, 86, 72, 47], 0, 0⟩,
  ⟨0, 0, [37, 79, 84, 88, 28, 7, 1, 61, 29], [71, 98, 32, 28, 88, 17, 42, 42, 17, 62], 0, 0⟩,
  ⟨2, 0, [20, 81, 66, 68, 57, 1, 73, 75, 51], [61, 46, 93, 104, 68, 107, 26, 43, 32, 36], 0, 0⟩,
  ⟨1, 1, [79, 17, 69, 84, 12, 81, 24, 88, 29], [77, 105, 77, 60, 69, 32, 3, 74, 63, 16], 0, 0⟩,
  ⟨1, 0, [21, 40, 104, 15, 90, 19, 73, 102, 31], [84, 39, 62, 25, 53, 61, 15, 94, 34, 24], 0, 0⟩,
  ⟨45, 0, [], [84, 39, 62, 25, 53, 61, 15, 94, 34, 24], 1, 0⟩,
  ⟨1, 1, [47, 101, 20, 23, 76, 65, 53, 44, 31], [38, 104, 46, 84, 76, 79, 2, 98, 21, 6], 0, 0⟩,
  ⟨0, 0, [85, 39, 22, 75, 88, 77, 60, 71, 36], [67, 32, 76, 41, 63, 18, 79, 82, 45, 26], 0, 0⟩,
  ⟨2, 0, [22, 87, 62, 18, 29, 103, 3, 62, 79], [105, 59, 84, 25, 10, 68, 13, 41, 1, 11], 0, 0⟩,
  ⟨1, 1, [95, 30, 1, 37, 8, 93, 39, 7, 22], [7, 20, 63, 90, 96, 10, 70, 45, 75, 60], 0, 0⟩,
  ⟨1, 0, [65, 8, 32, 88, 81, 74, 49, 1, 6], [9, 86, 33, 79, 95, 49, 41, 95, 63, 9], 0, 0⟩,
  ⟨1, 1, [34, 75, 94, 61, 68, 43, 104, 56, 3], [65, 106, 72, 91, 86, 99, 47, 42, 65, 106], 0, 0⟩,
  ⟨0, 0, [58, 19, 108, 61, 58, 29, 48, 28, 9], [59, 106, 69, 41, 46, 85, 41, 102, 3, 4], 0, 0⟩,
  ⟨2, 0, [107, 71, 72, 106, 78, 8, 94, 98, 36], [62, 18, 89, 54, 57, 33, 71, 88, 63, 79], 0, 0⟩,
  ⟨1, 1, [81, 27, 73, 20, 1, 18, 91, 101, 16], [76, 103, 19, 103, 66, 22, 34, 97, 98, 36], 0, 0⟩,
  ⟨1, 0, [74, 93, 41, 18, 5, 4, 17, 71, 10], [47, 106, 87, 49, 27, 55, 99, 23, 24, 37], 0, 0⟩,
  ⟨56, 0, [], [47, 106, 87, 49, 27, 55, 99, 23, 24, 37], 1, 0⟩,
  ⟨1, 1, [68, 25, 34, 93, 26, 65, 21, 19, 61], [61, 87, 56, 64, 63, 43, 49, 40, 88, 39], 0, 0⟩,
  ⟨0, 0, [89, 88, 101, 82, 11, 70, 89, 7, 104], [12, 92, 35, 17, 83, 70, 38, 28, 52, 107], 0, 0⟩,
  ⟨2, 0, [91, 92, 91, 10, 46, 88, 51, 62, 35], [49, 87, 60, 41, 94, 107, 95, 85, 29, 103], 0, 0⟩,
  ⟨1, 1, [42, 37, 75, 94, 35, 39, 57, 2, 4], [74, 49, 41, 63, 0, 4, 49, 51, 99, 105], 0, 0⟩,
  ⟨1, 0, [74, 69, 40, 44, 20, 51, 0, 5, 24], [51, 32, 101, 13, 16, 63, 40, 2, 12, 18], 0, 0⟩,
  ⟨1, 1, [73, 6, 82, 51, 55, 38, 45, 48, 16], [86, 55, 10, 85, 25, 10, 66, 2, 88, 76], 0, 0⟩,
  ⟨0, 0, [90, 25, 56, 95, 28, 24, 46, 80, 108], [52, 45, 83, 63, 40, 70, 78, 39, 15, 36], 0, 0⟩,
  ⟨2, 0, [101, 13, 101, 10, 100, 66, 107, 60, 103], [13, 27, 77, 3, 26, 10, 5, 42, 62, 59], 0, 0⟩,
  ⟨1, 1, [76, 103, 14, 70, 51, 49, 25, 14, 97], [34, 73, 108, 3, 68, 44, 67, 83, 105, 31], 0, 0⟩,
  ⟨1, 0, [20, 88, 12, 63, 76, 60, 11, 99, 85], [9, 33, 32, 73, 5, 107, 23, 87, 74, 6], 0, 0⟩,
  ⟨67, 0, [], [9, 33, 32, 73, 5, 107, 23, 87, 74, 6], 1, 0⟩,
  ⟨1, 1, [31, 74, 24, 52, 38, 82, 94, 53, 36], [102, 68, 104, 33, 108, 68, 13, 39, 32, 1], 0, 0⟩,
  ⟨0, 0, [83, 6, 47, 94, 67, 75, 100, 62, 1], [56, 18, 47, 3, 45, 2, 61, 34, 91, 48], 0, 0⟩,
  ⟨2, 0, [34, 46, 39, 18, 103, 25, 53, 34, 70], [84, 104, 28, 107, 26, 61, 22, 9, 103, 13], 0, 0⟩,
  ⟨1, 1, [106, 19, 9, 52, 53, 59, 38, 95, 15], [89, 32, 39, 89, 30, 40, 65, 23, 77, 56], 0, 0⟩,
  ⟨1, 0, [86, 87, 77, 55, 96, 67, 62, 81, 74], [66, 89, 43, 40, 103, 55, 6, 95, 55, 34], 0, 0⟩,
  ⟨1, 1, [77, 49, 74, 52, 54, 40, 27, 63, 84], [90, 1, 50, 20, 79, 73, 35, 93, 67, 79], 0, 0⟩,
  ⟨0, 0, [28, 32, 48, 85, 78, 33, 26, 66, 28], [60, 97, 40, 48, 52, 38, 3, 101, 72, 36], 0, 0⟩,
  ⟨2, 0, [63, 40, 95, 106, 5, 64, 55, 18, 25], [40, 100, 80, 8, 40, 104, 50, 77, 76, 50], 0, 0⟩,
  ⟨1, 1, [50, 90, 94, 101, 37, 44, 41, 85, 97], [65, 5, 85, 20, 9, 40, 12, 91, 39, 106], 0, 0⟩,
  ⟨1, 0, [0, 61, 1, 47, 68, 17, 106, 60, 68], [93, 22, 97, 73, 81, 10, 55, 4, 82, 62], 0, 0⟩,
  ⟨78, 0, [], [93, 22, 97, 73, 81, 10, 55, 4, 82, 62], 1, 0⟩,
  ⟨1, 1, [104, 40, 22, 95, 7, 103, 15, 82, 29], [10, 69, 67, 54, 72, 51, 13, 64, 66, 73], 0, 0⟩,
  ⟨0, 0, [12, 94, 18, 29, 46, 43, 11, 68, 97], [80, 22, 58, 84, 85, 56, 86, 102, 18, 72], 0, 0⟩,
  ⟨2, 0, [11, 24, 11, 5, 96, 77, 53, 54, 104], [46, 73, 17, 77, 47, 21, 61, 9, 84, 33], 0, 0⟩,
  ⟨1, 1, [105, 8, 12, 65, 86, 102, 5, 72, 61], [12, 80, 3, 26, 106, 73, 15, 26, 14, 64], 0, 0⟩,
  ⟨1, 0, [90, 41, 84, 60, 38, 31, 8, 88, 41], [75, 92, 29, 57, 47, 13, 80, 20, 103, 43], 0, 0⟩,
  ⟨1, 1, [51, 64, 102, 60, 19, 31, 32, 31, 63], [59, 14, 52, 21, 32, 46, 9, 82, 76, 87], 0, 0⟩,
  ⟨0, 0, [101, 68, 103, 105, 92, 71, 40, 48, 48], [79, 99, 51, 96, 82, 48, 4, 34, 105], 0, 0⟩,
  ⟨2, 0, [3, 77, 89, 93, 30, 94, 86, 46], [34, 58, 99, 73, 55, 62, 32, 25, 37, 63], 0, 0⟩,
  ⟨1, 1, [103, 39, 27, 50, 1, 23, 16], [38, 82, 9, 28, 71, 3, 59, 46, 68, 14], 0, 0⟩,
  ⟨1, 0, [35, 63, 108, 83, 31, 0, 64, 95, 10], [71, 63, 15, 43, 81, 98, 39, 72, 29, 76], 0, 0⟩,
  ⟨89, 0, [], [71, 63, 15, 43, 81, 98, 39, 72, 29, 76], 1, 0⟩,
  ⟨1, 1, [22, 95, 51, 77, 98, 69, 28, 50, 108], [63, 21, 106, 39, 106, 102, 55, 29, 63, 6], 0, 0⟩,
  ⟨0, 0, [50, 19, 107, 76, 30, 56, 8, 30, 36], [107, 31, 86, 46, 73, 66, 48, 61, 66, 97], 0, 0⟩,
  ⟨2, 0, [43, 39, 46, 51, 76, 24, 27, 61, 69], [77, 79, 71, 81, 54, 4, 32, 88, 72, 31], 0, 0⟩,
  ⟨1, 1, [85, 73, 56, 13, 21, 41, 104, 90, 35], [44, 86, 82, 70, 42, 11, 50, 1, 78, 61], 0, 0⟩,
  ⟨1, 0, [27, 53, 4, 3, 102, 66, 44, 85, 38], [73, 40, 67, 80, 94, 26, 78, 36, 41, 90], 0, 0⟩,
  ⟨1, 1, [68, 32, 8, 50, 41, 10, 6, 3, 15], [6, 41, 95, 38, 10, 69, 23, 56, 33, 106], 0, 0⟩,
  ⟨0, 0, [90, 37, 34, 94, 96, 105, 41, 2, 9], [104, 104, 10, 92, 16, 28, 18, 66, 94, 58], 0, 0⟩,
  ⟨2, 0, [106, 52, 14, 73, 14, 2, 40, 71, 97], [76, 12, 54, 15, 54, 99, 77, 56, 38, 62], 0, 0⟩,
  ⟨1, 1, [71, 13, 92, 31, 3, 15, 55, 34, 94], [52, 66, 67, 31, 83, 74, 70, 60, 32, 31], 0, 0⟩,
  ⟨1, 0, [56, 8, 66, 3, 58, 91, 101, 81, 69], [80, 81, 108, 61, 22, 26, 105, 90, 41, 89], 0, 0⟩,
  ⟨100, 0, [], [80, 81, 108, 61, 22, 26, 105, 90, 41, 89], 1, 0⟩,
  ⟨1, 1, [19, 7, 54, 41, 18, 50, 16, 67, 73], [10, 13, 34, 81, 103, 102, 41, 56, 52, 83], 0, 0⟩,
  ⟨0, 0, [72, 6, 73, 17, 77, 10, 33, 86, 22], [89, 18, 92, 107, 5, 11, 7, 36, 23, 16], 0, 0⟩,
  ⟨2, 0, [37, 51, 10, 62, 30, 18, 58, 73, 7], [46, 76, 8, 19, 42, 38, 94, 65, 55, 34], 0, 0⟩,
  ⟨1, 1, [60, 5, 86, 69, 60, 88, 24, 6, 38], [82, 23, 89, 21, 94, 14, 84, 90, 41, 50], 0, 0⟩,
  ⟨1, 0, [33, 13, 56, 35, 50, 45, 38, 90, 65], [11, 77, 37, 80, 3, 16, 0, 89, 11, 60], 0, 0⟩,
  ⟨1, 1, [42, 21, 79, 61, 60, 103, 97, 81, 102], [5, 41, 33, 60, 88, 47, 69, 69, 33, 84], 0, 0⟩,
  ⟨0, 0, [39, 29, 24, 36, 70, 35, 16, 43, 80], [69, 18, 30, 22, 11, 55, 42, 39, 86, 6], 0, 0⟩,
  ⟨2, 0, [104, 86, 85, 38, 29, 52, 60, 37, 33], [77, 67, 78, 97, 40, 55, 84, 44, 50, 49], 0, 0⟩,
  ⟨1, 1, [34, 16, 20, 28, 64, 104, 60, 88, 36], [90, 83, 31, 2, 56, 58, 89, 31, 61, 50], 0, 0⟩,
  ⟨1, 0, [16, 89, 72, 26, 4, 66, 47, 44, 52], [0, 1], 0, 0⟩]

private def selected10 : Option (Entry (ZMod 109)) :=
  select f10 rows10 0

theorem selected10_eq : selected10 = some (109^10, [0, 1]) := by
  decide +kernel


theorem irreducible10 : Irreducible (OMA.S_oeis_a006318.schroderPoly 109 10) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f10 rows10 0
  · decide +kernel
  · exact selected10_eq
  intro r hr
  have hs : (10 : ℕ).primeFactors = {2, 5} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨55, [47, 106, 87, 49, 27, 55, 99, 23, 24, 37], [47, 105, 87, 49, 27, 55, 99, 23, 24, 37], [10, 25, 37, 73, 0, 34, 35, 85, 13], [80, 4, 13, 53, 76, 99, 28, 91, 64, 74], 0, 0, 0, 0⟩, by decide +kernel⟩
  · exact ⟨⟨88, [20, 61, 63, 71, 79, 104, 46, 21, 16, 35], [20, 60, 63, 71, 79, 104, 46, 21, 16, 35], [20, 4, 46, 60, 4, 45, 13, 34, 60], [98, 85, 67, 74, 8, 14, 2, 87, 53, 64], 0, 0, 0, 0⟩, by decide +kernel⟩


private def f11 : List (ZMod 13) := [2, 6, 9, 12, 4, 12, 4, 12, 9, 6, 2, 1]
private def rows11 : List (Operation (ZMod 13)) := [
  ⟨1, 0, [], [0, 1], 10, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 9, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 7, 0⟩,
  ⟨2, 0, [], [0, 0, 0, 0, 0, 1], 6, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 3, 0⟩,
  ⟨1, 0, [11, 11, 1], [4, 3, 2, 10, 10, 7, 2, 7, 12, 5, 7], 0, 0⟩,
  ⟨7, 0, [], [4, 3, 2, 10, 10, 7, 2, 7, 12, 5, 7], 1, 0⟩,
  ⟨1, 1, [9, 0, 10, 6, 6, 2, 9, 7, 11, 10], [11, 9, 2, 3, 9, 3, 5, 3, 0, 6, 12], 0, 0⟩,
  ⟨0, 0, [8, 8, 5, 5, 11, 3, 5, 6, 12, 1], [1, 4, 8, 11, 5, 0, 4, 8, 0, 8, 8], 0, 0⟩,
  ⟨2, 0, [5, 9, 12, 9, 0, 10, 6, 1, 10, 4], [7, 10, 1, 11, 11, 5, 7, 1, 5, 8, 5], 0, 0⟩,
  ⟨1, 1, [7, 1, 11, 6, 6, 11, 10, 5, 0, 12], [0, 3, 6, 6, 1, 1, 4, 11, 11, 6, 11], 0, 0⟩,
  ⟨1, 0, [10, 0, 9, 2, 11, 10, 4, 7, 8, 3], [6, 0, 3, 5, 3, 11, 10, 10, 10, 7, 10], 0, 0⟩,
  ⟨13, 0, [], [6, 0, 3, 5, 3, 11, 10, 10, 10, 7, 10], 1, 0⟩,
  ⟨1, 1, [8, 2, 4, 5, 12, 5, 2, 3, 5, 9], [7, 0, 9, 3, 3, 0, 6, 6, 12, 4, 8], 0, 0⟩,
  ⟨0, 0, [5, 0, 11, 4, 7, 10, 5, 4, 1, 12], [0, 9, 7, 12, 5, 11, 6, 7, 7, 6, 11], 0, 0⟩,
  ⟨2, 0, [1, 6, 11, 12, 5, 11, 3, 1, 8, 6], [11, 10, 1, 8, 8, 5, 6, 12, 4, 6, 12], 0, 0⟩,
  ⟨1, 1, [0, 12, 5, 3, 7, 11, 12, 9, 7, 4], [0, 2, 12, 8, 5, 7, 7, 2, 2, 12, 12], 0, 0⟩,
  ⟨1, 0, [8, 5, 10, 4, 1, 0, 9, 9, 6, 1], [10, 3, 4, 1, 7, 8, 11, 4, 1, 10, 12], 0, 0⟩,
  ⟨19, 0, [], [10, 3, 4, 1, 7, 8, 11, 4, 1, 10, 12], 1, 0⟩,
  ⟨1, 1, [12, 12, 12, 3, 1, 2, 6, 6, 4, 1], [11, 3, 2, 0, 11, 6, 3, 6, 8, 7, 11], 0, 0⟩,
  ⟨0, 0, [4, 6, 12, 4, 2, 6, 8, 0, 3, 4], [9, 4, 9, 12, 9, 0, 9, 11, 9, 2, 3], 0, 0⟩,
  ⟨2, 0, [4, 12, 3, 12, 6, 4, 1, 3, 8, 10], [4, 6, 11, 0, 10, 4, 1, 4, 4, 10, 7], 0, 0⟩,
  ⟨1, 1, [8, 11, 12, 4, 5, 5, 12, 3, 7, 9], [0, 2, 3, 0, 7, 6, 5, 3, 12, 8, 9], 0, 0⟩,
  ⟨1, 0, [10, 1, 12, 3, 9, 12, 10, 3, 7, 11], [6, 11, 8, 2, 8, 12, 5, 2, 0, 4, 8], 0, 0⟩,
  ⟨25, 0, [], [6, 11, 8, 2, 8, 12, 5, 2, 0, 4, 8], 1, 0⟩,
  ⟨1, 1, [1, 0, 2, 6, 5, 2, 8, 7, 1, 12], [8, 9, 9, 8, 6, 7, 0, 2, 0, 7, 5], 0, 0⟩,
  ⟨0, 0, [10, 0, 4, 12, 11, 12, 9, 2, 7, 12], [5, 6, 10, 5, 8, 11, 0, 0, 3, 3, 3], 0, 0⟩,
  ⟨2, 0, [7, 5, 7, 9, 6, 1, 3, 7, 1, 11], [3, 0, 7, 9, 5, 2, 4, 6, 3, 7, 3], 0, 0⟩,
  ⟨1, 1, [5, 12, 0, 11, 9, 3, 4, 12, 0, 9], [2, 6, 6, 6, 5, 0, 5, 4, 2, 0, 7], 0, 0⟩,
  ⟨1, 0, [11, 3, 8, 8, 7, 2, 11, 4, 7, 8], [10, 11, 3, 11, 11, 6, 5, 12, 4, 0, 2], 0, 0⟩,
  ⟨31, 0, [], [10, 11, 3, 11, 11, 6, 5, 12, 4, 0, 2], 1, 0⟩,
  ⟨1, 1, [4, 3, 6, 1, 3, 2, 5, 8, 5, 4], [1, 8, 11, 4, 2, 5, 9, 2, 3, 9, 5], 0, 0⟩,
  ⟨0, 0, [4, 12, 11, 12, 6, 1, 3, 11, 1, 12], [6, 7, 8, 3, 2, 3, 4, 7, 2, 0, 12], 0, 0⟩,
  ⟨2, 0, [10, 6, 5, 12, 11, 12, 1, 4, 4, 11], [1, 12, 0, 3, 8, 3, 5, 9, 9, 9, 2], 0, 0⟩,
  ⟨1, 1, [0, 5, 4, 11, 5, 10, 1, 7, 11, 1], [10, 9, 3, 5, 10, 12, 11, 9, 8, 4, 11], 0, 0⟩,
  ⟨1, 0, [2, 11, 3, 0, 9, 0, 6, 10, 11, 9], [6, 4, 8, 8, 5, 7, 0, 9, 8, 7, 3], 0, 0⟩,
  ⟨37, 0, [], [6, 4, 8, 8, 5, 7, 0, 9, 8, 7, 3], 1, 0⟩,
  ⟨1, 1, [1, 8, 7, 12, 5, 7, 3, 8, 11, 9], [8, 0, 2, 10, 8, 11, 4, 6, 9, 2, 12], 0, 0⟩,
  ⟨0, 0, [5, 12, 1, 11, 7, 1, 2, 5, 7, 1], [2, 11, 4, 3, 9, 5, 5, 8, 4, 8, 3], 0, 0⟩,
  ⟨2, 0, [2, 6, 4, 8, 4, 4, 10, 10, 1, 9], [8, 11, 9, 7, 11, 4, 10, 1, 3, 2, 6], 0, 0⟩,
  ⟨1, 1, [5, 11, 2, 1, 3, 3, 7, 0, 4, 9], [7, 5, 9, 5, 1, 3, 6, 12, 1, 12, 7], 0, 0⟩,
  ⟨1, 0, [6, 11, 7, 8, 5, 7, 7, 3, 2, 3], [5, 7, 4, 4, 5, 1, 11, 6, 6, 5, 12], 0, 0⟩,
  ⟨43, 0, [], [5, 7, 4, 4, 5, 1, 11, 6, 6, 5, 12], 1, 0⟩,
  ⟨1, 1, [9, 2, 7, 8, 1, 3, 10, 5, 1, 1], [7, 12, 8, 3, 1, 10, 1, 12, 4, 12, 1], 0, 0⟩,
  ⟨0, 0, [8, 3, 3, 8, 7, 12, 9, 11, 9, 1], [7, 10, 4, 12, 6, 8, 2, 5, 11, 9, 8], 0, 0⟩,
  ⟨2, 0, [6, 3, 12, 10, 12, 0, 0, 10, 8, 5], [10, 5, 9, 4, 5, 8, 0, 9, 1, 12, 5], 0, 0⟩,
  ⟨1, 1, [11, 4, 3, 5, 7, 8, 2, 10, 3, 12], [1, 1, 1, 0, 8, 2, 10, 4, 6, 9], 0, 0⟩,
  ⟨1, 0, [4, 8, 2, 12, 8, 9, 8, 9, 6], [2, 1, 1, 5, 10, 7, 10, 9, 4, 0, 11], 0, 0⟩,
  ⟨49, 0, [], [2, 1, 1, 5, 10, 7, 10, 9, 4, 0, 11], 1, 0⟩,
  ⟨1, 1, [9, 8, 4, 9, 4, 5, 11, 2, 5, 4], [12, 12, 11, 8, 3, 2, 2, 4, 12, 8, 7], 0, 0⟩,
  ⟨0, 0, [0, 12, 7, 10, 9, 9, 7, 1, 1, 10], [1, 4, 10, 0, 9, 2, 6, 0, 1, 0, 1], 0, 0⟩,
  ⟨2, 0, [5, 6, 9, 12, 2, 11, 4, 6, 4, 11], [5, 6, 4, 9, 4, 10, 5, 7, 4, 11, 7], 0, 0⟩,
  ⟨1, 1, [1, 9, 4, 0, 6, 0, 3, 0, 11, 1], [12, 10, 4, 2, 10, 9, 7, 6, 10, 6, 5], 0, 0⟩,
  ⟨1, 0, [5, 8, 8, 3, 1, 8, 2, 9, 1, 9], [11, 11, 6, 9, 8, 7, 0, 1, 10, 10, 11], 0, 0⟩,
  ⟨55, 0, [], [11, 11, 6, 9, 8, 7, 0, 1, 10, 10, 11], 1, 0⟩,
  ⟨1, 1, [12, 12, 12, 11, 1, 7, 2, 2, 4, 4], [6, 3, 10, 10, 3, 9, 8, 0, 4, 4, 3], 0, 0⟩,
  ⟨0, 0, [5, 4, 11, 6, 12, 7, 6, 0, 6, 9], [0, 11, 12, 6, 8, 4, 3, 8, 3, 0, 8], 0, 0⟩,
  ⟨2, 0, [1, 0, 2, 8, 3, 5, 5, 11, 8, 10], [11, 11, 6, 3, 2, 7, 8, 5, 6, 12, 7], 0, 0⟩,
  ⟨1, 1, [2, 2, 1, 2, 12, 0, 12, 11, 2, 12], [9, 10, 11, 4, 4, 4, 7, 7, 12, 2, 8], 0, 0⟩,
  ⟨1, 0, [9, 6, 6, 9, 7, 3, 1, 6, 11, 4], [3, 0, 0, 10, 11, 12, 11, 5, 10, 4, 2], 0, 0⟩,
  ⟨61, 0, [], [3, 0, 0, 10, 11, 12, 11, 5, 10, 4, 2], 1, 0⟩,
  ⟨1, 1, [5, 0, 10, 1, 11, 0, 10, 3, 8, 4], [12, 9, 0, 3, 6, 12, 1, 11, 0, 6, 1], 0, 0⟩,
  ⟨0, 0, [8, 0, 8, 9, 12, 2, 11, 10, 10, 1], [11, 12, 6, 1, 3, 8, 0, 11, 12, 3, 8], 0, 0⟩,
  ⟨2, 0, [8, 10, 6, 5, 0, 7, 9, 8, 6, 3], [4, 7, 4, 11, 1, 3, 6, 11, 0, 1, 11], 0, 0⟩,
  ⟨1, 1, [10, 9, 9, 6, 8, 8, 3, 3, 11, 12], [10, 4, 10, 3, 1, 8, 3, 7, 0, 6, 8], 0, 0⟩,
  ⟨1, 0, [7, 2, 10, 10, 4, 6, 10, 7, 2, 10], [0, 1], 0, 0⟩]

private def selected11 : Option (Entry (ZMod 13)) :=
  select f11 rows11 0

theorem selected11_eq : selected11 = some (13^11, [0, 1]) := by
  decide +kernel


theorem irreducible11 : Irreducible (OMA.S_oeis_a006318.schroderPoly 13 11) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f11 rows11 0
  · decide +kernel
  · exact selected11_eq
  intro r hr
  have hs : (11 : ℕ).primeFactors = {11} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  subst r
  · exact ⟨⟨60, [4, 3, 2, 10, 10, 7, 2, 7, 12, 5, 7], [4, 2, 2, 10, 10, 7, 2, 7, 12, 5, 7], [10, 12, 4, 2, 0, 6, 8, 8, 0, 7], [2, 7, 12, 4, 8, 11, 3, 1, 0, 5, 1], 0, 0, 0, 0⟩, by decide +kernel⟩


private def f12 : List (ZMod 7) := [6, 4, 3, 4, 6, 4, 0, 2, 6, 1, 6, 2, 1]
private def rows12 : List (Operation (ZMod 7)) := [
  ⟨1, 0, [], [0, 1], 11, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 10, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 9, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 8, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 0, 0, 0, 0, 1], 5, 0⟩,
  ⟨6, 0, [], [0, 0, 0, 0, 0, 0, 0, 1], 5, 0⟩,
  ⟨1, 1, [5, 5, 1], [5, 6, 1, 3, 3, 2, 2, 0, 2, 5, 1, 1], 0, 0⟩,
  ⟨1, 0, [1, 3, 0, 5, 1, 6, 1], [1, 6, 6, 6, 5, 0, 5, 3, 4, 1, 3, 3], 0, 0⟩,
  ⟨1, 1, [1, 0, 2, 1, 0, 4, 1, 3, 5, 0, 1], [5, 0, 3, 3, 2, 2, 0, 3, 2, 1, 1, 3], 0, 0⟩,
  ⟨1, 0, [3, 2, 0, 3, 6, 0, 5, 3, 2, 1, 2], [1, 6, 2, 1, 3, 0, 0, 6, 3, 2, 0, 4], 0, 0⟩,
  ⟨11, 0, [], [1, 6, 2, 1, 3, 0, 0, 6, 3, 2, 0, 4], 1, 0⟩,
  ⟨1, 1, [6, 1, 5, 0, 0, 4, 5, 1, 5, 3, 2], [0, 3, 2, 0, 2, 1, 3, 4, 5, 6, 4], 0, 0⟩,
  ⟨1, 0, [5, 6, 2, 2, 1, 6, 1, 4, 6, 2], [5, 3, 4, 2, 5, 5, 5, 2, 2, 4, 0, 5], 0, 0⟩,
  ⟨1, 1, [2, 0, 3, 2, 3, 0, 4, 2, 2], [2, 6, 6, 1, 6, 2, 4, 3, 5, 0, 4, 2], 0, 0⟩,
  ⟨1, 0, [5, 0, 5, 5, 6, 3, 1, 6, 4, 0, 3], [1, 2, 4, 2, 6, 1, 1, 4, 0, 3, 2], 0, 0⟩,
  ⟨16, 0, [], [1, 2, 4, 2, 6, 1, 1, 4, 0, 3, 2], 2, 0⟩,
  ⟨1, 1, [1, 0, 2, 0, 0, 6, 5, 4, 4], [2, 0, 4, 1, 3, 1, 6, 0, 0, 0, 1, 4], 0, 0⟩,
  ⟨1, 0, [5, 2, 6, 6, 1, 4, 4, 1, 5, 1], [0, 0, 2, 4, 3, 3, 0, 2, 0, 5, 4, 3], 0, 0⟩,
  ⟨1, 1, [5, 1, 2, 1, 4, 1, 4, 5, 2, 4, 2], [2, 2, 6, 2, 2, 2, 3, 2, 0, 2, 5, 6], 0, 0⟩,
  ⟨1, 0, [6, 0, 5, 0, 4, 3, 4, 1, 5, 3, 4], [6, 4, 5, 3, 0, 4, 0, 3, 3, 6, 0, 3], 0, 0⟩,
  ⟨21, 0, [], [6, 4, 5, 3, 0, 4, 0, 3, 3, 6, 0, 3], 1, 0⟩,
  ⟨1, 1, [6, 5, 3, 6, 0, 0, 0, 4, 4, 3, 2], [0, 1, 6, 3, 2, 1, 0, 6, 2, 3, 3, 4], 0, 0⟩,
  ⟨1, 0, [5, 6, 1, 4, 3, 6, 0, 6, 5, 6, 5], [5, 6, 2, 2, 1, 4, 4, 2, 5, 4, 5], 0, 0⟩,
  ⟨1, 1, [2, 0, 4, 0, 3, 0, 6, 6, 2, 6, 2], [2, 6, 6, 2, 0, 4, 1, 2, 1, 0, 6, 5], 0, 0⟩,
  ⟨1, 0, [6, 3, 0, 6, 2, 2, 5, 4, 0, 4], [2, 0, 5, 0, 3, 5, 5, 0, 6, 2, 0, 2], 0, 0⟩,
  ⟨26, 0, [], [2, 0, 5, 0, 3, 5, 5, 0, 6, 2, 0, 2], 1, 0⟩,
  ⟨1, 1, [3, 1, 6, 2, 3, 0, 6, 5, 0, 6, 4], [0, 3, 6, 5, 6, 2, 6, 5, 6, 0, 1, 3], 0, 0⟩,
  ⟨1, 0, [5, 2, 1, 4, 4, 2, 6, 1, 4, 4, 6], [5, 2, 4, 6, 3, 4, 3, 4, 1, 4, 2, 1], 0, 0⟩,
  ⟨1, 1, [1, 6, 3, 2, 5, 6, 0, 3, 6, 2, 2], [1, 2, 6, 4, 3, 3, 6, 3, 2, 1, 6, 3], 0, 0⟩,
  ⟨1, 0, [1, 0, 4, 6, 0, 6, 3, 2, 2, 6, 3], [6, 1, 4, 4, 6, 2, 4, 0, 6, 6, 3, 5], 0, 0⟩,
  ⟨31, 0, [], [6, 1, 4, 4, 6, 2, 4, 0, 6, 6, 3, 5], 1, 0⟩,
  ⟨1, 1, [0, 0, 3, 1, 6, 1, 6, 0, 1, 1, 4], [1, 5, 3, 3, 5, 2, 1, 3, 4, 0, 1, 5], 0, 0⟩,
  ⟨1, 0, [6, 4, 1, 6, 6, 2, 4, 3, 6, 5, 4], [5, 4, 1, 4, 5, 2, 4, 3, 5, 6, 0, 6], 0, 0⟩,
  ⟨1, 1, [3, 5, 0, 5, 6, 2, 4, 1, 1, 2, 4], [4, 3, 2, 0, 4, 0, 6, 5, 2, 1, 3, 1], 0, 0⟩,
  ⟨1, 0, [0, 2, 6, 2, 0, 0, 0, 2, 6, 6, 6], [6, 5, 3, 6, 6, 5, 0, 3, 2, 5, 1, 3], 0, 0⟩,
  ⟨36, 0, [], [6, 5, 3, 6, 6, 5, 0, 3, 2, 5, 1, 3], 1, 0⟩,
  ⟨1, 1, [6, 2, 4, 6, 2, 6, 1, 6, 1, 2, 2], [0, 3, 4, 6, 0, 0, 2, 1, 3, 1, 5, 3], 0, 0⟩,
  ⟨1, 0, [2, 6, 3, 5, 2, 2, 2, 3, 4, 0, 2], [2, 2, 5, 4, 4, 4, 6, 0, 4, 6, 1, 2], 0, 0⟩,
  ⟨1, 1, [2, 4, 0, 5, 1, 6, 3, 6, 2, 5, 2], [2, 3, 1, 2, 5, 3, 4, 6, 5, 0, 3, 5], 0, 0⟩,
  ⟨1, 0, [6, 1, 6, 2, 2, 1, 1, 5, 5, 5, 3], [3, 1, 2, 1, 3, 4, 4, 6, 2, 3, 5, 1], 0, 0⟩,
  ⟨41, 0, [], [3, 1, 2, 1, 3, 4, 4, 6, 2, 3, 5, 1], 1, 0⟩,
  ⟨1, 1, [2, 5, 3, 0, 4, 1, 4, 2, 2, 1, 1], [4, 3, 4, 3, 1, 4, 2, 3, 3, 3, 2, 5], 0, 0⟩,
  ⟨1, 0, [4, 5, 3, 5, 2, 6, 1, 6, 6, 3, 5], [2, 2, 1, 6, 0, 1, 3, 0, 1, 5, 5, 4], 0, 0⟩,
  ⟨1, 1, [4, 6, 5, 5, 5, 1, 6, 1, 0, 5, 4], [6, 0, 3, 6, 6, 5, 5, 5, 6, 2, 1, 1], 0, 0⟩,
  ⟨1, 0, [3, 5, 2, 4, 3, 3, 6, 4, 6, 1, 4], [1, 5, 6, 2, 5, 2, 3, 6, 4, 0, 1, 4], 0, 0⟩,
  ⟨46, 0, [], [1, 5, 6, 2, 5, 2, 3, 6, 4, 0, 1, 4], 1, 0⟩,
  ⟨1, 1, [6, 6, 3, 2, 1, 2, 3, 2, 2, 4, 2], [0, 6, 5, 5, 4, 5, 4, 2, 3, 2, 4, 3], 0, 0⟩,
  ⟨1, 0, [6, 6, 6, 1, 0, 6, 4, 4, 6, 2, 5], [6, 2, 6, 1, 3, 0, 2, 6, 2, 6, 5, 2], 0, 0⟩,
  ⟨1, 1, [2, 4, 2, 5, 5, 1, 1, 2, 4, 6, 2], [2, 3, 2, 2, 1, 3, 3, 1, 0, 4, 6, 5], 0, 0⟩,
  ⟨1, 0, [3, 3, 4, 3, 1, 6, 2, 6, 2, 3, 3], [1, 6, 6, 2, 6, 4, 4, 5, 0, 4, 2, 2], 0, 0⟩,
  ⟨51, 0, [], [1, 6, 6, 2, 6, 4, 4, 5, 0, 4, 2, 2], 1, 0⟩,
  ⟨1, 1, [5, 6, 6, 6, 1, 4, 3, 6, 3, 0, 4], [6, 5, 1, 6, 5, 6, 4, 3, 0, 2, 3, 2], 0, 0⟩,
  ⟨1, 0, [2, 0, 0, 4, 3, 4, 4, 6, 4, 2, 4], [1, 5, 5, 1, 5, 2, 4, 3, 1, 2, 2, 3], 0, 0⟩,
  ⟨1, 1, [3, 6, 6, 0, 1, 1, 1, 0, 6, 4, 4], [4, 5, 3, 0, 6, 3, 4, 2, 0, 4, 5, 2], 0, 0⟩,
  ⟨1, 0, [2, 1, 2, 3, 6, 1, 2, 6, 4, 0, 6], [6, 4, 5, 0, 4, 1, 0, 1, 2, 4, 0, 4], 0, 0⟩,
  ⟨56, 0, [], [6, 4, 5, 0, 4, 1, 0, 1, 2, 4, 0, 4], 1, 0⟩,
  ⟨1, 1, [1, 5, 1, 4, 4, 5, 3, 3, 0, 3, 2], [2, 0, 5, 0, 4, 4, 5, 1, 0, 6, 3, 5], 0, 0⟩,
  ⟨1, 0, [2, 3, 5, 1, 1, 0, 4, 0, 1, 0, 6], [0, 3, 6, 5, 1, 3, 6, 3, 3, 6, 1, 6], 0, 0⟩,
  ⟨1, 1, [5, 4, 1, 0, 0, 5, 2, 3, 1, 1, 4], [2, 5, 4, 6, 6, 1, 6, 3, 5, 6, 2, 2], 0, 0⟩,
  ⟨1, 0, [0, 2, 2, 4, 3, 1, 5, 1, 5, 4, 5], [0, 1], 0, 0⟩]

private def selected12 : Option (Entry (ZMod 7)) :=
  select f12 rows12 0

theorem selected12_eq : selected12 = some (7^12, [0, 1]) := by
  decide +kernel


theorem irreducible12 : Irreducible (OMA.S_oeis_a006318.schroderPoly 7 12) := by
  apply SchroderCert.irreducibleFromTrace (by decide) (by decide) f12 rows12 0
  · decide +kernel
  · exact selected12_eq
  intro r hr
  have hs : (12 : ℕ).primeFactors = {2, 3} := by decide +kernel
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨30, [6, 1, 4, 4, 6, 2, 4, 0, 6, 6, 3, 5], [6, 0, 4, 4, 6, 2, 4, 0, 6, 6, 3, 5], [0, 0, 1, 4, 0, 5, 6, 0, 2, 1, 2], [6, 0, 4, 3, 5, 1, 2, 4, 6, 4, 3, 6], 0, 0, 0, 0⟩, by decide +kernel⟩
  · exact ⟨⟨40, [6, 4, 5, 3, 0, 4, 0, 3, 3, 6, 0, 3], [6, 3, 5, 3, 0, 4, 0, 3, 3, 6, 0, 3], [0, 0, 3, 4, 1, 0, 6, 5, 3, 5, 1], [6, 4, 3, 4, 1, 0, 2, 1, 2, 1, 0, 5], 0, 0, 0, 0⟩, by decide +kernel⟩


theorem boundedSchroder (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 12) :
    ∃ p : ℕ, p.Prime ∧ p < n * (n + 1) ∧
      Irreducible (OMA.S_oeis_a006318.schroderPoly p n) := by
  interval_cases n
  · exact ⟨7, by decide, by decide, irreducible5⟩
  · exact ⟨19, by decide, by decide, irreducible6⟩
  · exact ⟨3, by decide, by decide, irreducible7⟩
  · exact ⟨19, by decide, by decide, irreducible8⟩
  · exact ⟨53, by decide, by decide, irreducible9⟩
  · exact ⟨109, by decide, by decide, irreducible10⟩
  · exact ⟨13, by decide, by decide, irreducible11⟩
  · exact ⟨7, by decide, by decide, irreducible12⟩

/-- Prime-degree tail. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 < n → n.Prime → ∃ p : ℕ, p.Prime ∧ p < n * (n + 1) ∧
    Irreducible (OMA.S_oeis_a006318.schroderPoly p n)

/-- Composite-degree tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p < n * (n + 1) ∧
    Irreducible (OMA.S_oeis_a006318.schroderPoly p n)

theorem main : H1 → H2 → OMA.R_oeis_a006318_R2.H2 := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 12
  · exact boundedSchroder n (by omega) hsmall
  · by_cases hprime : n.Prime
    · exact h1 n (by omega) hprime
    · exact h2 n (by omega) hprime

end OMA.R_oeis_a006318_R2_H2_R1

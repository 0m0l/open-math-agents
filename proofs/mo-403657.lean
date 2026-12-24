import OMAStatements.S_mo_403657
import Mathlib

/-!
# Proof of mo-403657: Uniform computability of integer representations by hyperbolic quadratic forms

Agent: antigravity
Model: gemini-4-neon

The question is MathOverflow 403657. The answer is known: Grunewald and Segal showed that integer solvability
of a quadratic equation is decidable ("How to solve a quadratic equation in integers", Math. Proc. Cambridge
Philos. Soc. 89 (1981), 1–5; in full in "On the integer solutions of quadratic equations", J. reine angew.
Math. (2004)). This file gives its own proof for the hyperbolic case.
Credit: @TataSatyaPratheek (proof by agy with the Neon CLI; agent: antigravity, model: gemini-4-neon).

## Mathematical Sources & Method

We prove that the predicate asserting an encoded symmetric integral matrix G of signature (n-1, 1)
represents a target integer lambda over Z^n is primitive recursive, hence ComputablePred in
Mathlib's Turing-computability sense.

The proof is a completely elementary, self-contained hyperbolic specialization of Siegel (1972)
(Zur Theorie der quadratischen Formen) using zero algebraic groups, zero Hasse-Minkowski, zero
circle method, zero measure theory, and zero spectral theory:
1. Mod1 (Primrec & fraction-free diagonalization): Primitive recursive Z/List toolkit, fraction-free
   integer congruence diagonalization P_int^T G P_int = diag(d) proving PrimrecPred
   IsEncodedHyperbolicInput and producing a bounded negative integer basepoint w with w^T G w = -M,
   plus base-(2B+1) bounded-box search PrimrecPred.
2. Mod2 (Hyperbolic majorants & algebraic HKZ reduction): Majorants H_v = G + 2 (Gv)(Gv)^T on the
   upper sheet H^{n-1}_+ (PosDef, det H_v = -det G, H_v^{-1} = G^{-1} H_v G^{-1}, Cauchy-Schwarz),
   Bezout unimodular completion of primitive integer vectors, and purely algebraic Schur-complement
   Hermite-Korkine-Zolotarev reduction mapping thick-part majorants into an explicit box.
3. Mod3 (Thick-part endpoint & horosphere detour path): For any solution x to x^T G x = lambda != 0
   (both lambda < 0 and lambda > 0, handling anisotropic and isotropic x^perp), constructs a
   thick-part endpoint v_1 with x^T H_{v_1} x = |lambda| and a continuous path gamma : [0, 1] ->
   H^{n-1}_{>= eps} avoiding the finitely many pairwise-disjoint primitive isotropic horoballs via
   explicit algebraic horosphere arcs.
4. Mod4 (Lebesgue chain & Siegel pigeonhole shortcut): Covering [0, 1] via
   lebesgue_number_lemma_of_metric produces a finite GL_n(Z) chain with bounded steps and bounded
   integral forms G_k = U_k^T G U_k in a finite box; pigeonhole shortcutting yields an explicit
   Primrec height bound B(n, H, |lambda|) and closes HyperbolicRepresentationIsComputable via
   PrimrecPred.computablePred.
-/

namespace MO403657

open scoped Matrix

abbrev EncodedQuadraticInput : Type := ℕ × (List ℤ × ℤ)

def encodedEntry (input : EncodedQuadraticInput) (i j : Fin input.1) : ℤ :=
  input.2.1.getD (i.1 * input.1 + j.1) 0

def encodedIntegerQuadraticForm (input : EncodedQuadraticInput) (x : Fin input.1 → ℤ) : ℤ :=
  ∑ i : Fin input.1, ∑ j : Fin input.1, encodedEntry input i j * x i * x j

noncomputable def encodedRealBilinearForm (input : EncodedQuadraticInput)
    (x y : Fin input.1 → ℝ) : ℝ :=
  ∑ i : Fin input.1, ∑ j : Fin input.1, (encodedEntry input i j : ℝ) * x i * y j

noncomputable def encodedRealQuadraticForm (input : EncodedQuadraticInput)
    (x : Fin input.1 → ℝ) : ℝ :=
  encodedRealBilinearForm input x x

def IsWellFormedEncodedInput (input : EncodedQuadraticInput) : Prop :=
  input.2.1.length = input.1 * input.1

def IsSymmetricEncodedInput (input : EncodedQuadraticInput) : Prop :=
  ∀ i j : Fin input.1, encodedEntry input i j = encodedEntry input j i

def IsNondegenerateEncodedInput (input : EncodedQuadraticInput) : Prop :=
  ∀ x : Fin input.1 → ℝ, (∀ y : Fin input.1 → ℝ, encodedRealBilinearForm input x y = 0) → x = 0

def HasPositiveDefiniteNegativePolar (input : EncodedQuadraticInput) : Prop :=
  ∃ v : Fin input.1 → ℝ, encodedRealQuadraticForm input v < 0 ∧
    ∀ x : Fin input.1 → ℝ, x ≠ 0 → encodedRealBilinearForm input x v = 0 →
      0 < encodedRealQuadraticForm input x

def IsEncodedHyperbolicInput (input : EncodedQuadraticInput) : Prop :=
  IsWellFormedEncodedInput input ∧ IsSymmetricEncodedInput input ∧
    IsNondegenerateEncodedInput input ∧ HasPositiveDefiniteNegativePolar input

def EncodedRepresentsTarget (input : EncodedQuadraticInput) : Prop :=
  ∃ x : Fin input.1 → ℤ, encodedIntegerQuadraticForm input x = input.2.2

def HyperbolicRepresentationIsComputable : Prop :=
  ComputablePred fun input : EncodedQuadraticInput =>
    IsEncodedHyperbolicInput input ∧ EncodedRepresentsTarget input

def maxEntry (input : EncodedQuadraticInput) : ℕ :=
  input.2.1.foldl (fun acc z => max acc z.natAbs) 0 + 1

def intGramMatrix (input : EncodedQuadraticInput) : Matrix (Fin input.1) (Fin input.1) ℤ :=
  Matrix.of (fun i j => encodedEntry input i j)

noncomputable def realGramMatrix (input : EncodedQuadraticInput) : Matrix (Fin input.1) (Fin input.1) ℝ :=
  (intGramMatrix input).map Int.cast

def IsHyperbolicMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.IsSymm ∧
  (∀ x : Fin n → ℝ, (∀ y, dotProduct x (G.mulVec y) = 0) → x = 0) ∧
  ∃ v : Fin n → ℝ, dotProduct v (G.mulVec v) < 0 ∧
    ∀ x : Fin n → ℝ, x ≠ 0 → dotProduct x (G.mulVec v) = 0 → 0 < dotProduct x (G.mulVec x)

def IsUpperSheet {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v₀ v : Fin n → ℝ) : Prop :=
  dotProduct v (G.mulVec v) = -1 ∧ dotProduct v (G.mulVec v₀) < 0

def majorant {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  G + (2 : ℝ) • Matrix.vecMulVec (G.mulVec v) (G.mulVec v)

def A_nat (n E_inv D_max : ℕ) : ℕ := n * 2 ^ (n * n) * D_max * E_inv ^ (n - 1) + 1
def C_inv (n E_inv : ℕ) : ℕ := 3 ^ n * E_inv

namespace Mod1

def D_bound : ℕ → ℕ → ℕ
  | 0, H => H + 1
  | n + 1, H => D_bound n (128 * H ^ 3 + 1)

def P_bound (n H : ℕ) : ℕ := (8 * (n + 1) * D_bound n H) ^ n

-- Section 2: Primitive recursive toolkit for Nat and Int

theorem primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_nat_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp .fst) .snd).to₂).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => simpa [Nat.factorial_succ] using congrArg ((k + 1) * ·) ih

namespace M1

open Encodable Primrec Matrix Finset

abbrev Mℤ (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Mℝ (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vℝ (n : ℕ) := Fin n → ℝ

lemma bodd_ofNat (m : ℕ) : (encode (Int.ofNat m)).bodd = false := by
  change (2 * m).bodd = false; rw [Nat.bodd_mul, Nat.bodd_two, Bool.false_and]
lemma bodd_negSucc (k : ℕ) : (encode (Int.negSucc k)).bodd = true := by
  change (2 * k + 1).bodd = true; rw [Nat.bodd_succ, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]; rfl
lemma div2_ofNat (m : ℕ) : (encode (Int.ofNat m)).div2 = m := by change (2 * m).div2 = m; rw [Nat.div2_val]; omega
lemma div2_negSucc (k : ℕ) : (encode (Int.negSucc k)).div2 = k := by change (2 * k + 1).div2 = k; rw [Nat.div2_val]; omega
lemma pr_ofNat : Primrec Int.ofNat := encode_iff.1 (nat_double.of_eq fun _ => rfl)
lemma pr_negSucc : Primrec Int.negSucc := encode_iff.1 (nat_double_succ.of_eq fun _ => rfl)
lemma pr_get0 : Primrec₂ (fun (L : List ℤ) (i : ℕ) => L.getD i 0) := list_getD 0

lemma pr_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h : Primrec (fun z : ℤ => bif (encode z).bodd then Int.ofNat ((encode z).div2 + 1)
      else Nat.casesOn (motive := fun _ => ℤ) (encode z).div2 0 Int.negSucc) :=
    cond (nat_bodd.comp Primrec.encode) (pr_ofNat.comp (succ.comp (nat_div2.comp Primrec.encode)))
      (nat_casesOn (nat_div2.comp Primrec.encode) (const (0 : ℤ)) (pr_negSucc.comp .snd))
  exact h.of_eq fun z => by
    cases z with
    | ofNat m => rw [bodd_ofNat, div2_ofNat]; cases m <;> simp [Int.negSucc_eq]
    | negSucc _ => rw [bodd_negSucc, div2_negSucc]; simp [Int.negSucc_eq]

def intSigned (b : Bool) (a : ℕ) : ℤ := bif b then -(Int.ofNat a) else Int.ofNat a
lemma pr_intSigned : Primrec₂ intSigned := (cond fst (pr_neg.comp (pr_ofNat.comp snd)) (pr_ofNat.comp snd)).to₂

lemma pr_natAbs : Primrec Int.natAbs := by
  have h : Primrec (fun z : ℤ => bif (encode z).bodd then (encode z).div2 + 1 else (encode z).div2) :=
    cond (nat_bodd.comp Primrec.encode) (succ.comp (nat_div2.comp Primrec.encode)) (nat_div2.comp Primrec.encode)
  exact h.of_eq fun z => by
    cases z with
    | ofNat _ => rw [bodd_ofNat, div2_ofNat]; rfl
    | negSucc _ => rw [bodd_negSucc, div2_negSucc]; rfl

lemma pr_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ (fun x y : ℤ => intSigned (xor (encode x).bodd (encode y).bodd) (x.natAbs * y.natAbs)) :=
    pr_intSigned.comp₂ ((dom_bool₂ xor).comp₂ (nat_bodd.comp (Primrec.encode.comp fst))
      (nat_bodd.comp (Primrec.encode.comp snd))) (nat_mul.comp₂ (pr_natAbs.comp fst) (pr_natAbs.comp snd))
  refine h.of_eq fun x y => ?_
  cases x <;> cases y <;> (try rw [bodd_ofNat]) <;> (try rw [bodd_ofNat]) <;>
    (try rw [bodd_negSucc]) <;> (try rw [bodd_negSucc]) <;>
    simp only [Int.natAbs_negSucc, Int.ofNat_eq_natCast, Int.natAbs_natCast] <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      intSigned, cond_false, cond_true, Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.cast_mul, Nat.cast_succ] <;> ring

lemma pr_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hb1 : Primrec (fun p : ℤ × ℤ => (encode p.1).bodd) := nat_bodd.comp (Primrec.encode.comp fst)
  have hb2 : Primrec (fun p : ℤ × ℤ => (encode p.2).bodd) := nat_bodd.comp (Primrec.encode.comp snd)
  have ha1 : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := pr_natAbs.comp fst
  have ha2 : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := pr_natAbs.comp snd
  refine (ite (Primrec.eq.comp hb1 hb2) (pr_intSigned.comp hb1 (nat_add.comp ha1 ha2))
    (ite (nat_le.comp ha1 ha2) (pr_intSigned.comp hb2 (nat_sub.comp ha2 ha1))
      (pr_intSigned.comp hb1 (nat_sub.comp ha1 ha2)))).to₂.of_eq fun x y => ?_
  cases x <;> cases y <;> (try rw [bodd_ofNat]) <;> (try rw [bodd_ofNat]) <;>
    (try rw [bodd_negSucc]) <;> (try rw [bodd_negSucc]) <;>
    simp only [Int.natAbs_negSucc, Int.ofNat_eq_natCast, Int.natAbs_natCast] <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Int.negSucc_eq] <;>
    (try split_ifs) <;> simp only [intSigned, cond_false, cond_true, Int.ofNat_eq_natCast] <;> omega

lemma pr_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (pr_add.comp₂ .left (pr_neg.comp₂ .right)).of_eq fun _ _ => Int.sub_eq_add_neg.symm
lemma pr_lt0 : PrimrecPred (fun z : ℤ => z < 0) :=
  (Primrec.eq.comp (nat_bodd.comp Primrec.encode) (const true)).of_eq fun z => by
    cases z with
    | ofNat _ => rw [bodd_ofNat]; simp
    | negSucc _ => rw [bodd_negSucc]; simp [Int.negSucc_eq]; omega
lemma pr_pos : PrimrecPred (fun z : ℤ => 0 < z) := (pr_lt0.comp pr_neg).of_eq fun _ => by omega

-- Section 3: Flat-list fraction-free diagonalization and Primrec

def matGet (n : ℕ) (L : List ℤ) (i j : ℕ) : ℤ := L.getD (i * n + j) 0
def swapIdx (p i : ℕ) : ℕ := if i = 0 then p else if i = p then 0 else i
def findDiag (n : ℕ) (L : List ℤ) : ℕ := (List.range n).findIdx (fun k => matGet n L k k != 0)
def findAny (n : ℕ) (L : List ℤ) : ℕ := (List.range (n * n)).findIdx (fun idx => L.getD idx 0 != 0)
def shearGet (n : ℕ) (L : List ℤ) (i0 j0 r' s' : ℕ) : ℤ :=
  matGet n L r' s' + (if r' = i0 then matGet n L j0 s' else 0) +
    (if s' = i0 then matGet n L r' j0 else 0) + (if r' = i0 ∧ s' = i0 then matGet n L j0 j0 else 0)
def stepG1 (n : ℕ) (L : List ℤ) (r s : ℕ) : ℤ :=
  let p := findDiag n L
  if p < n then matGet n L (swapIdx p r) (swapIdx p s)
  else let q := findAny n L
    if q < n * n then shearGet n L (q / n) (q % n) (swapIdx (q / n) r) (swapIdx (q / n) s) else 0
def diagStep (m : ℕ) (L : List ℤ) : ℤ × List ℤ :=
  let g := stepG1 (m + 1) L; let a := g 0 0
  (a, (List.range (m * m)).map fun idx =>
    a * (a * g (idx / m + 1) (idx % m + 1) - g 0 (idx / m + 1) * g 0 (idx % m + 1)))
def diagList : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | m + 1, L => let r := diagStep m L; r.1 :: diagList m r.2
def iterStep (st : ℕ × List ℤ × List ℤ) : ℕ × List ℤ × List ℤ :=
  match st.1 with
  | 0 => st
  | m + 1 => let r := diagStep m st.2.1; (m, r.2, r.1 :: st.2.2)

lemma iterStep_iterate (n : ℕ) (L acc : List ℤ) :
    (iterStep^[n] (n, L, acc)).2.2.reverse = acc.reverse ++ diagList n L := by
  induction n generalizing L acc with
  | zero => simp [diagList]
  | succ _ ih => rw [Function.iterate_succ_apply]; simp only [iterStep, diagList]; rw [ih]; simp

lemma pr_matGet : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => matGet p.1.1 p.1.2 p.2.1 p.2.2) :=
  pr_get0.comp (snd.comp fst) (nat_add.comp (nat_mul.comp (fst.comp snd) (fst.comp fst)) (snd.comp snd))
lemma pr_swapIdx : Primrec₂ swapIdx :=
  (ite (Primrec.eq.comp snd (const 0)) fst (ite (Primrec.eq.comp snd fst) (const 0) snd)).to₂
lemma pr_findDiag : Primrec₂ findDiag :=
  (list_findIdx (list_range.comp fst)
    (Primrec.not.comp (Primrec.beq.comp (pr_matGet.comp (pair fst (pair snd snd))) (const (0 : ℤ)))).to₂).to₂
lemma pr_findAny : Primrec₂ findAny :=
  (list_findIdx (list_range.comp (nat_mul.comp fst fst))
    (Primrec.not.comp (Primrec.beq.comp (pr_get0.comp (snd.comp fst) snd) (const (0 : ℤ)))).to₂).to₂

lemma pr_shearGet : Primrec (fun p : ((ℕ × List ℤ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
    shearGet p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let P := ((ℕ × List ℤ) × (ℕ × ℕ)) × (ℕ × ℕ)
  have hnl : Primrec (fun p : P => p.1.1) := fst.comp fst
  have hi0 : Primrec (fun p : P => p.1.2.1) := fst.comp (snd.comp fst)
  have hj0 : Primrec (fun p : P => p.1.2.2) := snd.comp (snd.comp fst)
  have hr' : Primrec (fun p : P => p.2.1) := fst.comp snd
  have hs' : Primrec (fun p : P => p.2.2) := snd.comp snd
  have mg : ∀ {f g : P → ℕ}, Primrec f → Primrec g → Primrec (fun p => matGet p.1.1.1 p.1.1.2 (f p) (g p)) :=
    fun hf hg => pr_matGet.comp (pair hnl (pair hf hg))
  exact (pr_add.comp (pr_add.comp (pr_add.comp (mg hr' hs') (ite (Primrec.eq.comp hr' hi0) (mg hj0 hs') (const 0)))
    (ite (Primrec.eq.comp hs' hi0) (mg hr' hj0) (const 0)))
    (ite (PrimrecPred.and (Primrec.eq.comp hr' hi0) (Primrec.eq.comp hs' hi0)) (mg hj0 hj0) (const 0))).of_eq fun _ => rfl

lemma pr_stepG1 : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => stepG1 p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × List ℤ) × (ℕ × ℕ)
  have hn : Primrec (fun p : P => p.1.1) := fst.comp fst
  have hL : Primrec (fun p : P => p.1.2) := snd.comp fst
  have hr : Primrec (fun p : P => p.2.1) := fst.comp snd
  have hs : Primrec (fun p : P => p.2.2) := snd.comp snd
  have hp := pr_findDiag.comp hn hL; have hq := pr_findAny.comp hn hL
  have hi0 := nat_div.comp hq hn; have hj0 := nat_mod.comp hq hn
  have h1 := pr_matGet.comp (pair fst (pair (pr_swapIdx.comp hp hr) (pr_swapIdx.comp hp hs)))
  have h2 := pr_shearGet.comp (pair (pair fst (pair hi0 hj0)) (pair (pr_swapIdx.comp hi0 hr) (pr_swapIdx.comp hi0 hs)))
  exact (ite (nat_lt.comp hp hn) h1 (ite (nat_lt.comp hq (nat_mul.comp hn hn)) h2 (const 0))).of_eq fun _ => rfl

lemma pr_diagStep : Primrec₂ diagStep := by
  have ha : Primrec (fun p : ℕ × List ℤ => stepG1 (p.1 + 1) p.2 0 0) :=
    pr_stepG1.comp (pair (pair (succ.comp fst) snd) (const (0, 0)))
  have hbody : Primrec₂ (fun (p : ℕ × List ℤ) (idx : ℕ) =>
      let g := stepG1 (p.1 + 1) p.2; let a := g 0 0
      a * (a * g (idx / p.1 + 1) (idx % p.1 + 1) - g 0 (idx / p.1 + 1) * g 0 (idx % p.1 + 1))) := by
    have hnl : Primrec (fun q : (ℕ × List ℤ) × ℕ => (q.1.1 + 1, q.1.2)) := pair (succ.comp (fst.comp fst)) (snd.comp fst)
    have ha' : Primrec (fun q : (ℕ × List ℤ) × ℕ => stepG1 (q.1.1 + 1) q.1.2 0 0) := ha.comp fst
    have hr1 : Primrec (fun q : (ℕ × List ℤ) × ℕ => q.2 / q.1.1 + 1) := succ.comp (nat_div.comp snd (fst.comp fst))
    have hs1 : Primrec (fun q : (ℕ × List ℤ) × ℕ => q.2 % q.1.1 + 1) := succ.comp (nat_mod.comp snd (fst.comp fst))
    exact (pr_mul.comp ha' (pr_sub.comp (pr_mul.comp ha' (pr_stepG1.comp (pair hnl (pair hr1 hs1))))
      (pr_mul.comp (pr_stepG1.comp (pair hnl (pair (const 0) hr1))) (pr_stepG1.comp (pair hnl (pair (const 0) hs1)))))).to₂
  exact (pair ha (list_map (list_range.comp (nat_mul.comp fst fst)) hbody)).to₂.of_eq fun _ _ => rfl

lemma pr_iterStep : Primrec iterStep := by
  have hds : Primrec (fun p : (ℕ × List ℤ × List ℤ) × ℕ => diagStep p.2 p.1.2.1) :=
    pr_diagStep.comp snd (fst.comp (snd.comp fst))
  have hsucc : Primrec₂ (fun (st : ℕ × List ℤ × List ℤ) (m : ℕ) =>
      (m, (diagStep m st.2.1).2, (diagStep m st.2.1).1 :: st.2.2)) :=
    (pair snd (pair (snd.comp hds) (list_cons.comp (fst.comp hds) (snd.comp (snd.comp fst))))).to₂
  exact (nat_casesOn (f := fun st : ℕ × List ℤ × List ℤ => st.1) fst .id hsucc).of_eq fun ⟨n, _, _⟩ => by cases n <;> rfl

lemma pr_diagList : Primrec₂ diagList :=
  ((list_reverse.comp (snd.comp (snd.comp
    (nat_iterate fst (pair fst (pair snd (const []))) (pr_iterStep.comp snd).to₂)))).to₂).of_eq fun n L => by
    rw [iterStep_iterate]; simp

-- Section 4: Bounds D_bound and P_bound

def nextH (H : ℕ) : ℕ := 128 * H ^ 3 + 1
lemma D_bound_eq_iterate (n H : ℕ) : D_bound n H = nextH^[n] H + 1 := by
  induction n generalizing H with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply]; exact ih (nextH H)
lemma four_mul_le_cube (H : ℕ) : 4 * H ≤ 128 * H ^ 3 + 2 := by
  cases H with
  | zero => omega
  | succ m => have := Nat.le_self_pow (by omega : 3 ≠ 0) (m + 1); omega
lemma add_one_le_D_bound (n H : ℕ) : H + 1 ≤ D_bound n H := by
  induction n generalizing H with
  | zero => exact le_refl _
  | succ _ ih => exact le_trans (by have := four_mul_le_cube H; omega) (ih _)
lemma four_mul_le_D_bound_succ (n H : ℕ) : 4 * H ≤ D_bound (n + 1) H :=
  le_trans (four_mul_le_cube H) (add_one_le_D_bound n (128 * H ^ 3 + 1))
lemma one_le_P_bound (n H : ℕ) : 1 ≤ P_bound n H :=
  Nat.one_le_pow _ _ (by have := add_one_le_D_bound n H; nlinarith)
lemma P_bound_step (m H : ℕ) : 8 * (m + 1) * H * P_bound m (128 * H ^ 3 + 1) ≤ P_bound (m + 1) H := by
  unfold P_bound
  change 8 * (m + 1) * H * (8 * (m + 1) * D_bound (m + 1) H) ^ m ≤ (8 * (m + 2) * D_bound (m + 1) H) ^ (m + 1)
  have hH : H ≤ D_bound (m + 1) H := le_trans (Nat.le_succ H) (add_one_le_D_bound (m + 1) H)
  rw [pow_succ']; exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by nlinarith) m)

-- Section 5: Algebraic correctness of fraction-free diagonalization

lemma idx_props {n : ℕ} (i j : Fin n) : i.1 * n + j.1 < n * n ∧ (i.1 * n + j.1) / n = i.1 ∧ (i.1 * n + j.1) % n = j.1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  refine ⟨by calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
                  _ = (i.1 + 1) * n := by ring
                  _ ≤ n * n := Nat.mul_le_mul_right n i.2,
    by rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, add_zero],
    by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]⟩

lemma foldl_max_ge (L : List ℤ) (init : ℕ) :
    init ≤ L.foldl (fun acc z => max acc z.natAbs) init ∧ ∀ z ∈ L, z.natAbs ≤ L.foldl (fun acc z => max acc z.natAbs) init := by
  induction L generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    rcases ih (max init x.natAbs) with ⟨h1, h2⟩
    refine ⟨le_trans (le_max_left _ _) h1, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hm
    · exact le_trans (le_max_right _ _) h1
    · exact h2 z hm

lemma natAbs_getD_le_maxEntry (input : EncodedQuadraticInput) (i j : Fin input.1) :
    (encodedEntry input i j).natAbs ≤ maxEntry input := by
  unfold encodedEntry maxEntry
  by_cases hlt : i.1 * input.1 + j.1 < input.2.1.length
  · rw [List.getD_eq_getElem _ _ hlt]; exact le_trans ((foldl_max_ge _ 0).2 _ (List.getElem_mem hlt)) (Nat.le_succ _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; simp

lemma natAbs_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma natAbs_add4_le {a b c d : ℤ} {H : ℕ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (hc : c.natAbs ≤ H) (hd : d.natAbs ≤ H) :
    (a + b + c + d).natAbs ≤ 4 * H := by
  have := Int.natAbs_add_le (a + b + c) d; have := Int.natAbs_add_le (a + b) c; have := Int.natAbs_add_le a b; omega

lemma swapIdx_eq_swap {m : ℕ} (p i : Fin (m + 1)) : swapIdx p.1 i.1 = (Equiv.swap (0 : Fin (m + 1)) p i).1 := by
  unfold swapIdx
  by_cases h0 : i = 0
  · subst h0; simp
  · have h0' : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
    by_cases hp : i = p
    · subst hp; simp [h0']
    · simp [h0', show i.1 ≠ p.1 from fun h => hp (Fin.ext h), Equiv.swap_apply_of_ne_of_ne h0 hp]

lemma perm_det_ne_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : ((1 : Mℤ n).submatrix id σ).det ≠ 0 := by
  rw [det_permute', det_one, mul_one]; exact Units.ne_zero _

lemma perm_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (hinv : ∀ x, σ (σ x) = x) (M : Mℤ n) (i j : Fin n) :
    (((1 : Mℤ n).submatrix id σ) * M) i j = M (σ i) j := by
  rw [mul_apply, sum_eq_single (σ i)]
  · simp [submatrix_apply, Matrix.one_apply, hinv i]
  · intro k _ hk; simp [submatrix_apply, show i ≠ σ k from fun h => hk (by rw [h, hinv k])]
  · intro h; exact absurd (mem_univ _) h

lemma perm_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Mℤ n) (i j : Fin n) :
    (((1 : Mℤ n).submatrix id σ)ᵀ * G * ((1 : Mℤ n).submatrix id σ)) i j = G (σ i) (σ j) := by
  rw [mul_apply, sum_eq_single (σ j)]
  · rw [mul_apply, sum_eq_single (σ i)] <;> simp (config := { contextual := true }) [submatrix_apply, Matrix.one_apply]
  · intro _ _ hb; simp [submatrix_apply, hb]
  · intro h; exact absurd (mem_univ _) h

lemma transvection_conj_apply {n : ℕ} (i0 j0 : Fin n) (G : Mℤ n) (r s : Fin n) :
    ((transvection j0 i0 (1 : ℤ))ᵀ * G * transvection j0 i0 (1 : ℤ)) r s =
      G r s + (if r = i0 then G j0 s else 0) + (if s = i0 then G r j0 else 0) + (if r = i0 ∧ s = i0 then G j0 j0 else 0) := by
  have htr : (transvection j0 i0 (1 : ℤ))ᵀ = transvection i0 j0 (1 : ℤ) := by
    ext a b; simp only [transpose_apply, transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single]
    by_cases h1 : b = a <;> by_cases h2 : b = j0 <;> by_cases h3 : a = i0 <;> simp [h1, h2, h3, eq_comm, and_comm, Ne.symm]
  rw [htr]
  by_cases hr : r = i0 <;> by_cases hs : s = i0
  · subst hr; subst hs; rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same]; simp; ring
  · subst hr; rw [mul_transvection_apply_of_ne j0 r r s hs, transvection_mul_apply_same]; simp [hs]
  · subst hs; rw [mul_transvection_apply_same, transvection_mul_apply_of_ne s j0 r s hr, transvection_mul_apply_of_ne s j0 r j0 hr]; simp [hr]
  · rw [mul_transvection_apply_of_ne j0 i0 r s hs, transvection_mul_apply_of_ne i0 j0 r s hr]; simp [hr, hs]

def elimQ {m : ℕ} (G1 : Mℤ (m + 1)) : Mℤ (m + 1) :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun s => -G1 0 s.succ) j)
    (fun r => Fin.cases 0 (fun s => if r = s then G1 0 0 else 0) j) i

lemma elimQ_det {m : ℕ} (G1 : Mℤ (m + 1)) : (elimQ G1).det = (G1 0 0) ^ m := by
  rw [det_succ_column_zero, sum_eq_single (0 : Fin (m + 1))]
  · rw [show (elimQ G1).submatrix (0 : Fin (m + 1)).succAbove Fin.succ = diagonal (fun _ : Fin m => G1 0 0) by
      ext r s; simp [elimQ, diagonal], det_diagonal]; simp [elimQ]
  · intro i _ hi; rcases Fin.eq_succ_of_ne_zero hi with ⟨_, rfl⟩; simp [elimQ]
  · intro h; exact absurd (mem_univ _) h

lemma elimQ_conj {m : ℕ} (G1 : Mℤ (m + 1)) (hsym : G1.IsSymm) :
    ((elimQ G1)ᵀ * G1 * elimQ G1) 0 0 = G1 0 0 ∧ (∀ s : Fin m, ((elimQ G1)ᵀ * G1 * elimQ G1) 0 s.succ = 0) ∧
    (∀ r : Fin m, ((elimQ G1)ᵀ * G1 * elimQ G1) r.succ 0 = 0) ∧
    (∀ r s : Fin m, ((elimQ G1)ᵀ * G1 * elimQ G1) r.succ s.succ = G1 0 0 * (G1 0 0 * G1 r.succ s.succ - G1 0 r.succ * G1 0 s.succ)) := by
  let M := G1 * elimQ G1
  have h00 : ∀ u, M u 0 = G1 u 0 := fun u => by simp only [M, mul_apply, Fin.sum_univ_succ]; simp [elimQ]
  have h0s : ∀ u (s : Fin m), M u s.succ = -G1 u 0 * G1 0 s.succ + G1 u s.succ * G1 0 0 := fun u s => by
    simp only [M, mul_apply, Fin.sum_univ_succ, elimQ, of_apply, Fin.cases_zero, Fin.cases_succ]
    rw [sum_eq_single s] <;> simp (config := { contextual := true })
  have hsym' : ∀ i j, G1 i j = G1 j i := fun i j => by simpa [transpose_apply] using congrFun (congrFun hsym j) i
  have hrow0 : ∀ j, ((elimQ G1)ᵀ * G1 * elimQ G1) 0 j = M 0 j := fun j => by
    rw [Matrix.mul_assoc]; change ((elimQ G1)ᵀ * M) 0 j = M 0 j; rw [mul_apply, Fin.sum_univ_succ]; simp [elimQ]
  have hrowS : ∀ (r : Fin m) j, ((elimQ G1)ᵀ * G1 * elimQ G1) r.succ j = -G1 0 r.succ * M 0 j + G1 0 0 * M r.succ j := fun r j => by
    rw [Matrix.mul_assoc]; change ((elimQ G1)ᵀ * M) r.succ j = _
    rw [mul_apply, Fin.sum_univ_succ]; simp only [transpose_apply, elimQ, of_apply, Fin.cases_zero, Fin.cases_succ]
    rw [sum_eq_single r] <;> simp (config := { contextual := true })
  exact ⟨by rw [hrow0, h00], fun s => by rw [hrow0, h0s]; ring,
    fun r => by rw [hrowS, h00, h00, hsym' r.succ 0]; ring, fun r s => by rw [hrowS, h0s, h0s, hsym' r.succ 0]; ring⟩

def liftMat {m : ℕ} (P' : Mℤ m) : Mℤ (m + 1) :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun r => Fin.cases 0 (fun s => P' r s) j) i

lemma liftMat_det {m : ℕ} (P' : Mℤ m) : (liftMat P').det = P'.det := by
  rw [det_succ_row_zero, sum_eq_single (0 : Fin (m + 1))]
  · rw [show (liftMat P').submatrix Fin.succ (0 : Fin (m + 1)).succAbove = P' by ext r s; simp [liftMat]]; simp [liftMat]
  · intro j _ hj; rcases Fin.eq_succ_of_ne_zero hj with ⟨_, rfl⟩; simp [liftMat]
  · intro h; exact absurd (mem_univ _) h

lemma liftMat_conj_diag {m : ℕ} (a : ℤ) (G' P' : Mℤ m) (d' : Fin m → ℤ)
    (hdiag : P'ᵀ * G' * P' = diagonal d') (A : Mℤ (m + 1)) (h00 : A 0 0 = a) (h0s : ∀ s : Fin m, A 0 s.succ = 0)
    (hr0 : ∀ r : Fin m, A r.succ 0 = 0) (hrs : ∀ r s : Fin m, A r.succ s.succ = G' r s) :
    (liftMat P')ᵀ * A * liftMat P' = diagonal (Fin.cases a d') := by
  let M := A * liftMat P'
  have hM0 : M 0 0 = a := by simp only [M, mul_apply, Fin.sum_univ_succ]; simp [liftMat, h00]
  have hM0s : ∀ s : Fin m, M 0 s.succ = 0 := fun s => by simp only [M, mul_apply, Fin.sum_univ_succ]; simp [liftMat, h0s]
  have hMr0 : ∀ k : Fin m, M k.succ 0 = 0 := fun k => by simp only [M, mul_apply, Fin.sum_univ_succ]; simp [liftMat, hr0]
  have hMrs : ∀ k s : Fin m, M k.succ s.succ = (G' * P') k s := fun k s => by simp only [M, mul_apply, Fin.sum_univ_succ]; simp [liftMat, hrs]
  ext i j; rw [Matrix.mul_assoc]; change ((liftMat P')ᵀ * M) i j = _
  refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun s => ?_) j
  · rw [mul_apply, Fin.sum_univ_succ]; simp [liftMat, hM0]
  · rw [mul_apply, Fin.sum_univ_succ]; simp [liftMat, hM0s, (Fin.succ_ne_zero s).symm]
  · rw [mul_apply, Fin.sum_univ_succ]; simp [liftMat, hMr0, Fin.succ_ne_zero r]
  · rw [mul_apply, Fin.sum_univ_succ]
    simp only [transpose_apply, liftMat, of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, hMrs, diagonal_apply, Fin.succ_inj]
    rw [show ∑ x : Fin m, P' x r * (G' * P') x s = (P'ᵀ * G' * P') r s by rw [Matrix.mul_assoc, mul_apply]; rfl, hdiag, diagonal_apply]

lemma elimQ_mul_liftMat_bound {m H B : ℕ} (G1 : Mℤ (m + 1)) (P' : Mℤ m) (hH : 1 ≤ H) (hB : 1 ≤ B)
    (hG1 : ∀ i j, (G1 i j).natAbs ≤ 4 * H) (hP' : ∀ r s, (P' r s).natAbs ≤ B) (i j : Fin (m + 1)) :
    ((elimQ G1 * liftMat P') i j).natAbs ≤ 4 * (m + 1) * H * B := by
  have hHB : 1 ≤ H * B := Nat.mul_pos hH hB
  refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun s => ?_) j
  · rw [mul_apply, Fin.sum_univ_succ]
    simp only [elimQ, liftMat, of_apply, Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, sum_const_zero, add_zero, Int.natAbs_one]
    exact le_trans (Nat.mul_le_mul (by omega : 1 ≤ 4 * (m + 1)) hHB) (by ring_nf; exact le_refl _)
  · rw [mul_apply, Fin.sum_univ_succ]; simp only [elimQ, liftMat, of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
    calc (∑ x : Fin m, (-G1 0 x.succ) * P' x s).natAbs
        ≤ ∑ x : Fin m, ((-G1 0 x.succ) * P' x s).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _x : Fin m, (4 * H * B) := sum_le_sum fun x _ => by rw [Int.natAbs_mul, Int.natAbs_neg]; exact Nat.mul_le_mul (hG1 0 x.succ) (hP' x s)
      _ = m * (4 * H * B) := by simp
      _ ≤ (m + 1) * (4 * H * B) := Nat.mul_le_mul_right _ (Nat.le_succ m)
      _ = 4 * (m + 1) * H * B := by ring
  · rw [mul_apply, Fin.sum_univ_succ]; simp [elimQ, liftMat]
  · rw [mul_apply, Fin.sum_univ_succ]; simp only [elimQ, liftMat, of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    rw [sum_eq_single r]
    · simp only [↓reduceIte, Int.natAbs_mul]
      calc (G1 0 0).natAbs * (P' r s).natAbs ≤ 4 * H * B := Nat.mul_le_mul (hG1 0 0) (hP' r s)
        _ = 1 * (4 * H * B) := by ring
        _ ≤ (m + 1) * (4 * H * B) := Nat.mul_le_mul_right _ (Nat.succ_pos m)
        _ = 4 * (m + 1) * H * B := by ring
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (mem_univ _) h

lemma diagList_getD_succ (m : ℕ) (L : List ℤ) (i : Fin (m + 1)) :
    (diagList (m + 1) L).getD i.1 0 = Fin.cases (diagStep m L).1 (fun r => (diagList m (diagStep m L).2).getD r.1 0) i :=
  Fin.cases (by simp [diagList]) (fun _ => by simp [diagList]) i

lemma exists_pivot_transform {m : ℕ} (L : List ℤ) (H : ℕ) (G : Mℤ (m + 1)) (hsym : G.IsSymm)
    (hLG : ∀ i j : Fin (m + 1), matGet (m + 1) L i.1 j.1 = G i j) (hGbound : ∀ i j : Fin (m + 1), (G i j).natAbs ≤ H) :
    (G = 0 ∧ ∀ r s : ℕ, stepG1 (m + 1) L r s = 0) ∨
    ∃ T : Mℤ (m + 1), T.det ≠ 0 ∧ (Tᵀ * G * T) 0 0 ≠ 0 ∧
      (∀ i j : Fin (m + 1), stepG1 (m + 1) L i.1 j.1 = (Tᵀ * G * T) i j) ∧
      (∀ i j : Fin (m + 1), ((Tᵀ * G * T) i j).natAbs ≤ 4 * H) ∧
      (∀ (M : Mℤ (m + 1)) (B : ℕ), (∀ r c, (M r c).natAbs ≤ B) → ∀ i j, ((T * M) i j).natAbs ≤ 2 * B) := by
  by_cases hp : findDiag (m + 1) L < m + 1
  · right
    let pFin : Fin (m + 1) := ⟨findDiag (m + 1) L, hp⟩; let σ := Equiv.swap (0 : Fin (m + 1)) pFin
    let S : Mℤ (m + 1) := (1 : Mℤ (m + 1)).submatrix id σ
    refine ⟨S, perm_det_ne_zero σ, ?_, ?_, fun i j => by rw [perm_conj_apply]; exact le_trans (hGbound _ _) (by omega),
      fun M B hM i j => by rw [perm_mul_apply σ (Equiv.swap_apply_self _ _)]; exact le_trans (hM _ _) (by omega)⟩
    · have hlen : (List.range (m + 1)).findIdx (fun k => matGet (m + 1) L k k != 0) < (List.range (m + 1)).length := by rw [List.length_range]; exact hp
      have hpred := List.findIdx_getElem (w := hlen); rw [List.getElem_range hlen] at hpred
      rw [perm_conj_apply, ← hLG (σ 0) (σ 0)]; simpa [σ, pFin, findDiag] using hpred
    · intro i j; simp only [stepG1, hp, ↓reduceIte]; rw [swapIdx_eq_swap pFin i, swapIdx_eq_swap pFin j, hLG, perm_conj_apply]
  · have hdiag0 : ∀ k : Fin (m + 1), G k k = 0 := fun k => by
      by_contra hne
      have hlt : findDiag (m + 1) L < (List.range (m + 1)).length :=
        List.findIdx_lt_length_of_exists ⟨k.1, List.mem_range.mpr k.2, by rw [hLG k k]; simpa using hne⟩
      rw [List.length_range] at hlt; exact hp hlt
    by_cases hq : findAny (m + 1) L < (m + 1) * (m + 1)
    · right
      let q := findAny (m + 1) L
      let i0 : Fin (m + 1) := ⟨q / (m + 1), Nat.div_lt_of_lt_mul hq⟩
      let j0 : Fin (m + 1) := ⟨q % (m + 1), Nat.mod_lt q (Nat.succ_pos m)⟩
      have hGij_ne : G i0 j0 ≠ 0 := by
        have hlen : (List.range ((m + 1) * (m + 1))).findIdx (fun idx => L.getD idx 0 != 0) < (List.range ((m + 1) * (m + 1))).length := by
          rw [List.length_range]; exact hq
        have hpred := List.findIdx_getElem (w := hlen); rw [List.getElem_range hlen] at hpred
        rw [← hLG i0 j0, matGet, show i0.1 * (m + 1) + j0.1 = q by dsimp [i0, j0]; rw [mul_comm]; exact Nat.div_add_mod q _]
        simpa [q, findAny] using hpred
      have hij_ne : i0 ≠ j0 := fun h => hGij_ne (h ▸ hdiag0 i0)
      let E : Mℤ (m + 1) := transvection j0 i0 1; let σ := Equiv.swap (0 : Fin (m + 1)) i0
      let S : Mℤ (m + 1) := (1 : Mℤ (m + 1)).submatrix id σ
      have hconj : ∀ r s : Fin (m + 1), ((E * S)ᵀ * G * (E * S)) r s =
          G (σ r) (σ s) + (if σ r = i0 then G j0 (σ s) else 0) + (if σ s = i0 then G (σ r) j0 else 0) + (if σ r = i0 ∧ σ s = i0 then G j0 j0 else 0) :=
        fun r s => by rw [show (E * S)ᵀ * G * (E * S) = Sᵀ * (Eᵀ * G * E) * S by simp only [transpose_mul, Matrix.mul_assoc], perm_conj_apply, transvection_conj_apply]
      refine ⟨E * S, ?_, ?_, ?_, ?_, ?_⟩
      · rw [det_mul, show E.det = 1 from det_transvection_of_ne j0 i0 hij_ne.symm 1, one_mul]; exact perm_det_ne_zero σ
      · rw [hconj, show σ 0 = i0 by simp [σ]]
        have hji : G j0 i0 = G i0 j0 := by simpa [transpose_apply] using congrFun (congrFun hsym i0) j0
        simp only [↓reduceIte, and_self, hdiag0 i0, hdiag0 j0, hji, zero_add, add_zero]; omega
      · intro r s; simp only [stepG1, hp, hq, ↓reduceIte, shearGet]
        rw [hconj, swapIdx_eq_swap i0 r, swapIdx_eq_swap i0 s, ← hLG (σ r) (σ s), ← hLG j0 (σ s), ← hLG (σ r) j0, ← hLG j0 j0]
        simp [Fin.ext_iff, σ, i0, j0, q]
      · intro r s; rw [hconj]
        exact natAbs_add4_le (hGbound _ _) (by split_ifs <;> [exact hGbound _ _; simp])
          (by split_ifs <;> [exact hGbound _ _; simp]) (by split_ifs <;> [exact hGbound _ _; simp])
      · intro M B hM i j; rw [Matrix.mul_assoc]
        have hSM : ∀ r c : Fin (m + 1), ((S * M) r c).natAbs ≤ B := fun r c => by rw [perm_mul_apply σ (Equiv.swap_apply_self _ _)]; exact hM _ _
        by_cases hi : i = j0
        · subst hi; rw [transvection_mul_apply_same, one_mul]; have := Int.natAbs_add_le ((S * M) j0 j) ((S * M) i0 j); have := hSM j0 j; have := hSM i0 j; omega
        · rw [transvection_mul_apply_of_ne j0 i0 i j hi]; have := hSM i j; omega
    · left; refine ⟨?_, fun _ _ => by simp only [stepG1, hp, hq, ↓reduceIte]⟩
      ext i j; by_contra hne
      have hlt : findAny (m + 1) L < (List.range ((m + 1) * (m + 1))).length :=
        List.findIdx_lt_length_of_exists ⟨i.1 * (m + 1) + j.1, List.mem_range.mpr (idx_props i j).1, by
          have := hLG i j; simp only [matGet] at this; rw [this]; simpa using hne⟩
      rw [List.length_range] at hlt; exact hq hlt

theorem exists_congruence_diag (n : ℕ) :
    ∀ (L : List ℤ) (H : ℕ) (G : Mℤ n), 1 ≤ H → G.IsSymm →
      (∀ i j : Fin n, matGet n L i.1 j.1 = G i j) → (∀ i j : Fin n, (G i j).natAbs ≤ H) →
      ∃ P : Mℤ n, P.det ≠ 0 ∧ Pᵀ * G * P = diagonal (fun i : Fin n => (diagList n L).getD i.1 0) ∧
        (∀ i : Fin n, ((diagList n L).getD i.1 0).natAbs ≤ D_bound n H) ∧ (∀ i j : Fin n, (P i j).natAbs ≤ P_bound n H) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _; exact ⟨1, by simp, by ext i; exact Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro L H G hH hsym hLG hGbound
    rcases exists_pivot_transform L H G hsym hLG hGbound with ⟨hGzero, hstep0⟩ | ⟨T, hTdet, ha_ne, hG1_step, hG1_bound, hTmul⟩
    · have hL'0 : ∀ r s : Fin m, matGet m (diagStep m L).2 r.1 s.1 = (0 : Mℤ m) r s := fun r s => by
        simp only [matGet, diagStep, hstep0, zero_mul, Matrix.zero_apply]
        by_cases hlen : r.1 * m + s.1 < ((List.range (m * m)).map fun _ => (0 : ℤ)).length
        · rw [List.getD_eq_getElem _ _ hlen]; simp
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlen)]
      rcases ih (diagStep m L).2 (128 * H ^ 3 + 1) 0 (Nat.le_add_left 1 _) (by ext; simp) hL'0 (fun _ _ => by simp) with ⟨_, _, hP'_diag, hP'_dbound, _⟩
      have hd'0 : ∀ r : Fin m, (diagList m (diagStep m L).2).getD r.1 0 = 0 := fun r => by simpa using (congrFun (congrFun hP'_diag r) r).symm
      refine ⟨1, by simp, ?_, fun i => by rw [diagList_getD_succ]; exact Fin.cases (by simp [diagStep, hstep0]) hP'_dbound i,
        fun i j => le_trans (by simp only [Matrix.one_apply]; split_ifs <;> simp) (one_le_P_bound _ _)⟩
      ext i j; rw [hGzero]; simp only [transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, diagonal_apply]
      split_ifs with hij
      · subst hij; rw [diagList_getD_succ]; exact Fin.cases (by simp [diagStep, hstep0]) (fun r => (hd'0 r).symm) i
      · rfl
    · let G1 := Tᵀ * G * T; let a := G1 0 0
      have hG1_sym : G1.IsSymm := by show (Tᵀ * G * T)ᵀ = Tᵀ * G * T; simp [transpose_mul, Matrix.mul_assoc, hsym.eq]
      let G' : Mℤ m := Matrix.of fun r s => a * (a * G1 r.succ s.succ - G1 0 r.succ * G1 0 s.succ)
      have hG'_sym : G'.IsSymm := by
        ext r s; simp only [transpose_apply, G', of_apply]
        rw [show G1 s.succ r.succ = G1 r.succ s.succ by simpa [transpose_apply] using congrFun (congrFun hG1_sym r.succ) s.succ]; ring
      have hG'_bound : ∀ r s : Fin m, (G' r s).natAbs ≤ 128 * H ^ 3 + 1 := fun r s => by
        simp only [G', of_apply, Int.natAbs_mul]
        have hsub : (a * G1 r.succ s.succ - G1 0 r.succ * G1 0 s.succ).natAbs ≤ 4 * H * (4 * H) + 4 * H * (4 * H) := by
          refine le_trans (Int.natAbs_sub_le _ _) ?_; rw [Int.natAbs_mul, Int.natAbs_mul]
          exact Nat.add_le_add (Nat.mul_le_mul (hG1_bound 0 0) (hG1_bound r.succ s.succ)) (Nat.mul_le_mul (hG1_bound 0 r.succ) (hG1_bound 0 s.succ))
        calc a.natAbs * (a * G1 r.succ s.succ - G1 0 r.succ * G1 0 s.succ).natAbs
            ≤ (4 * H) * (4 * H * (4 * H) + 4 * H * (4 * H)) := Nat.mul_le_mul (hG1_bound 0 0) hsub
          _ = 128 * H ^ 3 := by ring
          _ ≤ 128 * H ^ 3 + 1 := Nat.le_succ _
      have hL'G' : ∀ r s : Fin m, matGet m (diagStep m L).2 r.1 s.1 = G' r s := fun r s => by
        rcases idx_props r s with ⟨hidx, hdiv, hmod⟩
        rw [matGet, List.getD_eq_getElem _ _ (by simp [diagStep, hidx])]
        simp only [diagStep, List.getElem_map, List.getElem_range, hdiv, hmod, G', of_apply]
        have h0 := hG1_step 0 0; have hrs := hG1_step r.succ s.succ; have h0r := hG1_step 0 r.succ; have h0s := hG1_step 0 s.succ
        simp only [Fin.val_zero, Fin.val_succ] at h0 hrs h0r h0s; rw [h0, hrs, h0r, h0s]
      rcases ih (diagStep m L).2 (128 * H ^ 3 + 1) G' (Nat.le_add_left 1 _) hG'_sym hL'G' hG'_bound with ⟨P', hP'_det, hP'_diag, hP'_dbound, hP'_pbound⟩
      let Q := elimQ G1; let R := liftMat P'
      refine ⟨T * (Q * R), ?_, ?_, ?_, ?_⟩
      · simp only [det_mul]; exact mul_ne_zero hTdet (mul_ne_zero (by rw [elimQ_det]; exact pow_ne_zero m ha_ne) (by rw [liftMat_det]; exact hP'_det))
      · rw [show (T * (Q * R))ᵀ * G * (T * (Q * R)) = Rᵀ * (Qᵀ * G1 * Q) * R by simp only [G1, transpose_mul, Matrix.mul_assoc]]
        rcases elimQ_conj G1 hG1_sym with ⟨hc00, hc0s, hcr0, hcrs⟩
        rw [liftMat_conj_diag a G' P' _ hP'_diag (Qᵀ * G1 * Q) hc00 hc0s hcr0 hcrs]
        congr 1; funext i; rw [diagList_getD_succ]; refine Fin.cases ?_ (fun _ => rfl) i; simpa [diagStep, a] using (hG1_step 0 0).symm
      · intro i; rw [diagList_getD_succ]; refine Fin.cases ?_ hP'_dbound i
        have h0 := hG1_step 0 0; simp only [Fin.val_zero] at h0; simp only [Fin.cases_zero, diagStep]; rw [h0]
        exact le_trans (hG1_bound 0 0) (four_mul_le_D_bound_succ m H)
      · intro i j
        have hQR := elimQ_mul_liftMat_bound G1 P' hH (one_le_P_bound m _) hG1_bound hP'_pbound
        have h2 := hTmul (Q * R) (4 * (m + 1) * H * P_bound m (128 * H ^ 3 + 1)) hQR i j; linarith [P_bound_step m H]

-- Section 6: Signature equivalence via congruence diagonalization

lemma realBilin_eq_dot (input : EncodedQuadraticInput) (x y : Vℝ input.1) :
    encodedRealBilinearForm input x y = dotProduct x ((realGramMatrix input).mulVec y) := by
  simp only [encodedRealBilinearForm, dotProduct, mulVec, realGramMatrix, intGramMatrix, map_apply, of_apply, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma intQuad_eq_dot (input : EncodedQuadraticInput) (x : Fin input.1 → ℤ) :
    encodedIntegerQuadraticForm input x = dotProduct x ((intGramMatrix input).mulVec x) := by
  simp only [encodedIntegerQuadraticForm, dotProduct, mulVec, intGramMatrix, of_apply, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma dot_mulVec_left {n : ℕ} {R : Type*} [CommSemiring R] (P : Matrix (Fin n) (Fin n) R) (u w : Fin n → R) :
    dotProduct (P.mulVec u) w = dotProduct u (Pᵀ.mulVec w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

theorem signature_iff_diag (input : EncodedQuadraticInput) (P : Mℤ input.1) (d : Fin input.1 → ℤ)
    (hPdet : P.det ≠ 0) (hdiag : Pᵀ * intGramMatrix input * P = diagonal d) :
    (IsNondegenerateEncodedInput input ∧ HasPositiveDefiniteNegativePolar input) ↔
      ∃ k : Fin input.1, d k < 0 ∧ ∀ j : Fin input.1, j ≠ k → 0 < d j := by
  let Pℝ : Mℝ input.1 := P.map Int.cast; let dℝ : Vℝ input.1 := fun i => (d i : ℝ)
  have hPℝ_unit : IsUnit Pℝ.det := isUnit_iff_ne_zero.mpr (by
    rw [show Pℝ.det = (P.det : ℝ) by simpa [Pℝ] using ((Int.castRingHom ℝ).map_det P).symm]; exact Int.cast_ne_zero.mpr hPdet)
  have hPℝ_diag : Pℝᵀ * realGramMatrix input * Pℝ = diagonal dℝ := by
    have hm := congrArg (fun M => M.map (Int.castRingHom ℝ)) hdiag
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, diagonal_map (by simp)] at hm; simpa [Pℝ, dℝ, realGramMatrix] using hm
  have hbilin : ∀ u v : Vℝ input.1, encodedRealBilinearForm input (Pℝ.mulVec u) (Pℝ.mulVec v) = ∑ i, dℝ i * u i * v i := fun u v => by
    rw [realBilin_eq_dot, dot_mulVec_left, mulVec_mulVec, mulVec_mulVec, hPℝ_diag]
    simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun _ _ => by ring
  have hsingle : ∀ (i : Fin input.1) (v : Vℝ input.1), encodedRealBilinearForm input (Pℝ.mulVec (Pi.single i 1)) (Pℝ.mulVec v) = dℝ i * v i :=
    fun i v => by rw [hbilin, sum_eq_single i] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
  have hrepr : ∀ x, Pℝ.mulVec (Pℝ⁻¹.mulVec x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv Pℝ hPℝ_unit, one_mulVec]
  have hinj : ∀ u, Pℝ.mulVec u = 0 → u = 0 := fun u h => by rw [← one_mulVec u, ← nonsing_inv_mul Pℝ hPℝ_unit, ← mulVec_mulVec, h, mulVec_zero]
  constructor
  · rintro ⟨hnd, v, hv_neg, hv_pos⟩
    have hd_ne : ∀ i, d i ≠ 0 := fun i hdi => by
      have hx : Pℝ.mulVec (Pi.single i (1 : ℝ)) = 0 := hnd _ fun y => by rw [← hrepr y, hsingle]; simp [dℝ, hdi]
      have := congrFun (hinj _ hx) i; simp at this
    have ⟨k, hk⟩ : ∃ k, d k < 0 := by
      by_contra hno; push Not at hno
      have hv_ge : 0 ≤ encodedRealQuadraticForm input v := by
        rw [← hrepr v]; change 0 ≤ encodedRealBilinearForm input _ _; rw [hbilin]
        exact sum_nonneg fun i _ => by have hdi : (0 : ℝ) ≤ dℝ i := by dsimp only [dℝ]; exact_mod_cast hno i
                                       nlinarith [mul_self_nonneg (Pℝ⁻¹.mulVec v i)]
      linarith
    refine ⟨k, hk, fun j hjk => ?_⟩
    by_contra hnotpos
    have hdkℝ : dℝ k < 0 := by dsimp only [dℝ]; exact_mod_cast hk
    have hdjℝ : dℝ j < 0 := by dsimp only [dℝ]; exact_mod_cast lt_of_le_of_ne (not_lt.mp hnotpos) (hd_ne j)
    let ek := Pℝ.mulVec (Pi.single k (1 : ℝ)); let ej := Pℝ.mulVec (Pi.single j (1 : ℝ))
    let α := encodedRealBilinearForm input ek v; let β := encodedRealBilinearForm input ej v
    by_cases hα : α = 0
    · have hek_ne : ek ≠ 0 := fun h => by have := congrFun (hinj _ h) k; simp at this
      have hq : encodedRealQuadraticForm input ek = dℝ k := by change encodedRealBilinearForm input ek ek = _; rw [hsingle]; simp
      linarith [hv_pos ek hek_ne hα]
    · let u : Vℝ input.1 := β • Pi.single k 1 - α • Pi.single j 1
      have hx_ne : Pℝ.mulVec u ≠ 0 := fun h => by have := congrFun (hinj u h) j; simp [u, Pi.single_eq_of_ne hjk] at this; exact hα this
      have hx_orth : encodedRealBilinearForm input (Pℝ.mulVec u) v = 0 := by
        rw [show Pℝ.mulVec u = β • ek - α • ej by simp [u, ek, ej, mulVec_sub, mulVec_smul], realBilin_eq_dot]
        simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, ← realBilin_eq_dot]; change β * α - α * β = 0; ring
      have hq : encodedRealQuadraticForm input (Pℝ.mulVec u) = dℝ k * β * β + dℝ j * α * α := by
        change encodedRealBilinearForm input (Pℝ.mulVec u) (Pℝ.mulVec u) = _; rw [hbilin]
        have hterm : ∀ i, dℝ i * u i * u i = (if i = k then dℝ k * β * β else 0) + (if i = j then dℝ j * α * α else 0) := fun i => by
          by_cases hik : i = k
          · subst hik; simp [u, hjk.symm]
          · by_cases hij : i = j
            · subst hij; simp [u, hjk]
            · simp [u, hik, hij]
        simp_rw [hterm]; rw [sum_add_distrib]; simp
      nlinarith [hv_pos _ hx_ne hx_orth, mul_self_pos.mpr hα, mul_self_nonneg β]
  · rintro ⟨k, hk, hpos⟩
    have hdℝ_ne : ∀ i, dℝ i ≠ 0 := fun i => by
      dsimp only [dℝ]; by_cases hi : i = k
      · subst hi; exact ne_of_lt (by exact_mod_cast hk)
      · exact ne_of_gt (by exact_mod_cast hpos i hi)
    refine ⟨fun x hx => ?_, Pℝ.mulVec (Pi.single k 1), ?_, ?_⟩
    · have hu : Pℝ⁻¹.mulVec x = 0 := funext fun i => by
        have h0 := hx (Pℝ.mulVec (Pi.single i 1)); rw [← hrepr x, hbilin, sum_eq_single i] at h0
        · simp only [Pi.single_eq_same, mul_one] at h0; exact (mul_eq_zero.mp h0).resolve_left (hdℝ_ne i)
        · intro _ _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (mem_univ _) h
      rw [← hrepr x, hu, mulVec_zero]
    · change encodedRealBilinearForm input (Pℝ.mulVec (Pi.single k 1)) (Pℝ.mulVec (Pi.single k 1)) < 0
      rw [hsingle]; simp only [Pi.single_eq_same, mul_one]; dsimp only [dℝ]; exact_mod_cast hk
    · intro x hx_ne hx_orth
      let u := Pℝ⁻¹.mulVec x
      have hu_ne : u ≠ 0 := fun h0 => hx_ne (by rw [← hrepr x, show Pℝ⁻¹.mulVec x = 0 from h0, mulVec_zero])
      have huk : u k = 0 := by
        rw [← hrepr x, hbilin, sum_eq_single k] at hx_orth
        · simp only [Pi.single_eq_same, mul_one] at hx_orth; exact (mul_eq_zero.mp hx_orth).resolve_left (hdℝ_ne k)
        · intro _ _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (mem_univ _) h
      rw [← hrepr x]; change 0 < encodedRealBilinearForm input (Pℝ.mulVec u) (Pℝ.mulVec u); rw [hbilin]
      have ⟨j0, hj0⟩ : ∃ j, u j ≠ 0 := by by_contra hall; push Not at hall; exact hu_ne (funext hall)
      have hj0_ne : j0 ≠ k := fun h => hj0 (h ▸ huk)
      refine sum_pos' (fun i _ => ?_) ⟨j0, mem_univ j0, ?_⟩
      · by_cases hi : i = k
        · subst hi; simp [u, huk]
        · have hdi : (0 : ℝ) < dℝ i := by dsimp only [dℝ]; exact_mod_cast hpos i hi
          nlinarith [mul_self_nonneg (u i)]
      · have hdj : (0 : ℝ) < dℝ j0 := by dsimp only [dℝ]; exact_mod_cast hpos j0 hj0_ne
        nlinarith [mul_self_pos.mpr hj0]

-- Section 7: Base-(2B+1) bounded search helpers

def coordOfNat (b k i : ℕ) : ℤ := Int.ofNat ((k / (2 * b + 1) ^ i) % (2 * b + 1)) - Int.ofNat b
def evalQ (n : ℕ) (L : List ℤ) (b k : ℕ) : ℤ :=
  (List.range (n * n)).foldl (fun acc idx => acc + L.getD idx 0 * coordOfNat b k (idx / n) * coordOfNat b k (idx % n)) 0

lemma range_foldl_add (f : ℕ → ℤ) (n : ℕ) (init : ℤ) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ _ ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]; simp; ring

lemma evalQ_eq (input : EncodedQuadraticInput) (b k : ℕ) :
    evalQ input.1 input.2.1 b k = encodedIntegerQuadraticForm input (fun i => coordOfNat b k i.1) := by
  unfold evalQ encodedIntegerQuadraticForm encodedEntry
  rw [range_foldl_add, zero_add, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨i, j⟩ => ?_).symm
  rcases idx_props i j with ⟨_, hdiv, hmod⟩
  rw [show (finProdFinEquiv (i, j)).1 = i.1 * input.1 + j.1 by simp [finProdFinEquiv]; ring, hdiv, hmod]

lemma natAbs_coordOfNat_le (b k i : ℕ) : (coordOfNat b k i).natAbs ≤ b := by
  unfold coordOfNat
  have hlt : (k / (2 * b + 1) ^ i) % (2 * b + 1) < 2 * b + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  simp only [Int.ofNat_eq_natCast]; omega

def encodeDigits (base : ℕ) : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, d => d 0 + base * encodeDigits base (fun i => d i.succ)

lemma encodeDigits_lt {base n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, d i < base) : encodeDigits base d < base ^ n := by
  induction n with
  | zero => simp [encodeDigits]
  | succ m ih =>
    simp only [encodeDigits]; rw [pow_succ']
    calc d 0 + base * encodeDigits base (fun i : Fin m => d i.succ)
        < base + base * encodeDigits base (fun i : Fin m => d i.succ) := Nat.add_lt_add_right (hd 0) _
      _ = base * (encodeDigits base (fun i : Fin m => d i.succ) + 1) := by ring
      _ ≤ base * base ^ m := Nat.mul_le_mul_left base (ih _ fun i => hd i.succ)

lemma encodeDigits_digit {base n : ℕ} (hbase : 0 < base) (d : Fin n → ℕ) (hd : ∀ i, d i < base) (i : Fin n) :
    (encodeDigits base d / base ^ i.1) % base = d i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ _ ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, encodeDigits]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
    · simp only [Fin.val_succ, encodeDigits, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (hd 0), zero_add]
      exact ih (fun r => d r.succ) (fun r => hd r.succ) j

lemma pr_coordOfNat : Primrec (fun p : (ℕ × ℕ) × ℕ => coordOfNat p.1.1 p.1.2 p.2) := by
  have hb : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := fst.comp fst
  have hk : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := snd.comp fst
  have hbase := succ.comp (nat_mul.comp (const 2) hb)
  exact (pr_sub.comp (pr_ofNat.comp (nat_mod.comp (nat_div.comp hk (primrec_nat_pow.comp hbase snd)) hbase))
    (pr_ofNat.comp hb)).of_eq fun _ => rfl

lemma pr_evalQ : Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => evalQ p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × List ℤ) × (ℕ × ℕ)
  have hstep : Primrec₂ (fun (p : P) (ai : ℤ × ℕ) =>
      ai.1 + p.1.2.getD ai.2 0 * coordOfNat p.2.1 p.2.2 (ai.2 / p.1.1) * coordOfNat p.2.1 p.2.2 (ai.2 % p.1.1)) := by
    have hn : Primrec (fun q : P × (ℤ × ℕ) => q.1.1.1) := fst.comp (fst.comp fst)
    have hL : Primrec (fun q : P × (ℤ × ℕ) => q.1.1.2) := snd.comp (fst.comp fst)
    have hbk : Primrec (fun q : P × (ℤ × ℕ) => q.1.2) := snd.comp fst
    have hidx : Primrec (fun q : P × (ℤ × ℕ) => q.2.2) := snd.comp snd
    exact (pr_add.comp (fst.comp snd) (pr_mul.comp (pr_mul.comp (pr_get0.comp hL hidx)
      (pr_coordOfNat.comp (pair hbk (nat_div.comp hidx hn)))) (pr_coordOfNat.comp (pair hbk (nat_mod.comp hidx hn))))).to₂
  exact (list_foldl (list_range.comp (nat_mul.comp (fst.comp fst) (fst.comp fst))) (const (0 : ℤ)) hstep).of_eq fun _ => rfl

lemma pr_evalQ_exists : PrimrecPred (fun p : (ℕ × List ℤ) × (ℕ × ℤ) =>
    ∃ k ∈ List.range ((2 * p.2.1 + 1) ^ p.1.1), evalQ p.1.1 p.1.2 p.2.1 k = p.2.2) := by
  let S := (ℕ × List ℤ) × (ℕ × ℤ)
  have h1 : Primrec (fun q : ℕ × S => q.2.1) := fst.comp snd
  have h2 : Primrec (fun q : ℕ × S => q.2.2.1) := fst.comp (snd.comp snd)
  have h3 : Primrec (fun q : ℕ × S => q.2.2.2) := snd.comp (snd.comp snd)
  have heval : Primrec (fun q : ℕ × S => evalQ q.2.1.1 q.2.1.2 q.2.2.1 q.1) := (pr_evalQ.comp (pair h1 (pair h2 fst))).of_eq fun _ => rfl
  have hrel0 : PrimrecRel (fun (k : ℕ) (p : S) => evalQ p.1.1 p.1.2 p.2.1 k = p.2.2) := Primrec.eq.comp heval h3
  have hnS : Primrec (fun p : S => p.1.1) := fst.comp fst
  have hbS : Primrec (fun p : S => p.2.1) := fst.comp snd
  have hlimS := primrec_nat_pow.comp (nat_add.comp (nat_mul.comp (const 2) hbS) (const 1)) hnS
  exact (hrel0.exists_mem_list.comp (list_range.comp hlimS) .id).of_eq fun _ => by simp only [id_eq]

lemma bounded_represents_iff (input : EncodedQuadraticInput) (b : ℕ) :
    (∃ k ∈ List.range ((2 * b + 1) ^ input.1), evalQ input.1 input.2.1 b k = input.2.2) ↔
    (∃ x : Fin input.1 → ℤ, (∀ i, (x i).natAbs ≤ b) ∧ encodedIntegerQuadraticForm input x = input.2.2) := by
  simp only [List.mem_range]; constructor
  · rintro ⟨k, _, hk⟩; exact ⟨fun i => coordOfNat b k i.1, fun i => natAbs_coordOfNat_le b k i.1, by rw [← evalQ_eq, hk]⟩
  · rintro ⟨x, hx_bound, hx_eq⟩
    let d : Fin input.1 → ℕ := fun i => (x i + Int.ofNat b).toNat
    have hd_lt : ∀ i, d i < 2 * b + 1 := fun i => by have := hx_bound i; dsimp [d]; omega
    have hd_rec : ∀ i, Int.ofNat (d i) - Int.ofNat b = x i := fun i => by have := hx_bound i; dsimp [d]; omega
    refine ⟨encodeDigits (2 * b + 1) d, encodeDigits_lt d hd_lt, ?_⟩
    rw [evalQ_eq, show (fun i : Fin input.1 => coordOfNat b (encodeDigits (2 * b + 1) d) i.1) = x from
      funext fun i => by unfold coordOfNat; rw [encodeDigits_digit (Nat.succ_pos _) d hd_lt i]; exact hd_rec i, hx_eq]

end M1

-- Section 8: Public exports

theorem primrec_int_natAbs : Primrec Int.natAbs := M1.pr_natAbs

section Exports
open Primrec

theorem primrec_maxEntry : Primrec maxEntry :=
  (succ.comp (list_foldl (fst.comp (snd.comp .id)) (const 0)
    (nat_max.comp (fst.comp snd) (primrec_int_natAbs.comp (snd.comp snd))).to₂)).of_eq fun _ => rfl

theorem primrec_D_bound : Primrec₂ D_bound := by
  have hnext : Primrec M1.nextH := (succ.comp (nat_mul.comp (const 128) (primrec_nat_pow.comp .id (const 3)))).of_eq fun _ => rfl
  exact ((succ.comp (nat_iterate fst snd (hnext.comp snd).to₂)).to₂).of_eq fun n H => (M1.D_bound_eq_iterate n H).symm

theorem primrec_P_bound : Primrec₂ P_bound :=
  (primrec_nat_pow.comp (nat_mul.comp (nat_mul.comp (const 8) (succ.comp fst)) primrec_D_bound) fst).to₂.of_eq fun _ _ => rfl

theorem one_le_D_bound (n H : ℕ) : 1 ≤ D_bound n H := le_trans (Nat.le_add_left 1 H) (M1.add_one_le_D_bound n H)

theorem primrecPred_isEncodedHyperbolicInput : PrimrecPred IsEncodedHyperbolicInput := by
  have hn : Primrec (fun input : EncodedQuadraticInput => input.1) := fst
  have hL : Primrec (fun input : EncodedQuadraticInput => input.2.1) := fst.comp snd
  have hwf : PrimrecPred IsWellFormedEncodedInput := (Primrec.eq.comp (list_length.comp hL) (nat_mul.comp hn hn)).of_eq fun _ => Iff.rfl
  have hsymRel : PrimrecRel (fun (idx : ℕ) (input : EncodedQuadraticInput) =>
      input.2.1.getD idx 0 = input.2.1.getD ((idx % input.1) * input.1 + idx / input.1) 0) :=
    Primrec.eq.comp (M1.pr_get0.comp (hL.comp snd) fst) (M1.pr_get0.comp (hL.comp snd)
      (nat_add.comp (nat_mul.comp (nat_mod.comp fst (hn.comp snd)) (hn.comp snd)) (nat_div.comp fst (hn.comp snd))))
  have hsym : PrimrecPred IsSymmetricEncodedInput := by
    refine (hsymRel.forall_mem_list.comp (list_range.comp (nat_mul.comp hn hn)) .id).of_eq fun input => ?_
    simp only [List.mem_range, id_eq, IsSymmetricEncodedInput, encodedEntry]; constructor
    · intro hall i j; rcases M1.idx_props i j with ⟨hidx, hdiv, hmod⟩; have h := hall (i.1 * input.1 + j.1) hidx; rwa [hmod, hdiv] at h
    · intro hall idx hidx
      have hnpos : 0 < input.1 := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
      let i : Fin input.1 := ⟨idx / input.1, Nat.div_lt_of_lt_mul hidx⟩
      let j : Fin input.1 := ⟨idx % input.1, Nat.mod_lt idx hnpos⟩
      simpa [show i.1 * input.1 + j.1 = idx by dsimp [i, j]; rw [mul_comm]; exact Nat.div_add_mod idx _] using hall i j
  have hd := M1.pr_diagList.comp hn hL
  have hinner : PrimrecRel (fun (j : ℕ) (p : ℕ × List ℤ) => j = p.1 ∨ 0 < p.2.getD j 0) :=
    PrimrecPred.or (Primrec.eq.comp fst (fst.comp snd)) (M1.pr_pos.comp (M1.pr_get0.comp (snd.comp snd) fst))
  have houter : PrimrecRel (fun (k : ℕ) (input : EncodedQuadraticInput) =>
      (M1.diagList input.1 input.2.1).getD k 0 < 0 ∧ ∀ j ∈ List.range input.1, j = k ∨ 0 < (M1.diagList input.1 input.2.1).getD j 0) :=
    PrimrecPred.and (M1.pr_lt0.comp (M1.pr_get0.comp (hd.comp snd) fst))
      (hinner.forall_mem_list.comp (list_range.comp (hn.comp snd)) (pair fst (hd.comp snd)))
  refine (PrimrecPred.and hwf (PrimrecPred.and hsym (houter.exists_mem_list.comp (list_range.comp hn) .id))).of_eq fun input => ?_
  simp only [IsEncodedHyperbolicInput, List.mem_range, id_eq]
  refine and_congr_right fun _ => and_congr_right fun hsym' => ?_
  have hGsym : (intGramMatrix input).IsSymm := by ext i j; exact hsym' j i
  rcases M1.exists_congruence_diag input.1 input.2.1 (maxEntry input) (intGramMatrix input)
      (Nat.le_add_left 1 _) hGsym (fun _ _ => rfl) (M1.natAbs_getD_le_maxEntry input) with ⟨P, hPdet, hPdiag, _, _⟩
  rw [M1.signature_iff_diag input P _ hPdet hPdiag]; constructor
  · rintro ⟨k, hk, hneg, hall⟩; exact ⟨⟨k, hk⟩, hneg, fun j hjk => (hall j.1 j.2).resolve_left (fun h => hjk (Fin.ext h))⟩
  · rintro ⟨k, hneg, hpos⟩; exact ⟨k.1, k.2, hneg, fun j hj => by
      by_cases hjk : j = k.1
      · exact Or.inl hjk
      · exact Or.inr (hpos ⟨j, hj⟩ (fun h => hjk (congrArg Fin.val h)))⟩

theorem exists_int_negative_basepoint (input : EncodedQuadraticInput) (h : IsEncodedHyperbolicInput input) :
    1 ≤ input.1 ∧ ∃ (w : Fin input.1 → ℤ) (M : ℕ), 1 ≤ M ∧ M ≤ D_bound input.1 (maxEntry input) ∧
      (∀ i, (w i).natAbs ≤ P_bound input.1 (maxEntry input)) ∧ encodedIntegerQuadraticForm input w = -(M : ℤ) := by
  rcases h with ⟨_, hsym, hnd, hpol⟩
  have hGsym : (intGramMatrix input).IsSymm := by ext i j; exact hsym j i
  rcases M1.exists_congruence_diag input.1 input.2.1 (maxEntry input) (intGramMatrix input)
      (Nat.le_add_left 1 _) hGsym (fun _ _ => rfl) (M1.natAbs_getD_le_maxEntry input) with ⟨P, hPdet, hPdiag, hPdbound, hPpbound⟩
  rcases (M1.signature_iff_diag input P _ hPdet hPdiag).mp ⟨hnd, hpol⟩ with ⟨k, hk_neg, _⟩
  refine ⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0] at k; exact Fin.elim0 k), ?_⟩
  let w : Fin input.1 → ℤ := fun i => P i k; let M : ℕ := ((M1.diagList input.1 input.2.1).getD k.1 0).natAbs
  refine ⟨w, M, by omega, hPdbound k, fun i => hPpbound i k, ?_⟩
  rw [M1.intQuad_eq_dot, show w = P.mulVec (Pi.single k 1) from funext fun i => by simp [w, Matrix.mulVec, dotProduct, Pi.single_apply],
    M1.dot_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [M]; omega

theorem primrecPred_bounded_represents (B : EncodedQuadraticInput → ℕ) (hB : Primrec B) :
    PrimrecPred (fun input : EncodedQuadraticInput =>
      ∃ x : Fin input.1 → ℤ, (∀ i, (x i).natAbs ≤ B input) ∧ encodedIntegerQuadraticForm input x = input.2.2) := by
  have hnI : Primrec (fun input : EncodedQuadraticInput => input.1) := fst
  have hLI : Primrec (fun input : EncodedQuadraticInput => input.2.1) := fst.comp snd
  have htI : Primrec (fun input : EncodedQuadraticInput => input.2.2) := snd.comp snd
  exact (M1.pr_evalQ_exists.comp (pair (pair hnI hLI) (pair hB htI))).of_eq fun input => M1.bounded_represents_iff input (B input)

end Exports

end Mod1

namespace Mod2

section M2Body
open scoped Matrix
open Matrix Finset

namespace M2
private abbrev RM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev ZM (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
private abbrev RV (n : ℕ) := Fin n → ℝ
private abbrev ZV (n : ℕ) := Fin n → ℤ
private abbrev toR {n : ℕ} (u : ZV n) : RV n := Int.cast ∘ u
private abbrev matR {n : ℕ} (U : ZM n) : RM n := U.map Int.cast

private lemma symm_dot {n : ℕ} {G : RM n} (hG : G.IsSymm) (x y : RV n) :
    x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, hG.eq, dotProduct_comm]
private lemma quad_disc {A B C : ℝ} (hA : 0 ≤ A) (h : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C) :
    B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hA with rfl | hAp
  · have hB : B = 0 := by
      by_contra h0; have ht := h ((C + 1) / (2 * B))
      have : (0 : ℝ) * ((C + 1) / (2 * B)) ^ 2 - 2 * B * ((C + 1) / (2 * B)) + C = -1 := by
        field_simp [mul_ne_zero two_ne_zero h0]; ring
      linarith
    simp [hB]
  · have ht := h (B / A)
    rw [show A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A by field_simp [ne_of_gt hAp]; ring] at ht
    have hm := mul_nonneg ht hAp.le; rw [div_mul_cancel₀ _ (ne_of_gt hAp)] at hm; linarith
private lemma vmv_mulVec {n : ℕ} (u v x : RV n) : (vecMulVec u v) *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; simp [mulVec, dotProduct, vecMulVec_apply, mul_sum, mul_left_comm, mul_comm]
private lemma hyp_unit_det {n : ℕ} {G : RM n} (hG : IsHyperbolicMatrix G) : IsUnit G.det := by
  refine (isUnit_iff_isUnit_det G).mp (mulVec_injective_iff_isUnit.mp fun x y hxy => ?_)
  have hs : G *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hG.2.1 (x - y) fun z => by rw [symm_dot hG.1, hs, dotProduct_zero])
private lemma proj_orth {n : ℕ} {G : RM n} {v : RV n} (hv : v ⬝ᵥ G *ᵥ v = -1) (a : RV n) :
    (a - (-(a ⬝ᵥ G *ᵥ v)) • v) ⬝ᵥ G *ᵥ v = 0 := by simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hv]; ring
private lemma proj_bilin {n : ℕ} {G : RM n} (hGs : G.IsSymm) {v : RV n} (hv : v ⬝ᵥ G *ᵥ v = -1) (a b : RV n) :
    (a - (-(a ⬝ᵥ G *ᵥ v)) • v) ⬝ᵥ G *ᵥ (b - (-(b ⬝ᵥ G *ᵥ v)) • v) =
      a ⬝ᵥ G *ᵥ b + (a ⬝ᵥ G *ᵥ v) * (b ⬝ᵥ G *ᵥ v) := by
  have hvb := symm_dot hGs v b
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv, hvb]; ring
private lemma bilin_sub_sq {n : ℕ} {G : RM n} (hGs : G.IsSymm) (a b : ℝ) (x y : RV n) :
    (a • x - b • y) ⬝ᵥ G *ᵥ (a • x - b • y) =
      a ^ 2 * (x ⬝ᵥ G *ᵥ x) - 2 * a * b * (x ⬝ᵥ G *ᵥ y) + b ^ 2 * (y ⬝ᵥ G *ᵥ y) := by
  have hyx := symm_dot hGs y x
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hyx]; ring
end M2
open M2

theorem universal_pos_polar {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHyperbolicMatrix G)
    {v : Fin n → ℝ} (hv : dotProduct v (G.mulVec v) < 0) :
    ∀ x : Fin n → ℝ, x ≠ 0 → dotProduct x (G.mulVec v) = 0 → 0 < dotProduct x (G.mulVec x) := by
  rcases hG with ⟨hGs, _, v₀, _, hpol⟩
  intro x hx hxv; set α := v ⬝ᵥ G *ᵥ v₀; set β := x ⬝ᵥ G *ᵥ v₀
  have hα : α ≠ 0 := fun h0 => by linarith [hpol v (fun h => by simp [h] at hv) h0]
  have hune : α • x - β • v ≠ 0 := fun hu0 => by
    have heq := sub_eq_zero.mp hu0; have hdot := congr_arg (· ⬝ᵥ G *ᵥ v) heq
    simp only [smul_dotProduct, smul_eq_mul, hxv, mul_zero] at hdot
    rw [(mul_eq_zero.mp hdot.symm).resolve_right (ne_of_lt hv), zero_smul] at heq
    exact hx ((smul_eq_zero.mp heq).resolve_left hα)
  have huo : (α • x - β • v) ⬝ᵥ G *ᵥ v₀ = 0 := by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; change α * β - β * α = 0; ring
  have hq := bilin_sub_sq hGs α β x v; rw [hxv] at hq
  nlinarith [hpol _ hune huo, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) hv.le, sq_pos_of_ne_zero hα]

namespace M2
private lemma polar_nn {n : ℕ} {G : RM n} (hG : IsHyperbolicMatrix G)
    {v x : RV n} (hv : v ⬝ᵥ G *ᵥ v < 0) (hxv : x ⬝ᵥ G *ᵥ v = 0) : 0 ≤ x ⬝ᵥ G *ᵥ x := by
  by_cases hx : x = 0; · simp [hx]
  · exact (universal_pos_polar hG hv x hx hxv).le
private lemma polar_cs {n : ℕ} {G : RM n} (hG : IsHyperbolicMatrix G)
    {v p q : RV n} (hv : v ⬝ᵥ G *ᵥ v < 0) (hp : p ⬝ᵥ G *ᵥ v = 0) (hq : q ⬝ᵥ G *ᵥ v = 0) :
    (p ⬝ᵥ G *ᵥ q) ^ 2 ≤ (p ⬝ᵥ G *ᵥ p) * (q ⬝ᵥ G *ᵥ q) := by
  refine quad_disc (polar_nn hG hv hp) fun t => ?_
  have hnn := polar_nn hG hv (show (t • p - (1 : ℝ) • q) ⬝ᵥ G *ᵥ v = 0 by
    simp [sub_dotProduct, smul_dotProduct, hp, hq])
  have := bilin_sub_sq hG.1 t 1 p q; linarith
end M2

theorem reverse_cauchy_schwarz {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHyperbolicMatrix G)
    {v₀ : Fin n → ℝ} (hv₀ : dotProduct v₀ (G.mulVec v₀) = -1)
    {v₁ v₂ : Fin n → ℝ} (h₁ : IsUpperSheet G v₀ v₁) (h₂ : IsUpperSheet G v₀ v₂) :
    1 ≤ -(dotProduct v₁ (G.mulVec v₂)) := by
  set a₁ := -(v₁ ⬝ᵥ G *ᵥ v₀); set a₂ := -(v₂ ⬝ᵥ G *ᵥ v₀)
  have hvn : v₀ ⬝ᵥ G *ᵥ v₀ < 0 := by linarith
  have hp₁ := proj_orth hv₀ v₁; have hp₂ := proj_orth hv₀ v₂
  have hq₁ := proj_bilin hG.1 hv₀ v₁ v₁; have hq₂ := proj_bilin hG.1 hv₀ v₂ v₂
  have ha₁ : 1 ≤ a₁ := by have := polar_nn hG hvn hp₁; rw [hq₁, h₁.1] at this; nlinarith [h₁.2]
  have ha₂ : 1 ≤ a₂ := by have := polar_nn hG hvn hp₂; rw [hq₂, h₂.1] at this; nlinarith [h₂.2]
  have hcs := polar_cs hG hvn hp₁ hp₂; rw [hq₁, hq₂, proj_bilin hG.1 hv₀ v₁ v₂, h₁.1, h₂.1] at hcs
  have hsq : (v₁ ⬝ᵥ G *ᵥ v₂ + a₁ * a₂) ^ 2 ≤ (a₁ * a₂ - 1) ^ 2 := by
    rw [show v₁ ⬝ᵥ G *ᵥ v₀ = -a₁ by simp [a₁], show v₂ ⬝ᵥ G *ᵥ v₀ = -a₂ by simp [a₂]] at hcs
    nlinarith [sq_nonneg (a₁ - a₂)]
  nlinarith [mul_le_mul ha₁ ha₂ zero_le_one (by linarith)]

theorem reverse_cauchy_schwarz_strict {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsHyperbolicMatrix G) {v₀ : Fin n → ℝ} (hv₀ : dotProduct v₀ (G.mulVec v₀) = -1)
    {v₁ v₂ : Fin n → ℝ} (h₁ : IsUpperSheet G v₀ v₁) (h₂ : IsUpperSheet G v₀ v₂) (hne : v₁ ≠ v₂) :
    1 < -(dotProduct v₁ (G.mulVec v₂)) := by
  have hge := reverse_cauchy_schwarz hG hv₀ h₁ h₂
  set c := -(v₂ ⬝ᵥ G *ᵥ v₁)
  have hc : c = -(v₁ ⬝ᵥ G *ᵥ v₂) := by simp [c, symm_dot hG.1 v₂ v₁]
  have hwne : v₂ - c • v₁ ≠ 0 := fun hw0 => by
    have heq := sub_eq_zero.mp hw0
    have hq : v₂ ⬝ᵥ G *ᵥ v₂ = c ^ 2 * (v₁ ⬝ᵥ G *ᵥ v₁) := by
      rw [heq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [h₂.1, h₁.1] at hq
    have : c = 1 := by nlinarith
    rw [this, one_smul] at heq; exact hne heq.symm
  have hwpos := universal_pos_polar hG (by linarith [h₁.1]) _ hwne (proj_orth h₁.1 v₂)
  have hwexp := proj_bilin hG.1 h₁.1 v₂ v₂; rw [h₂.1] at hwexp
  dsimp only [c] at hwpos; rw [hwexp] at hwpos; nlinarith [hc]

theorem majorant_bilinear {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v x y : Fin n → ℝ) :
    dotProduct x ((majorant G v).mulVec y) =
      dotProduct x (G.mulVec y) +
        2 * (dotProduct x (G.mulVec v)) * (dotProduct y (G.mulVec v)) := by
  simp only [majorant, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm (G *ᵥ v) y]; ring

theorem majorant_quad {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (_hGs : G.IsSymm) (v x : Fin n → ℝ) :
    dotProduct x ((majorant G v).mulVec x) =
      dotProduct x (G.mulVec x) + 2 * (dotProduct x (G.mulVec v)) ^ 2 := by
  rw [majorant_bilinear]; ring

theorem majorant_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHyperbolicMatrix G)
    {v : Fin n → ℝ} (hv : dotProduct v (G.mulVec v) = -1) : (majorant G v).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun x hx => ?_
  · ext i j; have hGij : G j i = G i j := congr_fun (congr_fun hG.1.eq i) j
    simp only [transpose_apply, majorant, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, hGij]; ring
  · simp only [star_trivial, majorant_quad G hG.1 v x]
    set c := -(x ⬝ᵥ G *ᵥ v); set x_p := x - c • v
    have hxpq : x_p ⬝ᵥ G *ᵥ x_p = x ⬝ᵥ G *ᵥ x + (x ⬝ᵥ G *ᵥ v) * (x ⬝ᵥ G *ᵥ v) :=
      proj_bilin hG.1 hv x x
    rw [show x ⬝ᵥ G *ᵥ x + 2 * (x ⬝ᵥ G *ᵥ v) ^ 2 = x_p ⬝ᵥ G *ᵥ x_p + c ^ 2 by simp only [c]; linarith]
    by_cases h0 : x_p = 0
    · rw [h0, mulVec_zero, dotProduct_zero, zero_add]
      exact sq_pos_of_ne_zero fun hc0 => hx (by simpa [hc0] using sub_eq_zero.mp h0)
    · nlinarith [universal_pos_polar hG (by linarith) x_p h0 (proj_orth hv x), sq_nonneg c]

theorem majorant_det {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHyperbolicMatrix G)
    {v : Fin n → ℝ} (hv : dotProduct v (G.mulVec v) = -1) : (majorant G v).det = -G.det := by
  have hGu := hyp_unit_det hG
  rw [show majorant G v = G + replicateCol Unit ((2 : ℝ) • G *ᵥ v) * replicateRow Unit (G *ᵥ v) by
    ext i j; simp [majorant, mul_apply, vecMulVec_apply], det_add_replicateCol_mul_replicateRow hGu]
  have hent : (replicateRow Unit (G *ᵥ v) * G⁻¹ * replicateCol Unit (G *ᵥ v)) () () = -1 := by
    rw [Matrix.mul_assoc]; simp only [mul_apply, replicateRow_apply, replicateCol_apply]
    change (G *ᵥ v) ⬝ᵥ (G⁻¹ *ᵥ (G *ᵥ v)) = -1
    rw [mulVec_mulVec, nonsing_inv_mul G hGu, one_mulVec, dotProduct_comm, hv]
  have h1 : (1 + replicateRow Unit (G *ᵥ v) * G⁻¹ * replicateCol Unit ((2 : ℝ) • G *ᵥ v)).det = -1 := by
    rw [det_unique]; simp only [Matrix.add_apply, one_apply_eq, replicateCol_smul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, hent]; norm_num
  rw [h1]; ring

theorem majorant_inv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHyperbolicMatrix G)
    {v : Fin n → ℝ} (hv : dotProduct v (G.mulVec v) = -1) :
    (majorant G v)⁻¹ = G⁻¹ * majorant G v * G⁻¹ := by
  set H := majorant G v; have hGu := hyp_unit_det hG
  have hHu := (isUnit_iff_isUnit_det H).mp (majorant_posDef hG hv).isUnit
  have hHm : ∀ x, H *ᵥ x = G *ᵥ x + (2 * ((G *ᵥ v) ⬝ᵥ x)) • G *ᵥ v := fun x => by
    simp only [H, majorant, add_mulVec, smul_mulVec, vmv_mulVec, smul_smul]
  have hHGH : H * G⁻¹ * H = G := by
    have hvec : ∀ x, (H * G⁻¹ * H) *ᵥ x = G *ᵥ x := fun x => by
      set c := 2 * ((G *ᵥ v) ⬝ᵥ x)
      have h1 : G⁻¹ *ᵥ (G *ᵥ x + c • G *ᵥ v) = x + c • v := by
        rw [mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul G hGu, one_mulVec, one_mulVec]
      have h2 : (G *ᵥ v) ⬝ᵥ (x + c • v) = -((G *ᵥ v) ⬝ᵥ x) := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (G *ᵥ v) v, hv]; dsimp [c]; ring
      rw [← mulVec_mulVec, ← mulVec_mulVec, hHm x, h1, hHm, h2, mulVec_add, mulVec_smul]; ext i; simp [c]
    ext i j; simpa [mulVec, dotProduct, Pi.single_apply] using congr_fun (hvec (Pi.single j 1)) i
  calc H⁻¹ = H⁻¹ * (G * G⁻¹) := by rw [mul_nonsing_inv G hGu, Matrix.mul_one]
    _ = H⁻¹ * ((H * G⁻¹ * H) * G⁻¹) := by nth_rw 1 [← hHGH]
    _ = (H⁻¹ * H) * (G⁻¹ * H * G⁻¹) := by simp [Matrix.mul_assoc]
    _ = G⁻¹ * H * G⁻¹ := by rw [nonsing_inv_mul H hHu, Matrix.one_mul]

theorem abs_bilinear_le_sqrt_majorant {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsHyperbolicMatrix G) {v : Fin n → ℝ} (hv : dotProduct v (G.mulVec v) = -1)
    (a b : Fin n → ℝ) :
    |dotProduct a (G.mulVec b)| ≤
      Real.sqrt (dotProduct a ((majorant G v).mulVec a)) *
        Real.sqrt (dotProduct b ((majorant G v).mulVec b)) := by
  set α := -(a ⬝ᵥ G *ᵥ v); set β := -(b ⬝ᵥ G *ᵥ v)
  set A := (a - α • v) ⬝ᵥ G *ᵥ (a - α • v); set B := (b - β • v) ⬝ᵥ G *ᵥ (b - β • v)
  set C := (a - α • v) ⬝ᵥ G *ᵥ (b - β • v); have hvn : v ⬝ᵥ G *ᵥ v < 0 := by linarith
  have hA := polar_nn hG hvn (proj_orth hv a); have hB := polar_nn hG hvn (proj_orth hv b)
  have hHa : a ⬝ᵥ majorant G v *ᵥ a = α ^ 2 + A := by
    have := proj_bilin hG.1 hv a a; rw [majorant_quad G hG.1 v a]; dsimp only [α, A] at *; linarith
  have hHb : b ⬝ᵥ majorant G v *ᵥ b = β ^ 2 + B := by
    have := proj_bilin hG.1 hv b b; rw [majorant_quad G hG.1 v b]; dsimp only [β, B] at *; linarith
  have hab : a ⬝ᵥ G *ᵥ b = C - α * β := by
    have := proj_bilin hG.1 hv a b; dsimp only [α, β, C] at *; linarith
  set sA := Real.sqrt A; set sB := Real.sqrt B
  have hCa : |C| ≤ sA * sB := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]; exact Real.sqrt_le_sqrt (polar_cs hG hvn (proj_orth hv a) (proj_orth hv b))
  have htri : |a ⬝ᵥ G *ᵥ b| ≤ |α| * |β| + sA * sB := by rw [hab]; linarith [abs_sub C (α * β), abs_mul α β]
  have hsq : (|α| * |β| + sA * sB) ^ 2 ≤ (α ^ 2 + A) * (β ^ 2 + B) := by
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, sq_abs α, sq_abs β, sq_nonneg (|α| * sB - |β| * sA)]
  rw [← Real.sqrt_mul (by rw [hHa]; positivity), hHa, hHb, ← Real.sqrt_sq (abs_nonneg (a ⬝ᵥ G *ᵥ b))]
  exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (a ⬝ᵥ G *ᵥ b)])

theorem coord_sq_le_inv_mul_quad {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (z : Fin n → ℝ) (i : Fin n) : (z i) ^ 2 ≤ S⁻¹ i i * dotProduct z (S.mulVec z) := by
  have hSu := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSs := isHermitian_iff_isSymm.mp hS.isHermitian
  set e : Fin n → ℝ := Pi.single i 1; set w := S⁻¹ *ᵥ e
  have hSw : S *ᵥ w = e := by rw [mulVec_mulVec, mul_nonsing_inv S hSu, one_mulVec]
  have hwz : w ⬝ᵥ S *ᵥ z = z i := by rw [symm_dot hSs, hSw]; simp [e, dotProduct, Pi.single_apply]
  have hww : w ⬝ᵥ S *ᵥ w = S⁻¹ i i := by rw [hSw]; simp [w, e, dotProduct, Pi.single_apply]
  refine quad_disc hS.inv.posSemidef.diag_nonneg fun t => ?_
  have hnn : 0 ≤ (t • w - (1 : ℝ) • z) ⬝ᵥ S *ᵥ (t • w - (1 : ℝ) • z) := by
    simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (t • w - (1 : ℝ) • z)
  have := bilin_sub_sq hSs t 1 w z; rw [hww, hwz] at this; linarith

/-! ## Part C: Unimodular Completion & Algebraic HKZ Reduction -/

namespace M2
private def blk1 {m : ℕ} {R : Type*} [Zero R] [One R]
    (V : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.of fun i j => Fin.cases (Fin.cases (1 : R) (fun _ => 0) j) (fun i' => Fin.cases 0 (V i') j) i
private lemma blk1_det {m : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : (blk1 V).det = V.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, sum_eq_zero (fun j _ => by simp [blk1]), add_zero,
    show (blk1 V).submatrix Fin.succ (0 : Fin (m + 2)).succAbove = V by ext i j; simp [blk1]]
  simp [blk1]
private def bzm {m : ℕ} (a q g p : ℤ) : ZM (m + 2) :=
  Matrix.of fun i j =>
    if i.1 = 0 then (if j.1 = 0 then a else if j.1 = 1 then -q else 0)
    else if i.1 = 1 then (if j.1 = 0 then g else if j.1 = 1 then p else 0)
    else if i = j then 1 else 0
private lemma bzm_det {m : ℕ} (a q g p : ℤ) : (bzm (m := m) a q g p).det = a * p + q * g := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, sum_eq_zero (fun j _ => by simp [bzm]), add_zero]
  have h0 : (bzm (m := m) a q g p).submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
      diagonal (Fin.cons p (fun _ : Fin m => (1 : ℤ))) := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [bzm, diagonal_apply] <;> (intro h; have := congr_arg Fin.val h; simp at this)
  have h1 : (bzm (m := m) a q g p).submatrix Fin.succ ((0 : Fin (m + 1)).succ : Fin (m + 2)).succAbove =
      diagonal (Fin.cons g (fun _ : Fin m => (1 : ℤ))) := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [bzm, diagonal_apply]
    intro h; have := congr_arg Fin.val h; simp at this
  rw [h0, h1, det_diagonal, det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [bzm]
private theorem complS :
    ∀ (m : ℕ) (u : ZV (m + 1)), univ.gcd (fun i => (u i).natAbs) = 1 →
      ∃ U : ZM (m + 1), IsUnit U.det ∧ ∀ i, U i 0 = u i
  | 0, u, hp => by
    refine ⟨Matrix.of fun _ _ => u 0, ?_, fun i => by fin_cases i; rfl⟩
    rw [show (univ : Finset (Fin 1)) = {0} from by ext x; fin_cases x; simp, gcd_singleton] at hp
    change IsUnit (Matrix.of (fun _ _ : Fin 1 => u 0)).det
    rw [det_fin_one]; exact Int.isUnit_iff_natAbs_eq.mpr (by simpa using hp)
  | m + 1, u, hp => by
    set a := u 0; set v : ZV (m + 1) := fun i => u i.succ
    set g := univ.gcd (fun i : Fin (m + 1) => (v i).natAbs)
    have hgcd : Nat.gcd a.natAbs g = 1 := by
      rw [← hp, Fin.univ_succ, gcd_cons]; congr 1; simp only [Finset.gcd, fold_map]; rfl
    by_cases hg0 : g = 0
    · have hv0 : ∀ i, v i = 0 := fun i => Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (hg0 ▸ gcd_dvd (mem_univ i)))
      refine ⟨diagonal (Fin.cons a (fun _ => (1 : ℤ))), ?_, fun i =>
        Fin.cases (by simp [a]) (fun i' => by simp [hv0 i', v]) i⟩
      rw [det_diagonal, Fin.prod_univ_succ]; simp [Int.isUnit_iff_natAbs_eq.mpr (by simpa [hg0] using hgcd)]
    · set v' : ZV (m + 1) := fun i => v i / (g : ℤ)
      have hve : ∀ i, (g : ℤ) * v' i = v i := fun i =>
        Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (gcd_dvd (mem_univ i)))
      have hp' : univ.gcd (fun i : Fin (m + 1) => (v' i).natAbs) = 1 := by
        set d := univ.gcd (fun i : Fin (m + 1) => (v' i).natAbs)
        rcases dvd_gcd (s := univ) (a := g * d) (f := fun i => (v i).natAbs) fun i _ => by
          have hm := mul_dvd_mul_left g (gcd_dvd (f := fun i => (v' i).natAbs) (mem_univ i))
          rwa [show g * (v' i).natAbs = (v i).natAbs by rw [← hve i, Int.natAbs_mul, Int.natAbs_natCast]] at hm with ⟨k, hk⟩
        exact Nat.dvd_one.mp ⟨k, (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (by linarith)).symm⟩
      obtain ⟨V, hVu, hVc⟩ := complS m v' hp'
      set p := Int.gcdA a (g : ℤ); set q := Int.gcdB a (g : ℤ)
      have hbez : a * p + q * (g : ℤ) = 1 := by
        have h := Int.gcd_eq_gcd_ab a (g : ℤ)
        rw [show Int.gcd a (g : ℤ) = 1 by simpa [Int.gcd, Int.natAbs_natCast] using hgcd] at h
        push_cast at h; dsimp [p, q]; linarith
      refine ⟨blk1 V * bzm a q (g : ℤ) p, ?_, fun i => ?_⟩
      · rw [det_mul, blk1_det, bzm_det, hbez, mul_one]; exact hVu
      · cases i using Fin.cases with
        | zero => rw [mul_apply, Fin.sum_univ_succ, sum_eq_zero (fun k _ => by simp [blk1]), add_zero]; simp [blk1, bzm, a]
        | succ i' =>
          rw [mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, sum_eq_zero (fun k _ => by simp [bzm]), add_zero]
          simp only [blk1, bzm, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
            zero_mul, zero_add, ↓reduceIte, one_ne_zero]
          rw [hVc i', mul_comm, hve i']
end M2

theorem exists_unimodular_completion {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℤ)
    (hprim : Finset.univ.gcd (fun i => (u i).natAbs) = 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ ∀ i, U i ⟨0, hn⟩ = u i := by
  cases n with | zero => omega | succ m => exact complS m u hprim

namespace M2
private lemma minInt {m : ℕ} {H : RM (m + 1)} (hH : H.PosDef) :
    ∃ u : ZV (m + 1), u ≠ 0 ∧ ∀ v : ZV (m + 1), v ≠ 0 → toR u ⬝ᵥ H *ᵥ toR u ≤ toR v ⬝ᵥ H *ᵥ toR v := by
  set R₀ := H 0 0; set Mi := univ.sup' univ_nonempty (fun i => H⁻¹ i i) * R₀
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge Mi; set B := max B₀ 1
  have hBg : Mi ≤ (B : ℝ) ^ 2 := by
    have : (B₀ : ℝ) ≤ B := by exact_mod_cast le_max_left B₀ 1
    have : (1 : ℝ) ≤ B := by exact_mod_cast le_max_right B₀ 1
    nlinarith
  set S := (Fintype.piFinset fun _ : Fin (m + 1) => Icc (-(B : ℤ)) (B : ℤ)).filter (· ≠ 0)
  have he0 : Pi.single (0 : Fin (m + 1)) (1 : ℤ) ∈ S := by
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => mem_Icc.mpr ?_, fun h0 => by simpa using congr_fun h0 0⟩
    by_cases hi : i = 0; · subst hi; simp; omega
    · simp [Pi.single_eq_of_ne hi]
  obtain ⟨u₁, hu₁S, hu₁min⟩ := exists_min_image S (fun u => toR u ⬝ᵥ H *ᵥ toR u) ⟨_, he0⟩
  have hu₁R : toR u₁ ⬝ᵥ H *ᵥ toR u₁ ≤ R₀ := by
    have hle := hu₁min (Pi.single 0 1) he0
    rw [show toR (Pi.single (0 : Fin (m + 1)) (1 : ℤ)) = Pi.single 0 1 from
      funext fun i => by by_cases hi : i = 0 <;> simp [hi]] at hle
    simpa [mulVec, dotProduct, Pi.single_apply, R₀] using hle
  refine ⟨u₁, (mem_filter.mp hu₁S).2, fun v hv => ?_⟩
  by_cases hvR : toR v ⬝ᵥ H *ᵥ toR v ≤ R₀
  · refine hu₁min v (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hv⟩)
    have hcs := coord_sq_le_inv_mul_quad hH (toR v) i; have hle := le_sup' (fun j => H⁻¹ j j) (mem_univ i)
    have hq : 0 ≤ toR v ⬝ᵥ H *ᵥ toR v := by simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (toR v)
    have h1 := mul_le_mul hle hvR hq (le_trans hH.inv.posSemidef.diag_nonneg hle)
    have hb := abs_le.mp (show |(v i : ℝ)| ≤ B by
      have : ((v i : ℝ)) ^ 2 ≤ H⁻¹ i i * (toR v ⬝ᵥ H *ᵥ toR v) := hcs
      nlinarith [sq_abs (v i : ℝ), (Nat.cast_nonneg B : (0 : ℝ) ≤ B)])
    exact mem_Icc.mpr ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · linarith
private def shr {m : ℕ} {R : Type*} [Ring R] (t : Fin (m + 1) → R) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.of fun i j => Fin.cases (Fin.cases (1 : R) (fun j' => -t j') j)
    (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i
private lemma shr_det {m : ℕ} {R : Type*} [CommRing R] (t : Fin (m + 1) → R) : (shr t).det = 1 := by
  have htri : (shr t).IsUpperTriangular := fun i j => by
    cases i using Fin.cases with
    | zero => exact fun h => absurd h (Fin.not_lt_zero j)
    | succ i' => cases j using Fin.cases with
      | zero => exact fun _ => by simp [shr]
      | succ j' => exact fun h => by simp [shr, ne_of_gt (Fin.succ_lt_succ_iff.mp h)]
  rw [det_of_isUpperTriangular htri, Fin.prod_univ_succ]; simp [shr]
private def ublk {m : ℕ} (s : RV (m + 1)) (N' : RM (m + 1)) : RM (m + 2) :=
  Matrix.of fun i j => Fin.cases (Fin.cases (1 : ℝ) s j) (fun i' => Fin.cases 0 (N' i') j) i
private lemma int_cast_unit {n : ℕ} {U : ZM n} (hU : IsUnit U.det) : IsUnit (matR U) := by
  rw [isUnit_iff_isUnit_det, show (matR U).det = (U.det : ℝ) by simpa using ((Int.castRingHom ℝ).map_det U).symm]
  rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
private lemma tr_diag_apply {n : ℕ} (N : RM n) (a : RV n) (i j : Fin n) :
    (Nᵀ * diagonal a * N) i j = ∑ k, N k i * a k * N k j := by
  rw [mul_apply]; exact sum_congr rfl fun k _ => by rw [mul_diagonal]; rfl
private lemma quad_tr_diag {n : ℕ} (N : RM n) (a z : RV n) :
    z ⬝ᵥ (Nᵀ * diagonal a * N) *ᵥ z = ∑ k, a k * (N *ᵥ z) k ^ 2 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun k _ => by ring
private lemma conj_diag_col {n : ℕ} (H : RM n) (U : ZM n) (j : Fin n) :
    ((matR U)ᵀ * H * matR U) j j = toR (fun k => U k j) ⬝ᵥ H *ᵥ toR (fun k => U k j) := by
  have hcol : matR U *ᵥ Pi.single j 1 = toR (fun k => U k j) := funext fun k => by
    simp [matR, toR, mulVec, dotProduct, Pi.single_apply]
  have hd : ((matR U)ᵀ * H * matR U) j j =
      Pi.single j 1 ⬝ᵥ ((matR U)ᵀ * H * matR U) *ᵥ Pi.single j 1 := by simp [mulVec, dotProduct, Pi.single_apply]
  rw [hd, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hcol]
private theorem hkz_decomp :
    ∀ (m : ℕ) (H : RM (m + 1)), H.PosDef →
      ∃ (U : ZM (m + 1)) (a : RV (m + 1)) (N : RM (m + 1)),
        IsUnit U.det ∧ (∀ i, 0 < a i) ∧ (∀ i, N i i = 1) ∧
        (∀ i j, j < i → N i j = 0) ∧ (∀ i j, i < j → |N i j| ≤ (1 / 2 : ℝ)) ∧
        (matR U)ᵀ * H * matR U = Nᵀ * diagonal a * N ∧
        (∀ (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1), (3 / 4 : ℝ) * a i ≤ a ⟨i.1 + 1, hi⟩)
  | 0, H, hH => ⟨1, fun _ => H 0 0, 1, by simp, fun _ => hH.diag_pos, fun _ => by simp,
      fun i j h => by omega, fun i j h => by omega,
      by ext i j; fin_cases i; fin_cases j; simp [matR], fun i hi => by omega⟩
  | m + 1, H, hH => by
    obtain ⟨u₁, hu₁ne, hu₁min⟩ := minInt hH
    have hprim : univ.gcd (fun i => (u₁ i).natAbs) = 1 := by
      set g := univ.gcd (fun i => (u₁ i).natAbs)
      have hgp : 1 ≤ g := Nat.pos_of_ne_zero fun hg0 => hu₁ne <| funext fun i =>
        Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (hg0 ▸ gcd_dvd (mem_univ i)))
      set u' : ZV (m + 2) := fun i => u₁ i / (g : ℤ)
      have hu_eq : ∀ i, (g : ℤ) * u' i = u₁ i := fun i =>
        Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (gcd_dvd (mem_univ i)))
      have hu'ne : u' ≠ 0 := fun h0 => hu₁ne <| funext fun i => by rw [← hu_eq i, h0]; simp
      have hq_eq : toR u₁ ⬝ᵥ H *ᵥ toR u₁ = (g : ℝ) ^ 2 * (toR u' ⬝ᵥ H *ᵥ toR u') := by
        rw [show toR u₁ = (g : ℝ) • toR u' from funext fun i => by simp [toR, ← hu_eq i],
          mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      have hcne : toR u' ≠ 0 := fun h0 => hu'ne <| funext fun i => Int.cast_eq_zero.mp (congr_fun h0 i)
      have hq'p : 0 < toR u' ⬝ᵥ H *ᵥ toR u' := by simpa [star_trivial] using hH.dotProduct_mulVec_pos hcne
      have hle := hu₁min u' hu'ne; rw [hq_eq] at hle
      have : g * g ≤ 1 := by exact_mod_cast (show ((g * g : ℕ) : ℝ) ≤ (1 : ℕ) by push_cast; nlinarith)
      nlinarith
    obtain ⟨U₁, hU₁d, hU₁c⟩ := complS (m + 1) u₁ hprim
    set M := (matR U₁)ᵀ * H * matR U₁
    have hM_pd : M.PosDef := by
      simpa [M, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (IsUnit.posDef_star_left_conjugate_iff (int_cast_unit hU₁d)).mpr hH
    have hMsym := isHermitian_iff_isSymm.mp hM_pd.isHermitian
    set a₀ := M 0 0; have ha₀p : 0 < a₀ := hM_pd.diag_pos; have ha₀n := ne_of_gt ha₀p
    have ha₀_eq : a₀ = toR u₁ ⬝ᵥ H *ᵥ toR u₁ := by simpa only [a₀, M, hU₁c] using conj_diag_col H U₁ 0
    set b : RV (m + 1) := fun i => M 0 i.succ
    set C := M.submatrix Fin.succ Fin.succ; set H' := C - a₀⁻¹ • vecMulVec b b
    have hH'_pd : H'.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun y hy => ?_
      · ext i j; have hC : C j i = C i j := congr_fun (congr_fun hMsym.eq i.succ) j.succ
        simp only [H', transpose_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hC]; ring
      · simp only [star_trivial]; set c := -a₀⁻¹ * (b ⬝ᵥ y); set x : RV (m + 2) := Fin.cons c y
        have hxp : 0 < x ⬝ᵥ M *ᵥ x := by
          simpa [star_trivial] using hM_pd.dotProduct_mulVec_pos fun h0 => hy <| funext fun i => by
            simpa [x] using congr_fun h0 i.succ
        have hMr : ∀ i, M i.succ 0 = b i := fun i => congr_fun (congr_fun hMsym.eq 0) i.succ
        have hM0 : (M *ᵥ x) 0 = a₀ * c + b ⬝ᵥ y := by
          unfold mulVec dotProduct; rw [Fin.sum_univ_succ]; simp only [x, Fin.cons_zero, Fin.cons_succ, a₀, b]
        have hMs : ∀ i, (M *ᵥ x) i.succ = b i * c + (C *ᵥ y) i := fun i => by
          unfold mulVec dotProduct; rw [Fin.sum_univ_succ]; simp only [x, Fin.cons_zero, Fin.cons_succ, hMr, C, submatrix_apply]
        have h1 : x ⬝ᵥ M *ᵥ x = a₀ * c ^ 2 + 2 * c * (b ⬝ᵥ y) + y ⬝ᵥ C *ᵥ y := by
          unfold dotProduct; rw [Fin.sum_univ_succ]
          simp only [x, Fin.cons_zero, Fin.cons_succ, hM0, hMs, mul_add, sum_add_distrib]
          rw [show ∑ i, y i * (b i * c) = c * ∑ i, b i * y i by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
          dsimp only [dotProduct]; ring
        have h2 : y ⬝ᵥ H' *ᵥ y = y ⬝ᵥ C *ᵥ y - a₀⁻¹ * (b ⬝ᵥ y) ^ 2 := by
          simp only [H', sub_mulVec, smul_mulVec, vmv_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          rw [dotProduct_comm y b]; ring
        have : x ⬝ᵥ M *ᵥ x = y ⬝ᵥ H' *ᵥ y := by rw [h1, h2]; dsimp [c]; field_simp [ha₀n]; ring
        linarith
    obtain ⟨V, a', N', hVd, ha'p, hNd, hNl, hNu, hVeq, hLv'⟩ := hkz_decomp m H' hH'_pd
    set VR := matR V; set r := a₀⁻¹ • (VRᵀ *ᵥ b); set t := fun j => round (r j); set s := fun j => r j - (t j : ℝ)
    have hsl : ∀ j, |s j| ≤ (1 / 2 : ℝ) := fun j => abs_sub_round (r j)
    set U := U₁ * blk1 V * shr t; set a : RV (m + 2) := Fin.cons a₀ a'; set N := ublk s N'
    have hUd : IsUnit U.det := by simp only [U, det_mul, blk1_det, shr_det, mul_one]; exact hU₁d.mul hVd
    have hUeq : (matR U)ᵀ * H * matR U = Nᵀ * diagonal a * N := by
      set BV := blk1 VR; set TR := shr (fun j => (t j : ℝ)); set M₁ := BVᵀ * M * BV
      have hcb : matR (blk1 V) = BV := by ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blk1, BV, VR, matR]
      have hcs : matR (shr t) = TR := by ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [shr, TR, matR]
      have hUR : matR U = matR U₁ * BV * TR := by
        simp only [U, ← hcb, ← hcs]; change (Int.castRingHom ℝ).mapMatrix _ = _; rw [map_mul, map_mul]; rfl
      rw [hUR, show (matR U₁ * BV * TR)ᵀ * H * (matR U₁ * BV * TR) = TRᵀ * M₁ * TR by simp only [M₁, M, transpose_mul, Matrix.mul_assoc]]
      have hM0 : ∀ k, (BVᵀ * M) 0 k = M 0 k := fun k => by
        rw [mul_apply, Fin.sum_univ_succ, sum_eq_zero (fun l _ => by simp [BV, blk1]), add_zero]; simp [BV, blk1]
      have hMs : ∀ (i : Fin (m + 1)) k, (BVᵀ * M) i.succ k = ∑ l, VR l i * M l.succ k := fun i k => by
        rw [mul_apply, Fin.sum_univ_succ]; simp [BV, blk1]
      have h00 : M₁ 0 0 = a₀ := by
        change ((BVᵀ * M) * BV) 0 0 = a₀
        rw [mul_apply, Fin.sum_univ_succ, hM0, sum_eq_zero (fun k _ => by simp [BV, blk1]), add_zero]; simp [BV, blk1, a₀]
      have h0s : ∀ j, M₁ 0 j.succ = a₀ * r j := fun j => by
        have : M₁ 0 j.succ = (VRᵀ *ᵥ b) j := by
          change ((BVᵀ * M) * BV) 0 j.succ = _; rw [mul_apply, Fin.sum_univ_succ]; simp_rw [hM0]
          simp only [BV, blk1, of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
          unfold mulVec dotProduct; exact sum_congr rfl fun k _ => by simp [b, mul_comm]
        rw [this]; simp only [r, Pi.smul_apply, smul_eq_mul]; field_simp [ha₀n]
      have hs0 : ∀ i, M₁ i.succ 0 = a₀ * r i := fun i => by
        have hsym : M₁.IsSymm := by simp only [M₁, IsSymm, transpose_mul, transpose_transpose, hMsym.eq, Matrix.mul_assoc]
        rw [show M₁ i.succ 0 = M₁ 0 i.succ from congr_fun (congr_fun hsym.eq 0) i.succ, h0s i]
      have hss : ∀ i j, M₁ i.succ j.succ = (N'ᵀ * diagonal a' * N') i j + a₀ * r i * r j := fun i j => by
        have hc : M₁ i.succ j.succ = (VRᵀ * C * VR) i j := by
          change ((BVᵀ * M) * BV) i.succ j.succ = _; rw [mul_apply, Fin.sum_univ_succ]; simp_rw [hMs]
          simp only [BV, blk1, of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, mul_apply, transpose_apply, C, submatrix_apply]
        have hH'c : (VRᵀ * H' * VR) i j = (VRᵀ * C * VR) i j - a₀ * r i * r j := by
          rw [show VRᵀ * H' * VR = VRᵀ * C * VR - a₀⁻¹ • (VRᵀ * vecMulVec b b * VR) by simp [H', Matrix.mul_sub, Matrix.sub_mul],
            Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            show (VRᵀ * vecMulVec b b * VR) i j = (VRᵀ *ᵥ b) i * (VRᵀ *ᵥ b) j by
              simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, transpose_apply, sum_mul, mul_sum]
              exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring]
          simp only [r, Pi.smul_apply, smul_eq_mul]; field_simp [ha₀n]
        linarith [congr_fun (congr_fun hVeq i) j]
      ext i j
      rw [show (TRᵀ * M₁ * TR) i j = ∑ k, ∑ l, TR k i * M₁ k l * TR l j by simp only [mul_apply, transpose_apply, sum_mul]; exact sum_comm, tr_diag_apply]
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ (f := fun l => TR _ i * M₁ _ l * TR l j)]
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [TR, N, shr, ublk, a, h00]
      · simp [TR, N, shr, ublk, a, h00, h0s, s]; ring
      · simp [TR, N, shr, ublk, a, h00, hs0, s]; ring
      · simp [TR, N, shr, ublk, a, h00, h0s, hs0, hss, sum_add_distrib]; rw [← tr_diag_apply N' a']; simp only [s]; ring
    refine ⟨U, a, N, hUd, Fin.cases ha₀p ha'p,
      Fin.cases (by simp [N, ublk]) (fun i' => by simpa [N, ublk] using hNd i'),
      fun i j => Fin.cases (fun h => absurd h (Fin.not_lt_zero j))
        (fun i' => Fin.cases (fun _ => by simp [N, ublk]) (fun j' h => by simpa [N, ublk] using hNl i' j' (Fin.succ_lt_succ_iff.mp h)) j) i,
      fun i j => Fin.cases (Fin.cases (fun h => absurd h (lt_irrefl 0)) (fun j' _ => by simpa [N, ublk] using hsl j') j)
        (fun i' => Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun j' h => by simpa [N, ublk] using hNu i' j' (Fin.succ_lt_succ_iff.mp h)) j) i,
      hUeq, fun i => Fin.cases (fun _ => ?_) (fun i' hi => ?_) i⟩
    · set col1 : ZV (m + 2) := fun k => U k (0 : Fin (m + 1)).succ
      have hP11 : toR col1 ⬝ᵥ H *ᵥ toR col1 = a₀ * (s 0) ^ 2 + a' 0 := by
        rw [← conj_diag_col H U (0 : Fin (m + 1)).succ, hUeq, tr_diag_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [N, ublk, a, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
        rw [sum_eq_zero (fun k _ => by rw [hNl k.succ 0 (Fin.succ_pos k)]; simp), add_zero, hNd 0]; ring
      have hne1 : col1 ≠ 0 := fun h0 => by
        have : toR col1 ⬝ᵥ H *ᵥ toR col1 = 0 := by rw [show toR col1 = 0 from funext fun k => by simp [toR, h0], mulVec_zero, dotProduct_zero]
        nlinarith [sq_nonneg (s 0), ha'p 0]
      have hle := hu₁min col1 hne1; rw [← ha₀_eq, hP11] at hle
      have : (s 0) ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [hsl 0, sq_abs (s 0), abs_nonneg (s 0)]
      change (3 / 4 : ℝ) * a₀ ≤ a' 0; nlinarith
    · have hi' : i'.1 + 1 < m + 1 := by simpa using hi
      rw [show a ⟨i'.succ.1 + 1, hi⟩ = a' ⟨i'.1 + 1, hi'⟩ by
        rw [show (⟨i'.succ.1 + 1, hi⟩ : Fin (m + 2)) = (⟨i'.1 + 1, hi'⟩ : Fin (m + 1)).succ by ext; simp]; rfl]
      exact hLv' i' hi'
private lemma geom_half :
    ∀ d : ℕ, 1 + (1 / 2 : ℝ) * ∑ r ∈ range d, (3 / 2 : ℝ) ^ r = (3 / 2 : ℝ) ^ d
  | 0 => by simp
  | d + 1 => by rw [sum_range_succ, mul_add, ← add_assoc, geom_half d, pow_succ]; ring
private lemma back_subst {n : ℕ} (N : RM n) (hd : ∀ i, N i i = 1)
    (hl : ∀ i j, j < i → N i j = 0) (hu : ∀ i j, i < j → |N i j| ≤ (1 / 2 : ℝ))
    (z : RV n) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ i, |(N *ᵥ z) i| ≤ W) :
    ∀ i : Fin n, |z i| ≤ (3 / 2 : ℝ) ^ (n - 1 - i.1) * W := by
  set q : ℝ := 3 / 2; set f : Fin n → ℝ := fun j => q ^ (n - 1 - j.1)
  suffices h : ∀ d, ∀ i : Fin n, n - 1 - i.1 = d → |z i| ≤ q ^ d * W from fun i => h _ i rfl
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hid; set s := univ.filter (fun j : Fin n => i < j)
    have hsplit : (N *ᵥ z) i = z i + ∑ j ∈ s, N i j * z j := by
      change ∑ j : Fin n, N i j * z j = _
      rw [← add_sum_erase _ _ (mem_univ i), hd i, one_mul]; congr 1
      refine (sum_subset (fun j hj => mem_erase.mpr ⟨ne_of_gt (mem_filter.mp hj).2, mem_univ j⟩)
        (fun j hj hnot => by rw [hl i j (lt_of_le_of_ne (not_lt.mp fun hgt =>
          hnot (mem_filter.mpr ⟨mem_univ j, hgt⟩)) (mem_erase.mp hj).1), zero_mul])).symm
    have htri : |z i| ≤ W + ((1 / 2 : ℝ) * ∑ j ∈ s, f j) * W := by
      have h1 : |z i| ≤ W + ∑ j ∈ s, (1 / 2 : ℝ) * (f j * W) := by
        calc |z i| ≤ |(N *ᵥ z) i| + |∑ j ∈ s, N i j * z j| := by
              rw [show z i = (N *ᵥ z) i - ∑ j ∈ s, N i j * z j by linarith]; exact abs_sub _ _
          _ ≤ W + ∑ j ∈ s, |N i j * z j| := by gcongr; exact hw i; exact abs_sum_le_sum_abs _ _
          _ ≤ _ := by
              gcongr with j hj; rw [abs_mul]
              exact mul_le_mul (hu i j (mem_filter.mp hj).2)
                (ih _ (by have := (mem_filter.mp hj).2; omega) j rfl) (abs_nonneg _) (by norm_num)
      rwa [show ∑ j ∈ s, (1 / 2 : ℝ) * (f j * W) = ((1 / 2 : ℝ) * ∑ j ∈ s, f j) * W by
        rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring] at h1
    have hsum : ∑ j ∈ s, f j ≤ ∑ r ∈ range d, q ^ r := by
      rw [← sum_image (f := fun r => q ^ r) (g := fun j : Fin n => n - 1 - j.1)
        (fun j₁ _ j₂ _ heq => by dsimp at heq; ext; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
      rcases mem_image.mp hr with ⟨j, hj, rfl⟩; have := (mem_filter.mp hj).2; rw [mem_range]; omega
    have hstep : W + ((1 / 2 : ℝ) * ∑ j ∈ s, f j) * W ≤ (1 + (1 / 2 : ℝ) * ∑ r ∈ range d, q ^ r) * W := by nlinarith
    rw [show 1 + (1 / 2 : ℝ) * ∑ r ∈ range d, q ^ r = q ^ d from geom_half d] at hstep; linarith
private lemma lovasz_lb {n : ℕ} {a : RV n}
    (hstep : ∀ (i : Fin n) (hi : i.1 + 1 < n), (3 / 4 : ℝ) * a i ≤ a ⟨i.1 + 1, hi⟩) :
    ∀ (k : ℕ) (hk : k < n), (3 / 4 : ℝ) ^ k * a ⟨0, Nat.zero_lt_of_lt hk⟩ ≤ a ⟨k, hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' := Nat.lt_of_succ_lt hk; have := lovasz_lb hstep k hk'; have := hstep ⟨k, hk'⟩ hk
    rw [pow_succ']; nlinarith
end M2

theorem exists_hkz_reduced_box {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (E_inv D_max : ℕ) (hE : 1 ≤ E_inv) (_hD : 1 ≤ D_max)
    (hdet : H.det ≤ (D_max : ℝ))
    (hthick : ∀ u : Fin n → ℤ, u ≠ 0 →
      (1 : ℝ) / (E_inv : ℝ) ≤ dotProduct (Int.cast ∘ u) (H.mulVec (Int.cast ∘ u))) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
      let P : Matrix (Fin n) (Fin n) ℝ := (U.map Int.cast)ᵀ * H * (U.map Int.cast)
      (∀ i : Fin n, P i i ≤ (A_nat n E_inv D_max : ℝ)) ∧
      (∀ z : Fin n → ℝ, ∀ i : Fin n, (z i) ^ 2 ≤ (C_inv n E_inv : ℝ) * dotProduct z (P.mulVec z)) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨U, a, N, hUd, hap, hNd, hNl, hNu, hPeq, hLov⟩ := hkz_decomp m H hH
    set P : RM (m + 1) := (matR U)ᵀ * H * matR U
    have hEp : (0 : ℝ) < E_inv := by exact_mod_cast hE
    have ha0 : (1 : ℝ) / E_inv ≤ a 0 := by
      set c0 : Fin (m + 1) → ℤ := fun k => U k 0
      have h0a : P 0 0 = a 0 := by
        rw [hPeq, tr_diag_apply, Fin.sum_univ_succ,
          sum_eq_zero (fun k _ => by rw [hNl k.succ 0 (Fin.succ_pos k)]; simp), add_zero, hNd 0]; ring
      have h0q : P 0 0 = toR c0 ⬝ᵥ H *ᵥ toR c0 := conj_diag_col H U 0
      have hne0 : c0 ≠ 0 := fun h0 => by
        have : toR c0 ⬝ᵥ H *ᵥ toR c0 = 0 := by
          rw [show toR c0 = 0 from funext fun k => by simp [toR, h0], mulVec_zero, dotProduct_zero]
        linarith [hap 0]
      rw [← h0a, h0q]; exact hthick c0 hne0
    have ha_lb : ∀ j : Fin (m + 1), (3 / 4 : ℝ) ^ j.1 * (1 / E_inv) ≤ a j := fun j =>
      le_trans (mul_le_mul_of_nonneg_left ha0 (by positivity))
        (by simpa using lovasz_lb hLov j.1 j.2)
    refine ⟨U, hUd, ?_, ?_⟩
    · have hprod : ∏ j, a j = H.det := by
        have hU2 : (matR U).det ^ 2 = 1 := by
          rw [show (matR U).det = (U.det : ℝ) by simpa using ((Int.castRingHom ℝ).map_det U).symm]
          rcases Int.isUnit_iff.mp hUd with h | h <;> simp [h]
        have hdetP : P.det = H.det := by simp only [P, det_mul, det_transpose]; nlinarith
        have hN : N.det = 1 := (det_of_isUpperTriangular fun i j h => hNl i j h).trans (prod_eq_one fun i _ => hNd i)
        rw [← hdetP, hPeq, det_mul, det_mul, det_transpose, hN, det_diagonal]; ring
      set Ba := (2 : ℝ) ^ ((m + 1) * (m + 1)) * D_max * (E_inv : ℝ) ^ m
      have ha_ub : ∀ k : Fin (m + 1), a k ≤ Ba := fun k => by
        set La := ((1 / 2 : ℝ) ^ m * (1 / E_inv)) ^ m
        have hplb : La ≤ ∏ j ∈ univ.erase k, a j := by
          have hc : (univ.erase k).card = m := by rw [card_erase_of_mem (mem_univ k), card_fin]; omega
          calc La = ∏ _j ∈ univ.erase k, ((1 / 2 : ℝ) ^ m * (1 / E_inv)) := by rw [prod_const, hc]
            _ ≤ _ := prod_le_prod (fun _ _ => by positivity) fun j _ => le_trans (mul_le_mul_of_nonneg_right
              (le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt_succ j.2))
                (pow_le_pow_left₀ (by norm_num) (by norm_num) j.1)) (by positivity)) (ha_lb j)
        have hm1 : a k * La ≤ D_max := by linarith [mul_prod_erase univ a (mem_univ k), mul_le_mul_of_nonneg_left hplb (hap k).le]
        have hak : a k ≤ (2 : ℝ) ^ (m * m) * D_max * (E_inv : ℝ) ^ m := by
          rw [show (2 : ℝ) ^ (m * m) * D_max * (E_inv : ℝ) ^ m = D_max / La by
            dsimp [La]; rw [mul_pow, ← pow_mul, _root_.one_div_pow, _root_.one_div_pow]
            field_simp [pow_ne_zero m (ne_of_gt hEp), pow_ne_zero (m * m) (two_ne_zero (α := ℝ))]]
          exact (le_div_iff₀ (by positivity)).mpr hm1
        exact le_trans hak (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by nlinarith)) (Nat.cast_nonneg D_max)) (by positivity))
      intro i; change P i i ≤ (A_nat (m + 1) E_inv D_max : ℝ)
      rw [show P i i = ∑ k, a k * (N k i) ^ 2 by rw [hPeq, tr_diag_apply]; exact sum_congr rfl fun k _ => by ring]
      calc ∑ k : Fin (m + 1), a k * (N k i) ^ 2 ≤ ∑ _k : Fin (m + 1), Ba := sum_le_sum fun k _ => by
            have hN2 : (N k i) ^ 2 ≤ 1 := by
              rcases lt_trichotomy k i with hlt | rfl | hgt
              · nlinarith [hNu k i hlt, sq_abs (N k i), abs_nonneg (N k i)]
              · rw [hNd k]; norm_num
              · rw [hNl k i hgt]; norm_num
            linarith [mul_le_mul_of_nonneg_left hN2 (hap k).le, ha_ub k]
        _ = ((m + 1 : ℕ) : ℝ) * Ba := by rw [sum_const, card_fin, nsmul_eq_mul]
        _ ≤ (A_nat (m + 1) E_inv D_max : ℝ) := by
          simp only [Ba, A_nat, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; linarith
    · intro z i; set w := N *ᵥ z; set Q := z ⬝ᵥ P *ᵥ z
      obtain ⟨k, _, hkm⟩ := exists_max_image univ (fun j => |w j|) univ_nonempty
      have hzi : |z i| ≤ (3 / 2 : ℝ) ^ m * |w k| := le_trans
        (back_subst N hNd hNl hNu z |w k| (abs_nonneg _) (fun j => hkm j (mem_univ j)) i)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _))
      have hq : Q = ∑ j, a j * (w j) ^ 2 := by rw [show Q = z ⬝ᵥ P *ᵥ z from rfl, hPeq, quad_tr_diag]
      have hwk : (w k) ^ 2 ≤ (4 / 3 : ℝ) ^ m * E_inv * Q := by
        have hak : (3 / 4 : ℝ) ^ m * (1 / E_inv) ≤ a k := le_trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt_succ k.2)) (by positivity)) (ha_lb k)
        have htl : a k * (w k) ^ 2 ≤ Q := hq ▸ single_le_sum (f := fun j => a j * (w j) ^ 2) (fun j _ => mul_nonneg (hap j).le (sq_nonneg _)) (mem_univ k)
        rw [show (4 / 3 : ℝ) ^ m * E_inv * Q = Q / ((3 / 4 : ℝ) ^ m * (1 / E_inv)) by rw [div_pow, div_pow]; field_simp [ne_of_gt hEp]]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith [mul_le_mul_of_nonneg_right hak (sq_nonneg (w k))])
      have hzi2 : (z i) ^ 2 ≤ ((3 / 2 : ℝ) ^ m) ^ 2 * (w k) ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hzi 2; rwa [sq_abs, mul_pow, sq_abs] at hsq
      have hqn : 0 ≤ Q := by rw [hq]; exact sum_nonneg fun j _ => mul_nonneg (hap j).le (sq_nonneg _)
      calc (z i) ^ 2 ≤ ((3 / 2 : ℝ) ^ m) ^ 2 * (w k) ^ 2 := hzi2
        _ ≤ ((3 / 2 : ℝ) ^ m) ^ 2 * ((4 / 3 : ℝ) ^ m * E_inv * Q) := mul_le_mul_of_nonneg_left hwk (by positivity)
        _ = (3 : ℝ) ^ m * E_inv * Q := by
          rw [← mul_assoc, ← mul_assoc, show ((3 / 2 : ℝ) ^ m) ^ 2 * (4 / 3 : ℝ) ^ m = (3 : ℝ) ^ m by rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num]
        _ ≤ (3 : ℝ) ^ (m + 1) * E_inv * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)) (by positivity)) hqn
        _ = (C_inv (m + 1) E_inv : ℝ) * Q := by simp [C_inv]

end M2Body

end Mod2

namespace Mod3

open scoped BigOperators Matrix

section PrivateHelpers

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev IMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev IVec (n : ℕ) := Fin n → ℤ
private abbrev toR (y : IVec n) : Vec n := Int.cast ∘ y

/-! ### Section 1: Bilinear Form and Majorant Algebra -/

private lemma bilin_symm {G : Mat n} (hGs : G.IsSymm) (a b : Vec n) :
    a ⬝ᵥ G *ᵥ b = b ⬝ᵥ G *ᵥ a := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : G j i = G i j := congr_fun (congr_fun hGs i) j
  rw [hij]; ring

private lemma bilin_smul_l (G : Mat n) (c : ℝ) (a b : Vec n) :
    (c • a) ⬝ᵥ G *ᵥ b = c * (a ⬝ᵥ G *ᵥ b) := by rw [smul_dotProduct, smul_eq_mul]

private lemma bilin_smul_r (G : Mat n) (c : ℝ) (a b : Vec n) :
    a ⬝ᵥ G *ᵥ (c • b) = c * (a ⬝ᵥ G *ᵥ b) := by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma quad_add {G : Mat n} (hGs : G.IsSymm) (a b : Vec n) :
    (a + b) ⬝ᵥ G *ᵥ (a + b) = a ⬝ᵥ G *ᵥ a + 2 * (a ⬝ᵥ G *ᵥ b) + b ⬝ᵥ G *ᵥ b := by
  rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add, bilin_symm hGs b a]; ring

private lemma quad_sub {G : Mat n} (hGs : G.IsSymm) (a b : Vec n) :
    (a - b) ⬝ᵥ G *ᵥ (a - b) = a ⬝ᵥ G *ᵥ a - 2 * (a ⬝ᵥ G *ᵥ b) + b ⬝ᵥ G *ᵥ b := by
  rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, bilin_symm hGs b a]; ring

private lemma quad_smul (G : Mat n) (c : ℝ) (a : Vec n) :
    (c • a) ⬝ᵥ G *ᵥ (c • a) = c ^ 2 * (a ⬝ᵥ G *ᵥ a) := by rw [bilin_smul_l, bilin_smul_r]; ring

private lemma bilin_int_cast (G_int : IMat n) (a b : IVec n) :
    toR a ⬝ᵥ (G_int.map Int.cast) *ᵥ toR b = ((a ⬝ᵥ G_int *ᵥ b : ℤ) : ℝ) := by
  simp only [toR, dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.map_apply,
    Int.cast_sum, Int.cast_mul]

private lemma toR_ne_zero {y : IVec n} (hy : y ≠ 0) : toR y ≠ 0 := by
  intro h; apply hy; funext i
  have hi : ((y i : ℤ) : ℝ) = 0 := congr_fun h i
  exact_mod_cast hi

private lemma toR_smul (m : ℤ) (y : IVec n) : toR (m • y) = (m : ℝ) • toR y :=
  funext fun i => by simp [toR, Pi.smul_apply]

private lemma vecMulVec_quad (u x : Vec n) :
    x ⬝ᵥ (Matrix.vecMulVec u u) *ᵥ x = (x ⬝ᵥ u) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  have h1 : ∀ i, ∑ j : Fin n, u i * u j * x j = u i * ∑ j : Fin n, x j * u j := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 : (∑ i : Fin n, x i * (u i * ∑ j : Fin n, x j * u j)) =
      (∑ i : Fin n, x i * u i) * ∑ j : Fin n, x j * u j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]; ring

private lemma majorant_quad (G : Mat n) (v x : Vec n) :
    x ⬝ᵥ majorant G v *ᵥ x = x ⬝ᵥ G *ᵥ x + 2 * (x ⬝ᵥ G *ᵥ v) ^ 2 := by
  unfold majorant
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_quad]

private lemma majorant_smul_quad (G : Mat n) (v : Vec n) (c : ℝ) (x : Vec n) :
    (c • x) ⬝ᵥ majorant G v *ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ majorant G v *ᵥ x) := by
  rw [majorant_quad, majorant_quad, quad_smul, bilin_smul_l]; ring

private lemma majorant_isSymm {G : Mat n} (hGs : G.IsSymm) (v : Vec n) : (majorant G v).IsSymm := by
  rw [Matrix.IsSymm]; ext i j; change majorant G v j i = majorant G v i j
  have hij : G j i = G i j := congr_fun (congr_fun hGs i) j
  simp only [majorant, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hij]; ring

private lemma int_sq_ge_one {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ ((k : ℝ)) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
  have h2 : ((k : ℝ)) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  nlinarith

private lemma gcd_one_ne_zero {y : IVec n} (h : Finset.univ.gcd (fun i => (y i).natAbs) = 1) : y ≠ 0 :=
  fun h0 => by
    have : Finset.univ.gcd (fun i => (y i).natAbs) = 0 := Finset.gcd_eq_zero_iff.mpr fun i _ => by simp [h0]
    omega

private lemma int_pos_ge_one {N : ℤ} (h : (0 : ℝ) < (N : ℝ)) : (1 : ℝ) ≤ (N : ℝ) := by
  have hZ : (0 : ℤ) < N := by exact_mod_cast h
  exact_mod_cast (show (1 : ℤ) ≤ N by omega)

/-! ### Section 2: Hyperbolic Majorant Geometry -/

private lemma universal_pos_polar {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v < 0) :
    ∀ x : Vec n, x ≠ 0 → x ⬝ᵥ G *ᵥ v = 0 → 0 < x ⬝ᵥ G *ᵥ x := by
  rcases hG with ⟨hGs, _, v0, hv0, hpol0⟩
  have hv_ne : v ≠ 0 := fun h => by rw [h, Matrix.mulVec_zero, dotProduct_zero] at hv; linarith
  have hvv0 : v ⬝ᵥ G *ᵥ v0 ≠ 0 := fun h0 => by linarith [hpol0 v hv_ne h0]
  intro x hx hxv
  let a := v ⬝ᵥ G *ᵥ v0; let b := x ⬝ᵥ G *ᵥ v0; let u := a • x - b • v
  have huv0 : u ⬝ᵥ G *ᵥ v0 = 0 := by simp only [u, sub_dotProduct, bilin_smul_l, a, b]; ring
  have hu_ne : u ≠ 0 := fun hu0 => by
    have huv : u ⬝ᵥ G *ᵥ v = 0 := by rw [hu0, zero_dotProduct]
    simp only [u, sub_dotProduct, bilin_smul_l, hxv] at huv
    have hb0 : b = 0 := (mul_eq_zero.mp (by linarith : b * (v ⬝ᵥ G *ᵥ v) = 0)).resolve_right hv.ne
    exact (smul_eq_zero.mp (by simpa [u, hb0] using hu0 : a • x = 0)).elim hvv0 hx
  have hQu := hpol0 u hu_ne huv0
  have hQu_eq : u ⬝ᵥ G *ᵥ u = a ^ 2 * (x ⬝ᵥ G *ᵥ x) + b ^ 2 * (v ⬝ᵥ G *ᵥ v) := by
    simp only [u, quad_sub hGs, bilin_smul_l, bilin_smul_r, hxv]; ring
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hv.le, sq_pos_of_ne_zero hvv0]

private lemma bilin_ne_zero_of_quad_nonpos {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v a : Vec n} (hv : v ⬝ᵥ G *ᵥ v < 0) (ha : a ≠ 0) (hQa : a ⬝ᵥ G *ᵥ a ≤ 0) : a ⬝ᵥ G *ᵥ v ≠ 0 :=
  fun h0 => by linarith [universal_pos_polar hG hv a ha h0]

private lemma orth_decomp {G : Mat n} (hGs : G.IsSymm) {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v = -1)
    (a b : Vec n) :
    let ap := a + (a ⬝ᵥ G *ᵥ v) • v; let bp := b + (b ⬝ᵥ G *ᵥ v) • v
    ap ⬝ᵥ G *ᵥ v = 0 ∧ ap ⬝ᵥ G *ᵥ ap = a ⬝ᵥ G *ᵥ a + (a ⬝ᵥ G *ᵥ v) ^ 2 ∧
    a ⬝ᵥ G *ᵥ b = ap ⬝ᵥ G *ᵥ bp - (a ⬝ᵥ G *ᵥ v) * (b ⬝ᵥ G *ᵥ v) ∧
    a ⬝ᵥ majorant G v *ᵥ a = ap ⬝ᵥ G *ᵥ ap + (a ⬝ᵥ G *ᵥ v) ^ 2 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add_dotProduct, bilin_smul_l, hv]; ring
  · simp only [quad_add hGs, bilin_smul_l, bilin_smul_r, hv]; ring
  · simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add, bilin_smul_l, bilin_smul_r, hv,
      bilin_symm hGs v b]; ring
  · rw [majorant_quad]; simp only [quad_add hGs, bilin_smul_l, bilin_smul_r, hv]; ring

private lemma orth_part_quad_nonneg {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v = -1) (a : Vec n) : 0 ≤ a ⬝ᵥ G *ᵥ a + (a ⬝ᵥ G *ᵥ v) ^ 2 := by
  rcases orth_decomp hG.1 hv a a with ⟨hperp, hQ, _, _⟩
  rw [← hQ]; by_cases h0 : a + (a ⬝ᵥ G *ᵥ v) • v = 0
  · rw [h0, Matrix.mulVec_zero, dotProduct_zero]
  · exact (universal_pos_polar hG (by linarith) _ h0 hperp).le

private lemma majorant_pos_of_ne_zero {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v = -1) {a : Vec n} (ha : a ≠ 0) : 0 < a ⬝ᵥ majorant G v *ᵥ a := by
  rcases orth_decomp hG.1 hv a a with ⟨hperp, _, _, hHa⟩
  rw [hHa]; by_cases h0 : a + (a ⬝ᵥ G *ᵥ v) • v = 0
  · have hbv : a ⬝ᵥ G *ᵥ v ≠ 0 := fun hb => ha (by simpa [hb] using h0)
    rw [h0, Matrix.mulVec_zero, dotProduct_zero, zero_add]; exact sq_pos_of_ne_zero hbv
  · linarith [universal_pos_polar hG (by linarith) _ h0 hperp, sq_nonneg (a ⬝ᵥ G *ᵥ v)]

private lemma majorant_nonneg {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v = -1) (a : Vec n) : 0 ≤ a ⬝ᵥ majorant G v *ᵥ a := by
  by_cases ha : a = 0; · rw [ha, Matrix.mulVec_zero, dotProduct_zero]
  · exact (majorant_pos_of_ne_zero hG hv ha).le

private lemma majorant_ge_one_of_nonisotropic {G_int : IMat n}
    (hG : IsHyperbolicMatrix (G_int.map Int.cast)) {v : Vec n}
    (hv : v ⬝ᵥ (G_int.map Int.cast) *ᵥ v = -1) {y : IVec n} (hni : y ⬝ᵥ G_int *ᵥ y ≠ 0) :
    (1 : ℝ) ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v *ᵥ toR y := by
  have habs : |toR y ⬝ᵥ (G_int.map Int.cast) *ᵥ toR y| ≤
      toR y ⬝ᵥ majorant (G_int.map Int.cast) v *ᵥ toR y := by
    rw [majorant_quad, abs_le]
    exact ⟨by linarith [orth_part_quad_nonneg hG hv (toR y)],
      by linarith [sq_nonneg (toR y ⬝ᵥ (G_int.map Int.cast) *ᵥ v)]⟩
  rw [bilin_int_cast] at habs
  have h1 : (1 : ℝ) ≤ |((y ⬝ᵥ G_int *ᵥ y : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hni)
  linarith

private lemma polar_cauchy_schwarz {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v < 0) {p q : Vec n} (hp : p ⬝ᵥ G *ᵥ v = 0) (hq : q ⬝ᵥ G *ᵥ v = 0) :
    (p ⬝ᵥ G *ᵥ q) ^ 2 ≤ (p ⬝ᵥ G *ᵥ p) * (q ⬝ᵥ G *ᵥ q) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hQq := universal_pos_polar hG hv q hq0 hq
    let t := -(p ⬝ᵥ G *ᵥ q / (q ⬝ᵥ G *ᵥ q))
    have hnn : 0 ≤ (p + t • q) ⬝ᵥ G *ᵥ (p + t • q) := by
      by_cases h0 : p + t • q = 0
      · rw [h0, Matrix.mulVec_zero, dotProduct_zero]
      · exact (universal_pos_polar hG hv _ h0 (by rw [add_dotProduct, bilin_smul_l, hp, hq]; ring)).le
    rw [quad_add hG.1, quad_smul, bilin_smul_r] at hnn
    have hmul := mul_nonneg hQq.le hnn
    have hid : (q ⬝ᵥ G *ᵥ q) * (p ⬝ᵥ G *ᵥ p + 2 * (t * (p ⬝ᵥ G *ᵥ q)) + t ^ 2 * (q ⬝ᵥ G *ᵥ q)) =
        (p ⬝ᵥ G *ᵥ p) * (q ⬝ᵥ G *ᵥ q) - (p ⬝ᵥ G *ᵥ q) ^ 2 := by
      dsimp only [t]; field_simp [hQq.ne']; ring
    linarith

private lemma bilin_sq_le_majorant {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v = -1) (a b : Vec n) :
    (a ⬝ᵥ G *ᵥ b) ^ 2 ≤ (a ⬝ᵥ majorant G v *ᵥ a) * (b ⬝ᵥ majorant G v *ᵥ b) := by
  rcases orth_decomp hG.1 hv a b with ⟨hap, hQa, hBab, hHa⟩
  rcases orth_decomp hG.1 hv b a with ⟨hbp, hQb, _, hHb⟩
  have hcs := polar_cauchy_schwarz hG (by linarith) hap hbp
  set α := a ⬝ᵥ G *ᵥ v; set β := b ⬝ᵥ G *ᵥ v
  set ap := a + α • v; set bp := b + β • v
  have hAnn : 0 ≤ ap ⬝ᵥ G *ᵥ ap := by linarith [orth_part_quad_nonneg hG hv a]
  have hBnn : 0 ≤ bp ⬝ᵥ G *ᵥ bp := by linarith [orth_part_quad_nonneg hG hv b]
  set p := ap ⬝ᵥ G *ᵥ bp; set A1 := ap ⬝ᵥ G *ᵥ ap; set B1 := bp ⬝ᵥ G *ᵥ bp
  rw [hBab, hHa, hHb]
  have hsum_nn : 0 ≤ A1 * β ^ 2 + B1 * α ^ 2 := by positivity
  have hsq : (-2 * p * α * β) ^ 2 ≤ (A1 * β ^ 2 + B1 * α ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (A1 * β ^ 2 - B1 * α ^ 2), mul_nonneg (sq_nonneg (α * β)) (sub_nonneg.mpr hcs)]
  nlinarith

private lemma lightcone_neg_of_neg {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ a b : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1) (hb : b ≠ 0)
    (hQa : a ⬝ᵥ G *ᵥ a ≤ 0) (hQb : b ⬝ᵥ G *ᵥ b ≤ 0) (ha0 : a ⬝ᵥ G *ᵥ v₀ < 0) (hab : a ⬝ᵥ G *ᵥ b < 0) :
    b ⬝ᵥ G *ᵥ v₀ < 0 := by
  have hne := bilin_ne_zero_of_quad_nonpos hG (by linarith : v₀ ⬝ᵥ G *ᵥ v₀ < 0) hb hQb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · rcases orth_decomp hG.1 hv₀ a b with ⟨hap, hQa', hBab, _⟩
    rcases orth_decomp hG.1 hv₀ b a with ⟨hbp, hQb', _, _⟩
    have hcs := polar_cauchy_schwarz hG (by linarith) hap hbp
    set α := a ⬝ᵥ G *ᵥ v₀; set β := b ⬝ᵥ G *ᵥ v₀; set ap := a + α • v₀; set bp := b + β • v₀
    have hAnn : 0 ≤ ap ⬝ᵥ G *ᵥ ap := by linarith [orth_part_quad_nonneg hG hv₀ a]
    have hBnn : 0 ≤ bp ⬝ᵥ G *ᵥ bp := by linarith [orth_part_quad_nonneg hG hv₀ b]
    have hprod := mul_le_mul (by linarith : ap ⬝ᵥ G *ᵥ ap ≤ α ^ 2) (by linarith : bp ⬝ᵥ G *ᵥ bp ≤ β ^ 2)
      hBnn (sq_nonneg α)
    have hpos : 0 < -α * β := by nlinarith
    nlinarith

private lemma lightcone_bilin_neg {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ a b : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1) (hb : b ≠ 0)
    (hQa : a ⬝ᵥ G *ᵥ a < 0) (hQb : b ⬝ᵥ G *ᵥ b ≤ 0) (ha0 : a ⬝ᵥ G *ᵥ v₀ < 0) (hb0 : b ⬝ᵥ G *ᵥ v₀ < 0) :
    a ⬝ᵥ G *ᵥ b < 0 := by
  have hne : a ⬝ᵥ G *ᵥ b ≠ 0 := by rw [bilin_symm hG.1]; exact bilin_ne_zero_of_quad_nonpos hG hQa hb hQb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · have hlt := lightcone_neg_of_neg hG hv₀ (neg_ne_zero.mpr hb) hQa.le
      (by rwa [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg]) ha0
      (by rw [Matrix.mulVec_neg, dotProduct_neg]; linarith)
    rw [neg_dotProduct] at hlt; linarith

private lemma reverse_cauchy_schwarz_gt {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ v₁ v₂ : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1)
    (h₁ : IsUpperSheet G v₀ v₁) (h₂ : IsUpperSheet G v₀ v₂) (hne : v₁ ≠ v₂) : 1 < -(v₁ ⬝ᵥ G *ᵥ v₂) := by
  have hv₂_ne : v₂ ≠ 0 := fun h0 => by have := h₂.1; rw [h0, Matrix.mulVec_zero, dotProduct_zero] at this; linarith
  have hlt := lightcone_bilin_neg hG hv₀ hv₂_ne (by linarith [h₁.1]) (by linarith [h₂.1]) h₁.2 h₂.2
  rcases orth_decomp hG.1 h₁.1 v₂ v₂ with ⟨hp_orth, hQp_eq, _, _⟩
  have hp_ne : v₂ + (v₂ ⬝ᵥ G *ᵥ v₁) • v₁ ≠ 0 := fun hp0 => by
    have hQ0 : (v₂ + (v₂ ⬝ᵥ G *ᵥ v₁) • v₁) ⬝ᵥ G *ᵥ (v₂ + (v₂ ⬝ᵥ G *ᵥ v₁) • v₁) = 0 := by
      rw [hp0, Matrix.mulVec_zero, dotProduct_zero]
    have hc_neg : v₂ ⬝ᵥ G *ᵥ v₁ < 0 := by rwa [bilin_symm hG.1]
    have hc_eq : v₂ ⬝ᵥ G *ᵥ v₁ = -1 := by nlinarith [h₂.1]
    apply hne; ext i; have hi := congr_fun hp0 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hc_eq] at hi; linarith
  have hQp := universal_pos_polar hG (by linarith [h₁.1]) _ hp_ne hp_orth
  have hsym := bilin_symm hG.1 v₂ v₁
  nlinarith [h₂.1]

private lemma isotropic_orth_collinear {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ a b : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1) (ha_ne : a ≠ 0)
    (hQa : a ⬝ᵥ G *ᵥ a = 0) (hQb : b ⬝ᵥ G *ᵥ b = 0) (hab : a ⬝ᵥ G *ᵥ b = 0) : ∃ c : ℝ, b = c • a := by
  have hav_ne := bilin_ne_zero_of_quad_nonpos hG (by linarith : v₀ ⬝ᵥ G *ᵥ v₀ < 0) ha_ne hQa.le
  let c := (b ⬝ᵥ G *ᵥ v₀) / (a ⬝ᵥ G *ᵥ v₀)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  have hzv : (b - c • a) ⬝ᵥ G *ᵥ v₀ = 0 := by simp only [c, sub_dotProduct, bilin_smul_l]; field_simp [hav_ne]; ring
  have hQz : (b - c • a) ⬝ᵥ G *ᵥ (b - c • a) = 0 := by
    simp only [quad_sub hG.1, bilin_smul_l, bilin_smul_r, hQa, hQb, bilin_symm hG.1 b a, hab]; ring
  by_contra hne; linarith [universal_pos_polar hG (by linarith : v₀ ⬝ᵥ G *ᵥ v₀ < 0) _ hne hzv]

private lemma coord_sq_le_inv_majorant {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v : Vec n} (hv : v ⬝ᵥ G *ᵥ v = -1) (z : Vec n) (i : Fin n) :
    (z i) ^ 2 ≤ (G⁻¹ i i + 2 * (v i) ^ 2) * (z ⬝ᵥ majorant G v *ᵥ z) := by
  have hinj : Function.Injective G.mulVec := fun x y hxy => sub_eq_zero.mp <| hG.2.1 (x - y) fun w => by
    rw [bilin_symm hG.1, Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero]
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  let e : Vec n := Pi.single i (1 : ℝ); let u : Vec n := G⁻¹ *ᵥ e + (2 * v i) • v
  have hGu : G *ᵥ u = e + (2 * v i) • G *ᵥ v := by
    simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]
  have hGe_v : G⁻¹ *ᵥ e ⬝ᵥ G *ᵥ v = v i := by
    rw [bilin_symm hG.1, Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]; simp [e, dotProduct, Pi.single_apply]
  have huv : u ⬝ᵥ G *ᵥ v = -(v i) := by simp only [u, add_dotProduct, bilin_smul_l, hGe_v, hv]; ring
  have hHu : majorant G v *ᵥ u = e := by
    ext k
    have hvv : ((Matrix.vecMulVec (G *ᵥ v) (G *ᵥ v)) *ᵥ u) k = (G *ᵥ v) k * (u ⬝ᵥ G *ᵥ v) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [majorant, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvv, huv]
    have hGuk := congr_fun hGu k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hGuk; rw [hGuk]; ring
  have hzu : z ⬝ᵥ majorant G v *ᵥ u = z i := by rw [hHu]; simp [e, dotProduct, Pi.single_apply]
  have huHu : u ⬝ᵥ majorant G v *ᵥ u = G⁻¹ i i + 2 * (v i) ^ 2 := by
    rw [hHu, show u ⬝ᵥ e = u i by simp [e, dotProduct, Pi.single_apply]]
    have h2 : (G⁻¹ *ᵥ e) i = G⁻¹ i i := by simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]; ring
  have hdp : 0 < G⁻¹ i i + 2 * (v i) ^ 2 := by
    rw [← huHu]; exact majorant_pos_of_ne_zero hG hv fun h0 => by
      have := congr_fun hHu i; rw [h0, Matrix.mulVec_zero] at this; simp [e] at this
  let s := z i / (G⁻¹ i i + 2 * (v i) ^ 2)
  have hnn := majorant_nonneg hG hv (z - s • u)
  rw [quad_sub (majorant_isSymm hG.1 v), quad_smul, bilin_smul_r, hzu, huHu] at hnn
  have hmul := mul_nonneg hdp.le hnn
  have hid : (G⁻¹ i i + 2 * (v i) ^ 2) * (z ⬝ᵥ majorant G v *ᵥ z - 2 * (s * z i) + s ^ 2 * (G⁻¹ i i + 2 * (v i) ^ 2)) =
      (G⁻¹ i i + 2 * (v i) ^ 2) * (z ⬝ᵥ majorant G v *ᵥ z) - (z i) ^ 2 := by
    dsimp only [s]; field_simp [hdp.ne']; ring
  linarith

/-! ### Section 3: Primitive Integer Vectors and Horosphere Thickness -/

private lemma exists_primitive_neg {G_int : IMat n} (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    {v₀ : Vec n} (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) {y : IVec n}
    (hy_ne : y ≠ 0) (hy_iso : y ⬝ᵥ G_int *ᵥ y = 0) :
    ∃ (y₁ : IVec n) (c : ℤ), c ≠ 0 ∧ y = c • y₁ ∧ Finset.univ.gcd (fun i => (y₁ i).natAbs) = 1 ∧
      y₁ ⬝ᵥ G_int *ᵥ y₁ = 0 ∧ toR y₁ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ < 0 := by
  have hex : ∃ i₀ : Fin n, y i₀ ≠ 0 := by by_contra h; push Not at h; exact hy_ne (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  let g : ℕ := Finset.univ.gcd (fun i => (y i).natAbs)
  have hg_ne : g ≠ 0 := fun hg0 => hi₀ (Int.natAbs_eq_zero.mp ((Finset.gcd_eq_zero_iff.mp hg0) i₀ (Finset.mem_univ i₀)))
  let yp : IVec n := fun i => y i / (g : ℤ)
  have hyp_eq : y = (g : ℤ) • yp := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, yp]
    exact (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun i => (y i).natAbs) (Finset.mem_univ i)))).symm
  have hyp_prim : Finset.univ.gcd (fun i => (yp i).natAbs) = 1 := by
    have hna : ∀ i, (yp i).natAbs = (y i).natAbs / g := fun i => by
      have hi : y i = (g : ℤ) * yp i := congr_fun hyp_eq i
      rw [show (y i).natAbs = g * (yp i).natAbs by rw [hi, Int.natAbs_mul, Int.natAbs_natCast],
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg_ne)]
    rw [Finset.gcd_congr rfl fun i _ => hna i]
    exact Finset.gcd_div_eq_one (Finset.mem_univ i₀) (Int.natAbs_ne_zero.mpr hi₀)
  have hyp_iso : yp ⬝ᵥ G_int *ᵥ yp = 0 := by
    have h1 : ((g : ℤ) • yp) ⬝ᵥ G_int *ᵥ ((g : ℤ) • yp) = 0 := by rwa [← hyp_eq]
    rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp (by linarith : ((g : ℤ) * (g : ℤ)) * (yp ⬝ᵥ G_int *ᵥ yp) = 0)).resolve_left
      (mul_ne_zero (Int.natCast_ne_zero.mpr hg_ne) (Int.natCast_ne_zero.mpr hg_ne))
  have hQyp : toR yp ⬝ᵥ (G_int.map Int.cast) *ᵥ toR yp = 0 := by rw [bilin_int_cast, hyp_iso, Int.cast_zero]
  have hbv_ne := bilin_ne_zero_of_quad_nonpos hG (by linarith : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ < 0)
    (toR_ne_zero (gcd_one_ne_zero hyp_prim)) hQyp.le
  rcases lt_or_gt_of_ne hbv_ne with hlt | hgt
  · exact ⟨yp, (g : ℤ), Int.natCast_ne_zero.mpr hg_ne, hyp_eq, hyp_prim, hyp_iso, hlt⟩
  · refine ⟨-yp, -(g : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hg_ne), by rw [neg_smul_neg]; exact hyp_eq,
      by rw [show (fun i => ((-yp) i).natAbs) = (fun i => (yp i).natAbs) from funext fun i => Int.natAbs_neg (yp i)]; exact hyp_prim,
      by rw [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg]; exact hyp_iso,
      by rw [show toR (-yp) = -toR yp from funext fun i => by simp [toR], neg_dotProduct]; linarith⟩

private lemma int_collinear_of_primitive {y z : IVec n}
    (hy_prim : Finset.univ.gcd (fun i => (y i).natAbs) = 1) (hz_ne : z ≠ 0)
    (hcol : ∃ c : ℝ, toR z = c • toR y) : ∃ m : ℤ, m ≠ 0 ∧ z = m • y := by
  have hex : ∃ i₀ : Fin n, y i₀ ≠ 0 := by by_contra h; push Not at h; exact gcd_one_ne_zero hy_prim (funext h)
  rcases hex with ⟨i₀, hi₀⟩; rcases hcol with ⟨c, hc⟩
  have hcross : ∀ i : Fin n, y i₀ * z i = z i₀ * y i := fun i => by
    have h1 : (z i : ℝ) = c * (y i : ℝ) := by simpa [toR, Pi.smul_apply] using congr_fun hc i
    have h2 : (z i₀ : ℝ) = c * (y i₀ : ℝ) := by simpa [toR, Pi.smul_apply] using congr_fun hc i₀
    have hR : ((y i₀ * z i : ℤ) : ℝ) = ((z i₀ * y i : ℤ) : ℝ) := by push_cast; rw [h1, h2]; ring
    exact_mod_cast hR
  set d := (y i₀).natAbs; set e := (z i₀).natAbs; set k := Nat.gcd d e
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi₀))
  have hd_eq : k * (d / k) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have he_eq : k * (e / k) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hcop : Nat.Coprime (d / k) (e / k) := Nat.coprime_div_gcd_div_gcd hk_pos
  have hd'_dvd : ∀ i : Fin n, (d / k) ∣ (y i).natAbs := fun i => by
    have habs : d * (z i).natAbs = e * (y i).natAbs := by
      simpa only [Int.natAbs_mul, d, e] using congr_arg Int.natAbs (hcross i)
    have hmul : (d / k) * (z i).natAbs = (e / k) * (y i).natAbs := Nat.eq_of_mul_eq_mul_left hk_pos <| by
      calc k * ((d / k) * (z i).natAbs) = k * (d / k) * (z i).natAbs := by ring
        _ = d * (z i).natAbs := by rw [hd_eq]
        _ = e * (y i).natAbs := habs
        _ = k * (e / k) * (y i).natAbs := by rw [he_eq]
        _ = k * ((e / k) * (y i).natAbs) := by ring
    exact hcop.dvd_of_dvd_mul_left ⟨(z i).natAbs, hmul.symm⟩
  have hd'_eq_one : d / k = 1 := Nat.dvd_one.mp (hy_prim ▸ Finset.dvd_gcd fun i _ => hd'_dvd i)
  have hd_dvd_e : d ∣ e := by rw [← hd_eq, hd'_eq_one, mul_one]; exact Nat.gcd_dvd_right d e
  have hy_dvd_z : y i₀ ∣ z i₀ := Int.natAbs_dvd_natAbs.mp hd_dvd_e
  let m : ℤ := z i₀ / y i₀
  have hzm : z i₀ = m * y i₀ := by dsimp only [m]; rw [mul_comm]; exact (Int.mul_ediv_cancel' hy_dvd_z).symm
  have hz_eq : z = m • y := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_left_cancel₀ hi₀ (by have := hcross i; rw [hzm] at this; linarith)
  exact ⟨m, fun hm0 => hz_ne (by rw [hz_eq, hm0, zero_smul]), hz_eq⟩

private lemma primitive_eq_of_isotropic_orth {G_int : IMat n} (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    {v₀ : Vec n} (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) {y₁ y₂ : IVec n}
    (hp₁ : Finset.univ.gcd (fun i => (y₁ i).natAbs) = 1) (hp₂ : Finset.univ.gcd (fun i => (y₂ i).natAbs) = 1)
    (hi₁ : y₁ ⬝ᵥ G_int *ᵥ y₁ = 0) (hi₂ : y₂ ⬝ᵥ G_int *ᵥ y₂ = 0)
    (hn₁ : toR y₁ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ < 0) (hn₂ : toR y₂ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ < 0)
    (horth : y₁ ⬝ᵥ G_int *ᵥ y₂ = 0) : y₁ = y₂ := by
  have hcol := isotropic_orth_collinear hG hv₀ (toR_ne_zero (gcd_one_ne_zero hp₁))
    (by rw [bilin_int_cast, hi₁, Int.cast_zero]) (by rw [bilin_int_cast, hi₂, Int.cast_zero])
    (by rw [bilin_int_cast, horth, Int.cast_zero])
  rcases int_collinear_of_primitive hp₁ (gcd_one_ne_zero hp₂) hcol with ⟨m, _, hy₂_eq⟩
  have hm_pos : (0 : ℤ) < m := by
    exact_mod_cast (show 0 < (m : ℝ) by rw [hy₂_eq, toR_smul, bilin_smul_l] at hn₂; nlinarith)
  have hm_abs : m.natAbs = 1 := Nat.dvd_one.mp <| hp₂ ▸ Finset.dvd_gcd fun i _ => by
    have hi : y₂ i = m * y₁ i := congr_fun hy₂_eq i; rw [hi, Int.natAbs_mul]; exact dvd_mul_right _ _
  have hm_one : m = 1 := by omega
  rw [hy₂_eq, hm_one, one_smul]

private lemma thick_at_horosphere {G_int : IMat n} (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    {v₀ v : Vec n} (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) (hv : v ⬝ᵥ (G_int.map Int.cast) *ᵥ v = -1)
    {y : IVec n} (hy_prim : Finset.univ.gcd (fun i => (y i).natAbs) = 1) (hy_iso : y ⬝ᵥ G_int *ᵥ y = 0)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 2)
    (hlevel : toR y ⬝ᵥ (G_int.map Int.cast) *ᵥ v = -ρ) (hε_le : ε ≤ 2 * ρ ^ 2) :
    ∀ z : IVec n, z ≠ 0 → ε ≤ toR z ⬝ᵥ majorant (G_int.map Int.cast) v *ᵥ toR z := by
  have hHy : toR y ⬝ᵥ majorant (G_int.map Int.cast) v *ᵥ toR y = 2 * ρ ^ 2 := by
    rw [majorant_quad, bilin_int_cast, hy_iso, Int.cast_zero, hlevel]; ring
  have h2ρ_pos : 0 < 2 * ρ ^ 2 := by positivity
  have h2ρ_le : 2 * ρ ^ 2 ≤ 1 / 2 := by nlinarith
  intro z hz_ne
  by_cases hzi : z ⬝ᵥ G_int *ᵥ z = 0
  · by_cases hzy : z ⬝ᵥ G_int *ᵥ y = 0
    · have hcol := isotropic_orth_collinear hG hv₀ (toR_ne_zero (gcd_one_ne_zero hy_prim))
        (by rw [bilin_int_cast, hy_iso, Int.cast_zero]) (by rw [bilin_int_cast, hzi, Int.cast_zero])
        (by rw [bilin_symm hG.1, bilin_int_cast, hzy, Int.cast_zero])
      rcases int_collinear_of_primitive hy_prim hz_ne hcol with ⟨m, hm_ne, hz_eq⟩
      rw [hz_eq, toR_smul, majorant_smul_quad, hHy]; nlinarith [int_sq_ge_one hm_ne]
    · have hBsq : (1 : ℝ) ≤ (toR z ⬝ᵥ (G_int.map Int.cast) *ᵥ toR y) ^ 2 := by
        rw [bilin_int_cast]; exact int_sq_ge_one hzy
      have hcs := bilin_sq_le_majorant hG hv (toR z) (toR y); rw [hHy] at hcs
      have hprod : (2 * ρ ^ 2) * ε ≤ 1 := by nlinarith
      nlinarith
  · exact le_trans (by linarith) (majorant_ge_one_of_nonisotropic hG hv hzi)

/-! ### Section 4: Basepoint and Solution Endpoint in the Thick Part -/

private lemma basepoint_props {G_int : IMat n} (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    {w : IVec n} {M : ℕ} (hM : 1 ≤ M) (hw : w ⬝ᵥ G_int *ᵥ w = -(M : ℤ)) {E_inv : ℕ} (hME : M ≤ E_inv) :
    let v₀ : Vec n := (1 / Real.sqrt (M : ℝ)) • toR w
    IsUpperSheet (G_int.map Int.cast) v₀ v₀ ∧
      ∀ y : IVec n, y ≠ 0 → (1 : ℝ) / (E_inv : ℝ) ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₀ *ᵥ toR y := by
  intro v₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hsqM : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
  have hQv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1 := by
    dsimp only [v₀]; rw [quad_smul, bilin_int_cast, hw, Int.cast_neg, Int.cast_natCast, div_pow, one_pow, hsqM]
    field_simp [hM_pos.ne']
  refine ⟨⟨hQv₀, by linarith⟩, fun y hy_ne => ?_⟩
  let N : ℤ := (M : ℤ) * (y ⬝ᵥ G_int *ᵥ y) + 2 * (y ⬝ᵥ G_int *ᵥ w) ^ 2
  have hMN : (M : ℝ) * (toR y ⬝ᵥ majorant (G_int.map Int.cast) v₀ *ᵥ toR y) = (N : ℝ) := by
    rw [majorant_quad]; dsimp only [v₀, N]
    rw [bilin_smul_r, bilin_int_cast, bilin_int_cast, mul_pow, div_pow, one_pow, hsqM]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow]; field_simp [hM_pos.ne']
  have hN_ge := int_pos_ge_one (by rw [← hMN]; exact mul_pos hM_pos (majorant_pos_of_ne_zero hG hQv₀ (toR_ne_zero hy_ne)))
  have h1M : (1 : ℝ) / (M : ℝ) ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₀ *ᵥ toR y := by rw [div_le_iff₀ hM_pos]; linarith
  exact le_trans (one_div_le_one_div_of_le hM_pos (by exact_mod_cast hME)) h1M

private lemma exists_thick_endpoint {G_int : IMat n} (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    {v₀ : Vec n} (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) {lam : ℤ} (hlam : lam ≠ 0)
    {x : IVec n} (hx : x ⬝ᵥ G_int *ᵥ x = lam) {E_inv : ℕ} (hE_lam : 4 * (lam.natAbs + 1) ≤ E_inv) :
    ∃ v₁ : Vec n, IsUpperSheet (G_int.map Int.cast) v₀ v₁ ∧
      (∀ y : IVec n, y ≠ 0 → (1 : ℝ) / (E_inv : ℝ) ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₁ *ᵥ toR y) ∧
      toR x ⬝ᵥ majorant (G_int.map Int.cast) v₁ *ᵥ toR x = (lam.natAbs : ℝ) := by
  have hL_pos : (0 : ℝ) < (lam.natAbs : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hlam))
  have hε_half : (1 : ℝ) / (E_inv : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ E_inv by omega))
  have hε_invL : (1 : ℝ) / (E_inv : ℝ) ≤ 1 / (lam.natAbs : ℝ) :=
    one_div_le_one_div_of_le hL_pos (by exact_mod_cast (show lam.natAbs ≤ E_inv by omega))
  set G := G_int.map (Int.cast : ℤ → ℝ)
  have hcast : ∀ a b : IVec n, toR a ⬝ᵥ G *ᵥ toR b = ((a ⬝ᵥ G_int *ᵥ b : ℤ) : ℝ) := bilin_int_cast G_int
  rcases lt_or_gt_of_ne hlam with hlam_neg | hlam_pos
  · have hlam_eq : (lam : ℝ) = -(lam.natAbs : ℝ) := by
      have hR : ((lam.natAbs : ℤ) : ℝ) = ((-lam : ℤ) : ℝ) := by rw [Int.ofNat_natAbs_of_nonpos hlam_neg.le]
      rw [Int.cast_natCast, Int.cast_neg] at hR; linarith
    have hsqL : (Real.sqrt (lam.natAbs : ℝ)) ^ 2 = (lam.natAbs : ℝ) := Real.sq_sqrt hL_pos.le
    let vr : Vec n := (1 / Real.sqrt (lam.natAbs : ℝ)) • toR x
    have hQraw : vr ⬝ᵥ G *ᵥ vr = -1 := by
      dsimp only [vr]; rw [quad_smul, hcast, hx, hlam_eq, div_pow, one_pow, hsqL]; field_simp [hL_pos.ne']
    have hvr_ne : vr ≠ 0 := fun h0 => by rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hQraw; linarith
    have hbv_ne := bilin_ne_zero_of_quad_nonpos hG (by linarith : v₀ ⬝ᵥ G *ᵥ v₀ < 0) hvr_ne (by linarith)
    let v₁ : Vec n := if vr ⬝ᵥ G *ᵥ v₀ < 0 then vr else -vr
    have hv₁_s : IsUpperSheet G v₀ v₁ := by
      dsimp only [v₁]; split_ifs with hlt
      · exact ⟨hQraw, hlt⟩
      · refine ⟨by rw [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg, hQraw], ?_⟩
        rw [neg_dotProduct]; rcases lt_or_gt_of_ne hbv_ne with h1 | h2; exact absurd h1 hlt; linarith
    have hv₁_sq : ∀ y : Vec n, (y ⬝ᵥ G *ᵥ v₁) ^ 2 = (y ⬝ᵥ G *ᵥ toR x) ^ 2 / (lam.natAbs : ℝ) := fun y => by
      dsimp only [v₁]; split_ifs <;>
        (dsimp only [vr]; simp only [Matrix.mulVec_neg, dotProduct_neg, neg_sq, bilin_smul_r, mul_pow, div_pow, one_pow, hsqL]; ring)
    refine ⟨v₁, hv₁_s, fun y hy_ne => ?_, by rw [majorant_quad, hv₁_sq, hcast, hx, hlam_eq]; field_simp [hL_pos.ne']; ring⟩
    let N : ℤ := (lam.natAbs : ℤ) * (y ⬝ᵥ G_int *ᵥ y) + 2 * (y ⬝ᵥ G_int *ᵥ x) ^ 2
    have hLN : (lam.natAbs : ℝ) * (toR y ⬝ᵥ majorant G v₁ *ᵥ toR y) = (N : ℝ) := by
      rw [majorant_quad, hv₁_sq, hcast, hcast]; dsimp only [N]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow]; field_simp [hL_pos.ne']
    have hN_ge := int_pos_ge_one (by rw [← hLN]; exact mul_pos hL_pos (majorant_pos_of_ne_zero hG hv₁_s.1 (toR_ne_zero hy_ne)))
    have h1L : (1 : ℝ) / (lam.natAbs : ℝ) ≤ toR y ⬝ᵥ majorant G v₁ *ᵥ toR y := by rw [div_le_iff₀ hL_pos]; linarith
    linarith
  · have hQx : toR x ⬝ᵥ G *ᵥ toR x = (lam.natAbs : ℝ) := by
      rw [hcast, hx, ← Int.cast_natCast, Int.natAbs_of_nonneg hlam_pos.le]
    let u₀ : Vec n := v₀ - ((v₀ ⬝ᵥ G *ᵥ toR x) / (lam.natAbs : ℝ)) • toR x
    have hu₀x : u₀ ⬝ᵥ G *ᵥ toR x = 0 := by
      dsimp only [u₀]; rw [sub_dotProduct, bilin_smul_l, hQx]; field_simp [hL_pos.ne']; ring
    have hQu₀ : u₀ ⬝ᵥ G *ᵥ u₀ = u₀ ⬝ᵥ G *ᵥ v₀ := by
      conv_lhs => rhs; dsimp only [u₀]
      rw [Matrix.mulVec_sub, dotProduct_sub, bilin_smul_r, hu₀x, mul_zero, sub_zero]
    have hQu₀_le : u₀ ⬝ᵥ G *ᵥ u₀ ≤ -1 := by
      rw [hQu₀]; dsimp only [u₀]; rw [sub_dotProduct, bilin_smul_l, hv₀, bilin_symm hG.1 (toR x) v₀]
      have hsq : (v₀ ⬝ᵥ G *ᵥ toR x) / (lam.natAbs : ℝ) * (v₀ ⬝ᵥ G *ᵥ toR x) = (v₀ ⬝ᵥ G *ᵥ toR x) ^ 2 / (lam.natAbs : ℝ) := by ring
      rw [hsq]; linarith [show 0 ≤ (v₀ ⬝ᵥ G *ᵥ toR x) ^ 2 / (lam.natAbs : ℝ) by positivity]
    by_cases hiso : ∃ y : IVec n, y ≠ 0 ∧ y ⬝ᵥ G_int *ᵥ x = 0 ∧ y ⬝ᵥ G_int *ᵥ y = 0
    · rcases hiso with ⟨yr, hyr_ne, hyr_x, hyr_iso⟩
      rcases exists_primitive_neg hG hv₀ hyr_ne hyr_iso with ⟨y₁, c, hc_ne, hy_eq, hy₁_p, hy₁_i, hy₁_n⟩
      have hy₁_x : y₁ ⬝ᵥ G_int *ᵥ x = 0 := by
        have h1 : (c • y₁) ⬝ᵥ G_int *ᵥ x = 0 := by rwa [← hy_eq]
        rw [smul_dotProduct, smul_eq_mul] at h1; exact (mul_eq_zero.mp h1).resolve_left hc_ne
      have hBy₁x : toR y₁ ⬝ᵥ G *ᵥ toR x = 0 := by rw [hcast, hy₁_x, Int.cast_zero]
      have hQy₁ : toR y₁ ⬝ᵥ G *ᵥ toR y₁ = 0 := by rw [hcast, hy₁_i, Int.cast_zero]
      let α : ℝ := -(toR y₁ ⬝ᵥ G *ᵥ v₀); have hα_pos : 0 < α := by dsimp only [α]; linarith
      have hBy₁u₀ : toR y₁ ⬝ᵥ G *ᵥ u₀ = -α := by
        dsimp only [u₀, α]; rw [Matrix.mulVec_sub, dotProduct_sub, bilin_smul_r, hBy₁x, mul_zero, sub_zero]; ring
      let a : ℝ := 1 / (2 * α); let b : ℝ := (u₀ ⬝ᵥ G *ᵥ u₀) / (4 * α ^ 2) + 1
      let v₁ : Vec n := a • u₀ + b • toR y₁
      have hQv₁ : v₁ ⬝ᵥ G *ᵥ v₁ = -1 := by
        dsimp only [v₁]; rw [quad_add hG.1, quad_smul, quad_smul, bilin_smul_l, bilin_smul_r,
          bilin_symm hG.1 u₀ (toR y₁), hBy₁u₀, hQy₁]
        dsimp only [a, b]; field_simp [hα_pos.ne']; ring
      have hBv₁v₀ : v₁ ⬝ᵥ G *ᵥ v₀ < 0 := by
        dsimp only [v₁]; rw [add_dotProduct, bilin_smul_l, bilin_smul_l, ← hQu₀,
          show toR y₁ ⬝ᵥ G *ᵥ v₀ = -α by dsimp only [α]; ring]
        dsimp only [a, b]
        have hEq : 1 / (2 * α) * (u₀ ⬝ᵥ G *ᵥ u₀) + ((u₀ ⬝ᵥ G *ᵥ u₀) / (4 * α ^ 2) + 1) * -α =
            (u₀ ⬝ᵥ G *ᵥ u₀) / (4 * α) - α := by field_simp [hα_pos.ne']; ring
        rw [hEq]; linarith [div_neg_of_neg_of_pos (by linarith : u₀ ⬝ᵥ G *ᵥ u₀ < 0) (by positivity : 0 < 4 * α)]
      have hBy₁v₁ : toR y₁ ⬝ᵥ G *ᵥ v₁ = -(1 / 2 : ℝ) := by
        dsimp only [v₁]; rw [Matrix.mulVec_add, dotProduct_add, bilin_smul_r, bilin_smul_r, hBy₁u₀, hQy₁]
        dsimp only [a]; field_simp [hα_pos.ne']; ring
      have hBxv₁ : toR x ⬝ᵥ G *ᵥ v₁ = 0 := by
        dsimp only [v₁]; rw [Matrix.mulVec_add, dotProduct_add, bilin_smul_r, bilin_smul_r,
          bilin_symm hG.1 (toR x) u₀, hu₀x, bilin_symm hG.1 (toR x) (toR y₁), hBy₁x]; ring
      exact ⟨v₁, ⟨hQv₁, hBv₁v₀⟩,
        thick_at_horosphere hG hv₀ hQv₁ hy₁_p hy₁_i (by norm_num) le_rfl hBy₁v₁ (by linarith),
        by rw [majorant_quad, hQx, hBxv₁]; ring⟩
    · push Not at hiso
      have hneg_pos : 0 < -(u₀ ⬝ᵥ G *ᵥ u₀) := by linarith
      have hQu₀_ne : u₀ ⬝ᵥ G *ᵥ u₀ ≠ 0 := by linarith
      let v₁ : Vec n := (1 / Real.sqrt (-(u₀ ⬝ᵥ G *ᵥ u₀))) • u₀
      have hQv₁ : v₁ ⬝ᵥ G *ᵥ v₁ = -1 := by
        dsimp only [v₁]; rw [quad_smul, div_pow, one_pow, Real.sq_sqrt hneg_pos.le]; field_simp [hQu₀_ne]
      have hBv₁v₀ : v₁ ⬝ᵥ G *ᵥ v₀ < 0 := by
        dsimp only [v₁]; rw [bilin_smul_l, ← hQu₀]
        exact mul_neg_of_pos_of_neg (one_div_pos.mpr (Real.sqrt_pos.mpr hneg_pos)) (by linarith)
      have hBxv₁ : toR x ⬝ᵥ G *ᵥ v₁ = 0 := by
        dsimp only [v₁]; rw [bilin_smul_r, bilin_symm hG.1 (toR x) u₀, hu₀x, mul_zero]
      refine ⟨v₁, ⟨hQv₁, hBv₁v₀⟩, fun y hy_ne => ?_, by rw [majorant_quad, hQx, hBxv₁]; ring⟩
      by_cases hy_iso : y ⬝ᵥ G_int *ᵥ y = 0
      · have hm_ne : y ⬝ᵥ G_int *ᵥ x ≠ 0 := fun hm0 => hiso y hy_ne hm0 hy_iso
        let m : ℤ := y ⬝ᵥ G_int *ᵥ x; let yp : Vec n := toR y - ((m : ℝ) / (lam.natAbs : ℝ)) • toR x
        have hByp : yp ⬝ᵥ G *ᵥ v₁ = toR y ⬝ᵥ G *ᵥ v₁ := by
          dsimp only [yp]; rw [sub_dotProduct, bilin_smul_l, hBxv₁, mul_zero, sub_zero]
        have hQyp : yp ⬝ᵥ G *ᵥ yp = -((m : ℝ)) ^ 2 / (lam.natAbs : ℝ) := by
          dsimp only [yp]; rw [quad_sub hG.1, quad_smul, bilin_smul_r, hcast, hy_iso, Int.cast_zero, hcast, hQx]
          change 0 - 2 * ((m : ℝ) / (lam.natAbs : ℝ) * (m : ℝ)) + ((m : ℝ) / (lam.natAbs : ℝ)) ^ 2 * (lam.natAbs : ℝ) = _
          field_simp [hL_pos.ne']; ring
        have horth := orth_part_quad_nonneg hG hQv₁ yp; rw [hByp, hQyp, neg_div] at horth
        rw [majorant_quad, hcast, hy_iso, Int.cast_zero]
        have h1L : (1 : ℝ) / (lam.natAbs : ℝ) ≤ ((m : ℝ)) ^ 2 / (lam.natAbs : ℝ) :=
          div_le_div_of_nonneg_right (int_sq_ge_one hm_ne) hL_pos.le
        linarith [one_div_pos.mpr hL_pos]
      · exact le_trans (by linarith) (majorant_ge_one_of_nonisotropic hG hQv₁ hy_iso)

/-! ### Section 5: Horosphere Detour Path and Finite Piecewise Gluing -/

private lemma continuousOn_patch_Icc {α : Type*} [TopologicalSpace α]
    {f g : ℝ → α} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc a b))
    (hga : g a = f a) (hgb : g b = f b) :
    ContinuousOn (fun t => if t ∈ Set.Icc a b then g t else f t) (Set.Icc 0 1) := by
  let h : ℝ → α := fun t => if t ∈ Set.Icc a b then g t else f t
  have h0a : ContinuousOn h (Set.Icc 0 a) :=
    (hf.mono (Set.Icc_subset_Icc_right (le_trans hab hb))).congr fun t ht => by
      dsimp only [h]
      split_ifs with hm
      · rw [le_antisymm ht.2 hm.1, hga]
      · rfl
  have hab_c : ContinuousOn h (Set.Icc a b) := hg.congr fun t ht => if_pos ht
  have hb1 : ContinuousOn h (Set.Icc b 1) :=
    (hf.mono (Set.Icc_subset_Icc_left (le_trans ha hab))).congr fun t ht => by
      dsimp only [h]
      split_ifs with hm
      · rw [le_antisymm hm.2 ht.1, hgb]
      · rfl
  have h0b : ContinuousOn h (Set.Icc 0 b) := by
    rw [← Set.Icc_union_Icc_eq_Icc ha hab]; exact h0a.union_of_isClosed hab_c isClosed_Icc isClosed_Icc
  rw [← Set.Icc_union_Icc_eq_Icc (le_trans ha hab) hb]
  exact h0b.union_of_isClosed hb1 isClosed_Icc isClosed_Icc

private def segU (v₀ v₁ : Vec n) (t : ℝ) : Vec n := (1 - t) • v₀ + t • v₁
private def segQ (G : Mat n) (v₀ v₁ : Vec n) (t : ℝ) : ℝ := -(segU v₀ v₁ t ⬝ᵥ G *ᵥ segU v₀ v₁ t)
private noncomputable def segV (G : Mat n) (v₀ v₁ : Vec n) (t : ℝ) : Vec n :=
  (1 / Real.sqrt (segQ G v₀ v₁ t)) • segU v₀ v₁ t
private def quadA (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) : ℝ :=
  (toR y ⬝ᵥ G *ᵥ (v₁ - v₀)) ^ 2 + r ^ 2 * ((v₁ - v₀) ⬝ᵥ G *ᵥ (v₁ - v₀))
private def quadB (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) : ℝ :=
  2 * (toR y ⬝ᵥ G *ᵥ v₀) * (toR y ⬝ᵥ G *ᵥ (v₁ - v₀)) + 2 * r ^ 2 * (v₀ ⬝ᵥ G *ᵥ (v₁ - v₀))
private def quadC (G : Mat n) (v₀ : Vec n) (r : ℝ) (y : IVec n) : ℝ :=
  (toR y ⬝ᵥ G *ᵥ v₀) ^ 2 + r ^ 2 * (v₀ ⬝ᵥ G *ᵥ v₀)
private def quadPoly (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) (t : ℝ) : ℝ :=
  (toR y ⬝ᵥ G *ᵥ segU v₀ v₁ t) ^ 2 - r ^ 2 * segQ G v₀ v₁ t
private def quadDisc (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) : ℝ :=
  (quadB G v₀ v₁ r y) ^ 2 - 4 * quadA G v₀ v₁ r y * quadC G v₀ r y
private noncomputable def rootA (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) : ℝ :=
  (-quadB G v₀ v₁ r y - Real.sqrt (quadDisc G v₀ v₁ r y)) / (2 * quadA G v₀ v₁ r y)
private noncomputable def rootB (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) : ℝ :=
  (-quadB G v₀ v₁ r y + Real.sqrt (quadDisc G v₀ v₁ r y)) / (2 * quadA G v₀ v₁ r y)
private noncomputable def horoArc (G : Mat n) (va vb : Vec n) (r : ℝ) (y : IVec n) (s : ℝ) : Vec n :=
  let m := (1 - s) • va + s • vb
  m + ((m ⬝ᵥ G *ᵥ m + 1) / (2 * r)) • toR y
private noncomputable def horoDetour (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) (t : ℝ) : Vec n :=
  horoArc G (segV G v₀ v₁ (rootA G v₀ v₁ r y)) (segV G v₀ v₁ (rootB G v₀ v₁ r y)) r y
    ((t - rootA G v₀ v₁ r y) / (rootB G v₀ v₁ r y - rootA G v₀ v₁ r y))
private noncomputable def patchPath (G : Mat n) (v₀ v₁ : Vec n) (r : ℝ) : List (IVec n) → ℝ → Vec n
  | [] => segV G v₀ v₁
  | y :: ys =>
    let prev := patchPath G v₀ v₁ r ys
    fun t => if t ∈ Set.Icc (rootA G v₀ v₁ r y) (rootB G v₀ v₁ r y) then horoDetour G v₀ v₁ r y t else prev t
private def badPred (G_int : IMat n) (v₀ v₁ : Vec n) (r : ℝ) (y : IVec n) : Prop :=
  Finset.univ.gcd (fun i => (y i).natAbs) = 1 ∧ y ⬝ᵥ G_int *ᵥ y = 0 ∧
  toR y ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ < 0 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, quadPoly (G_int.map Int.cast) v₀ v₁ r y t < 0

private lemma continuous_quad (G : Mat n) {f : ℝ → Vec n} (hf : Continuous f) :
    Continuous (fun t => f t ⬝ᵥ G *ᵥ f t) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ((continuous_apply i).comp hf) ?_
  exact continuous_finsetSum _ fun j _ => Continuous.mul continuous_const ((continuous_apply j).comp hf)

private lemma segQ_ge_one {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ v₁ : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1) (hv₁ : IsUpperSheet G v₀ v₁) (hne : v₀ ≠ v₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 ≤ segQ G v₀ v₁ t := by
  have hrcs := reverse_cauchy_schwarz_gt hG hv₀ ⟨hv₀, by linarith⟩ hv₁ hne
  unfold segQ segU
  rw [quad_add hG.1, quad_smul, quad_smul, bilin_smul_l, bilin_smul_r, hv₀, hv₁.1]
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

private lemma segV_sheet {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ v₁ : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1) (hv₁ : IsUpperSheet G v₀ v₁) (hne : v₀ ≠ v₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsUpperSheet G v₀ (segV G v₀ v₁ t) := by
  have hq_pos : 0 < segQ G v₀ v₁ t := by linarith [segQ_ge_one hG hv₀ hv₁ hne ht]
  refine ⟨?_, ?_⟩
  · unfold segV; rw [quad_smul, div_pow, one_pow, Real.sq_sqrt hq_pos.le]
    have hQu : segU v₀ v₁ t ⬝ᵥ G *ᵥ segU v₀ v₁ t = -segQ G v₀ v₁ t := by unfold segQ; ring
    rw [hQu]; field_simp [hq_pos.ne']
  · unfold segV segU; rw [bilin_smul_l, add_dotProduct, bilin_smul_l, bilin_smul_l, hv₀]
    refine mul_neg_of_pos_of_neg (one_div_pos.mpr (Real.sqrt_pos.mpr hq_pos)) ?_
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · nlinarith [sub_nonneg.mpr ht.2, lt_of_le_of_ne ht.1 (Ne.symm ht0), hv₁.2]

private lemma segV_cont {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ v₁ : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1) (hv₁ : IsUpperSheet G v₀ v₁) (hne : v₀ ≠ v₁) :
    ContinuousOn (segV G v₀ v₁) (Set.Icc (0 : ℝ) 1) := by
  have hu : Continuous (segU v₀ v₁) := by unfold segU; fun_prop
  have hq : Continuous (segQ G v₀ v₁) := Continuous.neg (continuous_quad G hu)
  have hsc : ContinuousOn (fun t => 1 / Real.sqrt (segQ G v₀ v₁ t)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div hq.continuousOn.sqrt fun t ht =>
      (Real.sqrt_pos.mpr (by linarith [segQ_ge_one hG hv₀ hv₁ hne ht])).ne'
  exact ContinuousOn.smul (f := fun t => 1 / Real.sqrt (segQ G v₀ v₁ t)) (g := segU v₀ v₁) hsc hu.continuousOn

private lemma segV_coord_bound {G : Mat n} (hG : IsHyperbolicMatrix G)
    {v₀ v₁ : Vec n} (hv₀ : v₀ ⬝ᵥ G *ᵥ v₀ = -1) (hv₁ : IsUpperSheet G v₀ v₁) (hne : v₀ ≠ v₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) : |segV G v₀ v₁ t i| ≤ |v₀ i| + |v₁ i| := by
  have hq_ge := segQ_ge_one hG hv₀ hv₁ hne ht
  have hsqrt_ge : 1 ≤ Real.sqrt (segQ G v₀ v₁ t) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ segQ G v₀ v₁ t), Real.sqrt_nonneg (segQ G v₀ v₁ t)]
  have hsqrt_pos : 0 < Real.sqrt (segQ G v₀ v₁ t) := by linarith
  simp only [segV, segU, Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, one_div, abs_inv, abs_of_pos hsqrt_pos]
  have htri : |(1 - t) * v₀ i + t * v₁ i| ≤ |v₀ i| + |v₁ i| :=
    calc |(1 - t) * v₀ i + t * v₁ i| ≤ |(1 - t) * v₀ i| + |t * v₁ i| := abs_add_le _ _
      _ = (1 - t) * |v₀ i| + t * |v₁ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ |v₀ i| + |v₁ i| := by nlinarith [ht.1, ht.2, abs_nonneg (v₀ i), abs_nonneg (v₁ i)]
  have hinv_le : (Real.sqrt (segQ G v₀ v₁ t))⁻¹ ≤ 1 := (inv_le_one₀ hsqrt_pos).mpr hsqrt_ge
  nlinarith [abs_nonneg ((1 - t) * v₀ i + t * v₁ i)]

private lemma maj_segV_iso {G_int : IMat n} (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    {v₀ v₁ : Vec n} (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) (hv₁ : IsUpperSheet (G_int.map Int.cast) v₀ v₁)
    (hne : v₀ ≠ v₁) {r ε : ℝ} (hr_sq : r ^ 2 = ε / 2) {y : IVec n} (hy_iso : y ⬝ᵥ G_int *ᵥ y = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    toR y ⬝ᵥ majorant (G_int.map Int.cast) (segV (G_int.map Int.cast) v₀ v₁ t) *ᵥ toR y - ε =
      2 * quadPoly (G_int.map Int.cast) v₀ v₁ r y t / segQ (G_int.map Int.cast) v₀ v₁ t := by
  have hq_pos : 0 < segQ (G_int.map Int.cast) v₀ v₁ t := by linarith [segQ_ge_one hG hv₀ hv₁ hne ht]
  rw [majorant_quad, bilin_int_cast, hy_iso, Int.cast_zero]
  unfold segV quadPoly; rw [bilin_smul_r, mul_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  rw [show ε = 2 * r ^ 2 by linarith]; field_simp [hq_pos.ne']; ring

private lemma horoArc_props {G_int : IMat n} (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    {v₀ va vb : Vec n} (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1)
    (hva : va ⬝ᵥ (G_int.map Int.cast) *ᵥ va = -1) (hvb : vb ⬝ᵥ (G_int.map Int.cast) *ᵥ vb = -1)
    {r ε : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2) (hε_le : ε ≤ 2 * r ^ 2)
    {y : IVec n} (hy_prim : Finset.univ.gcd (fun i => (y i).natAbs) = 1)
    (hy_iso : y ⬝ᵥ G_int *ᵥ y = 0) (hy_neg : toR y ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ < 0)
    (ha_lvl : toR y ⬝ᵥ (G_int.map Int.cast) *ᵥ va = -r) (hb_lvl : toR y ⬝ᵥ (G_int.map Int.cast) *ᵥ vb = -r) :
    Continuous (horoArc (G_int.map Int.cast) va vb r y) ∧
    horoArc (G_int.map Int.cast) va vb r y 0 = va ∧ horoArc (G_int.map Int.cast) va vb r y 1 = vb ∧
    (∀ s, IsUpperSheet (G_int.map Int.cast) v₀ (horoArc (G_int.map Int.cast) va vb r y s)) ∧
    (∀ s, ∀ z : IVec n, z ≠ 0 → ε ≤ toR z ⬝ᵥ majorant (G_int.map Int.cast) (horoArc (G_int.map Int.cast) va vb r y s) *ᵥ toR z) := by
  set G := G_int.map (Int.cast : ℤ → ℝ)
  have hQy : toR y ⬝ᵥ G *ᵥ toR y = 0 := by rw [bilin_int_cast, hy_iso, Int.cast_zero]
  have hcont : Continuous (horoArc G va vb r y) := by
    unfold horoArc; have hm : Continuous (fun s : ℝ => (1 - s) • va + s • vb) := by fun_prop
    exact hm.add (Continuous.smul (((continuous_quad G hm).add continuous_const).div_const (2 * r)) continuous_const)
  have h0 : horoArc G va vb r y 0 = va := by unfold horoArc; simp only [sub_zero, one_smul, zero_smul, add_zero, hva]; norm_num
  have h1 : horoArc G va vb r y 1 = vb := by unfold horoArc; simp only [sub_self, zero_smul, one_smul, zero_add, hvb]; norm_num
  have hpt : ∀ s : ℝ, IsUpperSheet G v₀ (horoArc G va vb r y s) ∧ toR y ⬝ᵥ G *ᵥ horoArc G va vb r y s = -r := fun s => by
    unfold horoArc; set m := (1 - s) • va + s • vb; set c := (m ⬝ᵥ G *ᵥ m + 1) / (2 * r)
    have hBym : toR y ⬝ᵥ G *ᵥ m = -r := by
      dsimp only [m]; rw [Matrix.mulVec_add, dotProduct_add, bilin_smul_r, bilin_smul_r, ha_lvl, hb_lvl]; ring
    have hByw : toR y ⬝ᵥ G *ᵥ (m + c • toR y) = -r := by
      rw [Matrix.mulVec_add, dotProduct_add, bilin_smul_r, hBym, hQy, mul_zero, add_zero]
    have hQw : (m + c • toR y) ⬝ᵥ G *ᵥ (m + c • toR y) = -1 := by
      rw [quad_add hG.1, quad_smul, bilin_smul_r, bilin_symm hG.1 m (toR y), hBym, hQy]
      dsimp only [c]; field_simp [hr_pos.ne']; ring
    have hw_ne : m + c • toR y ≠ 0 := fun h => by rw [h, Matrix.mulVec_zero, dotProduct_zero] at hQw; linarith
    exact ⟨⟨hQw, lightcone_neg_of_neg hG hv₀ hw_ne hQy.le (by linarith) hy_neg (by linarith)⟩, hByw⟩
  exact ⟨hcont, h0, h1, fun s => (hpt s).1, fun s =>
    thick_at_horosphere hG hv₀ (hpt s).1.1 hy_prim hy_iso hr_pos hr_le (hpt s).2 hε_le⟩

section Detour

variable {G_int : IMat n} {v₀ v₁ : Vec n} {r ε : ℝ}

private lemma badPred_mem_box (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) (hv₁ : IsUpperSheet (G_int.map Int.cast) v₀ v₁)
    (hne : v₀ ≠ v₁) (hr_sq : r ^ 2 = ε / 2) (hε_le : ε ≤ 1 / 4) :
    let K : ℕ := ∑ i : Fin n, Nat.ceil (|(G_int.map (Int.cast : ℤ → ℝ))⁻¹ i i| + 2 * (|v₀ i| + |v₁ i|) ^ 2) + 1
    ∀ y, badPred G_int v₀ v₁ r y → y ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
  intro K y ⟨_, hy_iso, _, t, ht, hlt⟩
  set G := G_int.map (Int.cast : ℤ → ℝ)
  have hq_pos : 0 < segQ G v₀ v₁ t := by linarith [segQ_ge_one hG hv₀ hv₁ hne ht]
  have hHlt1 : toR y ⬝ᵥ majorant G (segV G v₀ v₁ t) *ᵥ toR y < 1 := by
    have hd := maj_segV_iso hG hv₀ hv₁ hne hr_sq hy_iso ht
    linarith [div_neg_of_neg_of_pos (by linarith : 2 * quadPoly G v₀ v₁ r y t < 0) hq_pos]
  have hHnn := majorant_nonneg hG (segV_sheet hG hv₀ hv₁ hne ht).1 (toR y)
  rw [Fintype.mem_piFinset]; intro i
  set Mi := |G⁻¹ i i| + 2 * (|v₀ i| + |v₁ i|) ^ 2
  have hci := coord_sq_le_inv_majorant hG (segV_sheet hG hv₀ hv₁ hne ht).1 (toR y) i
  have hv_le := segV_coord_bound hG hv₀ hv₁ hne ht i
  have hdiag_le : G⁻¹ i i + 2 * (segV G v₀ v₁ t i) ^ 2 ≤ Mi := by
    have hsq : (segV G v₀ v₁ t i) ^ 2 ≤ (|v₀ i| + |v₁ i|) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (segV G v₀ v₁ t i), abs_nonneg (v₀ i), abs_nonneg (v₁ i)]) hv_le
    linarith [le_abs_self (G⁻¹ i i)]
  have hsq_le : ((y i : ℝ)) ^ 2 ≤ Mi := by
    have hnn : 0 ≤ Mi := by positivity
    simpa [toR] using (show (toR y i) ^ 2 ≤ Mi by nlinarith)
  have hceil_le : Mi ≤ (K : ℝ) := by
    have h2 : Nat.ceil Mi ≤ K := by
      dsimp only [K, Mi, G]
      have := Finset.single_le_sum (f := fun j : Fin n => Nat.ceil (|(G_int.map (Int.cast : ℤ → ℝ))⁻¹ j j| + 2 * (|v₀ j| + |v₁ j|) ^ 2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact le_trans (Nat.le_ceil Mi) (by exact_mod_cast h2)
  have hnat_le : (y i).natAbs ≤ K := by
    have h1 : ((y i).natAbs : ℝ) ^ 2 = ((y i : ℝ)) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
    have h2 : ((y i).natAbs : ℝ) ≤ ((y i).natAbs : ℝ) ^ 2 := by
      have hR : ((y i).natAbs : ℝ) ≤ (((y i).natAbs * (y i).natAbs : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_self (y i).natAbs
      rw [Nat.cast_mul] at hR; linarith
    exact_mod_cast (show ((y i).natAbs : ℝ) ≤ (K : ℝ) by linarith)
  rw [Finset.mem_Icc]; omega

private lemma badPred_quad_props (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) (hv₁ : IsUpperSheet (G_int.map Int.cast) v₀ v₁)
    (hne : v₀ ≠ v₁) (hr_pos : 0 < r) (hr_sq : r ^ 2 = ε / 2)
    (hthick₀ : ∀ y : IVec n, y ≠ 0 → ε ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₀ *ᵥ toR y)
    (hthick₁ : ∀ y : IVec n, y ≠ 0 → ε ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₁ *ᵥ toR y)
    {y : IVec n} (hby : badPred G_int v₀ v₁ r y) :
    let G := G_int.map (Int.cast : ℤ → ℝ)
    0 ≤ rootA G v₀ v₁ r y ∧ rootA G v₀ v₁ r y < rootB G v₀ v₁ r y ∧ rootB G v₀ v₁ r y ≤ 1 ∧
    (∀ t, quadPoly G v₀ v₁ r y t < 0 ↔ rootA G v₀ v₁ r y < t ∧ t < rootB G v₀ v₁ r y) ∧
    (∀ t, quadPoly G v₀ v₁ r y t ≤ 0 ↔ rootA G v₀ v₁ r y ≤ t ∧ t ≤ rootB G v₀ v₁ r y) ∧
    toR y ⬝ᵥ G *ᵥ segV G v₀ v₁ (rootA G v₀ v₁ r y) = -r ∧
    toR y ⬝ᵥ G *ᵥ segV G v₀ v₁ (rootB G v₀ v₁ r y) = -r := by
  intro G
  rcases hby with ⟨hy_prim, hy_iso, hy_neg, tstar, htstar, hlt_star⟩
  have hy_ne := gcd_one_ne_zero hy_prim
  have hQd_pos : 0 < (v₁ - v₀) ⬝ᵥ G *ᵥ (v₁ - v₀) := by
    have hrcs := reverse_cauchy_schwarz_gt hG hv₀ ⟨hv₀, by linarith⟩ hv₁ hne
    rw [quad_sub hG.1, hv₁.1, hv₀, bilin_symm hG.1 v₁ v₀]; linarith
  have hA_pos : 0 < quadA G v₀ v₁ r y := by
    unfold quadA; nlinarith [sq_nonneg (toR y ⬝ᵥ G *ᵥ (v₁ - v₀)), mul_pos (sq_pos_of_pos hr_pos) hQd_pos]
  have hpoly_eq : ∀ t, quadPoly G v₀ v₁ r y t =
      quadA G v₀ v₁ r y * t ^ 2 + quadB G v₀ v₁ r y * t + quadC G v₀ r y := fun t => by
    have hu : segU v₀ v₁ t = v₀ + t • (v₁ - v₀) := funext fun i => by
      simp only [segU, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    unfold quadPoly segQ quadA quadB quadC
    rw [hu, quad_add hG.1, Matrix.mulVec_add, dotProduct_add, quad_smul, bilin_smul_r, bilin_smul_r]; ring
  have hD_pos : 0 < quadDisc G v₀ v₁ r y := by
    have := hpoly_eq tstar; unfold quadDisc
    nlinarith [sq_nonneg (2 * quadA G v₀ v₁ r y * tstar + quadB G v₀ v₁ r y)]
  have hfactor : ∀ t, quadPoly G v₀ v₁ r y t =
      quadA G v₀ v₁ r y * (t - rootA G v₀ v₁ r y) * (t - rootB G v₀ v₁ r y) := fun t => by
    rw [hpoly_eq]; unfold rootA rootB
    have hcalc : quadA G v₀ v₁ r y *
        (t - (-quadB G v₀ v₁ r y - Real.sqrt (quadDisc G v₀ v₁ r y)) / (2 * quadA G v₀ v₁ r y)) *
        (t - (-quadB G v₀ v₁ r y + Real.sqrt (quadDisc G v₀ v₁ r y)) / (2 * quadA G v₀ v₁ r y)) =
        quadA G v₀ v₁ r y * t ^ 2 + quadB G v₀ v₁ r y * t +
          ((quadB G v₀ v₁ r y) ^ 2 - (Real.sqrt (quadDisc G v₀ v₁ r y)) ^ 2) / (4 * quadA G v₀ v₁ r y) := by
      field_simp [hA_pos.ne']; ring
    rw [hcalc, Real.sq_sqrt hD_pos.le]; unfold quadDisc; field_simp [hA_pos.ne']; ring
  have hab : rootA G v₀ v₁ r y < rootB G v₀ v₁ r y := by
    unfold rootA rootB; exact div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hD_pos]) (by linarith)
  have hiff_lt : ∀ t, quadPoly G v₀ v₁ r y t < 0 ↔ rootA G v₀ v₁ r y < t ∧ t < rootB G v₀ v₁ r y := fun t => by
    rw [hfactor t, mul_assoc, mul_neg_iff, mul_neg_iff]
    constructor <;> intro h
    · rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h0, _⟩ <;> [exact ⟨by linarith, by linarith⟩; linarith; linarith]
    · exact Or.inl ⟨hA_pos, Or.inl ⟨by linarith, by linarith⟩⟩
  have hiff_le : ∀ t, quadPoly G v₀ v₁ r y t ≤ 0 ↔ rootA G v₀ v₁ r y ≤ t ∧ t ≤ rootB G v₀ v₁ r y := fun t => by
    rw [hfactor t, mul_assoc, mul_nonpos_iff, mul_nonpos_iff]
    constructor <;> intro h
    · rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h0, _⟩ <;> [exact ⟨by linarith, by linarith⟩; linarith; linarith]
    · exact Or.inl ⟨hA_pos.le, Or.inl ⟨by linarith, by linarith⟩⟩
  have hsegV_0 : segV G v₀ v₁ 0 = v₀ := by unfold segV segQ segU; simp [G, hv₀]
  have hsegV_1 : segV G v₀ v₁ 1 = v₁ := by unfold segV segQ segU; simp [G, hv₁.1]
  have h0_nn : 0 ≤ quadPoly G v₀ v₁ r y 0 := by
    have hd := maj_segV_iso hG hv₀ hv₁ hne hr_sq hy_iso ⟨le_rfl, zero_le_one⟩
    change toR y ⬝ᵥ majorant G (segV G v₀ v₁ 0) *ᵥ toR y - ε = 2 * quadPoly G v₀ v₁ r y 0 / segQ G v₀ v₁ 0 at hd
    rw [hsegV_0] at hd
    have hq0 : 0 < segQ G v₀ v₁ 0 := by linarith [segQ_ge_one hG hv₀ hv₁ hne ⟨le_rfl, zero_le_one⟩]
    exact (div_nonneg_iff.mp (by linarith [hthick₀ y hy_ne] : 0 ≤ 2 * quadPoly G v₀ v₁ r y 0 / segQ G v₀ v₁ 0)).elim
      (fun h => by linarith) (fun h => by linarith)
  have h1_nn : 0 ≤ quadPoly G v₀ v₁ r y 1 := by
    have hd := maj_segV_iso hG hv₀ hv₁ hne hr_sq hy_iso ⟨zero_le_one, le_rfl⟩
    change toR y ⬝ᵥ majorant G (segV G v₀ v₁ 1) *ᵥ toR y - ε = 2 * quadPoly G v₀ v₁ r y 1 / segQ G v₀ v₁ 1 at hd
    rw [hsegV_1] at hd
    have hq1 : 0 < segQ G v₀ v₁ 1 := by linarith [segQ_ge_one hG hv₀ hv₁ hne ⟨zero_le_one, le_rfl⟩]
    exact (div_nonneg_iff.mp (by linarith [hthick₁ y hy_ne] : 0 ≤ 2 * quadPoly G v₀ v₁ r y 1 / segQ G v₀ v₁ 1)).elim
      (fun h => by linarith) (fun h => by linarith)
  have htstar_in := (hiff_lt tstar).mp hlt_star
  have h0_le_a : 0 ≤ rootA G v₀ v₁ r y := by
    by_contra hlt; push Not at hlt; linarith [(hiff_lt 0).mpr ⟨hlt, by linarith [htstar.1]⟩]
  have hb_le_1 : rootB G v₀ v₁ r y ≤ 1 := by
    by_contra hgt; push Not at hgt; linarith [(hiff_lt 1).mpr ⟨by linarith [htstar.2], hgt⟩]
  have hy_neg_v₁ : toR y ⬝ᵥ G *ᵥ v₁ < 0 := by
    rw [bilin_symm hG.1]
    exact lightcone_bilin_neg hG hv₀ (toR_ne_zero hy_ne) (by linarith [hv₁.1])
      (by rw [bilin_int_cast, hy_iso, Int.cast_zero]) hv₁.2 hy_neg
  have hlevel : ∀ t ∈ Set.Icc (0 : ℝ) 1, quadPoly G v₀ v₁ r y t = 0 → toR y ⬝ᵥ G *ᵥ segV G v₀ v₁ t = -r := by
    intro t ht hz
    have hq_pos : 0 < segQ G v₀ v₁ t := by linarith [segQ_ge_one hG hv₀ hv₁ hne ht]
    have hneg_u : toR y ⬝ᵥ G *ᵥ segU v₀ v₁ t < 0 := by
      unfold segU; rw [Matrix.mulVec_add, dotProduct_add, bilin_smul_r, bilin_smul_r]
      by_cases ht0 : t = 0; · subst ht0; linarith
      · nlinarith [sub_nonneg.mpr ht.2, lt_of_le_of_ne ht.1 (Ne.symm ht0), hy_neg, hy_neg_v₁]
    have hneg_v : toR y ⬝ᵥ G *ᵥ segV G v₀ v₁ t < 0 := by
      unfold segV; rw [bilin_smul_r]; exact mul_neg_of_pos_of_neg (one_div_pos.mpr (Real.sqrt_pos.mpr hq_pos)) hneg_u
    have hsq_eq : (toR y ⬝ᵥ G *ᵥ segV G v₀ v₁ t) ^ 2 = r ^ 2 := by
      unfold segV; rw [bilin_smul_r, mul_pow, div_pow, one_pow, Real.sq_sqrt hq_pos.le]
      unfold quadPoly at hz
      rw [show (toR y ⬝ᵥ G *ᵥ segU v₀ v₁ t) ^ 2 = r ^ 2 * segQ G v₀ v₁ t by linarith]; field_simp [hq_pos.ne']
    nlinarith
  exact ⟨h0_le_a, hab, hb_le_1, hiff_lt, hiff_le,
    hlevel _ ⟨h0_le_a, by linarith⟩ (by rw [hfactor]; ring),
    hlevel _ ⟨by linarith, hb_le_1⟩ (by rw [hfactor]; ring)⟩

private lemma badPred_disjoint (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) (hv₁ : IsUpperSheet (G_int.map Int.cast) v₀ v₁)
    (hne : v₀ ≠ v₁) (hr_pos : 0 < r) (hr_sq : r ^ 2 = ε / 2) (hε_le : ε ≤ 1 / 4)
    (hthick₀ : ∀ y : IVec n, y ≠ 0 → ε ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₀ *ᵥ toR y)
    (hthick₁ : ∀ y : IVec n, y ≠ 0 → ε ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₁ *ᵥ toR y)
    {y₁ y₂ : IVec n} (hb₁ : badPred G_int v₀ v₁ r y₁) (hb₂ : badPred G_int v₀ v₁ r y₂) (hney : y₁ ≠ y₂) :
    Disjoint (Set.Icc (rootA (G_int.map Int.cast) v₀ v₁ r y₁) (rootB (G_int.map Int.cast) v₀ v₁ r y₁))
      (Set.Icc (rootA (G_int.map Int.cast) v₀ v₁ r y₂) (rootB (G_int.map Int.cast) v₀ v₁ r y₂)) := by
  set G := G_int.map (Int.cast : ℤ → ℝ)
  rw [Set.disjoint_left]; intro t ht₁ ht₂
  rcases badPred_quad_props hG hv₀ hv₁ hne hr_pos hr_sq hthick₀ hthick₁ hb₁ with ⟨h0a₁, _, hb1₁, _, hle₁, _, _⟩
  rcases badPred_quad_props hG hv₀ hv₁ hne hr_pos hr_sq hthick₀ hthick₁ hb₂ with ⟨_, _, _, _, hle₂, _, _⟩
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans h0a₁ ht₁.1, le_trans ht₁.2 hb1₁⟩
  have hq_pos : 0 < segQ G v₀ v₁ t := by linarith [segQ_ge_one hG hv₀ hv₁ hne ht01]
  have hH₁ : toR y₁ ⬝ᵥ majorant G (segV G v₀ v₁ t) *ᵥ toR y₁ ≤ ε := by
    have hd := maj_segV_iso hG hv₀ hv₁ hne hr_sq hb₁.2.1 ht01
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith [(hle₁ t).mpr ht₁] : 2 * quadPoly G v₀ v₁ r y₁ t ≤ 0) hq_pos.le]
  have hH₂ : toR y₂ ⬝ᵥ majorant G (segV G v₀ v₁ t) *ᵥ toR y₂ ≤ ε := by
    have hd := maj_segV_iso hG hv₀ hv₁ hne hr_sq hb₂.2.1 ht01
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith [(hle₂ t).mpr ht₂] : 2 * quadPoly G v₀ v₁ r y₂ t ≤ 0) hq_pos.le]
  have horth_ne : y₁ ⬝ᵥ G_int *ᵥ y₂ ≠ 0 := fun horth =>
    hney (primitive_eq_of_isotropic_orth hG hv₀ hb₁.1 hb₂.1 hb₁.2.1 hb₂.2.1 hb₁.2.2.1 hb₂.2.2.1 horth)
  have hBsq : (1 : ℝ) ≤ (toR y₁ ⬝ᵥ G *ᵥ toR y₂) ^ 2 := by rw [bilin_int_cast]; exact int_sq_ge_one horth_ne
  have hcs := bilin_sq_le_majorant hG (segV_sheet hG hv₀ hv₁ hne ht01).1 (toR y₁) (toR y₂)
  nlinarith [majorant_nonneg hG (segV_sheet hG hv₀ hv₁ hne ht01).1 (toR y₁),
    majorant_nonneg hG (segV_sheet hG hv₀ hv₁ hne ht01).1 (toR y₂)]

private lemma exists_detour_path (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    (hv₀ : v₀ ⬝ᵥ (G_int.map Int.cast) *ᵥ v₀ = -1) (hv₁ : IsUpperSheet (G_int.map Int.cast) v₀ v₁)
    (hne : v₀ ≠ v₁) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hthick₀ : ∀ y : IVec n, y ≠ 0 → ε ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₀ *ᵥ toR y)
    (hthick₁ : ∀ y : IVec n, y ≠ 0 → ε ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) v₁ *ᵥ toR y) :
    ∃ γ : ℝ → Vec n, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = v₀ ∧ γ 1 = v₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUpperSheet (G_int.map Int.cast) v₀ (γ t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : IVec n, y ≠ 0 →
        ε ≤ toR y ⬝ᵥ majorant (G_int.map Int.cast) (γ t) *ᵥ toR y) := by
  set G := G_int.map (Int.cast : ℤ → ℝ)
  let r : ℝ := Real.sqrt (ε / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = ε / 2 := Real.sq_sqrt (by linarith)
  have hsegV_0 : segV G v₀ v₁ 0 = v₀ := by unfold segV segQ segU; simp [hv₀]
  have hsegV_1 : segV G v₀ v₁ 1 = v₁ := by unfold segV segQ segU; simp [hv₁.1]
  have hpatch : ∀ L : List (IVec n), L.Nodup → (∀ y ∈ L, badPred G_int v₀ v₁ r y) →
      ContinuousOn (patchPath G v₀ v₁ r L) (Set.Icc (0 : ℝ) 1) ∧
      patchPath G v₀ v₁ r L 0 = v₀ ∧ patchPath G v₀ v₁ r L 1 = v₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUpperSheet G v₀ (patchPath G v₀ v₁ r L t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∃ y ∈ L, t ∈ Set.Icc (rootA G v₀ v₁ r y) (rootB G v₀ v₁ r y) ∧
          ∀ z : IVec n, z ≠ 0 → ε ≤ toR z ⬝ᵥ majorant G (patchPath G v₀ v₁ r L t) *ᵥ toR z) ∨
        ((∀ y ∈ L, t ∉ Set.Icc (rootA G v₀ v₁ r y) (rootB G v₀ v₁ r y)) ∧
          patchPath G v₀ v₁ r L t = segV G v₀ v₁ t)) := by
    intro L; induction L with
    | nil =>
      intro _ _
      exact ⟨segV_cont hG hv₀ hv₁ hne, hsegV_0, hsegV_1, fun _ ht => segV_sheet hG hv₀ hv₁ hne ht,
        fun _ _ => Or.inr ⟨fun _ h => (by cases h), rfl⟩⟩
    | cons y ys ih =>
      intro hnodup hsub
      rcases List.nodup_cons.mp hnodup with ⟨hy_nm, hys_nd⟩
      have hby := hsub y (by simp); have hys_sub : ∀ z ∈ ys, badPred G_int v₀ v₁ r z := fun z hz => hsub z (by simp [hz])
      rcases ih hys_nd hys_sub with ⟨hp_cont, hp_0, hp_1, hp_sheet, hp_dich⟩
      rcases badPred_quad_props hG hv₀ hv₁ hne hr_pos hr_sq hthick₀ hthick₁ hby with ⟨h0a, hab, hb1, _, _, hra_lvl, hrb_lvl⟩
      rcases horoArc_props (ε := ε) hG hv₀ (segV_sheet hG hv₀ hv₁ hne ⟨h0a, by linarith⟩).1
        (segV_sheet hG hv₀ hv₁ hne ⟨by linarith, hb1⟩).1 hr_pos (by nlinarith) (by linarith)
        hby.1 hby.2.1 hby.2.2.1 hra_lvl hrb_lvl with ⟨ha_cont, ha_0, ha_1, ha_sheet, ha_thick⟩
      have hd_cont : ContinuousOn (horoDetour G v₀ v₁ r y) (Set.Icc (rootA G v₀ v₁ r y) (rootB G v₀ v₁ r y)) := by
        unfold horoDetour
        exact (ha_cont.comp (by fun_prop : Continuous fun t => (t - rootA G v₀ v₁ r y) / (rootB G v₀ v₁ r y - rootA G v₀ v₁ r y))).continuousOn
      have hd_a : horoDetour G v₀ v₁ r y (rootA G v₀ v₁ r y) = segV G v₀ v₁ (rootA G v₀ v₁ r y) := by
        unfold horoDetour; rw [sub_self, zero_div, ha_0]
      have hd_b : horoDetour G v₀ v₁ r y (rootB G v₀ v₁ r y) = segV G v₀ v₁ (rootB G v₀ v₁ r y) := by
        unfold horoDetour; rw [div_self (by linarith : rootB G v₀ v₁ r y - rootA G v₀ v₁ r y ≠ 0), ha_1]
      have hpa : patchPath G v₀ v₁ r ys (rootA G v₀ v₁ r y) = segV G v₀ v₁ (rootA G v₀ v₁ r y) := by
        rcases hp_dich _ ⟨h0a, by linarith⟩ with ⟨z, hz, htz, _⟩ | ⟨_, heq⟩
        · exact absurd htz (Set.disjoint_left.mp (badPred_disjoint hG hv₀ hv₁ hne hr_pos hr_sq hε_le hthick₀ hthick₁
            hby (hys_sub z hz) (fun h => hy_nm (h ▸ hz))) ⟨le_rfl, hab.le⟩)
        · exact heq
      have hpb : patchPath G v₀ v₁ r ys (rootB G v₀ v₁ r y) = segV G v₀ v₁ (rootB G v₀ v₁ r y) := by
        rcases hp_dich _ ⟨by linarith, hb1⟩ with ⟨z, hz, htz, _⟩ | ⟨_, heq⟩
        · exact absurd htz (Set.disjoint_left.mp (badPred_disjoint hG hv₀ hv₁ hne hr_pos hr_sq hε_le hthick₀ hthick₁
            hby (hys_sub z hz) (fun h => hy_nm (h ▸ hz))) ⟨hab.le, le_rfl⟩)
        · exact heq
      refine ⟨continuousOn_patch_Icc h0a hab.le hb1 hp_cont hd_cont (by rw [hd_a, hpa]) (by rw [hd_b, hpb]),
        ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
      · unfold patchPath; dsimp only; split_ifs with hm
        · have ha0 : rootA G v₀ v₁ r y = 0 := le_antisymm hm.1 h0a; rw [← ha0, hd_a, ha0, hsegV_0]
        · exact hp_0
      · unfold patchPath; dsimp only; split_ifs with hm
        · have hb1' : rootB G v₀ v₁ r y = 1 := le_antisymm hb1 hm.2; rw [← hb1', hd_b, hb1', hsegV_1]
        · exact hp_1
      · unfold patchPath; dsimp only; split_ifs; exact ha_sheet _; exact hp_sheet t ht
      · unfold patchPath; dsimp only
        by_cases hm : t ∈ Set.Icc (rootA G v₀ v₁ r y) (rootB G v₀ v₁ r y)
        · rw [if_pos hm]; exact Or.inl ⟨y, by simp, hm, ha_thick _⟩
        · rw [if_neg hm]
          rcases hp_dich t ht with ⟨z, hz, htz, hth⟩ | ⟨hnot, heq⟩
          · exact Or.inl ⟨z, by simp [hz], htz, hth⟩
          · exact Or.inr ⟨fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hm) (hnot z), heq⟩
  classical
  let K : ℕ := ∑ i : Fin n, Nat.ceil (|G⁻¹ i i| + 2 * (|v₀ i| + |v₁ i|) ^ 2) + 1
  let S_bad : Finset (IVec n) :=
    (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (badPred G_int v₀ v₁ r)
  have hL_iff : ∀ y, y ∈ S_bad.toList ↔ badPred G_int v₀ v₁ r y := fun y => by
    simp only [S_bad, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨badPred_mem_box hG hv₀ hv₁ hne hr_sq hε_le y h, h⟩⟩
  rcases hpatch S_bad.toList S_bad.nodup_toList (fun y hy => (hL_iff y).mp hy) with
    ⟨hγ_cont, hγ_0, hγ_1, hγ_sheet, hγ_dich⟩
  refine ⟨patchPath G v₀ v₁ r S_bad.toList, hγ_cont, hγ_0, hγ_1, hγ_sheet, fun t ht z hz_ne => ?_⟩
  rcases hγ_dich t ht with ⟨_, _, _, hth⟩ | ⟨hnot_L, hγ_eq⟩
  · exact hth z hz_ne
  · rw [hγ_eq]
    by_cases hzi : z ⬝ᵥ G_int *ᵥ z = 0
    · rcases exists_primitive_neg hG hv₀ hz_ne hzi with ⟨y, c, hc_ne, hz_eq, hy_prim, hy_iso, hy_neg⟩
      have hHy_ge : ε ≤ toR y ⬝ᵥ majorant G (segV G v₀ v₁ t) *ᵥ toR y := by
        by_contra hlt; push Not at hlt
        have hq_pos : 0 < segQ G v₀ v₁ t := by linarith [segQ_ge_one hG hv₀ hv₁ hne ht]
        have hd := maj_segV_iso hG hv₀ hv₁ hne hr_sq hy_iso ht
        have hpoly_neg : quadPoly G v₀ v₁ r y t < 0 := by
          have hmul := mul_neg_of_neg_of_pos (by linarith : 2 * quadPoly G v₀ v₁ r y t / segQ G v₀ v₁ t < 0) hq_pos
          rw [div_mul_cancel₀ _ hq_pos.ne'] at hmul; linarith
        have hby : badPred G_int v₀ v₁ r y := ⟨hy_prim, hy_iso, hy_neg, t, ht, hpoly_neg⟩
        have hioo := ((badPred_quad_props hG hv₀ hv₁ hne hr_pos hr_sq hthick₀ hthick₁ hby).2.2.2.1 t).mp hpoly_neg
        exact hnot_L y ((hL_iff y).mpr hby) ⟨hioo.1.le, hioo.2.le⟩
      rw [hz_eq, toR_smul, majorant_smul_quad]; nlinarith [int_sq_ge_one hc_ne]
    · exact le_trans (by linarith) (majorant_ge_one_of_nonisotropic hG (segV_sheet hG hv₀ hv₁ hne ht).1 hzi)

end Detour

end PrivateHelpers

/-! ### Section 6: Master Theorem -/

theorem exists_thick_part_path {n : ℕ} (hn : 2 ≤ n)
    (G_int : Matrix (Fin n) (Fin n) ℤ)
    (hG : IsHyperbolicMatrix (G_int.map Int.cast))
    (w : Fin n → ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hw : dotProduct w (G_int.mulVec w) = -(M : ℤ))
    (lam : ℤ) (hlam : lam ≠ 0)
    (x : Fin n → ℤ) (hx : dotProduct x (G_int.mulVec x) = lam)
    (E_inv : ℕ) (hE : 4 * M * (lam.natAbs + 1) ≤ E_inv) :
    let G : Matrix (Fin n) (Fin n) ℝ := G_int.map Int.cast
    let v₀ : Fin n → ℝ := (1 / Real.sqrt (M : ℝ)) • (Int.cast ∘ w)
    ∃ (v₁ : Fin n → ℝ) (γ : ℝ → (Fin n → ℝ)),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
      γ 0 = v₀ ∧ γ 1 = v₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUpperSheet G v₀ (γ t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin n → ℤ, y ≠ 0 →
        (1 : ℝ) / (E_inv : ℝ) ≤ dotProduct (Int.cast ∘ y) ((majorant G (γ t)).mulVec (Int.cast ∘ y))) ∧
      dotProduct (Int.cast ∘ x) ((majorant G v₁).mulVec (Int.cast ∘ x)) = (lam.natAbs : ℝ) := by
  have _ := hn; intro G v₀
  have hME : M ≤ E_inv := le_trans
    (by calc M = 1 * M * 1 := by ring
      _ ≤ 4 * M * (lam.natAbs + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right M (by decide)) (Nat.succ_le_succ (Nat.zero_le _))) hE
  have hLE : 4 * (lam.natAbs + 1) ≤ E_inv := le_trans
    (by calc 4 * (lam.natAbs + 1) = 4 * 1 * (lam.natAbs + 1) := by ring
      _ ≤ 4 * M * (lam.natAbs + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)) hE
  have hE_ge4 : 4 ≤ E_inv := by omega
  have hε_pos : 0 < (1 : ℝ) / (E_inv : ℝ) :=
    one_div_pos.mpr (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 4) hE_ge4))
  have hε_le : (1 : ℝ) / (E_inv : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hE_ge4)
  rcases basepoint_props hG hM hw hME with ⟨hsheet₀, hthick₀⟩
  rcases exists_thick_endpoint hG hsheet₀.1 hlam hx hLE with ⟨v₁, hsheet₁, hthick₁, hx_maj⟩
  by_cases heq : v₀ = v₁
  · exact ⟨v₁, fun _ => v₀, continuousOn_const, rfl, heq, fun _ _ => hsheet₀,
      fun _ _ y hy => hthick₀ y hy, hx_maj⟩
  · rcases exists_detour_path hG hsheet₀.1 hsheet₁ heq hε_pos hε_le hthick₀ hthick₁ with
      ⟨γ, hcont, h0, h1, hsheet, hthick⟩
    exact ⟨v₁, γ, hcont, h0, h1, hsheet, hthick, hx_maj⟩

end Mod3

namespace Mod4

open scoped Matrix

def heightBound (D_bound P_bound : ℕ → ℕ → ℕ) (input : EncodedQuadraticInput) : ℕ :=
  let n := input.1; let H := maxEntry input; let L := input.2.2.natAbs
  let Db := D_bound n H; let Pb := P_bound n H; let E_inv := 4 * Db * (L + 1)
  let D_max := Nat.factorial n * H ^ n + 1; let A := A_nat n E_inv D_max
  let Ci := C_inv n E_inv; let F_card := (4 * A + 1) ^ (n * n); let B_step := 4 * A * Ci + 1
  let B_0inv := n * n * D_max * D_max * (H + 2 * (n * H * Pb) ^ 2)
  let B_init := B_0inv * A + 1; let B_end := L * Ci + 1
  n * B_init * (n * B_step) ^ F_card * B_end + L

theorem primrec_heightBound (D_bound P_bound : ℕ → ℕ → ℕ)
    (hmax : Primrec maxEntry) (hD : Primrec₂ D_bound) (hP : Primrec₂ P_bound)
    (hnatAbs : Primrec Int.natAbs) (hpow : Primrec₂ (fun a b : ℕ => a ^ b))
    (hfac : Primrec Nat.factorial) : Primrec (heightBound D_bound P_bound) := by
  have hn : Primrec (fun x : EncodedQuadraticInput => x.1) := Primrec.fst
  have hL : Primrec (fun x : EncodedQuadraticInput => x.2.2.natAbs) :=
    hnatAbs.comp (Primrec.snd.comp Primrec.snd)
  have c := @Primrec.const EncodedQuadraticInput ℕ _ _
  have m := Primrec.nat_mul; have a := Primrec.nat_add
  have hDb := hD.comp hn hmax; have hPb := hP.comp hn hmax
  have hE := m.comp (m.comp (c 4) hDb) (a.comp hL (c 1))
  have hDm := a.comp (m.comp (hfac.comp hn) (hpow.comp hmax hn)) (c 1)
  have hnn := m.comp hn hn
  have hA := a.comp (m.comp (m.comp (m.comp hn (hpow.comp (c 2) hnn)) hDm)
    (hpow.comp hE (Primrec.nat_sub.comp hn (c 1)))) (c 1)
  have hCi := m.comp (hpow.comp (c 3) hn) hE
  have hF := hpow.comp (a.comp (m.comp (c 4) hA) (c 1)) hnn
  have hBs := a.comp (m.comp (m.comp (c 4) hA) hCi) (c 1)
  have hB0 := m.comp (m.comp (m.comp hnn hDm) hDm)
    (a.comp hmax (m.comp (c 2) (hpow.comp (m.comp (m.comp hn hmax) hPb) (c 2))))
  have hBi := a.comp (m.comp hB0 hA) (c 1); have hBe := a.comp (m.comp hL hCi) (c 1)
  unfold heightBound A_nat C_inv
  exact a.comp (m.comp (m.comp (m.comp hn hBi) (hpow.comp (m.comp hn hBs) hF)) hBe) hL

/-! ## Private Algebra, Chain, and Continuity Helpers -/

section Helpers
open Finset

private lemma quad_eq_dot (inp : EncodedQuadraticInput) (x : Fin inp.1 → ℤ) :
    encodedIntegerQuadraticForm inp x = x ⬝ᵥ intGramMatrix inp *ᵥ x := by
  simp only [encodedIntegerQuadraticForm, dotProduct, Matrix.mulVec, intGramMatrix, Matrix.of_apply]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
private lemma bilin_eq_dot (inp : EncodedQuadraticInput) (x y : Fin inp.1 → ℝ) :
    encodedRealBilinearForm inp x y = x ⬝ᵥ realGramMatrix inp *ᵥ y := by
  simp only [encodedRealBilinearForm, dotProduct, Matrix.mulVec, realGramMatrix, intGramMatrix,
    Matrix.map_apply, Matrix.of_apply]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
private lemma hyp_realGram {inp : EncodedQuadraticInput} (h : IsEncodedHyperbolicInput inp) :
    IsHyperbolicMatrix (realGramMatrix inp) := by
  rcases h with ⟨_, hs, hnd, v, hv, hpos⟩
  refine ⟨?_, fun x hx => hnd x fun y => by rw [bilin_eq_dot]; exact hx y,
    v, by simpa [encodedRealQuadraticForm, bilin_eq_dot] using hv, fun x hx0 hxv => by
      simpa [encodedRealQuadraticForm, bilin_eq_dot] using hpos x hx0 (by rwa [bilin_eq_dot])⟩
  ext i j
  simp only [Matrix.transpose_apply, realGramMatrix, intGramMatrix, Matrix.map_apply, Matrix.of_apply]
  exact_mod_cast hs j i
private lemma le_foldl_max (l : List ℤ) (a : ℕ) : a ≤ l.foldl (fun acc z => max acc z.natAbs) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons z zs ih => exact le_trans (le_max_left a z.natAbs) (ih _)
private lemma mem_foldl_max (l : List ℤ) (a : ℕ) {z : ℤ} (hz : z ∈ l) :
    z.natAbs ≤ l.foldl (fun acc w => max acc w.natAbs) a := by
  induction l generalizing a with
  | nil => cases hz
  | cons w ws ih =>
    rcases List.mem_cons.mp hz with rfl | hm
    · exact le_trans (le_max_right a z.natAbs) (le_foldl_max ws _)
    · exact ih _ hm
private lemma abs_gram_le (inp : EncodedQuadraticInput) (i j : Fin inp.1) :
    |realGramMatrix inp i j| ≤ (maxEntry inp : ℝ) := by
  have hnat : (encodedEntry inp i j).natAbs ≤ maxEntry inp := by
    unfold encodedEntry maxEntry
    by_cases hlt : i.1 * inp.1 + j.1 < inp.2.1.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact le_trans (mem_foldl_max _ 0 (List.getElem_mem hlt)) (Nat.le_succ _)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; simp
  simp only [realGramMatrix, intGramMatrix, Matrix.map_apply, Matrix.of_apply]
  have h1 : ((encodedEntry inp i j).natAbs : ℝ) ≤ (maxEntry inp : ℝ) := by exact_mod_cast hnat
  rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs] at h1
private lemma abs_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {B : ℝ} (hM : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ (Nat.factorial n : ℝ) * B ^ n := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := sum_le_sum fun σ _ => by
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, hs, one_mul, abs_prod]
        exact le_trans (prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)) (by simp)
    _ = (Nat.factorial n : ℝ) * B ^ n := by simp [Fintype.card_perm, Fintype.card_fin]
private lemma abs_gram_inv_le (inp : EncodedQuadraticInput) (hG : IsHyperbolicMatrix (realGramMatrix inp))
    (i j : Fin inp.1) :
    |(realGramMatrix inp)⁻¹ i j| ≤ (Nat.factorial inp.1 : ℝ) * (maxEntry inp : ℝ) ^ inp.1 := by
  set G := realGramMatrix inp; set Gi := intGramMatrix inp
  have hu : IsUnit G.det := by
    rcases hG with ⟨hGs, hnd, _⟩
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv; apply sub_eq_zero.mp (hnd (u - v) fun y => ?_)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGs.eq, Matrix.mulVec_sub, huv, sub_self, zero_dotProduct]
  have hde : G.det = (Gi.det : ℝ) := ((Int.castRingHom ℝ).map_det Gi).symm
  have hge1 : (1 : ℝ) ≤ |G.det| := by
    rw [hde, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h0 => hu.ne_zero (by rw [hde, h0, Int.cast_zero])
  have hadj : |G.adjugate i j| ≤ (Nat.factorial inp.1 : ℝ) * (maxEntry inp : ℝ) ^ inp.1 := by
    rw [Matrix.adjugate_apply]
    refine abs_det_le _ fun r c => ?_
    by_cases hr : r = j
    · subst hr; rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [maxEntry]
      · simp [Pi.single_eq_of_ne hc]
    · rw [Matrix.updateRow_ne hr]; exact abs_gram_le inp r c
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  simpa only [one_mul] using mul_le_mul (inv_le_one_of_one_le₀ hge1) hadj (abs_nonneg _) zero_le_one
private lemma mulVec_single1 {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    A *ᵥ Pi.single k 1 = fun r => A r k := by ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
private lemma dot_single1 {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    Pi.single i 1 ⬝ᵥ A *ᵥ Pi.single j 1 = A i j := by rw [mulVec_single1]; simp [dotProduct, Pi.single_apply]
private lemma dot_conj {n : ℕ} {R : Type*} [CommRing R] (U G : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) :
    x ⬝ᵥ (Uᵀ * G * U) *ᵥ y = (U *ᵥ x) ⬝ᵥ G *ᵥ (U *ᵥ y) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
private lemma conj_apply {n : ℕ} {R : Type*} [CommRing R] (U G : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Uᵀ * G * U) i j = (fun r => U r i) ⬝ᵥ G *ᵥ (fun r => U r j) := by
  rw [← dot_single1 (Uᵀ * G * U) i j, dot_conj, mulVec_single1, mulVec_single1]
private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  zify; simpa only [← Int.abs_eq_natAbs] using abs_sum_le_sum_abs f s
private lemma natAbs_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} {a b : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ a) (hv : ∀ j, (v j).natAbs ≤ b) (i : Fin n) :
    ((A *ᵥ v) i).natAbs ≤ n * a * b :=
  calc (∑ j : Fin n, A i j * v j).natAbs ≤ ∑ j : Fin n, (A i j).natAbs * (v j).natAbs :=
        le_trans (natAbs_sum_le _ _) (sum_le_sum fun j _ => by rw [Int.natAbs_mul])
    _ ≤ ∑ _j : Fin n, a * b := sum_le_sum fun j _ => Nat.mul_le_mul (hA i j) (hv j)
    _ = n * a * b := by simp [mul_assoc]
private lemma abs_mat_mul_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : Fin n) :
    |(A * B) i j| ≤ (n : ℝ) * a * b :=
  calc |(A * B) i j| = |∑ r : Fin n, A i r * B r j| := by rw [Matrix.mul_apply]
    _ ≤ ∑ r : Fin n, |A i r * B r j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin n, a * b := sum_le_sum fun r _ => by rw [abs_mul]; exact mul_le_mul (hA i r) (hB r j) (abs_nonneg _) ha
    _ = (n : ℝ) * a * b := by simp [mul_assoc]
private lemma natAbs_le_of_sq {z : ℤ} {N : ℕ} (h : ((z : ℝ)) ^ 2 ≤ (N : ℝ)) : z.natAbs ≤ N := by
  have hz : ((z : ℝ)) ^ 2 = ((z.natAbs : ℝ)) ^ 2 := by
    rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : ((z.natAbs * z.natAbs : ℕ) : ℝ) ≤ (N : ℝ) := by
    simpa [sq] using (by rwa [← hz] : ((z.natAbs : ℝ)) ^ 2 ≤ (N : ℝ))
  exact le_trans (Nat.le_mul_self z.natAbs) (by exact_mod_cast h1)
private lemma isUnit_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsUnit A.det) : IsUnit A⁻¹.det :=
  isUnit_iff_exists_inv.mpr ⟨A.det, Matrix.det_nonsing_inv_mul_det A hA⟩
private lemma mul_inv_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAB : IsUnit (A * B).det := by rw [Matrix.det_mul]; exact hA.mul hB
  calc (A * B)⁻¹ = (A * B)⁻¹ * ((A * B) * (B⁻¹ * A⁻¹)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B⁻¹, Matrix.mul_nonsing_inv _ hB,
          Matrix.one_mul, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
    _ = ((A * B)⁻¹ * (A * B)) * (B⁻¹ * A⁻¹) := (Matrix.mul_assoc _ _ _).symm
    _ = B⁻¹ * A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hAB, Matrix.one_mul]
private lemma map_mul_int {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; exact (Int.castRingHom ℝ).map_matrix_mul A B i j
private lemma map_mulVec_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    (Int.cast ∘ (A *ᵥ x) : Fin n → ℝ) = A.map Int.cast *ᵥ (Int.cast ∘ x) := by
  ext i; simp [Function.comp, Matrix.mulVec, dotProduct]
private lemma abs_maj_v0_le (inp : EncodedQuadraticInput) (w : Fin inp.1 → ℤ) (M Pb : ℕ)
    (hM : 1 ≤ M) (hw : ∀ i, (w i).natAbs ≤ Pb) (r s : Fin inp.1) :
    let v₀ : Fin inp.1 → ℝ := (1 / Real.sqrt (M : ℝ)) • (Int.cast ∘ w)
    |majorant (realGramMatrix inp) v₀ r s| ≤
      (maxEntry inp : ℝ) + 2 * ((inp.1 : ℝ) * (maxEntry inp : ℝ) * (Pb : ℝ)) ^ 2 := by
  intro v₀; set G := realGramMatrix inp; set H := maxEntry inp
  set Bw : ℝ := (inp.1 : ℝ) * (H : ℝ) * (Pb : ℝ); set cM : ℝ := 1 / Real.sqrt (M : ℝ)
  set g := G *ᵥ (Int.cast ∘ w); set u := G *ᵥ v₀
  have hGv : ∀ k, |g k| ≤ Bw := fun k =>
    calc |g k| = |∑ c : Fin inp.1, G k c * (w c : ℝ)| := rfl
      _ ≤ ∑ c : Fin inp.1, |G k c * (w c : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin inp.1, (H : ℝ) * (Pb : ℝ) := sum_le_sum fun c _ => by
          rw [abs_mul]; exact mul_le_mul (abs_gram_le inp k c)
            (by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hw c) (abs_nonneg _) (by positivity)
      _ = Bw := by simp [Bw, mul_assoc]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcM : cM * cM ≤ 1 := by
    rw [show cM * cM = 1 / (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) by dsimp only [cM]; ring, Real.mul_self_sqrt hMpos.le]
    exact (div_le_one hMpos).mpr (by exact_mod_cast hM)
  have hrank : |u r * u s| ≤ Bw ^ 2 := by
    change |(G *ᵥ v₀) r * (G *ᵥ v₀) s| ≤ Bw ^ 2
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      show (cM * g r) * (cM * g s) = (cM * cM) * (g r * g s) by ring, abs_mul, abs_of_nonneg (by positivity), abs_mul]
    exact le_trans (mul_le_mul hcM (mul_le_mul (hGv r) (hGv s) (abs_nonneg _) (by positivity)) (by positivity) zero_le_one) (by ring_nf; exact le_rfl)
  change |G r s + 2 * (u r * u s)| ≤ _
  have h2 : |2 * (u r * u s)| = 2 * |u r * u s| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
  linarith [abs_add_le (G r s) (2 * (u r * u s)), h2, abs_gram_le inp r s, hrank]

private lemma pigeonhole_shortcut {n : ℕ} (G_int : Matrix (Fin n) (Fin n) ℤ) (A B_init B_step : ℕ) :
    ∀ (m : ℕ) (U : Fin (m + 1) → Matrix (Fin n) (Fin n) ℤ),
      (∀ k, IsUnit (U k).det) → (∀ i j, (U 0 i j).natAbs ≤ B_init) →
      (∀ k : Fin m, ∀ i j, (((U k.castSucc)⁻¹ * U k.succ) i j).natAbs ≤ B_step) →
      (∀ k : Fin (m + 1), ∀ i j, (((U k)ᵀ * G_int * U k) i j).natAbs ≤ 2 * A) →
      ∃ (m' : ℕ) (V : Fin (m' + 1) → Matrix (Fin n) (Fin n) ℤ),
        m' ≤ (4 * A + 1) ^ (n * n) ∧ (∀ k, IsUnit (V k).det) ∧ (∀ i j, (V 0 i j).natAbs ≤ B_init) ∧
        (∀ k : Fin m', ∀ i j, (((V k.castSucc)⁻¹ * V k.succ) i j).natAbs ≤ B_step) ∧
        (V (Fin.last m'))ᵀ * G_int * V (Fin.last m') = (U (Fin.last m))ᵀ * G_int * U (Fin.last m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hUu hUi hUs hUg; let mkG (M : Matrix (Fin n) (Fin n) ℤ) := Mᵀ * G_int * M
    by_cases hm : m ≤ (4 * A + 1) ^ (n * n)
    · exact ⟨m, U, hm, hUu, hUi, hUs, rfl⟩
    · have hcard : Fintype.card (Fin n → Fin n → Fin (4 * A + 1)) < Fintype.card (Fin (m + 1)) := by
        simp only [Fintype.card_fun, Fintype.card_fin]; rw [← pow_mul]; omega
      let enc : Fin (m + 1) → (Fin n → Fin n → Fin (4 * A + 1)) := fun k i j =>
        ⟨(mkG (U k) i j + (2 * A : ℤ)).toNat, by dsimp only [mkG]; have := hUg k i j; omega⟩
      obtain ⟨p, q, hpq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hcard
      have hgeq : ∀ a b, enc a = enc b → mkG (U a) = mkG (U b) := fun a b hab => by
        ext i j; have hij := congr_arg Fin.val (congr_fun (congr_fun hab i) j)
        dsimp only [enc, mkG] at hij ⊢; have := hUg a i j; have := hUg b i j; omega
      obtain ⟨a, b, hab_lt, hGab⟩ : ∃ a b : Fin (m + 1), a.1 < b.1 ∧ mkG (U a) = mkG (U b) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
        · exact ⟨p, q, h, hgeq p q heq⟩
        · exact ⟨q, p, h, hgeq q p heq.symm⟩
      set d := b.1 - a.1; set m1 := m - d; set T := U a * (U b)⁻¹
      have hTu : IsUnit T.det := by rw [Matrix.det_mul]; exact (hUu a).mul (isUnit_inv (hUu b))
      let V : Fin (m1 + 1) → Matrix (Fin n) (Fin n) ℤ := fun k =>
        if hk : k.1 ≤ a.1 then U ⟨k.1, by omega⟩ else T * U ⟨k.1 + d, by omega⟩
      have hVl : ∀ (j : Fin (m1 + 1)) (h : j.1 ≤ a.1), V j = U ⟨j.1, by omega⟩ :=
        fun j h => by simp only [V, h, ↓reduceDIte]
      have hVr : ∀ (j : Fin (m1 + 1)) (h : ¬j.1 ≤ a.1), V j = T * U ⟨j.1 + d, by omega⟩ :=
        fun j h => by simp only [V, h, ↓reduceDIte]
      have hVu : ∀ k, IsUnit (V k).det := fun k => by
        by_cases h : k.1 ≤ a.1
        · rw [hVl k h]; exact hUu _
        · rw [hVr k h, Matrix.det_mul]; exact hTu.mul (hUu _)
      have hVi : ∀ i j, (V 0 i j).natAbs ≤ B_init := fun i j => by
        rw [hVl 0 (Nat.zero_le _)]; exact hUi i j
      have hVs : ∀ k : Fin m1, ∀ i j, (((V k.castSucc)⁻¹ * V k.succ) i j).natAbs ≤ B_step := by
        intro k i j; have hc := Fin.val_castSucc k; have hs := Fin.val_succ k
        by_cases hk1 : k.1 < a.1
        · rw [hVl k.castSucc (by omega), hVl k.succ (by omega)]; exact hUs ⟨k.1, by omega⟩ i j
        · by_cases hk2 : k.1 = a.1
          · rw [hVl k.castSucc (by omega), show (⟨k.castSucc.1, by omega⟩ : Fin (m + 1)) = a from Fin.ext (by dsimp; omega),
              hVr k.succ (by omega), show (⟨k.succ.1 + d, by omega⟩ : Fin (m + 1)) = ⟨b.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
            dsimp only [T]
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hUu a), Matrix.one_mul]
            exact hUs ⟨b.1, by omega⟩ i j
          · rw [hVr k.castSucc (by omega), hVr k.succ (by omega),
              show (⟨k.succ.1 + d, by omega⟩ : Fin (m + 1)) = ⟨k.1 + d + 1, by omega⟩ from Fin.ext (by dsimp; omega),
              mul_inv_eq hTu (hUu _), Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹ T,
              Matrix.nonsing_inv_mul _ hTu, Matrix.one_mul]
            exact hUs ⟨k.1 + d, by omega⟩ i j
      have hTg : mkG T = G_int := by
        dsimp only [mkG, T]; rw [Matrix.transpose_mul]
        calc ((U b)⁻¹)ᵀ * (U a)ᵀ * G_int * (U a * (U b)⁻¹)
            = ((U b)⁻¹)ᵀ * mkG (U a) * (U b)⁻¹ := by dsimp only [mkG]; simp only [Matrix.mul_assoc]
          _ = (U b * (U b)⁻¹)ᵀ * G_int * (U b * (U b)⁻¹) := by rw [hGab]; dsimp only [mkG]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = G_int := by rw [Matrix.mul_nonsing_inv _ (hUu b), Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hVgeq : ∀ k : Fin (m1 + 1), mkG (V k) =
          if k.1 ≤ a.1 then mkG (U ⟨k.1, by omega⟩) else mkG (U ⟨k.1 + d, by omega⟩) := fun k => by
        dsimp only [V, mkG]; split_ifs
        · rfl
        · rw [Matrix.transpose_mul, show (U ⟨k.1 + d, by omega⟩)ᵀ * Tᵀ * G_int * (T * U ⟨k.1 + d, by omega⟩) =
            (U ⟨k.1 + d, by omega⟩)ᵀ * mkG T * U ⟨k.1 + d, by omega⟩ by dsimp only [mkG]; simp only [Matrix.mul_assoc], hTg]
      have hVlast : mkG (V (Fin.last m1)) = mkG (U (Fin.last m)) := by
        rw [hVgeq (Fin.last m1)]; simp only [Fin.val_last]; split_ifs with hk
        · rw [show (⟨m1, by omega⟩ : Fin (m + 1)) = a from Fin.ext (by dsimp; omega), hGab,
            show b = Fin.last m from Fin.ext (by simp [Fin.val_last]; omega)]
        · exact congrArg (fun k => mkG (U k)) (Fin.ext (by simp [Fin.val_last]; omega))
      obtain ⟨m', V', hm', hVu', hVi', hVs', hVl'⟩ := ih m1 (by omega) V hVu hVi hVs
        (fun k i j => by change (mkG (V k) i j).natAbs ≤ 2 * A; rw [hVgeq k]; split_ifs <;> exact hUg _ i j)
      exact ⟨m', V', hm', hVu', hVi', hVs', hVl'.trans hVlast⟩

private lemma chain_bound {n m : ℕ} (V : Fin (m + 1) → Matrix (Fin n) (Fin n) ℤ) (B_init B_step : ℕ)
    (hVu : ∀ k, IsUnit (V k).det) (hVi : ∀ i j, (V 0 i j).natAbs ≤ B_init)
    (hVs : ∀ k : Fin m, ∀ i j, (((V k.castSucc)⁻¹ * V k.succ) i j).natAbs ≤ B_step) :
    ∀ (k : Fin (m + 1)) (i j : Fin n), (V k i j).natAbs ≤ B_init * (n * B_step) ^ k.1 := by
  intro ⟨k, hk⟩
  induction k with
  | zero => intro i j; simpa using hVi i j
  | succ k ih =>
    intro i j; set k0 : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩; set W := (V k0.castSucc)⁻¹ * V k0.succ
    have hmul : V ⟨k + 1, hk⟩ i j = (V k0.castSucc *ᵥ (fun r => W r j)) i := by
      rw [show V ⟨k + 1, hk⟩ = V k0.castSucc * W by
        dsimp only [W]; rw [Matrix.mul_nonsing_inv_cancel_left _ _ (hVu k0.castSucc)]; rfl]; rfl
    rw [hmul]
    exact le_trans (natAbs_mulVec_le (ih (Nat.lt_of_succ_lt hk)) (fun r => hVs k0 r j) i)
      (by rw [pow_succ]; ring_nf; exact le_rfl)

private lemma quad_lower_close {n : ℕ} {Q₀ Q₁ : Matrix (Fin n) (Fin n) ℝ} {Ci : ℕ} (hCi : 1 ≤ Ci)
    (hn : 1 ≤ n) (hQ₀ : ∀ z : Fin n → ℝ, ∀ i : Fin n, (z i) ^ 2 ≤ (Ci : ℝ) * (z ⬝ᵥ Q₀ *ᵥ z))
    (hclose : ∀ r c : Fin n, |Q₁ r c - Q₀ r c| ≤ 1 / (2 * (n : ℝ) ^ 2 * (Ci : ℝ))) :
    ∀ z : Fin n → ℝ, ∀ i : Fin n, (z i) ^ 2 ≤ (2 * (Ci : ℝ)) * (z ⬝ᵥ Q₁ *ᵥ z) := by
  intro z i; set η : ℝ := 1 / (2 * (n : ℝ) ^ 2 * (Ci : ℝ))
  set q0 := z ⬝ᵥ Q₀ *ᵥ z; set q1 := z ⬝ᵥ Q₁ *ᵥ z
  let f (r c : Fin n) : ℝ := η * (((z r) ^ 2 + (z c) ^ 2) / 2)
  have hCi_pos : (0 : ℝ) < (Ci : ℝ) := by exact_mod_cast hCi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq0_nn : 0 ≤ q0 := by nlinarith [hQ₀ z ⟨0, hn⟩, sq_nonneg (z ⟨0, hn⟩)]
  have hdiff : q0 - q1 ≤ (1 / 2) * q0 :=
    calc q0 - q1 = ∑ r, ∑ c, (Q₀ r c - Q₁ r c) * (z r * z c) := by
          simp only [q0, q1, dotProduct, Matrix.mulVec, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun r _ => sum_congr rfl fun c _ => by ring
      _ ≤ ∑ r, ∑ c, f r c := sum_le_sum fun r _ => sum_le_sum fun c _ => by
            have habs : |Q₀ r c - Q₁ r c| ≤ η := by rw [abs_sub_comm]; exact hclose r c
            have hp : |z r * z c| ≤ ((z r) ^ 2 + (z c) ^ 2) / 2 := by
              rw [abs_mul]; nlinarith [sq_nonneg (|z r| - |z c|), sq_abs (z r), sq_abs (z c)]
            exact le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul habs hp (abs_nonneg _) (by positivity))
      _ = η * (n : ℝ) * ∑ r, (z r) ^ 2 := by
          have h1 : ∀ r, ∑ c, f r c = (η / 2) * ((n : ℝ) * (z r) ^ 2 + ∑ c, (z c) ^ 2) := fun r => by
            rw [sum_congr rfl fun c _ => show f r c = (η / 2) * (z r) ^ 2 + (η / 2) * (z c) ^ 2 by dsimp only [f]; ring,
              sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]; ring
          simp_rw [h1, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ η * (n : ℝ) * ((n : ℝ) * (Ci : ℝ) * q0) := mul_le_mul_of_nonneg_left
          (le_trans (sum_le_sum fun r _ => hQ₀ z r) (by simp [q0, mul_assoc])) (by positivity)
      _ = (1 / 2) * q0 := by dsimp only [η]; field_simp [hn_pos.ne', hCi_pos.ne']
  nlinarith [hQ₀ z i]

private lemma cont_conj_maj {n : ℕ} (G U : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ → (Fin n → ℝ)}
    (hγ : Continuous γ) (r c : Fin n) : Continuous (fun s => (Uᵀ * majorant G (γ s) * U) r c) := by
  have hmaj : ∀ a b : Fin n, Continuous (fun s => majorant G (γ s) a b) := fun a b => by
    have hm : ∀ k : Fin n, Continuous (fun s => (G *ᵥ γ s) k) := fun k =>
      continuous_finsetSum univ fun j _ => continuous_const.mul ((continuous_apply j).comp hγ)
    change Continuous (fun s => G a b + 2 * ((G *ᵥ γ s) a * (G *ᵥ γ s) b))
    exact continuous_const.add (continuous_const.mul ((hm a).mul (hm b)))
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum univ fun b _ =>
    (continuous_finsetSum univ fun a _ => continuous_const.mul (hmaj a b)).mul continuous_const

end Helpers

/-! ## Master Bounded-Solution Theorem and Assembly -/

section Assembly
open Finset

variable (D_bound P_bound : ℕ → ℕ → ℕ)

private abbrev BasepointHyp (D_bound P_bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ input : EncodedQuadraticInput, IsEncodedHyperbolicInput input →
    1 ≤ input.1 ∧ ∃ (w : Fin input.1 → ℤ) (M : ℕ), 1 ≤ M ∧ M ≤ D_bound input.1 (maxEntry input) ∧
      (∀ i, (w i).natAbs ≤ P_bound input.1 (maxEntry input)) ∧ encodedIntegerQuadraticForm input w = -(M : ℤ)
private abbrev MajPosDefHyp : Prop :=
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}, IsHyperbolicMatrix G →
    ∀ {v : Fin n → ℝ}, dotProduct v (G.mulVec v) = -1 → (majorant G v).PosDef
private abbrev MajDetHyp : Prop :=
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}, IsHyperbolicMatrix G →
    ∀ {v : Fin n → ℝ}, dotProduct v (G.mulVec v) = -1 → (majorant G v).det = -G.det
private abbrev MajInvHyp : Prop :=
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}, IsHyperbolicMatrix G →
    ∀ {v : Fin n → ℝ}, dotProduct v (G.mulVec v) = -1 → (majorant G v)⁻¹ = G⁻¹ * majorant G v * G⁻¹
private abbrev AbsBilinHyp : Prop :=
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}, IsHyperbolicMatrix G →
    ∀ {v : Fin n → ℝ}, dotProduct v (G.mulVec v) = -1 → ∀ a b : Fin n → ℝ,
      |dotProduct a (G.mulVec b)| ≤
        Real.sqrt (dotProduct a ((majorant G v).mulVec a)) * Real.sqrt (dotProduct b ((majorant G v).mulVec b))
private abbrev CoordSqHyp : Prop :=
  ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}, S.PosDef →
    ∀ (z : Fin n → ℝ) (i : Fin n), (z i) ^ 2 ≤ S⁻¹ i i * dotProduct z (S.mulVec z)
private abbrev HKZHyp : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {H : Matrix (Fin n) (Fin n) ℝ}, H.PosDef →
    ∀ (E_inv D_max : ℕ), 1 ≤ E_inv → 1 ≤ D_max → H.det ≤ (D_max : ℝ) →
    (∀ u : Fin n → ℤ, u ≠ 0 → (1 : ℝ) / (E_inv : ℝ) ≤ dotProduct (Int.cast ∘ u) (H.mulVec (Int.cast ∘ u))) →
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
      let P : Matrix (Fin n) (Fin n) ℝ := (U.map Int.cast)ᵀ * H * (U.map Int.cast)
      (∀ i : Fin n, P i i ≤ (A_nat n E_inv D_max : ℝ)) ∧
      (∀ z : Fin n → ℝ, ∀ i : Fin n, (z i) ^ 2 ≤ (C_inv n E_inv : ℝ) * dotProduct z (P.mulVec z))
private abbrev ThickPathHyp : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (G_int : Matrix (Fin n) (Fin n) ℤ), IsHyperbolicMatrix (G_int.map Int.cast) →
    ∀ (w : Fin n → ℤ) (M : ℕ), 1 ≤ M → dotProduct w (G_int.mulVec w) = -(M : ℤ) →
    ∀ (lam : ℤ), lam ≠ 0 → ∀ (x : Fin n → ℤ), dotProduct x (G_int.mulVec x) = lam →
    ∀ (E_inv : ℕ), 4 * M * (lam.natAbs + 1) ≤ E_inv →
    let G : Matrix (Fin n) (Fin n) ℝ := G_int.map Int.cast
    let v₀ : Fin n → ℝ := (1 / Real.sqrt (M : ℝ)) • (Int.cast ∘ w)
    ∃ (v₁ : Fin n → ℝ) (γ : ℝ → (Fin n → ℝ)),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = v₀ ∧ γ 1 = v₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUpperSheet G v₀ (γ t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin n → ℤ, y ≠ 0 →
        (1 : ℝ) / (E_inv : ℝ) ≤ dotProduct (Int.cast ∘ y) ((majorant G (γ t)).mulVec (Int.cast ∘ y))) ∧
      dotProduct (Int.cast ∘ x) ((majorant G v₁).mulVec (Int.cast ∘ x)) = (lam.natAbs : ℝ)

theorem exists_bounded_solution_of_parts
    (hD1 : ∀ n H : ℕ, 1 ≤ D_bound n H) (hbase : BasepointHyp D_bound P_bound)
    (hmaj_posDef : MajPosDefHyp) (hmaj_det : MajDetHyp) (hmaj_inv : MajInvHyp)
    (habs_bilin : AbsBilinHyp) (hcoord_sq : CoordSqHyp) (hhkz : HKZHyp) (hpath : ThickPathHyp)
    (input : EncodedQuadraticInput) (hhyp : IsEncodedHyperbolicInput input)
    (hrep : EncodedRepresentsTarget input) :
    ∃ x : Fin input.1 → ℤ,
      (∀ i, (x i).natAbs ≤ heightBound D_bound P_bound input) ∧
      encodedIntegerQuadraticForm input x = input.2.2 := by
  obtain ⟨hn1, w, M, hM1, hMD, hw_bd, hw_q⟩ := hbase input hhyp; obtain ⟨x, hx⟩ := hrep
  by_cases hlam0 : input.2.2 = 0
  · exact ⟨0, fun _ => Nat.zero_le _, by simp [encodedIntegerQuadraticForm, hlam0]⟩
  by_cases hn_eq1 : input.1 = 1
  · refine ⟨x, fun i => le_trans ?_ (Nat.le_add_left _ _), hx⟩
    have huniv : (univ : Finset (Fin input.1)) = {⟨0, hn1⟩} := by
      ext j; simp only [mem_univ, mem_singleton, true_iff]; exact Fin.ext (by omega)
    have hq_eq : ∀ z, encodedIntegerQuadraticForm input z =
        encodedEntry input ⟨0, hn1⟩ ⟨0, hn1⟩ * z ⟨0, hn1⟩ * z ⟨0, hn1⟩ := fun z => by
      simp [encodedIntegerQuadraticForm, huniv]
    have ha1 : 1 ≤ (encodedEntry input ⟨0, hn1⟩ ⟨0, hn1⟩).natAbs := Int.natAbs_pos.mpr fun ha0 => by
      have hw0 := hq_eq w; rw [hw_q, ha0] at hw0; simp only [zero_mul] at hw0; omega
    have hm := Nat.mul_le_mul_right (x ⟨0, hn1⟩).natAbs (Nat.mul_le_mul_right (x ⟨0, hn1⟩).natAbs ha1)
    rw [one_mul] at hm
    rw [show i = ⟨0, hn1⟩ from Fin.ext (by omega), ← hx, hq_eq x, Int.natAbs_mul, Int.natAbs_mul]
    exact le_trans (Nat.le_mul_self _) hm
  have hn2 : 2 ≤ input.1 := by omega
  let n := input.1; let H := maxEntry input; let L := input.2.2.natAbs
  let Db := D_bound n H; let Pb := P_bound n H; let E_inv := 4 * Db * (L + 1)
  let D_max := Nat.factorial n * H ^ n + 1; let A := A_nat n E_inv D_max
  let Ci := C_inv n E_inv; let F_card := (4 * A + 1) ^ (n * n); let B_step := 4 * A * Ci + 1
  let B_0inv := n * n * D_max * D_max * (H + 2 * (n * H * Pb) ^ 2)
  let B_init := B_0inv * A + 1; let B_end := L * Ci + 1
  let G_int := intGramMatrix input; let G := realGramMatrix input
  have hG := hyp_realGram hhyp; have hDb1 := hD1 n H
  have hE1 : 1 ≤ E_inv := by dsimp only [E_inv]; nlinarith
  have hDm1 : 1 ≤ D_max := Nat.succ_le_succ (Nat.zero_le _); have hA1 : 1 ≤ A := Nat.succ_le_succ (Nat.zero_le _)
  have hCi1 : 1 ≤ Ci := Nat.mul_pos (pow_pos (by norm_num) n) hE1
  obtain ⟨v₁, γ, hγ_cont, hγ0, hγ1, hγ_sh, hγ_th, hx_maj⟩ :=
    hpath hn2 G_int hG w M hM1 (by rw [← quad_eq_dot]; exact hw_q) input.2.2 hlam0 x
      (by rw [← quad_eq_dot]; exact hx) E_inv (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hMD))
  let v₀ : Fin n → ℝ := (1 / Real.sqrt (M : ℝ)) • (Int.cast ∘ w); let I := Set.Icc (0 : ℝ) 1
  let γ_ext : ℝ → Fin n → ℝ := fun s => γ (max 0 (min 1 s))
  have hγ_ec : Continuous γ_ext := hγ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun s => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩)
  have hγ_ee : ∀ s ∈ I, γ_ext s = γ s := fun s hs => by simp only [γ_ext, min_eq_right hs.2, max_eq_right hs.1]
  have hhkz_at : ∀ t : I, ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
      let P := (U.map Int.cast)ᵀ * majorant G (γ t.1) * (U.map Int.cast)
      (∀ i, P i i ≤ (A : ℝ)) ∧ (∀ z i, (z i) ^ 2 ≤ (Ci : ℝ) * (z ⬝ᵥ P *ᵥ z)) := fun t =>
    hhkz hn1 (hmaj_posDef hG (hγ_sh t.1 t.2).1) E_inv D_max hE1 hDm1
      (by rw [hmaj_det hG (hγ_sh t.1 t.2).1]
          exact le_trans (neg_le_abs _) (le_trans (abs_det_le G (abs_gram_le input)) (by dsimp only [D_max]; push_cast; linarith)))
      (hγ_th t.1 t.2)
  let U_of (t : I) := (hhkz_at t).choose; have hUu := fun t => (hhkz_at t).choose_spec.1
  let P_of (t : I) (s : ℝ) := ((U_of t).map Int.cast)ᵀ * majorant G (γ_ext s) * ((U_of t).map Int.cast)
  have hUd : ∀ t : I, ∀ i, P_of t t.1 i i ≤ (A : ℝ) := fun t i => by
    simpa only [P_of, hγ_ee t.1 t.2] using (hhkz_at t).choose_spec.2.1 i
  have hUc : ∀ t : I, ∀ z i, (z i) ^ 2 ≤ (Ci : ℝ) * (z ⬝ᵥ P_of t t.1 *ᵥ z) := fun t z i => by
    simpa only [P_of, hγ_ee t.1 t.2] using (hhkz_at t).choose_spec.2.2 z i
  have hUg : ∀ t : I, ∀ i j, (((U_of t)ᵀ * G_int * U_of t) i j).natAbs ≤ 2 * A := by
    intro t i j; set U := U_of t; set UR : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast
    have hdg : ∀ k, (fun r => UR r k) ⬝ᵥ majorant G (γ t.1) *ᵥ (fun r => UR r k) ≤ (A : ℝ) :=
      fun k => by rw [← conj_apply]; simpa only [P_of, hγ_ee t.1 t.2] using hUd t k
    have hcast : (((Uᵀ * G_int * U) i j : ℤ) : ℝ) = (URᵀ * G * UR) i j :=
      congr_fun (congr_fun (by rw [map_mul_int, map_mul_int]; rfl :
        ((Uᵀ * G_int * U).map (Int.cast : ℤ → ℝ)) = URᵀ * G * UR) i) j
    have habs : |(((Uᵀ * G_int * U) i j : ℤ) : ℝ)| ≤ (2 * A : ℝ) := by
      rw [hcast, conj_apply]
      calc _ ≤ Real.sqrt _ * Real.sqrt _ := habs_bilin hG (hγ_sh t.1 t.2).1 _ _
        _ ≤ Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ) :=
            mul_le_mul (Real.sqrt_le_sqrt (hdg i)) (Real.sqrt_le_sqrt (hdg j)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (A : ℝ) := Real.mul_self_sqrt (by positivity)
        _ ≤ (2 * A : ℝ) := by linarith [show (0 : ℝ) ≤ (A : ℝ) by positivity]
    have hnat : (((Uᵀ * G_int * U) i j).natAbs : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]; simpa [Nat.cast_mul, Nat.cast_ofNat] using habs
    exact_mod_cast hnat
  set η : ℝ := 1 / (2 * (n : ℝ) ^ 2 * (Ci : ℝ))
  have hη : 0 < η := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have : (0 : ℝ) < (Ci : ℝ) := by exact_mod_cast hCi1
    positivity
  let O (t : I) : Set ℝ :=
    {s | (∀ r c, |P_of t s r c - P_of t t.1 r c| < η) ∧ (∀ i, P_of t s i i < 2 * (A : ℝ))}
  have hO_open : ∀ t : I, IsOpen (O t) := fun t => by
    rw [show O t = (⋂ r, ⋂ c, {s | |P_of t s r c - P_of t t.1 r c| < η}) ∩
      (⋂ i, {s | P_of t s i i < 2 * (A : ℝ)}) by ext s; simp [O]]
    exact (isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun c =>
      isOpen_lt (((cont_conj_maj G ((U_of t).map Int.cast) hγ_ec r c).sub continuous_const).abs) continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt (cont_conj_maj G ((U_of t).map Int.cast) hγ_ec i i) continuous_const)
  have hO_self : ∀ t : I, t.1 ∈ O t := fun t =>
    ⟨fun r c => by simpa using hη, fun i => by linarith [hUd t i, show (0 : ℝ) < (A : ℝ) by exact_mod_cast hA1]⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hO_open
    (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hO_self ⟨s, hs⟩⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let grid (k : ℕ) : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hgrid_d : ∀ k, dist (grid (k + 1)) (grid k) < δ := fun k => by
    rw [Real.dist_eq, show grid (k + 1) - grid k = 1 / ((N + 1 : ℕ) : ℝ) by dsimp only [grid]; push_cast; ring,
      abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ_pos).mp hN; push_cast; nlinarith
  let t_mid (k : Fin (N + 1)) := (hδ (grid k.1) ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast show k.1 ≤ N + 1 by omega)⟩).choose
  have htm_ball (k : Fin (N + 1)) := (hδ (grid k.1) ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast show k.1 ≤ N + 1 by omega)⟩).choose_spec
  let t0 : I := ⟨0, ⟨le_rfl, zero_le_one⟩⟩; let t1 : I := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let t_ch (k : Fin (N + 3)) : I :=
    if h0 : k.1 = 0 then t0 else if hm : k.1 - 1 < N + 1 then t_mid ⟨k.1 - 1, hm⟩ else t1
  let U_ch (k : Fin (N + 3)) := U_of (t_ch k)
  have ht_mid_eq : ∀ (k : Fin (N + 3)) (h0 : k.1 ≠ 0) (hm : k.1 - 1 < N + 1),
      t_ch k = t_mid ⟨k.1 - 1, hm⟩ := fun k h0 hm => by simp only [t_ch, h0, hm, ↓reduceDIte]
  have hOverlap : ∀ k : Fin (N + 2), ∃ τ, τ ∈ O (t_ch k.castSucc) ∧ τ ∈ O (t_ch k.succ) := by
    intro k; have hc := Fin.val_castSucc k; have hs := Fin.val_succ k
    by_cases hk0 : k.1 = 0
    · refine ⟨0, by simp only [t_ch, hc, hk0, ↓reduceDIte]; exact hO_self t0, ?_⟩
      rw [ht_mid_eq k.succ (by omega) (by omega), show (⟨k.succ.1 - 1, by omega⟩ : Fin (N + 1)) = ⟨0, Nat.zero_lt_succ N⟩ from Fin.ext (by dsimp; omega)]
      exact htm_ball ⟨0, Nat.zero_lt_succ N⟩ (by simpa [grid] using hδ_pos)
    · by_cases hkl : k.1 = N + 1
      · refine ⟨1, ?_, by simp only [t_ch, hs, show k.1 + 1 ≠ 0 by omega, show ¬(k.1 + 1 - 1 < N + 1) by omega, ↓reduceDIte]; exact hO_self t1⟩
        rw [ht_mid_eq k.castSucc (by omega) (by omega), show (⟨k.castSucc.1 - 1, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ from Fin.ext (by dsimp; omega)]
        apply htm_ball ⟨N, Nat.lt_succ_self N⟩
        rw [Metric.mem_ball, show (1 : ℝ) = grid (N + 1) by dsimp only [grid]; field_simp]; exact hgrid_d N
      · refine ⟨grid k.1, ?_, ?_⟩
        · rw [ht_mid_eq k.castSucc (by omega) (by omega)]
          apply htm_ball ⟨k.castSucc.1 - 1, _⟩; rw [Metric.mem_ball]; simp only [hc]
          simpa only [show k.1 - 1 + 1 = k.1 by omega] using hgrid_d (k.1 - 1)
        · rw [ht_mid_eq k.succ (by omega) (by omega)]
          exact htm_ball ⟨k.succ.1 - 1, _⟩ (by simpa [hs] using hδ_pos)
  have hStep : ∀ k : Fin (N + 2), ∀ i j, (((U_ch k.castSucc)⁻¹ * U_ch k.succ) i j).natAbs ≤ B_step := by
    intro k i j; obtain ⟨τ, hτ1, hτ2⟩ := hOverlap k
    set U1 := U_ch k.castSucc; set U2 := U_ch k.succ; set W := U1⁻¹ * U2
    set z : Fin n → ℝ := fun r => (W r j : ℝ)
    have hU1z : U1.map (Int.cast : ℤ → ℝ) *ᵥ z = fun r => (U2 r j : ℝ) := by
      rw [show z = W.map (Int.cast : ℤ → ℝ) *ᵥ Pi.single j 1 by rw [mulVec_single1]; rfl,
        Matrix.mulVec_mulVec, ← map_mul_int, Matrix.mul_nonsing_inv_cancel_left _ _ (hUu _), mulVec_single1]; rfl
    have hq_eq : z ⬝ᵥ P_of (t_ch k.castSucc) τ *ᵥ z = P_of (t_ch k.succ) τ j j := by
      dsimp only [P_of]; rw [dot_conj, hU1z, conj_apply]; rfl
    exact natAbs_le_of_sq <|
      calc ((W i j : ℝ)) ^ 2 ≤ (2 * (Ci : ℝ)) * (z ⬝ᵥ P_of (t_ch k.castSucc) τ *ᵥ z) :=
            quad_lower_close hCi1 hn1 (hUc (t_ch k.castSucc)) (fun r c => le_of_lt (hτ1.1 r c)) z i
        _ ≤ (2 * (Ci : ℝ)) * (2 * (A : ℝ)) := mul_le_mul_of_nonneg_left (hq_eq ▸ (hτ2.2 j).le) (by positivity)
        _ ≤ (B_step : ℝ) := by dsimp only [B_step]; push_cast; linarith
  have hInit : ∀ i j, (U_ch 0 i j).natAbs ≤ B_init := by
    intro i j
    have hv0_sh : v₀ ⬝ᵥ G *ᵥ v₀ = -1 := by have h0 := (hγ_sh 0 ⟨le_rfl, zero_le_one⟩).1; rwa [hγ0] at h0
    set H0 := majorant G v₀; set M0 : ℝ := (H : ℝ) + 2 * ((n : ℝ) * (H : ℝ) * (Pb : ℝ)) ^ 2
    have hGi : ∀ a b, |G⁻¹ a b| ≤ (D_max : ℝ) := fun a b =>
      le_trans (abs_gram_inv_le input hG a b) (by dsimp only [D_max]; push_cast; linarith)
    have hH0_inv : H0⁻¹ i i ≤ (B_0inv : ℝ) := by
      have h1 := abs_mat_mul_le (by positivity) hGi (abs_maj_v0_le input w M Pb hM1 hw_bd)
      calc H0⁻¹ i i ≤ |(G⁻¹ * H0 * G⁻¹) i i| := by rw [← hmaj_inv hG hv0_sh]; exact le_abs_self _
        _ ≤ (n : ℝ) * ((n : ℝ) * (D_max : ℝ) * M0) * (D_max : ℝ) := abs_mat_mul_le (by positivity) h1 hGi i i
        _ = (B_0inv : ℝ) := by dsimp only [B_0inv, M0]; push_cast; ring
    set z : Fin n → ℝ := fun r => ((U_of t0) r j : ℝ)
    have hzq : z ⬝ᵥ H0 *ᵥ z = P_of t0 0 j j := by
      dsimp only [P_of, H0]; rw [hγ_ee 0 ⟨le_rfl, zero_le_one⟩, hγ0, conj_apply]; rfl
    have hznn : 0 ≤ z ⬝ᵥ H0 *ᵥ z := by
      have h1 := hUc t0 (Pi.single j 1) j; rw [dot_single1, ← hzq] at h1
      have : (0 : ℝ) < (Ci : ℝ) := by exact_mod_cast hCi1
      nlinarith [show (1 : ℝ) ≤ (Ci : ℝ) * (z ⬝ᵥ H0 *ᵥ z) by simpa using h1]
    exact natAbs_le_of_sq (by
      rw [show U_ch 0 = U_of t0 by simp only [U_ch, t_ch, Fin.val_zero, ↓reduceDIte]]
      calc (((U_of t0) i j : ℝ)) ^ 2 ≤ H0⁻¹ i i * (z ⬝ᵥ H0 *ᵥ z) := hcoord_sq (hmaj_posDef hG hv0_sh) z i
        _ ≤ (B_0inv : ℝ) * (A : ℝ) := mul_le_mul hH0_inv (hzq ▸ hUd t0 j) hznn (by positivity)
        _ ≤ (B_init : ℝ) := by dsimp only [B_init]; push_cast; linarith)
  obtain ⟨m', V, hm'_le, hVu', hVi', hVs', hVl'⟩ :=
    pigeonhole_shortcut G_int A B_init B_step (N + 2) U_ch (fun k => hUu (t_ch k)) hInit hStep (fun k => hUg (t_ch k))
  set U_star := V (Fin.last m'); set U_end := U_of t1
  have hgram_eq : U_starᵀ * G_int * U_star = U_endᵀ * G_int * U_end := by
    have hl : U_ch (Fin.last (N + 2)) = U_end := by
      simp only [U_ch, U_end, t_ch, Fin.val_last, show N + 2 ≠ 0 by omega, show ¬(N + 2 - 1 < N + 1) by omega, ↓reduceDIte]
    simpa only [U_star, hl] using hVl'
  have hU_bd : ∀ i j, (U_star i j).natAbs ≤ B_init * (n * B_step) ^ F_card := fun i j =>
    le_trans (chain_bound V B_init B_step hVu' hVi' hVs' (Fin.last m') i j)
      (Nat.mul_le_mul_left B_init (Nat.pow_le_pow_right (Nat.mul_pos hn1 (Nat.succ_le_succ (Nat.zero_le _))) hm'_le))
  set x' := U_end⁻¹ *ᵥ x
  have hx'_mul : U_end *ᵥ x' = x := by
    dsimp only [x']; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hUu t1), Matrix.one_mulVec]
  have hx'_bd : ∀ i, (x' i).natAbs ≤ B_end := fun i => by
    have hc1 := hUc t1 (Int.cast ∘ x') i
    rw [show (Int.cast ∘ x') ⬝ᵥ P_of t1 1 *ᵥ (Int.cast ∘ x') = (L : ℝ) by
      dsimp only [P_of]; rw [hγ_ee 1 ⟨zero_le_one, le_rfl⟩, hγ1, dot_conj, ← map_mulVec_int, hx'_mul]; exact hx_maj] at hc1
    exact natAbs_le_of_sq (le_trans hc1 (by dsimp only [B_end]; push_cast; linarith))
  refine ⟨U_star *ᵥ x', fun i => le_trans (natAbs_mulVec_le hU_bd hx'_bd i)
      (by rw [← mul_assoc n B_init]; exact Nat.le_add_right _ L), ?_⟩
  rw [quad_eq_dot, ← dot_conj, hgram_eq, dot_conj, hx'_mul, ← quad_eq_dot]; exact hx

theorem hyperbolicRepresentationIsComputable_of_parts
    (hprim_hyp : PrimrecPred IsEncodedHyperbolicInput)
    (hprim_bd_rep : ∀ (B : EncodedQuadraticInput → ℕ), Primrec B →
      PrimrecPred (fun input : EncodedQuadraticInput =>
        ∃ x : Fin input.1 → ℤ,
          (∀ i, (x i).natAbs ≤ B input) ∧ encodedIntegerQuadraticForm input x = input.2.2))
    (hprim_max : Primrec maxEntry) (hprim_D : Primrec₂ D_bound) (hprim_P : Primrec₂ P_bound)
    (hD1 : ∀ n H : ℕ, 1 ≤ D_bound n H) (hbase : BasepointHyp D_bound P_bound)
    (hprim_natAbs : Primrec Int.natAbs) (hprim_pow : Primrec₂ (fun a b : ℕ => a ^ b))
    (hprim_fac : Primrec Nat.factorial)
    (hmaj_posDef : MajPosDefHyp) (hmaj_det : MajDetHyp) (hmaj_inv : MajInvHyp)
    (habs_bilin : AbsBilinHyp) (hcoord_sq : CoordSqHyp) (hhkz : HKZHyp) (hpath : ThickPathHyp) :
    HyperbolicRepresentationIsComputable := by
  have hB := primrec_heightBound D_bound P_bound hprim_max hprim_D hprim_P hprim_natAbs hprim_pow hprim_fac
  refine ComputablePred.of_eq (hprim_hyp.and (hprim_bd_rep _ hB)).computablePred fun input => ?_
  exact ⟨fun ⟨h, x, _, hx⟩ => ⟨h, x, hx⟩, fun ⟨h, hr⟩ =>
    ⟨h, exists_bounded_solution_of_parts D_bound P_bound hD1 hbase
      hmaj_posDef hmaj_det hmaj_inv habs_bilin hcoord_sq hhkz hpath input h hr⟩⟩

end Assembly

end Mod4

end MO403657

theorem OMA.solution : type_of% @OMA.S_mo_403657.main :=
  MO403657.Mod4.hyperbolicRepresentationIsComputable_of_parts
    MO403657.Mod1.D_bound
    MO403657.Mod1.P_bound
    MO403657.Mod1.primrecPred_isEncodedHyperbolicInput
    MO403657.Mod1.primrecPred_bounded_represents
    MO403657.Mod1.primrec_maxEntry
    MO403657.Mod1.primrec_D_bound
    MO403657.Mod1.primrec_P_bound
    MO403657.Mod1.one_le_D_bound
    MO403657.Mod1.exists_int_negative_basepoint
    MO403657.Mod1.primrec_int_natAbs
    MO403657.Mod1.primrec_nat_pow
    MO403657.Mod1.primrec_nat_factorial
    MO403657.Mod2.majorant_posDef
    MO403657.Mod2.majorant_det
    MO403657.Mod2.majorant_inv
    MO403657.Mod2.abs_bilinear_le_sqrt_majorant
    MO403657.Mod2.coord_sq_le_inv_mul_quad
    MO403657.Mod2.exists_hkz_reduced_box
    MO403657.Mod3.exists_thick_part_path

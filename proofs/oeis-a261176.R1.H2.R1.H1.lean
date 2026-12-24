import OMAReductions.R_oeis_a261176_R1_H2_R1

/-!
Order-11 upper bound for the minimal Delacorte number: an explicit 11 x 11 arrangement of
1..121 with cost 429647. The layout is the best 11 x 11 minimum layout of Al Zimmermann's 2015
Delacorte Numbers contest (final report, archived at
https://web.archive.org/web/20240227065655/http://azspcs.com/Contest/DelacorteNumbers/FinalReport),
as reproduced in https://github.com/lefttosolve2/open-math-agents/issues/186846.
The layout is packed into one natural number (ten bits per cell), together with the two
inverse coordinate tables, and the kernel checks injectivity, the range of every label and
the full ordered-pair cost sum. The packed-board verifier is the one of the merged sibling
proof proofs/oeis-a261176.R1.H2.R1.H2.lean.
-/

-- Credit: @TKainZero

namespace A261176Order11

open OMA.S_oeis_a261176

/-- `R m h = h 0 + ... + h (m - 1)`. -/
def R (m : ℕ) (h : ℕ → ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 0 (fun t ih => ih + h t) m

/-- The ten-bit field number `p` of `B`. -/
def V (B p : ℕ) : ℕ := (B >>> (10 * p)) % 1024

def dsq (a b : ℕ) : ℕ := (a - b + (b - a)) ^ 2

def SB (n B : ℕ) : ℕ := R n fun i => R n fun j => R n fun k => R n fun l =>
  Nat.gcd (V B (i * n + j)) (V B (k * n + l)) * (dsq i k + dsq j l)

theorem R_eq (m : ℕ) (h : ℕ → ℕ) : R m h = ∑ t ∈ Finset.range m, h t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem natAbs_sq (a b : ℕ) : (Int.natAbs ((a : ℤ) - (b : ℤ))) ^ 2 = dsq a b := by
  unfold dsq
  congr 1
  omega

theorem cost_eq (n B : ℕ) :
    cost n (fun p : Fin n × Fin n => V B (p.1 * n + p.2)) = SB n B / 2 := by
  unfold cost SB
  congr 1
  rw [Fintype.sum_prod_type, R_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [R_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_prod_type, R_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [R_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [natAbs_sq]

theorem witness (n B BI BJ c : ℕ)
    (hI : ∀ i, i < n → ∀ j, j < n →
      V BI (V B (i * n + j)) = i ∧ V BJ (V B (i * n + j)) = j)
    (hb : ∀ i, i < n → ∀ j, j < n → 1 ≤ V B (i * n + j) ∧ V B (i * n + j) ≤ n ^ 2)
    (hc : SB n B / 2 ≤ c) :
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ c := by
  refine ⟨fun p => V B (p.1 * n + p.2), ?_, fun p => hb _ p.1.2 _ p.2.2, ?_⟩
  · intro p q hpq
    simp only at hpq
    have h1 := hI _ p.1.2 _ p.2.2
    have h2 := hI _ q.1.2 _ q.2.2
    rw [hpq] at h1
    exact Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2))
  · rw [cost_eq]
    exact hc

def B11 : ℕ := 1740295704497114800474368671395586069285366175440015288849847000338704536772827327122962116590069739873631073003864401038246547724266625562869815880396322299382654589036346030172878685567065870678978010024298491824939073120247676484817368456757892114074554350130367412042056035638042526986508077817079763413293307109402712617049272055564830099701733366019851813959

def BI11 : ℕ := 141122825921570598207306770640173227473012981748407244905852723761629994280372193584846682686916010752860193377641067629750193959191971209802005490969617283576900115914650362351228747825278428795297209797125302917294172050976231235904373265946959508752438163744530174996136003800373377028147164504590930207096964276876923990243327236799851977400768032555704219860992

def BJ11 : ℕ := 176420641448967054157338233259002333636550486895065274565597739991046955171312089944877206820010881143795390685879902751476729508414452667100277955011869740441453594336299017225844474191277124157723902739051598125502534999563339180144286870698767566714606919421139783337161400744494588849289125951428525067210677478840997764184432896223087449060450968015863683220480

theorem w11 : ∃ f : Fin 11 × Fin 11 → ℕ, Function.Injective f ∧
    (∀ p, 1 ≤ f p ∧ f p ≤ 11 ^ 2) ∧ cost 11 f ≤ 429647 :=
  witness 11 B11 BI11 BJ11 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A261176Order11

theorem OMA.solution : OMA.R_oeis_a261176_R1_H2_R1.H1 :=
  A261176Order11.w11

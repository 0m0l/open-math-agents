import Mathlib

/-!
# Disobedience of some complete r.e. set to some additive cost function

Source: https://mathoverflow.net/questions/146112
Asked by Jing Zhang.
Credit: @evnsnclr

Every recursive enumeration of a Turing-complete set incurs unbounded total
cost for the additive cost function built from Chaitin’s Ω.

The question asks about any recursive enumeration of a Turing-complete set.
An enumeration is a computable increasing sequence of finite stages with
union A. Finite stages are coded by lists and read as sets. Completeness
means that every recursively enumerable set is Turing-reducible to the
characteristic function of A. For c.e. sets and monotone costs, Fact 2.5
of Nies’s Calculus of Cost Functions shows that an obeying approximation
can be replaced by an obeying enumeration.

The question specifies the standard universal prefix-free machine and its
stage domains in the clause Ω_s = dom 𝕌_s. We use Nies’s construction
𝕌(0^e 1 p) = M_e(p) from Applying Randomness to Computability, slide 23
(https://www.cs.auckland.ac.nz/~nies/talklinks/SofiaSlides.pdf#page=23).
The effective listing uses Mathlib’s numbering of partial recursive codes.
At stage s it scans input codes below s with the evaluation bound s,
in code order, and accepts decoded outputs with code below s, matching
the output bound in Nies’s convention for K_s in §2.3. It keeps
earlier graph entries and rejects inputs comparable by prefix to a retained
input. This leaves machines whose domains are already prefix-free intact.
The stage graph of 𝕌 uses indices e below s and the stage-s graphs of M_e.
These coding and evaluation conventions fix one sequence of stage domains.
Following §4.1 of Nies’s Calculus of Cost Functions
(https://arxiv.org/html/1703.01577), Ω at stage s is the measure of the
stage domain, computed as the sum of 2 raised to minus each program length.
The additive difference is Ω at stage t minus Ω at stage x for x ≤ t,
with cost zero for x ≥ t. This uses the ordered indices in Nies’s definition.

The question charges the least change between stages t − 1 and t.
An unchanged stage costs zero, as does a stage whose first change is at
or above t. Since the costs are nonnegative, infinite total cost is expressed
by unbounded finite partial sums. The request to avoid the golden run method
concerns the proof.

Not stated here: the equivalent formulation for some left-c.e. β, since
the question gives c_Ω first.

Controls: For a finite prefix-free sample, exact rational arithmetic gave
stage weights 0, 1/4, 1/2, and 1, with a duplicate program counted once.
The ordered additive identity, monotonicity, and zero convention were
checked at all sample indices. In a sample enumeration, an unchanged
stage cost zero, a stage adding 0 and 1 cost 1/2 for the least change
(the sum for both entries is 3/4), and an entry on the stage diagonal
cost zero.
For the fixed machine, Lean evaluation gave the empty graph at stage 0
and just the one-bit program 1 with empty output at stage 1, giving the
expected cost 1/2 at (0, 1). The stage domains were checked for prefix
freeness at stages 0 through 7 and the stage graphs for inclusion at
each transition from stage 0 through stage 8.
-/

namespace OMA.S_mo_146112

open scoped BigOperators

abbrev BinaryString := List Bool

def PrefixFreeMachine (machine : BinaryString →. BinaryString) : Prop :=
  Partrec machine ∧
    ∀ (p q suffix : BinaryString), (machine p).Dom → (machine q).Dom →
      q = p ++ suffix → p = q

def UniversalPrefixFreeMachine (machine : BinaryString →. BinaryString) : Prop :=
  PrefixFreeMachine machine ∧
    ∀ other : BinaryString →. BinaryString, PrefixFreeMachine other →
      ∃ compilerPrefix : BinaryString, ∀ program : BinaryString,
        machine (compilerPrefix ++ program) = other program

def prefixFreeGraphAt (code : Nat.Partrec.Code) :
    ℕ → List (BinaryString × BinaryString)
  | 0 => []
  | s + 1 =>
    (List.range (s + 1)).foldl (fun graph inputCode =>
      let entry : Option (BinaryString × BinaryString) := do
        let input ← Encodable.decode (α := BinaryString) inputCode
        let outputCode ← Nat.Partrec.Code.evaln (s + 1) code inputCode
        if outputCode < s + 1 then
          let output ← Encodable.decode (α := BinaryString) outputCode
          pure (input, output)
        else none
      match entry with
      | none => graph
      | some (input, output) =>
        if graph.any (fun pair => pair.1.isPrefixOf input || input.isPrefixOf pair.1) then
          graph
        else (input, output) :: graph) (prefixFreeGraphAt code s)

def universalGraphAt (s : ℕ) : List (BinaryString × BinaryString) :=
  (List.range s).flatMap fun index =>
    let compilerPrefix := List.replicate index false ++ [true]
    (prefixFreeGraphAt (Denumerable.ofNat Nat.Partrec.Code index) s).map
      (fun (input, output) => (compilerPrefix ++ input, output))

def universalDomainAt (s : ℕ) : List BinaryString :=
  (universalGraphAt s).map Prod.fst

def IsEnumeration {α : Type} [DecidableEq α] [Primcodable α]
    (stages : ℕ → List α) (A : Set α) : Prop :=
  Computable stages ∧ Monotone (fun s => (stages s).toFinset) ∧
    ∀ x, x ∈ A ↔ ∃ s, x ∈ stages s

noncomputable def characteristic (A : Set ℕ) (x : ℕ) : Part ℕ := by
  classical
  exact Part.some (if x ∈ A then 1 else 0)

def TuringComplete (A : Set ℕ) : Prop :=
  ∀ B : Set ℕ, REPred (fun x => x ∈ B) →
    TuringReducible (characteristic B) (characteristic A)

def omegaStage (domainStages : ℕ → List BinaryString) (s : ℕ) : ℚ :=
  ∑ program ∈ (domainStages s).toFinset, (1 / 2 : ℚ) ^ program.length

def omegaCost (domainStages : ℕ → List BinaryString) (x t : ℕ) : ℚ :=
  if x < t then omegaStage domainStages t - omegaStage domainStages x else 0

def stageCost (domainStages : ℕ → List BinaryString) (stages : ℕ → List ℕ)
    (s : ℕ) : ℚ :=
  let changes := (Finset.range (s + 1)).filter
    (fun x => x ∈ stages (s + 1) ∧ x ∉ stages s)
  if h : changes.Nonempty then omegaCost domainStages (changes.min' h) (s + 1) else 0

theorem main :
    ∀ (A : Set ℕ), TuringComplete A →
      ∀ (stages : ℕ → List ℕ), IsEnumeration stages A →
        ∀ bound : ℚ, ∃ n : ℕ,
          bound < ∑ s ∈ Finset.range n, stageCost universalDomainAt stages s := by
  sorry

end OMA.S_mo_146112

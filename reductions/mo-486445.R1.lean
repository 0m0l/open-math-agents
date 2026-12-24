import OMAStatements.S_mo_486445

/-! Credit: @bigdegenenergy.
The three codes in the first branch represent the signed coefficients −a, −b,
and −c. The leading coefficient 1 uses the fixed code `(1, 0)`.
Other encodings, including any with padding, are handled by the other branches
if they are well formed. -/

namespace OMA.R_mo_486445_R1

open OMA.S_mo_486445

def H1 : Prop :=
  ∀ (a b c : RatCode) (P : ℕ → ℂ → ℂ),
    follows ([[c, (1, 0)]], [[[b, (1, 0)], [a]]]) P →
    ∀ n z, P n z = 0 → z.im = 0

def H2 : Prop :=
  ComputablePred fun D : Input =>
    D.2.length = 1 ∧ D.1.length = 1 ∧
    (¬ ∃ a b c : RatCode, D = ([[c, (1, 0)]], [[[b, (1, 0)], [a]]])) ∧
    ∀ P, follows D P → ∀ n z, P n z = 0 → z.im = 0

def H3 : Prop :=
  ComputablePred fun D : Input =>
    2 ≤ D.2.length ∧ D.1.length = D.2.length ∧
    ∀ P, follows D P → ∀ n z, P n z = 0 → z.im = 0

theorem rationalValue_im (r : RatCode) : (rationalValue r).im = 0 := by
  unfold rationalValue
  rw [← Nat.cast_succ, Complex.div_natCast_im]
  simp

/-- Each step multiplies by a linear factor whose sole root is real. -/
theorem special_case : H1 := by
  intro a b c P hP n z
  have hOne : rationalValue (1, 0) = 1 := by norm_num [rationalValue]
  induction n with
  | zero =>
    have h : P 0 z = rationalValue c + z := by
      simpa [polyValue, hOne] using hP.1 ⟨0, Nat.zero_lt_succ 0⟩ z
    rw [h]
    intro hz
    simpa [Complex.add_im, rationalValue_im] using congrArg Complex.im hz
  | succ n ih =>
    have h : P (n + 1) z =
        (rationalValue b + z + (↑(n + 1 + 1) : ℂ) * rationalValue a) * P n z := by
      simpa [Fin.sum_univ_one, coefficient, polyValue, hOne] using hP.2 n z
    rw [h, mul_eq_zero]
    rintro (hz | hz)
    · simpa [Complex.add_im, Complex.mul_im, rationalValue_im] using congrArg Complex.im hz
    · exact ih hz

private theorem getD_prim {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} (hf : Primrec f) (n : ℕ) (d : β) :
    Primrec (fun x => (f x).getD n d) :=
  (Primrec.list_getD d).comp hf (Primrec.const n)

private theorem cons_prim {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x :: g x) := Primrec.list_cons.comp hf hg

/-- Read the three candidate coefficients and compare the entire input with
its reconstruction. This tests precisely the indicated list pattern. -/
private theorem recognize : ComputablePred (fun D : Input =>
    ∃ a b c : RatCode, D = ([[c, (1, 0)]], [[[b, (1, 0)], [a]]])) := by
  let q : Input → CoeffCode := fun D => D.2.getD 0 []
  let a : Input → RatCode := fun D => ((q D).getD 1 []).getD 0 (0, 0)
  let b : Input → RatCode := fun D => ((q D).getD 0 []).getD 0 (0, 0)
  let c : Input → RatCode := fun D => (D.1.getD 0 []).getD 0 (0, 0)
  let rebuild : Input → Input := fun D => ([[c D, (1, 0)]], [[[b D, (1, 0)], [a D]]])
  have hq : Primrec q := getD_prim Primrec.snd 0 []
  have ha : Primrec a := getD_prim (getD_prim hq 1 []) 0 (0, 0)
  have hb : Primrec b := getD_prim (getD_prim hq 0 []) 0 (0, 0)
  have hc : Primrec c := getD_prim (getD_prim Primrec.fst 0 []) 0 (0, 0)
  have hr : Primrec rebuild :=
    (cons_prim (cons_prim hc (Primrec.const [(1, 0)])) (Primrec.const [])).pair
      (cons_prim (cons_prim (cons_prim hb (Primrec.const [(1, 0)]))
        (cons_prim (cons_prim ha (Primrec.const [])) (Primrec.const []))) (Primrec.const []))
  have heq : PrimrecPred (fun D : Input => D = rebuild D) := Primrec.eq.comp Primrec.id hr
  have hcomp : ComputablePred (fun D : Input => D = rebuild D) := by
    obtain ⟨f, hf⟩ := heq
    exact ⟨f, hf.to_comp⟩
  apply hcomp.of_eq
  intro D
  constructor
  · intro h
    exact ⟨a D, b D, c D, h⟩
  · rintro ⟨a', b', c', rfl⟩
    rfl

private theorem computable_union {p q : Input → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun D => p D ∨ q D) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr ⟨fun D => f D || g D,
    (Primrec.or.to_comp : Computable₂ Bool.or).comp hf hg, ?_⟩
  funext D
  exact propext (by simp)

/-- Accept the recognized family, otherwise use the appropriate restricted
algorithm. Neither restricted algorithm accepts malformed inputs. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_486445.main := by
  intro h1 h2 h3
  change ComputablePred realRootedInput
  unfold H2 at h2
  unfold H3 at h3
  apply (computable_union recognize (computable_union h2 h3)).of_eq
  intro D
  constructor
  · rintro (⟨a, b, c, rfl⟩ | ⟨ho, hi, _, hr⟩ | ⟨ho, hi, hr⟩)
    · exact ⟨Nat.zero_lt_succ 0, rfl, h1 a b c⟩
    · exact ⟨by omega, hi.trans ho.symm, hr⟩
    · exact ⟨by omega, hi, hr⟩
  · rintro ⟨ho, hi, hr⟩
    by_cases h : ∃ a b c : RatCode, D = ([[c, (1, 0)]], [[[b, (1, 0)], [a]]])
    · exact Or.inl h
    · by_cases horder : D.2.length = 1
      · exact Or.inr (Or.inl ⟨horder, hi.trans horder, h, hr⟩)
      · exact Or.inr (Or.inr ⟨by omega, hi, hr⟩)

end OMA.R_mo_486445_R1

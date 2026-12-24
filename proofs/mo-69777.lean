import OMAStatements.S_mo_69777

/-!
# A degree bound by doubling the weight and testing leading monomials

Credit: @Cameron-Lyons (Codex)

Try b = 1, 2, 4, ... . In weights 0 through 2(d+1)b form the matrix
whose columns are the substituted monomials, using descending lex order
on the graph monomials. Put a basis of each nullspace in row echelon
form. Its pivots are exactly all possible leading exponents in that
weight. Compare those up to (d+1)b with those up to twice this value.
If divisibility holds, the target pieces through ordinary degree b
suffice. No previous knowledge of generators of the image ideal is used.

The proof establishes the leading-term criterion directly. Differences
of normalized rows with a common lead reduce at the least common multiple
and hence reduce at their actual common lead. This lets us lower the
maximal lead in any expression until no cancellation there is required.
For a target equation all remaining terms then use target variables only.

Every failure gives an exponent inside an explicit box that is not above
any previous witness. A tree argument and the well-quasi-order on tuples
bound the number of failures uniformly in all the coefficients.
-/

namespace OMA.S_mo_69777
open MvPolynomial MonomialOrder

variable {k V : Type} [Field k]

/-- An avoided increasing pair is inherited by restrictions to initial segments. -/
def escape (V : Type) (D L : ℕ) :=
  {a : (i : Fin L) → V → Fin (D * 2 ^ (i.val + 1) + 1) //
    ∀ i j : Fin L, i < j → ¬ ∀ v, (a i v).val ≤ (a j v).val}

theorem barrier_exists (V : Type) [Finite V] (D : ℕ) : ∃ L, barrier V D L := by
  classical
  by_contra! h
  have : ∀ L, Nonempty (escape V D L) := by
    intro L
    have hL := h L
    unfold barrier at hL
    push Not at hL
    obtain ⟨a, ha⟩ := hL
    exact ⟨a, fun i j hij H => by
      obtain ⟨v, hv⟩ := ha i j hij
      exact (H v).not_gt hv⟩
  have : ∀ L, Finite (escape V D L) := by intro L; unfold escape; infer_instance
  let π : {i j : ℕ} → i ≤ j → escape V D j → escape V D i :=
    fun {_ _} hij a => ⟨fun i => a.val (Fin.castLE hij i),
      fun i j hlt => a.property _ _ hlt⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := escape V D) π
    (by intros; rfl) (by intros; rfl) (fun _ _ => Set.toFinite _)
  let g : ℕ → V → ℕ := fun i v => ((f (i+1)).val (Fin.last i) v).val
  obtain ⟨i, j, hij, hg⟩ := wellQuasiOrdered_le g
  have hfg := hf (Nat.succ_le_succ hij.le)
  apply (f (j+1)).property ⟨i, hij.trans (Nat.lt_succ_self j)⟩ (Fin.last j) hij
  intro v
  have e := congrArg (fun a : escape V D (i+1) => (a.val (Fin.last i) v).val) hfg
  exact e.le.trans (hg v)

variable {w : V → ℕ} {I : Ideal (MvPolynomial V k)} {B : ℕ} {m : MonomialOrder V}

theorem slice.mono {p : MvPolynomial V k} (h : slice w I B p)
    {A : ℕ} (hB : B ≤ A) : slice w I A p := by
  obtain ⟨hI,t,ht,hw⟩ := h
  exact ⟨hI,t,ht.trans hB,hw⟩

theorem monic_rescale {p : MvPolynomial V k} (hp : slice w I B p) (hne : p ≠ 0)
    (m : MonomialOrder V) :
    ∃ q, slice w I B q ∧ m.Monic q ∧ m.degree q = m.degree p := by
  obtain ⟨hI,t,ht,hw⟩ := hp
  have hc : m.leadingCoeff p ≠ 0 := leadingCoeff_ne_zero_iff.mpr hne
  refine ⟨C (m.leadingCoeff p)⁻¹ * p, ⟨I.mul_mem_left _ hI, t, ht, hw.C_mul _⟩, ?_, ?_⟩
  · rw [MonomialOrder.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  · rw [degree_mul (by exact C_ne_zero.mpr (inv_ne_zero hc)) hne, degree_C, zero_add]

/-- If every doubling failed, the new pivot at each step would escape
every preceding pivot in the componentwise order. -/
theorem find_stop {D L : ℕ} (hw : ∀ v, w v ≠ 0) (h : barrier V D L)
    (m : MonomialOrder V) (I : Ideal (MvPolynomial V k)) :
    ∃ i < L, stable m w I (D * 2^i) := by
  classical
  by_contra! hbad
  have fail (i : Fin L) : ∃ p, slice w I (D * 2^(i.val + 1)) p ∧ p ≠ 0 ∧
      ∀ q, slice w I (D * 2^i.val) q → m.Monic q → ¬ m.degree q ≤ m.degree p := by
    have h' := hbad i.val i.isLt
    unfold stable at h'
    push Not at h'
    rwa [pow_succ, ← mul_assoc, mul_comm _ 2]
  choose p hp hne hf using fail
  have box (i : Fin L) (v : V) : m.degree (p i) v ≤ D * 2^(i.val+1) := by
    obtain ⟨_, t, ht, hwt⟩ := hp i
    exact (Finsupp.le_weight w (hw v) _).trans
      ((hwt (coeff_degree_ne_zero_iff.mpr (hne i))).le.trans ht)
  obtain ⟨i,j,hij,hij'⟩ := h (fun i v => ⟨_,Nat.lt_succ_of_le (box i v)⟩)
  obtain ⟨q,hq,hm,hdeg⟩ := monic_rescale (hp i) (hne i) m
  apply hf j q (hq.mono (Nat.mul_le_mul_left D
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val + 1 ≤ j.val from hij)))) hm
  rw [hdeg]
  exact fun v => hij' v

/-- A row is a monomial times a normalized small equation. -/
noncomputable def shift (a : V →₀ ℕ) (g : MvPolynomial V k) : MvPolynomial V k :=
  monomial a 1 * g

def row (m : MonomialOrder V) (w : V → ℕ) (I : Ideal (MvPolynomial V k))
    (B : ℕ) (q : MvPolynomial V k) : Prop :=
  ∃ g a, slice w I B g ∧ m.Monic g ∧ q = shift a g

noncomputable def tip (m : MonomialOrder V) (p : MvPolynomial V k) := m.toSyn (m.degree p)

/-- All expressions using rows with a prescribed restriction on their leads. -/
noncomputable def reps (m : MonomialOrder V) (w : V → ℕ) (I : Ideal (MvPolynomial V k))
    (B : ℕ) (r : m.syn → Prop) : Submodule k (MvPolynomial V k) :=
  Submodule.span k {q | row m w I B q ∧ r (tip m q)}

variable {p q g : MvPolynomial V k} {a b : V →₀ ℕ} {r s : m.syn → Prop}

theorem reps_mono (h : ∀ u, r u → s u) :
    reps m w I B r ≤ reps m w I B s :=
  Submodule.span_mono fun _ hq => ⟨hq.1, h _ hq.2⟩

theorem row.mem (hq : row m w I B q) (h : r (tip m q)) : q ∈ reps m w I B r :=
  Submodule.subset_span ⟨hq,h⟩

theorem shift_monic (hg : m.Monic g) (a : V →₀ ℕ) : m.Monic (shift a g) :=
  (monic_monomial_one (m := m)).mul hg

theorem row.monic (hq : row m w I B q) : m.Monic q := by
  obtain ⟨g,a,_,hg,rfl⟩ := hq
  exact shift_monic hg _

theorem shift_deg (hg : m.Monic g) (a : V →₀ ℕ) :
    m.degree (shift a g) = a + m.degree g := by
  classical
  unfold shift
  rw [degree_mul (monic_monomial_one (m := m)).ne_zero hg.ne_zero, degree_monomial, if_neg one_ne_zero]

theorem shift_shift (g : MvPolynomial V k) (a b : V →₀ ℕ) :
    shift a (shift b g) = shift (a+b) g := by
  classical
  unfold shift
  rw [← mul_assoc, monomial_mul, one_mul]

theorem row.shifting (hq : row m w I B q) (a : V →₀ ℕ) : row m w I B (shift a q) := by
  obtain ⟨g,b,hs,hg,rfl⟩ := hq
  exact ⟨g,a+b,hs,hg,shift_shift g a b⟩

theorem shift_reps (hp : p ∈ reps m w I B r) (a : V →₀ ℕ)
    (hrs : ∀ x, r x → s (m.toSyn a + x)) : shift a p ∈ reps m w I B s := by
  induction hp using Submodule.span_induction with
  | mem q h =>
    have hq : row m w I B q := h.1
    apply (hq.shifting a).mem
    rw [tip, shift_deg hq.monic, map_add]
    exact hrs _ h.2
  | zero => simp [shift]
  | add x y _ _ hx hy =>
    rw [shift,mul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [shift,mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

theorem homogeneous_shift (hs : slice w I B g) (hg : m.Monic g) (a : V →₀ ℕ) :
    shift a g ∈ I ∧ IsWeightedHomogeneous w (shift a g)
      (Finsupp.weight w (a + m.degree g)) := by
  obtain ⟨hi,t,_,ht⟩ := hs
  refine ⟨I.mul_mem_left _ hi, ?_⟩
  rw [map_add, ht (coeff_degree_ne_zero_iff.mpr hg.ne_zero)]
  exact (isWeightedHomogeneous_monomial _ _ _ rfl).mul ht

theorem cancel_top (hd : m.degree q = m.degree p) (hc : m.leadingCoeff q = m.leadingCoeff p)
    (hne : p - q ≠ 0) : tip m (p - q) < tip m p := by
  have hle := MonomialOrder.degree_sub_le (m := m) (f := p) (g := q)
  rw [hd, max_self] at hle
  apply lt_of_le_of_ne hle
  intro he
  have hz : coeff (m.degree (p-q)) (p-q) ≠ 0 := coeff_degree_ne_zero_iff.mpr hne
  unfold MonomialOrder.leadingCoeff at hc
  rw [hd] at hc
  rw [m.toSyn.injective he, coeff_sub, hc, sub_self] at hz
  exact hz rfl

/-- Within twice the bound, the test lets us reduce the leading term
without increasing weight. Well-founded induction handles the remainder. -/
theorem reduce_small (hst : stable m w I B) (hp : slice w I (2*B) p) :
    p ∈ reps m w I B (· ≤ tip m p) := by
  suffices h : ∀ u : m.syn, ∀ q, tip m q = u → slice w I (2*B) q →
      q ∈ reps m w I B (· ≤ u) from h _ p rfl hp
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro q hu hq
    subst u
    by_cases hn : q = 0
    · rw [hn]
      exact Submodule.zero_mem _
    obtain ⟨g,hs,hg,hdiv⟩ := hst q hq hn
    let a := m.degree q - m.degree g
    let z := shift a g
    have ha : a + m.degree g = m.degree q := tsub_add_cancel_of_le hdiv
    have hz : row m w I B z := ⟨g,a,hs,hg,rfl⟩
    have hd : m.degree z = m.degree q := (shift_deg hg a).trans ha
    let v := C (m.leadingCoeff q) * z
    have hv : v ∈ reps m w I B (· ≤ tip m q) := by
      rw [show v = m.leadingCoeff q • z from (smul_eq_C_mul ..).symm]
      exact Submodule.smul_mem _ _ (hz.mem (by simp [tip, hd]))
    have hc : m.leadingCoeff q ≠ 0 := leadingCoeff_ne_zero_iff.mpr hn
    have hved : m.degree v = m.degree q := by
      unfold v
      rw [degree_mul (C_ne_zero.mpr hc) hz.monic.ne_zero, degree_C, zero_add, hd]
    have hvec : m.leadingCoeff v = m.leadingCoeff q := by
      unfold v
      rw [leadingCoeff_mul, leadingCoeff_C, hz.monic.leadingCoeff_eq_one, mul_one]
    by_cases he : q - v = 0
    · simpa only [← sub_eq_zero.mp he] using hv
    have lt := cancel_top hved hvec he
    have hsub : slice w I (2*B) (q-v) := by
      obtain ⟨hqi,t,ht,hqt⟩ := hq
      obtain ⟨hzI,hzh⟩ := homogeneous_shift hs hg a
      rw [ha, hqt (coeff_degree_ne_zero_iff.mpr hn)] at hzh
      exact ⟨I.sub_mem hqi (I.mul_mem_left _ hzI), t, ht, hqt.sub (hzh.C_mul _)⟩
    have hr := ih _ lt _ rfl hsub
    have hr' : q-v ∈ reps m w I B (· ≤ tip m q) :=
      reps_mono (fun _ h => le_trans h lt.le) hr
    simpa only [sub_add_cancel] using Submodule.add_mem _ hr' hv

theorem weight_bound (hs : slice w I B g) (hg : m.Monic g) :
    Finsupp.weight w (m.degree g) ≤ B := by
  obtain ⟨_,t,ht,hw⟩ := hs
  exact (hw (coeff_degree_ne_zero_iff.mpr hg.ne_zero)).le.trans ht

theorem weight_mono {u v : V →₀ ℕ} (h : u ≤ v) (w : V → ℕ) :
    Finsupp.weight w u ≤ Finsupp.weight w v := by
  obtain ⟨a,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact Nat.le_add_right _ _

/-- A cancellation at the lcm has weight at most 2B, so it can already
be written with rows strictly below the lcm. -/
theorem lcm_cancel (hst : stable m w I B) (hp : slice w I B p) (hm : m.Monic p)
    (hq : slice w I B q) (hn : m.Monic q)
    (u : V →₀ ℕ) (hu : u = m.degree p ⊔ m.degree q) :
    shift (u - m.degree p) p - shift (u - m.degree q) q ∈
      reps m w I B (· < m.toSyn u) := by
  have h1 : u - m.degree p + m.degree p = u :=
    tsub_add_cancel_of_le (by rw [hu]; exact le_sup_left)
  have h2 : u - m.degree q + m.degree q = u :=
    tsub_add_cancel_of_le (by rw [hu]; exact le_sup_right)
  have hw : Finsupp.weight w u ≤ 2 * B := by
    have h : u ≤ m.degree p + m.degree q := by
      rw [hu]
      exact sup_le le_self_add le_add_self
    apply (weight_mono h w).trans
    rw [map_add, two_mul]
    exact Nat.add_le_add (weight_bound hp hm) (weight_bound hq hn)
  obtain ⟨hi,hw1⟩ := homogeneous_shift hp hm (u - m.degree p)
  obtain ⟨hj,hw2⟩ := homogeneous_shift hq hn (u - m.degree q)
  rw [h1] at hw1
  rw [h2] at hw2
  have hs := reduce_small hst ⟨I.sub_mem hi hj, _, hw, hw1.sub hw2⟩
  by_cases he : shift (u - m.degree p) p - shift (u - m.degree q) q = 0
  · rw [he]
    exact Submodule.zero_mem _
  have lt := cancel_top (m := m) (by rw [shift_deg hn, shift_deg hm, h1, h2])
    (by rw [(shift_monic hn _).leadingCoeff_eq_one, (shift_monic hm _).leadingCoeff_eq_one]) he
  rw [show tip m (shift (u - m.degree p) p) = m.toSyn u by rw [tip, shift_deg hm, h1]] at lt
  exact reps_mono (fun _ h => lt_of_le_of_lt h lt) hs

/-- Move the preceding cancellation from the lcm to any common multiple. -/
theorem row_cancel (hst : stable m w I B) (hp : row m w I B p)
    (hq : row m w I B q) (he : tip m p = tip m q) :
    p - q ∈ reps m w I B (· < tip m p) := by
  obtain ⟨g,a,hs,hg,rfl⟩ := hp
  obtain ⟨f,b,ht,hf,rfl⟩ := hq
  have e := m.toSyn.injective he
  rw [shift_deg hg, shift_deg hf] at e
  let u := m.degree g ⊔ m.degree f
  let v := a + m.degree g
  have hu : u ≤ v := sup_le le_add_self (by unfold v; rw [e]; exact le_add_self)
  have huv : v - u + u = v := tsub_add_cancel_of_le hu
  have ha : v - u + (u - m.degree g) = a := by
    apply add_right_cancel (b := m.degree g)
    rw [add_assoc, tsub_add_cancel_of_le (show m.degree g ≤ u from le_sup_left), huv]
  have hb : v - u + (u - m.degree f) = b := by
    apply add_right_cancel (b := m.degree f)
    rw [add_assoc, tsub_add_cancel_of_le (show m.degree f ≤ u from le_sup_right), huv]
    exact e
  have hz : shift (v-u) (shift (u - m.degree g) g - shift (u - m.degree f) f) ∈
      reps m w I B (· < m.toSyn v) := by
    apply shift_reps (lcm_cancel hst hs hg ht hf u rfl)
    intro x hx
    have h := add_lt_add_right hx (m.toSyn (v - u))
    rwa [← map_add, huv] at h
  have hshift (a : V →₀ ℕ) (p q : MvPolynomial V k) :
      shift a (p-q) = shift a p - shift a q := mul_sub ..
  rw [hshift, shift_shift, shift_shift, ha, hb] at hz
  rw [tip, shift_deg hg]
  exact hz

/-- Although a span is defined without a chosen expression, each of
its nonzero elements uses only finitely many rows, with a largest tip. -/
theorem reps_bound (hp : p ∈ reps m w I B r) :
    p = 0 ∨ ∃ u, r u ∧ p ∈ reps m w I B (· ≤ u) := by
  induction hp using Submodule.span_induction with
  | mem x h =>
    have hx : row m w I B x := h.1
    exact .inr ⟨_, h.2, hx.mem le_rfl⟩
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | ⟨u,hu,hx⟩
    · simpa only [zero_add]
    rcases hy with rfl | ⟨v,hv,hy⟩
    · rw [add_zero]
      exact .inr ⟨u,hu,hx⟩
    rcases le_total u v with h | h
    · exact .inr ⟨v,hv, Submodule.add_mem _ (reps_mono (fun _ e => le_trans e h) hx) hy⟩
    · exact .inr ⟨u,hu, Submodule.add_mem _ hx (reps_mono (fun _ e => le_trans e h) hy)⟩
  | smul c x _ hx =>
    rcases hx with rfl | ⟨u,hu,hx⟩
    · exact .inl (smul_zero _)
    exact .inr ⟨u,hu, Submodule.smul_mem _ _ hx⟩

/-- If all top coefficients in an expression cancel, the rows of that
height can all be removed. Subtract the same monic pivot from each. -/
theorem drop_top (hst : stable m w I B) {u : m.syn} (hp : p ∈ reps m w I B (· ≤ u))
    (hlt : tip m p < u) : p ∈ reps m w I B (· < u) := by
  by_cases h : ∃ q, row m w I B q ∧ tip m q = u
  · obtain ⟨q,hq,rfl⟩ := h
    have haux : p - coeff (m.degree q) p • q ∈ reps m w I B (· < tip m q) := by
      clear hlt
      induction hp using Submodule.span_induction with
      | mem x hx =>
        have hr : row m w I B x := hx.1
        rcases lt_or_eq_of_le (show tip m x ≤ tip m q from hx.2) with h | h
        · rw [coeff_eq_zero_of_lt h, zero_smul, sub_zero]
          exact hr.mem h
        · rw [← show m.degree x = m.degree q from m.toSyn.injective h,
            hr.monic.coeff_degree, one_smul, ← h]
          exact row_cancel hst hr hq h
      | zero => simp
      | add x y _ _ hx hy =>
        rw [coeff_add, add_smul, add_sub_add_comm]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [coeff_smul, smul_assoc, ← smul_sub]
        exact Submodule.smul_mem _ _ hx
    rwa [coeff_eq_zero_of_lt hlt, zero_smul, sub_zero] at haux
  · refine Submodule.span_mono ?_ hp
    intro x hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 (fun he => h ⟨x,hx.1,he⟩)⟩

/-- The finite test implies the full standard representation property. -/
theorem standard_rep (hst : stable m w I B) (hp : p ∈ reps m w I B (fun _ => True)) :
    p ∈ reps m w I B (· ≤ tip m p) := by
  rcases reps_bound hp with he | ⟨u,_,h⟩
  · rw [he]
    exact Submodule.zero_mem _
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    rcases le_or_gt u (tip m p) with hle | hlt
    · exact reps_mono (fun _ e => le_trans e hle) h
    rcases reps_bound (drop_top hst h hlt) with he | ⟨v,hv,h'⟩
    · rw [he]
      exact Submodule.zero_mem _
    exact ih v hv h'

theorem reps_mul (hp : p ∈ reps m w I B (fun _ => True)) (q : MvPolynomial V k) :
    q * p ∈ reps m w I B (fun _ => True) := by
  rw [q.as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have he : monomial a (coeff a q) * p = coeff a q • shift a p := by
    rw [shift, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.smul_mem _ _ (shift_reps hp a (fun _ _ => trivial))

theorem slice.mem (hp : slice w I B p) (hst : stable m w I B) :
    p ∈ reps m w I B (fun _ => True) :=
  reps_mono (fun _ _ => trivial) (reduce_small hst (hp.mono (by omega)))

/-- Over an infinite field vanishing on the image is exactly the kernel
test. A positive degree form already vanishes at the zero tuple, so no
equations at all need to be tested on the base locus. -/
theorem vanishes [Infinite k] {U : Type} (f : V → MvPolynomial U k)
    {t : ℕ} (ht : 0 < t) (hp : p.IsHomogeneous t) :
    aeval f p = 0 ↔ ∀ x : U → k, (∃ i, eval x (f i) ≠ 0) →
      eval (fun i => eval x (f i)) p = 0 := by
  have ev (x : U → k) : eval x (aeval f p) = eval (fun i => eval x (f i)) p :=
    comp_aeval_apply f (aeval x) p
  constructor
  · intro h x _
    rw [← ev, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ev]
    by_cases ne : ∃ i, eval x (f i) ≠ 0
    · exact h _ ne
    push Not at ne
    rw [show (fun i => eval x (f i)) = 0 from funext ne, eval_zero]
    exact hp.coeff_eq_zero (by rw [map_zero]; exact ht.ne)

theorem scale_forms {U : Type} (f : V → MvPolynomial U k) (z : MvPolynomial U k)
    {t : ℕ} (hp : p.IsHomogeneous t) :
    aeval (fun i => z * f i) p = z^t * aeval f p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ht : a.degree = t := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp ha)
  rw [aeval_monomial, aeval_monomial]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul, show (a.prod fun _ j => z ^ j) = z^t by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, ht]]
  ring

variable {n N d D t : ℕ}

def src (N : ℕ) (i : Fin (n+1)) : Vars n N := toLex (Sum.inl i)
def tgt (n : ℕ) (j : Fin (N+1)) : Vars n N := toLex (Sum.inr j)

theorem src_inj : Function.Injective (@src n N) :=
  fun _ _ h => Sum.inl.inj (toLex.injective h)

theorem tgt_inj : Function.Injective (@tgt N n) :=
  fun _ _ h => Sum.inr.inj (toLex.injective h)

theorem weights_pos (i : Vars n N) : weights n N (d+1) i ≠ 0 := by
  unfold weights
  cases ofLex i <;> simp

theorem src_hom {f : MvPolynomial (Fin (n+1)) k} (hf : f.IsHomogeneous t) :
    IsWeightedHomogeneous (weights n N D) (rename (src N) f) t := by
  classical
  intro a ha
  have h := mem_support_iff.mpr ha
  rw [support_rename_of_injective src_inj] at h
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj src_inj]
  exact hf (mem_support_iff.mp hb)

theorem tgt_weight (a : Fin (N+1) →₀ ℕ) :
    Finsupp.weight (weights n N D) (a.mapDomain (tgt n)) = D * a.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj tgt_inj]
  change (a.sum fun _ i => i • D) = D * a.degree
  simp only [Finsupp.sum, Finsupp.degree_apply, smul_eq_mul, Finset.sum_mul, mul_comm D]

variable {f : Fin (N+1) → MvPolynomial (Fin (n+1)) k} {c : ℕ}

theorem graph_equation (hf : ∀ i, (f i).IsHomogeneous d) (hc : 0 < c) (i : Fin (N+1)) :
    slice (weights n N (d+1)) (graph f) ((d+1)*c)
      (X (tgt n i) - rename (src N) (X 0 * f i)) := by
  constructor
  · unfold graph
    rw [RingHom.mem_ker]
    change aeval (fun j : Vars n N => Sum.elim X (fun l => X 0 * f l) (ofLex j)) _ = 0
    rw [map_sub, aeval_X, aeval_rename]
    change X 0 * f i - aeval X (X 0 * f i) = 0
    rw [aeval_X_left_apply, sub_self]
  · have h : (X 0 * f i).IsHomogeneous (d+1) := by
      rw [add_comm d 1]
      exact (isHomogeneous_X _ _).mul (hf i)
    refine ⟨d+1,Nat.le_mul_of_pos_right _ hc, ?_⟩
    exact (isWeightedHomogeneous_X k (weights n N (d+1)) (tgt n i)).sub (src_hom h)

/-- The basic graph equations generate the differences between target
polynomials and their substitutions. No saturation or division on the
base locus is used. -/
theorem graph_rep (hf : ∀ i, (f i).IsHomogeneous d) (hc : 0 < c)
    (hs : stop d f c) (p : MvPolynomial (Fin (N+1)) k) :
    rename (tgt n) p - rename (src N) (aeval (fun i => X 0 * f i) p) ∈
      reps lex (weights n N (d+1)) (graph f) ((d+1)*c) (fun _ => True) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | mul_X p i hp =>
    have he := (graph_equation hf hc i).mem (show stable _ _ _ _ from hs)
    have hh := Submodule.add_mem _ (reps_mul hp (X (tgt n i)))
      (reps_mul he (rename (src N) (aeval (fun i => X 0 * f i) p)))
    rw [map_mul, rename_X, map_mul, aeval_X, map_mul]
    convert hh using 1
    ring

theorem graph_zero {p : MvPolynomial (Fin (N+1)) k}
    (hp : p.IsHomogeneous t) : rename (tgt n) p ∈ graph f ↔ aeval f p = 0 := by
  unfold graph
  rw [RingHom.mem_ker]
  change aeval (fun i : Vars n N => Sum.elim X (fun j => X 0 * f j) (ofLex i))
    (rename (tgt n) p) = 0 ↔ _
  rw [aeval_rename]
  change aeval (fun i => X 0 * f i) p = 0 ↔ _
  rw [scale_forms _ _ hp, mul_eq_zero, or_iff_right (pow_ne_zero t (X_ne_zero 0))]

/-- An exponent with no source variables. -/
def pureY (a : Vars n N →₀ ℕ) : Prop := ∀ i, a (src N i) = 0

theorem pureY.down {a b : Vars n N →₀ ℕ} (hb : pureY b) (hle : a ≼[lex] b) :
    pureY a := by
  rcases lt_or_eq_of_le hle with h | h
  · obtain ⟨v,hv,hlt⟩ := Finsupp.Lex.lt_iff.mp (lex_lt_iff.mp h)
    obtain ⟨v,rfl⟩ := toLex.surjective v
    cases v with
    | inl i =>
      change a (src N i) < b (src N i) at hlt
      rw [hb i] at hlt
      exact False.elim ((Nat.not_lt_zero _) hlt)
    | inr j =>
      intro i
      exact (hv _ (Sum.Lex.inl_lt_inr i j)).trans (hb i)
  · rwa [lex.toSyn.injective h]

theorem target_tip (p : MvPolynomial (Fin (N+1)) k) :
    pureY (lex.degree (rename (tgt n) p)) := by
  classical
  by_cases h : rename (tgt n) p = 0
  · rw [h,degree_zero]
    exact fun _ => rfl
  have hl := degree_mem_support (m := lex) h
  rw [support_rename_of_injective tgt_inj] at hl
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp hl
  rw [← he]
  intro i
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j,hj⟩
  exact Sum.inr_ne_inl (toLex.injective hj)

theorem target_only {g : MvPolynomial (Vars n N) k} (hg : pureY (lex.degree g)) :
    rename (tgt n) (killCompl tgt_inj g) = g := by
  classical
  rw [g.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hy := hg.down (le_degree ha)
  have hs : ↑a.support ⊆ Set.range (tgt n : Fin (N+1) → Vars n N) := by
    intro v hv
    obtain ⟨v,rfl⟩ := toLex.surjective v
    cases v with
    | inl i => exact False.elim ((Finsupp.mem_support_iff.mp hv) (hy i))
    | inr j => exact ⟨j,rfl⟩
  rw [killCompl_monomial_eq_monomial_comapDomain_of_subset _ _ hs, rename_monomial,
      Finsupp.mapDomain_comapDomain _ tgt_inj _ hs]

theorem target_slice {p : MvPolynomial (Fin (N+1)) k}
    (hs : slice (weights n N (d+1)) (graph f) ((d+1)*c) (rename (tgt n) p))
    (hne : p ≠ 0) :
    aeval f p = 0 ∧ ∃ s : ℕ, 0 < s ∧ s ≤ c ∧ p.IsHomogeneous s := by
  obtain ⟨hI,t,ht,hs⟩ := hs
  have hdeg (a : Fin (N+1) →₀ ℕ) (ha : coeff a p ≠ 0) : (d+1)*a.degree = t := by
    rw [← tgt_weight (n := n)]
    apply hs
    rwa [coeff_rename_mapDomain _ tgt_inj]
  obtain ⟨a,ha⟩ := exists_coeff_ne_zero hne
  have hh : p.IsHomogeneous a.degree := by
    intro b hb
    rw [← show Finsupp.degree b = Finsupp.weight (1 : Fin (N+1) → ℕ) b from
      by rw [Finsupp.degree_eq_weight_one]; rfl]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) ((hdeg b hb).trans (hdeg a ha).symm)
  have he := (graph_zero hh).mp hI
  refine ⟨he, a.degree, ?_, Nat.le_of_mul_le_mul_left ((hdeg a ha).le.trans ht)
    (Nat.succ_pos d), hh⟩
  by_contra! hx
  have h0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero (hh.totalDegree_le.trans hx)
  have hp := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [hp,aeval_C,algebraMap_eq] at he
  have hz : coeff 0 p = 0 := Classical.byContradiction fun h => C_ne_zero.mpr h he
  rw [hz, map_zero] at hp
  exact hne hp

/-- Project a bounded representation to the target ring. Each individual
generator appearing in it has pure target lead and hence only target terms. -/
theorem project_rows {p : MvPolynomial (Vars n N) k} {y : Vars n N →₀ ℕ}
    (hy : pureY y)
    (hp : p ∈ reps lex (weights n N (d+1)) (graph f) ((d+1)*c) (· ≤ lex.toSyn y)) :
    killCompl tgt_inj p ∈ Ideal.span {q | aeval f q = 0 ∧
      ∃ s : ℕ, 0 < s ∧ s ≤ c ∧ q.IsHomogeneous s} := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨⟨g,a,hs,hg,rfl⟩,hle⟩ := hq
    have hle' : lex.degree g ≼[lex] y := by
      apply le_trans _ hle
      rw [tip, shift_deg hg]
      exact lex.toSyn_monotone le_add_self
    have h := target_only (hy.down hle')
    have hn : killCompl tgt_inj g ≠ 0 := by
      intro hz
      rw [hz,map_zero] at h
      exact hg.ne_zero h.symm
    rw [shift, map_mul]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    apply target_slice (d := d) _ hn
    rwa [h]
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hx

theorem enough_of_stop (hf : ∀ i, (f i).IsHomogeneous d) (hc : 0 < c)
    (hs : stop d f c) : enough f c := by
  intro t _ p hh hz
  have h := graph_rep hf hc hs p
  rw [scale_forms _ _ hh, hz, mul_zero, map_zero, sub_zero] at h
  have hr := standard_rep (show stable _ _ _ _ from hs) h
  have hp := project_rows (target_tip p) hr
  rwa [killCompl_rename_app] at hp

theorem enough.mono {b : ℕ} (h : enough f b) (hbc : b ≤ c) : enough f c := by
  intro t ht p hh he
  refine Ideal.span_mono ?_ (h t ht p hh he)
  rintro q ⟨hz,s,hs,hle,hq⟩
  exact ⟨hz,s,hs,hle.trans hbc,hq⟩

end OMA.S_mo_69777

open OMA.S_mo_69777

theorem OMA.solution : type_of% @OMA.S_mo_69777.main := by
  intro n N d
  refine ⟨barrier_exists _ _, ?_⟩
  intro k _ _ f hf
  refine ⟨fun _ ht _ hp => vanishes f ht hp, fun _ hc hs => enough_of_stop hf hc hs, ?_⟩
  intro L hL
  obtain ⟨i,hi,hs⟩ := find_stop (weights_pos (d := d)) hL MonomialOrder.lex (graph f)
  have h : enough f (2^i) := enough_of_stop hf (by positivity) hs
  exact ⟨⟨i,hi,hs⟩, h.mono (Nat.pow_le_pow_right (by decide) hi.le)⟩

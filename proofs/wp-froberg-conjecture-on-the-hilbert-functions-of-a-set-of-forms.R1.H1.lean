import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1

-- Credit: @longvvy
/-!
# Fröberg's conjecture in two and three variables

The determinant argument follows D. Anick, Thin algebras of embedding dimension
three, J. Algebra 100 (1986), 235–259, especially Theorem 4.5. We encode the
ternary matching by row widths. In degree j the cell (p,y) represents
X^y Y^(p-y) Z^(j-p). A row of width A p contains the cells with y < A p.

We work in one output degree at a time. The nonvanishing of countably many
polynomial determinants ensures that one tuple realizes all the required ranks
in every degree, including those of the shorter tuples used in the induction.
-/

open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

open MvPolynomial Finset

namespace FrobergMatching

variable {I Q : Type} [Fintype I] [LinearOrder I] [LinearOrder Q]

/-- A selected minor has one variable for each allowed entry. Columns are
ordered by matching time, and rows are indexed by their matched columns.
The label can include the generator index as its first lexicographic key. -/
structure Matching (I Q : Type) [LinearOrder I] [LinearOrder Q] where
  allowed : I → I → Prop
  label : I → I → Q
  diagonal : ∀ i, allowed i i
  distinct : ∀ i j, allowed i j → label i j = label i i → j = i
  greedy : ∀ i j, allowed i j → label i i < label i j → j < i ∧ label j j ≤ label i i

namespace Matching

variable (A : Matching I Q)

noncomputable def powers (σ : Equiv.Perm I) : Q →₀ ℕ :=
  ∑ i, Finsupp.single (A.label i (σ i)) 1

/-- The chosen term is the only permutation term with its monomial. -/
theorem unique_term (σ : Equiv.Perm I) (hσ : ∀ i, A.allowed i (σ i))
    (he : A.powers σ = A.powers 1) : σ = 1 := by
  classical
  by_contra hn
  let S := univ.filter fun i => σ i ≠ i
  have hm : ∀ i, i ∈ S ↔ σ i ≠ i := by simp [S]
  have hs : S.Nonempty := by
    by_contra hem
    exact hn (Equiv.ext fun i => by
      change σ i = i
      exact by_contra fun h => hem ⟨i, (hm i).mpr h⟩)
  obtain ⟨i, hi, hmin⟩ := exists_min_image S (fun k => toLex (A.label k k, k)) hs
  simp only [Prod.Lex.toLex_le_toLex] at hmin
  have hmove := (hm i).mp hi
  have hne : A.label i (σ i) ≠ A.label i i :=
    fun h => hmove (A.distinct i (σ i) (hσ i) h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let q := A.label i (σ i)
    have heq := DFunLike.congr_fun he q
    simp only [powers, Finsupp.finsetSum_apply, Equiv.Perm.one_apply] at heq
    apply (ne_of_lt _ ) heq.symm
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hk : σ k = k
      · rw [hk]
      have hq : A.label k k ≠ q := by
        have hle : A.label i i ≤ A.label k k :=
          (hmin k ((hm k).mpr hk)).elim le_of_lt (fun h => h.1.le)
        exact (lt_of_lt_of_le hlt hle).ne'
      rw [Finsupp.single_apply, if_neg hq]
      exact Nat.zero_le _
    · exact ⟨i, mem_univ _, by simp [q, Ne.symm hne]⟩
  · obtain ⟨hj, hle⟩ := A.greedy i (σ i) (hσ i) hgt
    have hmem : σ i ∈ S := (hm _).mpr (fun h => hmove (σ.injective h))
    exact (hmin _ hmem).elim (not_lt.mpr hle) fun h => (not_le.mpr hj) h.2

noncomputable def minor : Matrix I I (MvPolynomial Q ℂ) := by
  classical
  exact Matrix.of fun j i => if A.allowed i j then X (A.label i j) else 0

theorem term (σ : Equiv.Perm I) (h : ∀ i, A.allowed i (σ i)) :
    ∏ i, A.minor (σ i) i = monomial (A.powers σ) 1 := by
  classical
  unfold powers
  rw [monomial_sum_one]
  exact prod_congr rfl fun i _ => by simp [minor, h i, X]

theorem det_coeff : coeff (A.powers 1) A.minor.det = 1 := by
  classical
  rw [Matrix.det_apply, coeff_sum, sum_eq_single (1 : Equiv.Perm I)]
  · rw [A.term 1 A.diagonal]
    simp
  · intro σ _ hne
    by_cases h : ∀ i, A.allowed i (σ i)
    · rw [A.term σ h, coeff_smul, coeff_monomial, if_neg (mt (A.unique_term σ h) hne),
        smul_zero]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [minor, hi]), smul_zero, coeff_zero]
  · simp

theorem det_ne_zero : A.minor.det ≠ 0 := by
  intro he
  have hc := A.det_coeff
  rw [he, coeff_zero] at hc
  exact zero_ne_one hc

end Matching

/-- One complex specialization works for a finite family of minors of
different sizes, with shared coefficient labels. -/
theorem simultaneous {D : Type} (s : Finset D) {J : D → Type} [∀ d, Fintype (J d)]
    [∀ d, LinearOrder (J d)] (A : ∀ d, Matching (J d) Q) :
    ∃ x : Q → ℂ, ∀ d ∈ s, ((A d).minor.map (eval x)).det ≠ 0 := by
  classical
  have hp : ∏ d ∈ s, (A d).minor.det ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ => (A d).det_ne_zero
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro x
  obtain ⟨d, hd, he⟩ := h x
  rw [map_zero, map_prod]
  apply prod_eq_zero hd
  rw [RingHom.map_det]
  exact he

variable {n r : ℕ}

abbrev Exp (n : ℕ) := Fin n →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Coefficient labels are shared by all the graded components. -/
noncomputable def form (d : Fin r → ℕ) (key : Fin r → Exp n → Q)
    (x : Q → ℂ) (k : Fin r) : Poly n :=
  ∑ u ∈ Finset.finsuppAntidiag univ (d k), monomial u (x (key k u))

omit [LinearOrder Q] in
theorem form_hom (d : Fin r → ℕ) (key : Fin r → Exp n → Q) (x : Q → ℂ) (k : Fin r) :
    (form d key x k).IsHomogeneous (d k) := by
  apply (mem_homogeneousSubmodule _ _).mp
  apply Submodule.sum_mem
  intro u hu
  apply (mem_homogeneousSubmodule _ _).mpr
  exact isHomogeneous_monomial _ (by
    simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hu)

omit [LinearOrder Q] in
theorem form_coeff (d : Fin r → ℕ) (key : Fin r → Exp n → Q) (x : Q → ℂ)
    (k : Fin r) (u : Exp n) (hu : u.degree = d k) :
    coeff u (form d key x k) = x (key k u) := by
  unfold form
  rw [coeff_sum, sum_eq_single u]
  · simp
  · intro v _ hv
    rw [coeff_monomial, if_neg hv]
  · simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] at hu ⊢
    exact fun h => (h hu).elim

/-- The selected columns are multiples of the listed generators.
The selected rows are monomials of the output degree. -/
structure Selection (d : Fin r → ℕ) (key : Fin r → Exp n → Q)
    (j : ℕ) (I : Type) [LinearOrder I] extends Matching I Q where
  gen : I → Fin r
  src : I → Exp n
  dst : I → Exp n
  src_deg : ∀ i, (src i).degree + d (gen i) = j
  dst_deg : ∀ i, (dst i).degree = j
  allowed_iff : ∀ i k, allowed i k ↔ src i ≤ dst k
  label_eq : ∀ i k, src i ≤ dst k → label i k = key (gen i) (dst k - src i)

noncomputable def piece (f : Fin r → Poly n) (j : ℕ) : Submodule ℂ (Poly n) :=
  (Ideal.span (Set.range f)).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ j

theorem rank_bound {d : Fin r → ℕ} {key : Fin r → Exp n → Q}
    {j : ℕ} (A : Selection d key j I) (x : Q → ℂ)
    (hx : (A.minor.map (eval x)).det ≠ 0) :
    Fintype.card I ≤ Module.finrank ℂ (piece (form d key x) j) := by
  classical
  let V := piece (form d key x) j
  have hi : V ≤ homogeneousSubmodule (Fin n) ℂ j := inf_le_right
  let : Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ j) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ j)
  let : Module.Finite ℂ V := Module.Finite.of_injective
    (Submodule.inclusion hi) (Submodule.inclusion_injective hi)
  let p : I → V := fun i =>
    ⟨monomial (A.src i) 1 * form d key x (A.gen i), by
      refine ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨A.gen i, rfl⟩), ?_⟩
      apply (mem_homogeneousSubmodule _ _).mpr
      have h := (isHomogeneous_monomial (d := A.src i) (1 : ℂ) rfl).mul
        (form_hom d key x (A.gen i))
      rwa [A.src_deg i] at h⟩
  let L : V →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi fun k => (lcoeff ℂ (A.dst k)).comp V.subtype
  have he : L ∘ p = (A.minor.map (eval x)).col := by
    funext i k
    change coeff (A.dst k) (monomial (A.src i) 1 * form d key x (A.gen i)) =
      eval x (A.minor k i)
    rw [coeff_monomial_mul']
    by_cases h : A.src i ≤ A.dst k
    · have hd : (A.dst k - A.src i).degree = d (A.gen i) := by
        have hh := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
        rw [map_add, A.dst_deg] at hh
        have := A.src_deg i
        omega
      simp [h, form_coeff d key x _ _ hd, Matching.minor, A.allowed_iff, A.label_eq i k h]
    · simp [h, Matching.minor, A.allowed_iff]
  have hl : LinearIndependent ℂ p := by
    apply LinearIndependent.of_comp L
    rw [he]
    exact Matrix.linearIndependent_cols_of_det_ne_zero hx
  exact hl.fintype_card_le_finrank

/-- A finite collection of greedy matchings supplies simultaneous lower
bounds on ideal dimensions, hence upper bounds on quotient dimensions. -/
theorem simultaneous_rank {d : Fin r → ℕ} {key : Fin r → Exp n → Q}
    (s : Finset ℕ) {J : ℕ → Type} [∀ j, Fintype (J j)] [∀ j, LinearOrder (J j)]
    (A : ∀ j, Selection d key j (J j)) :
    ∃ f : Fin r → Poly n, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j ∈ s, Fintype.card (J j) ≤ Module.finrank ℂ (piece f j) := by
  obtain ⟨x, hx⟩ := simultaneous s (fun j => (A j).toMatching)
  exact ⟨form d key x, form_hom d key x, fun j hj => rank_bound (A j) x (hx j hj)⟩

/-- This is definitionally the Hilbert function used in the statement. -/
noncomputable def quotientDim (f : Fin r → Poly n) (j : ℕ) : ℤ :=
  (Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) : ℤ) -
    Module.finrank ℂ (piece f j)

theorem vanishing {f : Fin r → Poly n} {m j : ℕ} (hm : quotientDim f m ≤ 0)
    (hj : m ≤ j) : quotientDim f j = 0 := by
  let : Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ m)
  have he : piece f m = homogeneousSubmodule (Fin n) ℂ m := by
    apply Submodule.eq_of_le_of_finrank_le (show piece f m ≤ _ from inf_le_right)
    unfold quotientDim at hm
    exact Int.ofNat_le.mp (sub_nonpos.mp hm)
  let B := (Ideal.span (Set.range f)).restrictScalars ℂ
  have hB : homogeneousSubmodule (Fin n) ℂ m ≤ B := he ▸
    (show piece f m ≤ B from inf_le_left)
  have htop : homogeneousSubmodule (Fin n) ℂ j ≤ B := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow]
    exact Submodule.mul_le.mpr fun a ha b _ =>
      Ideal.mul_mem_right b (Ideal.span (Set.range f)) (hB ha)
  unfold quotientDim piece
  rw [inf_of_le_right htop, sub_self]

/-- Only degrees through the first zero need minors. No assumptions about
the forms in higher degrees are required. -/
theorem finite_upper {d : Fin r → ℕ} {key : Fin r → Exp n → Q}
    (b : ℕ → ℤ) (m : ℕ) (hb : ∀ j ≥ m, b j = 0)
    {J : Fin (m + 1) → Type} [∀ j, Fintype (J j)] [∀ j, LinearOrder (J j)]
    (A : ∀ j, Selection d key j.val (J j))
    (size : ∀ j : Fin (m + 1),
      (Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j.val) : ℤ) -
        Fintype.card (J j) ≤ b j.val) :
    ∃ f : Fin r → Poly n, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j, quotientDim f j ≤ b j := by
  obtain ⟨x, hx⟩ := simultaneous univ (fun j => (A j).toMatching)
  refine ⟨form d key x, form_hom d key x, ?_⟩
  have hlow : ∀ j ≤ m, quotientDim (form d key x) j ≤ b j := by
    intro j hj
    let t : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hr := rank_bound (A t) x (hx t (mem_univ t))
    exact le_trans (sub_le_sub_left (Int.ofNat_le.mpr hr) _) (size t)
  intro j
  rcases le_total j m with h | h
  · exact hlow j h
  · have hm := hlow m le_rfl
    rw [hb m le_rfl] at hm
    rw [vanishing hm h, hb j h]

open Module

local instance finiteH (n j : ℕ) :
    Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ j) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ j)

local instance finitePiece (f : Fin r → Poly n) (j : ℕ) :
    Module.Finite ℂ (piece f j) :=
  Module.Finite.of_injective (Submodule.inclusion
    (show piece f j ≤ homogeneousSubmodule (Fin n) ℂ j from inf_le_right))
    (Submodule.inclusion_injective _)

theorem nonneg (f : Fin r → Poly n) (j : ℕ) : 0 ≤ quotientDim f j :=
  sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono inf_le_right))

theorem component_mul {g : Poly n} {e : ℕ} (hg : g.IsHomogeneous e)
    (p : Poly n) (j : ℕ) :
    homogeneousComponent j (p * g) =
      (if e ≤ j then homogeneousComponent (j-e) p else 0) * g := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have hu := isHomogeneous_monomial (d := u) c rfl
    rw [homogeneousComponent_of_mem (hu.mul hg), homogeneousComponent_of_mem hu]
    split_ifs <;> first | rfl | omega
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add]
    split <;> simp [add_mul]

theorem component_mem {f : Fin r → Poly n} {d : Fin r → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {p : Poly n}
    (hp : p ∈ Ideal.span (Set.range f)) (j : ℕ) :
    homogeneousComponent j p ∈ piece f j := by
  refine ⟨?_, homogeneousComponent_mem _ _⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly n)).mp hp
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [smul_eq_mul, component_mul (hf i)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Multiples of the first generator need only be taken from a complement
of the old ideal in the source degree. -/
theorem step_lower {f : Fin (r+1) → Poly n} {d : Fin (r+1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (j : ℕ) :
    quotientDim (Fin.tail f) j -
      (if d 0 ≤ j then quotientDim (Fin.tail f) (j-d 0) else 0) ≤ quotientDim f j := by
  let V := piece (Fin.tail f) j
  let H := homogeneousSubmodule (Fin n) ℂ (j-d 0)
  let W := piece (Fin.tail f) (j-d 0)
  have splitp : ∀ p ∈ piece f j, ∃ v ∈ V, ∃ u ∈ H,
      v + (if d 0 ≤ j then u else 0) * f 0 = p := by
    intro p hp
    have hp' := homogeneousComponent_of_mem (m := j) hp.2
    rw [if_pos rfl] at hp'
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly n)).mp hp.1
    rw [Fin.sum_univ_succ, add_comm] at hc
    let a := ∑ i : Fin r, c i.succ • f i.succ
    have ha : a ∈ Ideal.span (Set.range (Fin.tail f)) :=
      (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨Fin.tail c, rfl⟩
    refine ⟨_, component_mem (d := Fin.tail d) (fun i => hf i.succ) ha j,
      _, homogeneousComponent_mem (j-d 0) (c 0), ?_⟩
    rw [← component_mul (hf 0), ← map_add]
    exact (congrArg (homogeneousComponent j) hc).trans hp'
  unfold quotientDim
  split_ifs with h
  · obtain ⟨C, hC⟩ := W.exists_isCompl
    let U := H ⊓ C
    let : Module.Finite ℂ U := Module.Finite.of_injective
      (Submodule.inclusion (show U ≤ H from inf_le_left)) (Submodule.inclusion_injective _)
    have hw : W ≤ H := inf_le_right
    have hu : W ⊔ U = H := by
      rw [show U = H ⊓ C from rfl, inf_comm H C, ← sup_inf_assoc_of_le C hw, hC.sup_eq_top, top_inf_eq]
    have hd : W ⊓ U = ⊥ := by
      rw [show U = H ⊓ C from rfl, ← inf_assoc, inf_of_le_left hw, hC.inf_eq_bot]
    have hdim := W.finrank_sup_add_finrank_inf_eq U
    rw [hu, hd, finrank_bot, add_zero] at hdim
    let L := LinearMap.mulRight ℂ (f 0)
    have hl : piece f j ≤ V ⊔ U.map L := by
      intro p hp
      obtain ⟨v,hv,u,hum,he⟩ := splitp p hp
      rw [if_pos h] at he
      rw [← hu] at hum
      obtain ⟨w,hw',u',hu',rfl⟩ := Submodule.mem_sup.mp hum
      have hh := ((mem_homogeneousSubmodule _ _).mp hw'.2).mul (hf 0)
      rw [Nat.sub_add_cancel h] at hh
      have hwm : w * f 0 ∈ V :=
        ⟨Ideal.mul_mem_right _ (Ideal.span (Set.range (Fin.tail f))) hw'.1, hh⟩
      refine Submodule.mem_sup.mpr ⟨_, V.add_mem hv hwm, _, ⟨u', hu', rfl⟩, ?_⟩
      rw [add_mul, ← add_assoc] at he
      exact he
    have hm := Submodule.finrank_mono hl
    have hs := V.finrank_sup_add_finrank_inf_eq (U.map L)
    have ht := Submodule.finrank_map_le L U
    change (finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) : ℤ) - finrank ℂ V -
      (finrank ℂ H - (finrank ℂ W : ℤ)) ≤ _
    rw [hdim]
    omega
  · have hl : piece f j ≤ V := by
      intro p hp
      obtain ⟨v,hv,u,_,he⟩ := splitp p hp
      rw [if_neg h, zero_mul, add_zero] at he
      exact he ▸ hv
    rw [sub_zero]
    exact sub_le_sub_left (Int.ofNat_le.mpr (Submodule.finrank_mono hl)) _

theorem coeff_step (n : ℕ) (d : Fin (r+1) → ℕ) (j : ℕ) :
    coeffE n d j = coeffE n (Fin.tail d) j -
      (if d 0 ≤ j then coeffE n (Fin.tail d) (j-d 0) else 0) := by
  let s := univ.map (Fin.succEmb r)
  have hz : (0 : Fin (r+1)) ∉ s := by simp [s]
  have hall : (univ : Finset (Fin (r+1))) = insert 0 s := by
    ext i
    cases i using Fin.cases <;> simp [s]
  have convertSum (F : Finset (Fin (r+1)) → ℤ) :
      ∑ a ∈ s.powerset, F a = ∑ b : Finset (Fin r), F (b.map (Fin.succEmb r)) := by
    symm
    refine sum_bij (fun b _ => b.map (Fin.succEmb r)) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun b _ => mem_powerset.mpr (map_subset_map.mpr (subset_univ b))
    · exact fun _ _ _ _ h => Finset.map_injective _ h
    · intro a ha
      refine ⟨univ.filter (fun i : Fin r => i.succ ∈ a), mem_univ _, ?_⟩
      have hna : 0 ∉ a := fun h => hz ((mem_powerset.mp ha) h)
      ext i
      cases i using Fin.cases <;> simp [hna]
  unfold coeffE
  rw [← powerset_univ, hall, sum_powerset_insert hz, convertSum, convertSum]
  have h0 (b : Finset (Fin r)) : (0 : Fin (r+1)) ∉ b.map (Fin.succEmb r) := by simp
  simp only [card_insert_of_notMem (h0 _), sum_insert (h0 _), card_map, sum_map,
    show ∀ i : Fin r, Fin.succEmb r i = i.succ from fun _ => rfl, show ∀ i : Fin r, d i.succ = Fin.tail d i from fun _ => rfl, pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
  rw [← sub_eq_add_neg]
  congr 1
  split_ifs with he
  · apply sum_congr rfl
    intro b _
    rw [Nat.sub_add_eq]
    split_ifs <;> first | rfl | omega
  · exact sum_eq_zero fun b _ => by rw [if_neg (by omega), mul_zero]
omit [LinearOrder Q] in
theorem form_specialize (d : Fin r → ℕ) (key : Fin r → Exp n → Q)
    (hk : Function.Injective (Function.uncurry key))
    (f : Fin r → Poly n) (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    ∃ x, form d key x = f := by
  classical
  let c : Fin r × Exp n → ℂ := fun a => coeff a.2 (f a.1)
  let x := Function.extend (Function.uncurry key) c (fun _ => 0)
  refine ⟨x, ?_⟩
  funext i
  have hx (u : Exp n) : x (key i u) = coeff u (f i) :=
    hk.extend_apply c _ (i,u)
  unfold form
  simp only [hx]
  refine Eq.trans ?_ (as_sum (f i)).symm
  symm
  apply sum_subset
  · intro u hu
    have h : u.degree = d i := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf i (mem_support_iff.mp hu)
    simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using h
  · intro u _ hu
    rw [notMem_support_iff.mp hu, map_zero]

omit [LinearOrder Q] in
theorem dense_nonzero (p : MvPolynomial Q ℂ) (hp : p ≠ 0) :
    Dense {x | eval x p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨a,ha⟩
  by_contra hn
  apply hp
  apply MvPolynomial.funext
  intro b
  let l : ℂ → Q → ℂ := fun t i => a i + t * (b i - a i)
  have hl : Continuous l := by unfold l; fun_prop
  have h0 : l 0 = a := by ext; simp [l]
  have h1 : l 1 = b := by ext; simp [l]
  have hA : AnalyticOnNhd ℂ (fun t => eval (l t) p) Set.univ := by
    clear hp hn
    intro z _
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact analyticAt_const
    | add p q ih jh => simp only [map_add]; exact ih.add jh
    | mul_X p i ih =>
      simp only [map_mul, eval_X]
      exact ih.mul (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  have hh : (fun t => eval (l t) p) =ᶠ[nhds (0 : ℂ)] (fun _ => 0) := by
    filter_upwards [hl.continuousAt.preimage_mem_nhds (hU.mem_nhds (h0.symm ▸ ha))] with t ht
    exact by_contra fun h => hn ⟨l t,ht,h⟩
  have he := hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ _) hh (Set.mem_univ 1)
  simpa [h1] using he

/- Lift a basis of an ideal piece to polynomial combinations of the generators.
Projection back to this basis gives an identity matrix at the original tuple. -/
omit [LinearOrder Q] in
theorem open_rank (d : Fin r → ℕ) (key : Fin r → Exp n → Q)
    (hk : Function.Injective (Function.uncurry key))
    (f : Fin r → Poly n) (hf : ∀ i, (f i).IsHomogeneous (d i)) (j : ℕ) :
    ∃ p : MvPolynomial Q ℂ, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 →
      quotientDim (form d key x) j ≤ quotientDim f j := by
  classical
  let V := piece f j
  let B := finBasis ℂ V
  let K := Fin (finrank ℂ V)
  have hm (i : K) : ∃ c : Fin r → Poly n, ∑ k, c k * f k = (B i).val :=
    (Submodule.mem_span_range_iff_exists_fun (Poly n)).mp (B i).property.1
  choose c hc using hm
  obtain ⟨L,hL⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let E := B.equivFun.toLinearMap.comp L
  let D (i : K) (k : Fin r) :=
    (homogeneousComponent (σ := Fin n) (R := ℂ) j).comp (LinearMap.mulLeft ℂ (c i k))
  let A : Matrix K K (MvPolynomial Q ℂ) := Matrix.of fun a i =>
    ∑ k, ∑ u ∈ finsuppAntidiag univ (d k),
      X (key k u) * C (E (D i k (monomial u 1)) a)
  let v (x : Q → ℂ) (i : K) : piece (form d key x) j :=
    ⟨homogeneousComponent j (∑ k, c i k * form d key x k),
      component_mem (form_hom d key x)
        ((Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c i,rfl⟩) j⟩
  have he (x : Q → ℂ) (a i : K) : (A.map (eval x)) a i = E (v x i).val a := by
    change eval x (∑ k, ∑ u ∈ finsuppAntidiag univ (d k),
      X (key k u) * C (E (D i k (monomial u 1)) a)) =
      E (homogeneousComponent j (∑ k, c i k * form d key x k)) a
    simp only [map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro k _
    change _ = E (D i k (form d key x k)) a
    simp only [form, map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro u _
    have hmu : monomial u (x (key k u)) = x (key k u) • (monomial u (1 : ℂ) : Poly n) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hmu, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, eval_X, eval_C]
  refine ⟨A.det, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := form_specialize d key hk f hf
    have hA : A.map (eval x) = 1 := by
      ext a i
      rw [he]
      have hv : (v x i).val = (B i).val := by
        change homogeneousComponent j (∑ k, c i k * form d key x k) = _
        rw [hx, hc, homogeneousComponent_of_mem (B i).property.2, if_pos rfl]
      have hl : L (B i).val = B i := DFunLike.congr_fun hL (B i)
      rw [hv]
      change B.equivFun (L (B i).val) a = _
      rw [hl, Basis.equivFun_self, Matrix.one_apply]
      simp only [eq_comm]
    intro h
    have h' : eval x A.det = (A.map (eval x)).det := (eval x).map_det A
    rw [h, map_zero, hA, Matrix.det_one] at h'
    exact zero_ne_one h'
  · intro x hx
    rw [RingHom.map_det] at hx
    have hi : LinearIndependent ℂ (v x) := by
      apply LinearIndependent.of_comp (E.comp (piece (form d key x) j).subtype)
      have he' : (E.comp (piece (form d key x) j).subtype) ∘ v x =
          ((eval x).mapMatrix A).col := by
        funext i a
        exact (he x a i).symm
      rw [he']
      exact Matrix.linearIndependent_cols_of_det_ne_zero hx
    have hh := hi.fintype_card_le_finrank
    rw [show Fintype.card K = finrank ℂ V from Fintype.card_fin _] at hh
    exact sub_le_sub_left (Int.ofNat_le.mpr hh) _

def Upper (n : ℕ) : Prop := ∀ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 ≤ d i) →
    ∀ j, ∃ f : Fin r → Poly n, (∀ i, (f i).IsHomogeneous (d i)) ∧
      quotientDim f j ≤ expected n d j

theorem tail_positive (n : ℕ) (d : Fin (r+1) → ℕ) (hd : 1 ≤ d 0) {j : ℕ}
    (hj : ∀ i ≤ j, 0 < coeffE n d i) :
    ∀ i ≤ j, 0 < coeffE n (Fin.tail d) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hij
    have h := hj i hij
    rw [coeff_step] at h
    split at h
    · have := ih (i-d 0) (by omega) (by omega)
      omega
    · omega

def UpTo (n r : ℕ) : Prop := ∀ s ≤ r, ∀ (d : Fin s → ℕ), (∀ i, 1 ≤ d i) →
    ∀ j, ∃ f : Fin s → Poly n, (∀ i, (f i).IsHomogeneous (d i)) ∧
      quotientDim f j ≤ expected n d j

omit [LinearOrder Q] in
theorem attain_polys (hn : 1 ≤ n)
    (dim : ∀ j, finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j+n-1).choose (n-1))
    (hu : UpTo n r) (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i)
    (key : Fin r → Exp n → Q) (hk : Function.Injective (Function.uncurry key)) :
    ∃ p : ℕ → MvPolynomial Q ℂ, (∀ i, p i ≠ 0) ∧
      ∀ x, (∀ i, eval x (p i) ≠ 0) → ∀ j, quotientDim (form d key x) j = expected n d j := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun x _ j => ?_⟩
    have hc (i) : coeffE n d i = ((i+n-1).choose (n-1) : ℤ) := by
      unfold coeffE
      rw [sum_eq_single (∅ : Finset (Fin 0))]
      · rw [sum_empty, card_empty]; simp
      · intro s _ hs
        exact absurd (eq_empty_of_isEmpty s) hs
      · exact fun h => absurd (mem_univ _) h
    have hp : ∀ i ≤ j, 0 < coeffE n d i := by
      intro i _
      rw [hc]
      exact_mod_cast Nat.choose_pos (by omega)
    have hb : piece (form d key x) j = ⊥ := by
      unfold piece
      rw [Set.range_eq_empty, Ideal.span_empty]
      exact bot_inf_eq _
    rw [quotientDim, hb, dim, expected, if_pos hp, hc, finrank_bot]
    simp
  | succ r ih =>
    let kt := fun i : Fin r => key i.succ
    have hkt : Function.Injective (Function.uncurry kt) := by
      rintro ⟨i,u⟩ ⟨k,v⟩ h
      have he := hk (a₁ := (i.succ,u)) (a₂ := (k.succ,v)) h
      simpa using he
    obtain ⟨p,hp,he⟩ := ih (fun s hs => hu s (by omega)) (Fin.tail d) (fun i => hd i.succ) kt hkt
    have H (j : ℕ) : ∃ q : MvPolynomial Q ℂ, q ≠ 0 ∧
        ∀ x, eval x q ≠ 0 → quotientDim (form d key x) j ≤ expected n d j := by
      obtain ⟨g,hg,hgj⟩ := hu _ le_rfl d hd j
      obtain ⟨q,hq,hqx⟩ := open_rank d key hk g hg j
      exact ⟨q,hq,fun x hx => (hqx x hx).trans hgj⟩
    choose q hq heq using H
    refine ⟨fun i => p i * q i, fun i => mul_ne_zero (hp i) (hq i), ?_⟩
    intro x hx j
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hx
    apply le_antisymm (heq j x (hx j).2)
    have htail : ∀ i, quotientDim (Fin.tail (form d key x)) i = expected n (Fin.tail d) i :=
      he x (fun i => (hx i).1)
    unfold expected
    split
    · rename_i hj
      have ht := tail_positive n d (hd 0) hj
      have hs := step_lower (form_hom d key x) j
      rw [htail, htail, expected, expected, if_pos ht,
        if_pos (fun i hi => ht i (le_trans hi (Nat.sub_le _ _)))] at hs
      rw [coeff_step]
      exact hs
    · exact nonneg _ _

omit [LinearOrder Q] in
theorem avoid [Countable Q] (p : ℕ → MvPolynomial Q ℂ) (hp : ∀ i, p i ≠ 0) :
    ∃ x, ∀ i, eval x (p i) ≠ 0 := by
  have h := dense_iInter_of_isOpen (f := fun i => {x | eval x (p i) ≠ 0})
    (fun i => isOpen_ne_fun (continuous_eval (p i)) continuous_const)
    (fun i => dense_nonzero _ (hp i))
  obtain ⟨x,hx⟩ := h.nonempty
  exact ⟨x, Set.mem_iInter.mp hx⟩

theorem exact_of_upper (hn : 1 ≤ n)
    (dim : ∀ j, finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j+n-1).choose (n-1))
    (hu : Upper n) (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) :
    ∃ f : Fin r → Poly n, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j, hilbertFn f j = expected n d j := by
  obtain ⟨p,hp,he⟩ := attain_polys hn dim (fun s _ => hu s) d hd Prod.mk (fun _ _ h => h)
  obtain ⟨x,hx⟩ := avoid p hp
  exact ⟨_, form_hom d Prod.mk x, he x hx⟩

theorem lower_of_upper (hn : 1 ≤ n)
    (dim : ∀ j, finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j+n-1).choose (n-1))
    (hu : UpTo n r) (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i)
    (f : Fin r → Poly n) (hf : ∀ i, (f i).IsHomogeneous (d i)) (j : ℕ) :
    expected n d j ≤ hilbertFn f j := by
  obtain ⟨p,hp,he⟩ := attain_polys hn dim hu d hd Prod.mk (fun _ _ h => h)
  obtain ⟨q,hq,hr⟩ := open_rank d Prod.mk (fun _ _ h => h) f hf j
  obtain ⟨x,hx⟩ := avoid (fun i => p i * q) (fun i => mul_ne_zero (hp i) hq)
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hx
  rw [← he x (fun i => (hx i).1) j]
  exact hr x (hx j).2

end FrobergMatching

open MvPolynomial Finset Module OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
namespace FrobergMatching
variable {r : ℕ}

def cap (d : Fin r → ℕ) (j : ℕ) := ∑ i, (j+1-d i)

lemma cap_step (d : Fin (r+1) → ℕ) (j : ℕ) :
    cap d j = j+1-d 0 + cap (Fin.tail d) j := by
  unfold cap
  rw [Fin.sum_univ_succ]
  rfl

lemma cap_mono (d : Fin r → ℕ) {k j : ℕ} (h : k ≤ j) : cap d k ≤ cap d j :=
  sum_le_sum fun _ _ => Nat.sub_le_sub_right (Nat.succ_le_succ h) _

lemma cap_small (d : Fin r → ℕ) {j : ℕ} (h : cap d j < j+1) {k : ℕ} (hk : k ≤ j) :
    cap d k < k+1 := by
  by_cases he : ∃ i, d i ≤ k
  · obtain ⟨i,hi⟩ := he
    unfold cap at *
    rw [← add_sum_erase _ _ (mem_univ i)] at h ⊢
    have hm : ∑ a ∈ univ.erase i, (k+1-d a) ≤ ∑ a ∈ univ.erase i, (j+1-d a) :=
      sum_le_sum fun a _ => by omega
    omega
  · push Not at he
    unfold cap
    rw [sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (he i))]
    omega

lemma coeff_two (d : Fin r → ℕ) (j : ℕ) (h : cap d j < j+1) :
    coeffE 2 d j = (j : ℤ)+1-cap d j := by
  induction r generalizing j with
  | zero =>
    unfold coeffE
    rw [sum_eq_single (∅ : Finset (Fin 0))]
    · rw [sum_empty, card_empty]
      simp [cap, show j+2-1=j+1 by omega]
    · intro s _ hs
      exact absurd (eq_empty_of_isEmpty s) hs
    · exact fun h => absurd (mem_univ _) h
  | succ r ih =>
    rw [cap_step] at h
    rw [coeff_step, ih _ j (by omega), cap_step]
    split_ifs with he
    · have hz : cap (Fin.tail d) (j-d 0) = 0 := by
        apply sum_eq_zero
        intro i _
        have hi : j+1-Fin.tail d i ≤ cap (Fin.tail d) j :=
          single_le_sum (f := fun a => j+1-Fin.tail d a) (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      rw [ih _ _ (by omega), hz]
      omega
    · omega

lemma expected_two (d : Fin r → ℕ) (j : ℕ) :
    (↑(j+1 : ℕ) : ℤ) - min (cap d j) (j+1) ≤ expected 2 d j := by
  unfold expected
  by_cases h : cap d j < j+1
  · have hp : ∀ k ≤ j, 0 < coeffE 2 d k := by
      intro k hk
      have h' := cap_small d h hk
      rw [coeff_two d k h']
      omega
    rw [if_pos hp, coeff_two d j h]
    omega
  · split
    · rename_i hp
      have := hp j le_rfl
      omega
    · omega

def start (d : Fin r → ℕ) (j : ℕ) (i : Fin r) :=
  ∑ a ∈ univ.filter (· < i), (j+1-d a)

lemma block (d : Fin r → ℕ) (j k : ℕ) (hk : k < cap d j) :
    ∃ i, start d j i ≤ k ∧ k < start d j i + (j+1-d i) := by
  induction r generalizing k with
  | zero => simp [cap] at hk
  | succ r ih =>
    rw [cap_step] at hk
    by_cases h : k < j+1-d 0
    · exact ⟨0,by simp [start],by simpa [start] using h⟩
    obtain ⟨i,h₁,h₂⟩ := ih (Fin.tail d) (k-(j+1-d 0)) (by omega)
    have he : start d j i.succ = j+1-d 0 + start (Fin.tail d) j i := by
      unfold start
      simp only [sum_filter, Fin.sum_univ_succ, Fin.succ_pos i, if_true,
        Fin.succ_lt_succ_iff]
      rfl
    refine ⟨i.succ, ?_⟩
    rw [he]
    change _ ∧ k < _ + (j+1-Fin.tail d i)
    omega

lemma start_mono (d : Fin r → ℕ) (j : ℕ) {i l : Fin r} (h : i < l) :
    start d j i + (j+1-d i) ≤ start d j l := by
  unfold start
  rw [add_comm, ← sum_insert (f := fun a => j + 1 - d a) (show i ∉ univ.filter (· < i) by simp)]
  apply sum_le_sum_of_subset
  intro a ha
  simp only [mem_insert, mem_filter, mem_univ, true_and] at ha ⊢
  exact ha.elim (fun e => e.symm ▸ h) (fun ha => ha.trans h)

noncomputable def twoExp (j a : ℕ) : Exp 2 :=
  Finsupp.equivFunOnFinite.symm ![a,j-a]

lemma twoDeg {j a : ℕ} (h : a ≤ j) : (twoExp j a).degree = j := by
  have he (u : Exp 2) : u.degree = ∑ i, u i := by
    rw [Finsupp.degree_apply]
    exact sum_subset (subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [he, Fin.sum_univ_two]
  simp [twoExp, Nat.add_sub_of_le h]

theorem binary (dim : ∀ j, finrank ℂ (homogeneousSubmodule (Fin 2) ℂ j) =
    (j+2-1).choose (2-1)) : Upper 2 := by
  intro r d hd j
  let m := min (cap d j) (j+1)
  have hb (k : Fin m) := block d j k.val (lt_of_lt_of_le k.isLt (min_le_left _ _))
  choose g hg using hb
  let Xd (k : Fin m) := j-k.val
  let a (i : Fin r) := d i - start d j i
  let Xs (k : Fin m) := Xd k - a (g k)
  have hr (k : Fin m) : Xd k ≤ j ∧ a (g k) ≤ Xd k ∧ a (g k) ≤ d (g k) ∧
      Xs k + d (g k) ≤ j ∧ k.val ≤ j := by
    have := hg k
    have hh := lt_of_lt_of_le k.isLt (min_le_right (cap d j) (j+1))
    unfold Xs Xd a
    omega
  let src (k : Fin m) := twoExp (j-d (g k)) (Xs k)
  let dst (k : Fin m) := twoExp j (Xd k)
  have hle (k : Fin m) : src k ≤ dst k := by
    have := hr k
    intro i
    fin_cases i <;> simp [src,dst,twoExp] <;> unfold Xs at * <;> omega
  let key : Fin r → Exp 2 → Fin r ×ₗ ℕ := fun i u => toLex (i,u 0)
  let lab (k l : Fin m) := toLex (g k, Xd l - Xs k)
  have diag (k : Fin m) : lab k k = toLex (g k, a (g k)) := by
    have := hr k
    unfold lab Xs
    congr 2
    omega
  have mon {k l : Fin m} (hlt : l < k) : g l ≤ g k := by
    by_contra! h
    have := start_mono d j h
    have h₁ := hg l
    have h₂ := hg k
    omega
  let A : Selection d key j (Fin m) := {
    allowed := fun k l => src k ≤ dst l
    label := lab
    diagonal := hle
    distinct := by
      intro k l h he
      have hv : Xs k ≤ Xd l := by simpa [src,dst,twoExp] using h 0
      have h' := congrArg (fun q : Fin r ×ₗ ℕ => (ofLex q).2) he
      change Xd l - Xs k = Xd k - Xs k at h'
      have hk := hr k
      have hl := hr l
      have hsk : Xs k ≤ Xd k := Nat.sub_le _ _
      unfold Xd at *
      exact Fin.ext (by omega)
    greedy := by
      intro k l _ h
      simp only [lab, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and] at h
      have hlt : l < k := by
        unfold Xd at h
        omega
      refine ⟨hlt, ?_⟩
      rw [diag,diag,Prod.Lex.toLex_le_toLex]
      rcases (mon hlt).eq_or_lt with e|h'
      · exact Or.inr ⟨e,by rw [e]⟩
      · exact Or.inl h'
    gen := g
    src := src
    dst := dst
    src_deg := by
      intro k
      have := hr k
      unfold src
      rw [twoDeg (by omega)]
      omega
    dst_deg := fun k => twoDeg (hr k).1
    allowed_iff := fun _ _ => Iff.rfl
    label_eq := by
      intro k l _
      simp [lab,key,dst,src,twoExp]
  }
  obtain ⟨x,hx⟩ := simultaneous ({0} : Finset ℕ) (fun _ => A.toMatching)
  have hh := rank_bound A x (hx 0 (by simp))
  rw [Fintype.card_fin] at hh
  refine ⟨_, form_hom d key x, ?_⟩
  unfold quotientDim
  rw [dim,show j+2-1=j+1 by omega,show 2-1=1 by rfl,Nat.choose_one_right]
  exact le_trans (sub_le_sub_left (Int.ofNat_le.mpr hh) _) (expected_two d j)

theorem two_solution (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i)
    (dim : ∀ j, finrank ℂ (homogeneousSubmodule (Fin 2) ℂ j) = (j+2-1).choose (2-1)) :
    ∃ f : Fin r → Poly 2, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j, hilbertFn f j = expected 2 d j :=
  exact_of_upper (by decide) dim (binary dim) d hd

end FrobergMatching

open Finset
namespace FrobergMatching
abbrev Width := ℕ → ℕ
variable {A B : Width} {p q t e j : ℕ}

structure Shape (A : Width) (j : ℕ) : Prop where
  bound : ∀ p, A p ≤ p+1
  down : ∀ p q, p < q → q ≤ j → min (p+1) (A q) ≤ A p
  round : ∀ u p, u < p → p < j → A p < A u → A (p+1) = 0 ∨ A (p+1) < A p

/-- Sweep source row t from right to left. Target row p receives the cells
whose x-coordinate is below its width but outside the next higher row.
The top reachable row t+e has no competing row above it. -/
def cut (A : Width) (e t p : ℕ) :=
  if t ≤ p ∧ p ≤ t+e then
    min (A p) (A p - A t + if p < t+e then A (p+1) else 0)
  else A p

lemma cut_le (A : Width) (e t p : ℕ) : cut A e t p ≤ A p := by
  unfold cut
  split <;> omega

lemma cut_low (A : Width) (e : ℕ) (h : p < t) : cut A e t p = A p := by
  unfold cut
  rw [if_neg (by omega)]

lemma cut_below (h : Shape A (t+e)) (hp : p < t+e) :
    min (p+1) (A (p+1)) ≤ cut A e t p := by
  have := h.down p (p+1) (by omega) hp
  unfold cut
  rw [if_pos hp]
  split <;> omega

lemma drop_width (h : Shape A (t+e)) (hu : t < p) (hp : p < t+e)
    (ha : A p < A t) : cut A e t p = 0 ∨ cut A e t p < A p := by
  have := h.round _ _ hu hp ha
  unfold cut
  rw [if_pos (show t ≤ p ∧ p ≤ t+e by omega),if_pos hp]
  omega

lemma cut_shape (h : Shape A (t+1+e)) : Shape (cut A e (t+1)) (t+e) := by
  constructor
  · exact fun p => (cut_le _ _ _ _).trans (h.bound p)
  · intro p q hp hq
    have h₁ := cut_below h (show p < t+1+e by omega)
    have h₂ := cut_le A e (t+1) q
    by_cases he : p+1=q
    · subst q; omega
    have h₃ := h.down (p+1) q (by omega) (by omega)
    omega
  · intro u p hu hp hlt
    have h₀ := cut_le A e (t+1) u
    have h₁ := cut_le A e (t+1) (p+1)
    by_cases he : cut A e (t+1) p = A p
    · have := h.round u p hu (by omega) (by omega)
      omega
    have h₂ : t+1 ≤ p ∧ A (p+1) < A (t+1) ∧
        A (p+1) ≤ cut A e (t+1) p := by
      have hle := cut_le A e (t+1) p
      unfold cut at he hle ⊢
      split_ifs at he hle ⊢ <;> omega
    have h₃ := drop_width h (p := p+1) (by omega) (by omega) h₂.2.1
    omega

def clip (B : Width) (e p : ℕ) := B p - (p+1-e)

/-- Rows above t+e are fixed. In the active rows, a gap below an occupied
row forces the latter to be narrower than the source row. -/
structure Stage (A B : Width) (e t j : ℕ) : Prop extends Shape A (t+e) where
  sub : ∀ p, A p ≤ B p
  short : ∀ p q, p < q → q ≤ t+e → A p < B p → A q = 0 ∨ A q < A t
  frozen : ∀ p, t+e < p → p ≤ j → A p ≤ clip B e p
  before : ∀ p q, p < q → t+e < q → q ≤ j → 0 < A q →
    A p = (if t+e < p then clip B e p else B p) ∧ (p ≤ t+e → p+1-e < B p)

lemma cap_slope (B : Width) (h : Shape B j) {p q : ℕ} (hp : p < q) (hq : q ≤ j)
    (he : q+1-e < B q) (he' : 0 < e) : p+1-e < B p := by
  have := h.down p q hp hq
  omega

lemma high_full (s : Stage A B e t j) (he : 0 < e) (h : A t < A (t+e)) :
    A t = t+1 ∧ ∀ p < t+e, A p = B p ∧ cut A e t p = B p ∧ p+1-e < B p := by
  have h₁ := s.down t (t+e) (by omega) le_rfl
  have h₂ := s.bound t
  refine ⟨by omega, ?_⟩
  intro p hp
  have hm := s.down p (t+e) hp le_rfl
  have hb := s.sub p
  have hs := s.short p (t+e) hp le_rfl
  have ha : A p = B p := by omega
  refine ⟨ha,?_,by omega⟩
  by_cases ht : p < t
  · rw [cut_low _ _ ht, ha]
  have hh : A t ≤ A (p+1) := by
    by_cases heq : p+1=t+e
    · rw [heq]; omega
    have := s.down (p+1) (t+e) (by omega) le_rfl
    omega
  unfold cut
  rw [if_pos (show t ≤ p ∧ p ≤ t+e by omega), if_pos hp]
  omega

lemma cut_top (A : Width) (e t : ℕ) : cut A e t (t+e) = A (t+e) - A t := by
  simp [cut]

lemma top_clip (s : Stage A B e t j) (he : 0 < e) :
    cut A e t (t+e) ≤ clip B e (t+e) := by
  rw [cut_top]
  unfold clip
  have := s.sub (t+e)
  by_cases h : A t < A (t+e)
  · have := (high_full s he h).1
    omega
  · omega

lemma advance (s : Stage A B e (t+1) j) (he : 0 < e) :
    Stage (cut A e (t+1)) B e t j := by
  refine ⟨cut_shape s.toShape, fun p => (cut_le _ _ _ _).trans (s.sub p), ?_, ?_, ?_⟩
  · intro p q hp hq hlt
    have h₁ : A q = 0 ∨ A q < A (t+1) := by
      by_cases h : A p < B p
      · exact s.short p q hp (by omega) h
      have h₂ : t+1 ≤ p ∧ A (p+1) < A (t+1) := by
        unfold cut at hlt
        split_ifs at hlt <;> omega
      have hb := s.bound (t+1)
      by_cases h₃ : p+1=q
      · subst q; omega
      have := s.down (p+1) q (by omega) (by omega)
      omega
    have h₂ := cut_le A e (t+1) q
    rw [cut_low _ _ (show t < t+1 by omega)]
    have hb := s.bound (t+1)
    have hd := s.down t (t+1) (by omega) (by omega)
    by_cases hx : t+1 < q
    · by_cases hz : A q = 0
      · omega
      have := drop_width s.toShape hx (by omega) (by omega)
      omega
    have ha : A p < B p := by rw [cut_low _ _ (show p < t+1 by omega)] at hlt; exact hlt
    have := s.short p (t+1) (by omega) (by omega) ha
    have hq' := s.short p q hp (by omega) ha
    omega
  · intro p hp hj
    by_cases h : p = t+1+e
    · subst p; exact top_clip s he
    exact (cut_le _ _ _ _).trans (s.frozen p (by omega) hj)
  · intro p q hp hq hj hpos
    have hle := cut_le A e (t+1) q
    by_cases h : q = t+1+e
    · subst q
      rw [cut_top] at hpos
      obtain ⟨_,h₁,h₂⟩ := (high_full s he (by omega)).2 p hp
      rw [if_neg (by omega)]
      exact ⟨h₁,fun _ => h₂⟩
    have ho := s.before p q hp (by omega) hj (by omega)
    by_cases h₁ : t+1+e < p
    · unfold cut
      rw [if_neg (by omega),if_pos (by omega)]
      rw [if_pos h₁] at ho
      exact ⟨ho.1,fun h => by omega⟩
    have ht := s.before (t+1+e) q (by omega) (by omega) hj (by omega)
    rw [if_neg (by omega)] at ht
    have ht' := ht.2 le_rfl
    have hb := s.bound (t+1)
    obtain ⟨ha,hb'⟩ := high_full s he (by omega)
    by_cases hx : p = t+1+e
    · subst p
      rw [cut_top, if_pos (by omega), ht.1, ha]
      unfold clip
      omega
    rw [if_neg (by omega)]
    exact ⟨(hb' p (by omega)).2.1,fun _ => (hb' p (by omega)).2.2⟩

def mass (A : Width) (j : ℕ) := ∑ p ∈ range (j+1), A p

structure Initial (A B : Width) (j : ℕ) : Prop where
  sub : ∀ p, A p ≤ B p
  full : ∀ p q, p < q → q ≤ j → 0 < A q → A p = B p

lemma Initial.shape (h : Initial A B j) (hb : Shape B j) : Shape A j := by
  refine ⟨fun p => (h.sub p).trans (hb.bound p),?_,?_⟩
  · intro p q hp hq
    by_cases he : 0 < A q
    · rw [h.full p q hp hq he]
      exact (min_le_min le_rfl (h.sub q)).trans (hb.down p q hp hq)
    · omega
  · intro u p hu hp hlt
    by_cases he : 0 < A (p+1)
    · have h₁ := h.full p (p+1) (by omega) hp he
      have h₂ := h.sub u
      have h₃ := h.sub (p+1)
      have := hb.round u p hu hp (by omega)
      omega
    · omega

lemma begin_stage (h : Initial A B (t+e)) (hb : Shape B (t+e)) :
    Stage A B e t (t+e) := by
  refine ⟨h.shape hb,h.sub,?_,?_,?_⟩
  · intro p q hp hq hlt
    have := h.full p q hp hq
    omega
  · intro p hp hj; omega
  · intro p q hp hq hj; omega

lemma finish_stage (s : Stage A B e 0 j) (he : 0 < e) (hz : ∀ p > j, A p = 0) :
    Initial (cut A e 0) (clip B e) j := by
  have heq : 0+e=e := by omega
  constructor
  · intro p
    by_cases h : e < p
    · apply (cut_le _ _ _ _).trans
      by_cases hj : p ≤ j
      · exact s.frozen p (by omega) hj
      · rw [hz p (by omega)]; omega
    by_cases h' : p = e
    · subst p
      simpa using top_clip s he
    have := cut_le A e 0 p
    have := s.sub p
    unfold clip
    omega
  · intro p q hp hq hpos
    by_cases h : e < q
    · have ht := s.before p q hp (by omega) hq ((lt_of_lt_of_le hpos (cut_le _ _ _ _)))
      by_cases h' : e < p
      · rw [if_pos (by omega)] at ht
        unfold cut
        rw [if_neg (by omega), ht.1]
      have hm := s.before e q h (by omega) hq (lt_of_lt_of_le hpos (cut_le _ _ _ _))
      simp only [zero_add, lt_self_iff_false, ↓reduceIte] at hm
      have hm' := hm.2 le_rfl
      have := s.bound 0
      have hh := high_full s he (by rw [heq]; omega)
      by_cases h₁ : p=e
      · subst p
        have := cut_top A e 0
        rw [heq] at this
        unfold clip
        omega
      have := hh.2 p (by omega)
      unfold clip
      omega
    have ha := cut_le A e 0 q
    have hb := s.bound 0
    have hf := s.short p q hp (by omega)
    have hs := s.sub p
    have h₁ : 0 < A (p+1) := by
      by_cases hx : p+1=q
      · subst q; omega
      have := s.down (p+1) q (by omega) (by omega)
      omega
    unfold cut clip
    rw [if_pos (by omega), if_pos (by omega)]
    omega

lemma clip_shape (h : Shape B j) (e : ℕ) : Shape (clip B e) j := by
  constructor
  · intro p
    unfold clip
    have := h.bound p
    omega
  · intro p q hp hq
    have := h.bound q
    have := h.down p q hp hq
    unfold clip
    omega
  · intro u p hu hp hlt
    have := h.bound u
    have := h.bound p
    have := h.bound (p+1)
    have := h.down p (p+1) (by omega) hp
    have := h.round u p hu hp
    unfold clip at *
    omega

lemma mass_cut (h : Shape A (t+e)) (hj : t+e ≤ j) :
    mass (cut A e t) j + A t = mass A j := by
  let f (p : ℕ) := if t ≤ p ∧ p ≤ t+e then min (A t) (A p) else 0
  have step (p) : cut A e t p + f p =
      A p + (if t ≤ p then f (p+1) else 0) := by
    have hb := h.bound t
    have hd : p < t+e → min (p+1) (A (p+1)) ≤ A p :=
      fun hh => h.down p _ (by omega) hh
    unfold cut f
    split_ifs <;> omega
  have aux (i : ℕ) : ∑ p ∈ range i, cut A e t p + (if t < i then A t else 0) =
      (∑ p ∈ range i, A p) + (if t < i then f i else 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, sum_range_succ]
      have hs := step i
      have hf : i = t → f i = A t := by rintro rfl; simp [f]
      have hg : i < t → f i = 0 := fun hi => if_neg (by omega)
      split_ifs at * <;> omega
  have hh := aux (j+1)
  have he : f (j+1) = 0 := if_neg (by omega)
  rw [if_pos (by omega), if_pos (by omega), he,add_zero] at hh
  exact hh

lemma mass_prefix (h : Initial A B j) (ht : t ≤ j) :
    mass A t = min (mass A j) (mass B t) := by
  have h₁ : mass A t ≤ mass A j := sum_le_sum_of_subset (range_mono (by omega))
  have h₂ : mass A t ≤ mass B t := sum_le_sum fun p _ => h.sub p
  rcases lt_or_eq_of_le h₂ with hs|hs
  · have hn : ∃ p ≤ t, A p < B p := by
      by_contra! he
      exact hs.not_ge (sum_le_sum fun p hp => he p (by simpa using hp))
    obtain ⟨p,hp,hlt⟩ := hn
    have he : mass A t = mass A j := by
      apply sum_subset (range_mono (by omega))
      intro q hq hq'
      simp only [mem_range] at hq hq'
      have := h.full p q (by omega) (by omega)
      omega
    omega
  · omega

end FrobergMatching

open Finset
namespace FrobergMatching
variable {A B : Width} {p q t e j r : ℕ}

structure Cell (r : ℕ) where
  g : Fin r
  t : ℕ
  x : ℕ
  p : ℕ
  y : ℕ

def Valid (d : Fin r → ℕ) (j : ℕ) (c : Cell r) : Prop :=
  c.x ≤ c.t ∧ c.t + d c.g ≤ j ∧ c.p ≤ j ∧ c.y ≤ c.p ∧
  c.t ≤ c.p ∧ c.p ≤ c.t + d c.g ∧ c.x ≤ c.y ∧ c.y-c.x ≤ c.p-c.t

def Beats (d : Fin r → ℕ) (c : Cell r) (p y : ℕ) : Prop :=
  c.x ≤ y ∧ p ≤ c.t + d c.g ∧ (c.p < p ∨ c.p = p ∧ c.y ≤ y)

def Earlier (a b : Cell r) : Prop :=
  b.g < a.g ∨ a.g = b.g ∧
    (a.p-a.t < b.p-b.t ∨ a.p-a.t = b.p-b.t ∧ a.y-a.x ≤ b.y-b.x)

structure Hist (d : Fin r → ℕ) (j : ℕ) (A : Width) where
  I : Type
  [ft : Fintype I]
  [ord : LinearOrder I]
  c : I → Cell r
  valid : ∀ i, Valid d j (c i)
  safe : ∀ i p y, p ≤ j → y < A p → ¬ Beats d (c i) p y
  greedy : ∀ i l, Beats d (c i) (c l).p (c l).y →
    l ≤ i ∧ Earlier (c l) (c i)
  size : Fintype.card I + mass A j = (j+2).choose 2

instance histFintype {b : Fin r → ℕ} (H : Hist b j A) : Fintype H.I := H.ft
instance histOrder {b : Fin r → ℕ} (H : Hist b j A) : LinearOrder H.I := H.ord

/-- A previous target in column y with row increment δ leaves room in
row t+δ for each source that can reach it. A positive column increment
requires correspondingly more room. This propagates the label comparison. -/
def Ready {d : Fin (r+1) → ℕ} (H : Hist d j A) (t : ℕ) : Prop :=
  ∀ i, (H.c i).g = 0 →
    let c := H.c i
    let δ := c.p-c.t
    t < c.t ∧ min t c.y < A (t+δ) ∧ (c.x < c.y → t + (c.y-c.x) < A (t+δ))

structure Pick (A : Width) (t e x p : ℕ) : Prop where
  lo : t ≤ p
  hi : p ≤ t+e
  mem : x < A p
  max : ∀ q, p < q → q ≤ t+e → A q ≤ x

lemma pick_exists {x : ℕ} (h : x < A t) : ∃ p, Pick A t e x p := by
  let S := (range (t+e+1)).filter fun p => x < A p
  have hm : t ∈ S := by simp [S,h]
  let p := S.max' ⟨_,hm⟩
  have hp := S.max'_mem ⟨_,hm⟩
  have hb : p < t+e+1 ∧ x < A p := by simpa [S,p] using hp
  refine ⟨p,le_max' _ _ hm,by omega,hb.2,?_⟩
  intro q hq he
  by_contra! hx
  exact hq.not_ge (le_max' _ _ (show q ∈ S by simp [S,hx,show q<t+e+1 by omega]))

def target (A : Width) (t x p : ℕ) := x + (A p - A t)
lemma Pick.bounds {x : ℕ} (h : Pick A t e x p) (hs : Shape A (t+e)) (hx : x < A t) :
    x ≤ t ∧ x ≤ target A t x p ∧ target A t x p < A p ∧
    target A t x p ≤ p ∧ target A t x p - x ≤ p-t ∧
    cut A e t p ≤ target A t x p ∧ (x < target A t x p → A t = t+1) := by
  have ha := hs.bound t
  have hb := hs.bound p
  have h₁ := h.lo
  have h₂ := h.hi
  have h₃ := h.mem
  have h₄ : t < p → min (t+1) (A p) ≤ A t := fun ht => hs.down _ _ ht h₂
  have h₅ : p < t+e → A (p+1) ≤ x := fun hp => h.max _ (by omega) hp
  have he : p = t → A p = A t := fun h => congrArg A h
  unfold cut target
  split_ifs <;> omega

lemma next_bound {δ y k : ℕ} (hs : Shape A (t+1+e)) (hd : δ ≤ e)
    (hy : min (t+1) y < A (t+1+δ))
    (hk : 0 < k → t+1+k < A (t+1+δ)) :
    min t y < cut A e (t+1) (t+δ) ∧
    (0 < k → t+k < cut A e (t+1) (t+δ)) := by
  have h := cut_below hs (p := t+δ) (by omega)
  rw [show t+δ+1=t+1+δ by omega] at h
  refine ⟨by omega,?_⟩
  intro hpos
  have hb := hs.bound (t+1+δ)
  have ha := hs.bound (t+1)
  have h' := hs.down (t+δ) (t+1+δ) (by omega) (by omega)
  unfold cut
  rw [if_pos (show t+1 ≤ t+δ ∧ t+δ ≤ t+1+e by omega), if_pos (by omega),
    show t+δ+1=t+1+δ by omega]
  omega

lemma lexCases {α β : Type} {motive : α ⊕ₗ β → Prop}
    (i : α ⊕ₗ β) (toLex : ∀ x : α ⊕ β, motive (toLex x)) : motive i :=
  toLex (ofLex i)

variable {d : Fin (r+1) → ℕ}

/-- Append all matches of one row, ordering the sources by decreasing x. -/
theorem addRow (H : Hist d j A) (hr : Ready H t) (hs : Shape A (t+d 0))
    (hj : t+d 0 ≤ j) :
    ∃ H' : Hist d j (cut A (d 0) t), ∀ s, t = s+1 → Ready H' s := by
  classical
  let K := (Fin (A t))ᵒᵈ
  let x (k : K) := (OrderDual.ofDual k).val
  have hx (k : K) : x k < A t := (OrderDual.ofDual k).isLt
  choose f hf using fun k : K => pick_exists (e := d 0) (hx k)
  let a (k : K) : Cell (r+1) := ⟨0,t,x k,f k,target A t (x k) (f k)⟩
  have hb (k : K) := (hf k).bounds hs (hx k)
  let I := H.I ⊕ₗ K
  let c (i : I) := Sum.elim H.c a (ofLex i)
  have hv (i : I) : Valid d j (c i) := by
    induction i using lexCases
    rename_i i
    rcases i with i|k
    · exact H.valid i
    · have := hb k
      have := (hf k).lo
      have := (hf k).hi
      change Valid d j (a k)
      simp only [Valid,a]
      omega
  have safe (i : I) (p y : ℕ) (hp : p ≤ j) (hy : y < cut A (d 0) t p) :
      ¬ Beats d (c i) p y := by
    induction i using lexCases
    rename_i i
    rcases i with i|k
    · exact H.safe i _ _ hp (lt_of_lt_of_le hy (cut_le _ _ _ _))
    · change ¬ Beats d (a k) p y
      simp only [Beats,a]
      rintro ⟨h₁,h₂,h₃|⟨rfl,h₃⟩⟩
      · have := (hf k).max _ h₃ h₂
        have := cut_le A (d 0) t p
        omega
      · have := hb k
        omega
  have hg (i l : I) (h : Beats d (c i) (c l).p (c l).y) :
      l ≤ i ∧ Earlier (c l) (c i) := by
    induction i using lexCases with
    | toLex i =>
      induction l using lexCases with
      | toLex l =>
        rcases i with i|k <;> rcases l with l|m
        · obtain ⟨he,hl⟩ := H.greedy i l h
          exact ⟨Sum.Lex.inl_le_inl_iff.mpr he,hl⟩
        · exact (H.safe i _ _ ((hf m).hi.trans hj) (hb m).2.2.1 h).elim
        · refine ⟨(Sum.Lex.inl_lt_inr l k).le,?_⟩
          change Earlier (H.c l) (a k)
          by_cases he : (H.c l).g = 0
          · obtain ⟨_,hy,hz⟩ := hr l he
            have hv' := H.valid l
            unfold Valid at hv'
            rw [he] at hv'
            change Beats d (a k) (H.c l).p (H.c l).y at h
            simp only [Beats,a] at h
            have h₁ := hb k
            have h₂ := (hf k).lo
            have h₃ := (hf k).max (t+((H.c l).p-(H.c l).t))
            have hu : t+((H.c l).p-(H.c l).t) = f k →
                A (t+((H.c l).p-(H.c l).t)) = A (f k) := fun h => congrArg A h
            have := hs.bound t
            simp only [Earlier,a,target]
            rw [he]
            omega
          · exact Or.inl (Fin.pos_of_ne_zero he)
        · change Beats d (a k) (a m).p (a m).y at h
          simp only [Beats,a] at h
          have hm := (hf k).max (f m)
          have := (hf m).hi
          have := hb m
          have he : f k = f m := by omega
          rw [he] at h
          unfold target at h
          have hl : x k ≤ x m := by omega
          refine ⟨Sum.Lex.inr_le_inr_iff.mpr hl,?_⟩
          change Earlier (a m) (a k)
          simp [Earlier,a,he,target]
  have hc : Fintype.card I + mass (cut A (d 0) t) j = (j+2).choose 2 := by
    have hI : Fintype.card I = Fintype.card H.I + A t := by
      change Fintype.card (H.I ⊕ Fin (A t)) = _
      rw [Fintype.card_sum,Fintype.card_fin]
    have := H.size
    have := mass_cut hs hj
    omega
  refine ⟨{ I := I, c := c, valid := hv, safe := safe, greedy := hg, size := hc },?_⟩
  intro s ht i hi
  subst t
  change I at i
  change (c i).g = 0 at hi
  change s < (c i).t ∧ _
  induction i using lexCases with
  | toLex i =>
    rcases i with i|k
    · obtain ⟨h₁,h₂,h₃⟩ := hr i hi
      have h₄ := H.valid i
      change (H.c i).g = 0 at hi
      unfold Valid at h₄
      rw [hi] at h₄
      have hh := next_bound (δ := (H.c i).p-(H.c i).t) (k := (H.c i).y-(H.c i).x)
        hs (by omega) h₂ (fun h => h₃ (by omega))
      exact ⟨by change s < (H.c i).t; omega, hh.1,
        fun h => hh.2 (Nat.sub_pos_of_lt h)⟩
    · have h₁ := (hf k).lo
      have h₂ := (hf k).hi
      have h₃ := hb k
      let y := target A (s+1) (x k) (f k)
      have hh := next_bound (y := y) (δ := f k-(s+1)) (k := y-x k) hs (by omega)
        (by rw [Nat.add_sub_of_le h₁]; unfold y; omega)
        (by rw [Nat.add_sub_of_le h₁]; unfold y; have := hx k; unfold target at *; omega)
      exact ⟨Nat.lt_succ_self _, hh.1,fun h => hh.2 (Nat.sub_pos_of_lt h)⟩

end FrobergMatching

open MvPolynomial Finset Module
namespace FrobergMatching
variable {A B : Width} {t j r : ℕ} {d : Fin (r+1) → ℕ}

lemma rows (hd : 0 < d 0) (H : Hist d j A) (hr : Ready H t)
    (s : Stage A B (d 0) t j) (hj : t+d 0 ≤ j) (hz : ∀ p > j, A p = 0) :
    ∃ C, Nonempty (Hist d j C) ∧ Initial C (clip B (d 0)) j ∧
      (∀ p > j, C p = 0) ∧ mass C j + mass A t = mass A j := by
  induction t generalizing A with
  | zero =>
    obtain ⟨H',_⟩ := addRow H hr s.toShape hj
    refine ⟨_,⟨H'⟩,finish_stage s hd hz,?_,?_⟩
    · intro p hp
      exact Nat.eq_zero_of_le_zero ((cut_le _ _ _ _).trans (hz p hp).le)
    · simpa [show mass A 0 = A 0 by simp [mass]] using mass_cut s.toShape hj
  | succ t ih =>
    obtain ⟨H',hr'⟩ := addRow H hr s.toShape hj
    obtain ⟨C,hc,hi,hz',hm⟩ := ih H' (hr' t rfl) (advance s hd) (by omega)
      (fun p hp => Nat.eq_zero_of_le_zero ((cut_le _ _ _ _).trans (hz p hp).le))
    have he : mass (cut A (d 0) (t+1)) t = mass A t :=
      sum_congr rfl fun p hp => cut_low _ _ (mem_range.mp hp)
    have he' : mass A (t+1) = mass A t + A (t+1) := sum_range_succ _ _
    have := mass_cut s.toShape hj
    exact ⟨C,hc,hi,hz',by omega⟩

def promote (c : Cell r) : Cell (r+1) := ⟨c.g.succ,c.t,c.x,c.p,c.y⟩

lemma liftHist (H : Hist (Fin.tail d) j A) :
    ∃ H' : Hist d j A, ∀ t, Ready H' t := by
  refine ⟨{ I := H.I, c := fun i => promote (H.c i)
            valid := fun i => H.valid i
            safe := fun i => H.safe i
            greedy := ?_
            size := H.size },?_⟩
  · intro i l h
    obtain ⟨hl,hh⟩ := H.greedy i l h
    exact ⟨hl,by simpa [Earlier,promote] using hh⟩
  · intro t i hi
    exact (Fin.succ_ne_zero (H.c i).g hi).elim

def prof (d : Fin r → ℕ) (p : ℕ) := p+1-cap d p
lemma prof_step (d : Fin (r+1) → ℕ) :
    prof d = clip (prof (Fin.tail d)) (d 0) := by
  funext p
  simp only [prof,clip,cap_step]
  omega

lemma prof_shape (d : Fin r → ℕ) (j : ℕ) : Shape (prof d) j := by
  induction r with
  | zero =>
    constructor <;> simp [prof,cap]
    intros
    omega
  | succ r ih =>
    rw [prof_step]
    exact clip_shape (ih _) _

lemma grow (hd : 0 < d 0) (H : Hist (Fin.tail d) j A) (hi : Initial A (prof (Fin.tail d)) j)
    (hz : ∀ p > j, A p = 0) :
    ∃ C, Nonempty (Hist d j C) ∧ Initial C (prof d) j ∧ (∀ p > j, C p = 0) ∧
      mass C j = mass A j - (if d 0 ≤ j then mass (prof (Fin.tail d)) (j-d 0) else 0) := by
  obtain ⟨H',hr⟩ := liftHist H
  rw [prof_step d]
  by_cases he : d 0 ≤ j
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
    rw [add_comm] at ht
    subst j
    obtain ⟨C,hc,hc',hz',hm⟩ := rows hd H' (hr t) (begin_stage hi (prof_shape _ _)) le_rfl hz
    have hh := mass_prefix hi (show t ≤ t+d 0 by omega)
    refine ⟨C,hc,hc',hz',?_⟩
    rw [if_pos he, Nat.add_sub_cancel]
    omega
  · refine ⟨A,⟨H'⟩,⟨?_,?_⟩,hz, by simp [he]⟩
    · intro p
      by_cases h : p ≤ j
      · have := hi.sub p
        unfold clip
        omega
      · rw [hz p (by omega)]; omega
    · intro p q hp hq hh
      rw [hi.full p q hp hq hh]
      unfold clip
      omega

noncomputable def exp3 (j t x : ℕ) : Exp 3 :=
  Finsupp.equivFunOnFinite.symm ![x,t-x,j-t]

lemma deg3 {x : ℕ} (h : x ≤ t) (ht : t ≤ j) : (exp3 j t x).degree = j := by
  have he (u : Exp 3) : u.degree = ∑ i, u i := by
    rw [Finsupp.degree_apply]
    exact sum_subset (subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [he, Fin.sum_univ_three]
  simp [exp3]
  omega

abbrev Label (r : ℕ) := (Fin r)ᵒᵈ ×ₗ (ℕ ×ₗ ℕ)
def tag (i : Fin r) (p x : ℕ) : Label r :=
  toLex (OrderDual.toDual i,toLex (p,x))

noncomputable def key3 (i : Fin r) (u : Exp 3) := tag i (u 0 + u 1) (u 0)

variable {b : Fin r → ℕ}
noncomputable def src3 (b : Fin r → ℕ) (j : ℕ) (c : Cell r) := exp3 (j-b c.g) c.t c.x
noncomputable def dst3 (j : ℕ) (c : Cell r) := exp3 j c.p c.y

lemma edge {a l : Cell r} (ha : Valid b j a) (hl : Valid b j l)
    (he : src3 b j a ≤ dst3 j l) :
    a.x ≤ l.y ∧ a.t ≤ l.p ∧ l.p ≤ a.t + b a.g ∧
      key3 a.g (dst3 j l - src3 b j a) = tag a.g (l.p-a.t) (l.y-a.x) := by
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  unfold Valid at ha hl
  simp [src3,dst3,exp3] at h₀ h₁ h₂
  refine ⟨by omega,by omega,by omega,?_⟩
  unfold key3
  simp [src3,dst3,exp3]
  congr 1
  omega

noncomputable def select3 (H : Hist b j A) : Selection b key3 j H.I := by
  let S := fun i => src3 b j (H.c i)
  let D := fun i => dst3 j (H.c i)
  have diag (i) : S i ≤ D i := by
    intro k
    have h := H.valid i
    unfold Valid at h
    fin_cases k <;> simp [S,D,src3,dst3,exp3] <;> omega
  refine {
    allowed := fun i l => S i ≤ D l
    label := fun i l => tag (H.c i).g ((H.c l).p-(H.c i).t) ((H.c l).y-(H.c i).x)
    diagonal := diag
    distinct := ?_
    greedy := ?_
    gen := fun i => (H.c i).g
    src := S
    dst := D
    src_deg := ?_
    dst_deg := ?_
    allowed_iff := fun _ _ => Iff.rfl
    label_eq := fun i l h => (edge (H.valid i) (H.valid l) h).2.2.2.symm
  }
  · intro i l h he
    obtain ⟨hx,ht,hp,_⟩ := edge (H.valid i) (H.valid l) h
    have hi := H.valid i
    have hl := H.valid l
    unfold Valid at hi hl
    simp [tag] at he
    apply le_antisymm
    · exact (H.greedy i l (by unfold Beats; omega)).1
    · exact (H.greedy l i (by unfold Beats; omega)).1
  · intro i l h he
    obtain ⟨hx,ht,hp,_⟩ := edge (H.valid i) (H.valid l) h
    have hi := H.valid i
    unfold Valid at hi
    simp only [tag,Prod.Lex.toLex_lt_toLex,lt_self_iff_false,true_and,false_or] at he
    obtain ⟨hl,hh⟩ := H.greedy i l (by unfold Beats; omega)
    refine ⟨lt_of_le_of_ne hl ?_,?_⟩
    · rintro rfl; omega
    · simp only [tag,Prod.Lex.toLex_le_toLex,OrderDual.toDual_lt_toDual,
        OrderDual.toDual_inj]
      exact hh
  · intro i
    have h := H.valid i
    unfold Valid at h
    unfold S src3
    rw [deg3 (by omega) (by omega)]
    omega
  · intro i
    have h := H.valid i
    unfold Valid at h
    exact deg3 (by omega) (by omega)

open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

def Dim3 : Prop := ∀ j, finrank ℂ (homogeneousSubmodule (Fin 3) ℂ j) = (j+3-1).choose (3-1)

theorem fromHist (dim : Dim3) (H : Hist b j A) :
    ∃ f : Fin r → Poly 3, (∀ i, (f i).IsHomogeneous (b i)) ∧ quotientDim f j ≤ mass A j := by
  obtain ⟨x,hx⟩ := simultaneous ({0} : Finset ℕ) (fun _ => (select3 H).toMatching)
  have hh := rank_bound (select3 H) x (hx 0 (by simp))
  refine ⟨_,form_hom b key3 x,?_⟩
  unfold quotientDim
  rw [dim j, show j+3-1=j+2 by omega, show 3-1=2 by rfl]
  have := H.size
  omega

def Live (b : Fin r → ℕ) (j : ℕ) : Prop := ∀ i < j, 0 < coeffE 3 b i
def Built (r : ℕ) : Prop := ∀ (b : Fin r → ℕ), (∀ i, 1 ≤ b i) →
    ∀ j, Live b j → ∃ A, Nonempty (Hist b j A) ∧ Initial A (prof b) j ∧
      (∀ p > j, A p = 0) ∧ (mass A j : ℤ) ≤ expected 3 b j

lemma live_expected (h : Live b j) : expected 3 b j = max (coeffE 3 b j) 0 := by
  unfold expected
  split
  · rename_i hh
    exact (max_eq_left (hh j le_rfl).le).symm
  · rename_i hh
    push Not at hh
    obtain ⟨i,hi,hc⟩ := hh
    rcases hi.eq_or_lt with rfl | hlt
    · omega
    · exact ((h i hlt).not_ge hc).elim

lemma built_upper (dim : Dim3) (hb : Built r) (b : Fin r → ℕ) (hd : ∀ i, 1 ≤ b i)
    (j : ℕ) : ∃ f : Fin r → Poly 3, (∀ i, (f i).IsHomogeneous (b i)) ∧
      quotientDim f j ≤ expected 3 b j := by
  classical
  by_cases h : Live b j
  · obtain ⟨A,⟨H⟩,_,_,hm⟩ := hb b hd j h
    obtain ⟨f,hf,hj⟩ := fromHist dim H
    exact ⟨f,hf,hj.trans hm⟩
  unfold Live at h
  push Not at h
  have he : ∃ i, coeffE 3 b i ≤ 0 := by obtain ⟨i,_,hi⟩ := h; exact ⟨i,hi⟩
  let i := Nat.find he
  have hi : coeffE 3 b i ≤ 0 := Nat.find_spec he
  have hij : i ≤ j := by
    obtain ⟨k,hk,hk'⟩ := h
    exact (Nat.find_min' he hk').trans hk.le
  have hl : Live b i := fun k hk => lt_of_not_ge (Nat.find_min he hk)
  obtain ⟨A,⟨H⟩,_,_,hm⟩ := hb b hd i hl
  obtain ⟨f,hf,hj⟩ := fromHist dim H
  rw [live_expected hl,max_eq_right hi] at hm
  refine ⟨f,hf,?_⟩
  rw [vanishing (hj.trans hm) hij,expected,if_neg (fun h => hi.not_gt (h i hij))]

lemma full_mass (j : ℕ) : (∑ p ∈ range (j+1), (p+1)) = (j+2).choose 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [sum_range_succ, ih, show j+1+2=j+2+1 by omega, Nat.choose_succ_succ (j+2) 1,
      Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

lemma empty_built : Built 0 := by
  intro b hd j hl
  let A : Width := fun p => if p ≤ j then p+1 else 0
  have hm : mass A j = (j+2).choose 2 := by
    rw [← full_mass]
    exact sum_congr rfl fun p hp => if_pos (Nat.le_of_lt_succ (mem_range.mp hp))
  have H : Hist b j A := {
    I := Fin 0
    c := Fin.elim0
    valid := fun i => Fin.elim0 i
    safe := fun i => Fin.elim0 i
    greedy := fun i => Fin.elim0 i
    size := by simp [hm]
  }
  refine ⟨A,⟨H⟩,⟨?_,?_⟩,?_,?_⟩
  · intro p; simp [prof,cap,A]; split <;> omega
  · intro p q hp hq _; simp [prof,cap,A,show p ≤ j by omega]
  · intro p hp; simp [A,hp.not_ge]
  · rw [hm,live_expected hl]
    apply le_max_of_le_left
    unfold coeffE
    rw [sum_eq_single (∅ : Finset (Fin 0))]
    · rw [sum_empty,card_empty]; simp [show j+3-1 = j+2 by omega]
    · intro s _ hs
      exact absurd (eq_empty_of_isEmpty s) hs
    · exact fun h => absurd (mem_univ _) h

/-- At a live degree j the shorter tuple is live as well. Its lower bound
at j-e controls the number of cells we can delete in degree j. -/
lemma build_step (dim : Dim3) (hu : UpTo 3 r) (hb : Built r) : Built (r+1) := by
  intro d hd j hl
  have hp := hd 0
  have ht : Live (Fin.tail d) j := by
    intro i hi
    exact tail_positive 3 d hp (j := i) (fun k hk => hl k (by omega)) i le_rfl
  have hd' : ∀ i, 1 ≤ Fin.tail d i := fun i => hd i.succ
  obtain ⟨A,⟨H⟩,hi,hz,hm⟩ := hb _ hd' j ht
  obtain ⟨C,hc,hi',hz',he⟩ := grow hp H hi hz
  refine ⟨C,hc,hi',hz',?_⟩
  rw [live_expected ht] at hm
  rw [live_expected hl,coeff_step,he]
  split_ifs with h
  · let k := j-d 0
    have hk : k < j := by unfold k; omega
    obtain ⟨D,⟨G⟩,hiD,_,_⟩ := hb _ hd' k (fun i hi => ht i (hi.trans hk))
    obtain ⟨f,hf,hf'⟩ := fromHist dim G
    have hlow := lower_of_upper (by decide : 1 ≤ 3) dim hu _ hd' f hf k
    rw [expected, if_pos (fun i hi => ht i (by omega))] at hlow
    change coeffE 3 (Fin.tail d) k ≤ quotientDim f k at hlow
    have hmass : mass D k ≤ mass (prof (Fin.tail d)) k :=
      sum_le_sum fun p _ => hiD.sub p
    have hpos := ht k hk
    unfold k at *
    omega
  · omega

theorem ternary (dim : Dim3) : Upper 3 := by
  have h (r : ℕ) : Built r ∧ UpTo 3 r := by
    induction r with
    | zero =>
      refine ⟨empty_built,?_⟩
      intro s hs
      obtain rfl : s = 0 := by omega
      exact built_upper dim empty_built
    | succ r ih =>
      have hb := build_step dim ih.2 ih.1
      refine ⟨hb,?_⟩
      intro s hs
      rcases hs.eq_or_lt with rfl|hlt
      · exact built_upper dim hb
      · exact ih.2 s (by omega)
  exact fun r => (h r).2 r le_rfl

end FrobergMatching

open FrobergMatching
theorem OMA.solution :
    OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1.H1 := by
  intro n r d hn hn' _ hd dim _
  interval_cases n
  · exact two_solution d hd dim
  · exact exact_of_upper (by decide) dim (ternary dim) d hd

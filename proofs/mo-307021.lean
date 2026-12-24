import OMAStatements.S_mo_307021

-- Problem: Can nonflat deformations of singularities always produce Cohen-Macaulay rings?
-- Upstream: formal-conjectures statements/mo-307021.lean:0 (declaration OMA.S_mo_307021.main)
-- Credit: @bdilouya

/- This refutes the fourth conjunct, asking for a Cohen-Macaulay total
   ring with one shared parameter. It does not refute the question on
   the complement or either assertion with independent parameters.

   We use the cyclic seven-vertex solid torus, with tetrahedra consisting
   of four successive vertices. See Basudeb Datta, The Mathematics Student,
   2013, p. 115, https://indianmathsoc.org/ms/mathstudent2013.pdf.
   Related background on cohomologically full rings and formal grade
   includes Dao, De Stefani and Ma (arXiv:1806.00536) and Asgharzadeh
   and Divaani-Aazar (arXiv:0807.5042).

   The argument here proves the needed obstruction directly. The signed
   differences on the cycle would be a coboundary if a regular sequence
   of length four existed. Annihilator stabilization allows the parameter
   to be a zero divisor. All local depth checks on the starting ring
   follow by gluing the coordinate rings along consecutive overlaps.
-/

noncomputable section
/-! A lifting obstruction for quotients by one element. -/
namespace Cycle
open RingTheory.Sequence
open scoped Pointwise
variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]

def d0 (t : ι → R) (v : M) (i : ι) := t i • v
def d1 (t : ι → R) (v : ι → M) (i j : ι) := t i • v j - t j • v i
def d2 (t : ι → R) (v : ι → ι → M) (i j k : ι) :=
  t i • v j k - t j • v i k + t k • v i j
def d3 (t : ι → R) (v : ι → ι → ι → M) (i j k l : ι) :=
  t i • v j k l - t j • v i k l + t k • v i j l - t l • v i j k

lemma vanish0 (t : ι → R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (len : 0 < rs.length)
    (mem : ∀ a ∈ rs, a ∈ (Ideal.span (Set.range t)).radical)
    (z : M) (hz : ∀ i, d0 t z i = 0) : z = 0 := by
  cases rs with
  | nil => simp at len
  | cons a rs =>
    obtain ⟨ha, _⟩ := (isWeaklyRegular_cons_iff _ _ _).mp reg
    have kill : ∀ r ∈ Ideal.span (Set.range t), r • z = 0 := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz i
      | zero => simp
      | add x y _ _ hx hy => rw [add_smul, hx, hy, zero_add]
      | smul x y _ hy => rw [smul_eq_mul, mul_smul, hy, smul_zero]
    obtain ⟨q, hq⟩ := mem a (by simp)
    specialize kill _ hq
    clear hq
    induction q with
    | zero => simpa using kill
    | succ q ih =>
      apply ih
      apply ha
      rw [pow_succ', mul_smul] at kill
      simpa using kill

lemma vanish1 (t : ι → R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (len : 1 < rs.length)
    (mem : ∀ a ∈ rs, a ∈ (Ideal.span (Set.range t)).radical)
    (z : ι → M) (hz : ∀ i j, d1 t z i j = 0) :
    ∃ u : M, ∀ i, d0 t u i = z i := by
  cases rs with
  | nil => simp at len
  | cons a rs =>
    obtain ⟨ha, hreg⟩ := (isWeaklyRegular_cons_iff _ _ _).mp reg
    have kill : ∀ r ∈ Ideal.span (Set.range t), ∃ u : M,
        ∀ i, d0 t u i = r • z i := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        refine ⟨z b, ?_⟩
        intro i
        have h := hz b i
        unfold d1 at h
        unfold d0
        linear_combination (norm := abel) -h
      | zero => exact ⟨0, by simp [d0]⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨v, hv⟩ := hy
        refine ⟨u+v, ?_⟩
        intro i
        rw [add_smul, ← hu, ← hv]
        simp only [d0, smul_add]

      | smul x y _ hy =>
        obtain ⟨u, hu⟩ := hy
        refine ⟨x • u, ?_⟩
        intro i
        rw [smul_eq_mul, mul_smul, ← hu]
        simp only [d0]
        module
    obtain ⟨q, hq⟩ := mem a (by simp)
    specialize kill _ hq
    clear hq
    induction q with
    | zero => simpa using kill
    | succ q ih =>
      apply ih
      obtain ⟨u, hu⟩ := kill
      let N : Submodule R M := a • (⊤ : Submodule R M)
      let π := N.mkQ
      let u' := π u
      have hzero : ∀ i, d0 t u' i = 0 := by
        intro i
        have h : π (d0 t u i) = 0 := by
          rw [hu, pow_succ', mul_smul]
          apply (Submodule.Quotient.mk_eq_zero N).mpr
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, trivial, rfl⟩
        simpa only [d0, map_sub, map_add, map_smul, u'] using h
      have tail : ∀ b ∈ rs, b ∈ (Ideal.span (Set.range t)).radical :=
        fun b hb => mem b (List.mem_cons_of_mem a hb)
      have hlen : 0 < rs.length := by simp only [List.length_cons] at len; omega
      have hz0 := vanish0 t hreg hlen tail u' hzero
      have hu0 : u ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hz0
      obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ a (⊤ : Submodule R M)).mp hu0
      refine ⟨w, ?_⟩
      intro i
      apply ha
      dsimp only
      rw [← mul_smul a (a^q), ← pow_succ', ← hu]
      simp only [d0]
      simp only [smul_comm a (t _), hw]

lemma vanish2 (t : ι → R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (len : 2 < rs.length)
    (mem : ∀ a ∈ rs, a ∈ (Ideal.span (Set.range t)).radical)
    (z : ι → ι → M) (hz : ∀ i j k, d2 t z i j k = 0) :
    ∃ u : ι → M, ∀ i j, d1 t u i j = z i j := by
  cases rs with
  | nil => simp at len
  | cons a rs =>
    obtain ⟨ha, hreg⟩ := (isWeaklyRegular_cons_iff _ _ _).mp reg
    have kill : ∀ r ∈ Ideal.span (Set.range t), ∃ u : ι → M,
        ∀ i j, d1 t u i j = r • z i j := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        refine ⟨z b, ?_⟩
        intro i j
        have h := hz b i j
        unfold d2 at h
        unfold d1
        linear_combination (norm := abel) -h
      | zero => exact ⟨0, by simp [d1]⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨v, hv⟩ := hy
        refine ⟨u+v, ?_⟩
        intro i j
        rw [add_smul, ← hu, ← hv]
        simp only [d1, Pi.add_apply, smul_add]
        abel
      | smul x y _ hy =>
        obtain ⟨u, hu⟩ := hy
        refine ⟨x • u, ?_⟩
        intro i j
        rw [smul_eq_mul, mul_smul, ← hu]
        simp only [d1, Pi.smul_apply]
        module
    obtain ⟨q, hq⟩ := mem a (by simp)
    specialize kill _ hq
    clear hq
    induction q with
    | zero => simpa using kill
    | succ q ih =>
      apply ih
      obtain ⟨u, hu⟩ := kill
      let N : Submodule R M := a • (⊤ : Submodule R M)
      let π := N.mkQ
      let u' := fun i => π (u i)
      have hzero : ∀ i j, d1 t u' i j = 0 := by
        intro i j
        have h : π (d1 t u i j) = 0 := by
          rw [hu, pow_succ', mul_smul]
          apply (Submodule.Quotient.mk_eq_zero N).mpr
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, trivial, rfl⟩
        simpa only [d1, map_sub, map_add, map_smul, u'] using h
      have tail : ∀ b ∈ rs, b ∈ (Ideal.span (Set.range t)).radical :=
        fun b hb => mem b (List.mem_cons_of_mem a hb)
      have hlen : 1 < rs.length := by simp only [List.length_cons] at len; omega
      obtain ⟨v, hv⟩ := vanish1 t hreg hlen tail u' hzero
      have hl : ∃ b : M, π b = v := by

        exact N.mkQ_surjective _
      obtain ⟨v₀, h₀⟩ := hl
      have hh : ∀ i, ∃ b : M, a • b = u i - d0 t v₀ i := by
        intro i
        have h : π (u i - d0 t v₀ i) = 0 := by
          rw [map_sub, sub_eq_zero]
          change u' i = _
          rw [← hv]
          simp only [d0, map_smul, h₀]
        have hh' := (Submodule.Quotient.mk_eq_zero N).mp h
        obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ a (⊤ : Submodule R M)).mp hh'
        exact ⟨b, hb⟩
      choose w hw using hh
      refine ⟨w, ?_⟩
      intro i j
      apply ha
      dsimp only
      rw [← mul_smul a (a^q), ← pow_succ', ← hu]
      simp only [d1, smul_sub]
      simp only [smul_comm a (t _), hw, d0]
      module

lemma vanish3 (t : ι → R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (len : 3 < rs.length)
    (mem : ∀ a ∈ rs, a ∈ (Ideal.span (Set.range t)).radical)
    (z : ι → ι → ι → M) (hz : ∀ i j k l, d3 t z i j k l = 0) :
    ∃ u : ι → ι → M, ∀ i j k, d2 t u i j k = z i j k := by
  cases rs with
  | nil => simp at len
  | cons a rs =>
    obtain ⟨ha, hreg⟩ := (isWeaklyRegular_cons_iff _ _ _).mp reg
    have kill : ∀ r ∈ Ideal.span (Set.range t), ∃ u : ι → ι → M,
        ∀ i j k, d2 t u i j k = r • z i j k := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        refine ⟨z b, ?_⟩
        intro i j k
        have h := hz b i j k
        unfold d3 at h
        unfold d2
        linear_combination (norm := abel) -h
      | zero => exact ⟨0, by simp [d2]⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨v, hv⟩ := hy
        refine ⟨u+v, ?_⟩
        intro i j k
        rw [add_smul, ← hu, ← hv]
        simp only [d2, Pi.add_apply, smul_add]
        abel
      | smul x y _ hy =>
        obtain ⟨u, hu⟩ := hy
        refine ⟨x • u, ?_⟩
        intro i j k
        rw [smul_eq_mul, mul_smul, ← hu]
        simp only [d2, Pi.smul_apply]
        module
    obtain ⟨q, hq⟩ := mem a (by simp)
    specialize kill _ hq
    clear hq
    induction q with
    | zero => simpa using kill
    | succ q ih =>
      apply ih
      obtain ⟨u, hu⟩ := kill
      let N : Submodule R M := a • (⊤ : Submodule R M)
      let π := N.mkQ
      let u' := fun i j => π (u i j)
      have hzero : ∀ i j k, d2 t u' i j k = 0 := by
        intro i j k
        have h : π (d2 t u i j k) = 0 := by
          rw [hu, pow_succ', mul_smul]
          apply (Submodule.Quotient.mk_eq_zero N).mpr
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, trivial, rfl⟩
        simpa only [d2, map_sub, map_add, map_smul, u'] using h
      have tail : ∀ b ∈ rs, b ∈ (Ideal.span (Set.range t)).radical :=
        fun b hb => mem b (List.mem_cons_of_mem a hb)
      have hlen : 2 < rs.length := by simp only [List.length_cons] at len; omega
      obtain ⟨v, hv⟩ := vanish2 t hreg hlen tail u' hzero
      have hl : ∀ i, ∃ b : M, π b = v i := by
        intro i
        exact N.mkQ_surjective _
      choose v₀ h₀ using hl
      have hh : ∀ i j, ∃ b : M, a • b = u i j - d1 t v₀ i j := by
        intro i j
        have h : π (u i j - d1 t v₀ i j) = 0 := by
          rw [map_sub, sub_eq_zero]
          change u' i j = _
          rw [← hv]
          simp only [d1, map_smul, map_sub, h₀]
        have hh' := (Submodule.Quotient.mk_eq_zero N).mp h
        obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ a (⊤ : Submodule R M)).mp hh'
        exact ⟨b, hb⟩
      choose w hw using hh
      refine ⟨w, ?_⟩
      intro i j k
      apply ha
      dsimp only
      rw [← mul_smul a (a^q), ← pow_succ', ← hu]
      simp only [d2, smul_sub, smul_add]
      simp only [smul_comm a (t _), hw, d1]
      module

end Cycle
end

noncomputable section
namespace Cycle
open RingTheory.Sequence
variable {R ι : Type} [CommRing R]

lemma stabilize [IsNoetherianRing R] (y : R) :
    ∃ n : ℕ, ∀ b : R, y^(n+1)*b = 0 → y^n*b = 0 := by
  let F : ℕ →o Submodule R R :=
    { toFun := fun n => LinearMap.ker (LinearMap.mulLeft R (y^n))
      monotone' := by
        intro i j hij b hb
        change y^i * b = 0 at hb
        change y^j * b = 0
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
        rw [pow_add, mul_comm, ← mul_assoc, mul_comm b, hb, zero_mul] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) F
  exact ⟨n, fun b hb => show b ∈ F n from (hn (n+1) (by omega)).symm ▸
    (show b ∈ F (n+1) from hb)⟩

/-- A cocycle modulo arbitrarily high powers of y must be a coboundary
modulo y when there is a regular sequence of length four. -/
theorem force (x : ι → R) (y : R) {rs : List R}
    (reg : IsWeaklyRegular R rs) (len : 3 < rs.length)
    (mem : ∀ a ∈ rs, a ∈ (Ideal.span (Set.range x)).radical)
    (n : ℕ) (stab : ∀ b : R, y^(n+1)*b = 0 → y^n*b = 0)
    (c : ι → ι → R)
    (hc : ∀ i j k, y^(n+1) ∣ d2 (fun i => x i ^ (n+1)) c i j k) :
    ∃ w : ι → R, ∀ i j, y ∣ c i j - (x i^(n+1)*w j - x j^(n+1)*w i) := by
  let t := fun i => x i ^ (n+1)
  have mem' : ∀ a ∈ rs, a ∈ (Ideal.span (Set.range t)).radical := by
    have h : (Ideal.span (Set.range x)).radical ≤ (Ideal.span (Set.range t)).radical := by
      rw [Ideal.radical_le_radical_iff, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨n+1, Ideal.subset_span (Set.mem_range_self i)⟩
    exact fun a ha => h (mem a ha)
  choose u hu using hc
  change ∀ i j k, d2 t c i j k = y^(n+1)*u i j k at hu
  let v := fun i j k => y^n * u i j k
  have hv : ∀ i j k l, d3 t v i j k l = 0 := by
    intro i j k l
    have h : y^(n+1) * d3 t u i j k l = 0 := by
      unfold d3
      simp only [smul_eq_mul, mul_sub, mul_add, mul_left_comm (y^(n+1)) (t _), ← hu]
      simp only [d2, smul_eq_mul]
      ring
    have h' := stab _ h
    simp only [d3, smul_eq_mul, mul_sub, mul_add, mul_left_comm (y^n) (t _)] at h'
    exact h'
  obtain ⟨b, hb⟩ := vanish3 t reg len mem' v hv
  let z := fun i j => c i j - y * b i j
  have hz : ∀ i j k, d2 t z i j k = 0 := by
    intro i j k
    have h := hu i j k
    rw [pow_succ', mul_assoc] at h
    change d2 t c i j k = y * v i j k at h
    rw [← hb] at h
    simp only [d2, smul_eq_mul] at h
    simp only [z, d2, smul_eq_mul]
    linear_combination h
  obtain ⟨w, hw⟩ := vanish2 t reg (by omega) mem' z hz
  refine ⟨w, fun i j => ⟨b i j, ?_⟩⟩
  change c i j - d1 t w i j = _
  rw [hw]
  exact sub_sub_cancel _ _

end Cycle
end

noncomputable section
/- Definitions and target copied from the pinned upstream statement.
   The proposition is a definition here and supplies no proof. -/
namespace OMA.S_mo_307021
open scoped ENat

def Target : Prop :=
    ∀ (n m : ℕ) (f : Fin m → Series n),
      (∀ i, MvPowerSeries.constantCoeff (f i) = 0) → IsS2 (Original f) →
        HasCohenMacaulayDeformation f (id : Fin m → Fin m) false ∧
        HasCohenMacaulayDeformation f (fun _ : Fin m => (0 : Fin 1)) false ∧
        HasCohenMacaulayDeformation f (id : Fin m → Fin m) true ∧
        HasCohenMacaulayDeformation f (fun _ : Fin m => (0 : Fin 1)) true

end OMA.S_mo_307021

namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
abbrev V := Fin 7
abbrev W := Fin 7 ⊕ Fin 1
abbrev Row := Fin 14
def a (s : Row) : V := ⟨s.val % 7, by omega⟩
def b (s : Row) : V := a s + (if s.val < 7 then 1 else 2)
def c (s : Row) : V := a s + 4
noncomputable def eqn (s : Row) : Series 7 := X (a s) * X (b s) * X (c s)
abbrev A := Original eqn
abbrev P := MvPowerSeries W ℂ
abbrev shared : Row → Fin 1 := fun _ => 0
abbrev B (g : Row → Series 7) := Deformation eqn g shared
abbrev J (g : Row → Series 7) : Ideal P := Ideal.span (Set.range (relation eqn g shared))
end Cycle
end

noncomputable section
namespace Cycle
open MvPowerSeries

/-- A series with zero constant coefficient lies in the variable ideal. -/
lemma span_variables {σ : Type} [Fintype σ] [DecidableEq σ] (f : MvPowerSeries σ ℂ)
    (h : MvPowerSeries.constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ ℂ)) := by
  let I := Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ ℂ))
  suffices aux : ∀ (s : Finset σ) (g : MvPowerSeries σ ℂ),
      (∀ m : σ →₀ ℕ, (∀ i ∈ s, m i = 0) → coeff m g = 0) → g ∈ I by
    refine aux Finset.univ f ?_
    intro m hm
    have hm0 : m = 0 := Finsupp.ext fun i => hm i (Finset.mem_univ i)
    rw [hm0, coeff_zero_eq_constantCoeff_apply]
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have hz : g = 0 := eq_zero_iff_forall_coeff_zero.mpr fun m => hg m (by simp)
    rw [hz]
    exact I.zero_mem
  | @insert i s _ ih =>
    intro g hg
    let q : MvPowerSeries σ ℂ := fun m => if m i = 0 then coeff m g else 0
    have hq : q ∈ I := by
      apply ih
      intro m hm
      change (if m i = 0 then coeff m g else 0) = 0
      split
      · rename_i hi
        exact hg m (by simpa only [Finset.forall_mem_insert] using And.intro hi hm)
      · rfl
    have hd : X i ∣ g - q := by
      refine X_dvd_iff.mpr ?_
      intro m hm
      rw [map_sub, sub_eq_zero]
      exact (if_pos hm).symm
    obtain ⟨r, hr⟩ := hd
    have hp : g - q ∈ I := hr.symm ▸ I.mul_mem_right r
      (Ideal.subset_span (Set.mem_range_self i))
    simpa only [sub_add_cancel] using I.add_mem hp hq

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
open RingTheory.Sequence
def step (i j : V) : ℤ := ((j.val + 10 - i.val) % 7 : ℕ) - (3 : ℤ)
def edge : W → W → ℤ
  | .inl i, .inl j => step i j
  | _, _ => 0

def var (g : Row → Series 7) (i : W) : B g := Ideal.Quotient.mk (J g) (X i)
abbrev aux : W := Sum.inr 0
def triple (i j k : V) (r : Row) : Prop :=
  (i = a r ∧ j = b r ∧ k = c r) ∨
  (i = a r ∧ k = b r ∧ j = c r) ∨
  (j = a r ∧ i = b r ∧ k = c r) ∨
  (j = a r ∧ k = b r ∧ i = c r) ∨
  (k = a r ∧ i = b r ∧ j = c r) ∨
  (k = a r ∧ j = b r ∧ i = c r)

instance (i j k : V) (r : Row) : Decidable (triple i j k r) := by unfold triple; infer_instance

set_option maxHeartbeats 1200000 in
lemma steps : ∀ i j k : V, step j k - step i k + step i j = 0 ∨ ∃ r, triple i j k r := by
  decide +kernel

lemma triple_dvd (g : Row → Series 7) (r : Row) :
    var g aux ∣ var g (.inl (a r)) * var g (.inl (b r)) * var g (.inl (c r)) := by
  let π := Ideal.Quotient.mk (J g)
  have h : π (relation eqn g shared r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self r))
  simp only [relation, eqn, map_mul, map_add, rename_X] at h
  refine ⟨-π (rename (R := ℂ) (Sum.inl : V → W) (g r)), ?_⟩
  exact (eq_neg_of_add_eq_zero_left h).trans (mul_neg (var g aux) (π (rename (R := ℂ) (Sum.inl : V → W) (g r)))).symm

lemma defect (g : Row → Series 7) (i j k : W) :
    edge j k - edge i k + edge i j = 0 ∨ var g aux ∣ var g i * var g j * var g k := by
  rcases i with i|i
  · rcases j with j|j
    · rcases k with k|k
      · rcases steps i j k with h|⟨r,h⟩
        · exact .inl h
        right
        rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
        all_goals convert triple_dvd g r using 1 <;> ring
      · right; rw [Subsingleton.elim k (0 : Fin 1)]; exact dvd_mul_left _ _
    · right; rw [Subsingleton.elim j (0 : Fin 1)]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · right; rw [Subsingleton.elim i (0 : Fin 1)]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

def chain (g : Row → Series 7) (q : ℕ) (i j : W) : B g :=
  var g i ^ q * var g j ^ q * (edge i j : B g)

lemma chain_dvd (g : Row → Series 7) (q : ℕ) (i j k : W) :
    var g aux ^ q ∣ d2 (fun i => var g i ^ q) (chain g q) i j k := by
  have h : d2 (fun i => var g i ^ q) (chain g q) i j k =
      (var g i * var g j * var g k)^q *
        ((edge j k - edge i k + edge i j : ℤ) : B g) := by
    simp only [d2, smul_eq_mul, chain, Int.cast_add, Int.cast_sub, mul_pow]
    ring
  rw [h]
  rcases defect g i j k with h0|hd
  · simp [h0]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
open RingTheory.Sequence

def mono (i : V) (q : ℕ) : W →₀ ℕ := Finsupp.single (Sum.inl i) q

lemma miss : ∀ (i j : V) (r : Row),
    (a r ≠ i ∧ a r ≠ j) ∨ (b r ≠ i ∧ b r ≠ j) ∨ (c r ≠ i ∧ c r ≠ j) := by
  decide +kernel

lemma kill (g : Row → Series 7) (i j : V) (q : ℕ) {f : P} (hf : f ∈ J g) :
    coeff (mono i q + mono j q) f = 0 := by
  suffices h : ∀ v ∈ J g, ∀ u : P, coeff (mono i q + mono j q) (v * u) = 0 by
    simpa using h f hf 1
  intro v hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, rfl⟩ := hz
    intro u
    simp only [relation, eqn, map_mul, rename_X, add_mul, map_add]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℂ))
    · have h0 (l : V) (hl : l ≠ i ∧ l ≠ j) : (mono i q + mono j q) (.inl l) = 0 := by
        simp [mono, Ne.symm hl.1, Ne.symm hl.2]
      rcases miss i j r with ha|hb|hc
      · exact X_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
          _ (h0 _ ha)
      · exact X_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          _ (h0 _ hb)
      · exact X_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _ (h0 _ hc)
    · apply X_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      simp [mono]
  | zero => simp
  | add x y hx hy h k => intro u; rw [add_mul, map_add, h, k, add_zero]
  | smul x y hy h => intro u; rw [smul_eq_mul, mul_comm x, mul_assoc]; exact h _

lemma extract (g : Row → Series 7) (q : ℕ) (i j : V) (u v : P)
    (he : var g aux ∣
        chain g q (.inl i) (.inl j) - (var g (.inl i)^q * Ideal.Quotient.mk (J g) v -
            var g (.inl j)^q * Ideal.Quotient.mk (J g) u)) :
    (step i j : ℂ) = coeff (mono j q) v - coeff (mono i q) u := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  let F : P := X (.inl i) ^ q * X (.inl j) ^ q * (step i j : P) -
    (X (.inl i) ^ q * v - X (.inl j) ^ q * u)
  have key : F - X aux * w ∈ J g := by
    apply Ideal.Quotient.eq.mp
    simp only [F, map_mul, map_pow, map_sub, map_intCast]
    exact hz
  have h := kill g i j q key
  have hy : coeff (mono i q + mono j q) (X aux * w) = 0 := by
    apply X_dvd_iff.mp (dvd_mul_right _ _)
    simp [aux, mono]
  have hi (l r : V) (w : P) :
      coeff (mono l q + mono r q) (X (.inl l)^q * w) = coeff (mono r q) w := by
    rw [X_pow_eq]
    exact (coeff_add_monomial_mul (mono l q) (mono r q) w 1).trans (one_mul _)
  rw [map_sub, hy, sub_zero] at h
  unfold F at h
  rw [map_sub, map_sub, mul_assoc, hi, hi, add_comm (mono i q), hi, X_pow_eq,
    coeff_monomial_mul, mono, if_pos le_rfl, tsub_self, one_mul, coeff_zero_eq_constantCoeff_apply,
    map_intCast] at h
  exact sub_eq_zero.mp h

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
open scoped ENat

/- Retain original indices k,...,3 and set all other variables to zero. -/
private def cutVar (k : ℕ) : W → P
  | .inl v => if k ≤ v.val ∧ v.val < 4 then X (Sum.inl v) else 0
  | .inr _ => 0

private lemma cutSubst (k : ℕ) : HasSubst (cutVar k) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (v | e)
  · simp only [cutVar]
    split <;> simp
  · simp [cutVar]

private def cut (k : ℕ) : P →+* P :=
  (substAlgHom (R := ℂ) (cutSubst k)).toRingHom

private lemma cut_X (k : ℕ) (j : W) : cut k (X j) = cutVar k j :=
  substAlgHom_X (R := ℂ) (cutSubst k) j

private lemma cut_twice (k : ℕ) (p : P) :
    cut (k+1) (cut k p) = cut (k+1) p := by
  have h : (fun j => cut (k+1) (cutVar k j)) = cutVar (k+1) := by
    funext j
    rcases j with v | e
    · simp only [cutVar]
      split
      · rw [cut_X, cutVar]
      · rw [map_zero, if_neg (by omega)]
    · simp [cutVar]
  simp only [cut, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    substAlgHom_apply] at h ⊢
  rw [subst_comp_subst_apply (cutSubst k) (cutSubst (k+1)), h]

private lemma cut_kills (g : Row → Series 7) (k : ℕ) :
    J g ≤ RingHom.ker (cut k) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨s, rfl⟩
  change cut k (relation eqn g shared s) = 0
  have omitVar : ∀ t : Row, 4 ≤ (a t).val ∨ 4 ≤ (b t).val ∨ 4 ≤ (c t).val := by
    decide
  simp only [relation, eqn, map_add, map_mul, rename_X, cut_X, cutVar,
    zero_mul, add_zero]
  rcases omitVar s with ha | hb | hc
  · rw [if_neg (by omega), zero_mul, zero_mul]
  · rw [if_neg (show ¬ (k ≤ (b s).val ∧ (b s).val < 4) by omega), mul_zero, zero_mul]
  · rw [if_neg (show ¬ (k ≤ (c s).val ∧ (c s).val < 4) by omega), mul_zero]

private def cutB (g : Row → Series 7) (k : ℕ) : B g →+* P :=
  Ideal.Quotient.lift (J g) (cut k) (fun _ he => cut_kills g k he)

private def cutPrime (g : Row → Series 7) (k : ℕ) : PrimeSpectrum (B g) :=
  letI : IsDomain P := NoZeroDivisors.to_isDomain P
  ⟨RingHom.ker (cutB g k), RingHom.ker_isPrime _⟩

private lemma cutPrime_step (g : Row → Series 7) (i : Fin 4) :
    cutPrime g i.val < cutPrime g (i.val+1) := by
  refine lt_of_le_not_ge ?_ ?_
  · change RingHom.ker (cutB g i.val) ≤ RingHom.ker (cutB g (i.val+1))
    intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change cut i.val p = 0 at hz
    change cut (i.val+1) p = 0
    rw [← cut_twice i.val, hz, map_zero]
  · change ¬ RingHom.ker (cutB g (i.val+1)) ≤ RingHom.ker (cutB g i.val)
    let v : V := ⟨i.val, by omega⟩
    let j : W := Sum.inl v
    have h₁ : cut (i.val+1) (X j) = 0 := by
      rw [cut_X]
      simp [j, v, cutVar]
    have h₂ : cut i.val (X j) = X j := by
      rw [cut_X]
      simp [j, v, cutVar, i.isLt]
    intro h
    have h₀ : cut i.val (X j) = 0 :=
      @h (Ideal.Quotient.mk (J g) (X j)) h₁
    rw [h₂] at h₀
    have hh := congrArg (coeff (Finsupp.single j 1)) h₀
    simp at hh

/-- Five consecutive coordinate restrictions give a chain of four strict inclusions. -/
lemma dimB (g : Row → Series 7) : ((4 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (B g) := by
  let chain : LTSeries (PrimeSpectrum (B g)) :=
    ⟨4, fun i => cutPrime g i.val, cutPrime_step g⟩
  exact Order.LTSeries.length_le_krullDim chain

end Cycle
end

noncomputable section
namespace Cycle

open OMA.S_mo_307021 MvPowerSeries
open scoped ENat

/-- In a local ring, a regular sequence in the localization at the closed
point transports back along the canonical equivalence. -/
private lemma regular_at_closed_point {R : Type} [CommRing R] [IsLocalRing R]
    (hd : ((4 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R)
    (cm : ∀ p : PrimeSpectrum R, IsCohenMacaulayAt p) :
    ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧ 3 < rs.length := by
  let p : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  let e : Localization.AtPrime p.asIdeal ≃+* R :=
    (IsLocalization.atUnits R p.asIdeal.primeCompl (S := Localization.AtPrime p.asIdeal)
      (fun _ hx => IsLocalRing.notMem_maximalIdeal.mp hx)).symm.toRingEquiv
  obtain ⟨s, hs, he⟩ := cm p
  have he' : ((4 : ℕ∞) : WithBot ℕ∞) ≤ ((s.length : ℕ∞) : WithBot ℕ∞) := by
    rw [he, ringKrullDim_eq_of_ringEquiv e]
    exact hd
  have hlen : 4 ≤ s.length := by exact_mod_cast (WithBot.coe_le_coe.mp he')
  refine ⟨s.map e, ?_, by rw [List.length_map]; exact Nat.lt_of_succ_le hlen⟩
  exact (e.toAddEquiv.isRegular_congr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun r _ x => e.map_mul r x).mp hs

/-- Failure of the whole-spectrum shared-variable conjunct refutes the conjunction. -/
lemma bridge (hS : IsS2 A)
    (hd : ∀ g : Row → Series 7, ((4 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (B g))
    (bad : ∀ (g : Row → Series 7) (rs : List (B g)),
      RingTheory.Sequence.IsRegular (B g) rs → 3 < rs.length → False) :
    ¬ Target := by
  intro hall
  have hconst : ∀ i, constantCoeff (eqn i) = 0 := by
    intro i
    simp [eqn]
  obtain ⟨g, _, hcm⟩ := (hall 7 14 eqn hconst hS).2.2.2
  have : _root_.Nontrivial (B g) := by
    rcases subsingleton_or_nontrivial (B g) with h | h
    · exact False.elim (WithBot.not_coe_le_bot _ ((hd g).trans_eq
        ringKrullDim_eq_bot_of_subsingleton))
    · exact h
  have : IsLocalRing (B g) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (J g)) Ideal.Quotient.mk_surjective
  obtain ⟨rs, hreg, hlen⟩ := regular_at_closed_point (hd g) (fun p => hcm p (.inl rfl))
  exact bad g rs hreg hlen

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
open RingTheory.Sequence

lemma not_difference (p : V → ℂ) (hp : ∀ i j, (step i j : ℂ) = p j - p i) : False := by
  have one (i j : V) (e : step i j = 1) : (1 : ℂ) = p j - p i := by
    simpa only [e, Int.cast_one] using hp i j
  have h : (7 : ℂ) = 0 := by
    linear_combination one 0 1 (by decide) + one 1 2 (by decide) +
      one 2 3 (by decide) + one 3 4 (by decide) + one 4 5 (by decide) +
      one 5 6 (by decide) + one 6 0 (by decide)
  norm_num at h

lemma in_span (g : Row → Series 7) (rs : List (B g)) (reg : IsRegular (B g) rs)
    (z : B g) (hz : z ∈ rs) : z ∈ (Ideal.span (Set.range (var g))).radical := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := J g) z
  have hf : constantCoeff f = 0 := by
    by_contra he
    have hu : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr he)
    have hm := hu.map (Ideal.Quotient.mk (J g))
    have ht : Ideal.ofList rs = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span hz) hm
    exact reg.top_ne_smul (by rw [ht, Submodule.top_smul])
  apply Ideal.le_radical
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (J g)) (span_variables f hf)
  rw [Ideal.map_span, ← Set.range_comp] at h
  exact h

/-- For all perturbations, even those with nonzero constant terms,
no regular sequence in the deformed local ring has length four or more. -/
theorem bad (g : Row → Series 7) (rs : List (B g)) (reg : IsRegular (B g) rs)
    (len : 3 < rs.length) : False := by
  let : IsNoetherianRing P := inferInstance
  let : IsNoetherianRing (B g) := isNoetherianRing_of_surjective P (B g) (Ideal.Quotient.mk (J g)) Ideal.Quotient.mk_surjective
  obtain ⟨n, hn⟩ := stabilize (var g aux)
  obtain ⟨w, hw⟩ := force (var g) (var g aux) reg.toIsWeaklyRegular len
    (in_span g rs reg) n hn (chain g (n+1)) (chain_dvd g (n+1))
  have h : ∀ i : V, ∃ f : P, Ideal.Quotient.mk (J g) f = w (.inl i) :=
    fun _ => Ideal.Quotient.mk_surjective _
  choose u hu using h
  apply not_difference (fun i => coeff (mono i (n+1)) (u i))
  intro i j
  apply extract g (n+1) i j (u i) (u j)
  rw [hu, hu]
  exact hw _ _

theorem conditional_disproof (h : IsS2 A) : ¬ Target := bridge h dimB bad

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
open scoped Classical

def face (i : V) : Set V := {j | (j - i).val < 4}

def coord (s : Set V) : Ideal (Series 7) := Ideal.span (X '' sᶜ)

/-- Split a series into pieces supported on the multiples of each generator. -/
private lemma mono_mem {ι : Type} (I : Ideal (Series 7)) (e : ι → V →₀ ℕ)
    (t : Finset ι) (he : ∀ i ∈ t, monomial (e i) 1 ∈ I) (p : Series 7)
    (hp : ∀ m, (∀ i ∈ t, ¬e i ≤ m) → coeff m p = 0) : p ∈ I := by
  induction t using Finset.induction_on generalizing p with
  | empty =>
    have hz : p = 0 := eq_zero_iff_forall_coeff_zero.mpr fun m => hp m (by simp)
    exact hz.symm ▸ I.zero_mem
  | @insert i t _ ih =>
    let q : Series 7 := fun m => if e i ≤ m then 0 else coeff m p
    have hq : q ∈ I := by
      apply ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
      intro m hm
      change (if e i ≤ m then 0 else coeff m p) = 0
      split
      · rfl
      · rename_i h
        exact hp m (by simpa only [Finset.forall_mem_insert] using And.intro h hm)
    let r : Series 7 := fun m => coeff (m + e i) p
    have hd : p - q = monomial (e i) 1 * r := by
      ext m
      rw [map_sub, coeff_monomial_mul]
      change coeff m p - (if e i ≤ m then 0 else coeff m p) =
        if e i ≤ m then 1 * coeff (m - e i + e i) p else 0
      split <;> simp_all only [tsub_add_cancel_of_le, one_mul, sub_zero, sub_self]
    have hu := I.mul_mem_right r (he i (Finset.mem_insert_self _ _))
    rw [← hd] at hu
    simpa only [sub_add_cancel] using I.add_mem hu hq

def supported (s : Set V) (m : V →₀ ℕ) : Prop := ∀ i, i ∉ s → m i = 0

private lemma supported_sum (s : Set V) (m n : V →₀ ℕ) :
    supported s (m+n) ↔ supported s m ∧ supported s n := by
  simp only [supported, Finsupp.add_apply, Nat.add_eq_zero_iff, forall_and]

private def retain (s : Set V) (p : Series 7) : Series 7 :=
  fun m => if supported s m then coeff m p else 0

/-- Project onto the series supported in a set of variables. -/
def projectFace (s : Set V) : Series 7 →+* Series 7 where
  toFun := retain s
  map_zero' := by ext m; change (if supported s m then coeff m (0 : Series 7) else 0) = _; simp
  map_one' := by
    ext m
    change (if supported s m then coeff m (1 : Series 7) else 0) = _
    by_cases hm : m = 0
    · subst m; simp [supported]
    · simp [coeff_one, hm]
  map_add' p q := by
    ext m
    rw [map_add]
    change (if supported s m then coeff m (p+q) else 0) =
      (if supported s m then coeff m p else 0) + (if supported s m then coeff m q else 0)
    split <;> simp
  map_mul' p q := by
    ext m
    change (if supported s m then coeff m (p*q) else 0) = _
    rw [coeff_mul, coeff_mul]
    split
    · rename_i hm
      apply Finset.sum_congr rfl
      rintro ⟨u,v⟩ huv
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      obtain ⟨hu, hv⟩ := (supported_sum s u v).mp (huv.symm ▸ hm)
      change coeff u p * coeff v q = (if supported s u then coeff u p else 0) *
        (if supported s v then coeff v q else 0)
      rw [if_pos hu, if_pos hv]
    · rename_i hm
      symm
      apply Finset.sum_eq_zero
      rintro ⟨u,v⟩ huv
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      have h : ¬(supported s u ∧ supported s v) := by rwa [← supported_sum, huv]
      change (if supported s u then coeff u p else 0) *
        (if supported s v then coeff v q else 0) = 0
      by_cases hu : supported s u
      · rw [if_neg (show ¬supported s v from fun hv => h ⟨hu,hv⟩), mul_zero]
      · rw [if_neg hu, zero_mul]

lemma coeff_projectFace (s : Set V) (p : Series 7) (m : V →₀ ℕ) :
    coeff m (projectFace s p) = if supported s m then coeff m p else 0 := rfl

lemma coord_eq_ker (s : Set V) : coord s = RingHom.ker (projectFace s) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,hi,rfl⟩
    change projectFace s (X i) = 0
    ext m
    rw [coeff_projectFace, map_zero]
    split
    · rename_i hm
      exact X_dvd_iff.mp (dvd_refl _) m (hm i hi)
    · rfl
  · intro p hp
    change projectFace s p = 0 at hp
    refine mono_mem (coord s) (fun i => Finsupp.single i 1)
      (Finset.univ.filter fun i => i ∉ s) ?_ p ?_
    · intro i hi
      exact Ideal.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    · intro m hm
      have hs : supported s m := by
        intro i hi
        have h := hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        simpa [Finsupp.single_le_iff] using h
      have h := congrArg (coeff m) hp
      rwa [coeff_projectFace, if_pos hs, map_zero] at h

lemma coord_prime (s : Set V) : (coord s).IsPrime := by
  let : IsDomain (Series 7) := NoZeroDivisors.to_isDomain _
  rw [coord_eq_ker]
  exact RingHom.ker_isPrime _

set_option maxHeartbeats 1500000 in
private lemma support_cases : ∀ t : Finset V,
    (∃ i : V, ∀ j ∈ t, (j - i).val < 4) ∨
    ∃ r : Row, a r ∈ t ∧ b r ∈ t ∧ c r ∈ t := by
  decide +kernel

lemma mem_coord_iff (s : Set V) (p : Series 7) :
    p ∈ coord s ↔ ∀ m, supported s m → coeff m p = 0 := by
  rw [coord_eq_ker, RingHom.mem_ker]
  constructor
  · intro hp m hm
    have h := congrArg (coeff m) hp
    rwa [coeff_projectFace, if_pos hm, map_zero] at h
  · intro hp
    ext m
    rw [coeff_projectFace, map_zero]
    split
    · exact hp m ‹_›
    · rfl

lemma supported_iff (s : Set V) (m : V →₀ ℕ) :
    supported s m ↔ (m.support : Set V) ⊆ s := by
  constructor
  · intro h i hi
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (h i hn)
  · intro h i hi
    by_contra hn
    exact hi (h (Finsupp.mem_support_iff.mpr hn))

lemma mem_coord_support (s : Set V) (p : Series 7) :
    p ∈ coord s ↔ ∀ m : V →₀ ℕ, (m.support : Set V) ⊆ s → coeff m p = 0 := by
  simp only [mem_coord_iff, supported_iff]

lemma coord_X (s : Set V) (j : V) (h : j ∉ s) : X j ∈ coord s :=
  Ideal.subset_span ⟨j, h, rfl⟩

private def tripleExp (r : Row) : V →₀ ℕ :=
  Finsupp.single (a r) 1 + Finsupp.single (b r) 1 + Finsupp.single (c r) 1

private lemma tripleExp_le (r : Row) (m : V →₀ ℕ) (ha : a r ∈ m.support)
    (hb : b r ∈ m.support) (hc : c r ∈ m.support) : tripleExp r ≤ m := by
  have dist : ∀ t : Row, a t ≠ b t ∧ a t ≠ c t ∧ b t ≠ c t := by decide
  obtain ⟨hab,hac,hbc⟩ := dist r
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  rw [Finsupp.mem_support_iff] at ha hb hc
  intro j
  simp only [tripleExp, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> first | omega | contradiction

lemma ideal_faces : Ideal.span (Set.range eqn) = ⨅ i : V, coord (face i) := by
  apply le_antisymm
  · refine le_iInf fun i => Ideal.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    have hout : ∀ j : V, ∀ t : Row, ¬(a t - j).val < 4 ∨ ¬(b t - j).val < 4 ∨
        ¬(c t - j).val < 4 := by decide +kernel
    unfold eqn
    rcases hout i r with ha | hb | hc
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (coord_X (face i) (a r) ha))
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (coord_X (face i) (b r) hb))
    · exact Ideal.mul_mem_left _ _ (coord_X (face i) (c r) hc)
  · intro p hp
    refine mono_mem _ tripleExp Finset.univ ?_ p ?_
    · intro r _
      have h : eqn r = monomial (tripleExp r) 1 := by
        simp only [eqn, X, monomial_mul_monomial, one_mul, tripleExp]
      rw [← h]
      exact Ideal.subset_span (Set.mem_range_self _)
    · intro m hm
      rcases support_cases m.support with ⟨i,hi⟩ | ⟨r,ha,hb,hc⟩
      · have hpi : p ∈ coord (face i) := iInf_le (fun j => coord (face j)) i hp
        refine (mem_coord_iff (face i) p).mp hpi m ?_
        intro j hj
        by_contra h
        exact hj (hi j (Finsupp.mem_support_iff.mpr h))
      · exact (hm r (Finset.mem_univ r) (tripleExp_le r m ha hb hc)).elim

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
open scoped ENat

private lemma grow_coord_height (s : Set V) (j : V) (hj : j ∉ s) :
    (coord (insert j s)).height + 1 ≤ (coord s).height := by
  have h₁ := coord_prime s
  have h₂ := coord_prime (insert j s)
  apply Ideal.height_add_one_le_of_lt_of_isPrime
  apply lt_of_le_not_ge
  · exact Ideal.span_mono (Set.image_mono (Set.compl_subset_compl.mpr (Set.subset_insert j s)))
  · intro h
    have hx := h (coord_X s j hj)
    have hz := (mem_coord_iff (insert j s) _).mp hx (Finsupp.single j 1) (by
      intro i hi
      have hne : j ≠ i := by rintro rfl; exact hi (Set.mem_insert _ _)
      simp [hne])
    simp at hz

/-- The omitted coordinates supply three strict steps below each face ideal. -/
lemma face_height_lower (i : V) : 3 ≤ (coord (face i)).height := by
  have facts : ∀ j : V, 4 ≤ (j+4-j).val ∧ 4 ≤ (j+5-j).val ∧
      4 ≤ (j+6-j).val ∧ j+5 ≠ j+4 ∧ j+6 ≠ j+4 ∧ j+6 ≠ j+5 := by decide
  obtain ⟨h4,h5,h6,h54,h64,h65⟩ := facts i
  have h₁ := grow_coord_height (face i) (i+4) (not_lt.mpr h4)
  have h₂ := grow_coord_height (insert (i+4) (face i)) (i+5)
    (fun h => (Set.mem_insert_iff.mp h).elim h54 (not_lt.mpr h5))
  have h₃ := grow_coord_height (insert (i+5) (insert (i+4) (face i))) (i+6)
    (fun h => (Set.mem_insert_iff.mp h).elim h65 (fun hg =>
      (Set.mem_insert_iff.mp hg).elim h64 (not_lt.mpr h6)))
  apply le_trans _ h₁
  apply le_trans _ (add_le_add_left h₂ 1)
  apply le_trans _ (add_le_add_left (add_le_add_left h₃ 1) 1)
  change (0 : ℕ∞) + 1 + 1 + 1 ≤ _
  exact add_le_add_left (add_le_add_left (add_le_add_left (show (0 : ℕ∞) ≤ _
    from bot_le) 1) 1) 1

lemma lift_height (p : Ideal A) [p.IsPrime] (d : ℕ) (h : (d : ℕ∞) ≤ p.height) :
    ((d+3 : ℕ) : ℕ∞) ≤ (Ideal.comap (Ideal.Quotient.mk (Ideal.span (Set.range eqn))) p).height := by
  let π := Ideal.Quotient.mk (Ideal.span (Set.range eqn))
  change _ ≤ (Ideal.comap π p).height
  induction d generalizing p with
  | zero =>
    have hp : Ideal.span (Set.range eqn) ≤ Ideal.comap π p := by
      intro x hx
      change π x ∈ p
      rw [show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact p.zero_mem
    have hq : (⨅ i : V, coord (face i)) ≤ Ideal.comap π p := ideal_faces.ge.trans hp
    have hf : Finset.univ.inf (fun i => coord (face i)) ≤ Ideal.comap π p := by
      simpa only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true] using hq
    obtain ⟨i,_,hi⟩ := (Ideal.IsPrime.inf_le' (inferInstance : (Ideal.comap π p).IsPrime)).mp hf
    exact (face_height_lower i).trans (Ideal.height_mono hi)
  | succ d ih =>
    have hn : ¬p.height ≤ (d : ℕ∞) := by
      rw [Nat.cast_succ, ENat.natCast_add_one_le_iff] at h
      exact not_le.mpr h
    rw [Ideal.height_le_iff] at hn
    push Not at hn
    obtain ⟨q,hq,hlt,hh⟩ := hn
    have hs : Ideal.comap π q < Ideal.comap π p :=
      (Ideal.orderEmbeddingOfSurjective π Ideal.Quotient.mk_surjective).strictMono hlt
    rw [show d.succ + 3 = (d+3).succ by omega, Nat.cast_succ]
    exact (add_le_add_left (ih q hh) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hs)

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries

abbrev Base := Series 7
abbrev originalIdeal : Ideal Base := Ideal.span (Set.range eqn)
def joint (i : V) := face i ∩ face (i+1)
abbrev D (i : V) := Base ⧸ coord (face i)
abbrev T (i : V) := Base ⧸ coord (joint i)

lemma reverse_coord {s t : Set V} (h : t ⊆ s) : coord s ≤ coord t :=
  Ideal.span_mono (Set.image_mono (Set.compl_subset_compl.mpr h))

def restrictAll (hI : originalIdeal = ⨅ i, coord (face i)) : A →ₗ[Base] (∀ i, D i) :=
  LinearMap.pi fun i => (Ideal.Quotient.factorₐ Base
    (show originalIdeal ≤ coord (face i) from hI.le.trans (iInf_le _ i))).toLinearMap

def compareAll : (∀ i, D i) →ₗ[Base] (∀ i, T i) := LinearMap.pi fun i =>
  ((Ideal.Quotient.factorₐ Base
    (reverse_coord (show joint i ⊆ face i from Set.inter_subset_left))).toLinearMap.comp
       (LinearMap.proj i)) -
  ((Ideal.Quotient.factorₐ Base
    (reverse_coord (show joint i ⊆ face (i+1) from Set.inter_subset_right))).toLinearMap.comp
       (LinearMap.proj (i+1)))

lemma inj_restrict (hI : originalIdeal = ⨅ i, coord (face i)) :
    Function.Injective (restrictAll hI) := by
  intro u v huv
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective (I:=originalIdeal) u
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective (I:=originalIdeal) v
  apply Ideal.Quotient.eq.mpr
  rw [hI]
  exact (Submodule.mem_iInf _).mpr fun i => Ideal.Quotient.eq.mp
    (show Ideal.Quotient.mk (coord (face i)) f = Ideal.Quotient.mk (coord (face i)) g from
      congrFun huv i)

lemma supported_between {m : V →₀ ℕ} {i j k : V}
    (hi : supported (face i) m) (hj : supported (face j) m)
    (h : ∀ l : V, (l-i).val < 4 → (l-j).val < 4 → (l-k).val < 4) :
    supported (face k) m := by
  intro l hl
  by_cases a : l ∈ face i
  · by_cases b : l ∈ face j
    · exact (hl (h l a b)).elim
    · exact hj l b
  · exact hi l a

lemma constant_on_face {m : V →₀ ℕ} {p : V → Base}
    (hp : ∀ i, supported (joint i) m → coeff m (p i) = coeff m (p (i+1))) :
    ∀ i j : V, supported (face i) m → supported (face j) m →
      coeff m (p i) = coeff m (p j) := by
  have step (i : V) (hi : supported (face i) m) (hj : supported (face (i+1)) m) :
      coeff m (p i) = coeff m (p (i+1)) := by
    apply hp
    intro l hl
    by_cases a : l ∈ face i
    · exact hj l (fun b => hl ⟨a,b⟩)
    exact hi l a
  have fwd (i : V) (hi : supported (face i) m) (k : V) (hk : supported (face k) m)
      (alt : k = i ∨ k = i+1 ∨ k = i+1+1 ∨ k = i+1+1+1) :
      coeff m (p i) = coeff m (p k) := by
    have u : supported (face (i+1)) m ∨ k = i := by
      by_cases h : k = i
      · exact .inr h
      left
      exact supported_between hi hk ((show ∀ a b : V,
        (b = a ∨ b = a+1 ∨ b = a+1+1 ∨ b = a+1+1+1) → b ≠ a →
          ∀ l : V, (l-a).val < 4 → (l-b).val < 4 → (l-(a+1)).val < 4 by decide +kernel)
        i k alt h)
    rcases u with hu|rfl
    · apply (step i hi hu).trans
      rcases alt with rfl|rfl|rfl|rfl
      · exact (step _ hi hu).symm
      · rfl
      · exact step _ hu hk
      · have hmid : supported (face (i+1+1)) m :=
          supported_between hu hk ((show ∀ a l : V, (l-a).val < 4 →
            (l-(a+1+1)).val < 4 → (l-(a+1)).val < 4 by decide +kernel) (i+1))
        exact (step _ hu hmid).trans (step _ hmid hk)
    · rfl
  intro i j hi hj
  rcases (show ∀ i j : V, (j = i ∨ j = i+1 ∨ j = i+1+1 ∨ j = i+1+1+1) ∨
      (i = j ∨ i = j+1 ∨ i = j+1+1 ∨ i = j+1+1+1) by decide +kernel) i j with h|h
  · exact fwd i hi j hj h
  · exact (fwd j hj i hi h).symm

lemma glue_exact (hI : originalIdeal = ⨅ i, coord (face i))
    (crit : ∀ (s : Set V) (p : Base), p ∈ coord s ↔
      ∀ m, supported s m → coeff m p = 0) :
    Function.Exact (restrictAll hI) compareAll := by
  classical
  intro z
  constructor
  · intro hz
    choose p hp using (fun i => Ideal.Quotient.mk_surjective (I:=coord (face i)) (z i))
    have h (i : V) : p i - p (i+1) ∈ coord (joint i) := by
      apply Ideal.Quotient.eq.mp
      have hh := congrFun hz i
      rw [← show (fun i => Ideal.Quotient.mk (coord (face i)) (p i)) = z from funext hp] at hh
      exact sub_eq_zero.mp hh
    let q : Base := fun m => if e : ∃ i, supported (face i) m
      then coeff m (p e.choose) else 0
    refine ⟨Ideal.Quotient.mk originalIdeal q, ?_⟩
    funext i
    rw [← hp i]
    change Ideal.Quotient.mk (coord (face i)) q = _
    apply Ideal.Quotient.eq.mpr
    apply (crit _ _).mpr
    intro m hm
    rw [map_sub, sub_eq_zero]
    have e : ∃ j, supported (face j) m := ⟨i,hm⟩
    change q m = _
    dsimp only [q]
    rw [dif_pos e]
    apply constant_on_face _ _ _ e.choose_spec hm
    intro k hk
    have hh := (crit _ _).mp (h k) m hk
    rwa [map_sub, sub_eq_zero] at hh
  · rintro ⟨u, rfl⟩
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective (I:=originalIdeal) u
    funext i
    exact sub_self (Ideal.Quotient.mk (coord (joint i)) f)
end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries IsLocalRing RingTheory.Sequence
open scoped ENat
variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
lemma series_variable_max (i : σ) :
    (X i : MvPowerSeries σ ℂ) ∈ maximalIdeal (MvPowerSeries σ ℂ) := by
  rw [mem_maximalIdeal]
  change ¬ IsUnit (X i : MvPowerSeries σ ℂ)
  simp [isUnit_iff_constantCoeff]

/-- Krull's height theorem applied to the variable generators. -/
lemma series_height_le (σ : Type) [Fintype σ] [DecidableEq σ] :
    (maximalIdeal (MvPowerSeries σ ℂ)).height ≤ (Fintype.card σ : ℕ∞) := by
  let I := maximalIdeal (MvPowerSeries σ ℂ)
  let v := (MvPowerSeries.X : σ → MvPowerSeries σ ℂ)
  have hspan : I = Ideal.span (Set.range v) := by
    apply le_antisymm
    · intro f hf
      apply span_variables
      by_contra hn
      exact notMem_maximalIdeal.mpr (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)) hf
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact series_variable_max i
  have hrank : I.spanFinrank ≤ Fintype.card σ := by
    rw [hspan, ← Ideal.submodule_span_eq]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range v)).trans ?_
    rw [Set.ncard_range_of_injective (f := v) (fun _ _ h => X_inj.mp h)]
    simp
  exact (I.height_le_spanFinrank (maximalIdeal.isMaximal _).ne_top).trans
    (by exact_mod_cast hrank)

lemma series_dim_le (σ : Type) [Fintype σ] [DecidableEq σ] :
    ringKrullDim (MvPowerSeries σ ℂ) ≤ ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr (series_height_le σ)

private abbrev killed (s : Set σ) : Ideal (MvPowerSeries σ ℂ) :=
  Ideal.span (X '' s)

omit [Fintype σ] [DecidableEq σ] in
private lemma killed_coeff (s : Set σ) (f : MvPowerSeries σ ℂ) (hf : f ∈ killed s)
    (m : σ →₀ ℕ) (hm : ∀ i ∈ s, m i = 0) : coeff m f = 0 := by
  suffices ∀ y, coeff m (f * y) = 0 by simpa using this 1
  change f ∈ Submodule.span (MvPowerSeries σ ℂ) (X '' s) at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    intro y
    exact X_dvd_iff.mp (dvd_mul_right _ y) m (hm _ hi)
  | zero => simp
  | add x y _ _ hx hy =>
    intro z
    rw [add_mul, map_add, hx z, hy z, zero_add]
  | smul a x _ hx =>
    intro z
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hx _

private lemma of_killed_coeff (s : Set σ) (f : MvPowerSeries σ ℂ)
    (hf : ∀ m : σ →₀ ℕ, (∀ i ∈ s, m i = 0) → coeff m f = 0) : f ∈ killed s := by
  let I := killed s
  suffices aux : ∀ (t : Finset σ) (g : MvPowerSeries σ ℂ),
      (∀ i ∈ t, i ∈ s) →
      (∀ m : σ →₀ ℕ, (∀ i ∈ t, m i = 0) → coeff m g = 0) → g ∈ I by
    apply aux (Set.toFinite s).toFinset f
    · simp
    · simpa using hf
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro g _ hg
    have hz : g = 0 := eq_zero_iff_forall_coeff_zero.mpr fun m => hg m (by simp)
    rw [hz]
    exact I.zero_mem
  | @insert i t _ ih =>
    intro g hx hg
    let q : MvPowerSeries σ ℂ := fun m => if m i = 0 then coeff m g else 0
    have hq : q ∈ I := by
      apply ih _ (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      intro m hm
      change (if m i = 0 then coeff m g else 0) = 0
      split
      · rename_i hi
        exact hg m (by simpa only [Finset.forall_mem_insert] using And.intro hi hm)
      · rfl
    have hd : X i ∣ g - q := by
      refine X_dvd_iff.mpr ?_
      intro m hm
      rw [map_sub, sub_eq_zero]
      exact (if_pos hm).symm
    obtain ⟨r, hr⟩ := hd
    have hxi : (X i : MvPowerSeries σ ℂ) ∈ I :=
      Ideal.subset_span ⟨i, hx i (Finset.mem_insert_self _ _), rfl⟩
    have hp : g - q ∈ I := hr.symm ▸ I.mul_mem_right r hxi
    simpa only [sub_add_cancel] using I.add_mem hp hq

private lemma variable_cancel (s : Set σ) (j : σ) (hj : j ∉ s) (f : MvPowerSeries σ ℂ)
    (hf : X j * f ∈ killed s) : f ∈ killed s := by
  apply of_killed_coeff
  intro m hm
  have hcoeff := killed_coeff s _ hf (Finsupp.single j 1 + m) (by
    intro i hi
    have hji : j ≠ i := by rintro rfl; exact hj hi
    simp [hji, hm i hi])
  rw [X_def, coeff_add_monomial_mul, one_mul] at hcoeff
  exact hcoeff

private lemma mem_mk_smul {R : Type} [CommRing R] (I J : Ideal R) (x : R) :
    (Submodule.Quotient.mk x : R ⧸ I) ∈ J • (⊤ : Submodule R (R ⧸ I)) ↔ x ∈ J ⊔ I := by
  have aux : (J • (⊤ : Submodule R (R ⧸ I))) = Submodule.map I.mkQ J := by
    have H := Submodule.map_smul'' J (⊤ : Submodule R R) I.mkQ
    rw [Submodule.map_top, Submodule.range_mkQ, Ideal.smul_eq_mul, Ideal.mul_top] at H
    exact H.symm
  rw [aux]
  change x ∈ Submodule.comap I.mkQ (Submodule.map I.mkQ J) ↔ _
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ]

omit [Fintype σ] [DecidableEq σ] in
private lemma prev_ideal (xs : List σ) :
    Ideal.ofList (xs.map (X : σ → MvPowerSeries σ ℂ)) = killed {i | i ∈ xs} := by
  unfold Ideal.ofList killed
  congr 1
  ext
  exact List.mem_map

private lemma after_previous (s : Set σ) (xs : List σ) (j : σ)
    (hj : j ∈ s) (hp : j ∉ xs) :
    IsSMulRegular ((MvPowerSeries σ ℂ ⧸ killed sᶜ) ⧸
      (Ideal.ofList (xs.map (X : σ → MvPowerSeries σ ℂ)) • ⊤ : Submodule (MvPowerSeries σ ℂ)
        (MvPowerSeries σ ℂ ⧸ killed sᶜ))) (X j : MvPowerSeries σ ℂ) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (killed sᶜ) x
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mem_mk_smul, prev_ideal] at hx
  rw [mem_mk_smul, prev_ideal]
  have hu : killed {i | i ∈ xs} ⊔ killed sᶜ = killed ({i | i ∈ xs} ∪ sᶜ) := by
    rw [killed, killed, killed, Set.image_union, Ideal.span_union]
  rw [hu] at hx ⊢
  exact variable_cancel _ j (by simp [hp, hj]) _ hx

/-- Distinct surviving variables are regular in any order. -/
lemma series_coord_regular (s : Set σ) (xs : List σ) (hn : xs.Nodup)
    (hs : ∀ j ∈ xs, j ∈ s) :
    RingTheory.Sequence.IsRegular (MvPowerSeries σ ℂ ⧸ Ideal.span ((X : σ → MvPowerSeries σ ℂ) '' sᶜ))
      (xs.map (X : σ → MvPowerSeries σ ℂ)) := by
  have hle : killed sᶜ ≤ maximalIdeal (MvPowerSeries σ ℂ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    exact series_variable_max j
  have hnt : _root_.Nontrivial (MvPowerSeries σ ℂ ⧸ Ideal.span ((X : σ → MvPowerSeries σ ℂ) '' sᶜ)) :=
    Submodule.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal _).ne_top hle)
  apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
  · intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact series_variable_max i
  constructor
  intro i hi
  have hi' : i < xs.length := by simpa using hi
  rw [← List.map_take, List.getElem_map]
  apply after_previous s (xs.take i) xs[i] (hs _ (List.getElem_mem hi'))
  intro h
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at he
  have heq := hn.getElem_inj_iff.mp he
  simp only [List.length_take] at hk
  omega

lemma series7_height_le : (maximalIdeal (Series 7)).height ≤ 7 := by
  simpa [V] using series_height_le (Fin 7)

/-- Use the surviving variables of a face as a regular sequence over the ambient ring. -/
lemma coord_depth (s : Set V) :
    ∃ rs : List (Series 7), rs.length = s.ncard ∧
      (∀ r ∈ rs, r ∈ maximalIdeal (Series 7)) ∧
      RingTheory.Sequence.IsRegular (Series 7 ⧸ Ideal.span ((X : V → Series 7) '' sᶜ)) rs := by
  let t := (Set.toFinite s).toFinset
  refine ⟨t.toList.map X, ?_, ?_, series_coord_regular s _ t.nodup_toList ?_⟩
  · rw [List.length_map, Finset.length_toList, Set.ncard_eq_toFinset_card]
  · intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact series_variable_max i
  · simp [t]

end Cycle
end

noncomputable section
namespace Cycle
open RingTheory.Sequence IsLocalRing
open scoped Pointwise ENat

section General
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]

lemma above_associated {p : Ideal R} (hp : IsAssociatedPrime p M)
    {x : R} (hx : x ∈ maximalIdeal R) (hr : IsSMulRegular M x) :
    ∃ q : Ideal R, IsAssociatedPrime q (QuotSMulTop x M) ∧ p < q := by
  obtain ⟨hprime, a, ha⟩ := isAssociatedPrime_iff.mp hp
  let N : Submodule R M :=
    { carrier := {v | ∀ r ∈ p, r • v = 0}
      add_mem' := fun {u v} hu hv r hr => by rw [smul_add, hu r hr, hv r hr, add_zero]
      zero_mem' := fun r _ => smul_zero r
      smul_mem' := fun r _ hv t ht => by rw [smul_comm, hv t ht, smul_zero] }
  have hna : a ∈ N := by
    intro r h
    rw [ha, Submodule.mem_colon_singleton] at h
    exact h
  have hne : a ≠ 0 := by
    rintro rfl
    exact hprime.ne_top (by simp [ha])
  have hn : ¬ N ≤ x • (⊤ : Submodule R M) := by
    intro h
    have eq : N = x • N := by
      apply le_antisymm
      · intro v hv
        obtain ⟨w, _, rfl⟩ := h hv
        refine ⟨w, ?_, rfl⟩
        intro r hpr
        apply hr.right_eq_zero_of_smul
        rw [smul_comm]
        exact hv r hpr
      · rintro v ⟨w, hw, rfl⟩
        exact N.smul_mem _ hw
    have bot := Submodule.eq_bot_of_eq_pointwise_smul_of_mem_jacobson_annihilator
      (IsNoetherian.noetherian _) eq (maximalIdeal_le_jacobson _ hx)
    exact hne (Submodule.mem_bot _ |>.mp (bot ▸ hna))
  obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.mp hn
  let v' : QuotSMulTop x M := Submodule.Quotient.mk v
  have hv0 : v' ≠ 0 := fun e => hv' (Submodule.Quotient.mk_eq_zero _ |>.mp e)
  obtain ⟨q, hq, hi⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R v' hv0
  refine ⟨q, hq, lt_of_le_of_ne ?_ ?_⟩
  · intro r h
    apply hi
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Submodule.Quotient.mk (r • v) = (0 : QuotSMulTop x M)
    rw [show r • v = 0 from hv r h]
    rfl
  · have hxq : x ∈ q := by
      apply hi
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Submodule.Quotient.mk (x • v) = (0 : QuotSMulTop x M)
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, Submodule.mem_top, rfl⟩
    intro e
    rw [← e, ha, Submodule.mem_colon_singleton] at hxq
    exact hne (hr.right_eq_zero_of_smul hxq)

lemma height_add_depth_le {p : Ideal R} (hp : IsAssociatedPrime p M) {rs : List R}
    (mem : ∀ x ∈ rs, x ∈ maximalIdeal R) (reg : IsWeaklyRegular M rs) :
    p.height + rs.length ≤ (maximalIdeal R).height := by
  induction rs generalizing p M with
  | nil =>
    simpa using Ideal.height_mono (le_maximalIdeal hp.isPrime.ne_top)
  | cons x xs ih =>
    rw [isWeaklyRegular_cons_iff] at reg
    obtain ⟨q, hq, hlt⟩ := above_associated hp (mem _ List.mem_cons_self) reg.1
    have := hp.isPrime
    have := hq.isPrime
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (xs.length : ℕ∞), ← add_assoc]
    exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime hlt) _).trans
      (ih hq (fun r h => mem _ (List.mem_cons_of_mem _ h)) reg.2)

open CategoryTheory Abelian Limits

/-- A regular element of the maximal ideal costs at most one unit of depth. -/
lemma depth_quot_smul {x : R} (hx : x ∈ maximalIdeal R) (hr : IsSMulRegular M x)
    {rs : List R} (mem : ∀ a ∈ rs, a ∈ maximalIdeal R) (reg : IsRegular M rs)
    {d : ℕ} (len : rs.length = d+1) :
    ∃ ss : List R, ss.length = d ∧ (∀ a ∈ ss, a ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) ss := by
  have := reg.nontrivial
  have := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  let I := maximalIdeal R
  let N := ModuleCat.of R (R ⧸ I)
  have hN : Module.support R N = PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have base : I • (⊤ : Submodule R M) < ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (maximalIdeal_le_jacobson _)).symm.lt_top
  have next : I • (⊤ : Submodule R (QuotSMulTop x M)) < ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (maximalIdeal_le_jacobson _)).symm.lt_top
  have he := ModuleCat.subsingleton_ext_of_exists_isRegular I N hN.subset
    (ModuleCat.of R M) base rs mem reg
  refine ModuleCat.exists_isRegular_of_exists_subsingleton_ext I d
    (ModuleCat.of R (QuotSMulTop x M)) next N hN ?_
  intro i hi
  have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (he i (by omega))
  have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (he (i+1) (by omega))
  have seq := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) hr
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' N seq i (i+1) rfl)
    (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma avoid_primes (P : Ideal R) (S : Set (Ideal R)) (sfin : S.Finite)
    (pr : ∀ p ∈ S, p.IsPrime) (h : ∀ p ∈ S, ¬ P ≤ p) :
    ∃ x ∈ P, ∀ p ∈ S, x ∉ p := by
  by_contra! hc
  have hsub : (P : Set R) ⊆ ⋃ p ∈ S, (p : Set R) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := hc x hx
    exact Set.mem_iUnion₂_of_mem hp hxp
  obtain ⟨p, hp, hl⟩ := (Ideal.subset_union_prime_finite sfin
    (f := id) P P (fun _ hi _ _ => pr _ hi)).mp hsub
  exact h p hp hl

variable {ι κ : Type} [Finite ι] [Finite κ]
variable (D : ι → Type) [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]
    [∀ i, Module.Finite R (D i)]
variable (T : κ → Type) [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
    [∀ i, Module.Finite R (T i)]

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma bad_primes (R : Type) [CommRing R] [IsNoetherianRing R]
    (F : ι → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Finite R (F i)] :
    (⋃ i, associatedPrimes R (F i)).Finite ∧
    (∀ p ∈ ⋃ i, associatedPrimes R (F i), p.IsPrime) ∧
    (∀ x : R, (∀ p ∈ ⋃ i, associatedPrimes R (F i), x ∉ p) →
      ∀ i, IsSMulRegular (F i) x) := by
  refine ⟨Set.finite_iUnion (fun i => associatedPrimes.finite R (F i)), ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact IsAssociatedPrime.isPrime hi
  · intro x h i
    by_contra hn
    have hx : x ∈ ⋃ p ∈ associatedPrimes R (F i), (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]
      exact hn
    obtain ⟨p, hp, hh⟩ := Set.mem_iUnion₂.mp hx
    exact h p (Set.mem_iUnion.mpr ⟨i, hp⟩) hh

omit [Finite ι] in
lemma low_bad_primes {P : Ideal R}
    {n : ℕ} (hi : (maximalIdeal R).height < P.height + n)
    (regs : ∀ i, ∃ rs : List R, rs.length = n ∧ (∀ x ∈ rs, x ∈ maximalIdeal R) ∧
      IsRegular (D i) rs) :
    ∀ p ∈ ⋃ i, associatedPrimes R (D i), ¬ P ≤ p := by
  intro p hp hP
  obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hp
  obtain ⟨rs, hl, hm, hr⟩ := regs i
  have hh := height_add_depth_le (AssociatedPrimes.mem_iff.mp hi') hm hr.toIsWeaklyRegular
  rw [hl] at hh
  exact hi.not_ge ((add_le_add_left (Ideal.height_mono hP) _).trans hh)

omit [Module.Finite R M] [IsNoetherianRing R] [IsLocalRing R] [Finite ι] [Finite κ]
  [∀ i, Module.Finite R (D i)] [∀ i, Module.Finite R (T i)] in
lemma two_regular_of_glue
    (f : M →ₗ[R] (∀ i, D i)) (g : (∀ i, D i) →ₗ[R] (∀ i, T i))
    (hin : Function.Injective f) (hex : Function.Exact f g)
    (x y : R) (hx : ∀ i, IsSMulRegular (D i) x) (ht : ∀ i, IsSMulRegular (T i) x)
    (hy : ∀ i, IsSMulRegular (QuotSMulTop x (D i)) y) :
    IsWeaklyRegular M [x,y] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff]
  refine ⟨IsSMulRegular.of_injective f hin (fun _ _ h => funext fun i =>
    hx i (congrFun h i)), ?_, IsWeaklyRegular.nil _ _⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  rintro a ⟨b, _, h⟩
  have hdiv (i : ι) : f a i ∈ x • (⊤ : Submodule R (D i)) := by
    apply mem_of_isSMulRegular_quotient_of_smul_mem (hy i)
    refine ⟨f b i, Submodule.mem_top, ?_⟩
    change x • b = y • a at h
    have e := congrArg f h
    rw [map_smul, map_smul] at e
    exact congrFun e i
  choose z _ hz using hdiv
  have hxz : x • z = f a := funext hz
  have hg : g z = 0 := by
    have hzero : x • g z = 0 := by
      rw [← map_smul, hxz]
      exact (hex _).mpr ⟨a, rfl⟩
    exact funext fun i => (ht i).right_eq_zero_of_smul (congrFun hzero i)
  obtain ⟨u, hu⟩ := (hex _).mp hg
  refine ⟨u, Submodule.mem_top, hin ?_⟩
  change f (x • u) = f a
  rw [map_smul, hu, hxz]

omit [Module.Finite R M] in
/-- Construct one or two regular elements in a high prime of the ambient ring,
given a compatible system of depth-four components and depth-three overlaps. -/
lemma regular_of_facets (P : Ideal R) [P.IsPrime]
    (bound : (maximalIdeal R).height ≤ 7)
    (f : M →ₗ[R] (∀ i, D i)) (g : (∀ i, D i) →ₗ[R] (∀ i, T i))
    (hin : Function.Injective f) (hex : Function.Exact f g)
    (regD : ∀ i, ∃ rs : List R, rs.length = 4 ∧ (∀ x ∈ rs, x ∈ maximalIdeal R) ∧
      IsRegular (D i) rs)
    (regT : ∀ i, ∃ rs : List R, rs.length = 3 ∧ (∀ x ∈ rs, x ∈ maximalIdeal R) ∧
      IsRegular (T i) rs)
    (d : ℕ) (hd : d ≤ 2) (hdim : 3 + (d : ℕ∞) ≤ P.height) :
    ∃ rs : List R, rs.length = d ∧ (∀ x ∈ rs, x ∈ P) ∧ IsWeaklyRegular M rs := by
  obtain ⟨hf, hpr, hgood⟩ := bad_primes R D
  obtain ⟨htf, htpr, htgood⟩ := bad_primes R T
  by_cases h0 : d = 0
  · exact ⟨[], h0.symm, by simp, IsWeaklyRegular.nil _ _⟩
  have hone : (3 : ℕ∞) + 1 ≤ P.height := by
    apply le_trans _ hdim
    exact add_le_add_right (by exact_mod_cast (show 1 ≤ d by omega)) _
  have four : (maximalIdeal R).height < P.height + (↑(4 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt bound <| lt_of_lt_of_le (by norm_num : (7 : ℕ∞) < 3 + 1 + ↑(4 : ℕ))
      (add_le_add_left hone _)
  have hD := low_bad_primes D four regD
  by_cases h1 : d = 1
  · obtain ⟨x, hx, hxD⟩ := avoid_primes P _ hf hpr hD
    refine ⟨[x], h1.symm, by simp [hx], ?_⟩
    rw [isWeaklyRegular_cons_iff]
    exact ⟨IsSMulRegular.of_injective f hin fun _ _ e =>
      funext fun i => hgood x hxD i (congrFun e i), IsWeaklyRegular.nil _ _⟩
  have h2 : d = 2 := by omega
  subst d
  have three : (maximalIdeal R).height < P.height + (↑(3 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt bound <| lt_of_lt_of_le (by norm_num : (7 : ℕ∞) < 3 + ↑(2 : ℕ) + ↑(3 : ℕ))
      (add_le_add_left hdim _)
  have hT := low_bad_primes T three regT
  obtain ⟨x, hx, havoid⟩ := avoid_primes P _ (hf.union htf)
    (fun q h => h.elim (hpr q) (htpr q)) (fun q h => h.elim (hD q) (hT q))
  have hxD := hgood x (fun q hq => havoid q (Or.inl hq))
  have hxT := htgood x (fun q hq => havoid q (Or.inr hq))
  let F := fun i => QuotSMulTop x (D i)
  obtain ⟨hf', hpr', hgood'⟩ := bad_primes R F
  have hF := low_bad_primes F three (fun i => by
    obtain ⟨rs, hl, hm, hr⟩ := regD i
    exact depth_quot_smul (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hx)
      (hxD i) hm hr hl)
  obtain ⟨y, hy, hyD⟩ := avoid_primes P _ hf' hpr' hF
  exact ⟨[x,y], rfl, by simp [hx,hy],
    two_regular_of_glue D T f g hin hex x y hxD hxT (hgood' y hyD)⟩

lemma s2_of_facets {S : Type} [CommRing S] [Algebra R S]
    (bound : (maximalIdeal R).height ≤ 7)
    (f : S →ₗ[R] (∀ i, D i)) (g : (∀ i, D i) →ₗ[R] (∀ i, T i))
    (hin : Function.Injective f) (hex : Function.Exact f g)
    (regD : ∀ i, ∃ rs : List R, rs.length = 4 ∧ (∀ x ∈ rs, x ∈ maximalIdeal R) ∧
      IsRegular (D i) rs)
    (regT : ∀ i, ∃ rs : List R, rs.length = 3 ∧ (∀ x ∈ rs, x ∈ maximalIdeal R) ∧
      IsRegular (T i) rs)
    (high : ∀ p : PrimeSpectrum S,
      3 + p.asIdeal.height ≤ (p.asIdeal.comap (algebraMap R S)).height) :
    OMA.S_mo_307021.IsS2 S := by
  intro p d hd hdim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, WithBot.coe_le_coe] at hdim
  obtain ⟨rs, hl, hm, hr⟩ := regular_of_facets D T (p.asIdeal.comap (algebraMap R S))
    bound f g hin hex regD regT d hd ((add_le_add_right hdim 3).trans (high p))
  have hreg := (isWeaklyRegular_map_algebraMap_iff (R := R) (S := S) S rs).mpr hr
  refine ⟨_, ?_, hreg.isRegular_of_isLocalization_of_mem
    (Localization.AtPrime p.asIdeal) p.asIdeal ?_⟩
  · simp only [List.length_map, hl]
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hm x hx

end General

end Cycle
end

noncomputable section
namespace Cycle
open OMA.S_mo_307021 MvPowerSeries
open scoped ENat

lemma face_size (i : V) : (face i).ncard = 4 := by
  have e : face i = ↑(Finset.univ.filter (fun j : V => (j-i).val < 4)) := by
    ext j
    simp [face]
  rw [e, Set.ncard_coe_finset]
  exact (show ∀ k : V, (Finset.univ.filter (fun j : V => (j-k).val < 4)).card = 4
    by decide +kernel) i

lemma joint_size (i : V) : (joint i).ncard = 3 := by
  have e : joint i = ↑(Finset.univ.filter (fun j : V =>
      (j-i).val < 4 ∧ (j-(i+1)).val < 4)) := by
    ext j
    simp [joint,face]
  rw [e, Set.ncard_coe_finset]
  exact (show ∀ k : V, (Finset.univ.filter (fun j : V =>
    (j-k).val < 4 ∧ (j-(k+1)).val < 4)).card = 3 by decide +kernel) i

theorem valid : IsS2 A := by
  refine s2_of_facets D T series7_height_le (restrictAll ideal_faces)
    compareAll (inj_restrict ideal_faces) (glue_exact ideal_faces mem_coord_iff) ?_ ?_ ?_
  · intro i
    have h := coord_depth (face i)
    rw [face_size] at h
    exact h
  · intro i
    have h := coord_depth (joint i)
    rw [joint_size] at h
    exact h
  · intro p
    let : IsNoetherianRing A := isNoetherianRing_of_surjective Base A
      (Ideal.Quotient.mk originalIdeal) Ideal.Quotient.mk_surjective
    have eq := ENat.natCast_toNat (Ideal.height_ne_top_of_isPrime (I:=p.asIdeal))
    have le := lift_height p.asIdeal _ eq.le
    rw [Nat.cast_add, eq, add_comm] at le
    push_cast at le
    exact le

theorem negative : ¬ Target := conditional_disproof valid

end Cycle
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307021.main) := by
  exact Cycle.negative

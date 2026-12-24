import OMAStatements.S_mo_421707
import Mathlib

-- Problem: Number of tautologies of a given size?
-- Upstream: formal-conjectures statements/mo-421707.lean:0 (declaration OMA.S_mo_421707.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof sketch

DISPROOF. The target quantifies over all finite complete signatures; it fails for {K, NAND}
(two binary connectives, K x y = true, NAND x y = !(x && y); NAND alone is complete).
K-headed formulas are tautologies, and those of size >= 4 are substitution instances of the
size-3 tautology K x0 x1, hence reducible. Swapping the top connective NAND -> K commutes with
renaming and is injective, so NAND-headed tautology orbits inject into K-headed orbits; every
tautology of size >= 2 is K- or NAND-headed. So at least half the tautology orbits of each size
n >= 4 are reducible and the ratio is <= 1/2. Tautologies exist in every size 2j+3, and orbit sets
are finite (rename variables into range n by swaps), so the filter is nontrivial: no limit 1.
-/

/-! ## Disproof

The target quantifies over every finite complete signature. It fails for the signature
`{K, NAND}` of two binary connectives, `K x y = true` and `NAND x y = !(x && y)`.

* Every `K`-headed formula is a tautology, and one of size `≥ 4` is a substitution instance of
  the smaller tautology `K x₀ x₁` (size 3), so it is reducible.
* Swapping the top connective `NAND ↦ K` commutes with renaming, so it maps the renaming orbits
  of `NAND`-headed tautologies injectively into the orbits of `K`-headed formulas.
* Hence, for every size `n ≥ 4`, at least half of the tautology orbits are `K`-headed and
  reducible: the ratio in the target is `≤ 1/2`.
* Tautologies exist in every odd size `2j + 3` (the chain `K (K (… ) x₀) x₀`), and the set of
  renaming orbits of a given size is finite (rename the variables into `{0, …, n-1}`), so the
  filter in the target is not trivial and the ratio cannot tend to `1`.
-/

namespace OMA.D421707

open OMA.S_mo_421707

section general

variable {C : Type} {arity : C → ℕ}

@[simp] lemma size_var {V : Type} (v : V) : (Formula.var v : Formula C arity V).size = 1 := rfl

@[simp] lemma size_app {V : Type} (op : C) (f : Fin (arity op) → Formula C arity V) :
    (Formula.app op f).size = 1 + ∑ i, (f i).size := rfl

@[simp] lemma subst_var' {V W : Type} (r : V → Formula C arity W) (v : V) :
    (Formula.var v).subst r = r v := rfl

@[simp] lemma subst_app' {V W : Type} (r : V → Formula C arity W) (op : C)
    (f : Fin (arity op) → Formula C arity V) :
    (Formula.app op f).subst r = Formula.app op (fun i => (f i).subst r) := rfl

lemma size_pos {V : Type} (φ : Formula C arity V) : 1 ≤ φ.size := by
  cases φ with
  | var v => simp
  | app op f => simp

/-- Renaming the variables by a permutation. -/
noncomputable def ren (e : Equiv.Perm ℕ) (φ : Formula C arity ℕ) : Formula C arity ℕ :=
  φ.subst (fun x => Formula.var (e x))

lemma size_ren (e : Equiv.Perm ℕ) (φ : Formula C arity ℕ) : (ren e φ).size = φ.size := by
  induction φ with
  | var v => rfl
  | app op f ih =>
    simp only [ren, subst_app', size_app] at ih ⊢
    simp only [ih]

lemma ren_mul (e e' : Equiv.Perm ℕ) (φ : Formula C arity ℕ) :
    ren e' (ren e φ) = ren (e' * e) φ := by
  induction φ with
  | var v => rfl
  | app op f ih =>
    simp only [ren, subst_app'] at ih ⊢
    congr 1
    funext i
    exact ih i

lemma ren_one (φ : Formula C arity ℕ) : ren 1 φ = φ := by
  induction φ with
  | var v => rfl
  | app op f ih =>
    simp only [ren, subst_app'] at ih ⊢
    congr 1
    funext i
    exact ih i

lemma mem_orbit_self (φ : Formula C arity ℕ) : φ ∈ renamingOrbit φ :=
  ⟨1, ren_one φ⟩

lemma orbit_ren (e : Equiv.Perm ℕ) (φ : Formula C arity ℕ) :
    renamingOrbit (ren e φ) = renamingOrbit φ := by
  ext ψ
  simp only [renamingOrbit, Set.mem_range]
  constructor
  · rintro ⟨e', rfl⟩
    exact ⟨e' * e, (ren_mul e e' φ).symm⟩
  · rintro ⟨e', rfl⟩
    refine ⟨e' * e⁻¹, ?_⟩
    show ren (e' * e⁻¹) (ren e φ) = ren e' φ
    rw [ren_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- The set of variables of a formula. -/
noncomputable def vars : Formula C arity ℕ → Finset ℕ :=
  Formula.rec (motive := fun _ => Finset ℕ) (fun v => {v})
    (fun _ _ ih => Finset.univ.biUnion ih)

@[simp] lemma vars_var (v : ℕ) : vars (Formula.var v : Formula C arity ℕ) = {v} := rfl

@[simp] lemma vars_app (op : C) (f : Fin (arity op) → Formula C arity ℕ) :
    vars (Formula.app op f) = Finset.univ.biUnion (fun i => vars (f i)) := rfl

lemma card_vars_le (φ : Formula C arity ℕ) : (vars φ).card ≤ φ.size := by
  induction φ with
  | var v => simp
  | app op f ih =>
    rw [vars_app, size_app]
    calc (Finset.univ.biUnion fun i => vars (f i)).card ≤ ∑ i, (vars (f i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i, (f i).size := Finset.sum_le_sum (fun i _ => ih i)
      _ ≤ 1 + ∑ i, (f i).size := Nat.le_add_left _ _

lemma vars_ren (e : Equiv.Perm ℕ) (φ : Formula C arity ℕ) :
    vars (ren e φ) = (vars φ).image e := by
  induction φ with
  | var v => simp [ren]
  | app op f ih =>
    simp only [ren, subst_app', vars_app] at ih ⊢
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, ih]
    constructor
    · rintro ⟨i, w, hw, rfl⟩
      exact ⟨w, ⟨i, hw⟩, rfl⟩
    · rintro ⟨w, ⟨i, hw⟩, rfl⟩
      exact ⟨i, w, hw, rfl⟩

/-- A finite set of naturals of size `≤ n` can be moved below `n` by a permutation. -/
lemma exists_perm_lt (n : ℕ) : ∀ (k : ℕ) (s : Finset ℕ), (s.filter (fun x => n ≤ x)).card = k →
    s.card ≤ n → ∃ e : Equiv.Perm ℕ, ∀ x ∈ s, e x < n := by
  intro k
  induction k with
  | zero =>
    intro s hk _
    refine ⟨1, fun x hx => ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk
    simpa using hk hx
  | succ k ih =>
    intro s hk hs
    obtain ⟨x, hx⟩ : (s.filter (fun x => n ≤ x)).Nonempty := by
      rw [← Finset.card_pos, hk]; omega
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨y, hy, hys⟩ : ∃ y < n, y ∉ s := by
      by_contra hcon
      push Not at hcon
      have h1 : insert x (Finset.range n) ⊆ s := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_range] at hz
        rcases hz with rfl | hz
        · exact hx'.1
        · exact hcon z hz
      have h2 := Finset.card_le_card h1
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range] at h2
      omega
    have hcard : (s.image (Equiv.swap x y)).card = s.card :=
      Finset.card_image_of_injective _ (Equiv.injective _)
    have hfilt : (s.image (Equiv.swap x y)).filter (fun z => n ≤ z) =
        (s.filter (fun z => n ≤ z)).erase x := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hz⟩
        by_cases hwx : w = x
        · rw [hwx, Equiv.swap_apply_left] at hz; omega
        · by_cases hwy : w = y
          · exact absurd (hwy ▸ hw) hys
          · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy] at hz ⊢
            exact ⟨hwx, hw, hz⟩
      · rintro ⟨hzx, hz, hnz⟩
        refine ⟨⟨z, hz, ?_⟩, hnz⟩
        have hzy : z ≠ y := by rintro rfl; omega
        exact Equiv.swap_apply_of_ne_of_ne hzx hzy
    have hk' : ((s.image (Equiv.swap x y)).filter (fun z => n ≤ z)).card = k := by
      rw [hfilt, Finset.card_erase_of_mem hx, hk]; simp
    obtain ⟨e, he⟩ := ih _ hk' (by rw [hcard]; exact hs)
    refine ⟨e * Equiv.swap x y, fun z hz => ?_⟩
    rw [Equiv.Perm.mul_apply]
    exact he _ (Finset.mem_image_of_mem _ hz)

lemma exists_ren_small (φ : Formula C arity ℕ) :
    ∃ e : Equiv.Perm ℕ, vars (ren e φ) ⊆ Finset.range φ.size := by
  obtain ⟨e, he⟩ := exists_perm_lt φ.size _ (vars φ) rfl (card_vars_le φ)
  refine ⟨e, ?_⟩
  rw [vars_ren]
  intro z hz
  rw [Finset.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact Finset.mem_range.mpr (he w hw)

lemma finite_bounded [Finite C] (N : ℕ) : ∀ m : ℕ,
    {φ : Formula C arity ℕ | φ.size ≤ m ∧ vars φ ⊆ Finset.range N}.Finite := by
  intro m
  induction m with
  | zero =>
    convert Set.finite_empty
    ext φ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h
    have := size_pos φ
    omega
  | succ m ih =>
    have hU : (⋃ op : C, (Formula.app op) '' (Set.pi Set.univ
        (fun _ : Fin (arity op) =>
          {φ : Formula C arity ℕ | φ.size ≤ m ∧ vars φ ⊆ Finset.range N}))).Finite :=
      Set.finite_iUnion (fun op => (Set.Finite.pi (fun _ => ih)).image _)
    have hV : (Set.range (fun v : Fin N => (Formula.var (v : ℕ) : Formula C arity ℕ))).Finite :=
      Set.finite_range _
    refine (hV.union hU).subset ?_
    intro φ hφ
    obtain ⟨hsz, hv⟩ := hφ
    cases φ with
    | var v =>
      left
      have : v < N := by simpa using hv
      exact ⟨⟨v, this⟩, rfl⟩
    | app op f =>
      right
      refine Set.mem_iUnion.mpr ⟨op, f, ?_, rfl⟩
      intro i _
      refine ⟨?_, ?_⟩
      · rw [size_app] at hsz
        have : (f i).size ≤ ∑ j, (f j).size :=
          Finset.single_le_sum (f := fun j => (f j).size) (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        omega
      · intro z hz
        apply hv
        rw [vars_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩

lemma finite_orbits [Finite C] (n : ℕ) (P : Formula C arity ℕ → Prop) :
    (renamingOrbit '' {φ : Formula C arity ℕ | φ.size = n ∧ P φ}).Finite := by
  refine ((finite_bounded n n).image renamingOrbit).subset ?_
  rintro O ⟨φ, ⟨hsz, -⟩, rfl⟩
  obtain ⟨e, he⟩ := exists_ren_small φ
  refine ⟨ren e φ, ⟨by rw [size_ren, hsz], ?_⟩, orbit_ren e φ⟩
  rw [← hsz]
  exact he

end general

/-! ### The signature `{K, NAND}` -/

/-- Both connectives are binary. -/
abbrev Ar : Bool → ℕ := fun _ => 2

abbrev Fm := Formula Bool Ar ℕ

/-- `true` is `K x y = true`, `false` is `NAND`. -/
def sem : (op : Bool) → (Fin (Ar op) → Bool) → Bool
  | true, _ => true
  | false, a => !(a 0 && a 1)

lemma sem_inj :
    Function.Injective (fun op => (⟨Ar op, sem op⟩ : Σ n : ℕ, (Fin n → Bool) → Bool)) := by
  intro a b h
  have h2 := (Sigma.mk.inj h).2
  have h3 : sem a = sem b := eq_of_heq h2
  have h4 := congrFun h3 (fun _ => true)
  cases a <;> cases b
  · rfl
  · revert h4; decide
  · revert h4; decide
  · rfl

section complete

variable {n : ℕ}

def Rep (n : ℕ) (g : (Fin n → Bool) → Bool) : Prop :=
  ∃ φ : Formula Bool Ar (Fin n), ∀ v, φ.eval sem v = g v

lemma Rep.congr {g h : (Fin n → Bool) → Bool} (hg : Rep n g) (e : ∀ v, g v = h v) : Rep n h := by
  obtain ⟨φ, hφ⟩ := hg
  exact ⟨φ, fun v => (hφ v).trans (e v)⟩

lemma rep_var (i : Fin n) : Rep n (fun v => v i) := ⟨Formula.var i, fun _ => rfl⟩

lemma rep_nand {g h : (Fin n → Bool) → Bool} (hg : Rep n g) (hh : Rep n h) :
    Rep n (fun v => !(g v && h v)) := by
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨ψ, hψ⟩ := hh
  refine ⟨Formula.app false ![φ, ψ], fun v => ?_⟩
  have : (Formula.app false ![φ, ψ] : Formula Bool Ar (Fin n)).eval sem v =
      !(φ.eval sem v && ψ.eval sem v) := rfl
  rw [this, hφ, hψ]

lemma rep_true (hn : 0 < n) : Rep n (fun _ => true) :=
  ⟨Formula.app true ![Formula.var ⟨0, hn⟩, Formula.var ⟨0, hn⟩], fun _ => rfl⟩

lemma rep_not {g : (Fin n → Bool) → Bool} (hg : Rep n g) : Rep n (fun v => !g v) :=
  (rep_nand hg hg).congr (fun v => by cases g v <;> rfl)

lemma rep_and {g h : (Fin n → Bool) → Bool} (hg : Rep n g) (hh : Rep n h) :
    Rep n (fun v => g v && h v) :=
  (rep_not (rep_nand hg hh)).congr (fun v => by cases g v <;> cases h v <;> rfl)

lemma rep_or {g h : (Fin n → Bool) → Bool} (hg : Rep n g) (hh : Rep n h) :
    Rep n (fun v => g v || h v) :=
  (rep_nand (rep_not hg) (rep_not hh)).congr (fun v => by cases g v <;> cases h v <;> rfl)

lemma rep_false (hn : 0 < n) : Rep n (fun _ => false) :=
  (rep_not (rep_true hn)).congr (fun _ => rfl)

lemma rep_lit (i : Fin n) (b : Bool) : Rep n (fun v => decide (v i = b)) := by
  cases b
  · exact (rep_not (rep_var i)).congr (fun v => by cases v i <;> rfl)
  · exact (rep_var i).congr (fun v => by cases v i <;> rfl)

lemma rep_conj (hn : 0 < n) (w : Fin n → Bool) :
    ∀ I : Finset (Fin n), Rep n (fun v => decide (∀ i ∈ I, v i = w i)) := by
  intro I
  induction I using Finset.induction_on with
  | empty => exact (rep_true hn).congr (fun v => by simp)
  | insert a I ha ih =>
    exact (rep_and (rep_lit a (w a)) ih).congr (fun v => by simp)

lemma rep_point (hn : 0 < n) (w : Fin n → Bool) : Rep n (fun v => decide (v = w)) :=
  (rep_conj hn w Finset.univ).congr (fun v => by simp [funext_iff])

lemma rep_mem (hn : 0 < n) : ∀ S : Finset (Fin n → Bool), Rep n (fun v => decide (v ∈ S)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact (rep_false hn).congr (fun v => by simp)
  | insert w S hw ih =>
    exact (rep_or (rep_point hn w) ih).congr (fun v => by simp [Finset.mem_insert])

end complete

lemma complete_sem : Complete sem := by
  intro n hn f
  exact (rep_mem hn (Finset.univ.filter (fun w => f w = true))).congr (fun v => by simp)

/-! ### Counting -/

/-- Swap the top connective. -/
def swapTop : Fm → Fm
  | Formula.var v => Formula.var v
  | Formula.app op f => Formula.app (!op) f

lemma swapTop_ren (e : Equiv.Perm ℕ) (φ : Fm) : swapTop (ren e φ) = ren e (swapTop φ) := by
  cases φ with
  | var v => rfl
  | app op f => cases op <;> rfl

lemma swapTop_swapTop (φ : Fm) : swapTop (swapTop φ) = φ := by
  cases φ with
  | var v => rfl
  | app op f => cases op <;> rfl

lemma swapTop_injective : Function.Injective swapTop :=
  Function.LeftInverse.injective swapTop_swapTop

lemma size_swapTop (φ : Fm) : (swapTop φ).size = φ.size := by
  cases φ with
  | var v => rfl
  | app op f => cases op <;> rfl

lemma orbit_swapTop (φ : Fm) : renamingOrbit (swapTop φ) = swapTop '' renamingOrbit φ := by
  ext ψ
  simp only [renamingOrbit, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨ren e φ, ⟨e, rfl⟩, swapTop_ren e φ⟩
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨e, (swapTop_ren e φ).symm⟩

lemma taut_K (f : Fin (Ar true) → Fm) : IsTautology sem (Formula.app true f) := fun _ => rfl

lemma reducible_K (f : Fin (Ar true) → Fm) (h : 4 ≤ (Formula.app true f).size) :
    ¬ IsIrreducible sem (Formula.app true f) := by
  intro hirr
  apply hirr
  refine ⟨Formula.app true (fun i => Formula.var (i : ℕ)),
    fun k => if hk : k < 2 then f ⟨k, hk⟩ else Formula.var 0, taut_K _, ?_, ?_⟩
  · have h3 : (Formula.app true (fun i => Formula.var (i : ℕ)) : Fm).size = 3 := by
      simp [Ar]
    rw [h3]
    omega
  · simp only [subst_app', subst_var']
    congr 1
    funext i
    have hi : (i : ℕ) < 2 := i.isLt
    simp [hi]

/-- `K (K (… K x₀ x₀ …) x₀) x₀`. -/
def kc : ℕ → Fm
  | 0 => Formula.var 0
  | j + 1 => Formula.app true ![kc j, Formula.var 0]

lemma size_kc (j : ℕ) : (kc j).size = 2 * j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show 1 + ∑ i : Fin 2, ((![kc j, Formula.var 0] : Fin 2 → Fm) i).size = 2 * (j + 1) + 1
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, size_var, ih]
    omega

lemma count_half (n : ℕ) (hn : 4 ≤ n) (hpos : 0 < countOrbits (IsTautology sem) n) :
    2 * countOrbits (fun φ : Fm => IsTautology sem φ ∧ IsIrreducible sem φ) n ≤
      countOrbits (IsTautology sem) n := by
  unfold countOrbits at hpos ⊢
  set T := renamingOrbit '' {φ : Fm | φ.size = n ∧ IsTautology sem φ} with hT
  set I := renamingOrbit '' {φ : Fm | φ.size = n ∧ (IsTautology sem φ ∧ IsIrreducible sem φ)}
    with hI
  set Kset := renamingOrbit '' {φ : Fm | φ.size = n ∧ ∃ f, φ = Formula.app true f} with hK
  set Nset := renamingOrbit '' {φ : Fm | φ.size = n ∧ ((∃ f, φ = Formula.app false f) ∧
    IsTautology sem φ)} with hN
  have hTfin : T.Finite := Set.finite_of_ncard_pos hpos
  have hIT : I ⊆ T := by
    rintro O ⟨φ, ⟨h1, h2, -⟩, rfl⟩
    exact ⟨φ, ⟨h1, h2⟩, rfl⟩
  have hKT : Kset ⊆ T := by
    rintro O ⟨φ, ⟨h1, f, rfl⟩, rfl⟩
    exact ⟨_, ⟨h1, taut_K f⟩, rfl⟩
  have hNT : Nset ⊆ T := by
    rintro O ⟨φ, ⟨h1, -, h2⟩, rfl⟩
    exact ⟨φ, ⟨h1, h2⟩, rfl⟩
  have hKfin : Kset.Finite := hTfin.subset hKT
  have hIfin : I.Finite := hTfin.subset hIT
  have hdisj : Disjoint I Kset := by
    rw [Set.disjoint_left]
    rintro O ⟨φ, ⟨h1, -, h3⟩, rfl⟩ ⟨ψ, ⟨h4, f, rfl⟩, h6⟩
    have hmem : φ ∈ renamingOrbit (Formula.app true f) := h6 ▸ mem_orbit_self φ
    obtain ⟨e, he⟩ := hmem
    have hφ : φ = Formula.app true (fun i => ren e (f i)) := he.symm
    rw [hφ] at h3 h1
    exact reducible_K _ (by omega) h3
  have hcover : T ⊆ Kset ∪ Nset := by
    rintro O ⟨φ, ⟨h1, h2⟩, rfl⟩
    cases φ with
    | var v => simp at h1; omega
    | app op f =>
      cases op
      · right; exact ⟨_, ⟨h1, ⟨f, rfl⟩, h2⟩, rfl⟩
      · left; exact ⟨_, ⟨h1, f, rfl⟩, rfl⟩
  have hswap : (fun O => swapTop '' O) '' Nset ⊆ Kset := by
    rintro _ ⟨O, ⟨φ, ⟨h1, ⟨f, rfl⟩, -⟩, rfl⟩, rfl⟩
    refine ⟨swapTop (Formula.app false f), ⟨?_, f, rfl⟩, orbit_swapTop _⟩
    rw [size_swapTop]; exact h1
  have hNK : Nset.ncard ≤ Kset.ncard := by
    rw [← Set.ncard_image_of_injective Nset (Set.image_injective.mpr swapTop_injective)]
    exact Set.ncard_le_ncard hswap hKfin
  have h1 : T.ncard ≤ Kset.ncard + Nset.ncard :=
    (Set.ncard_le_ncard hcover (hKfin.union (hTfin.subset hNT))).trans (Set.ncard_union_le _ _)
  have h2 : I.ncard + Kset.ncard ≤ T.ncard := by
    rw [← Set.ncard_union_eq hdisj hIfin hKfin]
    exact Set.ncard_le_ncard (Set.union_subset hIT hKT) hTfin
  omega

end OMA.D421707

open OMA.S_mo_421707 OMA.D421707 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421707.main) := by
  intro h
  have hT := h Bool Ar sem (fun _ => Nat.two_pos) sem_inj complete_sem
  set S := {n : ℕ | 0 < countOrbits (IsTautology sem) n} with hS
  have hmemS : ∀ j : ℕ, 2 * j + 3 ∈ S := by
    intro j
    show 0 < countOrbits (IsTautology sem) (2 * j + 3)
    unfold countOrbits
    rw [Set.ncard_pos (finite_orbits _ _)]
    refine ⟨_, kc (j + 1), ⟨?_, ?_⟩, rfl⟩
    · rw [size_kc]; ring
    · exact taut_K _
  have hne : (Filter.atTop ⊓ Filter.principal S).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hU
    exact ⟨2 * N + 3, hN _ (by omega), hmemS N⟩
  have hev : ∀ᶠ n in Filter.atTop ⊓ Filter.principal S,
      (countOrbits (fun φ => IsTautology sem φ ∧ IsIrreducible sem φ) n : ℝ) /
        countOrbits (IsTautology sem) n ≤ 1 / 2 := by
    have h1 : ∀ᶠ n in Filter.atTop ⊓ Filter.principal S, 4 ≤ n :=
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 4)
    have h2 : ∀ᶠ n in Filter.atTop ⊓ Filter.principal S, n ∈ S :=
      Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
    filter_upwards [h1, h2] with n hn hnS
    have hpos : 0 < countOrbits (IsTautology sem) n := hnS
    have hc := count_half n hn hpos
    have hpos' : (0 : ℝ) < countOrbits (IsTautology sem) n := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    have : (2 : ℝ) * countOrbits (fun φ : Fm => IsTautology sem φ ∧ IsIrreducible sem φ) n ≤
        countOrbits (IsTautology sem) n := by exact_mod_cast hc
    linarith
  have hlt := hT (Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (hev.and hlt).exists
  simp only [Set.mem_Ioi] at hn2
  linarith

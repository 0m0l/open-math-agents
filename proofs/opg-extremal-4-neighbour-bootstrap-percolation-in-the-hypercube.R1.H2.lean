import OMAReductions.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1

/-!
# Upper bound for 4-neighbour bootstrap percolation in even-dimensional hypercubes

Credit: J. A. Noel (arXiv:2604.15534) for the r-meta bootstrap lifting framework
(Lemma 2.2), the nested S_1, S_2, S_3 construction via Q_6, the base set S_4^6,
and the 4-meta certificates on Q_4 and Q_12; @mattk7 for the residue-class
decomposition via Q_8; and @rongou for the optimal Q_8 4-meta certificate
(counts 1, 6, 14, 14) and Lean formalisation.

We prove that for every even d >= 4,
  m (hypercube d) 4 <= (d * (d^2 + 3 * d + 14) + 23) / 24 + 1.

The proof constructs:
1. A general closure-operator formalisation of r-neighbour bootstrap percolation
   and Noel's r-meta lifting lemma (Completion and Promotion rules) backed by a
   bit-parallel Nat-bitmask verifier for 3-meta and 4-meta percolation.
2. Nested families S_1^n subset S_2^n subset S_3^n for all n = 6m of sizes
   1, 3m + 1, and 6m^2 + 3m + 1, built by induction on m using Noel's Q_6
   3-meta certificate (counts 1, 4, 5).
3. Base 4-percolating sets S_4^{6m} of size f_4(6m) for all m via Q_0 (size 1),
   Noel's S_4^6 (size 18), and step +12 via Noel's Q_12 4-meta certificate
   (counts 1, 9, 33, 55).
4. Lifting from 6m to 6m + 4 via Noel's Q_4 4-meta certificate (counts 1, 3, 3, 1)
   and from 6m to 6m + 8 via our optimal Q_8 4-meta certificate (counts 1, 6, 14, 14),
   covering all even d >= 4.
-/

namespace OMA.Proof_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1_H2

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

section Closure

variable {V : Type*} [Fintype V]

/-- Bootstrap closure of `A` under the `r`-neighbour process on `G`. -/
private def Cl (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  {v : V | ∃ t : ℕ, v ∈ infectIter G r A t}

omit [Fintype V] in
private lemma infectIter_zero (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    infectIter G r A 0 = A := rfl

omit [Fintype V] in
private lemma infectIter_succ (G : SimpleGraph V) (r : ℕ) (A : Set V) (t : ℕ) :
    infectIter G r A (t + 1) = infectStep G r (infectIter G r A t) := rfl

omit [Fintype V] in
private lemma infectStep_subset (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    A ⊆ infectStep G r A :=
  Set.subset_union_left

private lemma infectStep_mono (G : SimpleGraph V) (r : ℕ) {A B : Set V} (h : A ⊆ B) :
    infectStep G r A ⊆ infectStep G r B := by
  intro v hv
  rcases hv with hv | hv
  · exact Or.inl (h hv)
  · right
    change r ≤ (G.neighborSet v ∩ B).ncard
    exact hv.trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ h) (Set.toFinite _))

private lemma infectIter_mono_set (G : SimpleGraph V) (r : ℕ) {A B : Set V} (h : A ⊆ B) (t : ℕ) :
    infectIter G r A t ⊆ infectIter G r B t := by
  induction t with
  | zero => exact h
  | succ t ih => exact infectStep_mono G r ih

omit [Fintype V] in
private lemma infectIter_mono_steps (G : SimpleGraph V) (r : ℕ) (A : Set V) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : infectIter G r A t₁ ⊆ infectIter G r A t₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (infectStep_subset G r _)

omit [Fintype V] in
private lemma infectIter_add (G : SimpleGraph V) (r : ℕ) (A : Set V) (t₁ t₂ : ℕ) :
    infectIter G r (infectIter G r A t₁) t₂ = infectIter G r A (t₁ + t₂) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih =>
    rw [infectIter_succ, ih, ← Nat.add_assoc, infectIter_succ]

omit [Fintype V] in
private lemma subset_cl (G : SimpleGraph V) (r : ℕ) (A : Set V) : A ⊆ Cl G r A :=
  fun _ hv => ⟨0, hv⟩

private lemma exists_iter_cl (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    ∃ T : ℕ, Cl G r A ⊆ infectIter G r A T := by
  classical
  have h : ∀ v : V, ∃ t : ℕ, v ∈ Cl G r A → v ∈ infectIter G r A t := by
    intro v
    by_cases hv : v ∈ Cl G r A
    · rcases hv with ⟨t, ht⟩
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' hv⟩
  choose f hf using h
  refine ⟨Finset.univ.sup f, fun v hv => ?_⟩
  have hle : f v ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ v)
  exact infectIter_mono_steps G r A hle (hf v hv)

private lemma mem_cl_of_neighbors (G : SimpleGraph V) (r : ℕ) (A : Set V) {v : V}
    (h : r ≤ (G.neighborSet v ∩ Cl G r A).ncard) : v ∈ Cl G r A := by
  rcases exists_iter_cl G r A with ⟨T, hT⟩
  refine ⟨T + 1, Or.inr ?_⟩
  change r ≤ (G.neighborSet v ∩ infectIter G r A T).ncard
  exact h.trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hT) (Set.toFinite _))

omit [Fintype V] in
private lemma percolates_iff_cl_eq_univ (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    Percolates G r A ↔ ∀ v : V, v ∈ Cl G r A :=
  Iff.rfl

omit [Fintype V] in
private lemma m_le_of_percolates (G : SimpleGraph V) (r : ℕ) {A : Set V} {k : ℕ}
    (hcard : A.ncard ≤ k) (hperc : Percolates G r A) : m G r ≤ k := by
  unfold m
  have hmem : A.ncard ∈ {n : ℕ | ∃ B : Set V, B.ncard = n ∧ Percolates G r B} :=
    ⟨A, rfl, hperc⟩
  exact (Nat.sInf_le hmem).trans hcard

end Closure

section HypercubeBasic

private def flipCoord {d : ℕ} (v : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update v i (!v i)

private lemma flipCoord_self {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipCoord v i i = !v i := by
  simp [flipCoord]

private lemma flipCoord_ne {d : ℕ} (v : Fin d → Bool) {i j : Fin d} (hij : j ≠ i) :
    flipCoord v i j = v j := by
  simp [flipCoord, hij]

private lemma flipCoord_involutive {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipCoord (flipCoord v i) i = v := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flipCoord]
  · simp [flipCoord, h]

private lemma flipCoord_injective {d : ℕ} (v : Fin d → Bool) :
    Function.Injective (flipCoord v) := by
  intro i j hij
  by_contra hne
  have h1 := congrFun hij i
  rw [flipCoord_self, flipCoord_ne v hne] at h1
  cases hv : v i <;> simp [hv] at h1

private lemma diffOne_flipCoord {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    DiffOne v (flipCoord v i) := by
  refine ⟨i, ?_, fun j hj => (flipCoord_ne v hj).symm⟩
  rw [flipCoord_self]
  cases v i <;> decide

private lemma adj_flipCoord {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    (hypercube d).Adj v (flipCoord v i) := by
  have hne : v ≠ flipCoord v i := by
    intro heq
    have h1 := congrFun heq i
    rw [flipCoord_self] at h1
    cases hv : v i <;> simp [hv] at h1
  exact ⟨hne, Or.inl (diffOne_flipCoord v i)⟩

private lemma adj_iff_exists_flipCoord {d : ℕ} {u v : Fin d → Bool} :
    (hypercube d).Adj u v ↔ ∃ i : Fin d, v = flipCoord u i := by
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨i, hi, hrest⟩
      refine ⟨i, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji
        rw [flipCoord_self]
        cases hu : u j <;> cases hv : v j <;> simp_all
      · rw [flipCoord_ne u hji, hrest j hji]
    · rcases h with ⟨i, hi, hrest⟩
      refine ⟨i, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji
        rw [flipCoord_self]
        cases hu : u j <;> cases hv : v j <;> simp_all
      · rw [flipCoord_ne u hji, (hrest j hji).symm]
  · rintro ⟨i, rfl⟩
    exact adj_flipCoord u i

private lemma mem_cl_of_flipCoords {d r : ℕ} {A : Set (Fin d → Bool)} {v : Fin d → Bool}
    (S : Finset (Fin d)) (hcard : r ≤ S.card)
    (hmem : ∀ i ∈ S, flipCoord v i ∈ Cl (hypercube d) r A) :
    v ∈ Cl (hypercube d) r A := by
  apply mem_cl_of_neighbors
  have hsub : (S.image (flipCoord v) : Set (Fin d → Bool)) ⊆
      (hypercube d).neighborSet v ∩ Cl (hypercube d) r A := by
    intro w hw
    rcases Finset.mem_coe.mp hw |> Finset.mem_image.mp with ⟨i, hi, rfl⟩
    exact ⟨adj_flipCoord v i, hmem i hi⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (flipCoord_injective v)] at hle
  exact hcard.trans hle

private lemma eq_of_relabel {d₁ d₂ : ℕ} (h : d₁ = d₂) {r : ℕ} :
    m (hypercube d₁) r = m (hypercube d₂) r := by
  subst h
  rfl

private def castVec {d₁ d₂ : ℕ} (h : d₁ = d₂) (v : Fin d₁ → Bool) : Fin d₂ → Bool :=
  fun i => v (i.cast h.symm)

private lemma castVec_symm {d₁ d₂ : ℕ} (h : d₁ = d₂) (v : Fin d₁ → Bool) :
    castVec h.symm (castVec h v) = v := by
  subst h
  rfl

private lemma percolates_cast {d₁ d₂ r : ℕ} (h : d₁ = d₂) {A : Set (Fin d₁ → Bool)}
    (hp : Percolates (hypercube d₁) r A) :
    Percolates (hypercube d₂) r (castVec h '' A) := by
  subst h
  have hcast : ∀ v : Fin d₁ → Bool, castVec rfl v = v := fun _ => rfl
  have heq : castVec rfl '' A = A := by ext x; simp [hcast]
  rw [heq]
  exact hp

private lemma ncard_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (A : Set (Fin d₁ → Bool)) :
    (castVec h '' A).ncard = A.ncard := by
  subst h
  have hcast : ∀ v : Fin d₁ → Bool, castVec rfl v = v := fun _ => rfl
  have heq : castVec rfl '' A = A := by ext x; simp [hcast]
  rw [heq]

end HypercubeBasic

section ProductLifting

private def fstVec (k n : ℕ) (x : Fin (k + n) → Bool) : Fin k → Bool :=
  fun i => x (Fin.castAdd n i)

private def sndVec (k n : ℕ) (x : Fin (k + n) → Bool) : Fin n → Bool :=
  fun j => x (Fin.natAdd k j)

private def joinVec {k n : ℕ} (u : Fin k → Bool) (y : Fin n → Bool) : Fin (k + n) → Bool :=
  Fin.append u y

private lemma fstVec_joinVec {k n : ℕ} (u : Fin k → Bool) (y : Fin n → Bool) :
    fstVec k n (joinVec u y) = u := by
  funext i
  simp [fstVec, joinVec, Fin.append_left]

private lemma sndVec_joinVec {k n : ℕ} (u : Fin k → Bool) (y : Fin n → Bool) :
    sndVec k n (joinVec u y) = y := by
  funext j
  simp [sndVec, joinVec, Fin.append_right]

private lemma joinVec_fst_snd {k n : ℕ} (x : Fin (k + n) → Bool) :
    joinVec (fstVec k n x) (sndVec k n x) = x := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro a
    simp [fstVec, joinVec, Fin.append_left]
  · intro b
    simp [sndVec, joinVec, Fin.append_right]

private lemma flipCoord_joinVec_left {k n : ℕ} (u : Fin k → Bool) (y : Fin n → Bool) (i : Fin k) :
    flipCoord (joinVec u y) (Fin.castAdd n i) = joinVec (flipCoord u i) y := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i'
    by_cases h : i' = i
    · subst h
      simp [flipCoord, joinVec, Fin.append_left]
    · have hne : Fin.castAdd n i' ≠ Fin.castAdd n i := fun heq => h (Fin.castAdd_injective _ _ heq)
      simp [flipCoord, joinVec, Fin.append_left, h, hne]
  · intro j'
    have hne : Fin.natAdd k j' ≠ Fin.castAdd n i := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    simp [flipCoord, joinVec, Fin.append_right, hne]

private lemma flipCoord_joinVec_right {k n : ℕ} (u : Fin k → Bool) (y : Fin n → Bool) (j : Fin n) :
    flipCoord (joinVec u y) (Fin.natAdd k j) = joinVec u (flipCoord y j) := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i'
    have hne : Fin.castAdd n i' ≠ Fin.natAdd k j := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    simp [flipCoord, joinVec, Fin.append_left, hne]
  · intro j'
    by_cases h : j' = j
    · subst h
      simp [flipCoord, joinVec, Fin.append_right]
    · have hne : Fin.natAdd k j' ≠ Fin.natAdd k j := fun heq => h (Fin.natAdd_injective _ _ heq)
      simp [flipCoord, joinVec, Fin.append_right, h, hne]

/-- Completion Rule (j = 0): if `u` has at least `r` complete neighbour fibres, then `u` completes. -/
private lemma fiber_complete_zero {k n r : ℕ} {A : Set (Fin (k + n) → Bool)}
    {u : Fin k → Bool} (N : Finset (Fin k)) (hN : r ≤ N.card)
    (hcomp : ∀ i ∈ N, ∀ y : Fin n → Bool, joinVec (flipCoord u i) y ∈ Cl (hypercube (k + n)) r A) :
    ∀ y : Fin n → Bool, joinVec u y ∈ Cl (hypercube (k + n)) r A := by
  intro y
  refine mem_cl_of_flipCoords (N.image (Fin.castAdd n)) ?_ ?_
  · rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k n)]
    exact hN
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rw [flipCoord_joinVec_left]
    exact hcomp i hi y

/-- Completion Rule (general j <= r): if `u` contains a j-percolating set `S` and has at least
`r - j` complete neighbour fibres, then the entire fibre `u` becomes infected. -/
private lemma fiber_complete {k n r j : ℕ} (hj : j ≤ r) {A : Set (Fin (k + n) → Bool)}
    {S : Set (Fin n → Bool)} (hS : Percolates (hypercube n) j S)
    {u : Fin k → Bool} (hseed : ∀ y ∈ S, joinVec u y ∈ Cl (hypercube (k + n)) r A)
    (N : Finset (Fin k)) (hN : r - j ≤ N.card)
    (hcomp : ∀ i ∈ N, ∀ y : Fin n → Bool, joinVec (flipCoord u i) y ∈ Cl (hypercube (k + n)) r A) :
    ∀ y : Fin n → Bool, joinVec u y ∈ Cl (hypercube (k + n)) r A := by
  have hiter : ∀ t : ℕ, ∀ y ∈ infectIter (hypercube n) j S t,
      joinVec u y ∈ Cl (hypercube (k + n)) r A := by
    intro t
    induction t with
    | zero => exact hseed
    | succ t ih =>
      intro y hy
      rcases hy with hy | hy
      · exact ih y hy
      · classical
        change j ≤ ((hypercube n).neighborSet y ∩ infectIter (hypercube n) j S t).ncard at hy
        let M : Finset (Fin n) :=
          Finset.univ.filter (fun b : Fin n => flipCoord y b ∈ infectIter (hypercube n) j S t)
        have hM_card : j ≤ M.card := by
          have hsub : (hypercube n).neighborSet y ∩ infectIter (hypercube n) j S t ⊆
              (M.image (flipCoord y) : Set (Fin n → Bool)) := by
            intro z ⟨hadj, hzt⟩
            rcases adj_iff_exists_flipCoord.mp hadj with ⟨b, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzt⟩, rfl⟩)
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (flipCoord_injective y)] at hle
          exact hy.trans hle
        let L : Finset (Fin (k + n)) := N.image (Fin.castAdd n)
        let R : Finset (Fin (k + n)) := M.image (Fin.natAdd k)
        have hdisj : Disjoint L R := by
          rw [Finset.disjoint_left]
          intro a haL haR
          rcases Finset.mem_image.mp haL with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp haR with ⟨b, _, heq⟩
          have hval := congrArg Fin.val heq
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
        refine mem_cl_of_flipCoords (L ∪ R) ?_ ?_
        · rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (Fin.castAdd_injective k n),
            Finset.card_image_of_injective _ (Fin.natAdd_injective n k)]
          omega
        · intro a ha
          rcases Finset.mem_union.mp ha with haL | haR
          · rcases Finset.mem_image.mp haL with ⟨i, hi, rfl⟩
            rw [flipCoord_joinVec_left]
            exact hcomp i hi y
          · rcases Finset.mem_image.mp haR with ⟨b, hb, rfl⟩
            rw [flipCoord_joinVec_right]
            exact ih (flipCoord y b) (Finset.mem_filter.mp hb).2
  intro y
  rcases hS y with ⟨t, ht⟩
  exact hiter t y ht

/-- Promotion Rule: if `u` has at least `r` neighbour fibres containing `S`, then `u` contains `S`. -/
private lemma fiber_promote {k n r : ℕ} {A : Set (Fin (k + n) → Bool)}
    {S : Set (Fin n → Bool)} {u : Fin k → Bool}
    (N : Finset (Fin k)) (hN : r ≤ N.card)
    (hmem : ∀ i ∈ N, ∀ y ∈ S, joinVec (flipCoord u i) y ∈ Cl (hypercube (k + n)) r A) :
    ∀ y ∈ S, joinVec u y ∈ Cl (hypercube (k + n)) r A := by
  intro y hy
  refine mem_cl_of_flipCoords (N.image (Fin.castAdd n)) ?_ ?_
  · rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k n)]
    exact hN
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rw [flipCoord_joinVec_left]
    exact hmem i hi y hy

end ProductLifting

section BitmaskEncoding

private def natToVec (k u : ℕ) : Fin k → Bool :=
  fun i => u.testBit i.1

private def vecToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.bit (v 0) (vecToNat (fun i => v i.succ))

private lemma vecToNat_lt : ∀ {k : ℕ} (v : Fin k → Bool), vecToNat v < 2 ^ k
  | 0, _ => by simp [vecToNat]
  | k + 1, v => by
    have ih := vecToNat_lt (fun i : Fin k => v i.succ)
    change Nat.bit (v 0) (vecToNat (fun i : Fin k => v i.succ)) < 2 ^ (k + 1)
    rw [Nat.bit_val, pow_succ']
    cases v 0 <;> simp <;> omega

private lemma testBit_vecToNat : ∀ {k : ℕ} (v : Fin k → Bool) (j : ℕ),
    (vecToNat v).testBit j = if h : j < k then v ⟨j, h⟩ else false
  | 0, _, j => by simp [vecToNat]
  | k + 1, v, 0 => by
    change (Nat.bit (v 0) (vecToNat (fun i : Fin k => v i.succ))).testBit 0 = _
    rw [Nat.testBit_bit_zero]
    simp
  | k + 1, v, j + 1 => by
    change (Nat.bit (v 0) (vecToNat (fun i : Fin k => v i.succ))).testBit (j + 1) = _
    rw [Nat.testBit_bit_succ, testBit_vecToNat]
    by_cases h : j < k
    · have h' : j + 1 < k + 1 := by omega
      simp [h, h', Fin.succ]
    · have h' : ¬ (j + 1 < k + 1) := by omega
      simp [h, h']

private lemma natToVec_vecToNat {k : ℕ} (v : Fin k → Bool) :
    natToVec k (vecToNat v) = v := by
  funext i
  simp [natToVec, testBit_vecToNat]

private lemma vecToNat_natToVec {k u : ℕ} (hu : u < 2 ^ k) :
    vecToNat (natToVec k u) = u := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_vecToNat]
  by_cases h : j < k
  · simp [natToVec, h]
  · simp only [h, dite_false]
    have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hpow)).symm

private lemma vecToNat_flipCoord {k : ℕ} (v : Fin k → Bool) (b : Fin k) :
    vecToNat (flipCoord v b) = vecToNat v ^^^ (1 <<< b.1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_vecToNat, Nat.testBit_xor, testBit_vecToNat, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow]
  by_cases h : j < k
  · simp only [h, dite_true]
    by_cases hjb : b.1 = j
    · have hfin : (⟨j, h⟩ : Fin k) = b := Fin.ext hjb.symm
      rw [hfin, flipCoord_self]
      simp [hjb]
    · have hfin : (⟨j, h⟩ : Fin k) ≠ b := fun heq => hjb (congrArg Fin.val heq).symm
      rw [flipCoord_ne v hfin]
      simp [hjb]
  · have hne : b.1 ≠ j := by omega
    simp [h, hne]

private lemma vecToNat_flipCoord_natToVec {k u : ℕ} (hu : u < 2 ^ k) (b : Fin k) :
    vecToNat (flipCoord (natToVec k u) b) = u ^^^ (1 <<< b.1) := by
  rw [vecToNat_flipCoord, vecToNat_natToVec hu]

private lemma vecToNat_zero (k : ℕ) : vecToNat (fun _ : Fin k => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_vecToNat]
  simp

private def clearBitMaskAux (s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | t + 1, acc => clearBitMaskAux (s + 1) t (acc ||| (acc <<< (1 <<< s)))

private def clearBitMask (k b : ℕ) : ℕ :=
  clearBitMaskAux (b + 1) (k - 1 - b) ((1 <<< (1 <<< b)) - 1)

private lemma testBit_sub_two_pow_of_lt {b s u : ℕ} (hbs : b < s) (hu : 2 ^ s ≤ u) :
    (u - 2 ^ s).testBit b = u.testBit b := by
  have hdvd : 2 ^ (b + 1) ∣ 2 ^ s := Nat.pow_dvd_pow 2 hbs
  rcases hdvd with ⟨q, hq⟩
  have hsub : u = (u - 2 ^ s) + 2 ^ s := (Nat.sub_add_cancel hu).symm
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  conv_rhs => rw [hsub]
  have h2b : 2 ^ s = 2 ^ b * (2 * q) := by
    rw [hq, pow_succ]
    ring
  rw [h2b, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.and_comm 1, Nat.and_comm 1,
    Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]

private lemma testBit_clearBitMaskAux {b : ℕ} :
    ∀ (t s acc : ℕ), b < s →
      (∀ u : ℕ, acc.testBit u = decide (u < 2 ^ s ∧ u.testBit b = false)) →
      ∀ u : ℕ, (clearBitMaskAux s t acc).testBit u = decide (u < 2 ^ (s + t) ∧ u.testBit b = false)
  | 0, s, acc, _, hacc, u => by
    simpa [clearBitMaskAux] using hacc u
  | t + 1, s, acc, hbs, hacc, u => by
    have hstep : ∀ w : ℕ, (acc ||| (acc <<< (1 <<< s))).testBit w =
        decide (w < 2 ^ (s + 1) ∧ w.testBit b = false) := by
      intro w
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, hacc w]
      by_cases hw : w < 2 ^ s
      · have hw1 : w < 2 ^ (s + 1) := by rw [pow_succ]; omega
        have hge : ¬ (2 ^ s ≤ w) := by omega
        simp [hw, hw1, hge]
      · have hge : 2 ^ s ≤ w := by omega
        rw [hacc (w - 2 ^ s), testBit_sub_two_pow_of_lt hbs hge]
        have hiff : w - 2 ^ s < 2 ^ s ↔ w < 2 ^ (s + 1) := by rw [pow_succ]; omega
        simp [hw, hge, hiff]
    have hrec := testBit_clearBitMaskAux t (s + 1) (acc ||| (acc <<< (1 <<< s))) (by omega) hstep u
    have heq : s + 1 + t = s + (t + 1) := by omega
    rw [heq] at hrec
    exact hrec

private lemma testBit_clearBitMask {k b u : ℕ} (hbk : b < k) :
    (clearBitMask k b).testBit u = decide (u < 2 ^ k ∧ u.testBit b = false) := by
  have hbase : ∀ w : ℕ, (((1 <<< (1 <<< b)) - 1 : ℕ)).testBit w =
      decide (w < 2 ^ (b + 1) ∧ w.testBit b = false) := by
    intro w
    rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    by_cases hw : w < 2 ^ b
    · have hw1 : w < 2 ^ (b + 1) := by rw [pow_succ]; omega
      have htb : w.testBit b = false := Nat.testBit_lt_two_pow hw
      simp [hw, hw1, htb]
    · by_cases hw1 : w < 2 ^ (b + 1)
      · have hdiv : w / 2 ^ b = 1 := by
          have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
          have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        have htb : w.testBit b = true := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        simp [hw, hw1, htb]
      · simp [hw, hw1]
  have hres := testBit_clearBitMaskAux (k - 1 - b) (b + 1) ((1 <<< (1 <<< b)) - 1) (by omega) hbase u
  have heq : b + 1 + (k - 1 - b) = k := by omega
  rw [heq] at hres
  exact hres

private def flipBitMask (k b x : ℕ) : ℕ :=
  let m := clearBitMask k b
  let s := 1 <<< b
  ((x &&& m) <<< s) ||| ((x >>> s) &&& m)

private lemma testBit_eq_mod_two (n b : ℕ) :
    n.testBit b = ((n / 2 ^ b) % 2 != 0) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]

private lemma xor_two_pow_eq_add {u b : ℕ} (h : u.testBit b = false) :
    u ^^^ 2 ^ b = u + 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hjb : j < b
  · have hne : b ≠ j := by omega
    simp only [hne, decide_false, Bool.xor_false]
    have hsub := testBit_sub_two_pow_of_lt hjb (Nat.le_add_left (2 ^ b) u)
    rw [Nat.add_sub_cancel] at hsub
    exact hsub
  · by_cases heq : j = b
    · subst heq
      simp only [decide_true, h, Bool.false_xor]
      rw [testBit_eq_mod_two] at h ⊢
      rw [Nat.add_div_right _ (Nat.two_pow_pos j)]
      rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with hm | hm
      · simp [Nat.add_mod, hm]
      · simp [hm] at h
    · have hlt : b < j := by omega
      have hne : b ≠ j := by omega
      simp only [hne, decide_false, Bool.xor_false]
      rw [testBit_eq_mod_two] at h
      rw [testBit_eq_mod_two, testBit_eq_mod_two]
      have hmod0 : (u / 2 ^ b) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ b) with hm | hm
        · exact hm
        · simp [hm] at h
      have hdiv_eq : (u + 2 ^ b) / 2 ^ (b + 1) = u / 2 ^ (b + 1) := by
        have hpow2 : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
        have hu_split : u = 2 ^ (b + 1) * (u / 2 ^ (b + 1)) + u % 2 ^ (b + 1) :=
          (Nat.div_add_mod u (2 ^ (b + 1))).symm
        have hrem_lt : u % 2 ^ (b + 1) < 2 ^ b := by
          have h1 : u % 2 ^ (b + 1) = 2 ^ b * ((u / 2 ^ b) % 2) + u % 2 ^ b := by
            have hdiv2 : u / 2 ^ (b + 1) = (u / 2 ^ b) / 2 := by
              rw [hpow2, Nat.div_div_eq_div_mul]
            have h2 := Nat.div_add_mod u (2 ^ b)
            have h3 := Nat.div_add_mod (u / 2 ^ b) 2
            have h4 := Nat.div_add_mod u (2 ^ (b + 1))
            have hmul : 2 ^ (b + 1) * (u / 2 ^ (b + 1)) = 2 ^ b * (2 * (u / 2 ^ b / 2)) := by
              rw [hdiv2, hpow2]; ring
            have hmul2 : 2 ^ b * (u / 2 ^ b) =
                2 ^ b * (2 * (u / 2 ^ b / 2)) + 2 ^ b * (u / 2 ^ b % 2) := by
              calc
                2 ^ b * (u / 2 ^ b) = 2 ^ b * (2 * (u / 2 ^ b / 2) + u / 2 ^ b % 2) := by rw [h3]
                _ = 2 ^ b * (2 * (u / 2 ^ b / 2)) + 2 ^ b * (u / 2 ^ b % 2) := Nat.mul_add _ _ _
            omega
          rw [h1, hmod0]
          simpa using Nat.mod_lt u (Nat.two_pow_pos b)
        have hadd_split : u + 2 ^ b = (u % 2 ^ (b + 1) + 2 ^ b) + 2 ^ (b + 1) * (u / 2 ^ (b + 1)) := by
          omega
        rw [hadd_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (b + 1))]
        have hlt2 : u % 2 ^ (b + 1) + 2 ^ b < 2 ^ (b + 1) := by omega
        rw [Nat.div_eq_of_lt hlt2, Nat.zero_add]
      have hpow : 2 ^ j = 2 ^ (b + 1) * 2 ^ (j - (b + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]

private lemma testBit_sub_two_pow_self {u b : ℕ} (hge : 2 ^ b ≤ u) :
    (u - 2 ^ b).testBit b = !u.testBit b := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hsub : u = (u - 2 ^ b) + 2 ^ b := (Nat.sub_add_cancel hge).symm
  have hdiv : u / 2 ^ b = (u - 2 ^ b) / 2 ^ b + 1 := by
    conv_lhs => rw [hsub]
    rw [Nat.add_div_right _ hpos]
  rw [testBit_eq_mod_two, testBit_eq_mod_two, hdiv]
  rcases Nat.mod_two_eq_zero_or_one ((u - 2 ^ b) / 2 ^ b) with hm | hm <;>
    simp [hm, Nat.add_mod]

private lemma ge_two_pow_of_testBit_true {u b : ℕ} (h : u.testBit b = true) : 2 ^ b ≤ u := by
  by_contra hlt
  have hf := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
  rw [h] at hf
  cases hf

private lemma xor_two_pow_eq_sub {u b : ℕ} (h : u.testBit b = true) :
    u ^^^ 2 ^ b = u - 2 ^ b := by
  have hge := ge_two_pow_of_testBit_true h
  have htb : (u - 2 ^ b).testBit b = false := by
    rw [testBit_sub_two_pow_self hge, h]
    rfl
  have hadd := xor_two_pow_eq_add htb
  rw [Nat.sub_add_cancel hge] at hadd
  calc
    u ^^^ 2 ^ b = ((u - 2 ^ b) ^^^ 2 ^ b) ^^^ 2 ^ b := by rw [hadd]
    _ = u - 2 ^ b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma testBit_flipBitMask {k b x u : ℕ} (hbk : b < k) (hu : u < 2 ^ k) :
    (flipBitMask k b x).testBit u = x.testBit (u ^^^ (1 <<< b)) := by
  unfold flipBitMask
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, testBit_clearBitMask hbk,
    testBit_clearBitMask hbk]
  cases htb : u.testBit b
  · have hleft : (decide (2 ^ b ≤ u) && (x.testBit (u - 2 ^ b) &&
        decide (u - 2 ^ b < 2 ^ k ∧ (u - 2 ^ b).testBit b = false))) = false := by
      by_cases hge : 2 ^ b ≤ u
      · rw [testBit_sub_two_pow_self hge, htb]
        simp
      · simp [hge]
    rw [hleft, Bool.false_or, xor_two_pow_eq_add htb]
    simp [hu, Nat.add_comm]
  · have hge := ge_two_pow_of_testBit_true htb
    have hsub_lt : u - 2 ^ b < 2 ^ k := lt_of_le_of_lt (Nat.sub_le u _) hu
    have hsub_tb : (u - 2 ^ b).testBit b = false := by
      rw [testBit_sub_two_pow_self hge, htb]
      rfl
    rw [xor_two_pow_eq_sub htb]
    simp [hge, hsub_lt, hsub_tb, hu]

private def addBit (st : ℕ × ℕ × ℕ × ℕ) (x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (c1, c2, c3, c4) := st
  (c1 ||| x, c2 ||| (c1 &&& x), c3 ||| (c2 &&& x), c4 ||| (c3 &&& x))

private def nbrCountsLoop (k S : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | b + 1 => addBit (nbrCountsLoop k S b) (flipBitMask k b S)

private def nbrCounts (k S : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  nbrCountsLoop k S k

private lemma nbrCountsLoop_spec {k S u : ℕ} (hu : u < 2 ^ k) :
    ∀ m ≤ k,
      let (c1, c2, c3, c4) := nbrCountsLoop k S m
      let cnt := ((Finset.range m).filter (fun b => S.testBit (u ^^^ (1 <<< b)))).card
      (c1.testBit u = decide (1 ≤ cnt)) ∧
      (c2.testBit u = decide (2 ≤ cnt)) ∧
      (c3.testBit u = decide (3 ≤ cnt)) ∧
      (c4.testBit u = decide (4 ≤ cnt)) := by
  intro m hm
  induction m with
  | zero =>
    simp [nbrCountsLoop]
  | succ m ih =>
    have hmlt : m < k := by omega
    rcases ih (by omega) with ⟨h1, h2, h3, h4⟩
    change
      let st := nbrCountsLoop k S m
      let x := flipBitMask k m S
      let cnt := ((Finset.range (m + 1)).filter (fun b => S.testBit (u ^^^ (1 <<< b)))).card
      ((st.1 ||| x).testBit u = decide (1 ≤ cnt)) ∧
      ((st.2.1 ||| (st.1 &&& x)).testBit u = decide (2 ≤ cnt)) ∧
      ((st.2.2.1 ||| (st.2.1 &&& x)).testBit u = decide (3 ≤ cnt)) ∧
      ((st.2.2.2 ||| (st.2.2.1 &&& x)).testBit u = decide (4 ≤ cnt))
    dsimp only
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnotmem : m ∉ (Finset.range m).filter (fun b => S.testBit (u ^^^ (1 <<< b))) := by
      simp
    simp only [Nat.testBit_or, Nat.testBit_and, testBit_flipBitMask hmlt hu, h1, h2, h3, h4]
    cases hbit : S.testBit (u ^^^ (1 <<< m))
    · simp
    · simp only [ite_true, Finset.card_insert_of_notMem hnotmem,
        Bool.or_true, Bool.and_true]
      have hdec : ∀ (p q : Prop) [Decidable p] [Decidable q],
          (decide p || decide q) = decide (p ∨ q) := by
        intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
      refine ⟨by simp, ?_, ?_, ?_⟩ <;>
        · rw [hdec, decide_eq_decide]; omega

private lemma nbrCard_of_testBit {k S u : ℕ} (hu : u < 2 ^ k) :
    let (c1, c2, c3, c4) := nbrCounts k S
    let N : Finset (Fin k) := Finset.univ.filter (fun b : Fin k => S.testBit (u ^^^ (1 <<< b.1)))
    (c1.testBit u = true → 1 ≤ N.card) ∧
    (c2.testBit u = true → 2 ≤ N.card) ∧
    (c3.testBit u = true → 3 ≤ N.card) ∧
    (c4.testBit u = true → 4 ≤ N.card) := by
  have hspec := nbrCountsLoop_spec (S := S) hu k le_rfl
  dsimp only [nbrCounts] at hspec ⊢
  have hcard : ((Finset.range k).filter (fun b => S.testBit (u ^^^ (1 <<< b)))).card =
      (Finset.univ.filter (fun b : Fin k => S.testBit (u ^^^ (1 <<< b.1)))).card := by
    refine Finset.card_bij (fun b hb => ⟨b, Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩)
      ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro b₁ _ b₂ _ heq
      exact congrArg Fin.val heq
    · intro b hb
      exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.2, (Finset.mem_filter.mp hb).2⟩, rfl⟩
  rw [hcard] at hspec
  rcases hspec with ⟨h1, h2, h3, h4⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h1] at h; exact of_decide_eq_true h
  · rw [h2] at h; exact of_decide_eq_true h
  · rw [h3] at h; exact of_decide_eq_true h
  · rw [h4] at h; exact of_decide_eq_true h

private def maskOfList (l : List ℕ) : ℕ :=
  l.foldl (fun acc u => acc ||| (1 <<< u)) 0

private lemma mem_of_testBit_foldl {l : List ℕ} {acc u : ℕ}
    (h : (l.foldl (fun a v => a ||| (1 <<< v)) acc).testBit u = true) :
    acc.testBit u = true ∨ u ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons v vs ih =>
    rcases ih h with hacc | hmem
    · rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hacc
      rcases Bool.or_eq_true_iff.mp hacc with ha | heq
      · exact Or.inl ha
      · have hvu : v = u := of_decide_eq_true heq
        exact Or.inr (by simp [hvu])
    · exact Or.inr (List.mem_cons_of_mem v hmem)

private lemma mem_of_testBit_maskOfList {l : List ℕ} {u : ℕ}
    (h : (maskOfList l).testBit u = true) : u ∈ l := by
  rcases mem_of_testBit_foldl h with h0 | hm
  · simp at h0
  · exact hm

end BitmaskEncoding

section MetaLifting

private def fiberSet (k n u : ℕ) (S : Set (Fin n → Bool)) : Set (Fin (k + n) → Bool) :=
  {x | vecToNat (fstVec k n x) = u ∧ sndVec k n x ∈ S}

private lemma ncard_fiberSet_le (k n u : ℕ) (S : Set (Fin n → Bool)) :
    (fiberSet k n u S).ncard ≤ S.ncard := by
  by_cases hu : u < 2 ^ k
  · have hsub : fiberSet k n u S ⊆ (fun y => joinVec (natToVec k u) y) '' S := by
      intro x ⟨h1, h2⟩
      refine ⟨sndVec k n x, h2, ?_⟩
      have hf : fstVec k n x = natToVec k u := by
        rw [← h1, natToVec_vecToNat]
      dsimp only
      rw [← hf, joinVec_fst_snd]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  · have hemp : fiberSet k n u S = ∅ := by
      ext x
      simp only [fiberSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨h1, _⟩
      exact hu (h1 ▸ vecToNat_lt (fstVec k n x))
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _

private def listFiberSet (k n : ℕ) (vs : List ℕ) (S : Set (Fin n → Bool)) :
    Set (Fin (k + n) → Bool) :=
  {x | vecToNat (fstVec k n x) ∈ vs ∧ sndVec k n x ∈ S}

private lemma ncard_listFiberSet_le (k n : ℕ) (vs : List ℕ) (S : Set (Fin n → Bool)) :
    (listFiberSet k n vs S).ncard ≤ vs.length * S.ncard := by
  induction vs with
  | nil =>
    have hemp : listFiberSet k n [] S = ∅ := by ext x; simp [listFiberSet]
    rw [hemp, Set.ncard_empty]
    simp
  | cons u us ih =>
    have hsub : listFiberSet k n (u :: us) S ⊆ fiberSet k n u S ∪ listFiberSet k n us S := by
      intro x ⟨hm, hy⟩
      rcases List.mem_cons.mp hm with rfl | hus
      · exact Or.inl ⟨rfl, hy⟩
      · exact Or.inr ⟨hus, hy⟩
    calc
      (listFiberSet k n (u :: us) S).ncard
          ≤ (fiberSet k n u S ∪ listFiberSet k n us S).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (fiberSet k n u S).ncard + (listFiberSet k n us S).ncard :=
            Set.ncard_union_le _ _
      _ ≤ S.ncard + us.length * S.ncard :=
            Nat.add_le_add (ncard_fiberSet_le k n u S) ih
      _ = (u :: us).length * S.ncard := by
            simp [Nat.succ_mul, Nat.add_comm]

-- 3-meta bootstrap lifting

private def stepMeta3 (k : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (L1, L2, L3) := st
  let (g1, g2, g3, _) := nbrCounts k L3
  let p2 := (nbrCounts k L2).2.2.1
  let p1 := (nbrCounts k L1).2.2.1
  let n3 := L3 ||| g3 ||| (L1 &&& g2) ||| (L2 &&& g1)
  let n2 := L2 ||| n3 ||| p2
  let n1 := L1 ||| n2 ||| p1
  (n1, n2, n3)

private def stepMeta3Iter (k : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, st => st
  | t + 1, st => stepMeta3Iter k t (stepMeta3 k st)

private def StateInv3 (k n : ℕ) (st : ℕ × ℕ × ℕ)
    (S1 S2 : Set (Fin n → Bool)) (A : Set (Fin (k + n) → Bool)) : Prop :=
  let (L1, L2, L3) := st
  (∀ u < 2 ^ k, L3.testBit u = true →
    ∀ y : Fin n → Bool, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A) ∧
  (∀ u < 2 ^ k, L2.testBit u = true →
    ∀ y ∈ S2, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A) ∧
  (∀ u < 2 ^ k, L1.testBit u = true →
    ∀ y ∈ S1, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A)

private lemma stateInv3_step {k n : ℕ} {st : ℕ × ℕ × ℕ}
    {S1 S2 : Set (Fin n → Bool)} {A : Set (Fin (k + n) → Bool)}
    (h12 : S1 ⊆ S2)
    (hp1 : Percolates (hypercube n) 1 S1) (hp2 : Percolates (hypercube n) 2 S2)
    (hinv : StateInv3 k n st S1 S2 A) :
    StateInv3 k n (stepMeta3 k st) S1 S2 A := by
  rcases st with ⟨L1, L2, L3⟩
  rcases hinv with ⟨hL3, hL2, hL1⟩
  have flip_lt : ∀ {u : ℕ} (hu : u < 2 ^ k) (b : Fin k), u ^^^ (1 <<< b.1) < 2 ^ k := by
    intro u hu b
    rw [← vecToNat_flipCoord_natToVec hu b]
    exact vecToNat_lt _
  have flip_eq : ∀ {u : ℕ} (hu : u < 2 ^ k) (b : Fin k),
      flipCoord (natToVec k u) b = natToVec k (u ^^^ (1 <<< b.1)) := by
    intro u hu b
    rw [← vecToNat_flipCoord_natToVec hu b, natToVec_vecToNat]
  have hn3 : ∀ u < 2 ^ k, (stepMeta3 k (L1, L2, L3)).2.2.testBit u = true →
      ∀ y : Fin n → Bool, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A := by
    intro u hu hbit
    have hc3 := nbrCard_of_testBit (S := L3) hu
    dsimp only [stepMeta3] at hbit
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hbit
    rcases hbit with ((h | h) | ⟨h1, hg2⟩) | ⟨h2, hg1⟩
    · exact hL3 u hu h
    · refine fiber_complete_zero (Finset.univ.filter (fun b : Fin k => L3.testBit (u ^^^ (1 <<< b.1))))
        (hc3.2.2.1 h) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL3 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
    · refine fiber_complete (j := 1) (by omega) hp1 (hL1 u hu h1)
        (Finset.univ.filter (fun b : Fin k => L3.testBit (u ^^^ (1 <<< b.1))))
        (hc3.2.1 hg2) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL3 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
    · refine fiber_complete (j := 2) (by omega) hp2 (hL2 u hu h2)
        (Finset.univ.filter (fun b : Fin k => L3.testBit (u ^^^ (1 <<< b.1))))
        (hc3.1 hg1) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL3 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
  have hn2 : ∀ u < 2 ^ k, (stepMeta3 k (L1, L2, L3)).2.1.testBit u = true →
      ∀ y ∈ S2, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A := by
    intro u hu hbit
    have hc2 := nbrCard_of_testBit (S := L2) hu
    change (L2 ||| (stepMeta3 k (L1, L2, L3)).2.2 ||| (nbrCounts k L2).2.2.1).testBit u = true at hbit
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with (h | h) | hp
    · exact hL2 u hu h
    · intro y _
      exact hn3 u hu h y
    · refine fiber_promote (Finset.univ.filter (fun b : Fin k => L2.testBit (u ^^^ (1 <<< b.1))))
        (hc2.2.2.1 hp) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL2 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
  have hn1 : ∀ u < 2 ^ k, (stepMeta3 k (L1, L2, L3)).1.testBit u = true →
      ∀ y ∈ S1, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A := by
    intro u hu hbit
    have hc1 := nbrCard_of_testBit (S := L1) hu
    change (L1 ||| (stepMeta3 k (L1, L2, L3)).2.1 ||| (nbrCounts k L1).2.2.1).testBit u = true at hbit
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with (h | h) | hp
    · exact hL1 u hu h
    · intro y hy
      exact hn2 u hu h y (h12 hy)
    · refine fiber_promote (Finset.univ.filter (fun b : Fin k => L1.testBit (u ^^^ (1 <<< b.1))))
        (hc1.2.2.1 hp) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL1 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
  exact ⟨hn3, hn2, hn1⟩

private lemma stateInv3_iter {k n : ℕ} {S1 S2 : Set (Fin n → Bool)} {A : Set (Fin (k + n) → Bool)}
    (h12 : S1 ⊆ S2)
    (hp1 : Percolates (hypercube n) 1 S1) (hp2 : Percolates (hypercube n) 2 S2) :
    ∀ (t : ℕ) (st : ℕ × ℕ × ℕ), StateInv3 k n st S1 S2 A →
      StateInv3 k n (stepMeta3Iter k t st) S1 S2 A
  | 0, _, h => h
  | t + 1, st, h => stateInv3_iter h12 hp1 hp2 t (stepMeta3 k st) (stateInv3_step h12 hp1 hp2 h)

private def seedSet3 (k n : ℕ) (vs1 vs2 vs3 : List ℕ)
    (S1 S2 S3 : Set (Fin n → Bool)) : Set (Fin (k + n) → Bool) :=
  listFiberSet k n vs1 S1 ∪ listFiberSet k n vs2 S2 ∪ listFiberSet k n vs3 S3

private lemma ncard_seedSet3_le (k n : ℕ) (vs1 vs2 vs3 : List ℕ)
    (S1 S2 S3 : Set (Fin n → Bool)) :
    (seedSet3 k n vs1 vs2 vs3 S1 S2 S3).ncard ≤
      vs1.length * S1.ncard + vs2.length * S2.ncard + vs3.length * S3.ncard := by
  unfold seedSet3
  calc
    ((listFiberSet k n vs1 S1 ∪ listFiberSet k n vs2 S2) ∪ listFiberSet k n vs3 S3).ncard
        ≤ (listFiberSet k n vs1 S1 ∪ listFiberSet k n vs2 S2).ncard +
            (listFiberSet k n vs3 S3).ncard := Set.ncard_union_le _ _
    _ ≤ ((listFiberSet k n vs1 S1).ncard + (listFiberSet k n vs2 S2).ncard) +
            (listFiberSet k n vs3 S3).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ vs1.length * S1.ncard + vs2.length * S2.ncard + vs3.length * S3.ncard :=
          Nat.add_le_add
            (Nat.add_le_add (ncard_listFiberSet_le k n vs1 S1) (ncard_listFiberSet_le k n vs2 S2))
            (ncard_listFiberSet_le k n vs3 S3)

private lemma percolates_seedSet3 {k n T : ℕ} {vs1 vs2 vs3 : List ℕ}
    {S1 S2 S3 : Set (Fin n → Bool)}
    (h12 : S1 ⊆ S2)
    (hp1 : Percolates (hypercube n) 1 S1)
    (hp2 : Percolates (hypercube n) 2 S2)
    (hp3 : Percolates (hypercube n) 3 S3)
    (hcert :
      let L3 := maskOfList vs3
      let L2 := L3 ||| maskOfList vs2
      let L1 := L2 ||| maskOfList vs1
      (stepMeta3Iter k T (L1, L2, L3)).2.2 = (1 <<< (1 <<< k)) - 1) :
    Percolates (hypercube (k + n)) 3 (seedSet3 k n vs1 vs2 vs3 S1 S2 S3) := by
  let L3 := maskOfList vs3
  let L2 := L3 ||| maskOfList vs2
  let L1 := L2 ||| maskOfList vs1
  let A := seedSet3 k n vs1 vs2 vs3 S1 S2 S3
  have hinit3 : ∀ u < 2 ^ k, L3.testBit u = true →
      ∀ y : Fin n → Bool, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A := by
    intro u hu hbit
    have hmem : u ∈ vs3 := mem_of_testBit_maskOfList hbit
    refine fiber_complete (j := 3) le_rfl hp3 ?_ ∅ (by simp) (by simp)
    intro y hy
    apply subset_cl
    exact Or.inr ⟨by rw [fstVec_joinVec, vecToNat_natToVec hu]; exact hmem,
      by rw [sndVec_joinVec]; exact hy⟩
  have hinit2 : ∀ u < 2 ^ k, L2.testBit u = true →
      ∀ y ∈ S2, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A := by
    intro u hu hbit y hy
    rcases Bool.or_eq_true_iff.mp (by simpa [L2, Nat.testBit_or] using hbit) with h3 | h2
    · exact hinit3 u hu h3 y
    · apply subset_cl
      exact Or.inl (Or.inr ⟨by rw [fstVec_joinVec, vecToNat_natToVec hu]; exact mem_of_testBit_maskOfList h2,
        by rw [sndVec_joinVec]; exact hy⟩)
  have hinit1 : ∀ u < 2 ^ k, L1.testBit u = true →
      ∀ y ∈ S1, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 3 A := by
    intro u hu hbit y hy
    rcases Bool.or_eq_true_iff.mp (by simpa [L1, Nat.testBit_or] using hbit) with h2 | h1
    · exact hinit2 u hu h2 y (h12 hy)
    · apply subset_cl
      exact Or.inl (Or.inl ⟨by rw [fstVec_joinVec, vecToNat_natToVec hu]; exact mem_of_testBit_maskOfList h1,
        by rw [sndVec_joinVec]; exact hy⟩)
  have hfin := stateInv3_iter h12 hp1 hp2 T (L1, L2, L3) ⟨hinit3, hinit2, hinit1⟩
  intro x
  have hu : vecToNat (fstVec k n x) < 2 ^ k := vecToNat_lt _
  have hall : (stepMeta3Iter k T (L1, L2, L3)).2.2.testBit (vecToNat (fstVec k n x)) = true := by
    rw [hcert, Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hu
  have hcl := hfin.1 _ hu hall (sndVec k n x)
  rw [natToVec_vecToNat, joinVec_fst_snd] at hcl
  exact hcl

-- 4-meta bootstrap lifting

private def stepMeta4 (k : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (L1, L2, L3, L4) := st
  let (g1, g2, g3, g4) := nbrCounts k L4
  let p3 := (nbrCounts k L3).2.2.2
  let p2 := (nbrCounts k L2).2.2.2
  let p1 := (nbrCounts k L1).2.2.2
  let n4 := L4 ||| g4 ||| (L1 &&& g3) ||| (L2 &&& g2) ||| (L3 &&& g1)
  let n3 := L3 ||| n4 ||| p3
  let n2 := L2 ||| n3 ||| p2
  let n1 := L1 ||| n2 ||| p1
  (n1, n2, n3, n4)

private def stepMeta4Iter (k : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, st => st
  | t + 1, st => stepMeta4Iter k t (stepMeta4 k st)

private lemma stepMeta4Iter_add (k a b : ℕ) (st : ℕ × ℕ × ℕ × ℕ) :
    stepMeta4Iter k (a + b) st = stepMeta4Iter k b (stepMeta4Iter k a st) := by
  induction a generalizing st with
  | zero => simp [stepMeta4Iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (stepMeta4 k st)

private def StateInv4 (k n : ℕ) (st : ℕ × ℕ × ℕ × ℕ)
    (S1 S2 S3 : Set (Fin n → Bool)) (A : Set (Fin (k + n) → Bool)) : Prop :=
  let (L1, L2, L3, L4) := st
  (∀ u < 2 ^ k, L4.testBit u = true →
    ∀ y : Fin n → Bool, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A) ∧
  (∀ u < 2 ^ k, L3.testBit u = true →
    ∀ y ∈ S3, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A) ∧
  (∀ u < 2 ^ k, L2.testBit u = true →
    ∀ y ∈ S2, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A) ∧
  (∀ u < 2 ^ k, L1.testBit u = true →
    ∀ y ∈ S1, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A)

private lemma stateInv4_step {k n : ℕ} {st : ℕ × ℕ × ℕ × ℕ}
    {S1 S2 S3 : Set (Fin n → Bool)} {A : Set (Fin (k + n) → Bool)}
    (h12 : S1 ⊆ S2) (h23 : S2 ⊆ S3)
    (hp1 : Percolates (hypercube n) 1 S1)
    (hp2 : Percolates (hypercube n) 2 S2)
    (hp3 : Percolates (hypercube n) 3 S3)
    (hinv : StateInv4 k n st S1 S2 S3 A) :
    StateInv4 k n (stepMeta4 k st) S1 S2 S3 A := by
  rcases st with ⟨L1, L2, L3, L4⟩
  rcases hinv with ⟨hL4, hL3, hL2, hL1⟩
  have flip_lt : ∀ {u : ℕ} (hu : u < 2 ^ k) (b : Fin k), u ^^^ (1 <<< b.1) < 2 ^ k := by
    intro u hu b
    rw [← vecToNat_flipCoord_natToVec hu b]
    exact vecToNat_lt _
  have flip_eq : ∀ {u : ℕ} (hu : u < 2 ^ k) (b : Fin k),
      flipCoord (natToVec k u) b = natToVec k (u ^^^ (1 <<< b.1)) := by
    intro u hu b
    rw [← vecToNat_flipCoord_natToVec hu b, natToVec_vecToNat]
  have hn4 : ∀ u < 2 ^ k, (stepMeta4 k (L1, L2, L3, L4)).2.2.2.testBit u = true →
      ∀ y : Fin n → Bool, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit
    have hc4 := nbrCard_of_testBit (S := L4) hu
    dsimp only [stepMeta4] at hbit
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hbit
    rcases hbit with (((h | h) | ⟨h1, hg3⟩) | ⟨h2, hg2⟩) | ⟨h3, hg1⟩
    · exact hL4 u hu h
    · refine fiber_complete_zero (Finset.univ.filter (fun b : Fin k => L4.testBit (u ^^^ (1 <<< b.1))))
        (hc4.2.2.2 h) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL4 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
    · refine fiber_complete (j := 1) (by omega) hp1 (hL1 u hu h1)
        (Finset.univ.filter (fun b : Fin k => L4.testBit (u ^^^ (1 <<< b.1))))
        (hc4.2.2.1 hg3) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL4 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
    · refine fiber_complete (j := 2) (by omega) hp2 (hL2 u hu h2)
        (Finset.univ.filter (fun b : Fin k => L4.testBit (u ^^^ (1 <<< b.1))))
        (hc4.2.1 hg2) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL4 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
    · refine fiber_complete (j := 3) (by omega) hp3 (hL3 u hu h3)
        (Finset.univ.filter (fun b : Fin k => L4.testBit (u ^^^ (1 <<< b.1))))
        (hc4.1 hg1) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL4 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
  have hn3 : ∀ u < 2 ^ k, (stepMeta4 k (L1, L2, L3, L4)).2.2.1.testBit u = true →
      ∀ y ∈ S3, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit
    have hc3 := nbrCard_of_testBit (S := L3) hu
    change (L3 ||| (stepMeta4 k (L1, L2, L3, L4)).2.2.2 ||| (nbrCounts k L3).2.2.2).testBit u = true at hbit
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with (h | h) | hp
    · exact hL3 u hu h
    · intro y _
      exact hn4 u hu h y
    · refine fiber_promote (Finset.univ.filter (fun b : Fin k => L3.testBit (u ^^^ (1 <<< b.1))))
        (hc3.2.2.2 hp) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL3 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
  have hn2 : ∀ u < 2 ^ k, (stepMeta4 k (L1, L2, L3, L4)).2.1.testBit u = true →
      ∀ y ∈ S2, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit
    have hc2 := nbrCard_of_testBit (S := L2) hu
    change (L2 ||| (stepMeta4 k (L1, L2, L3, L4)).2.2.1 ||| (nbrCounts k L2).2.2.2).testBit u = true at hbit
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with (h | h) | hp
    · exact hL2 u hu h
    · intro y hy
      exact hn3 u hu h y (h23 hy)
    · refine fiber_promote (Finset.univ.filter (fun b : Fin k => L2.testBit (u ^^^ (1 <<< b.1))))
        (hc2.2.2.2 hp) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL2 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
  have hn1 : ∀ u < 2 ^ k, (stepMeta4 k (L1, L2, L3, L4)).1.testBit u = true →
      ∀ y ∈ S1, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit
    have hc1 := nbrCard_of_testBit (S := L1) hu
    change (L1 ||| (stepMeta4 k (L1, L2, L3, L4)).2.1 ||| (nbrCounts k L1).2.2.2).testBit u = true at hbit
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with (h | h) | hp
    · exact hL1 u hu h
    · intro y hy
      exact hn2 u hu h y (h12 hy)
    · refine fiber_promote (Finset.univ.filter (fun b : Fin k => L1.testBit (u ^^^ (1 <<< b.1))))
        (hc1.2.2.2 hp) ?_
      intro b hb
      rw [flip_eq hu b]
      exact hL1 _ (flip_lt hu b) (Finset.mem_filter.mp hb).2
  exact ⟨hn4, hn3, hn2, hn1⟩

private lemma stateInv4_iter {k n : ℕ} {S1 S2 S3 : Set (Fin n → Bool)}
    {A : Set (Fin (k + n) → Bool)}
    (h12 : S1 ⊆ S2) (h23 : S2 ⊆ S3)
    (hp1 : Percolates (hypercube n) 1 S1)
    (hp2 : Percolates (hypercube n) 2 S2)
    (hp3 : Percolates (hypercube n) 3 S3) :
    ∀ (t : ℕ) (st : ℕ × ℕ × ℕ × ℕ), StateInv4 k n st S1 S2 S3 A →
      StateInv4 k n (stepMeta4Iter k t st) S1 S2 S3 A
  | 0, _, h => h
  | t + 1, st, h =>
    stateInv4_iter h12 h23 hp1 hp2 hp3 t (stepMeta4 k st)
      (stateInv4_step h12 h23 hp1 hp2 hp3 h)

private def seedSet4 (k n : ℕ) (vs1 vs2 vs3 vs4 : List ℕ)
    (S1 S2 S3 S4 : Set (Fin n → Bool)) : Set (Fin (k + n) → Bool) :=
  listFiberSet k n vs1 S1 ∪ listFiberSet k n vs2 S2 ∪
    listFiberSet k n vs3 S3 ∪ listFiberSet k n vs4 S4

private lemma ncard_seedSet4_le (k n : ℕ) (vs1 vs2 vs3 vs4 : List ℕ)
    (S1 S2 S3 S4 : Set (Fin n → Bool)) :
    (seedSet4 k n vs1 vs2 vs3 vs4 S1 S2 S3 S4).ncard ≤
      vs1.length * S1.ncard + vs2.length * S2.ncard +
        vs3.length * S3.ncard + vs4.length * S4.ncard := by
  unfold seedSet4
  have h1 := Set.ncard_union_le
    (listFiberSet k n vs1 S1 ∪ listFiberSet k n vs2 S2 ∪ listFiberSet k n vs3 S3)
    (listFiberSet k n vs4 S4)
  have h2 := Set.ncard_union_le
    (listFiberSet k n vs1 S1 ∪ listFiberSet k n vs2 S2)
    (listFiberSet k n vs3 S3)
  have h3 := Set.ncard_union_le (listFiberSet k n vs1 S1) (listFiberSet k n vs2 S2)
  have c1 := ncard_listFiberSet_le k n vs1 S1
  have c2 := ncard_listFiberSet_le k n vs2 S2
  have c3 := ncard_listFiberSet_le k n vs3 S3
  have c4 := ncard_listFiberSet_le k n vs4 S4
  omega

private lemma percolates_seedSet4 {k n T : ℕ} {vs1 vs2 vs3 vs4 : List ℕ}
    {S1 S2 S3 S4 : Set (Fin n → Bool)}
    (h12 : S1 ⊆ S2) (h23 : S2 ⊆ S3)
    (hp1 : Percolates (hypercube n) 1 S1)
    (hp2 : Percolates (hypercube n) 2 S2)
    (hp3 : Percolates (hypercube n) 3 S3)
    (hp4 : Percolates (hypercube n) 4 S4)
    (hcert :
      let L4 := maskOfList vs4
      let L3 := L4 ||| maskOfList vs3
      let L2 := L3 ||| maskOfList vs2
      let L1 := L2 ||| maskOfList vs1
      (stepMeta4Iter k T (L1, L2, L3, L4)).2.2.2 = (1 <<< (1 <<< k)) - 1) :
    Percolates (hypercube (k + n)) 4 (seedSet4 k n vs1 vs2 vs3 vs4 S1 S2 S3 S4) := by
  let L4 := maskOfList vs4
  let L3 := L4 ||| maskOfList vs3
  let L2 := L3 ||| maskOfList vs2
  let L1 := L2 ||| maskOfList vs1
  let A := seedSet4 k n vs1 vs2 vs3 vs4 S1 S2 S3 S4
  have hinit4 : ∀ u < 2 ^ k, L4.testBit u = true →
      ∀ y : Fin n → Bool, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit
    have hmem : u ∈ vs4 := mem_of_testBit_maskOfList hbit
    refine fiber_complete (j := 4) le_rfl hp4 ?_ ∅ (by simp) (by simp)
    intro y hy
    apply subset_cl
    exact Or.inr ⟨by rw [fstVec_joinVec, vecToNat_natToVec hu]; exact hmem,
      by rw [sndVec_joinVec]; exact hy⟩
  have hinit3 : ∀ u < 2 ^ k, L3.testBit u = true →
      ∀ y ∈ S3, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit y hy
    rcases Bool.or_eq_true_iff.mp (by simpa [L3, Nat.testBit_or] using hbit) with h4 | h3
    · exact hinit4 u hu h4 y
    · apply subset_cl
      exact Or.inl (Or.inr ⟨by rw [fstVec_joinVec, vecToNat_natToVec hu]; exact mem_of_testBit_maskOfList h3,
        by rw [sndVec_joinVec]; exact hy⟩)
  have hinit2 : ∀ u < 2 ^ k, L2.testBit u = true →
      ∀ y ∈ S2, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit y hy
    rcases Bool.or_eq_true_iff.mp (by simpa [L2, Nat.testBit_or] using hbit) with h3 | h2
    · exact hinit3 u hu h3 y (h23 hy)
    · apply subset_cl
      exact Or.inl (Or.inl (Or.inr ⟨by rw [fstVec_joinVec, vecToNat_natToVec hu]; exact mem_of_testBit_maskOfList h2,
        by rw [sndVec_joinVec]; exact hy⟩))
  have hinit1 : ∀ u < 2 ^ k, L1.testBit u = true →
      ∀ y ∈ S1, joinVec (natToVec k u) y ∈ Cl (hypercube (k + n)) 4 A := by
    intro u hu hbit y hy
    rcases Bool.or_eq_true_iff.mp (by simpa [L1, Nat.testBit_or] using hbit) with h2 | h1
    · exact hinit2 u hu h2 y (h12 hy)
    · apply subset_cl
      exact Or.inl (Or.inl (Or.inl ⟨by rw [fstVec_joinVec, vecToNat_natToVec hu]; exact mem_of_testBit_maskOfList h1,
        by rw [sndVec_joinVec]; exact hy⟩))
  have hfin := stateInv4_iter h12 h23 hp1 hp2 hp3 T (L1, L2, L3, L4)
    ⟨hinit4, hinit3, hinit2, hinit1⟩
  intro x
  have hu : vecToNat (fstVec k n x) < 2 ^ k := vecToNat_lt _
  have hall : (stepMeta4Iter k T (L1, L2, L3, L4)).2.2.2.testBit (vecToNat (fstVec k n x)) = true := by
    rw [hcert, Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hu
  have hcl := hfin.1 _ hu hall (sndVec k n x)
  rw [natToVec_vecToNat, joinVec_fst_snd] at hcl
  exact hcl

end MetaLifting

section BaseFamilies

private def zeroVec (d : ℕ) : Fin d → Bool := fun _ => false

private def hammingWeight {d : ℕ} (v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => v i = true)).card

private lemma hammingWeight_flipCoord_lt {d : ℕ} {v : Fin d → Bool} {i : Fin d}
    (hi : v i = true) : hammingWeight (flipCoord v i) < hammingWeight v := by
  unfold hammingWeight
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
    simp [flipCoord, hi]
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hji : j = i
    · subst hji; simp [flipCoord, hi] at hj
    · rw [flipCoord_ne v hji] at hj
      exact hj.2

private lemma eq_zeroVec_of_hammingWeight_zero {d : ℕ} {v : Fin d → Bool}
    (h : hammingWeight v = 0) : v = zeroVec d := by
  funext i
  by_contra hne
  have ht : v i = true := by cases hv : v i <;> simp_all [zeroVec]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin d => v j = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have hpos : 0 < hammingWeight v := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

-- Family S1^d

private def S1 (d : ℕ) : Set (Fin d → Bool) := {zeroVec d}

private lemma ncard_S1 (d : ℕ) : (S1 d).ncard = 1 := by
  simp [S1]

private lemma percolates_S1 (d : ℕ) : Percolates (hypercube d) 1 (S1 d) := by
  intro v
  suffices h : ∀ w : ℕ, ∀ x : Fin d → Bool, hammingWeight x = w → x ∈ Cl (hypercube d) 1 (S1 d) by
    exact h (hammingWeight v) v rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro x hx
    cases w with
    | zero =>
      rw [eq_zeroVec_of_hammingWeight_zero hx]
      exact subset_cl _ _ _ (Set.mem_singleton _)
    | succ w' =>
      have hne : (Finset.univ.filter (fun i : Fin d => x i = true)).Nonempty :=
        Finset.card_pos.mp (by rw [← hammingWeight, hx]; omega)
      rcases hne with ⟨i, hi⟩
      have hxi : x i = true := (Finset.mem_filter.mp hi).2
      refine mem_cl_of_flipCoords {i} (by simp) ?_
      intro j hj
      rw [Finset.mem_singleton.mp hj]
      exact ih (hammingWeight (flipCoord x i)) (hx ▸ hammingWeight_flipCoord_lt hxi) _ rfl

-- Family S2^{2p}

private def pairVec (p : ℕ) (i : Fin p) : Fin (2 * p) → Bool :=
  fun j => decide (j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1)

private def S2 (p : ℕ) : Set (Fin (2 * p) → Bool) :=
  {zeroVec (2 * p)} ∪ Set.range (pairVec p)

private lemma S1_subset_S2 (p : ℕ) : S1 (2 * p) ⊆ S2 p :=
  Set.subset_union_left

private lemma ncard_S2_le (p : ℕ) : (S2 p).ncard ≤ p + 1 := by
  unfold S2
  calc
    ({zeroVec (2 * p)} ∪ Set.range (pairVec p)).ncard
        ≤ ({zeroVec (2 * p)} : Set (Fin (2 * p) → Bool)).ncard + (Set.range (pairVec p)).ncard :=
          Set.ncard_union_le _ _
    _ = 1 + (Set.range (pairVec p)).ncard := by simp
    _ ≤ 1 + (Set.univ : Set (Fin p)).ncard := by
          rw [← Set.image_univ]
          exact Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) 1
    _ = p + 1 := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
          omega

private lemma percolates_S2 (p : ℕ) : Percolates (hypercube (2 * p)) 2 (S2 p) := by
  intro v
  suffices h : ∀ w : ℕ, ∀ x : Fin (2 * p) → Bool,
      hammingWeight x = w → x ∈ Cl (hypercube (2 * p)) 2 (S2 p) by
    exact h (hammingWeight v) v rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro x hx
    match w with
    | 0 =>
      rw [eq_zeroVec_of_hammingWeight_zero hx]
      exact subset_cl _ _ _ (Or.inl (Set.mem_singleton _))
    | 1 =>
      have hcard1 : (Finset.univ.filter (fun j : Fin (2 * p) => x j = true)).card = 1 := hx
      rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
      have hxa : x a = true := by
        have hm : a ∈ Finset.univ.filter (fun j : Fin (2 * p) => x j = true) := by
          rw [ha]; simp
        exact (Finset.mem_filter.mp hm).2
      have hxne : ∀ j : Fin (2 * p), j ≠ a → x j = false := by
        intro j hj
        by_contra hne
        have ht : x j = true := by cases hv : x j <;> simp_all
        have hm : j ∈ Finset.univ.filter (fun k : Fin (2 * p) => x k = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        rw [ha, Finset.mem_singleton] at hm
        exact hj hm
      let q : Fin p := ⟨a.1 / 2, by omega⟩
      let b : Fin (2 * p) :=
        if h : a.1 % 2 = 0 then ⟨a.1 + 1, by omega⟩ else ⟨a.1 - 1, by omega⟩
      have hab : a ≠ b := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [b] at hval
        split_ifs at hval
        · simp at hval
        · simp at hval; omega
      have hflip_a : flipCoord x a = zeroVec (2 * p) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp [flipCoord, hxa, zeroVec]
        · rw [flipCoord_ne x hj, hxne j hj]; rfl
      have hflip_b : flipCoord x b = pairVec p q := by
        funext j
        have hba : b ≠ a := hab.symm
        have hxb : x b = false := hxne b hba
        have ha_cases : a.1 = 2 * q.1 ∨ a.1 = 2 * q.1 + 1 := by
          simp only [q]
          omega
        have hb_cases : (a.1 = 2 * q.1 ∧ b.1 = 2 * q.1 + 1) ∨
            (a.1 = 2 * q.1 + 1 ∧ b.1 = 2 * q.1) := by
          simp only [q, b]
          split_ifs <;> simp <;> omega
        by_cases hjb : j = b
        · subst hjb
          rw [flipCoord_self, hxb]
          simp only [Bool.not_false, pairVec]
          rcases hb_cases with ⟨_, hb1⟩ | ⟨_, hb1⟩ <;> simp [hb1]
        · rw [flipCoord_ne x hjb]
          by_cases hja : j = a
          · subst hja
            rw [hxa]
            simp only [pairVec]
            rcases ha_cases with ha1 | ha1 <;> simp [ha1]
          · rw [hxne j hja]
            simp only [pairVec]
            have hne1 : j.1 ≠ 2 * q.1 := by
              intro h1
              rcases hb_cases with ⟨ha1, _⟩ | ⟨_, hb1⟩
              · exact hja (Fin.ext (by omega))
              · exact hjb (Fin.ext (by omega))
            have hne2 : j.1 ≠ 2 * q.1 + 1 := by
              intro h2
              rcases hb_cases with ⟨_, hb1⟩ | ⟨ha1, _⟩
              · exact hjb (Fin.ext (by omega))
              · exact hja (Fin.ext (by omega))
            simp [hne1, hne2]
      refine mem_cl_of_flipCoords ({a, b} : Finset (Fin (2 * p))) ?_ ?_
      · rw [Finset.card_pair hab]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hb'
        · rw [hflip_a]
          exact subset_cl _ _ _ (Or.inl (Set.mem_singleton _))
        · rw [Finset.mem_singleton.mp hb', hflip_b]
          exact subset_cl _ _ _ (Or.inr ⟨q, rfl⟩)
    | w' + 2 =>
      have hcard2 : 1 < (Finset.univ.filter (fun j : Fin (2 * p) => x j = true)).card := by
        rw [← hammingWeight, hx]; omega
      rcases Finset.one_lt_card.mp hcard2 with ⟨a, ha, b, hb, hab⟩
      have hxa : x a = true := (Finset.mem_filter.mp ha).2
      have hxb : x b = true := (Finset.mem_filter.mp hb).2
      refine mem_cl_of_flipCoords ({a, b} : Finset (Fin (2 * p))) ?_ ?_
      · rw [Finset.card_pair hab]
      · intro j hj
        rcases Finset.mem_insert.mp hj with ha' | hb'
        · rw [ha']
          exact ih (hammingWeight (flipCoord x a)) (hx ▸ hammingWeight_flipCoord_lt hxa) _ rfl
        · rw [Finset.mem_singleton.mp hb']
          exact ih (hammingWeight (flipCoord x b)) (hx ▸ hammingWeight_flipCoord_lt hxb) _ rfl

end BaseFamilies

section Certificates

-- Certificate 1: Noel's Q_6 3-meta labeling (counts 1, 4, 5)

private def ell6_vs1 : List ℕ := [12, 26, 45, 59, 62]
private def ell6_vs2 : List ℕ := [0, 5, 40, 48]
private def ell6_vs3 : List ℕ := [3]

private lemma ell6_cert :
    let L3 := maskOfList ell6_vs3
    let L2 := L3 ||| maskOfList ell6_vs2
    let L1 := L2 ||| maskOfList ell6_vs1
    (stepMeta3Iter 6 12 (L1, L2, L3)).2.2 = (1 <<< (1 <<< 6)) - 1 := by
  decide

-- Certificate 2: Noel's S_4^6 base set (size 18 on Q_6)

private def s46_vs : List ℕ :=
  [3, 6, 8, 15, 17, 18, 20, 27, 29, 30, 33, 43, 45, 46, 48, 55, 57, 58]

private lemma s46_cert :
    let L4 := maskOfList s46_vs
    let L3 := L4 ||| maskOfList []
    let L2 := L3 ||| maskOfList []
    let L1 := L2 ||| maskOfList []
    (stepMeta4Iter 6 6 (L1, L2, L3, L4)).2.2.2 = (1 <<< (1 <<< 6)) - 1 := by
  decide

-- Certificate 3: Noel's Q_4 4-meta labeling (counts 1, 3, 3, 1)

private def ell4_vs1 : List ℕ := [12]
private def ell4_vs2 : List ℕ := [0, 9, 10]
private def ell4_vs3 : List ℕ := [3, 5, 15]
private def ell4_vs4 : List ℕ := [6]

private lemma ell4_cert :
    let L4 := maskOfList ell4_vs4
    let L3 := L4 ||| maskOfList ell4_vs3
    let L2 := L3 ||| maskOfList ell4_vs2
    let L1 := L2 ||| maskOfList ell4_vs1
    (stepMeta4Iter 4 7 (L1, L2, L3, L4)).2.2.2 = (1 <<< (1 <<< 4)) - 1 := by
  decide

-- Certificate 4: Optimal Q_8 4-meta labeling (counts 1, 6, 14, 14)

private def ell8_vs1 : List ℕ :=
  [5, 6, 9, 15, 30, 58, 68, 130, 153, 175, 198, 204, 210, 212]
private def ell8_vs2 : List ℕ :=
  [3, 27, 51, 53, 83, 85, 96, 106, 163, 219, 225, 235, 245, 249]
private def ell8_vs3 : List ℕ := [48, 80, 99, 101, 102, 240]
private def ell8_vs4 : List ℕ := [111]

private lemma ell8_cert :
    let L4 := maskOfList ell8_vs4
    let L3 := L4 ||| maskOfList ell8_vs3
    let L2 := L3 ||| maskOfList ell8_vs2
    let L1 := L2 ||| maskOfList ell8_vs1
    (stepMeta4Iter 8 27 (L1, L2, L3, L4)).2.2.2 = (1 <<< (1 <<< 8)) - 1 := by
  decide

-- Certificate 5: Noel's Q_12 4-meta labeling (counts 1, 9, 33, 55)

private def ell12_vs1 : List ℕ :=
  [25, 98, 149, 311, 337, 407, 541, 578, 651, 779, 978, 1037, 1061, 1098, 1191,
   1303, 1318, 1546, 1560, 1638, 2062, 2064, 2132, 2188, 2226, 2287, 2309, 2335,
   2337, 2350, 2352, 2376, 2405, 2513, 2611, 2665, 2751, 2843, 2889, 2959, 2967,
   3102, 3138, 3145, 3164, 3173, 3309, 3335, 3393, 3506, 3679, 3751, 3855, 3915, 4071]
private def ell12_vs2 : List ℕ :=
  [43, 83, 135, 257, 275, 513, 1043, 1059, 2051, 2071, 2086, 2089, 2130, 2145,
   2163, 2215, 2338, 2375, 2379, 2443, 2565, 2577, 2599, 2689, 2707, 2947, 3073,
   3087, 3143, 3203, 3330, 3586, 3595]
private def ell12_vs3 : List ℕ :=
  [129, 130, 2074, 2090, 2176, 2247, 2499, 2755, 3082]
private def ell12_vs4 : List ℕ := [0]

private def ell12_st0 : ℕ × ℕ × ℕ × ℕ :=
  (0x8000000000000000000000000000000000000008000000000000008000000000000000000000000080000000000000000080000000000000000000080400000000000000000004000000000000000000000000000200000000000000840000200000000000000000000000000800000020100002840000000040008402000000000000000000000000008080080000000000000200000000000800000000000000000000088000000000080002000002000000000000080080000200200000000000020008000000000000080000000020000009800001400680000020000080000000008000040080000010010008000200140000000006400481400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000001000400000000000000000000000000000000000000000000000000000000400080000000000000000000000000008000000000000000000000040000000028000820000000000000040000000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000000004000000002000000200000000000000000000000000800000000000000002000000800000000800020000000000000000000000000020008600000004000800000000080002000001,
   0x80400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000800000000000000800000000000008402000000000000000000000000000000080000000000000000000000000000000000000000000000080000000000080002000000000000000000000080000200200000000000000008000000000000080000000000000008800000000400000000000000000000008000000080000000010008000200040000000006400480000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000800020000000000000000000000000000008600000000000800000000080000000001,
   0x400000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000008000000000000000010000000000000000000004000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000001,
   0x1)
private def ell12_st15 : ℕ × ℕ × ℕ × ℕ :=
  (0x80000000000000000000000000000000000000080000000000000088000000000000000000000000800000000000000000800000000000000000000c0c00000000000000000004000000000000000000000000088a000000000000888e00002000000000000000000000000008000000201000028e000000004000ccce00000000000000000000000000808008000000000000020000000000080000000000000000000008800000000008000a000002000000000000080088000a00aa000000000002000800000000000008080000002200000baa0001400e888888ae0000800000000088000400800000108f000c000e001c008e000ccece0c8fccef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000001000400000000000000000000000000000000000000000000000000000000400080000000000000000000000000008000000000000000000000040000000028000820080000000000040000000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000000004000000002000000200000000000000000000000000800000000000000002000000800000008a000a0000000000000000000000000020008f000000040008000000000808020a000f,
   0x80400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000800000000000000800000000000008c0e00000000000000000000000000000008000000000000000000000000000000000000000000000008000000000008000a0000000000000000000000800002002a00000000000000080000000000000808000000000000088000000004000000000000000000000088000000800000008f0008000200040000000006440480040f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000800020000000000000000000000000000008f0000000000080000000008000000000b,
   0x800000000000000000000000000000c0e00000000000000000000000000000008000000000000000000000000000000000000000000000008000000000000000a0000000000000000000000000000000a00000000000000080000000000000008000000000000000000000000000000000000000000000088000000000000008f0000000000000000000004040400040f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f0000000000000000000000000000000b,
   0x800000000000000000000000000000c0e00000000000000000000000000000008000000000000000000000000000000000000000000000008000000000000000a0000000000000000000000000000000a00000000000000080000000000000008000000000000000000000000000000000000000000000088000000000000008f0000000000000000000004040400040f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f0000000000000000000000000000000b)
private def ell12_st30 : ℕ × ℕ × ℕ × ℕ :=
  (0x80000000000000000000000000000000000000080000000000000088880000000000000000000000800000000000000000800000000000000000008c8c00000000000000000004000000000000000000000000feee000000000000eeee0000200000000000000000000000000800002020d000fffe000020204000feee000000000000000000000000888888880000000000000a00000000008888888800000000000000088000808088aaa8aa000002000000000000088888aaaaaaaa00000000008a88aa0000000088aaa8aa0004ffffb7ffffff000dffffffffffff0000808080aaa8aa00048080a8bfbaff000defffffffffff000fffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000001000400000000000000000000000000000000000000000000000000000000400080000000000000000000000000008000000000000000000000040000000028000820aa0000000000040000000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000000004000000002000000200000000000000000000000000aa00aa00000000000a000a0080000000aa00aa00000000000000000000000000aa00af0000000c000a000f0000080c22aa22af,
   0x8c8c00000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000800000000000000aa000000000000eeee0000000000000000000000000000008800000000000000000000000000000888000000000000000800000080000800aa000000000000000000008888000aa8aa0000000000000088000000000000088800000000000008880000000400008ccc00000080000000aa00000080000000bf000800aa000c00aa0000efff0c8cffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000000000000000000000008008a000000000000000000000000000000af00000000000800000000080c000800af,
   0x8c8c00000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000800000000000000aa000000000000eeee0000000000000000000000000000008800000000000000000000000000000888000000000000000800000080000000aa0000000000000000000088880008a8aa0000000000000088000000000000088800000000000008880000000400008ccc00000080000000aa00000080000000bf000000aa000800aa0000efff0c8cffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000000000000000000000000008a000000000000000000000000000000af00000000000000000000080c000800af,
   0x8c8c00000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000800000000000000aa000000000000eeee0000000000000000000000000000008800000000000000000000000000000888000000000000000800000080000000aa0000000000000000000088880008a8aa0000000000000088000000000000088800000000000008880000000400008ccc00000080000000aa00000080000000bf000000aa000800aa0000efff0c8cffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000000000000000000000000008a000000000000000000000000000000af00000000000000000000080c000800af)
private def ell12_st45 : ℕ × ℕ × ℕ × ℕ :=
  (0xaaaa0000a8aa0008a8aa000080a8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000a8aaaaaaaaaaafafafafaaaaaaaaafafafaf0008aaaa0000aaaa088eaaaa0008a8aaffffffffffffffffffffffffffffffff0000aaaa0000aaaa0008aaaa0000aaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaaeefaaaeaaaeaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffffffff00000000000000080000000000000088000000000a0a0a8a00000000aaaaaaaa000000000000088a00000000000080a8000000c00f8f8fef00000000afafafaf00000008000000000008a8aa000080a8dfffffff4fdfdfffffffffffffffffff00000000000000080000aaaa0000a8aaefffffffdfffffffffffffffffffffff000000000a0e0a0a00000000aaaaaaaa000000000a0e0a0a00000000aaaaaaaa000000000a0a0a0a00000000aaaaaaaa000000000f0f0f8f00000000afafafaf0008088a0a0a0a0aa8aeaaaaaaaaaaaa4fdfdfff0e4f4fdfffffffffefffffff088a00080a0a088affffffffefffffffdfffffff4fdfdfffffffffffffffffff,
   0xa88a000080a8000080a800000088aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000a8aa0000a8aa000080a88aaaaaaaafafafafaaaaaaaaafafafaf0000aaaa0000a8aa0008a8aa000080a8ffffffffffffffffffffffffffffffff0000aaaa0000aaaa0000aaaa0000a8aaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaa8aeaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000088000000000a0a0a0a00000000aaaaaaaa00000000000000080000000000000088000000000f0f0f8f00000000afafafaf0000000000000000000080a8000000804f9fdfff0e4f4fdfffffffffefffffff00000000000000000000a8aa000080a88fefffff4fdfdfffefffffffffffffff000000000a0a0a0a00000000aaaaaaaa000000000a0a0a0a00000000aaaaaaaa000000000a0a080a00000000aaaaaaaa000000000f0f0f0f00000000afafafaf000000080a0a080a80a8a8aaaaaaaaaa0e4f4fdf0a0e0e4fefffffffaeefefff00080000080a0008efffffffafefefff4fdfdfff0f4f4fdfffffffffefffffff,
   0xa88a000080a8000080a800000088aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000a8aa0000a8aa000080a88aaaaaaaafafafafaaaaaaaaafafafaf0000aaaa0000a8aa0008a8aa000080a8ffffffffffffffffffffffffffffffff0000aaaa0000aaaa0000aaaa0000a8aaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaa8aeaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000088000000000a0a0a0a00000000aaaaaaaa00000000000000080000000000000088000000000f0f0f8f00000000afafafaf0000000000000000000080a8000000804f9fdfff0e4f4fdfffffffffefffffff00000000000000000000a8aa000080a88fefffff4fdfdfffefffffffffffffff000000000a0a0a0a00000000aaaaaaaa000000000a0a0a0a00000000aaaaaaaa000000000a0a080a00000000aaaaaaaa000000000f0f0f0f00000000afafafaf000000080a0a080a80a8a8aaaaaaaaaa0e4f4fdf0a0e0e4fefffffffaeefefff00080000080a0008efffffffafefefff4fdfdfff0f4f4fdfffffffffefffffff,
   0xa88a000080a8000080a800000088aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000a8aa0000a8aa000080a88aaaaaaaafafafafaaaaaaaaafafafaf0000aaaa0000a8aa0008a8aa000080a8ffffffffffffffffffffffffffffffff0000aaaa0000aaaa0000aaaa0000a8aaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaa8aeaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000088000000000a0a0a0a00000000aaaaaaaa00000000000000080000000000000088000000000f0f0f8f00000000afafafaf0000000000000000000080a8000000804f9fdfff0e4f4fdfffffffffefffffff00000000000000000000a8aa000080a88fefffff4fdfdfffefffffffffffffff000000000a0a0a0a00000000aaaaaaaa000000000a0a0a0a00000000aaaaaaaa000000000a0a080a00000000aaaaaaaa000000000f0f0f0f00000000afafafaf000000080a0a080a80a8a8aaaaaaaaaa0e4f4fdf0a0e0e4fefffffffaeefefff00080000080a0008efffffffafefefff4fdfdfff0f4f4fdfffffffffefffffff)

private lemma ell12_cert :
    let L4 := maskOfList ell12_vs4
    let L3 := L4 ||| maskOfList ell12_vs3
    let L2 := L3 ||| maskOfList ell12_vs2
    let L1 := L2 ||| maskOfList ell12_vs1
    (stepMeta4Iter 12 57 (L1, L2, L3, L4)).2.2.2 = (1 <<< (1 <<< 12)) - 1 := by
  have h0 :
      (maskOfList ell12_vs4 ||| maskOfList ell12_vs3 ||| maskOfList ell12_vs2 ||| maskOfList ell12_vs1,
       maskOfList ell12_vs4 ||| maskOfList ell12_vs3 ||| maskOfList ell12_vs2,
       maskOfList ell12_vs4 ||| maskOfList ell12_vs3,
       maskOfList ell12_vs4) = ell12_st0 := by decide
  have h1 : stepMeta4Iter 12 15 ell12_st0 = ell12_st15 := by decide
  have h2 : stepMeta4Iter 12 15 ell12_st15 = ell12_st30 := by decide
  have h3 : stepMeta4Iter 12 15 ell12_st30 = ell12_st45 := by decide
  have h4 : (stepMeta4Iter 12 12 ell12_st45).2.2.2 = (1 <<< (1 <<< 12)) - 1 := by decide
  dsimp only
  rw [h0, show (57 : ℕ) = 15 + (15 + (15 + 12)) from rfl,
    stepMeta4Iter_add, h1, stepMeta4Iter_add, h2, stepMeta4Iter_add, h3, h4]

end Certificates

section Construction

private lemma h6m_eq (m : ℕ) : 2 * (3 * m) = 6 * m := by omega
private lemma h6m_step (m : ℕ) : 6 + 6 * m = 6 * (m + 1) := by omega

private def S2_6 (m : ℕ) : Set (Fin (6 * m) → Bool) :=
  castVec (h6m_eq m) '' S2 (3 * m)

private lemma S1_subset_S2_6 (m : ℕ) : S1 (6 * m) ⊆ S2_6 m := by
  intro x hx
  rw [S1, Set.mem_singleton_iff] at hx
  refine ⟨zeroVec (2 * (3 * m)), Or.inl (Set.mem_singleton _), ?_⟩
  subst hx
  funext i
  rfl

private lemma ncard_S2_6_le (m : ℕ) : (S2_6 m).ncard ≤ 3 * m + 1 := by
  rw [S2_6, ncard_cast]
  exact ncard_S2_le (3 * m)

private lemma percolates_S2_6 (m : ℕ) : Percolates (hypercube (6 * m)) 2 (S2_6 m) :=
  percolates_cast (h6m_eq m) (percolates_S2 (3 * m))

/-- Nested 3-percolating sets S3^{6m} containing S2^{6m} of size at most 6m^2 + 3m + 1. -/
private lemma exists_S3_6 (m : ℕ) :
    ∃ S3 : Set (Fin (6 * m) → Bool),
      S2_6 m ⊆ S3 ∧ S3.ncard ≤ 6 * m ^ 2 + 3 * m + 1 ∧ Percolates (hypercube (6 * m)) 3 S3 := by
  induction m with
  | zero =>
    refine ⟨Set.univ, Set.subset_univ _, ?_, fun v => ⟨0, trivial⟩⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  | succ m ih =>
    rcases ih with ⟨S3m, h23m, hcard3m, hp3m⟩
    let A0 : Set (Fin (6 + 6 * m) → Bool) :=
      seedSet3 6 (6 * m) ell6_vs1 ell6_vs2 ell6_vs3 (S1 (6 * m)) (S2_6 m) S3m
    refine ⟨castVec (h6m_step m) '' A0, ?_, ?_, ?_⟩
    · intro x hx
      rcases hx with ⟨v, hv, rfl⟩
      refine ⟨castVec (h6m_step m).symm (castVec (h6m_eq (m + 1)) v), ?_, ?_⟩
      · let y : Fin (6 + 6 * m) → Bool := castVec (h6m_step m).symm (castVec (h6m_eq (m + 1)) v)
        change y ∈ A0
        rcases hv with h0 | ⟨i, rfl⟩
        · rw [Set.mem_singleton_iff] at h0
          subst h0
          have hfst : fstVec 6 (6 * m) y = zeroVec 6 := by funext a; rfl
          have hsnd : sndVec 6 (6 * m) y = zeroVec (6 * m) := by funext b; rfl
          refine Or.inl (Or.inr ⟨?_, ?_⟩)
          · rw [hfst]
            change vecToNat (fun _ : Fin 6 => false) ∈ ell6_vs2
            rw [vecToNat_zero]
            decide
          · rw [hsnd]
            exact S1_subset_S2_6 m (Set.mem_singleton _)
        · by_cases hi : i.1 < 3
          · have hsnd : sndVec 6 (6 * m) y = zeroVec (6 * m) := by
              funext b
              simp only [y, sndVec, castVec, pairVec, zeroVec, decide_eq_false_iff_not]
              simp only [Fin.val_cast, Fin.val_natAdd]
              omega
            have h0_S1 : sndVec 6 (6 * m) y ∈ S1 (6 * m) := by
              rw [hsnd]; exact Set.mem_singleton _
            have h0_S2 : sndVec 6 (6 * m) y ∈ S2_6 m := S1_subset_S2_6 m h0_S1
            have h0_S3 : sndVec 6 (6 * m) y ∈ S3m := h23m h0_S2
            have hi_cases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
            rcases hi_cases with h0 | h1 | h2
            · refine Or.inr ⟨?_, h0_S3⟩
              have hval : vecToNat (fstVec 6 (6 * m) y) = 3 := by
                have hfv : fstVec 6 (6 * m) y = fun a : Fin 6 => decide (a.1 = 0 ∨ a.1 = 1) := by
                  funext a
                  simp only [y, fstVec, castVec, pairVec, Fin.val_cast, Fin.val_castAdd, h0]
                rw [hfv]
                decide
              rw [hval]; decide
            · refine Or.inl (Or.inl ⟨?_, h0_S1⟩)
              have hval : vecToNat (fstVec 6 (6 * m) y) = 12 := by
                have hfv : fstVec 6 (6 * m) y = fun a : Fin 6 => decide (a.1 = 2 ∨ a.1 = 3) := by
                  funext a
                  simp only [y, fstVec, castVec, pairVec, Fin.val_cast, Fin.val_castAdd, h1]
                rw [hfv]
                decide
              rw [hval]; decide
            · refine Or.inl (Or.inr ⟨?_, h0_S2⟩)
              have hval : vecToNat (fstVec 6 (6 * m) y) = 48 := by
                have hfv : fstVec 6 (6 * m) y = fun a : Fin 6 => decide (a.1 = 4 ∨ a.1 = 5) := by
                  funext a
                  simp only [y, fstVec, castVec, pairVec, Fin.val_cast, Fin.val_castAdd, h2]
                rw [hfv]
                decide
              rw [hval]; decide
          · refine Or.inl (Or.inr ⟨?_, ?_⟩)
            · have hfst : fstVec 6 (6 * m) y = zeroVec 6 := by
                funext a
                simp only [y, fstVec, castVec, pairVec, zeroVec, decide_eq_false_iff_not,
                  Fin.val_cast, Fin.val_castAdd]
                omega
              rw [hfst]
              change vecToNat (fun _ : Fin 6 => false) ∈ ell6_vs2
              rw [vecToNat_zero]
              decide
            · refine ⟨pairVec (3 * m) ⟨i.1 - 3, by omega⟩, Or.inr ⟨⟨i.1 - 3, by omega⟩, rfl⟩, ?_⟩
              funext b
              simp only [y, sndVec, castVec, pairVec, Fin.val_cast, Fin.val_natAdd]
              rw [decide_eq_decide]
              omega
      · rw [castVec_symm]
    · rw [ncard_cast]
      have hle := ncard_seedSet3_le 6 (6 * m) ell6_vs1 ell6_vs2 ell6_vs3 (S1 (6 * m)) (S2_6 m) S3m
      have hc1 := ncard_S1 (6 * m)
      have hc2 := ncard_S2_6_le m
      have hl1 : ell6_vs1.length = 5 := rfl
      have hl2 : ell6_vs2.length = 4 := rfl
      have hl3 : ell6_vs3.length = 1 := rfl
      rw [hl1, hl2, hl3, hc1] at hle
      nlinarith
    · exact percolates_cast (h6m_step m)
        (percolates_seedSet3 (S1_subset_S2_6 m) (percolates_S1 (6 * m))
          (percolates_S2_6 m) hp3m ell6_cert)

private def f4 (d : ℕ) : ℕ :=
  (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

private lemma f4_6m_step (m : ℕ) :
    55 * 1 + 33 * (3 * m + 1) + 9 * (6 * m ^ 2 + 3 * m + 1) + f4 (6 * m) ≤
      f4 (6 * (m + 2)) := by
  unfold f4
  have hdvd1 : 24 ∣ 6 * m * ((6 * m) ^ 2 + 3 * (6 * m) + 14) := by
    have hpar : 2 ∣ m * (18 * m ^ 2 + 9 * m + 7) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (18 * (k + k) ^ 2 + 9 * (k + k) + 7), by ring⟩
      · exact ⟨(2 * k + 1) * (36 * k ^ 2 + 45 * k + 17), by ring⟩
    rcases hpar with ⟨q, hq⟩
    exact ⟨q, by nlinarith⟩
  have hdvd2 : 24 ∣ 6 * (m + 2) * ((6 * (m + 2)) ^ 2 + 3 * (6 * (m + 2)) + 14) := by
    have hpar : 2 ∣ (m + 2) * (18 * (m + 2) ^ 2 + 9 * (m + 2) + 7) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (18 * (k + k + 2) ^ 2 + 9 * (k + k + 2) + 7), by ring⟩
      · exact ⟨(2 * k + 3) * (36 * k ^ 2 + 117 * k + 98), by ring⟩
    rcases hpar with ⟨q, hq⟩
    exact ⟨q, by nlinarith⟩
  rcases hdvd1 with ⟨q1, hq1⟩
  rcases hdvd2 with ⟨q2, hq2⟩
  have hq : q2 = q1 + (54 * m ^ 2 + 126 * m + 97) := by nlinarith
  have hd1 : (6 * m * ((6 * m) ^ 2 + 3 * (6 * m) + 14) + 23) / 24 = q1 := by
    rw [hq1]; omega
  have hd2 : (6 * (m + 2) * ((6 * (m + 2)) ^ 2 + 3 * (6 * (m + 2)) + 14) + 23) / 24 = q2 := by
    rw [hq2]; omega
  rw [hd1, hd2, hq]
  nlinarith

private lemma exists_S4_6 (m : ℕ) :
    ∃ S4 : Set (Fin (6 * m) → Bool),
      S4.ncard ≤ f4 (6 * m) ∧ Percolates (hypercube (6 * m)) 4 S4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      refine ⟨Set.univ, ?_, fun v => ⟨0, trivial⟩⟩
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      decide
    | 1 =>
      have h60 : 6 + 0 = 6 * 1 := rfl
      let A0 : Set (Fin (6 + 0) → Bool) :=
        seedSet4 6 0 [] [] [] s46_vs Set.univ Set.univ Set.univ Set.univ
      refine ⟨castVec h60 '' A0, ?_, ?_⟩
      · rw [ncard_cast]
        have hle : A0.ncard ≤
            ([] : List ℕ).length * (Set.univ : Set (Fin 0 → Bool)).ncard +
            ([] : List ℕ).length * (Set.univ : Set (Fin 0 → Bool)).ncard +
            ([] : List ℕ).length * (Set.univ : Set (Fin 0 → Bool)).ncard +
            s46_vs.length * (Set.univ : Set (Fin 0 → Bool)).ncard :=
          ncard_seedSet4_le 6 0 [] [] [] s46_vs Set.univ Set.univ Set.univ Set.univ
        have hu : (Set.univ : Set (Fin 0 → Bool)).ncard = 1 := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp
        have hlen : s46_vs.length = 18 := rfl
        have hnil : ([] : List ℕ).length = 0 := rfl
        rw [hnil, hlen, hu] at hle
        have hf : f4 (6 * 1) = 18 := by decide
        omega
      · exact percolates_cast h60
          (percolates_seedSet4 Set.Subset.rfl Set.Subset.rfl
            (fun v => ⟨0, trivial⟩) (fun v => ⟨0, trivial⟩)
            (fun v => ⟨0, trivial⟩) (fun v => ⟨0, trivial⟩) s46_cert)
    | m' + 2 =>
      rcases ih m' (by omega) with ⟨S4m, hcard4m, hp4m⟩
      rcases exists_S3_6 m' with ⟨S3m, h23m, hcard3m, hp3m⟩
      have hdim : 12 + 6 * m' = 6 * (m' + 2) := by omega
      let A0 : Set (Fin (12 + 6 * m') → Bool) :=
        seedSet4 12 (6 * m') ell12_vs1 ell12_vs2 ell12_vs3 ell12_vs4
          (S1 (6 * m')) (S2_6 m') S3m S4m
      refine ⟨castVec hdim '' A0, ?_, ?_⟩
      · rw [ncard_cast]
        have hle := ncard_seedSet4_le 12 (6 * m') ell12_vs1 ell12_vs2 ell12_vs3 ell12_vs4
          (S1 (6 * m')) (S2_6 m') S3m S4m
        have hc1 := ncard_S1 (6 * m')
        have hc2 := ncard_S2_6_le m'
        have hl1 : ell12_vs1.length = 55 := rfl
        have hl2 : ell12_vs2.length = 33 := rfl
        have hl3 : ell12_vs3.length = 9 := rfl
        have hl4 : ell12_vs4.length = 1 := rfl
        rw [hl1, hl2, hl3, hl4, hc1] at hle
        have hstep := f4_6m_step m'
        nlinarith
      · exact percolates_cast hdim
          (percolates_seedSet4 (S1_subset_S2_6 m') h23m
            (percolates_S1 (6 * m')) (percolates_S2_6 m') hp3m hp4m ell12_cert)

private lemma f4_6m_add4 (m : ℕ) :
    1 * 1 + 3 * (3 * m + 1) + 3 * (6 * m ^ 2 + 3 * m + 1) + f4 (6 * m) ≤
      f4 (4 + 6 * m) := by
  unfold f4
  have hdvd1 : 24 ∣ 6 * m * ((6 * m) ^ 2 + 3 * (6 * m) + 14) := by
    have hpar : 2 ∣ m * (18 * m ^ 2 + 9 * m + 7) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (18 * (k + k) ^ 2 + 9 * (k + k) + 7), by ring⟩
      · exact ⟨(2 * k + 1) * (36 * k ^ 2 + 45 * k + 17), by ring⟩
    rcases hpar with ⟨q, hq⟩
    exact ⟨q, by nlinarith⟩
  have hdvd2 : 24 ∣ (4 + 6 * m) * ((4 + 6 * m) ^ 2 + 3 * (4 + 6 * m) + 14) := by
    have hpar : 2 ∣ (3 * m + 2) * (6 * m ^ 2 + 11 * m + 7) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(3 * k + 1) * (6 * (k + k) ^ 2 + 11 * (k + k) + 7), by ring⟩
      · exact ⟨(6 * k + 5) * (12 * k ^ 2 + 23 * k + 12), by ring⟩
    rcases hpar with ⟨q, hq⟩
    exact ⟨q, by nlinarith⟩
  rcases hdvd1 with ⟨q1, hq1⟩
  rcases hdvd2 with ⟨q2, hq2⟩
  have hq : q2 = q1 + (18 * m ^ 2 + 18 * m + 7) := by nlinarith
  have hd1 : (6 * m * ((6 * m) ^ 2 + 3 * (6 * m) + 14) + 23) / 24 = q1 := by
    rw [hq1]; omega
  have hd2 : ((4 + 6 * m) * ((4 + 6 * m) ^ 2 + 3 * (4 + 6 * m) + 14) + 23) / 24 = q2 := by
    rw [hq2]; omega
  rw [hd1, hd2, hq]
  nlinarith

private lemma f4_6m_add8 (m : ℕ) :
    14 * 1 + 14 * (3 * m + 1) + 6 * (6 * m ^ 2 + 3 * m + 1) + f4 (6 * m) ≤
      f4 (8 + 6 * m) := by
  unfold f4
  have hdvd1 : 24 ∣ 6 * m * ((6 * m) ^ 2 + 3 * (6 * m) + 14) := by
    have hpar : 2 ∣ m * (18 * m ^ 2 + 9 * m + 7) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (18 * (k + k) ^ 2 + 9 * (k + k) + 7), by ring⟩
      · exact ⟨(2 * k + 1) * (36 * k ^ 2 + 45 * k + 17), by ring⟩
    rcases hpar with ⟨q, hq⟩
    exact ⟨q, by nlinarith⟩
  have hdvd2 : 24 ∣ (8 + 6 * m) * ((8 + 6 * m) ^ 2 + 3 * (8 + 6 * m) + 14) := by
    have hpar : 2 ∣ (3 * m + 4) * (6 * m ^ 2 + 19 * m + 17) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(3 * k + 2) * (6 * (k + k) ^ 2 + 19 * (k + k) + 17), by ring⟩
      · exact ⟨(6 * k + 7) * (12 * k ^ 2 + 31 * k + 21), by ring⟩
    rcases hpar with ⟨q, hq⟩
    exact ⟨q, by nlinarith⟩
  rcases hdvd1 with ⟨q1, hq1⟩
  rcases hdvd2 with ⟨q2, hq2⟩
  have hq : q2 = q1 + (36 * m ^ 2 + 60 * m + 34) := by nlinarith
  have hd1 : (6 * m * ((6 * m) ^ 2 + 3 * (6 * m) + 14) + 23) / 24 = q1 := by
    rw [hq1]; omega
  have hd2 : ((8 + 6 * m) * ((8 + 6 * m) ^ 2 + 3 * (8 + 6 * m) + 14) + 23) / 24 = q2 := by
    rw [hq2]; omega
  rw [hd1, hd2, hq]
  nlinarith

private lemma exists_S4_even (d : ℕ) (hd : 4 ≤ d) (heven : Even d) :
    ∃ S4 : Set (Fin d → Bool), S4.ncard ≤ f4 d ∧ Percolates (hypercube d) 4 S4 := by
  have hd2 : d % 2 = 0 := by
    rcases heven with ⟨k, rfl⟩
    omega
  have hmod : d % 6 = 0 ∨ d % 6 = 4 ∨ d % 6 = 2 := by omega
  rcases hmod with h0 | h4 | h2
  · have heq : d = 6 * (d / 6) := by omega
    rw [heq]
    exact exists_S4_6 (d / 6)
  · let m := d / 6
    have heq : 4 + 6 * m = d := by omega
    rcases exists_S4_6 m with ⟨S4m, hcard4m, hp4m⟩
    rcases exists_S3_6 m with ⟨S3m, h23m, hcard3m, hp3m⟩
    let A0 : Set (Fin (4 + 6 * m) → Bool) :=
      seedSet4 4 (6 * m) ell4_vs1 ell4_vs2 ell4_vs3 ell4_vs4
        (S1 (6 * m)) (S2_6 m) S3m S4m
    refine ⟨castVec heq '' A0, ?_, ?_⟩
    · rw [ncard_cast, ← heq]
      have hle := ncard_seedSet4_le 4 (6 * m) ell4_vs1 ell4_vs2 ell4_vs3 ell4_vs4
        (S1 (6 * m)) (S2_6 m) S3m S4m
      have hc1 := ncard_S1 (6 * m)
      have hc2 := ncard_S2_6_le m
      have hl1 : ell4_vs1.length = 1 := rfl
      have hl2 : ell4_vs2.length = 3 := rfl
      have hl3 : ell4_vs3.length = 3 := rfl
      have hl4 : ell4_vs4.length = 1 := rfl
      rw [hl1, hl2, hl3, hl4, hc1] at hle
      have hstep := f4_6m_add4 m
      nlinarith
    · exact percolates_cast heq
        (percolates_seedSet4 (S1_subset_S2_6 m) h23m
          (percolates_S1 (6 * m)) (percolates_S2_6 m) hp3m hp4m ell4_cert)
  · have hge8 : 8 ≤ d := by omega
    let m := (d - 8) / 6
    have heq : 8 + 6 * m = d := by omega
    rcases exists_S4_6 m with ⟨S4m, hcard4m, hp4m⟩
    rcases exists_S3_6 m with ⟨S3m, h23m, hcard3m, hp3m⟩
    let A0 : Set (Fin (8 + 6 * m) → Bool) :=
      seedSet4 8 (6 * m) ell8_vs1 ell8_vs2 ell8_vs3 ell8_vs4
        (S1 (6 * m)) (S2_6 m) S3m S4m
    refine ⟨castVec heq '' A0, ?_, ?_⟩
    · rw [ncard_cast, ← heq]
      have hle := ncard_seedSet4_le 8 (6 * m) ell8_vs1 ell8_vs2 ell8_vs3 ell8_vs4
        (S1 (6 * m)) (S2_6 m) S3m S4m
      have hc1 := ncard_S1 (6 * m)
      have hc2 := ncard_S2_6_le m
      have hl1 : ell8_vs1.length = 14 := rfl
      have hl2 : ell8_vs2.length = 14 := rfl
      have hl3 : ell8_vs3.length = 6 := rfl
      have hl4 : ell8_vs4.length = 1 := rfl
      rw [hl1, hl2, hl3, hl4, hc1] at hle
      have hstep := f4_6m_add8 m
      nlinarith
    · exact percolates_cast heq
        (percolates_seedSet4 (S1_subset_S2_6 m) h23m
          (percolates_S1 (6 * m)) (percolates_S2_6 m) hp3m hp4m ell8_cert)

end Construction

end OMA.Proof_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1_H2

theorem OMA.solution :
    OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1.H2 := by
  intro d hd heven
  rcases OMA.Proof_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1_H2.exists_S4_even
      d hd heven with ⟨S4, hcard, hperc⟩
  exact OMA.Proof_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1_H2.m_le_of_percolates
    _ 4 hcard hperc

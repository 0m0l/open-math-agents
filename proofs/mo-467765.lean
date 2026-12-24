import OMAStatements.S_mo_467765

-- Credit: @sunidhiashtekar. Question by Cla, formalization by @jeremyfo.
namespace HausdorffBasisExample

open Set OMA.S_mo_467765

private abbrev I := Set ℕ
private abbrev Edge := I × I
private def endpoint (e : Edge) (b : Bool) : I := if b then e.2 else e.1

private inductive X where
  | vertex (i : I)
  | bridge (e : Edge) (k : ℕ)
  | dot (e : Edge) (k : ℕ) (b : Bool) (t : ℕ)

open X

private def ball (x : X) (n : ℕ) : Set X := {y | match x, y with
  | vertex i, vertex j => i = j
  | vertex i, dot e k b _ => endpoint e b = i ∧ n ≤ k
  | bridge e k, bridge f l => e = f ∧ k = l
  | bridge e k, dot f l _ t => e = f ∧ k = l ∧ n ≤ t
  | dot e k b t, dot f l c s => e = f ∧ k = l ∧ b = c ∧ t = s
  | _, _ => False}

private theorem center (x : X) (n : ℕ) : x ∈ ball x n := by
  cases x <;> simp [ball]

private theorem nested (x : X) {m n : ℕ} (h : m ≤ n) : ball x n ⊆ ball x m := by
  intro y hy
  cases x <;> cases y <;> simp_all [ball] <;> omega

private instance : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ n, ball x n ⊆ U
  isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨m, hm⟩ := hU x hx.1
    obtain ⟨n, hn⟩ := hV x hx.2
    exact ⟨max m n, subset_inter ((nested x (le_max_left m n)).trans hm)
      ((nested x (le_max_right m n)).trans hn)⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hx⟩ := hx
    obtain ⟨n, hn⟩ := hS U hU x hx
    exact ⟨n, hn.trans (subset_sUnion_of_mem hU)⟩

private theorem ballOpen (x : X) (n : ℕ) : IsOpen (ball x n) := by
  intro y hy
  refine ⟨n, ?_⟩
  intro z hz
  cases x <;> cases y <;> cases z <;> simp_all [ball]

private def cutoff : X → ℕ
  | vertex _ => 0
  | bridge _ k => k+1
  | dot _ k _ t => max k t + 1

set_option maxHeartbeats 1200000 in
private instance : T2Space X where
  t2 := by
    intro x y h
    refine ⟨ball x (cutoff y), ball y (cutoff x), ballOpen _ _, ballOpen _ _,
      center .., center .., Set.disjoint_left.mpr ?_⟩
    intro z hx hy
    cases x <;> cases y <;> cases z <;> simp [ball, cutoff] at hx hy <;> grind

private def layer (k t : ℕ) : Set (Set X) := {U |
  (∃ i, U = ball (vertex i) t) ∨
  (∃ e, U = ball (bridge e k) t) ∨
  (∃ e b, U = ball (dot e k b t) 0)}

private noncomputable def hits (t : ℕ) (x : X) : Finset (Set X) := by
  classical
  exact match x with
  | vertex i => {ball (vertex i) t}
  | bridge e l => {ball (vertex e.1) t, ball (vertex e.2) t, ball (bridge e l) t}
  | dot e l b s => {ball (vertex (endpoint e b)) t, ball (bridge e l) t, ball (dot e l b s) 0}

set_option maxHeartbeats 1800000 in
private theorem finiteLayer (k t : ℕ) : IsLocallyFiniteFamily (layer k t) := by
  classical
  intro x
  refine ⟨ball x (max k t + 1), ballOpen _ _, center .., (hits t x).finite_toSet.subset ?_⟩
  rintro U ⟨hU, z, hz, hx⟩
  rcases hU with ⟨i, rfl⟩ | ⟨e, rfl⟩ | ⟨e, b, rfl⟩
  all_goals cases x <;> cases z <;> simp [ball] at hz hx <;> simp only [hits, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] <;> grind [endpoint]

private theorem locallyFiniteBasis : HasSigmaLocallyFiniteBasis X := by
  let L := fun n : ℕ => layer n.unpair.1 n.unpair.2
  refine ⟨L, fun n => finiteLayer _ _, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · intro U h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    rcases hn with ⟨i, rfl⟩ | ⟨e, rfl⟩ | ⟨e, b, rfl⟩ <;> exact ballOpen _ _
  · intro x U hx hU
    obtain ⟨n, hn⟩ := hU x hx
    cases x with
    | vertex i =>
      refine ⟨_, Set.mem_iUnion.mpr ⟨Nat.pair 0 n, ?_⟩, center .., hn⟩
      simp only [L, Nat.unpair_pair]
      exact Or.inl ⟨i, rfl⟩
    | bridge e k =>
      refine ⟨_, Set.mem_iUnion.mpr ⟨Nat.pair k n, ?_⟩, center .., hn⟩
      simp only [L, Nat.unpair_pair]
      exact Or.inr (Or.inl ⟨e, rfl⟩)
    | dot e k b t =>
      have sub : ball (dot e k b t) 0 ⊆ U := by
        intro y hy
        apply hn
        cases y <;> simp_all [ball]
      refine ⟨ball (dot e k b t) 0, Set.mem_iUnion.mpr ⟨Nat.pair k t, ?_⟩, center .., sub⟩
      simp only [L, Nat.unpair_pair]
      exact Or.inr (Or.inr ⟨e,b,rfl⟩)

private theorem noDiscreteBasis : ¬ HasSigmaDiscreteBasis X := by
  rintro ⟨L, hd, hb⟩
  have pick (i : I) : ∃ n U, U ∈ L n ∧ vertex i ∈ U ∧ U ⊆ ball (vertex i) 0 := by
    obtain ⟨U,hU,hi,hs⟩ := hb.exists_subset_of_mem_open (center (vertex i) 0) (ballOpen _ _)
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hU
    exact ⟨n,U,hn,hi,hs⟩
  choose color U member atVertex within using pick
  have notinj := Function.cantor_injective color
  unfold Function.Injective at notinj
  push Not at notinj
  obtain ⟨i,j,same,different⟩ := notinj
  have depth (v : I) : ∃ n, ball (vertex v) n ⊆ U v :=
    hb.isOpen (Set.mem_iUnion.mpr ⟨_, member v⟩) _ (atVertex v)
  obtain ⟨m,hm⟩ := depth i
  obtain ⟨n,hn⟩ := depth j
  let k := max m n
  let e : Edge := (i,j)
  obtain ⟨V,ho,hx,unique⟩ := hd (color i) (bridge e k)
  obtain ⟨t,ht⟩ := ho _ hx
  have inV (b) : dot e k b t ∈ V := ht (by simp [ball])
  have hi : dot e k false t ∈ U i := hm (by simp [ball, endpoint, e, k])
  have hj : dot e k true t ∈ U j := hn (by simp [ball, endpoint, e, k])
  have eq := unique (x := U i) (y := U j) ⟨member i, _, hi, inV false⟩
    ⟨same ▸ member j, _, hj, inV true⟩
  have bad := within j (eq ▸ atVertex i)
  exact different (by simpa [ball, eq_comm] using bad)

end HausdorffBasisExample

theorem OMA.solution : type_of% @OMA.S_mo_467765.main :=
  ⟨_, _, inferInstanceAs (T2Space HausdorffBasisExample.X),
    HausdorffBasisExample.locallyFiniteBasis, HausdorffBasisExample.noDiscreteBasis⟩

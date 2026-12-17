import OMAStatements.S_mo_334400

namespace OMA.S_mo_334400

universe u v

variable {A : Type u} {O : Type v} [LinearOrder O]
  {S : (ℕ → A) → Set O}

private theorem extendPoint [Nontrivial A]
    (unbounded : ∀ (z : ℕ → A) (b : O), ∃ γ ∈ S z, b < γ)
    (cofinal : ∀ (z : ℕ → A) (γ : O), γ ∈ S z →
      ∃ f : ℕ → O, IsSequenceSup f γ ∧ ∀ n, f n < γ)
    (p : Space S) (y : ℕ → A) (n : ℕ) (b : O) :
    ∃ q : Space S, q.label = y ∧ (∀ k < n, q.seq k = p.seq k) ∧ b < q.bound := by
  classical
  choose z hz using fun k => exists_ne (y k)
  obtain ⟨γ, hγ, hlarge⟩ := unbounded z (max p.bound b)
  obtain ⟨g, hg, _⟩ := cofinal z γ hγ
  let f : ℕ → O := fun k => if k < n then p.seq k else g (k - n)
  have hf : IsSequenceSup f γ := by
    constructor
    · intro k
      by_cases hk : k < n
      · simpa [f, hk] using (p.isSup.1 k).trans
          ((le_max_left p.bound b).trans hlarge.le)
      · simpa [f, hk] using hg.1 (k - n)
    · intro a ha
      obtain ⟨k, hk⟩ := hg.2 a ha
      refine ⟨n + k, ?_⟩
      have hlt : ¬ n + k < n := by omega
      have heq : n + k - n = k := by omega
      simpa [f, hlt, heq] using hk
  refine ⟨⟨y, f, γ, hf, z, hγ, hz⟩, rfl, ?_, (le_max_right p.bound b).trans_lt hlarge⟩
  intro k hk
  simp [f, hk]

private theorem proposed_open (t : PairIndex A) : CylinderOpen (proposed (S := S) t) := by
  classical
  rcases t with ⟨⟨i, j, k⟩, hij⟩
  intro p hp
  change (p i).label ≠ (p j).label ∧
    max ((p i).seq k) ((p j).seq k) < min (p i).bound (p j).bound at hp
  have hdiff : ∃ d, (p i).label d ≠ (p j).label d := by
    by_contra! h
    exact hp.1 (funext h)
  obtain ⟨d, hd⟩ := hdiff
  let b := max ((p i).seq k) ((p j).seq k)
  obtain ⟨r, hr⟩ := (p i).isSup.2 b (hp.2.trans_le (min_le_left _ _))
  obtain ⟨s, hs⟩ := (p j).isSup.2 b (hp.2.trans_le (min_le_right _ _))
  let n := k + d + r + s + 1
  have hi : i ∈ ({i, j} : Finset A) := by simp
  have hj : j ∈ ({i, j} : Finset A) := by simp
  refine ⟨{i, j}, n, ?_⟩
  intro q hq
  change (q i).label ≠ (q j).label ∧
    max ((q i).seq k) ((q j).seq k) < min (q i).bound (q j).bound
  have hki := (hq i hi k (by dsimp [n]; omega)).2
  have hkj := (hq j hj k (by dsimp [n]; omega)).2
  have hri := (hq i hi r (by dsimp [n]; omega)).2
  have hsj := (hq j hj s (by dsimp [n]; omega)).2
  constructor
  · intro heq
    apply hd
    rw [← (hq i hi d (by dsimp [n]; omega)).1,
      ← (hq j hj d (by dsimp [n]; omega)).1, heq]
  · rw [hki, hkj]
    apply lt_min
    · exact (show b < (q i).seq r from hri ▸ hr).trans_le ((q i).isSup.1 r)
    · exact (show b < (q j).seq s from hsj ▸ hs).trans_le ((q j).isSup.1 s)

private theorem proposed_dense [Nontrivial A]
    (unbounded : ∀ (z : ℕ → A) (b : O), ∃ γ ∈ S z, b < γ)
    (cofinal : ∀ (z : ℕ → A) (γ : O), γ ∈ S z →
      ∃ f : ℕ → O, IsSequenceSup f γ ∧ ∀ n, f n < γ)
    (t : PairIndex A) : CylinderDense (proposed (S := S) t) := by
  classical
  rcases t with ⟨⟨i, j, k⟩, hij⟩
  intro p rows n
  let N := max n (k + 1)
  let b := max ((p i).seq k) ((p j).seq k)
  let y (a : A) (r : ℕ) := if r = N then a else (p a).label r
  choose q hq hseq hb using fun a => extendPoint unbounded cofinal (p a) (y a) N b
  have agree {r : ℕ} (hr : r < N) (a : A) :
      (q a).label r = (p a).label r ∧ (q a).seq r = (p a).seq r := by
    exact ⟨by rw [hq a]; simp [y, hr.ne], hseq a r hr⟩
  refine ⟨q, ?_, fun a _ r hr => agree (hr.trans_le (le_max_left _ _)) a⟩
  change (q i).label ≠ (q j).label ∧
    max ((q i).seq k) ((q j).seq k) < min (q i).bound (q j).bound
  have hk : k < N := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  constructor
  · intro heq
    have he := congrFun heq N
    rw [hq i, hq j] at he
    exact hij (by simpa [y] using he)
  · rw [(agree hk i).2, (agree hk j).2]
    exact lt_min (hb i) (hb j)

private theorem equal_bounds {p : A → Space S} (hp : ∀ t : PairIndex A, p ∈ proposed t)
    (i j : A) : (p i).bound = (p j).bound := by
  have compare (a b : A) (hab : a ≠ b) : (p a).bound ≤ (p b).bound := by
    by_contra! h
    obtain ⟨k, hk⟩ := (p a).isSup.2 _ h
    have htest := (hp ⟨(a, b, k), hab⟩).2
    exact (hk.trans_le (le_max_left ((p a).seq k) ((p b).seq k))).not_ge
      (htest.le.trans (min_le_right _ _))
  by_cases hij : i = j
  · rw [hij]
  · exact le_antisymm (compare i j hij) (compare j i (fun he => hij he.symm))

private theorem common_label [Nontrivial A]
    (disjoint : ∀ z w : ℕ → A, ∀ γ ∈ S z, γ ∈ S w → z = w)
    {p : A → Space S} (hp : ∀ t : PairIndex A, p ∈ proposed t) :
    ∃ z : ℕ → A, ∀ i k, z k ≠ (p i).label k := by
  let i₀ : A := Classical.arbitrary A
  obtain ⟨z, hz, _⟩ := (p i₀).admissible
  refine ⟨z, fun i => ?_⟩
  obtain ⟨w, hw, hneq⟩ := (p i).admissible
  rw [equal_bounds hp i i₀] at hw
  rwa [disjoint w z _ hw hz] at hneq

private theorem original_intersection [Countable A] [Nontrivial A] [Nonempty O]
    (disjoint : ∀ z w : ℕ → A, ∀ γ ∈ S z, γ ∈ S w → z = w)
    (unbounded : ∀ (z : ℕ → A) (b : O), ∃ γ ∈ S z, b < γ)
    (cofinal : ∀ (z : ℕ → A) (γ : O), γ ∈ S z →
      ∃ f : ℕ → O, IsSequenceSup f γ ∧ ∀ n, f n < γ) :
    (∃ p : A → Space S, ∀ t : PairIndex A, p ∈ proposed t) ↔
      ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨i, j, hij⟩ := exists_pair_ne A
    have hlabels := (hp ⟨(i, j, 0), hij⟩).1
    have hdiff : ∃ k, (p i).label k ≠ (p j).label k := by
      by_contra! h
      exact hlabels (funext h)
    obtain ⟨k, hk⟩ := hdiff
    obtain ⟨z, hz⟩ := common_label disjoint hp
    exact ⟨z k, (p i).label k, (p j).label k, hz i k, hz j k, hk⟩
  · rintro ⟨a, b, c, hab, hac, hbc⟩
    obtain ⟨encode, encode_injective⟩ := exists_injective_nat A
    let y (i : A) (k : ℕ) := if k = encode i then b else c
    let z : ℕ → A := fun _ => a
    obtain ⟨γ, hγ, _⟩ := unbounded z (Classical.arbitrary O)
    obtain ⟨f, hf, hstrict⟩ := cofinal z γ hγ
    let p (i : A) : Space S := ⟨y i, f, γ, hf, z, hγ, fun k => by
      by_cases h : k = encode i
      · simpa [y, z, h] using hab
      · simpa [y, z, h] using hac⟩
    refine ⟨p, ?_⟩
    rintro ⟨⟨i, j, k⟩, hij⟩
    change y i ≠ y j ∧ max (f k) (f k) < min γ γ
    constructor
    · intro h
      have hencode : encode i ≠ encode j := fun he => hij (encode_injective he)
      exact hbc (by simpa [y, hencode] using congrFun h (encode i))
    · simpa using hstrict k

/-- One column contains each letter of a finite alphabet. -/
private def cover : Set (A → Space S) :=
  {p | ∃ k : ℕ, ∀ a : A, ∃ i : A, (p i).label k = a}

/-- For an infinite alphabet each letter can be requested in the first column. -/
private def hit (a : A) : Set (A → Space S) :=
  {p | ∃ i : A, (p i).label 0 = a}

private theorem cover_open [Finite A] : CylinderOpen (cover (S := S)) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rintro p ⟨k, hk⟩
  refine ⟨Finset.univ, k + 1, fun q hq => ⟨k, fun a => ?_⟩⟩
  obtain ⟨i, hi⟩ := hk a
  exact ⟨i, ((hq i (Finset.mem_univ _) k (Nat.lt_succ_self k)).1).trans hi⟩

private theorem cover_dense [Nontrivial A]
    (unbounded : ∀ (z : ℕ → A) (b : O), ∃ γ ∈ S z, b < γ)
    (cofinal : ∀ (z : ℕ → A) (γ : O), γ ∈ S z →
      ∃ f : ℕ → O, IsSequenceSup f γ ∧ ∀ n, f n < γ) :
    CylinderDense (cover (S := S)) := by
  classical
  intro p rows n
  let y (i : A) (k : ℕ) := if k = n then i else (p i).label k
  choose q hq hseq _ using fun i =>
    extendPoint unbounded cofinal (p i) (y i) n (p i).bound
  refine ⟨q, ⟨n, fun i => ⟨i, ?_⟩⟩, ?_⟩
  · simp [hq, y]
  · intro i _ k hk
    exact ⟨by rw [hq i]; simp [y, hk.ne], hseq i k hk⟩

private theorem hit_open (a : A) : CylinderOpen (hit (S := S) a) := by
  classical
  rintro p ⟨i, hi⟩
  exact ⟨{i}, 1, fun q hq => ⟨i, ((hq i (by simp) 0 (by decide)).1).trans hi⟩⟩

private theorem hit_dense [Nontrivial A] [Infinite A]
    (unbounded : ∀ (z : ℕ → A) (b : O), ∃ γ ∈ S z, b < γ)
    (cofinal : ∀ (z : ℕ → A) (γ : O), γ ∈ S z →
      ∃ f : ℕ → O, IsSequenceSup f γ ∧ ∀ n, f n < γ)
    (a : A) : CylinderDense (hit (S := S) a) := by
  classical
  intro p rows n
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset rows
  obtain ⟨r, hr, _, _⟩ :=
    extendPoint unbounded cofinal (p i) (fun _ => a) 0 (p i).bound
  let q := Function.update p i r
  refine ⟨q, ⟨i, by simp [q, hr]⟩, ?_⟩
  intro j hj k _
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  simp [q, Function.update_of_ne hji]

end OMA.S_mo_334400

open OMA.S_mo_334400

theorem OMA.solution : type_of% @OMA.S_mo_334400.main := by
  classical
  intro A O order countable nontrivial nonempty S disjoint unbounded cofinal
  have hpair : ∀ t : PairIndex A, CylinderOpen (proposed (S := S) t) ∧
      CylinderDense (proposed (S := S) t) :=
    fun t => ⟨proposed_open t, proposed_dense unbounded cofinal t⟩
  refine ⟨hpair, original_intersection disjoint unbounded cofinal, ?_⟩
  by_cases hfin : Finite A
  · let _ : Finite A := hfin
    let U : PairIndex A ⊕ Unit → Set (A → Space S) := Sum.elim proposed (fun _ => cover)
    refine ⟨_, U, inferInstance, ?_, ?_⟩
    · rintro (t | _)
      · exact hpair t
      · exact ⟨cover_open, cover_dense unbounded cofinal⟩
    · rintro ⟨p, hp⟩
      obtain ⟨z, hz⟩ := common_label disjoint (fun t => hp (Sum.inl t))
      have hcover : p ∈ cover := hp (Sum.inr ())
      obtain ⟨k, hk⟩ := hcover
      obtain ⟨i, hi⟩ := hk (z k)
      exact hz i k hi.symm
  · let _ : Infinite A := not_finite_iff_infinite.mp hfin
    let U : PairIndex A ⊕ A → Set (A → Space S) := Sum.elim proposed hit
    refine ⟨_, U, inferInstance, ?_, ?_⟩
    · rintro (t | a)
      · exact hpair t
      · exact ⟨hit_open a, hit_dense unbounded cofinal a⟩
    · rintro ⟨p, hp⟩
      obtain ⟨z, hz⟩ := common_label disjoint (fun t => hp (Sum.inl t))
      have hhit : p ∈ hit (z 0) := hp (Sum.inr (z 0))
      obtain ⟨i, hi⟩ := hhit
      exact hz i 0 hi.symm

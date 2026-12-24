import OMAStatements.S_opg_seymours_self_minor_conjecture

-- Credit: @ordinarybob

/-!
Finite intervals along an induced ray give a proper self-minor when each vertex's
non-pendant exterior neighbours reappear in sufficiently late intervals. Pendant
vertices move injectively to later attachment sites with enough leaves. The interval connectivity and disjointness arguments
adapt the project's accepted reduction R2.H2.R1.
-/

namespace SeymourRayCover

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

theorem connected_interval {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (a b : ℕ) (lt : a < b) :
    (G.induce (r '' Set.Ico a b)).Connected := by
  let S := r '' Set.Ico a b
  let vertex (j : ℕ) (lo : a ≤ j) (hi : j < b) : S := ⟨r j,⟨j,⟨lo,hi⟩,rfl⟩⟩
  have reach (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      (G.induce S).Reachable (vertex a le_rfl lt) (vertex j lo hi) := by
    induction j, lo using Nat.le_induction with
    | base => exact .rfl
    | succ j lower ih =>
      have hi' : j < b := by omega
      have edge : (G.induce S).Adj (vertex j lower hi') (vertex (j+1) (by omega) hi) := ray j
      exact (ih hi').trans edge.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨vertex a le_rfl lt, ?_⟩
  rintro ⟨_,j,⟨lo,hi⟩,rfl⟩
  exact reach j lo hi

theorem block_model_with_exterior_sets {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))
    (b : ℕ → ℕ) (grow : ∀ i, b i+1 ≤ b (i+1))
    (wide : ∃ p, b p+1 < b (p+1))
    (W : V → Set V)
    (conn : ∀ x, x ∉ Set.range r → (G.induce (W x)).Connected)
    (outside : ∀ x, x ∉ Set.range r → ∀ y ∈ W x, y ∉ Set.range r)
    (apart : ∀ x y, x ∉ Set.range r → y ∉ Set.range r → x≠y → Disjoint (W x) (W y))
    (exterior : ∀ x y, x ∉ Set.range r → y ∉ Set.range r → G.Adj x y →
      ∃ u ∈ W x, ∃ v ∈ W y, G.Adj u v)
    (rep : ∀ i x, x ∉ Set.range r → G.Adj (r i) x →
      ∃ j, b i ≤ j ∧ j ≤ b (i+1)-1 ∧ ∃ y ∈ W x, G.Adj (r j) y) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let S (i : ℕ) := r '' Set.Ico (b i) (b (i+1))
  let B (v : V) : Set V := if hv : v ∈ Set.range r then S hv.choose else W v
  have onRay (i : ℕ) : B (r i) = S i := by
    have h : r i ∈ Set.range r := ⟨i,rfl⟩
    simp only [B, dif_pos h, r.injective h.choose_spec]
  have offRay {v : V} (h : v ∉ Set.range r) : B v = W v := dif_neg h
  have mem {i j : ℕ} (lo : b i ≤ j) (hi : j < b (i+1)) : r j ∈ S i :=
    ⟨j,⟨lo,hi⟩,rfl⟩
  have inRange {v : V} {i : ℕ} (h : v ∈ S i) : v ∈ Set.range r := by
    obtain ⟨j,_,hj⟩ := h
    exact ⟨j,hj⟩
  have mono : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := grow i; omega)
  have dis {i j : ℕ} (ij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨u,⟨_,uu⟩,rfl⟩ ⟨v,⟨vv,_⟩,eq⟩
    have same := r.injective eq
    have bound := mono.monotone (show i+1 ≤ j by omega)
    omega
  have consecutive (i : ℕ) : ∃ x ∈ S i, ∃ y ∈ S (i+1), G.Adj x y := by
    let t := b (i+1)-1
    have hi := grow i
    have hj := grow (i+1)
    have next : t+1 = b (i+1) := by dsimp [t]; omega
    exact ⟨r t,mem (by omega) (by omega),r (b (i+1)),mem le_rfl (by omega),
      by simpa only [next] using ray t⟩
  have indices {i j : ℕ} (ij : i < j) (edge : G.Adj (r i) (r j)) : j = i+1 := by
    by_contra different
    exact induced i j (by omega) edge
  have ext (i : ℕ) {v : V} (off : v ∉ Set.range r) (edge : G.Adj (r i) v) :
      ∃ x ∈ S i, ∃ y ∈ W v, G.Adj x y := by
    obtain ⟨j,lo,hi,y,hy,adj⟩ := rep i v off edge
    have next := grow i
    exact ⟨r j, mem lo (by omega),y,hy,adj⟩
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro v
    by_cases hv : v ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay]
      exact connected_interval G r ray _ _ (mono (Nat.lt_succ_self i))
    · rw [offRay hv]
      exact conn v hv
  · intro v w ne
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · exact dis less
      · exact (ne (congrArg r equal)).elim
      · exact (dis greater).symm
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay,offRay hw]
      exact Set.disjoint_left.mpr (fun _ hy hy' => outside w hw _ hy' (inRange hy))
    · obtain ⟨j,rfl⟩ := hw
      rw [offRay hv,onRay]
      exact Set.disjoint_left.mpr (fun _ hy hy' => outside v hv _ hy (inRange hy'))
    · rw [offRay hv,offRay hw]
      exact apart v w hv hw ne
  · intro v w edge
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · rw [indices less edge]
        exact consecutive i
      · subst j
        exact (G.loopless.irrefl _ edge).elim
      · rw [indices greater edge.symm]
        obtain ⟨x,hx,y,hy,e⟩ := consecutive j
        exact ⟨y,hy,x,hx,e.symm⟩
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨x,hx,y,hy,e⟩ := ext i hw edge
      rw [onRay,offRay hw]
      exact ⟨x,hx,y,hy,e⟩
    · obtain ⟨j,rfl⟩ := hw
      obtain ⟨y,hy,x,hx,e⟩ := ext j hv edge.symm
      rw [offRay hv,onRay]
      exact ⟨x,hx,y,hy,e.symm⟩
    · rw [offRay hv,offRay hw]
      exact exterior v w hv hw edge
  · right; left
    obtain ⟨p,hp⟩ := wide
    refine ⟨r p,r (b p),?_,r (b p+1),?_,fun eq => by have := r.injective eq; omega⟩
    · rw [onRay]
      exact mem le_rfl (by omega)
    · rw [onRay]
      exact mem (by omega) hp

theorem block_model_with_leaf_map {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))
    (b : ℕ → ℕ) (grow : ∀ i, b i+1 ≤ b (i+1))
    (wide : ∃ p, b p+1 < b (p+1))
    (move : V ↪ V) (outside : ∀ x, x ∉ Set.range r → move x ∉ Set.range r)
    (exterior : ∀ x y, x ∉ Set.range r → y ∉ Set.range r → G.Adj x y → G.Adj (move x) (move y))
    (rep : ∀ i, (∀ x, x ∉ Set.range r → G.Adj (r i) x →
      ∃ j, b i ≤ j ∧ j ≤ b (i+1)-1 ∧ G.Adj (r j) (move x))) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply block_model_with_exterior_sets G r ray induced b grow wide (fun x => {move x})
    (fun _ _ => Connected.of_subsingleton)
  · intro x off y hy
    exact (Set.mem_singleton_iff.mp hy) ▸ outside x off
  · exact fun x y _ _ ne => Set.disjoint_singleton.mpr (fun h => ne (move.injective h))
  · exact fun x y ox oy edge => ⟨move x,rfl,move y,rfl,exterior x y ox oy edge⟩
  · intro i x off edge
    obtain ⟨j,lo,hi,adj⟩ := rep i x off edge
    exact ⟨j,lo,hi,move x,rfl,adj⟩

theorem block_model {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))
    (b : ℕ → ℕ) (grow : ∀ i, b i+1 ≤ b (i+1))
    (wide : ∃ p, b p+1 < b (p+1))
    (rep : ∀ i, (∀ x, x ∉ Set.range r → G.Adj (r i) x →
      ∃ j, b i ≤ j ∧ j ≤ b (i+1)-1 ∧ G.Adj (r j) x)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  exact block_model_with_leaf_map G r ray induced b grow wide (Function.Embedding.refl V)
    (fun _ h => h) (fun _ _ _ _ e => e) rep

/-- For any well-quasi-order, all sufficiently late labels are dominated
somewhere beyond every prescribed index. -/
theorem eventually_recurrent_labels {A : Type*} {R : A → A → Prop}
    (well : WellQuasiOrdered R) (labels : ℕ → A) :
    ∃ n, ∀ i ≥ n, ∀ lo, ∃ j ≥ lo, R (labels i) (labels j) := by
  classical
  by_contra! failure
  choose idx above bound miss using failure
  let level : ℕ → ℕ := Nat.rec 0 (fun _ p => max (idx p+1) (bound p))
  have step (i : ℕ) : level (i+1) = max (idx (level i)+1) (bound (level i)) := rfl
  have mono : StrictMono level := strictMono_nat_of_lt_succ (fun i => by
    rw [step]
    exact lt_of_lt_of_le (by have := above (level i); omega) (le_max_left _ _))
  obtain ⟨i,j,ij,rel⟩ := well (fun n => labels (idx (level n)))
  have later : bound (level i) ≤ idx (level j) := by
    calc
      bound (level i) ≤ level (i+1) := by rw [step]; exact le_max_right _ _
      _ ≤ level j := mono.monotone (Nat.succ_le_of_lt ij)
      _ ≤ idx (level j) := above _
  exact miss (level i) _ later rel

private theorem matching_blocks {A : Type*} {R : A → A → Prop}
    (well : WellQuasiOrdered R) (refl : ∀ x, R x x) (labels : ℕ → A) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∃ i, b i+1 < b (i+1)) ∧ ∀ i, R (labels i) (labels (b i)) := by
  classical
  obtain ⟨k,recurs⟩ := eventually_recurrent_labels well labels
  let next (i p : ℕ) := if hi : k ≤ i then (recurs (i+1) (by omega) (p+2)).choose else p+1
  let b : ℕ → ℕ := Nat.rec 0 next
  have step (i : ℕ) : b (i+1) = next i (b i) := rfl
  have before_cut (i : ℕ) (hi : i ≤ k) : b i = i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [step,next,dif_neg (by omega : ¬ k ≤ i),ih (by omega)]
  have later (i : ℕ) (hi : k ≤ i) : b i+2 ≤ b (i+1) ∧ R (labels (i+1)) (labels (b (i+1))) := by
    rw [step]
    simp only [next,dif_pos hi]
    exact (recurs (i+1) (by omega) (b i+2)).choose_spec
  refine ⟨b,strictMono_nat_of_lt_succ (fun i => ?_),⟨k,?_⟩,fun i => ?_⟩
  · by_cases hi : k ≤ i
    · have := (later i hi).1; omega
    · rw [step]; simp [next,hi]
  · have := (later k le_rfl).1; omega
  · cases i with
    | zero => exact refl _
    | succ i =>
      by_cases hi : k ≤ i
      · exact (later i hi).2
      · rw [before_cut (i+1) (by omega)]
        exact refl _

/-- Put the vertices attached at index i in the fibre T i. Edges between
fibres are excluded and each fibre touches the spine only at its own index.
A well-quasi-ordered labelling whose comparisons embed these rooted fibres
is enough for a proper self-minor of the entire graph. -/
theorem rooted_fibres_model {A : Type*} {R : A → A → Prop} {T : ℕ → Type*}
    (labels : ℕ → A) (well : WellQuasiOrdered R) (refl : ∀ a, R a a)
    (G : SimpleGraph (ℕ ⊕ Σ i, T i))
    (ray : ∀ i, G.Adj (.inl i) (.inl (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (.inl i) (.inl j))
    (attached : ∀ i j (x : T j), G.Adj (.inl i) (.inr ⟨j,x⟩) → i=j)
    (separate : ∀ i j (x : T i) (y : T j), G.Adj (.inr ⟨i,x⟩) (.inr ⟨j,y⟩) → i=j)
    (embeds : ∀ i j, R (labels i) (labels j) → ∃ e : T i ↪ T j,
      (∀ x, G.Adj (.inl i) (.inr ⟨i,x⟩) → G.Adj (.inl j) (.inr ⟨j,e x⟩)) ∧
      (∀ x y, G.Adj (.inr ⟨i,x⟩) (.inr ⟨i,y⟩) → G.Adj (.inr ⟨j,e x⟩) (.inr ⟨j,e y⟩))) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  obtain ⟨b,mono,wide,compare⟩ := matching_blocks well refl labels
  choose e rootEdge inside using (fun i => embeds i (b i) (compare i))
  let be : ℕ ↪ ℕ := ⟨b,mono.injective⟩
  let re : ℕ ↪ (ℕ ⊕ Σ i,T i) := Function.Embedding.inl
  let move := (Function.Embedding.refl ℕ).sumMap (Function.Embedding.sigmaMap be e)
  have out (v : ℕ ⊕ Σ i,T i) (hv : v ∉ Set.range re) : ∃ i x, v = .inr ⟨i,x⟩ := by
    cases v with
    | inl i => exact (hv ⟨i,rfl⟩).elim
    | inr v => exact ⟨v.1,v.2,rfl⟩
  apply block_model_with_leaf_map G re ray induced b (fun i => mono (Nat.lt_succ_self i)) wide move
  · intro v hv
    obtain ⟨i,x,rfl⟩ := out v hv
    rintro ⟨j,h⟩
    change Sum.inl j = (Sum.inr (⟨b i,e i x⟩ : Σ n,T n)) at h
    contradiction
  · intro v w hv hw edge
    obtain ⟨i,x,rfl⟩ := out v hv
    obtain ⟨j,y,rfl⟩ := out w hw
    obtain rfl := separate i j x y edge
    exact inside i x y edge
  · intro i v hv edge
    obtain ⟨j,x,rfl⟩ := out v hv
    obtain rfl := attached i j x edge
    exact ⟨b i,le_rfl,by have h : b i < b (i+1) := mono (Nat.lt_succ_self i); omega,rootEdge i x edge⟩

private theorem list_positions {A : Type*} {R : A → A → Prop} {xs ys : List A} (h : List.SublistForall₂ R xs ys) :
    ∃ e : Fin xs.length ↪ Fin ys.length, ∀ i, R (xs.get i) (ys.get (e i)) := by
  induction h with
  | nil => exact ⟨⟨Fin.elim0,fun x => Fin.elim0 x⟩,fun x => Fin.elim0 x⟩
  | @cons a b xs ys ab _ ih =>
    obtain ⟨e,le⟩ := ih
    let tail := e.trans (Fin.succEmb ys.length)
    have missing : (0 : Fin (ys.length+1)) ∉ Set.range tail := by
      rintro ⟨x,h⟩
      exact Fin.succ_ne_zero _ h
    let next := Fin.Embedding.cons tail missing
    refine ⟨next,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change R a b
      exact ab
    · change R (xs.get j) (ys.get (e j))
      exact le j
  | @cons_right y xs ys _ ih =>
    obtain ⟨e,le⟩ := ih
    refine ⟨e.trans (Fin.succEmb ys.length),?_⟩
    exact fun i => le i

private theorem path_list_wqo : WellQuasiOrdered (List.SublistForall₂ ((· ≤ ·) : ℕ → ℕ → Prop)) := by
  apply Set.partiallyWellOrderedOn_univ_iff.mp
  have base : (Set.univ : Set ℕ).PartiallyWellOrderedOn (· ≤ ·) :=
    Set.partiallyWellOrderedOn_univ_iff.mpr wellQuasiOrdered_le
  simpa using Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·) base

/-- An infinite spine with any finite list of finite pendant paths at each
index is a proper minor of itself. Both the counts and the lengths of the
paths may grow without bound. -/
theorem finite_paths_on_spine (lengths : ℕ → List ℕ)
    (G : SimpleGraph (ℕ ⊕ Σ i, (Σ k : Fin (lengths i).length, Fin ((lengths i).get k))))
    (ray : ∀ i, G.Adj (.inl i) (.inl (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (.inl i) (.inl j))
    (root : ∀ i j (x : (Σ k : Fin (lengths j).length, Fin ((lengths j).get k))), G.Adj (.inl i) (.inr ⟨j,x⟩) ↔ i=j ∧ x.2.val=0)
    (inside : ∀ i j (x : (Σ k : Fin (lengths i).length, Fin ((lengths i).get k))) (y : (Σ k : Fin (lengths j).length, Fin ((lengths j).get k))),
      G.Adj (.inr ⟨i,x⟩) (.inr ⟨j,y⟩) ↔ i=j ∧ x.1.val=y.1.val ∧
        (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply rooted_fibres_model lengths path_list_wqo (fun _ => refl_of _ _) G ray induced
    (fun i j x h => ((root i j x).mp h).1) (fun i j x y h => ((inside i j x y).mp h).1)
  intro i j emb
  obtain ⟨pos,le⟩ := list_positions emb
  let e : (Σ k : Fin (lengths i).length, Fin ((lengths i).get k)) ↪ (Σ k : Fin (lengths j).length, Fin ((lengths j).get k)) :=
    Function.Embedding.sigmaMap pos (fun k => Fin.castLEEmb (le k))
  refine ⟨e,?_,?_⟩
  · intro x h
    apply (root j j _).mpr
    exact ⟨rfl,((root i i x).mp h).2⟩
  · intro x y h
    obtain ⟨_,eq,step⟩ := (inside i i x y).mp h
    apply (inside j j _ _).mpr
    exact ⟨rfl,congrArg Fin.val (congrArg pos (Fin.ext eq)),step⟩

/-- Place a rooted minor model of each fibre in the first site of its spine
block. Branch vertices may now use arbitrary connected subgraphs. -/
theorem fibre_minor_blocks {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V) (site : V → ℕ)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1<j → ¬G.Adj (r i) (r j))
    (attached : ∀ i x, x ∉ Set.range r → G.Adj (r i) x → site x=i)
    (separate : ∀ x y, x ∉ Set.range r → y ∉ Set.range r → G.Adj x y → site x=site y)
    (b : ℕ → ℕ) (mono : StrictMono b) (wide : ∃ i, b i+1<b (i+1))
    (models : let F (i : ℕ) := {x : V // x ∉ Set.range r ∧ site x=i}
      ∀ i, ∃ D : F i → Set V,
        (∀ x, (G.induce (D x)).Connected) ∧
        (∀ x y, y ∈ D x → y ∉ Set.range r ∧ site y=b i) ∧
        (Pairwise fun x y => Disjoint (D x) (D y)) ∧
        (∀ x, G.Adj (r i) x.val → ∃ y ∈ D x, G.Adj (r (b i)) y) ∧
        (∀ x y, G.Adj x.val y.val → ∃ u ∈ D x, ∃ v ∈ D y, G.Adj u v)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let F (i : ℕ) := {x : V // x ∉ Set.range r ∧ site x=i}
  choose D conn loc apart rootEdge internal using models
  let W (x : V) : Set V := if hx : x ∈ Set.range r then {x} else D (site x) ⟨x,hx,rfl⟩
  have atSite {i : ℕ} (x : F i) : W x.val = D i x := by
    obtain ⟨x,off,rfl⟩ := x
    exact dif_neg off
  have locate (x : V) (off : x ∉ Set.range r) (y : V) (hy : y ∈ W x) :
      y ∉ Set.range r ∧ site y = b (site x) := by
    let u : F (site x) := ⟨x,off,rfl⟩
    exact loc _ u y (atSite u ▸ hy)
  apply block_model_with_exterior_sets G r ray induced b (fun i => mono (Nat.lt_succ_self i)) wide W
  · intro x off
    let u : F (site x) := ⟨x,off,rfl⟩
    exact (atSite u).symm ▸ conn _ u
  · exact fun x off y hy => (locate x off y hy).1
  · intro x y ox oy ne
    by_cases same : site x=site y
    · let u : F (site x) := ⟨x,ox,rfl⟩
      let v : F (site x) := ⟨y,oy,same.symm⟩
      rw [atSite u,atSite v]
      exact apart _ (fun eq => ne (congrArg Subtype.val eq))
    · apply Set.disjoint_left.mpr
      intro z hx hy
      exact same (mono.injective ((locate x ox z hx).2.symm.trans (locate y oy z hy).2))
  · intro x y ox oy edge
    let u : F (site x) := ⟨x,ox,rfl⟩
    let v : F (site x) := ⟨y,oy,(separate x y ox oy edge).symm⟩
    rw [atSite u,atSite v]
    exact internal _ u v edge
  · intro i x off edge
    let u : F i := ⟨x,off,attached i x off edge⟩
    rw [atSite u]
    exact ⟨b i,le_rfl,by have h : b i < b (i+1) := mono (Nat.lt_succ_self i); omega,rootEdge i u edge⟩

/-- In every partition of the exterior of a counterexample into single-site
fibres, some increasing sequence of sites contains no forward rooted minor. -/
theorem bad_fibre_minor_sequence {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1<j → ¬G.Adj (r i) (r j))
    (site : V → ℕ)
    (attached : ∀ i x, x ∉ Set.range r → G.Adj (r i) x → site x=i)
    (separate : ∀ x y, x ∉ Set.range r → y ∉ Set.range r → G.Adj x y → site x=site y) :
    let F (i : ℕ) := {x : V // x ∉ Set.range r ∧ site x=i}
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, i<j → ¬∃ D : F (f i) → Set V,
      (∀ x, (G.induce (D x)).Connected) ∧
      (∀ x y, y ∈ D x → y ∉ Set.range r ∧ site y=(f j)) ∧
      (Pairwise fun x y => Disjoint (D x) (D y)) ∧
      (∀ x, G.Adj (r (f i)) x.val → ∃ y ∈ D x, G.Adj (r (f j)) y) ∧
      (∀ x y, G.Adj x.val y.val → ∃ u ∈ D x, ∃ v ∈ D y, G.Adj u v) := by
  classical
  let F (i : ℕ) := {x : V // x ∉ Set.range r ∧ site x=i}
  let fits (i j : ℕ) := ∃ D : F i → Set V,
      (∀ x, (G.induce (D x)).Connected) ∧
      (∀ x y, y ∈ D x → y ∉ Set.range r ∧ site y=j) ∧
      (Pairwise fun x y => Disjoint (D x) (D y)) ∧
      (∀ x, G.Adj (r i) x.val → ∃ y ∈ D x, G.Adj (r j) y) ∧
      (∀ x y, G.Adj x.val y.val → ∃ u ∈ D x, ∃ v ∈ D y, G.Adj u v)
  change ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, i<j → ¬fits (f i) (f j)
  by_contra noBad
  have well : WellQuasiOrdered (fun i j : ℕ => j ≤ i ∨ fits i j) := by
    intro f
    by_contra! absent
    exact noBad ⟨fun i => f i,fun i j ij => (absent i j ij).1,fun i j ij => (absent i j ij).2⟩
  obtain ⟨b,mono,wide,compare⟩ := matching_blocks well (fun i => Or.inl le_rfl) id
  apply bad (fibre_minor_blocks G r site ray induced attached separate b mono wide ?_)
  change ∀ i, fits i (b i)
  intro i
  rcases compare i with early | extend
  · have eq : b i=i := le_antisymm early (mono.id_le i)
    rw [eq]
    refine ⟨fun x => {x.val},fun _ => Connected.of_subsingleton,?_,?_,?_,?_⟩
    · intro x y hy
      rw [Set.mem_singleton_iff] at hy
      exact hy ▸ x.property
    · exact fun x y ne => Set.disjoint_singleton.mpr (fun h => ne (Subtype.ext h))
    · exact fun x edge => ⟨x.val,rfl,edge⟩
    · exact fun x y edge => ⟨x.val,rfl,y.val,rfl,edge⟩
  · exact extend

/-- In every sequence without a forward rooted embedding, only finitely many
terms can have at most m vertices, for each fixed m. The root neighbourhood
and the internal edges on a labelled m-element set have only finitely many patterns. -/
theorem finite_small_fibres {T : ℕ → Type*} (root : ∀ i, T i → Prop)
    (edge : ∀ i, T i → T i → Prop)
    (bad : ∀ i j : ℕ, i<j → ¬∃ e : T i ↪ T j,
      (∀ x, root i x → root j (e x)) ∧ (∀ x y, edge i x y → edge j (e x) (e y))) (m : ℕ) :
    {i : ℕ | Nonempty (T i ↪ Fin m)}.Finite := by
  classical
  let S := {i : ℕ | Nonempty (T i ↪ Fin m)}
  by_contra infinite
  have inf : S.Infinite := infinite
  let : Infinite S := inf.to_subtype
  let label (i : S) : T i.val ↪ Fin m := i.property.some
  let code (i : S) : Set (Fin m) × Set (Fin m) × Set (Fin m × Fin m) :=
    (Set.range (label i),{k | ∃ x : T i.val, label i x=k ∧ root i.val x},
      {k | ∃ x y : T i.val, label i x=k.1 ∧ label i y=k.2 ∧ edge i.val x y})
  obtain ⟨i,j,lt,same⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f:=code) (fun _ => Set.mem_univ _) (Set.finite_univ)
  have labels := congrArg Prod.fst same
  change Set.range (label i) = Set.range (label j) at labels
  have get (x : T i.val) : ∃ y : T j.val, label j y=label i x := by
    change label i x ∈ Set.range (label j)
    rw [←labels]
    exact Set.mem_range_self x
  choose move align using get
  let e : T i.val ↪ T j.val := ⟨move,fun x y h => (label i).injective
    ((align x).symm.trans ((congrArg (label j) h).trans (align y)))⟩
  apply bad i.val j.val lt
  refine ⟨e,?_,?_⟩
  · intro x rx
    have mem : label i x ∈ (code i).2.1 := ⟨x,rfl,rx⟩
    rw [same] at mem
    obtain ⟨v,hv,rv⟩ := mem
    have eq : v=e x := (label j).injective (hv.trans (align x).symm)
    exact eq ▸ rv
  · intro x y xy
    have mem : (label i x,label i y) ∈ (code i).2.2 := ⟨x,y,rfl,rfl,xy⟩
    rw [same] at mem
    obtain ⟨v,w,hv,hw,vw⟩ := mem
    have ex : v=e x := (label j).injective (hv.trans (align x).symm)
    have ey : w=e y := (label j).injective (hw.trans (align y).symm)
    exact ex ▸ ey ▸ vw

private theorem finite_small_fibres_of_obstruction {V : Type*} (G : SimpleGraph V)
    (r : ℕ ↪ V) (site : V → ℕ) (g : ℕ → ℕ)
    (absent : let F (i : ℕ) := {x : V // x ∉ Set.range r ∧ site x=i}
      ∀ i j, i<j → ¬∃ D : F (g i) → Set V,
        (∀ x, (G.induce (D x)).Connected) ∧
        (∀ x y, y ∈ D x → y ∉ Set.range r ∧ site y=g j) ∧
        (Pairwise fun x y => Disjoint (D x) (D y)) ∧
        (∀ x, G.Adj (r (g i)) x.val → ∃ y ∈ D x, G.Adj (r (g j)) y) ∧
        (∀ x y, G.Adj x.val y.val → ∃ u ∈ D x, ∃ v ∈ D y, G.Adj u v)) (m : ℕ) :
    {i : ℕ | Nonempty ({x : V // x ∉ Set.range r ∧ site x=g i} ↪ Fin m)}.Finite := by
  let F (i : ℕ) := {x : V // x ∉ Set.range r ∧ site x=g i}
  apply finite_small_fibres (T:=F) (fun i x => G.Adj (r (g i)) x.val)
    (fun _ x y => G.Adj x.val y.val)
  intro i j ij
  rintro ⟨e,root,edge⟩
  apply absent i j ij
  refine ⟨fun x => {(e x).val},fun _ => Connected.of_subsingleton,?_,?_,?_,?_⟩
  · intro x y mem
    rw [Set.mem_singleton_iff] at mem
    exact mem ▸ (e x).property
  · intro x y ne
    exact Set.disjoint_singleton.mpr (fun eq => ne (e.injective (Subtype.ext eq)))
  · exact fun x h => ⟨(e x).val,rfl,root x h⟩
  · exact fun x y h => ⟨(e x).val,rfl,(e y).val,rfl,edge x y h⟩

/-- A graph with an induced ray is a proper self-minor if, beyond a finite
prefix, each site has at most m exterior vertices. The initial fibres may even
be infinite. Internal edges and root neighbourhoods can differ at every site. -/
theorem bounded_ray_fibres {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V) (site : V → ℕ)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (induced : ∀ i j, i+1<j → ¬G.Adj (r i) (r j))
    (attached : ∀ i x, x ∉ Set.range r → G.Adj (r i) x → site x=i)
    (separate : ∀ x y, x ∉ Set.range r → y ∉ Set.range r → G.Adj x y → site x=site y)
    (k m : ℕ) (small : ∀ i : ℕ, k ≤ i → Nonempty ({x : V // x ∉ Set.range r ∧ site x=i} ↪ Fin m)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  by_contra bad
  obtain ⟨g,mono,absent⟩ := bad_fibre_minor_sequence G r bad ray induced site attached separate
  have finite := finite_small_fibres_of_obstruction G r site g absent m
  have tail : Set.Ici k ⊆ {i : ℕ | Nonempty ({x : V // x ∉ Set.range r ∧ site x=g i} ↪ Fin m)} :=
    fun i hi => small (g i) (hi.trans (mono.id_le i))
  exact Set.Ici_infinite k (finite.subset tail)

/-- Reassign each pendant vertex at ray index i to a distinct pendant
vertex at index b(i). All other exterior vertices stay fixed. -/
private theorem reassign_leaves {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (b : ℕ → ℕ) (mono : StrictMono b)
    (emb : ∀ i : ℕ, {x : V // x ∉ Set.range r ∧ G.Adj (r i) x ∧ (G.neighborSet x).Subsingleton} ↪
      {x : V // x ∉ Set.range r ∧ G.Adj (r (b i)) x ∧ (G.neighborSet x).Subsingleton}) :
    ∃ move : V ↪ V, (∀ x, x ∉ Set.range r → move x ∉ Set.range r) ∧
      (∀ x y, x ∉ Set.range r → y ∉ Set.range r → G.Adj x y → G.Adj (move x) (move y)) ∧
      (∀ i x, x ∉ Set.range r → G.Adj (r i) x → (G.neighborSet x).Subsingleton →
        G.Adj (r (b i)) (move x)) ∧
      (∀ x, (G.neighborSet x).Nontrivial → move x = x) := by
  classical
  let L (i : ℕ) : Set V := {x | x ∉ Set.range r ∧ G.Adj (r i) x ∧ (G.neighborSet x).Subsingleton}
  have unique {x : V} {i j : ℕ} (hi : x ∈ L i) (hj : x ∈ L j) : i=j :=
    r.injective (hi.2.2 hi.2.1.symm hj.2.1.symm)
  let move (x : V) := if h : ∃ i, x ∈ L i then (emb h.choose ⟨x,h.choose_spec⟩).val else x
  have ins {i : ℕ} {x : V} (hx : x ∈ L i) : move x = (emb i ⟨x,hx⟩).val := by
    have h : ∃ j, x ∈ L j := ⟨i,hx⟩
    dsimp only [move]
    rw [dif_pos h]
    have eq := unique h.choose_spec hx
    subst i
    rfl
  have fixed {x : V} (h : ¬∃ i, x ∈ L i) : move x = x := dif_neg h
  have image {i : ℕ} {x : V} (hx : x ∈ L i) : move x ∈ L (b i) := by
    rw [ins hx]
    exact (emb i ⟨x,hx⟩).property
  have inj : Function.Injective move := by
    intro x y eq
    by_cases hx : ∃ i, x ∈ L i <;> by_cases hy : ∃ j, y ∈ L j
    · obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      have join : move x ∈ L (b j) := eq ▸ image hj
      have ij := mono.injective (unique (image hi) join)
      subst j
      rw [ins hi,ins hj] at eq
      exact congrArg Subtype.val ((emb i).injective (Subtype.ext eq))
    · obtain ⟨i,hi⟩ := hx
      have im := image hi
      rw [eq,fixed hy] at im
      exact (hy ⟨_,im⟩).elim
    · obtain ⟨j,hj⟩ := hy
      have im := image hj
      rw [← eq,fixed hx] at im
      exact (hx ⟨_,im⟩).elim
    · simpa only [fixed hx,fixed hy] using eq
  have fixes_edge {x y : V} (hy : y ∉ Set.range r) (e : G.Adj x y) : move x = x := by
    apply fixed
    rintro ⟨i,hi⟩
    exact hy ⟨i,hi.2.2 hi.2.1.symm e⟩
  refine ⟨⟨move,inj⟩,?_,?_,?_,?_⟩
  · intro x off
    change move x ∉ Set.range r
    by_cases h : ∃ i, x ∈ L i
    · obtain ⟨i,hi⟩ := h
      exact (image hi).1
    · rwa [fixed h]
  · intro x y ox oy edge
    change G.Adj (move x) (move y)
    simpa only [fixes_edge oy edge,fixes_edge ox edge.symm] using edge
  · intro i x off e leaf
    exact (image (show x ∈ L i from ⟨off,e,leaf⟩)).2.1
  · intro x hx
    apply fixed
    rintro ⟨i,h⟩
    exact hx.not_subsingleton h.2.2

/-- Non-pendant exterior neighbours may recur at different positions of the
chosen block. Pendant neighbours need only enough space at the block's first
vertex, which is available arbitrarily far out after a finite prefix. -/
theorem model_of_eventual_nonleaf_covers {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) (k : ℕ)
    (cover : ∀ i ≥ k, ∀ lo, ∃ hi, ∀ x, x ∉ Set.range r → G.Adj (r i) x →
      (G.neighborSet x).Nontrivial → ∃ j, lo ≤ j ∧ j ≤ hi ∧ G.Adj (r j) x) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let L (i : ℕ) := {x : V // x ∉ Set.range r ∧ G.Adj (r i) x ∧ (G.neighborSet x).Subsingleton}
  let cap (i : ℕ) := Cardinal.mk (L i)
  obtain ⟨K,available⟩ := eventually_recurrent_labels wellQuasiOrdered_le cap
  let cut := max k K
  have ck : k ≤ cut := le_max_left ..
  have cK : K ≤ cut := le_max_right ..
  let seek (i lo : ℕ) (h : K ≤ i) := (available i h lo).choose
  have found (i lo : ℕ) (h : K ≤ i) : lo ≤ seek i lo h ∧ cap i ≤ cap (seek i lo h) :=
    (available i h lo).choose_spec
  let top (i lo : ℕ) (h : k ≤ i) := (cover i h lo).choose
  let finish (i lo : ℕ) := if hi : cut ≤ i then
    seek (i+1) (max (lo+2) (top i lo (ck.trans hi)+1)) (by omega) else lo+1
  let b : ℕ → ℕ := Nat.rec 0 finish
  have step (i : ℕ) : b (i+1) = finish i (b i) := rfl
  have before_cut (i : ℕ) (hi : i ≤ cut) : b i = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have early : ¬cut ≤ i := by omega
      simp only [step,finish,dif_neg early,ih (by omega)]
  have later (i : ℕ) (hi : cut ≤ i) :
      max (b i+2) (top i (b i) (ck.trans hi)+1) ≤ b (i+1) ∧ cap (i+1) ≤ cap (b (i+1)) := by
    rw [step]
    simp only [finish,dif_pos hi]
    exact found (i+1) _ (by omega) 
  have grow (i : ℕ) : b i+1 ≤ b (i+1) := by
    by_cases hi : cut ≤ i
    · exact (by omega : b i+1 ≤ b i+2).trans ((le_max_left ..).trans (later i hi).1)
    · rw [step]; simp [finish,hi]
  have cap_le (i : ℕ) : cap i ≤ cap (b i) := by
    cases i with
    | zero => exact le_rfl
    | succ i =>
      by_cases hi : cut ≤ i
      · exact (later i hi).2
      · rw [before_cut (i+1) (by omega)]
  have embs (i : ℕ) : L i ↪ L (b i) := (Cardinal.le_def _ _ |>.mp (cap_le i)).some
  obtain ⟨move,outside,ext,leaf,fixed⟩ := reassign_leaves G r b
    (strictMono_nat_of_lt_succ grow) embs
  apply block_model_with_leaf_map G r ray induced b grow _ move outside ext
  · intro i x off edge
    by_cases hleaf : (G.neighborSet x).Subsingleton
    · exact ⟨b i,le_rfl,by have := grow i; omega,leaf i x off edge hleaf⟩
    · have heavy := Set.not_subsingleton_iff.mp hleaf
      rw [fixed x heavy]
      by_cases hi : cut ≤ i
      · obtain ⟨j,hlo,hhi,adj⟩ := (cover i (ck.trans hi) (b i)).choose_spec x off edge heavy
        have bound := (le_max_right ..).trans (later i hi).1
        change top i (b i) (ck.trans hi)+1 ≤ b (i+1) at bound
        change j ≤ top i (b i) (ck.trans hi) at hhi
        exact ⟨j,hlo,by omega,adj⟩
      · exact ⟨i,by rw [before_cut i (by omega)],by rw [before_cut (i+1) (by omega)]; omega,edge⟩
  · refine ⟨cut,?_⟩
    have lower := (le_max_left ..).trans (later cut le_rfl).1
    omega

/-- An induced ray with only pendant exterior neighbours beyond some index
always gives a proper self-minor, with arbitrary numbers of attached leaves. -/
theorem model_of_pendant_tail {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) (k : ℕ)
    (pendant : ∀ i ≥ k, ∀ x, x ∉ Set.range r → G.Adj (r i) x → (G.neighborSet x).Subsingleton) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply model_of_eventual_nonleaf_covers G r ray induced k
  intro i hi lo
  exact ⟨lo,fun x off edge heavy => (heavy.not_subsingleton (pendant i hi x off edge)).elim⟩

theorem model_of_eventual_covers {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) (k : ℕ)
    (cover : ∀ i ≥ k, ∀ lo, ∃ hi, (∀ x, x ∉ Set.range r → G.Adj (r i) x →
      ∃ j, lo ≤ j ∧ j ≤ hi ∧ G.Adj (r j) x)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply model_of_eventual_nonleaf_covers G r ray induced k
  intro i hi lo
  obtain ⟨t,ht⟩ := cover i hi lo
  exact ⟨t,fun x off edge _ => ht x off edge⟩

theorem uncovered_tail {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i t, ∃ x ∉ Set.range r, G.Adj (r (f i)) x ∧ (G.neighborSet x).Nontrivial ∧
      ∀ j, f (i+1) ≤ j → j ≤ t → ¬ G.Adj (r j) x := by
  classical
  have sparse (k : ℕ) : ∃ i ≥ k, ∃ n, ∀ t, ¬ (∀ x, x ∉ Set.range r → G.Adj (r i) x → (G.neighborSet x).Nontrivial →
      ∃ j, n ≤ j ∧ j ≤ t ∧ G.Adj (r j) x) := by
    by_contra! every
    exact bad (model_of_eventual_nonleaf_covers G r ray induced k every)
  choose idx above bound missing using sparse
  let level : ℕ → ℕ := Nat.rec 0 (fun _ p => max (idx p+1) (bound p))
  let f (i : ℕ) := idx (level i)
  have next (i : ℕ) : level (i+1) = max (f i+1) (bound (level i)) := rfl
  have left (i : ℕ) : f i+1 ≤ f (i+1) := by
    exact (le_max_left _ _).trans (next i ▸ above (level (i+1)))
  have right (i : ℕ) : bound (level i) ≤ f (i+1) := by
    exact (le_max_right _ _).trans (next i ▸ above (level (i+1)))
  refine ⟨f, strictMono_nat_of_lt_succ left, ?_⟩
  intro i t
  have missed := missing (level i) t
  push Not at missed
  obtain ⟨x,hx,adj,heavy,avoids⟩ := missed
  exact ⟨x,hx,adj,heavy,fun j lower upper => avoids j ((right i).trans lower) upper⟩

theorem distinct_teeth {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V) (f : ℕ → ℕ)
    (mono : StrictMono f) (teeth : (∀ i, ∃ x ∉ Set.range r, G.Adj (r (f i)) x ∧ (G.neighborSet x).Nontrivial ∧
      ∀ j, f (i+1) ≤ j → ¬ G.Adj (r j) x)) :
    ∃ x : ℕ ↪ V, ∀ i, x i ∉ Set.range r ∧ G.Adj (r (f i)) (x i) ∧ (G.neighborSet (x i)).Nontrivial ∧
      ∀ j, f (i+1) ≤ j → ¬ G.Adj (r j) (x i) := by
  classical
  choose x off adjacent heavy absent using teeth
  have differ {i k : ℕ} (less : i < k) : x i ≠ x k := by
    intro equal
    apply absent i (f k) (mono.monotone (Nat.succ_le_of_lt less))
    simpa only [equal] using adjacent k
  have injective : Function.Injective x := by
    intro i k h
    rcases lt_trichotomy i k with before | same | after
    · exact (differ before h).elim
    · exact same
    · exact (differ after h.symm).elim
  exact ⟨⟨x,injective⟩,fun i => ⟨off i, adjacent i, heavy i, absent i⟩⟩

theorem ray_obstruction {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, ∃ x ∉ Set.range r, G.Adj (r (f i)) x ∧ (G.neighborSet x).Nontrivial ∧
      ∀ j, f (i+1) ≤ j → ¬ G.Adj (r j) x)) ∨
    (∃ a n : ℕ, a < n ∧ (∀ t, ∃ x ∉ Set.range r, G.Adj (r a) x ∧
      (∀ j, n ≤ j → j ≤ t → ¬ G.Adj (r j) x) ∧ ∃ j ≥ n, t < j ∧ G.Adj (r j) x)) := by
  classical
  obtain ⟨f,mono,uncovered⟩ := uncovered_tail G r bad ray induced
  by_cases all : (∀ i, ∃ x ∉ Set.range r, G.Adj (r (f i)) x ∧ (G.neighborSet x).Nontrivial ∧
      ∀ j, f (i+1) ≤ j → ¬ G.Adj (r j) x)
  · exact Or.inl ⟨f,mono,all⟩
  · obtain ⟨i,none⟩ := Classical.not_forall.mp all
    refine Or.inr ⟨f i,f (i+1),mono (Nat.lt_succ_self i),?_⟩
    intro t
    obtain ⟨x,off,adj,heavy,miss⟩ := uncovered i t
    have returns : ∃ j ≥ f (i+1), G.Adj (r j) x := by
      by_contra! never
      exact none ⟨x,off,adj,heavy,never⟩
    obtain ⟨j,lo,hj⟩ := returns
    have later : t < j := by
      by_contra! before
      exact miss j lo before hj
    exact ⟨x,off,adj,miss,j,lo,later,hj⟩

theorem late_returns_infinite_degree {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (a n : ℕ) (returns : (∀ t, ∃ x ∉ Set.range r, G.Adj (r a) x ∧
      (∀ j, n ≤ j → j ≤ t → ¬ G.Adj (r j) x) ∧ ∃ j ≥ n, t < j ∧ G.Adj (r j) x)) : (G.neighborSet (r a)).Infinite := by
  classical
  intro finite
  let first (x : V) := if h : ∃ j ≥ n, G.Adj (r j) x then Nat.find h else 0
  obtain ⟨top,upper⟩ := (finite.image first).bddAbove
  obtain ⟨x,_,adj,miss,j,lo,_,later⟩ := returns top
  have h : ∃ j ≥ n, G.Adj (r j) x := ⟨j,lo,later⟩
  have eq : first x = Nat.find h := dif_pos h
  have small : first x ≤ top := upper (Set.mem_image_of_mem first adj)
  exact miss (Nat.find h) (Nat.find_spec h).1 (eq ▸ small) (Nat.find_spec h).2

/-- Choose distinct neighbours of the hub in increasing order of their first contacts
with the tail. Together with the ray they form a subdivision of the countable fan. -/
theorem select_fan_spokes {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V) (a n : ℕ)
    (returns : ∀ t, ∃ x ∉ Set.range r, G.Adj (r a) x ∧
      (∀ j, n ≤ j → j ≤ t → ¬ G.Adj (r j) x) ∧ ∃ j ≥ n, t < j ∧ G.Adj (r j) x) :
    ∃ (q : ℕ → ℕ) (x : ℕ ↪ V), StrictMono q ∧ ∀ i, x i ∉ Set.range r ∧
      G.Adj (r a) (x i) ∧ G.Adj (x i) (r (n+q i)) ∧
      ∀ k < q i, ¬ G.Adj (r (n+k)) (x i) := by
  classical
  have witness (t : ℕ) : ∃ x j, x ∉ Set.range r ∧ G.Adj (r a) x ∧ n ≤ j ∧ t < j ∧
      G.Adj (r j) x ∧ ∀ m, n ≤ m → m < j → ¬ G.Adj (r m) x := by
    obtain ⟨x,off,adj,miss,d,lo,_,back⟩ := returns t
    have existsHit : ∃ m ≥ n, G.Adj (r m) x := ⟨d,lo,back⟩
    have spec := Nat.find_spec existsHit
    refine ⟨x,Nat.find existsHit,off,adj,spec.1,?_,spec.2,?_⟩
    · by_contra! before
      exact miss _ spec.1 before spec.2
    · intro m low lt edge
      exact Nat.find_min existsHit lt ⟨low,edge⟩
  choose tooth first off center lo after hit minHit using witness
  let start : ℕ → ℕ := Nat.rec n (fun _ t => first t)
  let endAt (i : ℕ) := first (start i)
  have mono : StrictMono endAt := strictMono_nat_of_lt_succ (fun i => after (endAt i))
  let q (i : ℕ) := endAt i - n
  have idx (i : ℕ) : n + q i = endAt i := by
    have lower := lo (start i)
    dsimp [q,endAt]
    omega
  have qmono : StrictMono q := by
    intro i k lt
    have h := mono lt
    have hi := idx i
    have hk := idx k
    omega
  let tip (i : ℕ) := tooth (start i)
  have different {i k : ℕ} (less : i < k) : tip i ≠ tip k := by
    intro same
    have absent := minHit (start k) (endAt i) (lo (start i)) (mono less)
    apply absent
    change G.Adj (r (endAt i)) (tip k)
    rw [←same]
    exact hit (start i)
  have injective : Function.Injective tip := by
    intro i k eq
    rcases lt_trichotomy i k with less | same | greater
    · exact (different less eq).elim
    · exact same
    · exact (different greater eq.symm).elim
  let x : ℕ ↪ V := ⟨tip,injective⟩
  refine ⟨q,x,qmono,?_⟩
  intro i
  refine ⟨off (start i),center (start i),?_,?_⟩
  · rw [idx i]
    exact (hit (start i)).symm
  · intro k before
    apply minHit (start i) (n+k) (by omega)
    change n+k < endAt i
    rw [←idx i]
    omega

end SeymourRayCover

namespace OMA.R_opg_seymours_self_minor_conjecture_R6

open OMA.S_opg_seymours_self_minor_conjecture SeymourRayCover

/-- Graphs that contain no induced ray. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (¬ ∃ r : ℕ ↪ V, ((∀ i, G.Adj (r i) (r (i+1))) ∧ (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)))) →
  ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Distinct exterior vertices, each with at least two neighbours, meet the ray
at the chosen positions. Each misses the
entire tail starting at the next chosen position. Whenever the exterior splits
into fibres attached at single sites, an increasing sequence of these fibres
has no forward rooted minor model. For every fixed size bound, only finitely
many fibres in this sequence have at most that many vertices. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ (r : ℕ ↪ V) (f : ℕ → ℕ) (x : ℕ ↪ V), ((∀ i, G.Adj (r i) (r (i+1))) ∧ (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))) ∧ StrictMono f ∧
    (∀ i, x i ∉ Set.range r ∧ G.Adj (r (f i)) (x i) ∧ (G.neighborSet (x i)).Nontrivial ∧
      ∀ j, f (i+1) ≤ j → ¬ G.Adj (r j) (x i)) ∧
    (∀ site : V → ℕ,
      (∀ i y, y ∉ Set.range r → G.Adj (r i) y → site y=i) →
      (∀ y z, y ∉ Set.range r → z ∉ Set.range r → G.Adj y z → site y=site z) →
      let F (i : ℕ) := {y : V // y ∉ Set.range r ∧ site y=i}
      ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ m : ℕ, {i : ℕ | Nonempty (F (g i) ↪ Fin m)}.Finite) ∧
        ∀ i j, i<j → ¬∃ D : F (g i) → Set V,
        (∀ x, (G.induce (D x)).Connected) ∧
        (∀ x y, y ∈ D x → y ∉ Set.range r ∧ site y=g j) ∧
        (Pairwise fun x y => Disjoint (D x) (D y)) ∧
        (∀ x, G.Adj (r (g i)) x.val → ∃ y ∈ D x, G.Adj (r (g j)) y) ∧
        (∀ x y, G.Adj x.val y.val → ∃ u ∈ D x, ∃ v ∈ D y, G.Adj u v))) →
  ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- A hub earlier on the induced ray has disjoint two-edge spokes to increasingly late
positions of its tail. Each spoke's interior meets the tail for the first time at its tip. -/
def H3 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ (r : ℕ ↪ V) (a n : ℕ) (q : ℕ → ℕ) (x : ℕ ↪ V),
    ((∀ i, G.Adj (r i) (r (i+1))) ∧ (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))) ∧
    a < n ∧ (G.neighborSet (r a)).Infinite ∧ StrictMono q ∧
    ∀ i, x i ∉ Set.range r ∧ G.Adj (r a) (x i) ∧ G.Adj (x i) (r (n+q i)) ∧
      ∀ k < q i, ¬ G.Adj (r (n+k)) (x i)) →
  ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro noRay terminal recurrent V _ _ G
  by_cases has : ∃ r : ℕ ↪ V, ((∀ i, G.Adj (r i) (r (i+1))) ∧ (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)))
  · obtain ⟨r,ray,chordless⟩ := has
    by_contra bad
    rcases ray_obstruction G r bad ray chordless with comb | star
    · obtain ⟨f,mono,teeth⟩ := comb
      obtain ⟨x,attached⟩ := distinct_teeth G r f mono teeth
      apply bad (terminal V G ⟨r,f,x,⟨ray,chordless⟩,mono,attached,?_⟩)
      intro site rootEdges fibreEdges
      obtain ⟨g,hg,absent⟩ := bad_fibre_minor_sequence G r bad ray chordless site rootEdges fibreEdges
      exact ⟨g,hg,finite_small_fibres_of_obstruction G r site g absent,absent⟩
    · obtain ⟨a,n,lt,returns⟩ := star
      obtain ⟨q,x,mono,spokes⟩ := select_fan_spokes G r a n returns
      exact bad (recurrent V G ⟨r,a,n,q,x,⟨ray,chordless⟩,lt,
        late_returns_infinite_degree G r a n returns,mono,spokes⟩)
  · exact noRay V G has

end OMA.R_opg_seymours_self_minor_conjecture_R6

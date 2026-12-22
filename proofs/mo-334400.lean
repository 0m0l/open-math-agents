import OMAStatements.S_mo_334400

open OMA.S_mo_334400

namespace OMA.P_mo_334400

variable {A O : Type*} [LinearOrder O] [Nontrivial A]
variable {S : (ℕ → A) → Set O}

lemma extension
    (unb : ∀ (z : ℕ → A) (b : O), ∃ γ ∈ S z, b < γ)
    (cof : ∀ (z : ℕ → A) (γ : O), γ ∈ S z →
      ∃ f : ℕ → O, IsSequenceSup f γ ∧ ∀ n, f n < γ)
    (p : Space S) (L : ℕ → A) (m : ℕ) (B : O) :
    ∃ q : Space S, q.label = L ∧ B < q.bound ∧
      ∀ k < m, q.seq k = p.seq k := by
  classical
  choose z hz using fun k => exists_ne (L k)
  obtain ⟨γ, hγ, hgt⟩ := unb z (max B p.bound)
  obtain ⟨f, hf, hstrict⟩ := cof z γ hγ
  let g : ℕ → O := fun k => if k < m then p.seq k else f (k - m)
  have hg : IsSequenceSup g γ := by
    constructor
    · intro k
      dsimp [g]
      split
      · exact (p.isSup.1 k).trans ((le_max_right B p.bound).trans hgt.le)
      · exact hf.1 _
    · intro b hb
      obtain ⟨k,hk⟩ := hf.2 b hb
      refine ⟨m+k, ?_⟩
      simpa [g, show ¬ m+k < m by omega, show m+k-m=k by omega] using hk
  refine ⟨⟨L,g,γ,hg,⟨z,hγ,hz⟩⟩,rfl,(le_max_left B p.bound).trans_lt hgt,?_⟩
  intro k hk
  simp [g,hk]

lemma bounds_equal (p : A → Space S) (hp : ∀ t : PairIndex A, p ∈ proposed t)
    (i j : A) : (p i).bound = (p j).bound := by
  by_cases h : i = j
  · subst j; rfl
  have le₁ : (p i).bound ≤ (p j).bound := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := (p i).isSup.2 _ hlt
    have ht := (hp ⟨(i,j,k),h⟩).2
    exact (not_lt_of_ge hk.le) ((le_max_left _ _).trans_lt (ht.trans_le (min_le_right _ _)))
  have le₂ : (p j).bound ≤ (p i).bound := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := (p j).isSup.2 _ hlt
    have ht := (hp ⟨(i,j,k),h⟩).2
    exact (not_lt_of_ge hk.le) ((le_max_right _ _).trans_lt (ht.trans_le (min_le_left _ _)))
  exact le_antisymm le₁ le₂

end OMA.P_mo_334400

open OMA.P_mo_334400

theorem OMA.solution : type_of% @OMA.S_mo_334400.main := by
  classical
  intro A O ord cnt nontr nonempty S disj unb cof
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  have ext := extension (S := S) unb cof
  have prop : ∀ t : PairIndex A, CylinderOpen (proposed (S := S) t) ∧ CylinderDense (proposed (S := S) t) := by
    intro ⟨⟨i,j,k⟩,hij⟩
    constructor
    · intro p hp
      obtain ⟨l,hl⟩ := Function.ne_iff.mp hp.1
      obtain ⟨r,hr⟩ := (p i).isSup.2 _ (hp.2.trans_le (min_le_left _ _))
      obtain ⟨s,hs⟩ := (p j).isSup.2 _ (hp.2.trans_le (min_le_right _ _))
      refine ⟨{i,j}, k+l+r+s+1, ?_⟩
      intro q hq
      have hI := hq i (by simp)
      have hJ := hq j (by simp)
      constructor
      · intro he
        exact hl ((hI l (by omega)).1.symm.trans ((congrFun he l).trans (hJ l (by omega)).1))
      · rw [(hI k (by omega)).2,(hJ k (by omega)).2]
        exact lt_min ((hr.trans_le (by rw [← (hI r (by omega)).2]; exact (q i).isSup.1 r)))
          ((hs.trans_le (by rw [← (hJ s (by omega)).2]; exact (q j).isSup.1 s)))
    · intro p rows n
      let m := max n (k+1)
      let L := fun (x : A) (l : ℕ) => if l = m then (if x = i then a else b) else (p x).label l
      let B := max (p i).bound (p j).bound
      choose q hL hB hseq using fun x => ext (p x) (L x) m B
      refine ⟨q, ⟨?_,?_⟩, ?_⟩
      · intro he
        apply hab
        simpa [hL i,hL j,L,hij.symm] using congrFun he m
      · rw [hseq i k (by dsimp [m]; omega),hseq j k (by dsimp [m]; omega)]
        have hle : max ((p i).seq k) ((p j).seq k) ≤ B :=
          max_le ((p i).isSup.1 k |>.trans (le_max_left _ _)) ((p j).isSup.1 k |>.trans (le_max_right _ _))
        exact lt_min (hle.trans_lt (hB i)) (hle.trans_lt (hB j))
      · intro x hx l hl
        exact ⟨by rw [hL]; simp [L,show l ≠ m by dsimp [m]; omega],hseq x l (by dsimp [m]; omega)⟩
  refine ⟨prop, ⟨?_,?_⟩, ?_⟩
  · rintro ⟨p,hp⟩
    obtain ⟨z,hz,hd⟩ := (p a).admissible
    have all : ∀ i k, z k ≠ (p i).label k := by
      intro i
      obtain ⟨w,hw,hw'⟩ := (p i).admissible
      rw [bounds_equal p hp i a] at hw
      simpa [disj w z _ hw hz] using hw'
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (hp ⟨(a,b,0),hab⟩).1
    exact ⟨z k,(p a).label k,(p b).label k,all a k,all b k,hk⟩
  · rintro ⟨c,d,e,hcd,hce,hde⟩
    let z : ℕ → A := fun _ => c
    obtain ⟨B⟩ := nonempty
    obtain ⟨γ,hγ,_⟩ := unb z B
    obtain ⟨f,hf,hlt⟩ := cof z γ hγ
    obtain ⟨emb⟩ := nonempty_embedding_nat A
    let p : A → Space S := fun i =>
      ⟨fun k => if k = emb i then d else e, f, γ, hf, ⟨z,hγ,by intro k; dsimp [z]; split <;> assumption⟩⟩
    refine ⟨p,?_⟩
    rintro ⟨⟨i,j,k⟩,hij⟩
    refine ⟨?_,by dsimp [p]; simpa using hlt k⟩
    intro he
    have hne := fun h => hij (emb.injective h)
    exact hde (by simpa [p,hne,hij] using congrFun he (emb i))
  have impossible : ∀ p : A → Space S, (∀ t, p ∈ proposed t) →
      (∃ k, ∀ x : A, ∃ i, (p i).label k = x) → False := by
    intro p hp
    rintro ⟨k,hk⟩
    obtain ⟨z,hz,hd⟩ := (p a).admissible
    obtain ⟨i,hi⟩ := hk (z k)
    obtain ⟨w,hw,hw'⟩ := (p i).admissible
    rw [bounds_equal p hp i a] at hw
    exact hw' k ((congrFun (disj w z _ hw hz) k).trans hi.symm)
  by_cases hfin : Finite A
  · letI := Fintype.ofFinite A
    let V : Set (A → Space S) := {p | ∃ k, ∀ x : A, ∃ i, (p i).label k = x}
    have vo : CylinderOpen V := by
      rintro p ⟨k,hk⟩
      refine ⟨Finset.univ,k+1,?_⟩
      intro q hq
      refine ⟨k,fun x => ?_⟩
      obtain ⟨i,hi⟩ := hk x
      exact ⟨i,(hq i (by simp) k (by omega)).1.trans hi⟩
    have vd : CylinderDense V := by
      intro p rows n
      let L := fun (i : A) (k : ℕ) => if k = n then i else (p i).label k
      choose q hL hB hseq using fun i => ext (p i) (L i) n (p i).bound
      exact ⟨q,⟨n,fun x => ⟨x,by simp [hL,L]⟩⟩,fun i _ k hk =>
        ⟨by rw [hL]; simp [L,ne_of_lt hk],hseq i k hk⟩⟩
    let U : PairIndex A ⊕ A → Set (A → Space S) := Sum.elim proposed (fun _ => V)
    refine ⟨_,U,inferInstance,?_,?_⟩
    · rintro (t|x)
      · exact prop t
      · exact ⟨vo,vd⟩
    · rintro ⟨p,hp⟩
      exact impossible p (fun t => hp (Sum.inl t)) (hp (Sum.inr a))
  · letI : Infinite A := not_finite_iff_infinite.mp hfin
    let V (x : A) : Set (A → Space S) := {p | ∃ i, (p i).label 0 = x}
    let U : PairIndex A ⊕ A → Set (A → Space S) := Sum.elim proposed V
    refine ⟨_,U,inferInstance,?_,?_⟩
    · rintro (t|x)
      · exact prop t
      · constructor
        · rintro p ⟨i,hi⟩
          exact ⟨{i},1,fun q hq => ⟨i,(hq i (by simp) 0 (by omega)).1.trans hi⟩⟩
        · intro p rows n
          obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset rows
          let L := fun (i : A) (k : ℕ) => if i = j ∧ k = 0 then x else (p i).label k
          choose q hL hB hseq using fun i => ext (p i) (L i) n (p i).bound
          refine ⟨q,⟨j,by simp [hL,L]⟩,?_⟩
          intro i hi k hk
          have hne : i ≠ j := fun h => hj (h ▸ hi)
          exact ⟨by simp [hL,L,hne],hseq i k hk⟩
    · rintro ⟨p,hp⟩
      exact impossible p (fun t => hp (Sum.inl t)) ⟨0,fun x => hp (Sum.inr x)⟩

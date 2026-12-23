import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1

/-!
# A unique minimum-degree vertex in the residual sparse-half problem

The first step is quantitative rounding of a half of a balanced blowup.
The second asks for a sparse half at order divisible by 100, with a unique vertex of degree
floor((2n+23)/25)+1 whose neighborhood is contained in another vertex's.
To connect them, blow up a hypothetical counterexample and thin the edges of
one clone, retaining its edge in a perfect matching. All unaffected clones
retain the expansion margin. Rounding protects every half against the edit.

Divisibility by 100 makes the integer edge budget for a half drop by n/25
when one vertex is deleted and by 2n/25 when two are deleted.

The induced-edge counting and robust cycle cover used here come from merged
R3. The rounding argument for H1 originates in @iskamag's merged R2.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R3

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (m : ℕ), 1 ≤ m →
    ∀ U₀ : Finset (V × Fin (2*m)), #U₀ = m * Fintype.card V →
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      (2*m)^2 * (G.induce S).edgeSet.ncard ≤
        ((G.comap Prod.fst).induce (↑U₀ : Set (V × Fin (2*m)))).edgeSet.ncard

/-- The exact singleton threshold, attained uniquely by a vertex whose open
neighborhood is contained in that of another vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    100 ∣ Fintype.card V → ¬G.Colorable 3 → 1000 ≤ Fintype.card V →
    (∃ a b : V, a ≠ b ∧ G.neighborSet a ⊆ G.neighborSet b ∧
      (G.neighborSet a).ncard = (2*Fintype.card V+23)/25+1 ∧
      ∀ u : V, u ≠ a → (G.neighborSet a).ncard < (G.neighborSet u).ncard) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (↑I : Set V) →
      23*#I+2*Fintype.card V < 25*({x | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v)=v) ∧ ∀ v, G.Adj v (τ v)) →
    (∀ D : Finset V, 24*#D ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2

theorem edges_le_of_map {W X : Type} (B : SimpleGraph W) (H : SimpleGraph X) (f : W ↪ X)
    (hmap : ∀ u v, B.Adj u v → H.Adj (f u) (f v)) (S : Finset W) (T : Finset X)
    (hST : ∀ w ∈ S, f w ∈ T) :
    (B.induce (↑S : Set W)).edgeSet.ncard ≤ (H.induce (↑T : Set X)).edgeSet.ncard := by
  classical
  have hdeg (w : W) : #(S.filter (B.Adj w)) ≤ #(T.filter (H.Adj (f w))) := by
    rw [← Finset.card_map f]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hST _ hs,hmap _ _ ha⟩
  have hsub : S.map f ⊆ T := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    exact hST _ hw
  have hsum : ∑ w ∈ S, #(S.filter (B.Adj w)) ≤ ∑ x ∈ T, #(T.filter (H.Adj x)) := calc
    _ ≤ ∑ w ∈ S,#(T.filter (H.Adj (f w))) := Finset.sum_le_sum fun w _ => hdeg w
    _ = ∑ x ∈ S.map f,#(T.filter (H.Adj x)) := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  rw [← two_mul_induce_edgeSet_ncard,← two_mul_induce_edgeSet_ncard] at hsum
  omega

theorem edges_enlarge {W : Type} [Fintype W] (B : SimpleGraph W)
    (S T : Finset W) (hst : S ⊆ T) :
    (B.induce (↑T : Set W)).edgeSet.ncard ≤
      (B.induce (↑S : Set W)).edgeSet.ncard + (#T - #S)*Fintype.card W := by
  classical
  let D := T \ S
  have hd : #D = #T - #S := Finset.card_sdiff_of_subset hst
  have hdeg (v : W) : #(T.filter (B.Adj v)) ≤ #(S.filter (B.Adj v)) + #D := by
    have hh : T.filter (B.Adj v) ⊆ S.filter (B.Adj v) ∪ D := by
      intro w hw
      obtain ⟨ht,ha⟩ := Finset.mem_filter.mp hw
      by_cases hs : w ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,hs⟩)
    exact (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  have hs := Finset.sum_le_sum (s := S) (fun v _ => hdeg v)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hs
  have hnew : ∑ v ∈ D,#(T.filter (B.Adj v)) ≤ #D*Fintype.card W := by
    simpa using (Finset.sum_le_sum (s := D) (fun v _ => Finset.card_le_univ (T.filter (B.Adj v))))
  have hsplit := Finset.sum_sdiff (f := fun v => #(T.filter (B.Adj v))) hst
  change (∑ v ∈ D,_) + _ = _ at hsplit
  have hcap := Nat.mul_le_mul_right (#D) (Finset.card_le_univ S)
  rw [Nat.mul_comm (Fintype.card W)] at hcap
  have heS := two_mul_induce_edgeSet_ncard B S
  have heT := two_mul_induce_edgeSet_ncard B T
  rw [← hd]
  omega

/-- A set missing at most twelve vertices from the required size can be made
exact, paying at most twelve times the order of the graph in added edges. -/
theorem fill_half {W : Type} [Fintype W] (B : SimpleGraph W) (S : Finset W)
    (q : ℕ) (hq : q ≤ Fintype.card W) (hs : q ≤ #S+12) :
    ∃ T : Finset W, #T=q ∧ (B.induce (↑T : Set W)).edgeSet.ncard ≤
      (B.induce (↑S : Set W)).edgeSet.ncard + 12*Fintype.card W := by
  classical
  by_cases h : q ≤ #S
  · obtain ⟨T,ht,hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨T,hc,?_⟩
    have hh := edges_le_of_map B B (Function.Embedding.refl W) (fun _ _ ha => ha) T S
      (fun _ hw => ht hw)
    omega
  · obtain ⟨T,hst,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
      (by omega : #S ≤ q) (by simpa using hq : q ≤ #(Finset.univ : Finset W))
    refine ⟨T,hc,?_⟩
    have hh := edges_enlarge B S T hst
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : #T-#S ≤ 12)) _)

theorem core_triangle_free {V : Type} (G : SimpleGraph V) (h : G.CliqueFree 3) (s : ℕ) :
    (G.comap (Prod.fst : V × Fin s → V)).CliqueFree 3 := by
  classical
  intro I hi
  obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hi.2
  exact not_adj_of_cliqueFree_three h
    (show G.Adj p.1 q.1 from hi.1 (by simp) (by simp) hpq)
    (show G.Adj q.1 r.1 from hi.1 (by simp) (by simp) hqr)
    (show G.Adj p.1 r.1 from hi.1 (by simp) (by simp) hpr)

/-- Each unit of strict integral expansion in the original graph yields s
units of expansion in its s-fold blowup, even for partially occupied fibers. -/
theorem core_expansion {V : Type} [Fintype V] (G : SimpleGraph V)
    (hexp : ∀ P : Finset V, P.Nonempty → G.IsIndepSet (↑P : Set V) →
      23*#P+2*Fintype.card V < 25*({x | ∃ y ∈ P, G.Adj y x} : Set V).ncard) (s : ℕ)
    (I : Finset (V × Fin s)) (hne : I.Nonempty)
    (hi : (G.comap Prod.fst).IsIndepSet (↑I : Set (V × Fin s))) :
    23*#I+2*Fintype.card (V × Fin s)+s ≤
      25*({x | ∃ y ∈ I, (G.comap Prod.fst).Adj y x} : Set (V × Fin s)).ncard := by
  classical
  let P := I.image Prod.fst
  have hind : G.IsIndepSet (↑P : Set V) := by
    intro u hu v hv huv ha
    obtain ⟨⟨a,i⟩,hai,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨b,j⟩,hbj,rfl⟩ := Finset.mem_image.mp hv
    exact hi hai hbj (fun h => huv (congrArg Prod.fst h)) ha
  have hb := hexp P (hne.image _) hind
  have hI : I ⊆ P ×ˢ (Finset.univ : Finset (Fin s)) :=
    fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
  have hcount := Finset.card_le_card hI
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hcount
  have hsub : ({x | ∃ y ∈ P, G.Adj y x} : Set V).toFinset ×ˢ (Finset.univ : Finset (Fin s)) ⊆
      ({x | ∃ y ∈ I, (G.comap Prod.fst).Adj y x} : Set (V × Fin s)).toFinset := by
    rintro ⟨v,j⟩ h
    obtain ⟨u,hu,ha⟩ := Set.mem_toFinset.mp (Finset.mem_product.mp h).1
    obtain ⟨x,hx,hxu⟩ := Finset.mem_image.mp hu
    exact Set.mem_toFinset.mpr ⟨x,hx,show G.Adj x.1 v from hxu ▸ ha⟩
  have hn := Finset.card_le_card hsub
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin,← Set.ncard_eq_toFinset_card'] at hn
  rw [Fintype.card_prod,Fintype.card_fin]
  have hh := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hb)
  nlinarith only [hh,hcount,hn]


private theorem neighborhood_singleton {X : Type} (F : SimpleGraph X) (v : X) :
    ({x | ∃ y ∈ ({v} : Finset X), F.Adj y x} : Set X) = F.neighborSet v := by
  ext x
  simp [SimpleGraph.mem_neighborSet]

/-- Editing only the edges at a preserves strict expansion. A set with an
unaffected vertex can lose only a from the neighborhood of its unaffected
part. The singleton at a uses the prescribed new degree. -/
private theorem edit_expansion {W : Type} [Fintype W] (B F : SimpleGraph W) (a : W)
    (unchanged : ∀ {u v : W}, u ≠ a → v ≠ a → B.Adj u v → F.Adj u v)
    (base : ∀ J : Finset W, J.Nonempty → B.IsIndepSet (J : Set W) →
      23*#J+2*Fintype.card W+49 ≤ 25*({x | ∃ y ∈ J, B.Adj y x} : Set W).ncard)
    (degree : 23+2*Fintype.card W < 25*(F.neighborSet a).ncard)
    (I : Finset W) (hne : I.Nonempty) (hi : F.IsIndepSet (I : Set W)) :
    23*#I+2*Fintype.card W < 25*({x | ∃ y ∈ I, F.Adj y x} : Set W).ncard := by
  classical
  let J := I.erase a
  have hcard : #I ≤ #J+1 := by
    dsimp only [J]
    by_cases h : a ∈ I
    · rw [Finset.card_erase_add_one h]
    · simp [Finset.erase_eq_of_notMem h]
  by_cases hj : J.Nonempty
  · have hji : B.IsIndepSet (J : Set W) := by
      intro x hx y hy hxy hb
      have hx' := Finset.mem_erase.mp hx
      have hy' := Finset.mem_erase.mp hy
      exact hi hx'.2 hy'.2 hxy (unchanged hx'.1 hy'.1 hb)
    have he := base J hj hji
    let E : Set W := {x | ∃ y ∈ I, F.Adj y x}
    have hs : {x | ∃ y ∈ J, B.Adj y x} ⊆ insert a E := by
      rintro x ⟨y,hy,hyx⟩
      by_cases hx : x = a
      · exact Or.inl hx
      · have hy' := Finset.mem_erase.mp hy
        exact Or.inr ⟨y,hy'.2,unchanged hy'.1 hx hyx⟩
    have hc := Set.ncard_le_ncard hs (Set.toFinite _)
    have hb := Set.ncard_insert_le a E
    change _ < 25*E.ncard
    omega
  · have hz : #J=0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hj]; rfl
    obtain ⟨v,hv⟩ := hne
    have eq : v=a := by by_contra h; exact hj ⟨v,Finset.mem_erase.mpr ⟨h,hv⟩⟩
    have hs : F.neighborSet a ⊆ {x | ∃ y ∈ I, F.Adj y x} :=
      fun _ h => ⟨a,eq ▸ hv,h⟩
    have hc := Set.ncard_le_ncard hs (Set.toFinite _)
    omega

/-- Strict failure of the sparse-half inequality survives changing one star
after a sufficiently large balanced blowup. -/
private theorem edit_bad_halves (rounding : H1) {V : Type} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) (hm : 1 ≤ m) (hscale : 1000*(Fintype.card V+1) ≤ 2*m)
    (bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      (Fintype.card V)^2 < 50*(G.induce S).edgeSet.ncard)
    (F : SimpleGraph (V × Fin (2*m))) (a : V × Fin (2*m))
    (unchanged : ∀ {u v : V × Fin (2*m)}, u ≠ a → v ≠ a → G.Adj u.1 v.1 → F.Adj u v)
    (S : Set (V × Fin (2*m))) (hs : 2*S.ncard+1 ≥ Fintype.card (V × Fin (2*m))) :
    (Fintype.card (V × Fin (2*m)))^2 < 50*(F.induce S).edgeSet.ncard := by
  classical
  let n := Fintype.card V
  let t := 2*m
  let W := V × Fin (2*m)
  let B : SimpleGraph W := G.comap Prod.fst
  let U := S.toFinset
  let R := U.erase a
  have hN : Fintype.card W=t*n := by simp [W,t,n,Nat.mul_comm]
  have hhalf : t*n=2*(m*n) := by dsimp only [t]; ring
  have hu : 2*#U+1 ≥ t*n := by simpa only [U,←Set.ncard_eq_toFinset_card',←hN] using hs
  have hc : #U ≤ #R+1 := by
    dsimp only [R]
    by_cases h : a ∈ U
    · rw [Finset.card_erase_add_one h]
    · simp [Finset.erase_eq_of_notMem h]
  obtain ⟨T,hT,he⟩ := fill_half B R (m*n) (by rw [hN,hhalf]; omega) (by omega)
  obtain ⟨P,hP,hr⟩ := rounding V G m hm T hT
  have gap := Nat.mul_le_mul_left (t^2) (show n^2+1 ≤ 50*(G.induce P).edgeSet.ncard from bad P hP)
  have hsub : (B.induce (↑R : Set W)).edgeSet.ncard ≤ (F.induce S).edgeSet.ncard := by
    have hh : B.induce (↑R : Set W) ≤ F.induce (↑R : Set W) := by
      intro u v hb
      exact unchanged (Finset.mem_erase.mp u.2).1 (Finset.mem_erase.mp v.2).1 hb
    have e := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hh) (Set.toFinite _)
    have f := edges_le_of_map F F (Function.Embedding.refl W) (fun _ _ h => h) R U
      (fun _ h => (Finset.mem_erase.mp h).2)
    rw [Set.coe_toFinset] at f
    exact e.trans f
  rw [hN] at he ⊢
  change t^2*(G.induce P).edgeSet.ncard ≤ (B.induce (↑T : Set W)).edgeSet.ncard at hr
  have ht : 1000*(n+1) ≤ t := hscale
  have hmargin : (t*n)^2 + 50*(12*(t*n)) < t^2*(n^2+1) := by
    nlinarith only [Nat.mul_le_mul_right t ht,ht,Nat.zero_le (t*n)]
  nlinarith only [hmargin,gap,hr,he,hsub]

set_option maxRecDepth 4000 in
/-- Blow up a hypothetical counterexample, keep one matching edge at a fixed
clone, and trim only that clone to the minimum degree permitted by expansion. -/
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H2_R1.H2 := by
  classical
  intro rounding sharp V _ G htf _ hnc ⟨v₀,_⟩ _ hexp ⟨τ,hinv,hτ⟩ _
  by_contra! bad
  let n := Fintype.card V
  let m := 1000*(n+1)
  let t := 2*m
  let W := V × Fin t
  let N := t*n
  let B : SimpleGraph W := G.comap Prod.fst
  have ht : 1000*(n+1) ≤ 2*m := by change m ≤ 2*m; omega
  have htbig : 1000 ≤ t := by dsimp only [t,m]; omega
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hN : Fintype.card W=N := by simp [W,N,n,Nat.mul_comm]
  have hlarge : 1000 ≤ N := htbig.trans (by simpa [N] using Nat.mul_le_mul_left t hn)
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  let a : W := (v₀,i)
  let b : W := (v₀,j)
  have hji : j ≠ i := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hba : b ≠ a := fun e => hji (congrArg Prod.snd e)
  let d := (2*N+23)/25+1
  have hsingle (u : W) : 23+2*N+t ≤ 25*(B.neighborSet u).ncard := by
    have hi : B.IsIndepSet (↑({u} : Finset W) : Set W) := by
      intro x hx y hy hxy
      exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    have hh := core_expansion G hexp t {u} (Finset.singleton_nonempty _) hi
    change 23*#({u} : Finset W)+2*Fintype.card W+t ≤ 25*({x | ∃ y ∈ ({u} : Finset W), B.Adj y x} : Set W).ncard at hh
    rw [Finset.card_singleton,mul_one,hN,neighborhood_singleton B u] at hh
    exact hh
  let σ := τ.prodCongr (Equiv.refl (Fin t))
  have hinv' (v : W) : σ (σ v)=v := Prod.ext (hinv v.1) rfl
  have hadj (v : W) : B.Adj v (σ v) := hτ v.1
  have hsmall : d ≤ #(B.neighborSet a).toFinset := by
    rw [← Set.ncard_eq_toFinset_card']
    have hh := hsingle a
    dsimp [d]; omega
  obtain ⟨K,hmK,hK,hd⟩ := Finset.exists_subsuperset_card_eq
    (show {σ a} ⊆ (B.neighborSet a).toFinset from Finset.singleton_subset_iff.mpr (Set.mem_toFinset.mpr (hadj a)))
    (show #({σ a} : Finset W) ≤ d by simp [d]) hsmall
  let F : SimpleGraph W := {
    Adj := fun u v => B.Adj u v ∧ (u=a → v ∈ K) ∧ (v=a → u ∈ K)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => B.irrefl h.1⟩ }
  have hFB : F ≤ B := fun _ _ h => h.1
  have unchanged {u v : W} (hu : u ≠ a) (hv : v ≠ a) (h : B.Adj u v) : F.Adj u v :=
    ⟨h,fun e => (hu e).elim,fun e => (hv e).elim⟩
  have Fdeg : (F.neighborSet a).ncard=d := by
    have eq : F.neighborSet a = (K : Set W) := by
      ext x
      constructor
      · exact fun h => h.2.1 rfl
      · intro hx
        have hb : x ∈ B.neighborSet a := Set.mem_toFinset.mp (hK hx)
        exact ⟨hb,fun _ => hx,fun e => by subst x; exact (B.irrefl hb).elim⟩
    rw [eq,Set.ncard_coe_finset,hd]
  have hmore (u : W) (hu : u ≠ a) : (F.neighborSet a).ncard < (F.neighborSet u).ncard := by
    have sub : B.neighborSet u ⊆ insert a (F.neighborSet u) := by
      intro x hx
      by_cases e : x=a
      · exact Or.inl e
      · exact Or.inr (unchanged hu e hx)
    have hc := Set.ncard_le_ncard sub (Set.toFinite _)
    have hi := Set.ncard_insert_le a (F.neighborSet u)
    have he := hsingle u
    rw [Fdeg]
    dsimp only [d]; omega
  have hdom : F.neighborSet a ⊆ F.neighborSet b := by
    intro x hx
    have hb : B.Adj a x := hFB hx
    exact unchanged hba (fun e => hb.ne e.symm) (show B.Adj b x from hb)
  have hTF : F.CliqueFree 3 := SimpleGraph.CliqueFree.anti hFB (core_triangle_free G htf t)
  have hncF : ¬F.Colorable 3 := by
    rintro ⟨c⟩
    apply hnc
    exact ⟨SimpleGraph.Coloring.mk (fun v => c (v,j)) (fun {v w} h =>
      c.valid (unchanged (fun e => hji (congrArg Prod.snd e))
        (fun e => hji (congrArg Prod.snd e)) h))⟩
  have hE := edit_expansion B F a (fun hu hv h => unchanged hu hv h)
    (fun J hj hji => (Nat.add_le_add_left (by omega : 49 ≤ t) _).trans (core_expansion G hexp t J hj hji))
    (by rw [Fdeg,hN]; dsimp only [d]; omega)
  have hfM (v : W) : F.Adj v (σ v) := by
    refine ⟨hadj v,?_,?_⟩
    · rintro rfl
      exact hmK (Finset.mem_singleton_self _)
    · intro hv
      have he : σ a=v := hv ▸ hinv' v
      exact he ▸ hmK (Finset.mem_singleton_self _)
  have hdiv : 100 ∣ Fintype.card W := by
    refine ⟨20*(n+1)*n, ?_⟩
    rw [hN]
    dsimp only [N,t,m]
    ring
  have hbad := edit_bad_halves rounding G m (by omega) ht bad F a (fun hu hv h => unchanged hu hv h)
  obtain ⟨S,hs,he⟩ := sharp W F hTF hdiv hncF (by omega)
    ⟨a,b,hba.symm,hdom,by rw [Fdeg,hN],hmore⟩ hE ⟨σ,hinv',hfM⟩ (robust_cycle_cover F hE)
  exact (not_lt_of_ge he) (hbad S hs)

end OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1

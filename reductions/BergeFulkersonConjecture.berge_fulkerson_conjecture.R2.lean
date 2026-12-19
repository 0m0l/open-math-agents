import FormalConjectures.Wikipedia.BergeFulkersonConjecture

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.R2 of The Berge–Fulkerson conjecture (Fulkerson 1971).
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2

open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical

/-- The high-connectivity core: all nontrivial cuts have size at least four.
Singleton shores are excluded because a cubic vertex has cut size three. -/
def H1 : Prop := by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless →
    (∀ S : Finset V, 1 < S.card → S.card+1 < Fintype.card V →
      4 ≤ ((S.product Finset.univ).filter (fun e : V×V => e.2∉S ∧ G.Adj e.1 e.2)).card) →
    ∃ M : Fin 6→G.Subgraph, IsPerfectMatchingCover G 6 2 M

/-- Small-cut surgery lemma. Assuming the statement for strictly smaller
simple bridgeless cubic graphs, a graph with a nontrivial cut of size at most
three has a (possibly different) cut of size at most three on whose two
shores the local two-color edge labels can be constructed.
No agreement between the shores is required; the reduction proves gluing,
including color alignment, by matching parity. -/
def H2 : Prop := by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6→H.Subgraph, IsPerfectMatchingCover H 6 2 M) →
    (∃ S : Finset V, 1 < S.card ∧ S.card+1 < Fintype.card V ∧
      ((S.product Finset.univ).filter (fun e : V×V => e.2∉S ∧ G.Adj e.1 e.2)).card ≤ 3) →
    ∃ S : Finset V, 1 < S.card ∧ S.card+1 < Fintype.card V ∧
      ((S.product Finset.univ).filter (fun e : V×V => e.2∉S ∧ G.Adj e.1 e.2)).card ≤ 3 ∧
      ∀ b : Bool, ∃ L : V→V→Finset (Fin 6),
        (∀ v w, L v w=L w v) ∧
        (∀ v w, (v∈S ↔ b=true) → ¬G.Adj v w → L v w=∅) ∧
        (∀ v w, (v∈S ↔ b=true) → G.Adj v w → (L v w).card=2) ∧
        (∀ v, (v∈S ↔ b=true) → ∀ i : Fin 6, ∃! w, i∈L v w)

open Nat

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  let Labels {V : Type} (G : SimpleGraph V) :=
    {lab : V→V→Finset (Fin 6) //
      (∀ v w, lab v w=lab w v) ∧
      (∀ v w, ¬G.Adj v w → lab v w=∅) ∧
      (∀ v w, G.Adj v w → (lab v w).card=2) ∧
      (∀ v i, ∃! w, i∈lab v w)}

  have labels_iff_cover {V : Type} (G : SimpleGraph V) :
      Nonempty (Labels G) ↔ ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
    classical
    constructor
    · rintro ⟨L⟩
      let M (i : Fin 6) : G.Subgraph := {
        verts := Set.univ
        Adj := fun v w => i∈L.val v w
        adj_sub := by intro v w h; by_contra! hn; rw [L.property.2.1 v w hn] at h; simp at h
        edge_vert := by simp
        symm := ⟨fun v w h => by rw [←L.property.1 v w]; exact h⟩
      }
      refine ⟨M,?_,?_⟩
      · intro i
        rw [Subgraph.isPerfectMatching_iff]
        exact fun v => L.property.2.2.2 v i
      · intro e he
        induction e using Sym2.inductionOn with
        | _ v w =>
          have hg : G.Adj v w := G.mem_edgeSet.mp he
          have eq : (univ.filter fun i : Fin 6 => s(v,w)∈(M i).edgeSet)=L.val v w := by
            ext i
            simp [M]
          rw [eq]
          exact L.property.2.2.1 v w hg
    · rintro ⟨M,hM,hcover⟩
      let L (v w : V) := univ.filter (fun i : Fin 6 => (M i).Adj v w)
      refine ⟨⟨L,?_,?_,?_,?_⟩⟩
      · intro v w
        ext i
        simp only [L,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨(M i).symm.symm v w,(M i).symm.symm w v⟩
      · intro v w h
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h' : (M i).Adj v w := by simpa [L] using hi
        exact h ((M i).adj_sub h')
      · intro v w h
        have h' := hcover s(v,w) (G.mem_edgeSet.mpr h)
        simpa [L] using h'
      · intro v i
        simpa [L] using (Subgraph.isPerfectMatching_iff.mp (hM i) v)

  have even_card_of_involution {A : Type} [Fintype A]
      (f : A→A) (hi : Function.Involutive f) (hn : ∀ a, f a≠a) :
      Even (Fintype.card A) := by
    classical
    let H : SimpleGraph A := {
      Adj := fun a b => f a=b
      symm := ⟨fun a b h => by rw [←h]; exact hi a⟩
      loopless := ⟨hn⟩
    }
    have hpm : (⊤ : H.Subgraph).IsPerfectMatching := by
      rw [Subgraph.isPerfectMatching_iff]
      intro a
      refine ⟨f a,?_,?_⟩
      · simp [H]
      · intro b hb
        simpa [H,eq_comm] using hb
    exact hpm.even_card

  let cut {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
      Finset (V×V) := by
    classical
    exact (S.product univ).filter (fun e => e.2∉S ∧ G.Adj e.1 e.2)

  have mem_cut {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (e : V×V) :
      e∈cut G S ↔ e.1∈S ∧ e.2∉S ∧ G.Adj e.1 e.2 := by
    classical
    simp [cut,and_assoc]

  /- Cubic handshaking gives the parity of the cut size. -/
  have cubic_cut_parity {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (S : Finset V) :
      (cut G S).card % 2 = S.card % 2 := by
    classical
    let E := (S.product univ).filter (fun e : V×V => G.Adj e.1 e.2)
    have hE (e : V×V) : e∈E ↔ e.1∈S ∧ G.Adj e.1 e.2 := by simp [E]
    let e : ↥E ≃ Σ v : ↥S, ↥(G.neighborFinset v.val) := {
      toFun := fun a => ⟨⟨a.val.1,(hE a.val).mp a.property |>.1⟩,
        ⟨a.val.2,by exact (G.mem_neighborFinset _ _).mpr ((hE a.val).mp a.property).2⟩⟩
      invFun := fun a => ⟨(a.1.val,a.2.val),(hE _).mpr
        ⟨a.1.property,(G.mem_neighborFinset _ _).mp a.2.property⟩⟩
      left_inv := by intro a; rfl
      right_inv := by rintro ⟨a,b⟩; rfl
    }
    have hcard := Fintype.card_congr e
    have hecard : E.card=3*S.card := by
      calc
        E.card = ∑ v : ↥S, Fintype.card ↥(G.neighborFinset v.val) := by
          simpa only [Fintype.card_sigma,Fintype.card_coe] using hcard
        _ = ∑ v : ↥S, 3 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Fintype.card_coe,G.card_neighborFinset_eq_degree]
          exact hc v.val
        _ = _ := by simp [mul_comm]
    let T := E.filter (fun a : V×V => a.2∈S)
    let g (a : ↥T) : ↥T := ⟨a.val.swap,by
      have ha := Finset.mem_filter.mp a.property
      have hb := (hE a.val).mp ha.1
      exact Finset.mem_filter.mpr ⟨(hE _).mpr ⟨ha.2,G.symm.symm _ _ hb.2⟩,hb.1⟩⟩
    have hi : Function.Involutive g := by intro a; apply Subtype.ext; rfl
    have hno (a : ↥T) : g a≠a := by
      intro h
      have hv : a.val.2=a.val.1 := congrArg (fun x : ↥T => x.val.1) h
      have ha := ((hE a.val).mp (Finset.mem_filter.mp a.property).1).2
      rw [hv] at ha
      exact G.loopless.irrefl _ ha
    have hT : Even T.card := by simpa using even_card_of_involution g hi hno
    have hcut : E.filter (fun a : V×V => a.2∉S)=cut G S := by
      ext a
      rw [Finset.mem_filter,hE,mem_cut]
      tauto
    have hcadd : T.card+(cut G S).card=E.card := by
      rw [←hcut]
      exact Finset.card_filter_add_card_filter_not (s:=E) (p:=fun a : V×V => a.2∈S)
    obtain ⟨u,hu⟩ := hT
    omega

  /- Every cut port is covered twice, so there are exactly 2k total incidences. -/
  have boundary_total (k : ℕ) (B : Fin 6→Finset (Fin k))
      (hc : ∀ j : Fin k, (univ.filter fun i : Fin 6 => j∈B i).card=2) :
      (∑ i : Fin 6, (B i).card)=2*k := by
    classical
    calc
      _ = ∑ i : Fin 6, ∑ j : Fin k, if j∈B i then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_boole]
        congr
        ext j
        simp
      _ = ∑ j : Fin k, ∑ i : Fin 6, if j∈B i then (1:ℕ) else 0 := Finset.sum_comm
      _ = ∑ j : Fin k, (univ.filter fun i : Fin 6 => j∈B i).card := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_boole _ _
      _ = _ := by simp [hc,mul_comm]

  have two_cut (B : Fin 6→Finset (Fin 2))
      (hp : ∀ i, (B i).card%2=0) : ∀ i, B i=∅ ∨ B i=univ := by
    intro i
    have hle : (B i).card≤2 := by
      simpa using Finset.card_le_univ (B i)
    have h := hp i
    have hh : (B i).card=0 ∨ (B i).card=2 := by omega
    rcases hh with h|h
    · exact Or.inl (Finset.card_eq_zero.mp h)
    · exact Or.inr (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [h]))

  have three_cut (B : Fin 6→Finset (Fin 3))
      (hc : ∀ j : Fin 3, (univ.filter fun i : Fin 6 => j∈B i).card=2)
      (hp : ∀ i, (B i).card%2=1) : ∀ i, (B i).card=1 := by
    intro i
    have hmin (j : Fin 6) : 1≤(B j).card := by have := hp j; omega
    have hs := boundary_total 3 B hc
    have hge : (∑ j ∈ (univ.erase i), 1:ℕ) ≤ ∑ j ∈ (univ.erase i), (B j).card := by
      exact Finset.sum_le_sum (fun j _ => hmin j)
    have hcard : (univ.erase i).card=5 := by simp
    simp only [Finset.sum_const,Nat.smul_one_eq_cast] at hge
    rw [hcard] at hge
    have he := Finset.sum_erase_add (s:=univ) (f:=fun i => (B i).card) (mem_univ i)
    rw [hs] at he
    have hmi := hmin i
    omega

  /- Equality of every fiber multiplicity is exactly equivalence under relabeling colors. -/
  have signature_perm {J : Type} (B C : Fin 6→J)
      (h : ∀ s : J, (univ.filter fun i => B i=s).card=(univ.filter fun i => C i=s).card) :
      ∃ e : Equiv.Perm (Fin 6), ∀ i, C (e i)=B i := by
    classical
    have card_filter (f : Fin 6→J) (s : J) :
        Fintype.card {i // f i=s} = (univ.filter fun i => f i=s).card := by
      let e : {i // f i=s} ≃ ↥(univ.filter fun i => f i=s) := {
        toFun := fun i => ⟨i.val,by simp [i.property]⟩
        invFun := fun i => ⟨i.val,(Finset.mem_filter.mp i.property).2⟩
        left_inv := by intro i; rfl
        right_inv := by intro i; rfl
      }
      exact (Fintype.card_congr e).trans (Fintype.card_coe _)
    let e (s : J) : {i // B i=s} ≃ {i // C i=s} :=
      Fintype.equivOfCardEq (by rw [card_filter,card_filter,h])
    exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

  /- For boundary signatures, all the singleton row multiplicities are forced
  by the column counts and the multiplicities of the nonsingleton rows. -/
  have large_rows_determine {k : ℕ} (B C : Fin 6→Finset (Fin k))
      (hb : ∀ j : Fin k, (univ.filter fun i : Fin 6 => j∈B i).card=2)
      (hc : ∀ j : Fin k, (univ.filter fun i : Fin 6 => j∈C i).card=2)
      (hlarge : ∀ s : Finset (Fin k), s.card≠1 →
        (univ.filter fun i => B i=s).card=(univ.filter fun i => C i=s).card) :
      ∃ e : Equiv.Perm (Fin 6), ∀ i, C (e i)=B i := by
    classical
    apply signature_perm
    intro s
    by_cases h : s.card=1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
      let U := univ.filter (fun T : Finset (Fin k) => j∈T ∧ T.card≠1)
      let V := univ.filter (fun T : Finset (Fin k) => j∈T)
      have he : V=insert {j} U := by
        ext T
        simp only [V,U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
        constructor
        · intro hT
          by_cases h1 : T.card=1
          · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h1
            have e : j=v := Finset.mem_singleton.mp hT
            simp [e]
          · exact Or.inr ⟨hT,h1⟩
        · rintro (rfl|hT)
          · simp
          · exact hT.1
      have hn : ({j}:Finset (Fin k))∉U := by simp [U]
      have hb' := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 6)) V B
      have hc' := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 6)) V C
      have hfb : (univ.filter fun i : Fin 6 => B i∈V).card=2 := by
        simpa [V] using hb j
      have hfc : (univ.filter fun i : Fin 6 => C i∈V).card=2 := by
        simpa [V] using hc j
      rw [hfb,he,Finset.sum_insert hn] at hb'
      rw [hfc,he,Finset.sum_insert hn] at hc'
      have hsum : (∑ T ∈ U, (univ.filter fun i : Fin 6 => B i=T).card) =
          ∑ T ∈ U, (univ.filter fun i : Fin 6 => C i=T).card := by
        apply Finset.sum_congr rfl
        intro T hT
        exact hlarge T ((Finset.mem_filter.mp hT).2.2)
      have heq : (univ.filter fun i => B i={j}).card=(univ.filter fun i => C i={j}).card := by omega
      convert heq using 1 <;> congr
    · convert hlarge s h using 1 <;> congr

  let HalfLabels {V : Type} (G : SimpleGraph V) (S : Set V) :=
    {lab : V→V→Finset (Fin 6) //
      (∀ v w, lab v w=lab w v) ∧
      (∀ v w, v∈S → ¬G.Adj v w → lab v w=∅) ∧
      (∀ v w, v∈S → G.Adj v w → (lab v w).card=2) ∧
      (∀ v∈S, ∀ i, ∃! w, i∈lab v w)}

  /- Gluing half-covers after matching their crossing colors with one permutation. -/
  have glue_halves {V : Type} (G : SimpleGraph V) (S : Set V)
      (A : HalfLabels G S) (B : HalfLabels G Sᶜ)
      (e : Equiv.Perm (Fin 6))
      (hcross : ∀ v∈S, ∀ w∉S, ∀ i, i∈A.val v w ↔ e i∈B.val v w) :
      Nonempty (Labels G) := by
    classical
    let R (v w : V) := (B.val v w).map e.symm.toEmbedding
    have hR (v w : V) (i : Fin 6) : i∈R v w ↔ e i∈B.val v w := by
      simp [R,Finset.mem_map_equiv]
    have hcrossEq (v w : V) (hv : v∈S) (hw : w∉S) : A.val v w=R v w := by
      ext i
      exact (hcross v hv w hw i).trans (hR v w i).symm
    let L (v w : V) := if v∈S then A.val v w else R v w
    refine ⟨⟨L,?_,?_,?_,?_⟩⟩
    · intro v w
      by_cases hv : v∈S <;> by_cases hw : w∈S
      · simp [L,hv,hw,A.property.1 v w]
      · simp only [L,if_pos hv,if_neg hw]
        rw [hcrossEq v w hv hw]
        simp [R,B.property.1 v w]
      · simp only [L,if_neg hv,if_pos hw]
        rw [hcrossEq w v hw hv]
        simp [R,B.property.1 v w]
      · simp [L,hv,hw,R,B.property.1 v w]
    · intro v w hg
      by_cases hv : v∈S
      · simp [L,hv,A.property.2.1 v w hv hg]
      · simp [L,hv,R,B.property.2.1 v w hv hg]
    · intro v w hg
      by_cases hv : v∈S
      · simp [L,hv,A.property.2.2.1 v w hv hg]
      · simp [L,hv,R,B.property.2.2.1 v w hv hg]
    · intro v i
      by_cases hv : v∈S
      · simpa [L,hv] using A.property.2.2.2 v hv i
      · simpa [L,hv,hR] using B.property.2.2.2 v hv (e i)

  /- A half-cover alone already enforces the matching parity law along its cut. -/
  have half_cut_parity {V : Type} [Fintype V] (G : SimpleGraph V)
      (S : Finset V) (A : HalfLabels G (S:Set V)) (i : Fin 6) :
      ((cut G S).filter (fun e : V×V => i∈A.val e.1 e.2)).card%2=S.card%2 := by
    classical
    let f (v : V) := if hv : v∈S then Classical.choose (A.property.2.2.2 v hv i) else v
    have hf (v : V) (hv : v∈S) : i∈A.val v (f v) := by
      rw [show f v=Classical.choose (A.property.2.2.2 v hv i) by simp [f,hv]]
      exact (Classical.choose_spec (A.property.2.2.2 v hv i)).1
    have huniq (v w : V) (hv : v∈S) (h : i∈A.val v w) : w=f v := by
      rw [show f v=Classical.choose (A.property.2.2.2 v hv i) by simp [f,hv]]
      exact (Classical.choose_spec (A.property.2.2.2 v hv i)).2 w h
    have hinv (v : V) (hv : v∈S) (hw : f v∈S) : f (f v)=v := by
      apply Eq.symm
      apply huniq _ _ hw
      rw [A.property.1]
      exact hf v hv
    have hadj (v w : V) (hv : v∈S) (h : i∈A.val v w) : G.Adj v w := by
      by_contra! h'
      rw [A.property.2.1 v w hv h'] at h
      simp at h
    have hne (v : V) (hv : v∈S) : f v≠v := by
      intro h
      have he := hadj v (f v) hv (hf v hv)
      rw [h] at he
      exact G.loopless.irrefl v he
    let T := S.filter (fun v => f v∈S)
    let U := S.filter (fun v => f v∉S)
    have hT : Even T.card := by
      let g (v : ↥T) : ↥T := ⟨f v.val,by
        have hv := Finset.mem_filter.mp v.property
        exact Finset.mem_filter.mpr ⟨hv.2,by rw [hinv v.val hv.1 hv.2]; exact hv.1⟩⟩
      have hgi : Function.Involutive g := by
        intro v
        have hv := Finset.mem_filter.mp v.property
        apply Subtype.ext
        exact hinv v.val hv.1 hv.2
      have hgn (v : ↥T) : g v≠v := fun e => hne v.val (Finset.mem_filter.mp v.property).1 (congrArg Subtype.val e)
      simpa using even_card_of_involution g hgi hgn
    have hcard : T.card+U.card=S.card := Finset.card_filter_add_card_filter_not (s:=S) (p:=fun v => f v∈S)
    have himg : (cut G S).filter (fun e : V×V => i∈A.val e.1 e.2) =
        U.image (fun v => (v,f v)) := by
      ext e
      rcases e with ⟨a,b⟩
      simp only [Finset.mem_filter,mem_cut,Finset.mem_image,U,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha,hb,_⟩,hab⟩
        have h := huniq a b ha hab
        exact ⟨a,⟨ha,by rw [←h]; exact hb⟩,rfl,h.symm⟩
      · rintro ⟨v,⟨hv,hvf⟩,rfl,rfl⟩
        exact ⟨⟨hv,hvf,hadj v (f v) hv (hf v hv)⟩,hf v hv⟩
    rw [himg,Finset.card_image_of_injective _ (fun x y e => congrArg Prod.fst e)]
    obtain ⟨j,hj⟩ := hT
    omega

  have two_align (A B : Fin 6→Finset (Fin 2))
      (ha : ∀ j : Fin 2, (univ.filter fun i : Fin 6 => j∈A i).card=2)
      (hb : ∀ j : Fin 2, (univ.filter fun i : Fin 6 => j∈B i).card=2)
      (hpa : ∀ i, (A i).card%2=0) (hpb : ∀ i, (B i).card%2=0) :
      ∃ e : Equiv.Perm (Fin 6), ∀ i, B (e i)=A i := by
    classical
    have hne : (∅:Finset (Fin 2))≠univ := by decide
    have ha' := two_cut A hpa
    have hb' := two_cut B hpb
    have full (C : Fin 6→Finset (Fin 2))
        (hc : ∀ i, C i=∅ ∨ C i=univ)
        (hcol : ∀ j : Fin 2, (univ.filter fun i : Fin 6 => j∈C i).card=2) :
        (univ.filter fun i => C i=univ).card=2 := by
      have he : (univ.filter fun i : Fin 6 => C i=univ)=
          univ.filter (fun i : Fin 6 => (0:Fin 2)∈C i) := by
        ext i
        rcases hc i with h|h <;> simp [h,hne,Ne.symm hne]
      rw [he]
      exact hcol 0
    have empty (C : Fin 6→Finset (Fin 2))
        (hc : ∀ i, C i=∅ ∨ C i=univ)
        (hcol : ∀ j : Fin 2, (univ.filter fun i : Fin 6 => j∈C i).card=2) :
        (univ.filter fun i => C i=∅).card=4 := by
      have he : (univ.filter fun i : Fin 6 => C i≠univ)=univ.filter (fun i : Fin 6 => C i=∅) := by
        ext i
        rcases hc i with h|h <;> simp [h,hne,Ne.symm hne]
      have he' := Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin 6))) (p:=fun i=>C i=univ)
      rw [full C hc hcol,he] at he'
      simp at he'
      omega
    apply signature_perm
    intro T
    by_cases ht : T=univ
    · subst T
      have e := (full A ha' ha).trans (full B hb' hb).symm
      convert e using 1 <;> congr
    by_cases ht' : T=∅
    · subst T
      have e := (empty A ha' ha).trans (empty B hb' hb).symm
      convert e using 1 <;> congr
    have eA : (univ.filter fun i : Fin 6 => A i=T)=∅ := by
      ext i
      rcases ha' i with h|h <;> simp [h,ht,ht',eq_comm]
    have eB : (univ.filter fun i : Fin 6 => B i=T)=∅ := by
      ext i
      rcases hb' i with h|h <;> simp [h,ht,ht',eq_comm]
    have e : (univ.filter fun i : Fin 6 => A i=T).card=
        (univ.filter fun i : Fin 6 => B i=T).card := by rw [eA,eB]
    convert e using 1 <;> congr

  have three_align (A B : Fin 6→Finset (Fin 3))
      (ha : ∀ j : Fin 3, (univ.filter fun i : Fin 6 => j∈A i).card=2)
      (hb : ∀ j : Fin 3, (univ.filter fun i : Fin 6 => j∈B i).card=2)
      (hpa : ∀ i, (A i).card%2=1) (hpb : ∀ i, (B i).card%2=1) :
      ∃ e : Equiv.Perm (Fin 6), ∀ i, B (e i)=A i := by
    classical
    have ha' := three_cut A ha hpa
    have hb' := three_cut B hb hpb
    apply large_rows_determine A B ha hb
    intro T hT
    have hA : (univ.filter fun i : Fin 6 => A i=T)=∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro e
      exact hT (e ▸ ha' i)
    have hB : (univ.filter fun i : Fin 6 => B i=T)=∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro e
      exact hT (e ▸ hb' i)
    have e : (univ.filter fun i : Fin 6 => A i=T).card=
        (univ.filter fun i : Fin 6 => B i=T).card := by rw [hA,hB]
    convert e using 1 <;> congr

  let halfRows {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)
      (S : Finset V) (A : HalfLabels G (S:Set V)) (f : Fin k ≃ ↥(cut G S)) :
      Fin 6→Finset (Fin k) := by
    classical
    exact fun i => univ.filter (fun j : Fin k => i∈A.val (f j).val.1 (f j).val.2)

  have halfRows_cols {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)
      (S : Finset V) (A : HalfLabels G (S:Set V)) (f : Fin k ≃ ↥(cut G S)) :
      ∀ j : Fin k, (univ.filter fun i : Fin 6 => j∈halfRows G S A f i).card=2 := by
    classical
    intro j
    have he := (mem_cut G S (f j).val).mp (f j).property
    have eq : (univ.filter fun i : Fin 6 => j∈halfRows G S A f i)=A.val (f j).val.1 (f j).val.2 := by
      ext i
      simp [halfRows]
    rw [eq]
    exact A.property.2.2.1 _ _ he.1 he.2.2

  have halfRows_parity {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)
      (S : Finset V) (A : HalfLabels G (S:Set V)) (f : Fin k ≃ ↥(cut G S)) :
      ∀ i : Fin 6, (halfRows G S A f i).card%2=S.card%2 := by
    classical
    intro i
    have he : ((halfRows G S A f i).image (fun j => (f j).val)) =
        (cut G S).filter (fun a : V×V => i∈A.val a.1 a.2) := by
      ext a
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨(f j).property,by simpa [halfRows] using hj⟩
      · intro h
        obtain ⟨ha,hd⟩ := Finset.mem_filter.mp h
        refine Finset.mem_image.mpr ⟨f.symm ⟨a,ha⟩,?_,?_⟩
        · simp [halfRows,hd]
        · simp
    have hc : (halfRows G S A f i).card=((cut G S).filter (fun a : V×V => i∈A.val a.1 a.2)).card := by
      rw [←he,Finset.card_image_of_injective _]
      exact fun a b h => f.injective (Subtype.ext h)
    rw [hc,half_cut_parity G S A i]

  let swapCut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (S : Finset V) : ↥(cut G S) ≃ ↥(cut G Sᶜ) := by
    classical
    refine {
      toFun := fun a => ⟨a.val.swap,?_⟩
      invFun := fun a => ⟨a.val.swap,?_⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl
    }
    · have ha := (mem_cut G S a.val).mp a.property
      apply (mem_cut G Sᶜ _).mpr
      exact ⟨by simpa using ha.2.1,by simpa using ha.1,G.symm.symm _ _ ha.2.2⟩
    · have ha := (mem_cut G Sᶜ a.val).mp a.property
      apply (mem_cut G S _).mpr
      exact ⟨by simpa using ha.2.1,by simpa using ha.1,G.symm.symm _ _ ha.2.2⟩

  /- Any two cut-compatible half-covers on a cubic graph can be glued.
  The only input about the cut size is the finite row alignment principle. -/
  have glue_with_alignment {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (S : Finset V)
      (A : HalfLabels G (S:Set V)) (B : HalfLabels G (S:Set V)ᶜ)
      (k : ℕ) (hk : (cut G S).card=k)
      (align : ∀ X Y : Fin 6→Finset (Fin k),
        (∀ j : Fin k, (univ.filter fun i : Fin 6 => j∈X i).card=2) →
        (∀ j : Fin k, (univ.filter fun i : Fin 6 => j∈Y i).card=2) →
        (∀ i, (X i).card%2=k%2) → (∀ i, (Y i).card%2=k%2) →
        ∃ e : Equiv.Perm (Fin 6), ∀ i, Y (e i)=X i) :
      ∃ M : Fin 6→G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
    classical
    let f : Fin k ≃ ↥(cut G S) := Fintype.equivOfCardEq (by simp [hk])
    let g := f.trans (swapCut G S)
    let B' : HalfLabels G ((Sᶜ:Finset V):Set V) :=
      ⟨B.val,B.property.1,
        (by intro v w hv hn; exact B.property.2.1 v w (by simpa using hv) hn),
        (by intro v w hv hn; exact B.property.2.2.1 v w (by simpa using hv) hn),
        (by intro v hv i; exact B.property.2.2.2 v (by simpa using hv) i)⟩
    have hB (v w : V) : B'.val v w=B.val v w := rfl
    let X := halfRows G S A f
    let Y := halfRows G Sᶜ B' g
    have hX := halfRows_cols G S A f
    have hY := halfRows_cols G Sᶜ B' g
    have hPa (i : Fin 6) : (X i).card%2=k%2 := by
      rw [halfRows_parity G S A f i,←cubic_cut_parity G hc S,hk]
    have hk' : (cut G Sᶜ).card=k := by
      have heq := Fintype.card_congr (swapCut G S)
      simpa [hk] using heq.symm
    have hPb (i : Fin 6) : (Y i).card%2=k%2 := by
      rw [halfRows_parity G Sᶜ B' g i,←cubic_cut_parity G hc Sᶜ,hk']
    obtain ⟨e,he⟩ := align X Y hX hY hPa hPb
    apply (labels_iff_cover G).mp
    apply glue_halves G (S:Set V) A B e
    intro v hv w hw i
    by_cases hg : G.Adj v w
    · have hm : (v,w)∈cut G S := (mem_cut _ _ _).mpr ⟨hv,hw,hg⟩
      let j := f.symm ⟨(v,w),hm⟩
      have hfj : (f j).val=(v,w) := by simp [j]
      have hgj : (g j).val=(w,v) := by simp [g,swapCut,hfj]
      have hx : j∈X i ↔ i∈A.val v w := by simp [X,halfRows,hfj]
      have hy : j∈Y (e i) ↔ e i∈B.val v w := by
        simp [Y,halfRows,hgj,hB,B.property.1 w v]
      rw [he i] at hy
      exact hx.symm.trans hy
    · rw [A.property.2.1 v w hv hg,B.property.1 v w,B.property.2.1 w v hw (fun h => hg (G.symm.symm _ _ h))]
      simp

  have glue_two_cut {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (S : Finset V)
      (A : HalfLabels G (S:Set V)) (B : HalfLabels G (S:Set V)ᶜ)
      (hk : (cut G S).card=2) :
      ∃ M : Fin 6→G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
    apply glue_with_alignment G hc S A B 2 hk
    exact two_align

  have glue_three_cut {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (S : Finset V)
      (A : HalfLabels G (S:Set V)) (B : HalfLabels G (S:Set V)ᶜ)
      (hk : (cut G S).card=3) :
      ∃ M : Fin 6→G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
    apply glue_with_alignment G hc S A B 3 hk
    exact three_align

  have zero_align (A B : Fin 6→Finset (Fin 0))
      (_ha : ∀ j : Fin 0, (univ.filter fun i : Fin 6 => j∈A i).card=2)
      (_hb : ∀ j : Fin 0, (univ.filter fun i : Fin 6 => j∈B i).card=2)
      (_hpa : ∀ i, (A i).card%2=0) (_hpb : ∀ i, (B i).card%2=0) :
      ∃ e : Equiv.Perm (Fin 6), ∀ i, B (e i)=A i := by
    refine ⟨Equiv.refl _,?_⟩
    intro i
    ext j
    exact Fin.elim0 j

  have one_align (A B : Fin 6→Finset (Fin 1))
      (ha : ∀ j : Fin 1, (univ.filter fun i : Fin 6 => j∈A i).card=2)
      (_hb : ∀ j : Fin 1, (univ.filter fun i : Fin 6 => j∈B i).card=2)
      (hpa : ∀ i, (A i).card%2=1) (_hpb : ∀ i, (B i).card%2=1) :
      ∃ e : Equiv.Perm (Fin 6), ∀ i, B (e i)=A i := by
    have hall (i : Fin 6) : A i=univ := by
      have hle : (A i).card≤1 := by simpa using Finset.card_le_univ (A i)
      have h := hpa i
      have hcard : (A i).card=1 := by omega
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
    have e : (univ.filter fun i : Fin 6 => (0:Fin 1)∈A i)=univ := by
      ext i
      simp [hall]
    have h := ha 0
    rw [e] at h
    norm_num at h

  have all : ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V=n →
      IsCubic G → G.IsBridgeless → ∃ M : Fin 6→G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ hcard hc hb
      have hi : ∀ {W : Type} [Fintype W] [DecidableEq W]
          (H : SimpleGraph W) [DecidableRel H.Adj],
          Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
          ∃ M : Fin 6→H.Subgraph, IsPerfectMatchingCover H 6 2 M := by
        intro W _ _ H _ hlt hC hB
        exact ih (Fintype.card W) (by omega) H rfl hC hB
      by_cases hs : ∃ S : Finset V, 1 < S.card ∧ S.card+1 < Fintype.card V ∧ (cut G S).card≤3
      · obtain ⟨S,hS1,hS2,hcut,hhalves⟩ := h2 G hc hb hi (by
          obtain ⟨T,hT1,hT2,hTcut⟩ := hs
          refine ⟨T,hT1,hT2,?_⟩
          dsimp [cut] at hTcut
          convert hTcut using 1 <;> congr)
        have hk : (cut G S).card≤3 := by
          dsimp [cut]
          convert hcut using 1 <;> congr
        obtain ⟨a,ha,ha0,ha1,ha2⟩ := hhalves true
        obtain ⟨b,hb,hb0,hb1,hb2⟩ := hhalves false
        let A : HalfLabels G (S:Set V) :=
          ⟨a,ha,fun v w hv => ha0 v w (by simpa using hv),
            fun v w hv => ha1 v w (by simpa using hv),fun v hv => ha2 v (by simpa using hv)⟩
        let B : HalfLabels G (S:Set V)ᶜ :=
          ⟨b,hb,fun v w hv => hb0 v w (by simpa using hv),
            fun v w hv => hb1 v w (by simpa using hv),fun v hv => hb2 v (by simpa using hv)⟩
        rcases (show (cut G S).card=0 ∨ (cut G S).card=1 ∨ (cut G S).card=2 ∨ (cut G S).card=3 by omega) with hk0|hk1|hk2|hk3
        · exact glue_with_alignment G hc S A B 0 hk0 zero_align
        · exact glue_with_alignment G hc S A B 1 hk1 one_align
        · exact glue_two_cut G hc S A B hk2
        · exact glue_three_cut G hc S A B hk3
      · apply h1 G hc hb
        intro S hs1 hs2
        have hge : 4≤(cut G S).card := by
          by_contra! hlt
          exact hs ⟨S,hs1,hs2,by omega⟩
        dsimp [cut] at hge
        convert hge using 1 <;> congr
  intro V _ _ G _ hc hb
  exact all (Fintype.card V) G rfl hc hb

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2

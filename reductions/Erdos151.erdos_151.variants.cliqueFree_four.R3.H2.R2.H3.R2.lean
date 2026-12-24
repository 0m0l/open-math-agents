import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2

/-!
# Exchange obstructions for complements of clique transversals

Credit: @ihor-sokoliuk

Fix a set B just two vertices short of the target. A candidate x outside
B is a vertex for which B together with x contains no nontrivial maximal
clique. If the target fails, all candidates are pairwise adjacent.
Three candidates force an induced 3-sun. Otherwise every threshold
witness for a supported edge has exactly two candidates when its two
endpoints are removed. The resulting obstruction gives additional
contacts between the base and external supports of its triangles.

The hypotheses retain the ambient assumptions from the parent reduction
at https://github.com/lefttosolve2/open-math-agents/pull/171823
-/

open SimpleGraph Finset Erdos151
open scoped Classical
namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2_H3_R2

variable {n : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
variable {p q r : Fin n}

/-- In a graph without a four-clique every triangle is maximal. -/
private theorem triangle_big (h4 : G.CliqueFree 4)
    (hpq : G.Adj p q) (hpr : G.Adj p r) (hqr : G.Adj q r) :
    G.IsBigMaximalClique {p,q,r} := by
  have ht : G.IsNClique 3 {p,q,r} := is3Clique_triple_iff.mpr ⟨hpq,hpr,hqr⟩
  refine ⟨⟨ht.1,?_⟩,by rw [ht.card_eq]; decide⟩
  intro T hT hsub x hx
  by_contra hn
  apply h4 (insert x {p,q,r})
  apply ht.insert
  intro y hy
  exact hT hx (hsub hy) (fun e => hn (e ▸ hy))

private theorem no_four (h4 : G.CliqueFree 4)
    (hpq : G.Adj p q) (hpr : G.Adj p r) (hqr : G.Adj q r)
    {x : Fin n} (hpx : G.Adj p x) (hqx : G.Adj q x) : ¬ G.Adj r x := by
  intro hrx
  have ht : G.IsNClique 3 {p,q,r} := is3Clique_triple_iff.mpr ⟨hpq,hpr,hqr⟩
  apply h4 (insert x {p,q,r})
  apply ht.insert
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact hpx.symm
  · exact hqx.symm
  · exact hrx.symm

/-- An edge joining two candidates must be supported inside B whenever
it is supported anywhere. -/
theorem forced_pair
    (bad : ¬ ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ H n ≤ W.card)
    (hb : B.card + 2 = H n)
    (hp : p ∉ B ∧ G.IsCliqueTransversal (insert p B)ᶜ)
    (hq : q ∉ B ∧ G.IsCliqueTransversal (insert q B)ᶜ) (hne : p ≠ q) :
    G.Adj p q ∧ ((∃ z, G.Adj p z ∧ G.Adj q z) → ∃ z ∈ B, G.Adj p z ∧ G.Adj q z) := by
  have no : ¬ G.IsCliqueTransversal (insert p (insert q B))ᶜ := by
    intro h
    apply bad
    refine ⟨_,h,?_⟩
    rw [card_insert_of_notMem (by simp [hp.1,hne]),card_insert_of_notMem hq.1]
    omega
  unfold IsCliqueTransversal at no
  push Not at no
  obtain ⟨T,hT,miss⟩ := no
  have hs (x : Fin n) (hx : x ∈ T) : x = p ∨ x = q ∨ x ∈ B := by
    simpa only [mem_compl,not_not,mem_insert] using miss x hx
  have pt : p ∈ T := by
    obtain ⟨x,hx,hout⟩ := hq.2 T hT
    rcases hs x hx with he|h
    · exact he ▸ hx
    exact False.elim (mem_compl.mp hout (mem_insert.mpr h))
  have qt : q ∈ T := by
    obtain ⟨x,hx,hout⟩ := hp.2 T hT
    rcases hs x hx with he|he|he
    · exact False.elim (mem_compl.mp hout (mem_insert.mpr (Or.inl he)))
    · exact he ▸ hx
    exact False.elim (mem_compl.mp hout (mem_insert.mpr (Or.inr he)))
  have hpq := hT.1.1 pt qt hne
  refine ⟨hpq,?_⟩
  rintro ⟨z,hpz,hqz⟩
  have extra : ∃ x ∈ T, x ≠ p ∧ x ≠ q := by
    by_contra! nox
    have htri : G.IsNClique 3 {p,q,z} := is3Clique_triple_iff.mpr ⟨hpq,hpz,hqz⟩
    have ht : T ⊆ {p,q,z} := by
      intro y hy
      by_cases e : y = p
      · simp [e]
      simp [nox y hy e]
    have zt : z ∈ T := hT.1.le_of_ge htri.1 ht (by simp)
    exact hqz.ne (nox z zt hpz.ne.symm).symm
  obtain ⟨x,hx,hxp,hxq⟩ := extra
  exact ⟨x,((hs x hx).resolve_left hxp).resolve_left hxq,
    hT.1.1 pt hx hxp.symm,hT.1.1 qt hx hxq.symm⟩

private theorem separated (h4 : G.CliqueFree 4)
    (hp : G.IsCliqueTransversal (insert p B)ᶜ) {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (hpx : G.Adj p x) (hpy : G.Adj p y) :
    ¬ G.Adj x y := by
  intro hxy
  obtain ⟨z,hz,hn⟩ := hp _ (triangle_big h4 hpx hpy hxy)
  apply mem_compl.mp hn
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> simp [hx,hy]

/-- Three candidates force a triangle with three independent private
witnesses. The six vertices induce a 3-sun. -/
theorem exchange_sun
    (h4 : G.CliqueFree 4)
    (bad : ¬ ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ H n ≤ W.card)
    (hb : B.card + 2 = H n)
    (hp : p ∉ B ∧ G.IsCliqueTransversal (insert p B)ᶜ)
    (hq : q ∉ B ∧ G.IsCliqueTransversal (insert q B)ᶜ)
    (hr : r ∉ B ∧ G.IsCliqueTransversal (insert r B)ᶜ)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    G.Adj p q ∧ G.Adj p r ∧ G.Adj q r ∧
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B,
      G.Adj p x ∧ G.Adj q x ∧ ¬ G.Adj r x ∧
      G.Adj p y ∧ G.Adj r y ∧ ¬ G.Adj q y ∧
      G.Adj q z ∧ G.Adj r z ∧ ¬ G.Adj p z ∧
      ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  obtain ⟨pq,ax⟩ := forced_pair bad hb hp hq hpq
  obtain ⟨pr,ay⟩ := forced_pair bad hb hp hr hpr
  obtain ⟨qr,az⟩ := forced_pair bad hb hq hr hqr
  obtain ⟨x,hx,px,qx⟩ := ax ⟨r,pr,qr⟩
  obtain ⟨y,hy,py,ry⟩ := ay ⟨q,pq,qr.symm⟩
  obtain ⟨z,hz,qz,rz⟩ := az ⟨p,pq.symm,pr.symm⟩
  exact ⟨pq,pr,qr,x,hx,y,hy,z,hz,px,qx,no_four h4 pq pr qr px qx,
    py,ry,no_four h4 pr pq qr.symm py ry,qz,rz,no_four h4 qr pq.symm pr.symm qz rz,
    separated h4 hp.2 hx hy px py,separated h4 hq.2 hx hz qx qz,
    separated h4 hr.2 hy hz ry rz⟩

/-- A threshold witness from deleting a supported edge supplies two
candidates at a common base. -/
theorem two_candidates
    (hpq : G.Adj p q) {W : Finset (Fin n)} (hw : W.card = H n)
    (hp : p ∈ W) (hq : q ∈ W) (hpu : G.IsCliqueTransversal (W.erase p)ᶜ)
    (hqv : G.IsCliqueTransversal (W.erase q)ᶜ) :
    ∃ B : Finset (Fin n), B.card + 2 = H n ∧
      (p ∉ B ∧ G.IsCliqueTransversal (insert p B)ᶜ) ∧
      (q ∉ B ∧ G.IsCliqueTransversal (insert q B)ᶜ) ∧ W = insert p (insert q B) := by
  let B := (W.erase p).erase q
  have hb : q ∈ W.erase p := mem_erase.mpr ⟨hpq.ne.symm,hq⟩
  have hq' : insert q B = W.erase p := insert_erase hb
  have hp' : insert p B = W.erase q := by
    unfold B
    rw [erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨hpq.ne,hp⟩)
  refine ⟨B,?_,⟨by simp [B],by rwa [hp']⟩,⟨by simp [B],by rwa [hq']⟩,?_⟩
  · have hpos := Finset.card_pos.mpr ⟨q,hb⟩
    unfold B
    rw [card_erase_of_mem hb,card_erase_of_mem hp]
    rw [card_erase_of_mem hp] at hpos
    omega
  · rw [hq',insert_erase hp]

/-- Any edge lying inside the complement of a transversal has an outside
common neighbor. This does not require the four-clique assumption. -/
theorem external_support
    (free : G.IsCliqueTransversal Bᶜ) (hp : p ∈ B) (hq : q ∈ B) (hpq : G.Adj p q) :
    ∃ x ∉ B, G.Adj p x ∧ G.Adj q x := by
  have hc : G.IsClique (↑({p,q} : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => hpq
  obtain ⟨T,hs,hT⟩ := @Finite.exists_le_maximal _ _ _
    (fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))) {p,q} hc
  have hcard : 2 ≤ T.card := by
    have := card_le_card hs
    simpa [hpq.ne] using this
  obtain ⟨x,hx,hout⟩ := free T ⟨hT,hcard⟩
  have hxb := mem_compl.mp hout
  exact ⟨x,hxb,hT.1 (hs (by simp : p ∈ ({p,q} : Finset (Fin n)))) hx
    (fun e => hxb (e ▸ hp)),hT.1 (hs (by simp : q ∈ ({p,q} : Finset (Fin n)))) hx
    (fun e => hxb (e ▸ hq))⟩

/-- If x is blocked over B but adjacent to an outside candidate p, its
blocker contains a vertex in B missing p. -/
theorem blocker_contact (hp : p ∉ B ∧ G.IsCliqueTransversal (insert p B)ᶜ)
    {x : Fin n} (blocked : ¬ G.IsCliqueTransversal (insert x B)ᶜ) (hpx : G.Adj p x) :
    ∃ y ∈ B, G.Adj x y ∧ ¬ G.Adj p y := by
  unfold IsCliqueTransversal at blocked
  push Not at blocked
  obtain ⟨T,hT,hsub⟩ := blocked
  have ht (y) (hy : y ∈ T) : y = x ∨ y ∈ B := by
    simpa only [mem_compl,not_not,mem_insert] using hsub y hy
  have xt : x ∈ T := by
    obtain ⟨z,hz,hout⟩ := hp.2 T hT
    rcases ht z hz with e|h
    · exact e ▸ hz
    exact False.elim (mem_compl.mp hout (mem_insert_of_mem h))
  by_contra! no
  have ext : G.IsClique (↑(insert p T) : Set (Fin n)) := by
    rw [coe_insert,isClique_insert]
    refine ⟨hT.1.1,fun y hy _ => ?_⟩
    by_cases e : y = x
    · exact e.symm ▸ hpx
    exact no y ((ht y hy).resolve_left e) (hT.1.1 xt hy (Ne.symm e))
  have pt := hT.1.le_of_ge ext (subset_insert p T) (mem_insert_self p T)
  exact hp.1 ((ht p pt).resolve_left hpx.ne)

/-- Any shared neighbor z inside a deletion witness has an external
support on each spoke. -/
theorem spoke_support {W : Finset (Fin n)}
    (dfree : (G \ edge p q).IsCliqueTransversal Wᶜ)
    (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W)
    (hpr : G.Adj p r) (hqr : G.Adj q r) :
    (∃ x ∉ W, G.Adj p x ∧ G.Adj r x) ∧ (∃ y ∉ W, G.Adj q y ∧ G.Adj r y) := by
  have h1 : (G \ edge p q).Adj p r := by
    refine ⟨hpr,?_⟩
    rw [edge_adj]
    simp [hpr.ne.symm,hqr.ne.symm]
  have h2 : (G \ edge p q).Adj q r := by
    refine ⟨hqr,?_⟩
    rw [edge_adj]
    simp [hpr.ne.symm,hqr.ne.symm]
  obtain ⟨x,hx,px,rx⟩ := external_support dfree hp hr h1
  obtain ⟨y,hy,qy,ry⟩ := external_support dfree hq hr h2
  exact ⟨⟨x,hx,px.1,rx.1⟩,y,hy,qy.1,ry.1⟩

/-- There is a 3-sun whose central triangle consists of candidates
over a common base, with all three private witnesses inside the base. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (G.neighborFinset v).card < H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      let L := G.induce (↑(S.filter (G.Adj v)) : Set (Fin n))
      ∃ C : L.ConnectedComponent, ¬ ∃ (side : ↥(S.filter (G.Adj v)) → Bool)
        (a b : ↥(S.filter (G.Adj v))), ∀ x y, L.Adj x y →
          L.connectedComponentMk x = C → side x = side y →
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ P Q : Finset (Fin n), P.Nonempty → Q.Nonempty → Disjoint P Q →
      (∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) →
      let s := (P ∪ Q)ᶜ.card
      min (H P.card) (H Q.card)+2 ≤ s ∧ n ≤ s*H n ∧
      4*(P.card*Q.card) ≤ s*(H n-1)^2 ∧ (7 ≤ H n → 4 ≤ s)) →
    (∀ u v : Fin n, G.Adj u v → (∃ z, G.Adj u z ∧ G.Adj v z) →
      ∃ W : Finset (Fin n), W.card=H n ∧ u∈W ∧ v∈W ∧
        (∃ z ∈ W, G.Adj u z ∧ G.Adj v z) ∧ (G \ edge u v).IsCliqueTransversal Wᶜ ∧
        G.IsCliqueTransversal (W.erase u)ᶜ ∧ G.IsCliqueTransversal (W.erase v)ᶜ) →
    (∃ (B : Finset (Fin n)) (p q r : Fin n), B.card + 2 = H n ∧
      (∀ w ∈ ({p,q,r} : Finset (Fin n)), w ∉ B ∧ G.IsCliqueTransversal (insert w B)ᶜ) ∧
      G.Adj p q ∧ G.Adj p r ∧ G.Adj q r ∧
      ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B,
        G.Adj p x ∧ G.Adj q x ∧ ¬ G.Adj r x ∧
        G.Adj p y ∧ G.Adj r y ∧ ¬ G.Adj q y ∧
        G.Adj q z ∧ G.Adj r z ∧ ¬ G.Adj p z ∧
        ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ H n ≤ W.card

/-- Every supported edge admits a deletion witness where no outside
vertex extends the base. Each internal triangle has an external support
on each spoke, with a second contact in the base missing that endpoint. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (G.neighborFinset v).card < H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      let L := G.induce (↑(S.filter (G.Adj v)) : Set (Fin n))
      ∃ C : L.ConnectedComponent, ¬ ∃ (side : ↥(S.filter (G.Adj v)) → Bool)
        (a b : ↥(S.filter (G.Adj v))), ∀ x y, L.Adj x y →
          L.connectedComponentMk x = C → side x = side y →
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ P Q : Finset (Fin n), P.Nonempty → Q.Nonempty → Disjoint P Q →
      (∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) →
      let s := (P ∪ Q)ᶜ.card
      min (H P.card) (H Q.card)+2 ≤ s ∧ n ≤ s*H n ∧
      4*(P.card*Q.card) ≤ s*(H n-1)^2 ∧ (7 ≤ H n → 4 ≤ s)) →
    (∀ u v : Fin n, G.Adj u v → (∃ z, G.Adj u z ∧ G.Adj v z) →
      ∃ W : Finset (Fin n), W.card=H n ∧ u∈W ∧ v∈W ∧
        (∃ z ∈ W, G.Adj u z ∧ G.Adj v z) ∧ (G \ edge u v).IsCliqueTransversal Wᶜ ∧
        G.IsCliqueTransversal (W.erase u)ᶜ ∧ G.IsCliqueTransversal (W.erase v)ᶜ ∧
        let B := (W.erase u).erase v
        (∀ x ∉ W, ¬ G.IsCliqueTransversal (insert x B)ᶜ) ∧
        ∀ z ∈ W, G.Adj u z → G.Adj v z →
          (∃ x ∉ W, G.Adj u x ∧ G.Adj z x ∧ ∃ a ∈ B, G.Adj x a ∧ ¬ G.Adj u a) ∧
          (∃ y ∉ W, G.Adj v y ∧ G.Adj z y ∧ ∃ b ∈ B, G.Adj y b ∧ ¬ G.Adj v b)) →
    ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ H n ≤ W.card

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2.H3 := by
  intro h1 h2 n G h4 hdeg hguard hlink hdiam hcut hedge
  by_contra bad
  apply bad
  apply h2 n G h4 hdeg hguard hlink hdiam hcut
  intro u v huv hsup
  obtain ⟨W,hw,hu,hv,hz,hd,hdu,hdv⟩ := hedge u v huv hsup
  refine ⟨W,hw,hu,hv,hz,hd,hdu,hdv,?_⟩
  obtain ⟨B,hb,pu,pv,he⟩ := two_candidates huv hw hu hv hdu hdv
  have beq : (W.erase u).erase v = B := by
    rw [he]
    simp [pu.1,pv.1,huv.ne]
  dsimp only
  rw [beq]
  have blocked (x : Fin n) (hx : x ∉ W) : ¬ G.IsCliqueTransversal (insert x B)ᶜ := by
    intro hnx
    rw [he] at hx
    simp only [mem_insert,not_or] at hx
    have px := And.intro hx.2.2 hnx
    have sun := exchange_sun h4 bad hb pu pv px huv.ne (Ne.symm hx.1) (Ne.symm hx.2.1)
    apply bad
    apply h1 n G h4 hdeg hguard hlink hdiam hcut hedge
    refine ⟨B,u,v,x,hb,?_,sun⟩
    intro w hw'
    simp only [mem_insert,mem_singleton] at hw'
    rcases hw' with rfl|rfl|rfl
    · exact pu
    · exact pv
    · exact px
  refine ⟨blocked,?_⟩
  intro z hz' huz hvz
  obtain ⟨⟨x,hx,ux,zx⟩,⟨y,hy,vy,zy⟩⟩ := spoke_support hd hu hv hz' huz hvz
  exact ⟨⟨x,hx,ux,zx,blocker_contact pu (blocked x hx) ux⟩,
    y,hy,vy,zy,blocker_contact pv (blocked y hy) vy⟩

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2_H3_R2

import OMAStatements.S_mo_368790

open OMA.S_mo_368790

namespace OMA.P_mo_368790

lemma parent_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c)
    (hb : depth G b < depth G a) (hc : depth G c < depth G a) : b = c := by
  have rb : root G a = root G b := by
    unfold root
    rw [SimpleGraph.ConnectedComponent.sound hab.reachable]
  have rc : root G a = root G c := by
    unfold root
    rw [SimpleGraph.ConnectedComponent.sound hac.reachable]
  have ha : G.Reachable (root G a) a :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk a).nonempty_supp.some_mem
  obtain ⟨p, hp, hpl⟩ := ha.exists_path_of_dist
  have aux (v : V) (hav : G.Adj a v) (hr : root G a = root G v)
      (hv : depth G v < depth G a) : v = p.penultimate := by
    obtain ⟨q, hq, hql⟩ := (ha.trans hav.reachable).exists_path_of_dist
    apply hG.eq_penultimate_of_adj_end hp hav
    by_contra hn
    have hh := hG.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hav.symm hn
    have he := hG.path_concat hp hq hav hh
    rw [he, SimpleGraph.Walk.length_concat] at hql
    unfold depth at hv
    rw [← hr, ← hql, ← hpl] at hv
    omega
  exact (aux b hab rb hb).trans (aux c hac rc hc).symm

noncomputable def rank {V : Type*} (G : SimpleGraph V) (m : ℕ) : SubdivisionVertex G m → ℕ
  | .inl a => depth G a * (m+1)
  | .inr (e,i) => depth G e.val.2 * (m+1) + i.val+1

lemma rank_lt {V : Type*} {G : SimpleGraph V} {m : ℕ} {a b : SubdivisionVertex G m}
    (h : subdivisionArc G m a b) : rank G m b < rank G m a := by
  rcases a with a | ⟨e,i⟩ <;> rcases b with b | ⟨f,j⟩
  all_goals simp only [subdivisionArc, rank] at *
  · obtain ⟨rfl, _, h⟩ := h
    simpa using h
  · obtain ⟨rfl, hj⟩ := h
    have ht := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt f.property.2)
    rw [Nat.succ_mul] at ht
    omega
  · obtain ⟨rfl, hi⟩ := h
    omega
  · obtain ⟨rfl, hj⟩ := h
    omega

lemma arc_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {m : ℕ} (hm : 0 < m)
    {a b c : SubdivisionVertex G m} (hb : subdivisionArc G m a b)
    (hc : subdivisionArc G m a c) : b = c := by
  rcases a with a | ⟨e,i⟩ <;> rcases b with b | ⟨f,j⟩ <;> rcases c with c | ⟨g,k⟩
  all_goals simp only [subdivisionArc] at hb hc
  all_goals try omega
  · obtain ⟨rfl, hj⟩ := hb
    obtain ⟨h₁,h₂⟩ := hc
    have he : f = g := by
      apply Subtype.ext
      apply Prod.ext
      · exact h₁
      · apply parent_unique hG f.property.1 (h₁ ▸ g.property.1)
        · exact f.property.2
        · exact h₁ ▸ g.property.2
    subst g
    have : j = k := Fin.ext (by omega)
    subst k
    rfl
  · obtain ⟨rfl, _⟩ := hb
    obtain ⟨rfl, _⟩ := hc
    rfl
  · obtain ⟨rfl, hj⟩ := hb
    obtain ⟨rfl, hk⟩ := hc
    have : j = k := Fin.ext (by omega)
    subst k
    rfl

def good {V : Type*} (R : V → V → Prop) (A : Set V) : Prop :=
  ∃ z, ∀ a ∈ A, ∀ b ∉ A, R a b ∨ R b a → a = z

lemma width {V : Type*} [Finite V] (G : SimpleGraph V) (A : Set V)
    (h : good G.Adj A) :
    Real.logb 2 ((cutUnions Gᶜ A Aᶜ).ncard : ℝ) ≤ Real.logb 2 3 := by
  classical
  obtain ⟨z,hz⟩ := h
  have H : cutUnions Gᶜ A Aᶜ ⊆ ({∅, Aᶜ, cutNeighbors Gᶜ Aᶜ {z}} : Set (Set V)) := by
    rintro Y ⟨X,hX,rfl⟩
    by_cases he : X = ∅
    · subst X
      simp [cutNeighbors]
    by_cases hs : X ⊆ {z}
    · have hx : X = {z} := by
        obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
        have h := hs hx
        simp only [Set.mem_singleton_iff] at h
        subst x
        exact Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr hx)
      subst X
      simp
    · obtain ⟨x,hx,hxz⟩ := Set.not_subset.mp hs
      simp only [Set.mem_singleton_iff] at hxz
      have hw : cutNeighbors Gᶜ Aᶜ X = Aᶜ := by
        ext b
        constructor
        · exact fun h => h.1
        · intro hb
          refine ⟨hb,x,hx,?_⟩
          have ha := hX hx
          have hxb : x ≠ b := fun h => hb (h ▸ ha)
          have hn : ¬ G.Adj x b := fun h => hxz (hz x ha b hb (Or.inl h))
          exact ⟨hxb,hn⟩
      rw [hw]
      simp
  have h₃ := Set.ncard_le_ncard H
  have h₂ := Set.ncard_insert_le Aᶜ ({cutNeighbors Gᶜ Aᶜ {z}} : Set (Set V))
  have h₁ := Set.ncard_insert_le (∅ : Set V) ({Aᶜ,cutNeighbors Gᶜ Aᶜ {z}} : Set (Set V))
  rw [Set.ncard_singleton] at h₂
  have hN : (cutUnions Gᶜ A Aᶜ).Nonempty := by
    refine ⟨∅, ?_⟩
    change ∃ X ⊆ A, cutNeighbors Gᶜ Aᶜ X = ∅
    exact ⟨∅, Set.empty_subset _, by ext; simp [cutNeighbors]⟩
  have hp := (Set.ncard_pos (Set.toFinite (cutUnions Gᶜ A Aᶜ))).2 hN
  apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hp)
  exact_mod_cast (show (cutUnions Gᶜ A Aᶜ).ncard ≤ 3 by omega)

set_option maxHeartbeats 4000000 in
lemma build {V : Type*} [Fintype V] [Nonempty V] (R : V → V → Prop) (d : V → ℕ)
    (hd : ∀ a b, R a b → d b < d a)
    (hu : ∀ a b c, R a b → R a c → b = c) :
    ∃ t : Layout V, t.valid ∧ t.labels = Set.univ ∧ ∀ A ∈ t.cuts, good R A := by
  classical
  have aux (n : ℕ) : ∀ (S : Finset V) (f : V → V) (t : V → Layout V),
      S.card = n → (∀ a, f a ∈ S) →
      (∀ x ∈ S, (t x).valid ∧ (t x).labels = {a | f a = x} ∧
        ∀ A ∈ (t x).cuts, good R A) →
      (∀ a b, R a b → f a ≠ f b → a = f a ∧ b = f b) →
      ∃ t : Layout V, t.valid ∧ t.labels = Set.univ ∧ ∀ A ∈ t.cuts, good R A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S f t hn hf ht he
      have hne : S.Nonempty := ⟨_, hf (Classical.choice ‹Nonempty V›)⟩
      obtain ⟨x,hx,hmax⟩ := S.exists_max_image d hne
      by_cases hsingle : ∀ y ∈ S, y = x
      · obtain ⟨hv,hl,hc⟩ := ht x hx
        exact ⟨t x,hv,by rw [hl]; ext; simp [hsingle _ (hf _)],hc⟩
      push_neg at hsingle
      obtain ⟨w,hw,hwx⟩ := hsingle
      have hy : ∃ y ∈ S, y ≠ x ∧ ∀ b ∈ S, R x b → b = y := by
        by_cases h : ∃ b ∈ S, R x b
        · obtain ⟨y,hy,hr⟩ := h
          exact ⟨y,hy,by intro hxy; have hh := hd x y hr; rw [hxy] at hh; exact (lt_irrefl _) hh,fun b _ hb => hu x b y hb hr⟩
        · exact ⟨w,hw,hwx,fun b hb hr => False.elim (h ⟨b,hb,hr⟩)⟩
      obtain ⟨y,hy,hyx,hout⟩ := hy
      have hin : ∀ a ∈ S, ¬ R a x := fun a ha hr => by have := hd a x hr; have := hmax a ha; omega
      let F := fun a => if f a = x then y else f a
      let T := fun a => if a = y then Layout.fork (t x) (t y) else t a
      apply ih (S.erase x).card (by rw [← hn]; exact Finset.card_erase_lt_of_mem hx) (S.erase x) F T rfl
      · intro a
        simp only [F, Finset.mem_erase]
        split
        · exact ⟨hyx,hy⟩
        · exact ⟨by assumption,hf a⟩
      · intro z hz
        obtain ⟨hzx,hzS⟩ := Finset.mem_erase.mp hz
        by_cases hzy : z = y
        · subst z
          simp only [T, if_pos rfl, Layout.valid, Layout.labels, Layout.cuts]
          obtain ⟨vx,lx,cx⟩ := ht x hx
          obtain ⟨vy,ly,cy⟩ := ht y hy
          refine ⟨⟨vx,vy,?_⟩,?_,?_⟩
          · rw [lx,ly,Set.disjoint_left]
            simp only [Set.mem_setOf_eq]
            intro a ha hb
            exact hyx (hb.symm.trans ha)
          · rw [lx,ly]
            ext a
            simp only [Set.mem_union,Set.mem_setOf_eq,F]
            split <;> rename_i h
            · simp [h]
            · simp [h]
          · intro A hA
            simp only [Set.mem_insert_iff, Set.mem_union] at hA
            rcases hA with rfl | hA | hA
            · refine ⟨y,?_⟩
              rw [lx,ly]
              intro a ha b hb hr
              simp only [Set.mem_union,Set.mem_setOf_eq,not_or] at ha hb
              have hab : f a ≠ f b := by
                intro h
                rcases ha with ha | ha
                · exact hb.1 (h.symm.trans ha)
                · exact hb.2 (h.symm.trans ha)
              rcases hr with hr | hr
              · obtain ⟨hae,hbe⟩ := he a b hr hab
                rcases ha with h | h
                · have := hout b (by rw [hbe]; exact hf b) (show R x b by rw [← hae.trans h]; exact hr)
                  exact False.elim (hb.2 (hbe.symm.trans this))
                · exact hae.trans h
              · obtain ⟨hbe,hae⟩ := he b a hr hab.symm
                rcases ha with h | h
                · exact False.elim (hin b (by rw [hbe]; exact hf b) (show R b x by rw [← hae.trans h]; exact hr))
                · exact hae.trans h
            · exact cx A hA
            · exact cy A hA
        · simp only [T,if_neg hzy]
          obtain ⟨hv,hl,hc⟩ := ht z hzS
          refine ⟨hv,?_,hc⟩
          rw [hl]
          ext a
          simp only [Set.mem_setOf_eq,F]
          split <;> rename_i h
          · simp [h,Ne.symm hzy,Ne.symm hzx]
          · rfl
      · intro a b hr hab
        have hab' : f a ≠ f b := by intro h; apply hab; simp [F,h]
        obtain ⟨ha,hb⟩ := he a b hr hab'
        have hax : f a ≠ x := by
          intro h
          have h' : b = y := hout b (by rw [hb]; exact hf b) (by rw [← ha.trans h]; exact hr)
          apply hab
          have hfb : f b = y := hb.symm.trans h'
          simp [F,h,hfb,hyx]
        have hbx : f b ≠ x := by
          intro h
          exact hin a (by rw [ha]; exact hf a) (by rw [← hb.trans h]; exact hr)
        simpa [F,hax,hbx] using And.intro ha hb
  apply aux (Finset.univ : Finset V).card Finset.univ id Layout.leaf rfl (by simp)
  · intro x hx
    refine ⟨trivial,by ext; simp [Layout.labels,eq_comm],?_⟩
    intro A hA
    simp [Layout.cuts] at hA
    subst A
    exact ⟨x,by simp⟩
  · simp

end OMA.P_mo_368790

open OMA.P_mo_368790

theorem OMA.solution : type_of% @OMA.S_mo_368790.main := by
  classical
  intro V _ G hG m hm
  let W := SubdivisionVertex G m
  by_cases h : Nonempty W
  · letI : Nonempty W := h
    obtain ⟨t,hv,hl,hc⟩ := build (subdivisionArc G m) (rank G m)
      (fun _ _ => rank_lt) (fun _ _ _ => arc_unique hG hm)
    refine Or.inr ⟨t,hv,hl,?_⟩
    intro A hA
    apply width
    obtain ⟨z,hz⟩ := hc A hA
    exact ⟨z,fun a ha b hb h => hz a ha b hb (h.elim id Or.symm)⟩
  · exact Or.inl ⟨not_nonempty_iff.mp h,Real.logb_nonneg (by norm_num) (by norm_num)⟩

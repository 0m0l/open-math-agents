import OMAStatements.S_mo_49356
import Mathlib

open OMA.S_mo_49356
namespace FiveProof

variable {n : Nat}

lemma tile_mem (x : Word5 n) (i : Fin 5) : tile x i ∈ turn x := by
  apply List.mem_map.mpr
  exact ⟨i, by fin_cases i <;> simp, rfl⟩

lemma turn_nd (x : Word5 n) : (turn x).Nodup := by
  apply List.Nodup.map (f := tile x) _ (by decide)
  intro i j h
  exact congrArg Prod.fst h

lemma tile_eq {x y : Word5 n} {i : Fin 5} (h : tile x i ∈ turn y) :
    tile x i = tile y i := by
  obtain ⟨j, _, hj⟩ := List.mem_map.mp h
  have e : j = i := congrArg Prod.fst hj
  exact e ▸ hj.symm

lemma rigid {x y : Word5 n} {s : List (WireEdge n)} (hs : s.length ≤ 2)
    (h : ∀ e ∈ turn x, e ∈ s ∨ e ∈ turn y) : x = y := by
  funext i
  by_contra hn
  have a : ∀ j : Fin 5, (j = i ∨ j + 1 = i ∨ j + 2 = i) → tile x j ∈ s := by
    intro j hj
    refine (h _ (tile_mem x j)).resolve_right fun he => ?_
    have eq := tile_eq he
    simp only [tile, Prod.mk.injEq] at eq
    rcases hj with rfl | rfl | rfl
    · exact hn eq.2.1
    · exact hn eq.2.2.1
    · exact hn eq.2.2.2
  have nd : ([i, i-1, i-2].map (tile x)).Nodup := by
    apply List.Nodup.map
    · intro u v huv
      exact congrArg Prod.fst huv
    · exact (by decide : ∀ i : Fin 5, [i, i-1, i-2].Nodup) i
  have sub : [i, i-1, i-2].map (tile x) ⊆ s := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    apply a
    simp at hj
    rcases hj with rfl | rfl | rfl <;> simp
  have le := (List.subperm_of_subset nd sub).length_le
  simp at le
  omega

def Cert (C : Nat → Gate n) (g : Nat) (x : Word5 n) : Prop :=
  ∃ a b s t r, C g = .both a b ∧ Trace5 C a s ∧ Trace5 C b t ∧
    s.length ≤ 2 ∧ t.length ≤ 2 ∧ r.length ≤ 2 ∧
    (s ++ t ++ r).Perm (turn x) ∧
    ∀ u v, Trace5 C a u → Trace5 C b v → ∃ z, turn z ⊆ u ++ v ++ r

lemma extract {C : Nat → Gate n} {g : Nat} {s : List (WireEdge n)}
    (tr : Trace5 C g s) (x : Word5 n) (r : List (WireEdge n))
    (big : 3 ≤ s.length) (p : (s ++ r).Perm (turn x))
    (sound : ∀ u, Trace5 C g u → ∃ z, turn z ⊆ u ++ r) :
    ∃ j, Cert C j x := by
  induction tr generalizing r with
  | leaf | unit => simp at big
  | left eq _ ih => exact ih r big p fun _ h => sound _ (.left eq h)
  | right eq _ ih => exact ih r big p fun _ h => sound _ (.right eq h)
  | @join g a b s t eq l d ih jh =>
    by_cases ls : 3 ≤ s.length
    · apply ih (t ++ r) ls (by simpa using p)
      intro u h
      simpa using sound _ (.join eq h d)
    by_cases lt : 3 ≤ t.length
    · apply jh (s ++ r) lt
      · rw [← List.append_assoc]
        exact (List.perm_append_comm.append_right r).trans p
      intro v h
      obtain ⟨z, hz⟩ := sound _ (.join eq l h)
      rw [← List.append_assoc]
      exact ⟨z, fun _ he => (List.perm_append_comm.append_right r).subset (hz he)⟩
    have len := p.length_eq
    simp only [turn, List.length_map, List.length_cons, List.length_nil,
      List.length_append] at len big
    exact ⟨g, a, b, s, t, r, eq, l, d, by omega, by omega, by omega, p,
      fun _ _ h₁ h₂ => sound _ (.join eq h₁ h₂)⟩

lemma unique_word {C : Nat → Gate n} {g : Nat} {x y : Word5 n}
    (hx : Cert C g x) (hy : Cert C g y) : x = y := by
  obtain ⟨a,b,s,t,r,e,l,d,ls,lt,lr,p,h⟩ := hx
  obtain ⟨a',b',u,v,w,e',i,j,_,_,_,q,k⟩ := hy
  rw [e] at e'
  cases e'
  have px : ∀ f, f ∈ turn x ↔ (f ∈ s ∨ f ∈ t) ∨ f ∈ r := by
    intro f
    rw [← p.mem_iff, List.mem_append, List.mem_append]
  have py : ∀ f, f ∈ turn y ↔ (f ∈ u ∨ f ∈ v) ∨ f ∈ w := by
    intro f
    rw [← q.mem_iff, List.mem_append, List.mem_append]
  obtain ⟨z,hz⟩ := k _ _ l j
  obtain ⟨z',hz'⟩ := k _ _ i d
  obtain ⟨z'',hz''⟩ := h _ _ i j
  simp only [List.subset_def, List.mem_append] at hz hz' hz''
  have ey : z = y := rigid ls (by grind only)
  have ey' : z' = y := rigid lt (by grind only)
  have ex : z'' = y := rigid lr (by grind only)
  subst z z' z''
  have nd := q.nodup_iff.mpr (turn_nd y)
  simp only [List.nodup_append, List.mem_append] at nd
  symm
  funext m
  have hm := tile_mem y m
  have hy : tile y m ∈ turn x := by
    specialize hz hm
    specialize hz' hm
    specialize hz'' hm
    rw [px]
    grind only
  exact congrArg (fun e => e.2.1) (tile_eq hy)

lemma circuit : circuitBound := by
  intro n k out C bound sound complete
  have ex (x : Word5 n) : ∃ j : Fin k, Cert C j.val x := by
    obtain ⟨s,tr,p⟩ := complete x
    have len := p.length_eq
    simp [turn] at len
    obtain ⟨j,hj⟩ := extract tr x [] (by omega) (by simpa using p)
      (by simpa using sound)
    have h : j < k := by
      obtain ⟨a,b,_,_,_,e,_⟩ := hj
      exact bound _ _ _ e
    exact ⟨⟨j,h⟩,hj⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y he
    apply unique_word (hf x)
    rw [he]
    exact hf y
  simpa [Word5] using Fintype.card_le_of_injective f inj

set_option maxHeartbeats 1000000 in
lemma orient {α : Type} (f : α → Fin 5) (R : α → α → Prop)
    (step : ∀ a b, R a b → f b = f a + 1)
    {a b c d e : α} (ab : R a b ∨ R b a) (bc : R b c ∨ R c b)
    (cd : R c d ∨ R d c) (de : R d e ∨ R e d) (ea : R e a ∨ R a e) :
    ∃ x y z u v, R x y ∧ R y z ∧ R z u ∧ R u v ∧ R v x := by
  by_cases h : R a b ∧ R b c ∧ R c d ∧ R d e ∧ R e a
  · exact ⟨_,_,_,_,_,h⟩
  by_cases k : R a e ∧ R e d ∧ R d c ∧ R c b ∧ R b a
  · exact ⟨_,_,_,_,_,k⟩
  exfalso
  grind (splits := 30) only

lemma spell {n : Nat} {E : WireEdge n → Prop} (a b c d e : Fin n)
    (h : E (0,a,b,c) ∧ E (1,b,c,d) ∧ E (2,c,d,e) ∧ E (3,d,e,a) ∧ E (4,e,a,b)) :
    ∃ x : Word5 n, ∀ t ∈ turn x, E t := by
  refine ⟨![a,b,c,d,e], ?_⟩
  simp only [turn, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  exact h

lemma host : hostExact := by
  intro n E
  constructor
  · rintro ⟨x,y,z,u,v,_,xy,yz,zu,uv,vx⟩
    obtain ⟨⟨i,a,b'⟩,⟨j,b,c'⟩,⟨k,c,d'⟩,⟨l,d,e'⟩,⟨m,e,a'⟩,
      ⟨rfl,rfl,h₀⟩,⟨rfl,rfl,h₁⟩,⟨rfl,rfl,h₂⟩,⟨rfl,rfl,h₃⟩,_,ha,h₄⟩ :=
      orient Prod.fst (step5 E) (fun _ _ h => h.1) xy yz zu uv vx
    dsimp only at ha h₀ h₁ h₂ h₃ h₄
    subst a'
    fin_cases i
    · exact spell _ _ _ _ _ ⟨h₀,h₁,h₂,h₃,h₄⟩
    · exact spell _ _ _ _ _ ⟨h₄,h₀,h₁,h₂,h₃⟩
    · exact spell _ _ _ _ _ ⟨h₃,h₄,h₀,h₁,h₂⟩
    · exact spell _ _ _ _ _ ⟨h₂,h₃,h₄,h₀,h₁⟩
    · exact spell _ _ _ _ _ ⟨h₁,h₂,h₃,h₄,h₀⟩
  · rintro ⟨x,h⟩
    have H (i : Fin 5) := h _ (tile_mem x i)
    refine ⟨(0,x 0,x 1),(1,x 1,x 2),(2,x 2,x 3),(3,x 3,x 4),(4,x 4,x 0),?_,
      .inl ⟨rfl,rfl,H 0⟩,.inl ⟨rfl,rfl,H 1⟩,.inl ⟨rfl,rfl,H 2⟩,
      .inl ⟨rfl,rfl,H 3⟩,.inl ⟨rfl,rfl,H 4⟩⟩
    apply List.Nodup.of_map Prod.fst
    exact (by decide : ([0,1,2,3,4] : List (Fin 5)).Nodup)

variable {V : List Nat} {G : Graph} {k : Nat}

lemma flip (s : simple V G) {a b : Nat} (h : b ∈ G a) : a ∈ G b :=
  (s.2.2.2 _ _ h).2

lemma clique (s : simple V G) : completeFive G ↔ cycleFive G := by
  constructor
  · rintro ⟨a,b,c,d,e,_,ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
    refine ⟨(0,a,b),(1,b,c),(2,c,d),(3,d,e),(4,e,a),?_,
      .inl ⟨rfl,rfl,ab,bc,ac⟩,.inl ⟨rfl,rfl,bc,cd,bd⟩,
      .inl ⟨rfl,rfl,cd,de,ce⟩,.inl ⟨rfl,rfl,de,flip s ae,flip s ad⟩,
      .inl ⟨by change (0 : Nat) = (4 + 1) % 5; decide,rfl,flip s ae,ab,flip s be⟩⟩
    apply List.Nodup.of_map Prod.fst
    exact (by decide : ([0,1,2,3,4] : List (Fin 5)).Nodup)
  · rintro ⟨x,y,z,u,v,_,xy,yz,zu,uv,vx⟩
    obtain ⟨⟨i,a,b'⟩,⟨j,b,c'⟩,⟨k,c,d'⟩,⟨l,d,e'⟩,⟨m,e,a'⟩,h⟩ :=
      orient Prod.fst (arc G) (fun _ _ h => Fin.ext h.1) xy yz zu uv vx
    simp only [arc, triple] at h
    obtain ⟨⟨_,rfl,ab,bc,ac⟩,⟨_,rfl,_,cd,bd⟩,⟨_,rfl,_,de,ce⟩,
      ⟨_,rfl,_,ea,da⟩,_,rfl,_,_,eb⟩ := h
    refine ⟨a',b',c',d',e',?_,ab,ac,flip s da,flip s ea,bc,bd,flip s eb,cd,ce,de⟩
    have ir := s.2.2.1
    simp
    grind only

lemma flat_bound {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ a, (f a).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h a) ih).trans_eq (Nat.add_comm _ _)

lemma arc_size (V : List Nat) (G : Graph) :
    (arcList V G).length ≤ 5 * V.length ^ 3 := by
  rw [show V.length ^ 3 = V.length * (V.length * V.length) by ring]
  unfold arcList
  apply flat_bound
  intro i
  apply flat_bound
  intro a
  apply flat_bound
  intro b
  rw [List.length_map]
  apply List.length_filter_le

lemma arc_mem (s : simple V G) (x y : Vertex) :
    (x,y) ∈ arcList V G ↔ arc G x y := by
  rcases x with ⟨i,a,b⟩
  rcases y with ⟨j,d,c⟩
  unfold arcList
  rw [List.mem_flatMap]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq, arc, triple]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,⟨_,p⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,p⟩
  · rintro ⟨eq,rfl,ab,bc,ac⟩
    have mem := s.2.2.2
    exact ⟨i, by fin_cases i <;> simp, a,(mem _ _ ab).1,b,(mem _ _ bc).1,
      c,⟨(mem _ _ (flip s bc)).1,ab,bc,ac⟩,⟨rfl,rfl,rfl⟩,Fin.ext eq.symm,rfl,rfl⟩

lemma high_count (V : List Nat) (G : Graph) (k : Nat) :
    (V.filter fun h => decide (k ≤ (G h).length)).length * k ≤ (edges V G).length := by
  unfold edges
  induction V with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons, List.length_append, List.length_map]
    split <;> simp_all only [decide_eq_true_eq, List.length_cons, Nat.succ_mul] <;> omega

lemma high_size (V : List Nat) (G : Graph) (k : Nat) :
    (high V G k).length * k ≤ (edges V G).length * (edges V G).length := by
  let L := V.filter fun h => decide (k ≤ (G h).length)
  have h : (high V G k).length ≤ L.length * (edges V G).length :=
    flat_bound L _ _ fun _ => by simp
  apply (Nat.mul_le_mul_right k h).trans
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (high_count V G k)

lemma wedge_size (V : List Nat) (G : Graph) (k : Nat) :
    (wedges V G k).length ≤ (edges V G).length * k := by
  unfold wedges
  apply flat_bound
  intro e
  split
  · rw [List.length_map]
    omega
  · simp

lemma low_size (V : List Nat) (G : Graph) (k : Nat) :
    (low V G k).length ≤ (edges V G).length * (k*k) := by
  unfold low
  apply flat_bound
  intro e
  split
  · apply le_trans _ (Nat.mul_le_mul (show (G e.1).length ≤ k by omega)
      (show (G e.2).length ≤ k by omega))
    apply flat_bound
    simp
  · simp

lemma edge_mem (s : simple V G) (u v : Nat) :
    (u,v) ∈ edges V G ↔ v ∈ G u := by
  simp [edges]
  exact fun h => (s.2.2.2 _ _ h).1

lemma wedge_mem (s : simple V G) (a h b : Nat) :
    (a,h,b) ∈ wedges V G k ↔ h ∈ short G k a b := by
  simp only [wedges, List.mem_flatMap, Prod.exists, edge_mem s, short, via,
    List.mem_filter, decide_eq_true_eq]
  have sym := @flip V G s
  simp
  grind only

lemma low_mem (s : simple V G) (a u v b : Nat) :
    (a,u,v,b) ∈ low V G k ↔ v ∈ G u ∧ (G u).length < k ∧ (G v).length < k ∧
      a ∈ G u ∧ b ∈ G v := by
  simp only [low, List.mem_flatMap, Prod.exists, edge_mem s]
  simp
  grind only

lemma high_mem (s : simple V G) (hk : 0 < k) (h u v : Nat) :
    (h,u,v) ∈ high V G k ↔ k ≤ (G h).length ∧ v ∈ G u := by
  have hv : k ≤ (G h).length → h ∈ V := by
    intro he
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (lt_of_lt_of_le hk he)
    exact (s.2.2.2 _ _ hx).1
  simp [high,edge_mem s]
  grind only

lemma pick {l : List Nat} (nd : l.Nodup) {x p q : Nat} (hx : x ∈ l)
    (hp : x ≠ p) (hq : x ≠ q) :
    ∃ y ∈ l.take 3, y ≠ p ∧ y ≠ q := by
  by_cases h : l.length ≤ 3
  · rw [List.take_of_length_le h]
    exact ⟨x,hx,hp,hq⟩
  by_contra! fail
  have sub : l.take 3 ⊆ [p,q] := by
    intro y hy
    simp
    grind only
  have hnd := nd.sublist (List.take_sublist 3 l)
  have he := (List.subperm_of_subset hnd sub).length_le
  simp at he
  omega

lemma rotate {h a u v b : Nat} (p : pent G h a u v b) :
    pent G a u v b h := by
  obtain ⟨nd,ha,au,uv,vb,bh⟩ := p
  refine ⟨?_,au,uv,vb,bh,ha⟩
  simp at nd ⊢
  grind only

lemma detect_high (s : simple V G) (hk : 0 < k) {h a u v b : Nat}
    (p : pent G h a u v b) (hh : k ≤ (G h).length) : detects V G k := by
  obtain ⟨nd,ha,au,uv,vb,bh⟩ := p
  simp at nd
  have ir := s.2.2.1
  have ndv (i : Nat) : (via G i h).Nodup := (s.2.1 i).filter _
  have ma : a ∈ via G u h := List.mem_filter.mpr ⟨flip s au, decide_eq_true ha⟩
  have mb : b ∈ via G v h := List.mem_filter.mpr ⟨vb, decide_eq_true (flip s bh)⟩
  obtain ⟨c,hc,cv,cb⟩ := pick (ndv u) ma (show a ≠ v by grind only)
    (show a ≠ b by grind only)
  obtain ⟨d,hd,du,dc⟩ := pick (ndv v) mb (show b ≠ u by grind only) (Ne.symm cb)
  refine .inl ⟨h,u,v,(high_mem s hk _ _ _).mpr ⟨hh,uv⟩,c,hc,d,hd,?_⟩
  have mc := List.mem_of_mem_take hc
  have md := List.mem_of_mem_take hd
  simp [via] at mc md
  simp
  grind only

lemma detect_low (s : simple V G) {h a u v b : Nat}
    (p : pent G h a u v b) (hh : (G h).length < k) (hu : (G u).length < k)
    (hv : (G v).length < k) : detects V G k := by
  obtain ⟨nd,ha,au,uv,vb,bh⟩ := p
  simp at nd
  have ir := s.2.2.1
  have ns : (short G k a b).Nodup := ((s.2.1 a).filter _).filter _
  have mh : h ∈ short G k a b := by simp [short,via,flip s ha,bh,hh]
  obtain ⟨c,hc,cu,cv⟩ := pick ns mh (show h ≠ u by grind only)
    (show h ≠ v by grind only)
  refine .inr ⟨a,u,v,b,(low_mem s _ _ _ _).mpr ⟨uv,hu,hv,flip s au,vb⟩,c,hc,?_⟩
  have mc := List.mem_of_mem_take hc
  simp [short,via] at mc
  simp
  grind only

lemma detect_iff (s : simple V G) (hk : 0 < k) :
    detects V G k ↔ ∃ h a u v b, pent G h a u v b := by
  constructor
  · rintro (⟨h,u,v,e,a,ha,b,hb,nd⟩ | ⟨a,u,v,b,e,h,hh,nd⟩)
    · have ma := List.mem_of_mem_take ha
      have mb := List.mem_of_mem_take hb
      simp [via] at ma mb
      exact ⟨h,a,u,v,b,nd,ma.2,flip s ma.1,((high_mem s hk _ _ _).mp e).2,
        mb.1,flip s mb.2⟩
    · obtain ⟨uv,_,_,au,vb⟩ := (low_mem s _ _ _ _).mp e
      have mh := List.mem_of_mem_take hh
      simp only [short,via,List.mem_filter,decide_eq_true_eq] at mh
      exact ⟨h,a,u,v,b,nd,flip s mh.1.1,flip s au,uv,vb,mh.1.2⟩
  · rintro ⟨h,a,u,v,b,p⟩
    rcases lt_or_ge (G h).length k with hh | hh
    · rcases lt_or_ge (G u).length k with hu | hu
      · rcases lt_or_ge (G v).length k with hv | hv
        · exact detect_low s p hh hu hv
        · exact detect_high s hk (rotate (rotate (rotate p))) hv
      · exact detect_high s hk (rotate (rotate p)) hu
    · exact detect_high s hk p hh

lemma detector : detectorAndReduction := by
  constructor
  · intro V G k s hk
    exact ⟨high_size V G k, wedge_size V G k, low_size V G k, wedge_mem s,
      detect_iff s hk⟩
  · intro V G s
    exact ⟨arc_size V G, arc_mem s, clique s⟩

end FiveProof

theorem OMA.solution : type_of% @OMA.S_mo_49356.main :=
  ⟨FiveProof.detector, FiveProof.host, FiveProof.circuit⟩

import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R5

-- Step aist-loebl-komlos-sos-conjecture.R5.H1
-- Loebl-Komlos-Sos conjecture for paths (Bazgan-Li-Wozniak 2000), via the
-- self-contained strengthening of Erdos-Gallai by Binlong Li and Bo Ning
-- (arXiv:2002.04198, Theorem 1.1): every 2-connected graph G on n vertices with
-- at least (n-1)/2 vertices in V(G) \ {x, y} of degree >= k has an (x, y)-path
-- of length >= k.

namespace LKS_Paths
open SimpleGraph Finset

private abbrev vEmb {α : Type*} {p : α → Prop} : {x // p x} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
private abbrev se {α : Type*} {p : α → Prop} {a b : {x // p x}} : a.1 = b.1 → a = b := Subtype.ext
private abbrev miM {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} : b ∈ s → b ∈ insert a s := Finset.mem_insert_of_mem
private abbrev miS {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : a ∈ insert a s := Finset.mem_insert_self a s
private abbrev svi {α : Type*} {p : α → Prop} : Function.Injective (@Subtype.val α p) := Subtype.val_injective
section BasicDefs
variable {V : Type}
def IsSimplePath (G : SimpleGraph V) (x y : V) (L : List V) : Prop :=
  L.Nodup ∧ L.head? = some x ∧ L.getLast? = some y ∧ L.IsChain G.Adj
def IsTwoConn [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ u : V, (G.induce {v : V | v ≠ u}).Connected
noncomputable def degSumSq [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact ∑ v : V, (G.degree v) ^ 2
def addEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl u h
    · exact hne rfl⟩
def delEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u = a ∧ v = b) ∧ ¬ (u = b ∧ v = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨h1, h2⟩ => h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => h.2.1 ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩
def addApex (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some v => v ∈ S
    | some u, none => u ∈ S
    | none, none => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩
def kelmans [DecidableEq V] (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b :=
    if a = u ∧ b ≠ u ∧ b ≠ v then G.Adj u b ∧ G.Adj v b
    else if b = u ∧ a ≠ u ∧ a ≠ v then G.Adj u a ∧ G.Adj v a
    else if a = v ∧ b ≠ u ∧ b ≠ v then G.Adj v b ∨ G.Adj u b
    else if b = v ∧ a ≠ u ∧ a ≠ v then G.Adj v a ∨ G.Adj u a
    else G.Adj a b
  symm := ⟨fun a b h => by
    by_cases hau : a = u <;> by_cases hbu : b = u <;>
      by_cases hav : a = v <;> by_cases hbv : b = v
    all_goals simp only [hau, hbu, hav, hbv, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, false_and, ite_true, ite_false] at h ⊢
    all_goals first | exact h.symm | exact h⟩
  loopless := ⟨fun a h => by
    split_ifs at h with h1 h2
    · exact h1.2.1 h1.1
    · exact h2.2.2 h2.1
    · exact G.loopless.irrefl a h⟩
lemma IsSimplePath.ne_nil {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsSimplePath G x y L) : L ≠ [] := by
  intro he
  rw [he] at h
  have := h.2.1
  simp at this
lemma IsSimplePath.head_mem {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsSimplePath G x y L) : x ∈ L :=
  List.mem_of_head? h.2.1
lemma IsSimplePath.last_mem {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsSimplePath G x y L) : y ∈ L :=
  List.mem_of_getLast? h.2.2.1
lemma IsSimplePath.reverse {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsSimplePath G x y L) : IsSimplePath G y x L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]; exact h.2.2.1
  · rw [List.getLast?_reverse]; exact h.2.1
  · rw [List.isChain_reverse]
    exact h.2.2.2.imp fun _ _ hab => hab.symm
lemma IsSimplePath.mono {G H : SimpleGraph V} (hle : G ≤ H) {x y : V} {L : List V}
    (h : IsSimplePath G x y L) : IsSimplePath H x y L :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp fun _ _ hab => hle hab⟩
lemma isSimplePath_singleton (G : SimpleGraph V) (x : V) :
    IsSimplePath G x x [x] :=
  ⟨List.nodup_singleton x, rfl, rfl, List.IsChain.singleton x⟩
lemma isSimplePath_pair {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    IsSimplePath G x y [x, y] :=
  ⟨by simp [h.ne], rfl, rfl, by simp [h]⟩
lemma isSimplePath_cons {G : SimpleGraph V} {x y z : V} {L : List V}
    (hxy : G.Adj x y) (hx : x ∉ L) (hL : IsSimplePath G y z L) :
    IsSimplePath G x z (x :: L) := by
  cases L with
  | nil => exact absurd rfl hL.ne_nil
  | cons w t =>
    have hwy : w = y := Option.some.inj hL.2.1
    subst hwy
    refine ⟨List.nodup_cons.mpr ⟨hx, hL.1⟩, rfl, ?_, ?_⟩
    · rw [List.getLast?_cons_cons]; exact hL.2.2.1
    · exact List.isChain_cons_cons.mpr ⟨hxy, hL.2.2.2⟩
lemma isSimplePath_eq_cons_tail {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsSimplePath G x y L) : ∃ Lt : List V, L = x :: Lt := by
  cases L with
  | nil => exact absurd rfl h.ne_nil
  | cons a t =>
    have hax : a = x := Option.some.inj h.2.1
    exact ⟨t, by rw [hax]⟩
lemma isSimplePath_eq_init_concat {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsSimplePath G x y L) : ∃ L0 : List V, L = L0 ++ [y] := by
  obtain ⟨Lt, hrev⟩ := isSimplePath_eq_cons_tail h.reverse
  refine ⟨Lt.reverse, ?_⟩
  have := congrArg List.reverse hrev
  simpa using this
lemma walk_getLast?_support {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.support.getLast? = some v
  | _, _, .nil => rfl
  | u, v, .cons _ p => by
    have hne : p.support ≠ [] := Walk.support_ne_nil p
    rw [Walk.support_cons, List.getLast?_cons_of_ne_nil hne]
    exact walk_getLast?_support p
lemma exists_isSimplePath_of_walk [DecidableEq V] {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ∃ L : List V, IsSimplePath G x y L ∧ (∀ v ∈ L, v ∈ p.support) := by
  have hbp := p.bypass_isPath
  refine ⟨p.bypass.support, ⟨hbp.support_nodup, ?_, walk_getLast?_support p.bypass,
    p.bypass.isChain_adj_support⟩, fun v hv => p.support_bypass_subset_support hv⟩
  cases p.bypass <;> rfl
lemma walk_of_isSimplePath {G : SimpleGraph V} :
    ∀ {L : List V} {x y : V}, IsSimplePath G x y L →
      ∃ p : G.Walk x y, p.IsPath ∧ p.support = L ∧ p.length + 1 = L.length
  | [], _, _, h => absurd rfl h.ne_nil
  | [a], x, y, h => by
    have hax : a = x := Option.some.inj h.2.1
    have hay : a = y := Option.some.inj h.2.2.1
    subst hax; subst hay
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
  | a :: b :: t, x, y, h => by
    have hax : a = x := Option.some.inj h.2.1
    subst hax
    have hnd := List.nodup_cons.mp h.1
    have hch := List.isChain_cons_cons.mp h.2.2.2
    have htail : IsSimplePath G b y (b :: t) :=
      ⟨hnd.2, rfl, by simpa using h.2.2.1, hch.2⟩
    obtain ⟨p, hp, hsupp, hlen⟩ := walk_of_isSimplePath htail
    refine ⟨Walk.cons hch.1 p, Walk.IsPath.cons hp (by rw [hsupp]; exact hnd.1), ?_, ?_⟩
    · simp [hsupp]
    · simp only [Walk.length_cons, List.length_cons] at hlen ⊢
      omega
lemma isSimplePath_split {G : SimpleGraph V} {x y w : V} {L : List V}
    (hL : IsSimplePath G x y L) (hw : w ∈ L) :
    ∃ L1 L2 : List V,
      L = L1 ++ w :: L2 ∧
      IsSimplePath G x w (L1 ++ [w]) ∧
      IsSimplePath G w y (w :: L2) ∧
      (∀ z ∈ L1, z ≠ w ∧ z ∉ L2) := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hw
  have hnd_app := List.nodup_append.mp hL.1
  have hdisj : ∀ z ∈ L1, z ≠ w ∧ z ∉ L2 := fun z hz =>
    ⟨fun hzw => hnd_app.2.2 z hz w (List.mem_cons_self ..) hzw,
     fun hz2 => hnd_app.2.2 z hz z (List.mem_cons_of_mem w hz2) rfl⟩
  have hch_all : (L1 ++ [w] ++ L2).IsChain G.Adj := by simpa [List.append_assoc] using hL.2.2.2
  have hch1 : (L1 ++ [w]).IsChain G.Adj := (List.isChain_append.mp hch_all).1
  have hch2 : (w :: L2).IsChain G.Adj := (List.isChain_append.mp hL.2.2.2).2.1
  have hhead1 : (L1 ++ [w]).head? = some x := by
    cases L1 with
    | nil => simpa using hL.2.1
    | cons a t => simpa using hL.2.1
  have hlast2 : (w :: L2).getLast? = some y := by
    have := hL.2.2.1
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
    exact this
  refine ⟨L1, L2, rfl, ⟨?_, hhead1, List.getLast?_concat .., hch1⟩,
    ⟨hnd_app.2.1, rfl, hlast2, hch2⟩, hdisj⟩
  rw [List.nodup_append]
  refine ⟨hnd_app.1, List.nodup_singleton w, fun a ha b hb hab => ?_⟩
  rw [List.mem_singleton.mp hb] at hab
  exact (hdisj a ha).1 hab
lemma isSimplePath_splice_at {G : SimpleGraph V} {x w y : V} {P Q : List V}
    (hP : IsSimplePath G x w P) (hQ : IsSimplePath G w y Q)
    (hmeet : ∀ z ∈ P, z ∈ Q → z = w) :
    ∃ R : List V, IsSimplePath G x y R ∧
      (∀ z ∈ R, z ∈ P ∨ z ∈ Q) ∧
      R.length + 1 = P.length + Q.length ∧
      w ∈ R := by
  obtain ⟨A, hPeq⟩ := isSimplePath_eq_init_concat hP
  obtain ⟨B, hQeq⟩ := isSimplePath_eq_cons_tail hQ
  have hndP := List.nodup_append.mp (hPeq ▸ hP.1)
  have hdisj : ∀ z ∈ A, z ∉ w :: B := fun z hzA hzQ => by
    have hzP : z ∈ P := by rw [hPeq]; exact List.mem_append_left _ hzA
    have hzw := hmeet z hzP (hQeq ▸ hzQ)
    exact hndP.2.2 z hzA w (List.mem_singleton_self _) hzw
  refine ⟨A ++ w :: B, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hndP.1, hQeq ▸ hQ.1, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  · cases A with
    | nil => simpa [hPeq] using hP.2.1
    | cons a t => simpa [hPeq] using hP.2.1
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hQeq ▸ hQ.2.2.1
  · rw [List.isChain_append]
    have hchP := List.isChain_append.mp (hPeq ▸ hP.2.2.2)
    refine ⟨hchP.1, hQeq ▸ hQ.2.2.2, fun a ha b hb => ?_⟩
    have hbw : b = w := (by simpa using hb : w = b).symm
    rw [hbw]
    exact hchP.2.2 a ha w (by simp)
  · intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact Or.inl (by rw [hPeq]; exact List.mem_append_left _ h1)
    · exact Or.inr (hQeq ▸ h2)
  · rw [hPeq, hQeq]; simp; omega
  · exact List.mem_append_right _ (List.mem_cons_self ..)
lemma isSimplePath_addEdge_endpoints {G : SimpleGraph V} {x y : V} {L : List V}
    (hL : IsSimplePath (addEdge G x y) x y L) (hlen : 3 ≤ L.length) :
    IsSimplePath G x y L := by
  refine ⟨hL.1, hL.2.1, hL.2.2.1, ?_⟩
  have hno_xy : ∀ i (hi : i + 1 < L.length),
      ¬ ((L[i] = x ∧ L[i + 1] = y) ∨ (L[i] = y ∧ L[i + 1] = x)) := by
    intro i hi hxy
    have hx0 : L[0]'(by omega) = x := by
      have := hL.2.1
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hyl : L[L.length - 1]'(by omega) = y := by
      have := hL.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i = 0 := (List.Nodup.getElem_inj_iff hL.1).mp (h1.trans hx0.symm)
      have hil : i + 1 = L.length - 1 := (List.Nodup.getElem_inj_iff hL.1).mp (h2.trans hyl.symm)
      omega
    · have hi0 : i + 1 = 0 := (List.Nodup.getElem_inj_iff hL.1).mp (h2.trans hx0.symm)
      omega
  have hch := List.isChain_iff_getElem.mp hL.2.2.2
  rw [List.isChain_iff_getElem]
  intro i hi
  rcases hch i hi with hg | ⟨_, hpair⟩
  · exact hg
  · exact absurd hpair (hno_xy i hi)
lemma exists_minimal_bridge [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty) (_hdisj : Disjoint A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ L : List V,
      IsSimplePath G a b L ∧
      (∀ z ∈ L, z ∈ A → z = a) ∧
      (∀ z ∈ L, z ∈ B → z = b) := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ A, ∃ b ∈ B, ∃ L : List V,
      IsSimplePath G a b L ∧ L.length = n := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain ⟨p⟩ := hconn a b
    obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
    exact ⟨L.length, a, ha, b, hb, L, hL, rfl⟩
  obtain ⟨a, ha, b, hb, L, hL, hlen⟩ := Nat.find_spec hex
  refine ⟨a, ha, b, hb, L, hL, ?_, ?_⟩
  · intro z hz hzA
    by_contra hza
    obtain ⟨L1, L2, hEq, _, hL2, _⟩ := isSimplePath_split hL hz
    have hL1_ne : L1 ≠ [] := by
      intro hnil
      rw [hnil, List.nil_append] at hEq
      have := hL.2.1
      rw [hEq] at this
      exact hza (Option.some.inj this)
    have hlt : (z :: L2).length < Nat.find hex := by
      rw [← hlen, hEq, List.length_append, List.length_cons]
      have : 0 < L1.length := List.length_pos_of_ne_nil hL1_ne
      omega
    exact Nat.find_min hex hlt ⟨z, hzA, b, hb, z :: L2, hL2, rfl⟩
  · intro z hz hzB
    by_contra hzb
    obtain ⟨L1, L2, hEq, hL1, _, _⟩ := isSimplePath_split hL hz
    have hL2_ne : L2 ≠ [] := by
      intro hnil
      rw [hnil] at hEq
      have := hL.2.2.1
      rw [hEq, List.getLast?_concat] at this
      exact hzb (Option.some.inj this)
    have hlt : (L1 ++ [z]).length < Nat.find hex := by
      rw [← hlen, hEq]
      simp only [List.length_append, List.length_cons, List.length_nil]
      have : 0 < L2.length := List.length_pos_of_ne_nil hL2_ne
      omega
    exact Nat.find_min hex hlt ⟨a, ha, z, hzB, L1 ++ [z], hL1, rfl⟩
lemma IsSimplePath.map {W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V} {L : List V}
    (f : V → W) (hinj : Function.Injective f) (hadj : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (hL : IsSimplePath G x y L) :
    IsSimplePath H (f x) (f y) (L.map f) := by
  refine ⟨hL.1.map hinj, ?_, ?_, ?_⟩
  · rw [List.head?_map, hL.2.1]; rfl
  · rw [List.getLast?_map, hL.2.2.1]; rfl
  · rw [List.isChain_map]
    exact hL.2.2.2.imp hadj
end BasicDefs
section TwoMenger
variable {V : Type} [Fintype V] [DecidableEq V]
lemma twoConn_two_disjoint_paths {G : SimpleGraph V} (h2 : IsTwoConn G)
    {x y : V} (hxy : x ≠ y) {S : Finset V} (hxS : x ∉ S) (hyS : y ∉ S) (hS2 : 2 ≤ S.card) :
    ∃ s1 ∈ S, ∃ s2 ∈ S, s1 ≠ s2 ∧
      ∃ P1 P2 : List V,
        IsSimplePath G x s1 P1 ∧ IsSimplePath G y s2 P2 ∧
        (∀ z ∈ P1, z ∉ P2) ∧
        (∀ z ∈ P1, z ∈ S → z = s1) ∧
        (∀ z ∈ P2, z ∈ S → z = s2) := by
  classical
  let Gy := G.induce {v : V | v ≠ y}
  have hGy_conn : Gy.Connected := h2.2 y
  let Ax : Finset {v : V // v ≠ y} := {⟨x, hxy⟩}
  let BS : Finset {v : V // v ≠ y} := univ.filter (fun v => v.1 ∈ S)
  have hBS_ne : BS.Nonempty := by
    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨s, fun h => hyS (h ▸ hs)⟩, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  have hAx_disj : Disjoint Ax BS := by
    rw [Finset.disjoint_left]
    intro a ha haB
    rw [mem_singleton.mp ha] at haB
    exact hxS (mem_filter.mp haB).2
  obtain ⟨ax, hax, bs1, hbs1, Lp, hLp, _, hLp_B⟩ :=
    exists_minimal_bridge hGy_conn Ax BS (Finset.singleton_nonempty _) hBS_ne hAx_disj
  have hax_eq : ax = ⟨x, hxy⟩ := mem_singleton.mp hax
  subst hax_eq
  let s1 : V := bs1.1
  have hs1S : s1 ∈ S := (mem_filter.mp hbs1).2
  let P : List V := Lp.map Subtype.val
  have hP : IsSimplePath G x s1 P :=
    hLp.map Subtype.val svi (fun _ _ h => h)
  have hy_notP : y ∉ P := by
    intro hyP; obtain ⟨v, _, hv⟩ := List.mem_map.mp hyP; exact v.2 hv
  have hP_S : ∀ z ∈ P, z ∈ S → z = s1 := by
    intro z hz hzS
    obtain ⟨v, hvLp, rfl⟩ := List.mem_map.mp hz
    exact congrArg Subtype.val (hLp_B v hvLp (mem_filter.mpr ⟨mem_univ _, hzS⟩))
  have trim_to_S : ∀ {u1 u2 t1 t2 : V} {Q1 Q2 : List V},
      u1 ∉ S → u2 ∉ S → t1 ∈ S → t2 ∈ S → t1 ≠ t2 →
      IsSimplePath G u1 t1 Q1 → IsSimplePath G u2 t2 Q2 →
      (∀ z ∈ Q1, z ∉ Q2) →
      ∃ r1 ∈ S, ∃ r2 ∈ S, r1 ≠ r2 ∧
        ∃ R1 R2 : List V,
          IsSimplePath G u1 r1 R1 ∧ IsSimplePath G u2 r2 R2 ∧
          (∀ z ∈ R1, z ∉ R2) ∧
          (∀ z ∈ R1, z ∈ S → z = r1) ∧
          (∀ z ∈ R2, z ∈ S → z = r2) := by
    intro u1 u2 t1 t2 Q1 Q2 _ _ ht1 ht2 _ hQ1 hQ2 hdisjQ
    have trim1 : ∀ {u t : V} {Q : List V}, t ∈ S → IsSimplePath G u t Q →
        ∃ r ∈ S, ∃ R : List V, IsSimplePath G u r R ∧ (∀ z ∈ R, z ∈ Q) ∧
          (∀ z ∈ R, z ∈ S → z = r) := by
      intro u t Q ht hQ
      have hexS : ∃ n : ℕ, ∃ r ∈ S, ∃ R : List V,
          IsSimplePath G u r R ∧ (∀ z ∈ R, z ∈ Q) ∧ R.length = n :=
        ⟨Q.length, t, ht, Q, hQ, fun _ hz => hz, rfl⟩
      obtain ⟨r, hr, R, hR, hRsub, hRlen⟩ := Nat.find_spec hexS
      refine ⟨r, hr, R, hR, hRsub, fun z hz hzS => ?_⟩
      by_contra hzr
      obtain ⟨R1, R2, hEq, hR1, _, _⟩ := isSimplePath_split hR hz
      have hR2_ne : R2 ≠ [] := by
        intro hnil; rw [hnil] at hEq
        have := hR.2.2.1; rw [hEq, List.getLast?_concat] at this
        exact hzr (Option.some.inj this)
      have hlt : (R1 ++ [z]).length < Nat.find hexS := by
        rw [← hRlen, hEq]
        simp only [List.length_append, List.length_cons, List.length_nil]
        have := List.length_pos_of_ne_nil hR2_ne
        omega
      exact Nat.find_min hexS hlt ⟨z, hzS, R1 ++ [z], hR1, fun w hw => hRsub w (by
        rw [hEq]; rcases List.mem_append.mp hw with h1 | h2
        · exact List.mem_append_left _ h1
        · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..)), rfl⟩
    obtain ⟨r1, hr1, R1, hR1, hsub1, hmin1⟩ := trim1 ht1 hQ1
    obtain ⟨r2, hr2, R2, hR2, hsub2, hmin2⟩ := trim1 ht2 hQ2
    have hdisjR : ∀ z ∈ R1, z ∉ R2 := fun z hz1 hz2 => hdisjQ z (hsub1 z hz1) (hsub2 z hz2)
    have hrne : r1 ≠ r2 := fun heq => hdisjR r1 hR1.last_mem (heq ▸ hR2.last_mem)
    exact ⟨r1, hr1, r2, hr2, hrne, R1, R2, hR1, hR2, hdisjR, hmin1, hmin2⟩
  let Done : Prop :=
    ∃ s1' ∈ S, ∃ s2' ∈ S, s1' ≠ s2' ∧
      ∃ P1 P2 : List V,
        IsSimplePath G x s1' P1 ∧ IsSimplePath G y s2' P2 ∧
        (∀ z ∈ P1, z ∉ P2) ∧
        (∀ z ∈ P1, z ∈ S → z = s1') ∧
        (∀ z ∈ P2, z ∈ S → z = s2')
  have hPlen : 2 ≤ P.length := by
    have hne : x ≠ s1 := fun h => hxS (h ▸ hs1S)
    cases hPeq : P with
    | nil => exact absurd hPeq hP.ne_nil
    | cons h1 t1 =>
      cases t1 with
      | nil =>
        have h1x : h1 = x := Option.some.inj (by simpa [hPeq] using hP.2.1)
        have h1s : h1 = s1 := Option.some.inj (by simpa [hPeq] using hP.2.2.1)
        exact absurd (h1x.symm.trans h1s) hne
      | cons h2 t2 => simp
  have hTailP_path : ∀ i (hi : i < P.length), IsSimplePath G (P[i]'hi) s1 (P.drop i) := by
    intro i hi
    generalize hv : P[i]'hi = v
    obtain ⟨L1, L2, hEq, _, hL2, _⟩ := isSimplePath_split hP (hv ▸ List.getElem_mem hi)
    have hlen1 : L1.length = i := by
      have hlenP : L1.length < P.length := by rw [hEq]; simp
      have hget : P[L1.length]'hlenP = P[i]'hi := by
        rw [hv]
        simp [hEq]
      exact (List.Nodup.getElem_inj_iff hP.1).mp hget
    have hdrop : P.drop i = v :: L2 := by
      rw [hEq, ← hlen1, List.drop_left]
    rw [hdrop]
    exact hL2
  have hPrefP_path : ∀ i (hi : i < P.length), IsSimplePath G x (P[i]'hi) (P.take (i + 1)) := by
    intro i hi
    generalize hv : P[i]'hi = v
    obtain ⟨L1, L2, hEq, hL1, _, _⟩ := isSimplePath_split hP (hv ▸ List.getElem_mem hi)
    have hlen1 : L1.length = i := by
      have hlenP : L1.length < P.length := by rw [hEq]; simp
      have hget : P[L1.length]'hlenP = P[i]'hi := by
        rw [hv]
        simp [hEq]
      exact (List.Nodup.getElem_inj_iff hP.1).mp hget
    have htake : P.take (i + 1) = L1 ++ [v] := by
      have hEq' : P = (L1 ++ [v]) ++ L2 := by simpa [List.append_assoc] using hEq
      have hlen' : i + 1 = (L1 ++ [v]).length := by simp [hlen1]
      rw [hEq', hlen', List.take_left]
    rw [htake]
    exact hL1
  have hstep : ∀ d : ℕ, ∀ (u v : V), ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      ∀ (a k : ℕ) (ha : a < k) (hk : k < P.length), P.length - 1 - k ≤ d →
      ∀ (A B : List V),
        IsSimplePath G u (P[a]'(by omega)) A →
        IsSimplePath G v (P[k]'hk) B →
        (∀ z ∈ A, z ∉ B) →
        (∀ z ∈ A, z ∈ P.drop a → z = P[a]'(by omega)) →
        (∀ z ∈ B, z ∈ P.drop a → z = P[k]'hk) →
        Done := by
    intro d
    induction d with
    | zero =>
      intro u v huv a k ha hk hkm A B hA hB hAB hAP hBP
      have hkeq : k = P.length - 1 := by omega
      have hPk_eq : P[k]'hk = s1 := by
        have := hP.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
        have h1 := Option.some.inj this
        have h2 : P[k]'hk = P[P.length - 1]'(by omega) := by congr 1
        exact h2.trans h1
      let vk := P[k]'hk
      let Gvk := G.induce {w : V | w ≠ vk}
      have hGvk_conn : Gvk.Connected := h2.2 vk
      let midP : List V := (P.drop a).take (k - a)
      have hmid_len : midP.length = k - a := by simp [midP]; omega
      have hvk_not_A : vk ∉ A := fun h => hAB vk h hB.last_mem
      have hvk_not_mid : vk ∉ midP := by
        intro hmem
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmem
        have hjlt : j < k - a := by omega
        simp only [midP, List.getElem_take, List.getElem_drop] at hjEq
        have := (List.Nodup.getElem_inj_iff hP.1).mp hjEq; omega
      let U : Finset {w : V // w ≠ vk} :=
        univ.filter fun w => w.1 ∈ A ∨ w.1 ∈ midP ∨ w.1 ∈ B
      let T : Finset {w : V // w ≠ vk} :=
        univ.filter fun w => w.1 ∈ S ∧ w.1 ≠ s1
      have hU_ne : U.Nonempty :=
        ⟨⟨P[a]'(by omega), fun h => hvk_not_A (h ▸ hA.last_mem)⟩,
          mem_filter.mpr ⟨mem_univ _, Or.inl hA.last_mem⟩⟩
      have hT_ne : T.Nonempty := by
        have hcard : 0 < (S.erase s1).card := by rw [card_erase_of_mem hs1S]; omega
        obtain ⟨s2, hs2⟩ := card_pos.mp hcard
        rcases mem_erase.mp hs2 with ⟨hs2ne, hs2S⟩
        exact ⟨⟨s2, by show s2 ≠ P[k]'hk; rw [hPk_eq]; exact hs2ne⟩, mem_filter.mpr ⟨mem_univ _, hs2S, hs2ne⟩⟩
      have hbridge : ∃ w : V, w ≠ vk ∧ (w ∈ A ∨ w ∈ midP ∨ w ∈ B) ∧
          ∃ s2 ∈ S, s2 ≠ s1 ∧ ∃ R : List V,
            IsSimplePath G w s2 R ∧ vk ∉ R ∧
            (∀ z ∈ R, (z ∈ A ∨ z ∈ midP ∨ z ∈ B) → z = w) := by
        by_cases hUT : Disjoint U T
        · obtain ⟨uw, huw, ts2, hts2, Lr, hLr, hLrU, _⟩ :=
            exists_minimal_bridge hGvk_conn U T hU_ne hT_ne hUT
          refine ⟨uw.1, uw.2, (mem_filter.mp huw).2,
            ts2.1, (mem_filter.mp hts2).2.1, (mem_filter.mp hts2).2.2,
            Lr.map Subtype.val, hLr.map Subtype.val svi (fun _ _ h => h),
            ?_, ?_⟩
          · intro hmem; obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem; exact z.2 hz
          · intro z hz hzU
            obtain ⟨z', hz'L, rfl⟩ := List.mem_map.mp hz
            exact congrArg Subtype.val (hLrU z' hz'L (mem_filter.mpr ⟨mem_univ _, hzU⟩))
        · rw [Finset.not_disjoint_iff] at hUT
          obtain ⟨uw, huwU, huwT⟩ := hUT
          refine ⟨uw.1, uw.2, (mem_filter.mp huwU).2,
            uw.1, (mem_filter.mp huwT).2.1, (mem_filter.mp huwT).2.2,
            [uw.1], isSimplePath_singleton G uw.1,
            by simp [uw.2.symm], fun z hz _ => List.mem_singleton.mp hz⟩
      obtain ⟨w, hw_ne_vk, hwU, s2, hs2S, hs2_ne_s1, R, hR, hvk_notR, hR_min⟩ := hbridge
      have finish_uv : ∀ {r1 r2 : V} {Q1 Q2 : List V},
          r1 ∈ S → r2 ∈ S → r1 ≠ r2 →
          IsSimplePath G u r1 Q1 → IsSimplePath G v r2 Q2 →
          (∀ z ∈ Q1, z ∉ Q2) → Done := by
        intro r1 r2 Q1 Q2 hr1 hr2 hrne hQ1 hQ2 hdisjQ
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact trim_to_S hxS hyS hr1 hr2 hrne hQ1 hQ2 hdisjQ
        · obtain ⟨t1, ht1, t2, ht2, htne, R1, R2, hR1, hR2, hdisjR, hmin1, hmin2⟩ :=
            trim_to_S hyS hxS hr1 hr2 hrne hQ1 hQ2 hdisjQ
          exact ⟨t2, ht2, t1, ht1, htne.symm, R2, R1, hR2, hR1,
            fun z hz2 hz1 => hdisjR z hz1 hz2, hmin2, hmin1⟩
      rcases hwU with hwA | hwMid | hwB
      · obtain ⟨A1, _, hAeq, hA1, _, _⟩ := isSimplePath_split hA hwA
        have hA1_sub : ∀ z ∈ A1 ++ [w], z ∈ A := fun z hz => by
          rw [hAeq]; rcases List.mem_append.mp hz with h1 | h2
          · exact List.mem_append_left _ h1
          · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..)
        obtain ⟨Q1, hQ1, hQ1sub, _⟩ := isSimplePath_splice_at hA1 hR
          (fun z hz1 hz2 => hR_min z hz2 (Or.inl (hA1_sub z hz1)))
        have hdisj : ∀ z ∈ Q1, z ∉ B := fun z hz hzB => by
          rcases hQ1sub z hz with hz1 | hz2
          · exact hAB z (hA1_sub z hz1) hzB
          · exact hAB w hwA (hR_min z hz2 (Or.inr (Or.inr hzB)) ▸ hzB)
        exact finish_uv hs2S hs1S hs2_ne_s1 hQ1 (hPk_eq ▸ hB) hdisj
      · have hmid_sub_drop : ∀ z ∈ midP, z ∈ P.drop a := fun z hz => List.mem_of_mem_take hz
        have hw_drop : w ∈ P.drop a := hmid_sub_drop w hwMid
        obtain ⟨P1, P2, hPeq, hP1, _, _⟩ := isSimplePath_split (hTailP_path a (by omega)) hw_drop
        have hP1_mid : ∀ z ∈ P1 ++ [w], z ∈ midP := by
          intro z hz
          obtain ⟨iw, hiw, hiwEq⟩ := List.mem_iff_getElem.mp hwMid
          have hiw_lt : iw < k - a := by omega
          have hw_idx : P1.length = iw := by
            have h1 : (P.drop a)[P1.length]'(by rw [hPeq]; simp) = w := by simp [hPeq]
            have h2 : (P.drop a)[iw]'(by simp; omega) = w := by simpa [midP] using hiwEq
            exact (List.Nodup.getElem_inj_iff (hTailP_path a (by omega)).1).mp (h1.trans h2.symm)
          obtain ⟨iz, hiz, hizEq⟩ := List.mem_iff_getElem.mp hz
          have hiz_le : iz ≤ iw := by simp at hiz; omega
          have hget : (P.drop a)[iz]'(by simp; omega) = z := by
            have hpre : (P1 ++ [w]) ++ P2 = P.drop a := by simpa [List.append_assoc] using hPeq.symm
            rw [← hizEq]
            have : ((P1 ++ [w]) ++ P2)[iz]'(by rw [hpre]; simp; omega) = (P1 ++ [w])[iz]'hiz :=
              List.getElem_append_left hiz
            simpa [hpre] using this
          rw [← hget]
          have htl : iz < midP.length := by omega
          have : midP[iz]'htl = (P.drop a)[iz]'(by simp; omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem htl
        obtain ⟨AP1, hAP1, hAP1sub, _⟩ := isSimplePath_splice_at hA hP1
          (fun z hzA hzP1 => hAP z hzA (hmid_sub_drop z (hP1_mid z hzP1)))
        obtain ⟨Q1, hQ1, hQ1sub, _⟩ := isSimplePath_splice_at hAP1 hR (fun z hz1 hz2 => by
          rcases hAP1sub z hz1 with hzA | hzP1
          · exact hR_min z hz2 (Or.inl hzA)
          · exact hR_min z hz2 (Or.inr (Or.inl (hP1_mid z hzP1))))
        have hdisj : ∀ z ∈ Q1, z ∉ B := fun z hz hzB => by
          rcases hQ1sub z hz with hz1 | hz2
          · rcases hAP1sub z hz1 with hzA | hzP1
            · exact hAB z hzA hzB
            · have hzvk : z = vk := hBP z hzB (hmid_sub_drop z (hP1_mid z hzP1))
              exact hvk_not_mid (hzvk ▸ hP1_mid z hzP1)
          · exact hw_ne_vk (hBP w (hR_min z hz2 (Or.inr (Or.inr hzB)) ▸ hzB) hw_drop)
        exact finish_uv hs2S hs1S hs2_ne_s1 hQ1 (hPk_eq ▸ hB) hdisj
      · obtain ⟨B1, B2, hBeq, hB1, _, _⟩ := isSimplePath_split hB hwB
        have hB1_sub : ∀ z ∈ B1 ++ [w], z ∈ B := fun z hz => by
          rw [hBeq]; rcases List.mem_append.mp hz with h1 | h2
          · exact List.mem_append_left _ h1
          · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..)
        obtain ⟨Q2, hQ2, hQ2sub, _⟩ := isSimplePath_splice_at hB1 hR
          (fun z hz1 hz2 => hR_min z hz2 (Or.inr (Or.inr (hB1_sub z hz1))))
        obtain ⟨Q1, hQ1, hQ1sub, _⟩ := isSimplePath_splice_at hA (hTailP_path a (by omega)) hAP
        have hvk_not_Q2 : vk ∉ Q2 := by
          intro hvk2
          rcases hQ2sub vk hvk2 with h1 | h2
          · rcases List.mem_append.mp h1 with hvkB1 | hvkW
            · have hndB := List.nodup_append.mp (hBeq ▸ hB.1)
              have hvk_rest : vk ∈ w :: B2 := by
                have hlast := hB.2.2.1
                rw [hBeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
                exact List.mem_of_getLast? hlast
              exact hndB.2.2 vk hvkB1 vk hvk_rest rfl
            · exact hw_ne_vk (List.mem_singleton.mp hvkW).symm
          · exact hvk_notR h2
        have hdisj : ∀ z ∈ Q1, z ∉ Q2 := fun z hz1 hz2 => by
          rcases hQ1sub z hz1 with hzA | hzD
          · rcases hQ2sub z hz2 with hzB1 | hzR
            · exact hAB z hzA (hB1_sub z hzB1)
            · exact hAB w (hR_min z hzR (Or.inl hzA) ▸ hzA) hwB
          · rcases hQ2sub z hz2 with hzB1 | hzR
            · have hzvk : z = vk := hBP z (hB1_sub z hzB1) hzD
              exact hvk_not_Q2 (hzvk ▸ hz2)
            · have hzne : z ≠ vk := fun h => hvk_notR (h ▸ hzR)
              have hzMid : z ∈ midP := by
                obtain ⟨iz, hiz, hizEq⟩ := List.mem_iff_getElem.mp hzD
                have hlenD : (P.drop a).length = P.length - a := List.length_drop
                have hiz_lt : iz < k - a := by
                  by_contra hge
                  have hiz_eq : iz = k - a := by omega
                  have : (P.drop a)[iz]'hiz = vk := by
                    simp only [List.getElem_drop, vk]; congr 1; omega
                  exact hzne (hizEq.symm.trans this)
                have htl : iz < midP.length := by omega
                have : midP[iz]'htl = z := by rw [← hizEq]; exact List.getElem_take
                rw [← this]; exact List.getElem_mem htl
              exact hw_ne_vk (hBP w hwB (hR_min z hzR (Or.inr (Or.inl hzMid)) ▸ hzD))
        exact finish_uv hs1S hs2S hs2_ne_s1.symm hQ1 hQ2 hdisj
    | succ d ih =>
      intro u v huv a k ha hk hkm A B hA hB hAB hAP hBP
      by_cases hkeq : k = P.length - 1
      · exact ih u v huv a k ha hk (by omega) A B hA hB hAB hAP hBP
      · let vk := P[k]'hk
        let Gvk := G.induce {w : V | w ≠ vk}
        have hGvk_conn : Gvk.Connected := h2.2 vk
        let midP : List V := (P.drop a).take (k - a)
        let afterP : List V := P.drop (k + 1)
        have hmid_len : midP.length = k - a := by simp [midP]; omega
        have hafter_len : afterP.length = P.length - (k + 1) := List.length_drop
        have hvk_not_A : vk ∉ A := fun h => hAB vk h hB.last_mem
        have hvk_not_mid : vk ∉ midP := by
          intro hmem
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmem
          have hjlt : j < k - a := by omega
          simp only [midP, List.getElem_take, List.getElem_drop] at hjEq
          have := (List.Nodup.getElem_inj_iff hP.1).mp hjEq; omega
        let U : Finset {w : V // w ≠ vk} :=
          univ.filter fun w => w.1 ∈ A ∨ w.1 ∈ midP ∨ w.1 ∈ B
        let T : Finset {w : V // w ≠ vk} :=
          univ.filter fun w => w.1 ∈ afterP ∨ (w.1 ∈ S ∧ w.1 ≠ s1)
        have hU_ne : U.Nonempty :=
          ⟨⟨P[a]'(by omega), fun h => hvk_not_A (h ▸ hA.last_mem)⟩,
            mem_filter.mpr ⟨mem_univ _, Or.inl hA.last_mem⟩⟩
        have hT_ne : T.Nonempty := by
          have hne : P[k + 1]'(by omega) ≠ vk := fun h => by
            have := (List.Nodup.getElem_inj_iff hP.1).mp h; omega
          have h0 : 0 < afterP.length := by omega
          have hmem : P[k + 1]'(by omega) ∈ afterP := by
            have : afterP[0]'h0 = P[k + 1]'(by omega) := by simp [afterP]
            rw [← this]; exact List.getElem_mem h0
          exact ⟨⟨P[k + 1]'(by omega), hne⟩, mem_filter.mpr ⟨mem_univ _, Or.inl hmem⟩⟩
        have hbridge : ∃ w : V, w ≠ vk ∧ (w ∈ A ∨ w ∈ midP ∨ w ∈ B) ∧
            ∃ z : V, (z ∈ afterP ∨ (z ∈ S ∧ z ≠ s1)) ∧ ∃ R : List V,
              IsSimplePath G w z R ∧ vk ∉ R ∧
              (∀ t ∈ R, (t ∈ A ∨ t ∈ midP ∨ t ∈ B) → t = w) ∧
              (∀ t ∈ R, (t ∈ afterP ∨ (t ∈ S ∧ t ≠ s1)) → t = z) := by
          by_cases hUT : Disjoint U T
          · obtain ⟨uw, huw, tz, htz, Lr, hLr, hLrU, hLrT⟩ :=
              exists_minimal_bridge hGvk_conn U T hU_ne hT_ne hUT
            refine ⟨uw.1, uw.2, (mem_filter.mp huw).2,
              tz.1, (mem_filter.mp htz).2,
              Lr.map Subtype.val, hLr.map Subtype.val svi (fun _ _ h => h),
              ?_, ?_, ?_⟩
            · intro hmem; obtain ⟨q, _, hq⟩ := List.mem_map.mp hmem; exact q.2 hq
            · intro t ht htU
              obtain ⟨q, hqL, rfl⟩ := List.mem_map.mp ht
              exact congrArg Subtype.val (hLrU q hqL (mem_filter.mpr ⟨mem_univ _, htU⟩))
            · intro t ht htT
              obtain ⟨q, hqL, rfl⟩ := List.mem_map.mp ht
              exact congrArg Subtype.val (hLrT q hqL (mem_filter.mpr ⟨mem_univ _, htT⟩))
          · rw [Finset.not_disjoint_iff] at hUT
            obtain ⟨uw, huwU, huwT⟩ := hUT
            refine ⟨uw.1, uw.2, (mem_filter.mp huwU).2,
              uw.1, (mem_filter.mp huwT).2,
              [uw.1], isSimplePath_singleton G uw.1,
              by simp [uw.2.symm], fun t ht _ => List.mem_singleton.mp ht,
              fun t ht _ => List.mem_singleton.mp ht⟩
        obtain ⟨w, hw_ne_vk, hwU, z, hzT, R, hR, hvk_notR, hR_U, hR_T⟩ := hbridge
        have finish_uv : ∀ {r1 r2 : V} {Q1 Q2 : List V},
            r1 ∈ S → r2 ∈ S → r1 ≠ r2 →
            IsSimplePath G u r1 Q1 → IsSimplePath G v r2 Q2 →
            (∀ q ∈ Q1, q ∉ Q2) → Done := by
          intro r1 r2 Q1 Q2 hr1 hr2 hrne hQ1 hQ2 hdisjQ
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact trim_to_S hxS hyS hr1 hr2 hrne hQ1 hQ2 hdisjQ
          · obtain ⟨t1, ht1, t2, ht2, htne, R1, R2, hR1, hR2, hdisjR, hmin1, hmin2⟩ :=
              trim_to_S hyS hxS hr1 hr2 hrne hQ1 hQ2 hdisjQ
            exact ⟨t2, ht2, t1, ht1, htne.symm, R2, R1, hR2, hR1,
              fun q hq2 hq1 => hdisjR q hq1 hq2, hmin2, hmin1⟩
        have dropk_sub_dropa : ∀ q ∈ P.drop k, q ∈ P.drop a := by
          intro q hq
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hq
          have hja : k - a + j < (P.drop a).length := by simp at hj ⊢; omega
          have : (P.drop a)[k - a + j]'hja = q := by
            rw [← hjEq]; simp only [List.getElem_drop]; congr 1; omega
          rw [← this]; exact List.getElem_mem hja
        have after_in_drop : ∀ q ∈ afterP, q ∈ P.drop a ∧ q ≠ P[a]'(by omega) ∧ q ≠ vk := by
          intro q hq
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hq
          simp only [afterP, List.getElem_drop] at hjEq
          refine ⟨?_, ?_, ?_⟩
          · have hja : k + 1 - a + j < (P.drop a).length := by simp; omega
            have : (P.drop a)[k + 1 - a + j]'hja = q := by
              rw [← hjEq]; simp only [List.getElem_drop]; congr 1; omega
            rw [← this]; exact List.getElem_mem hja
          · intro hqa; have := (List.Nodup.getElem_inj_iff hP.1).mp (hjEq.trans hqa); omega
          · intro hqk; have := (List.Nodup.getElem_inj_iff hP.1).mp (hjEq.trans hqk); omega
        have after_not_A : ∀ q ∈ afterP, q ∉ A := fun q hq hqA =>
          (after_in_drop q hq).2.1 (hAP q hqA (after_in_drop q hq).1)
        have after_not_B : ∀ q ∈ afterP, q ∉ B := fun q hq hqB =>
          (after_in_drop q hq).2.2 (hBP q hqB (after_in_drop q hq).1)
        have mid_sub_drop : ∀ q ∈ midP, q ∈ P.drop a := fun q hq => List.mem_of_mem_take hq
        have after_not_mid : ∀ q ∈ afterP, q ∉ midP := fun q hq hqM => by
          obtain ⟨j1, hj1, hj1Eq⟩ := List.mem_iff_getElem.mp hq
          obtain ⟨j2, hj2, hj2Eq⟩ := List.mem_iff_getElem.mp hqM
          have hj2lt : j2 < k - a := by omega
          simp only [afterP, List.getElem_drop] at hj1Eq
          simp only [midP, List.getElem_take, List.getElem_drop] at hj2Eq
          have := (List.Nodup.getElem_inj_iff hP.1).mp (hj1Eq.trans hj2Eq.symm); omega
        have mk_B_s1 : ∃ Bs1 : List V, IsSimplePath G v s1 Bs1 ∧
            (∀ q ∈ Bs1, q ∈ B ∨ q ∈ afterP) := by
          obtain ⟨Bs1, hBs1, hBs1sub, _⟩ := isSimplePath_splice_at hB (hTailP_path k hk)
            (fun q hqB hqDk => hBP q hqB (dropk_sub_dropa q hqDk))
          refine ⟨Bs1, hBs1, fun q hq => ?_⟩
          rcases hBs1sub q hq with h1 | h2
          · exact Or.inl h1
          · rw [List.drop_eq_getElem_cons hk] at h2
            rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inl hB.last_mem
            · exact Or.inr h3
        by_cases hwAM : w ∈ A ∨ w ∈ midP
        · have hQ1_ex : ∃ Q1 : List V, IsSimplePath G u z Q1 ∧
              (∀ q ∈ Q1, q ∈ A ∨ q ∈ midP ∨ q ∈ R) := by
            rcases hwAM with hwA | hwMid
            · obtain ⟨A1, _, hAeq, hA1, _, _⟩ := isSimplePath_split hA hwA
              have hA1_sub : ∀ q ∈ A1 ++ [w], q ∈ A := fun q hq => by
                rw [hAeq]; rcases List.mem_append.mp hq with h1 | h2
                · exact List.mem_append_left _ h1
                · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..)
              obtain ⟨Q1, hQ1, hQ1sub, _⟩ := isSimplePath_splice_at hA1 hR
                (fun q hq1 hq2 => hR_U q hq2 (Or.inl (hA1_sub q hq1)))
              exact ⟨Q1, hQ1, fun q hq => by
                rcases hQ1sub q hq with h1 | h2
                · exact Or.inl (hA1_sub q h1)
                · exact Or.inr (Or.inr h2)⟩
            · have hw_drop : w ∈ P.drop a := mid_sub_drop w hwMid
              obtain ⟨P1, P2, hPeq, hP1, _, _⟩ := isSimplePath_split (hTailP_path a (by omega)) hw_drop
              have hP1_mid : ∀ q ∈ P1 ++ [w], q ∈ midP := by
                intro q hq
                obtain ⟨iw, hiw, hiwEq⟩ := List.mem_iff_getElem.mp hwMid
                have hiw_lt : iw < k - a := by omega
                have hw_idx : P1.length = iw := by
                  have h1 : (P.drop a)[P1.length]'(by rw [hPeq]; simp) = w := by simp [hPeq]
                  have h2 : (P.drop a)[iw]'(by simp; omega) = w := by simpa [midP] using hiwEq
                  exact (List.Nodup.getElem_inj_iff (hTailP_path a (by omega)).1).mp (h1.trans h2.symm)
                obtain ⟨iq, hiq, hiqEq⟩ := List.mem_iff_getElem.mp hq
                have hiq_le : iq ≤ iw := by simp at hiq; omega
                have hget : (P.drop a)[iq]'(by simp; omega) = q := by
                  have hpre : (P1 ++ [w]) ++ P2 = P.drop a := by simpa [List.append_assoc] using hPeq.symm
                  rw [← hiqEq]
                  have : ((P1 ++ [w]) ++ P2)[iq]'(by rw [hpre]; simp; omega) = (P1 ++ [w])[iq]'hiq :=
                    List.getElem_append_left hiq
                  simpa [hpre] using this
                rw [← hget]
                have htl : iq < midP.length := by omega
                have : midP[iq]'htl = (P.drop a)[iq]'(by simp; omega) := List.getElem_take
                rw [← this]; exact List.getElem_mem htl
              obtain ⟨AP1, hAP1, hAP1sub, _⟩ := isSimplePath_splice_at hA hP1
                (fun q hqA hqP1 => hAP q hqA (mid_sub_drop q (hP1_mid q hqP1)))
              obtain ⟨Q1, hQ1, hQ1sub, _⟩ := isSimplePath_splice_at hAP1 hR (fun q hq1 hq2 => by
                rcases hAP1sub q hq1 with hqA | hqP1
                · exact hR_U q hq2 (Or.inl hqA)
                · exact hR_U q hq2 (Or.inr (Or.inl (hP1_mid q hqP1))))
              exact ⟨Q1, hQ1, fun q hq => by
                rcases hQ1sub q hq with h1 | h2
                · rcases hAP1sub q h1 with hA' | hP1'
                  · exact Or.inl hA'
                  · exact Or.inr (Or.inl (hP1_mid q hP1'))
                · exact Or.inr (Or.inr h2)⟩
          obtain ⟨Q1, hQ1, hQ1_sub⟩ := hQ1_ex
          have hQ1_disj_B : ∀ q ∈ Q1, q ∉ B := fun q hq hqB => by
            rcases hQ1_sub q hq with hqA | hqM | hqR
            · exact hAB q hqA hqB
            · have hqvk : q = vk := hBP q hqB (mid_sub_drop q hqM)
              exact hvk_not_mid (hqvk ▸ hqM)
            · have hqw := hR_U q hqR (Or.inr (Or.inr hqB))
              rcases hwAM with hwA | hwM
              · exact hAB w hwA (hqw ▸ hqB)
              · exact hw_ne_vk (hBP w (hqw ▸ hqB) (mid_sub_drop w hwM))
          rcases hzT with hzAfter | ⟨hzS, hzne⟩
          · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hzAfter
            simp only [afterP, List.getElem_drop] at hjEq
            let k' : ℕ := k + 1 + j
            have hk' : k' < P.length := by omega
            have hz_eq : P[k']'hk' = z := hjEq
            have huv_swap : (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by
              rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
            have hQ1' : IsSimplePath G u (P[k']'hk') Q1 := by rw [hz_eq]; exact hQ1
            refine ih v u huv_swap k k' (by omega) hk' (by omega) B Q1 hB hQ1'
              (fun q hqB hqQ1 => hQ1_disj_B q hqQ1 hqB)
              (fun q hqB hqDk => hBP q hqB (dropk_sub_dropa q hqDk)) ?_
            intro q hqQ1 hqDk
            rw [List.drop_eq_getElem_cons hk] at hqDk
            rcases List.mem_cons.mp hqDk with rfl | hqAfter
            · exact absurd hB.last_mem (hQ1_disj_B vk hqQ1)
            · rcases hQ1_sub q hqQ1 with hqA | hqM | hqR
              · exact absurd hqA (after_not_A q hqAfter)
              · exact absurd hqM (after_not_mid q hqAfter)
              · exact (hR_T q hqR (Or.inl hqAfter)).trans hz_eq.symm
          · obtain ⟨Bs1, hBs1, hBs1_sub⟩ := mk_B_s1
            have hdisj : ∀ q ∈ Q1, q ∉ Bs1 := fun q hq1 hq2 => by
              rcases hBs1_sub q hq2 with hqB | hqAfter
              · exact hQ1_disj_B q hq1 hqB
              · rcases hQ1_sub q hq1 with hqA | hqM | hqR
                · exact after_not_A q hqAfter hqA
                · exact after_not_mid q hqAfter hqM
                · exact hzne (hP_S z (hR_T q hqR (Or.inl hqAfter) ▸ List.mem_of_mem_drop hqAfter) hzS)
            exact finish_uv hzS hs1S hzne hQ1 hBs1 hdisj
        · have hwB : w ∈ B := by
            rcases hwU with h1 | h2 | h3
            · exact absurd (Or.inl h1) hwAM
            · exact absurd (Or.inr h2) hwAM
            · exact h3
          obtain ⟨B1, B2, hBeq, hB1, _, _⟩ := isSimplePath_split hB hwB
          have hB1_sub : ∀ q ∈ B1 ++ [w], q ∈ B := fun q hq => by
            rw [hBeq]; rcases List.mem_append.mp hq with h1 | h2
            · exact List.mem_append_left _ h1
            · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..)
          obtain ⟨Q2, hQ2, hQ2sub, _⟩ := isSimplePath_splice_at hB1 hR
            (fun q hq1 hq2 => hR_U q hq2 (Or.inr (Or.inr (hB1_sub q hq1))))
          have hQ2_disj_A : ∀ q ∈ A, q ∉ Q2 := fun q hqA hq2 => by
            rcases hQ2sub q hq2 with hqB1 | hqR
            · exact hAB q hqA (hB1_sub q hqB1)
            · exact hwAM (Or.inl (hR_U q hqR (Or.inl hqA) ▸ hqA))
          have hQ2_disj_mid : ∀ q ∈ midP, q ∉ Q2 := fun q hqM hq2 => by
            rcases hQ2sub q hq2 with hqB1 | hqR
            · have hqvk : q = vk := hBP q (hB1_sub q hqB1) (mid_sub_drop q hqM)
              exact hvk_not_mid (hqvk ▸ hqM)
            · exact hwAM (Or.inr (hR_U q hqR (Or.inr (Or.inl hqM)) ▸ hqM))
          have hvk_not_Q2 : vk ∉ Q2 := fun hvk2 => by
            rcases hQ2sub vk hvk2 with h1 | h2
            · rcases List.mem_append.mp h1 with hvkB1 | hvkW
              · have hndB := List.nodup_append.mp (hBeq ▸ hB.1)
                have hvk_rest : vk ∈ w :: B2 := by
                  have hlast := hB.2.2.1
                  rw [hBeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
                  exact List.mem_of_getLast? hlast
                exact hndB.2.2 vk hvkB1 vk hvk_rest rfl
              · exact hw_ne_vk (List.mem_singleton.mp hvkW).symm
            · exact hvk_notR h2
          rcases hzT with hzAfter | ⟨hzS, hzne⟩
          · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hzAfter
            simp only [afterP, List.getElem_drop] at hjEq
            let k' : ℕ := k + 1 + j
            have hk' : k' < P.length := by omega
            have hz_eq : P[k']'hk' = z := hjEq
            have hQ2' : IsSimplePath G v (P[k']'hk') Q2 := by rw [hz_eq]; exact hQ2
            refine ih u v huv a k' (by omega) hk' (by omega) A Q2 hA hQ2' hQ2_disj_A hAP ?_
            intro q hqQ2 hqDa
            obtain ⟨iq, hiq, hiqEq⟩ := List.mem_iff_getElem.mp hqDa
            have hlenDa : (P.drop a).length = P.length - a := List.length_drop
            by_cases hlt : iq < k - a
            · have htl : iq < midP.length := by omega
              have hqM : q ∈ midP := by
                have : midP[iq]'htl = q := by rw [← hiqEq]; exact List.getElem_take
                rw [← this]; exact List.getElem_mem htl
              exact absurd hqQ2 (hQ2_disj_mid q hqM)
            · by_cases heq : iq = k - a
              · have hqvk : q = vk := by
                  rw [← hiqEq]; simp only [List.getElem_drop, vk]; congr 1; omega
                exact absurd (hqvk ▸ hqQ2) hvk_not_Q2
              · have hqAfter : q ∈ afterP := by
                  have hja : iq - (k + 1 - a) < afterP.length := by omega
                  have : afterP[iq - (k + 1 - a)]'hja = q := by
                    rw [← hiqEq]; simp only [afterP, List.getElem_drop]; congr 1; omega
                  rw [← this]; exact List.getElem_mem hja
                rcases hQ2sub q hqQ2 with hqB1 | hqR
                · exact absurd (hB1_sub q hqB1) (after_not_B q hqAfter)
                · exact (hR_T q hqR (Or.inl hqAfter)).trans hz_eq.symm
          · obtain ⟨Q1, hQ1, hQ1sub, _⟩ := isSimplePath_splice_at hA (hTailP_path a (by omega)) hAP
            have hdisj : ∀ q ∈ Q1, q ∉ Q2 := fun q hq1 hq2 => by
              rcases hQ1sub q hq1 with hqA | hqDa
              · exact hQ2_disj_A q hqA hq2
              · obtain ⟨iq, hiq, hiqEq⟩ := List.mem_iff_getElem.mp hqDa
                have hlenDa : (P.drop a).length = P.length - a := List.length_drop
                by_cases hlt : iq < k - a
                · have htl : iq < midP.length := by omega
                  have hqM : q ∈ midP := by
                    have : midP[iq]'htl = q := by rw [← hiqEq]; exact List.getElem_take
                    rw [← this]; exact List.getElem_mem htl
                  exact hQ2_disj_mid q hqM hq2
                · by_cases heq : iq = k - a
                  · have hqvk : q = vk := by
                      rw [← hiqEq]; simp only [List.getElem_drop, vk]; congr 1; omega
                    exact hvk_not_Q2 (hqvk ▸ hq2)
                  · have hqAfter : q ∈ afterP := by
                      have hja : iq - (k + 1 - a) < afterP.length := by omega
                      have : afterP[iq - (k + 1 - a)]'hja = q := by
                        rw [← hiqEq]; simp only [afterP, List.getElem_drop]; congr 1; omega
                      rw [← this]; exact List.getElem_mem hja
                    rcases hQ2sub q hq2 with hqB1 | hqR
                    · exact after_not_B q hqAfter (hB1_sub q hqB1)
                    · exact hzne (hP_S z (hR_T q hqR (Or.inl hqAfter) ▸ List.mem_of_mem_drop hqAfter) hzS)
            exact finish_uv hs1S hzS hzne.symm hQ1 hQ2 hdisj
  let Gx := G.induce {v : V | v ≠ x}
  have hGx_conn : Gx.Connected := h2.2 x
  let Ay : Finset {v : V // v ≠ x} := {⟨y, hxy.symm⟩}
  let BT : Finset {v : V // v ≠ x} :=
    univ.filter fun v => v.1 ∈ P ∨ (v.1 ∈ S ∧ v.1 ≠ s1)
  have hBT_ne : BT.Nonempty :=
    ⟨⟨s1, fun h => hxS (h ▸ hs1S)⟩, mem_filter.mpr ⟨mem_univ _, Or.inl hP.last_mem⟩⟩
  have hAy_disj : Disjoint Ay BT := by
    rw [Finset.disjoint_left]
    intro a ha haB
    rw [mem_singleton.mp ha] at haB
    rcases (mem_filter.mp haB).2 with hyP | ⟨hyS', _⟩
    · exact hy_notP hyP
    · exact hyS hyS'
  obtain ⟨ay, hay, bz, hbz, Lq, hLq, _, hLq_B⟩ :=
    exists_minimal_bridge hGx_conn Ay BT (Finset.singleton_nonempty _) hBT_ne hAy_disj
  have hay_eq : ay = ⟨y, hxy.symm⟩ := mem_singleton.mp hay
  subst hay_eq
  let Q : List V := Lq.map Subtype.val
  have hQ : IsSimplePath G y bz.1 Q :=
    hLq.map Subtype.val svi (fun _ _ h => h)
  have hQ_min : ∀ z ∈ Q, (z ∈ P ∨ (z ∈ S ∧ z ≠ s1)) → z = bz.1 := by
    intro z hz hzT
    obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp hz
    exact congrArg Subtype.val (hLq_B v hvL (mem_filter.mpr ⟨mem_univ _, hzT⟩))
  rcases (mem_filter.mp hbz).2 with hbzP | ⟨hbzS, hbzne⟩
  · obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hbzP
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hx0 : P[0]'(by omega) = x := by
        have := hP.2.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      exact bz.2 (hkEq.symm.trans (by simpa [hk0] using hx0))
    let A := P.take ((k - 1) + 1)
    have hA_len : A.length = k := by simp [A]; omega
    have hA : IsSimplePath G x (P[k - 1]'(by omega)) A := hPrefP_path (k - 1) (by omega)
    have hAQ : ∀ z ∈ A, z ∉ Q := by
      intro z hzA hzQ
      have hzP : z ∈ P := List.mem_of_mem_take hzA
      have hz_eq := hQ_min z hzQ (Or.inl hzP)
      obtain ⟨iz, hiz, hizEq⟩ := List.mem_iff_getElem.mp hzA
      have hiz_lt : iz < k := by omega
      simp only [A, List.getElem_take] at hizEq
      have := (List.Nodup.getElem_inj_iff hP.1).mp (hizEq.trans (hz_eq.trans hkEq.symm))
      omega
    have hAP : ∀ z ∈ A, z ∈ P.drop (k - 1) → z = P[k - 1]'(by omega) := by
      intro z hzA hzD
      obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp hzA
      obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp hzD
      have hi1_lt : i1 < k := by omega
      simp only [A, List.getElem_take] at hi1Eq
      simp only [List.getElem_drop] at hi2Eq
      have := (List.Nodup.getElem_inj_iff hP.1).mp (hi1Eq.trans hi2Eq.symm)
      have : i1 = k - 1 := by omega
      rw [← hi1Eq]; congr 1
    have hQP : ∀ z ∈ Q, z ∈ P.drop (k - 1) → z = P[k]'hk := fun z hzQ hzD =>
      (hQ_min z hzQ (Or.inl (List.mem_of_mem_drop hzD))).trans hkEq.symm
    have hQ' : IsSimplePath G y (P[k]'hk) Q := by rw [hkEq]; exact hQ
    exact hstep (P.length - 1 - k) x y (Or.inl ⟨rfl, rfl⟩) (k - 1) k (by omega) hk (le_refl _)
      A Q hA hQ' hAQ hAP hQP
  · have hPQ : ∀ z ∈ P, z ∉ Q := fun z hzP hzQ =>
      hbzne (hP_S bz.1 (hQ_min z hzQ (Or.inl hzP) ▸ hzP) hbzS)
    exact trim_to_S hxS hyS hs1S hbzS hbzne.symm hP hQ hPQ
lemma IsTwoConn.two_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : IsTwoConn G) (u : V) : 2 ≤ G.degree u := by
  classical
  have h1 : 1 ≤ G.degree u := by
    obtain ⟨w, hwu⟩ : ∃ w : V, w ≠ u := by
      have : 1 < Fintype.card V := by have := h2.1; omega
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
      by_cases hau : a = u
      · exact ⟨b, hau ▸ hab.symm⟩
      · exact ⟨a, hau⟩
    have hcard : 2 < Fintype.card V := by have := h2.1; omega
    have hne_rem : (univ \ ({u, w} : Finset V)).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _),
        card_univ, card_pair hwu.symm]
      omega
    obtain ⟨z, hz⟩ := hne_rem
    have hzu : u ≠ z := fun h => (mem_sdiff.mp hz).2 (by simp [h])
    have hzw : w ≠ z := fun h => (mem_sdiff.mp hz).2 (by simp [h])
    obtain ⟨p⟩ := h2.2 z ⟨u, hzu⟩ ⟨w, hzw⟩
    obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
    cases L with
    | nil => exact absurd rfl hL.ne_nil
    | cons a t =>
      cases t with
      | nil =>
        have h1' : a = ⟨u, hzu⟩ := Option.some.inj hL.2.1
        have h2' : a = ⟨w, hzw⟩ := Option.some.inj hL.2.2.1
        exact absurd (congrArg Subtype.val (h1'.symm.trans h2')) hwu.symm
      | cons b rest =>
        have h1' : a = ⟨u, hzu⟩ := Option.some.inj hL.2.1
        have hadj : G.Adj a.1 b.1 := (List.isChain_cons_cons.mp hL.2.2.2).1
        rw [h1'] at hadj
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨b.1, (mem_neighborFinset G u b.1).2 hadj⟩
  by_contra hlt
  have hdeg1 : (G.neighborFinset u).card = 1 := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hdeg1
  have huv : u ≠ v := by
    have : v ∈ G.neighborFinset u := by rw [hv]; exact mem_singleton_self v
    exact ((mem_neighborFinset G u v).1 this).ne
  have hne_rem : (univ \ ({u, v} : Finset V)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _),
      card_univ, card_pair huv]
    have := h2.1; omega
  obtain ⟨w, hw⟩ := hne_rem
  have hwu : w ≠ u := fun h => (mem_sdiff.mp hw).2 (by simp [h])
  have hwv : w ≠ v := fun h => (mem_sdiff.mp hw).2 (by simp [h])
  obtain ⟨p⟩ := h2.2 v ⟨u, huv⟩ ⟨w, hwv⟩
  obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
  cases L with
  | nil => exact absurd rfl hL.ne_nil
  | cons a t =>
    cases t with
    | nil =>
      have h1' : a = ⟨u, huv⟩ := Option.some.inj hL.2.1
      have h2' : a = ⟨w, hwv⟩ := Option.some.inj hL.2.2.1
      exact hwu (congrArg Subtype.val (h1'.symm.trans h2')).symm
    | cons b rest =>
      have h1' : a = ⟨u, huv⟩ := Option.some.inj hL.2.1
      have hadj : G.Adj a.1 b.1 := (List.isChain_cons_cons.mp hL.2.2.2).1
      rw [h1'] at hadj
      have hb_mem : b.1 ∈ G.neighborFinset u := (mem_neighborFinset G u b.1).2 hadj
      rw [hv, mem_singleton] at hb_mem
      exact b.2 hb_mem
lemma twoConn_path_through {G : SimpleGraph V} (h2 : IsTwoConn G)
    {x y u : V} (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) :
    ∃ L : List V, IsSimplePath G x y L ∧ u ∈ L := by
  classical
  by_cases hxu : G.Adj x u
  · obtain ⟨p⟩ := h2.2 x ⟨u, hux⟩ ⟨y, hxy.symm⟩
    obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
    let Lu := L.map Subtype.val
    have hLu : IsSimplePath G u y Lu := hL.map Subtype.val svi (fun _ _ h => h)
    have hx_not : x ∉ Lu := fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv
    exact ⟨x :: Lu, isSimplePath_cons hxu hx_not hLu, List.mem_cons_of_mem x hLu.head_mem⟩
  · by_cases hyu : G.Adj y u
    · obtain ⟨p⟩ := h2.2 y ⟨u, huy⟩ ⟨x, hxy⟩
      obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
      let Lu := L.map Subtype.val
      have hLu : IsSimplePath G u x Lu := hL.map Subtype.val svi (fun _ _ h => h)
      have hy_not : y ∉ Lu := fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv
      exact ⟨(y :: Lu).reverse, (isSimplePath_cons hyu hy_not hLu).reverse,
        List.mem_reverse.mpr (List.mem_cons_of_mem y hLu.head_mem)⟩
    · let S := G.neighborFinset u
      have hxS : x ∉ S := fun h => hxu ((mem_neighborFinset G u x).1 h).symm
      have hyS : y ∉ S := fun h => hyu ((mem_neighborFinset G u y).1 h).symm
      have hS2 : 2 ≤ S.card := by rw [card_neighborFinset_eq_degree]; exact h2.two_le_degree u
      obtain ⟨s1, hs1, s2, hs2, _, P1, P2, hP1, hP2, hdisj, _, _⟩ :=
        twoConn_two_disjoint_paths h2 hxy hxS hyS hS2
      by_cases hu1 : u ∉ P1
      · by_cases hu2 : u ∈ P2
        ·
          obtain ⟨B1, _, hB2eq, hB1, _, _⟩ := isSimplePath_split hP2 hu2
          have hs1u : G.Adj s1 u := ((mem_neighborFinset G u s1).1 hs1).symm
          obtain ⟨P1u, hP1u, hP1usub, _⟩ := isSimplePath_splice_at hP1 (isSimplePath_pair hs1u)
            (fun z hz1 hz2 => by
              rcases List.mem_cons.mp hz2 with rfl | hz2'
              · rfl
              · exact absurd (List.mem_singleton.mp hz2' ▸ hz1) hu1)
          obtain ⟨R, hR, _, _, huR⟩ := isSimplePath_splice_at hP1u hB1.reverse (fun z hz1 hz2 => by
            have hzP2 : z ∈ P2 := by
              have hzB1 := List.mem_reverse.mp hz2
              rw [hB2eq]; rcases List.mem_append.mp hzB1 with h1 | h2
              · exact List.mem_append_left _ h1
              · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..)
            rcases hP1usub z hz1 with hzP1 | hzPair
            · exact absurd hzP2 (hdisj z hzP1)
            · rcases List.mem_cons.mp hzPair with hzs1 | h'
              · exact absurd hzP2 (hdisj z (hzs1 ▸ hP1.last_mem))
              · exact List.mem_singleton.mp h')
          exact ⟨R, hR, huR⟩
        ·
          have hs1u : G.Adj s1 u := ((mem_neighborFinset G u s1).1 hs1).symm
          have hus2 : G.Adj u s2 := (mem_neighborFinset G u s2).1 hs2
          have hP2u : IsSimplePath G u y (u :: P2.reverse) :=
            isSimplePath_cons hus2 (by simpa using hu2) hP2.reverse
          obtain ⟨P1u, hP1u, hP1usub, _⟩ := isSimplePath_splice_at hP1 (isSimplePath_pair hs1u)
            (fun z hz1 hz2 => by
              rcases List.mem_cons.mp hz2 with rfl | hz2'
              · rfl
              · exact absurd (List.mem_singleton.mp hz2' ▸ hz1) hu1)
          obtain ⟨R, hR, _, _, huR⟩ := isSimplePath_splice_at hP1u hP2u (fun z hz1 hz2 => by
            rcases List.mem_cons.mp hz2 with rfl | hz2'
            · rfl
            · have hzP2 : z ∈ P2 := List.mem_reverse.mp hz2'
              rcases hP1usub z hz1 with hzP1 | hzPair
              · exact absurd hzP2 (hdisj z hzP1)
              · rcases List.mem_cons.mp hzPair with hzs1 | h'
                · exact absurd hzP2 (hdisj z (hzs1 ▸ hP1.last_mem))
                · exact List.mem_singleton.mp h')
          exact ⟨R, hR, huR⟩
      · rw [not_not] at hu1
        obtain ⟨A1, _, hP1eq, hA1, _, _⟩ := isSimplePath_split hP1 hu1
        have hu2 : u ∉ P2 := hdisj u hu1
        have hus2 : G.Adj u s2 := (mem_neighborFinset G u s2).1 hs2
        have hP2u : IsSimplePath G u y (u :: P2.reverse) :=
          isSimplePath_cons hus2 (by simpa using hu2) hP2.reverse
        obtain ⟨R, hR, _, _, huR⟩ := isSimplePath_splice_at hA1 hP2u (fun z hz1 hz2 => by
          rcases List.mem_cons.mp hz2 with rfl | hz2'
          · rfl
          · have hzP2 : z ∈ P2 := List.mem_reverse.mp hz2'
            have hzP1 : z ∈ P1 := by
              rw [hP1eq]; rcases List.mem_append.mp hz1 with h1 | h2
              · exact List.mem_append_left _ h1
              · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..)
            exact absurd hzP2 (hdisj z hzP1))
        exact ⟨R, hR, huR⟩
end TwoMenger
section Kelmans
variable {V : Type}
noncomputable def doubleEdgesOffXY [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : V) : ℕ := by
  classical exact (∑ v : V, G.degree v) - (if G.Adj x y then 2 else 0)
lemma degSumSq_le_cube [Fintype V] (G : SimpleGraph V) :
    degSumSq G ≤ Fintype.card V ^ 3 := by
  classical
  unfold degSumSq
  have h1 : ∀ v : V, (G.degree v) ^ 2 ≤ (Fintype.card V) ^ 2 := fun v => by
    have hd : G.degree v ≤ Fintype.card V := le_of_lt (G.degree_lt_card_verts v)
    exact Nat.pow_le_pow_left hd 2
  calc ∑ v : V, (G.degree v) ^ 2
      ≤ ∑ _v : V, (Fintype.card V) ^ 2 := sum_le_sum (fun v _ => h1 v)
    _ = Fintype.card V * (Fintype.card V) ^ 2 := by simp
    _ = Fintype.card V ^ 3 := by ring
lemma addEdge_adj_iff {G : SimpleGraph V} {a b u v : V} :
    (addEdge G a b).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :=
  Iff.rfl
lemma addEdge_le {G : SimpleGraph V} {a b : V} : G ≤ addEdge G a b :=
  fun _ _ h => Or.inl h
lemma addEdge_neighborFinset_other [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b w : V} [DecidableRel G.Adj] [DecidableRel (addEdge G a b).Adj]
    (hwa : w ≠ a) (hwb : w ≠ b) :
    (addEdge G a b).neighborFinset w = G.neighborFinset w := by
  ext z
  simp only [mem_neighborFinset, addEdge_adj_iff, hwa, hwb, false_and, or_false,
    and_false]
lemma addEdge_neighborFinset_left [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} [DecidableRel G.Adj] [DecidableRel (addEdge G a b).Adj]
    (hab : a ≠ b) :
    (addEdge G a b).neighborFinset a = insert b (G.neighborFinset a) := by
  ext z
  simp only [mem_neighborFinset, mem_insert, addEdge_adj_iff]
  constructor
  · rintro (h | ⟨hne, ⟨_, rfl⟩ | ⟨h1, _⟩⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact absurd h1 hab
  · rintro (rfl | h)
    · exact Or.inr ⟨hab, Or.inl ⟨trivial, rfl⟩⟩
    · exact Or.inl h
lemma addEdge_neighborFinset_right [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} [DecidableRel G.Adj] [DecidableRel (addEdge G a b).Adj]
    (hab : a ≠ b) :
    (addEdge G a b).neighborFinset b = insert a (G.neighborFinset b) := by
  ext z
  simp only [mem_neighborFinset, mem_insert, addEdge_adj_iff]
  constructor
  · rintro (h | ⟨hne, ⟨h1, _⟩ | ⟨_, rfl⟩⟩)
    · exact Or.inr h
    · exact absurd h1.symm hab
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr ⟨hab.symm, Or.inr ⟨trivial, rfl⟩⟩
    · exact Or.inl h
lemma addEdge_degree_ge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} [DecidableRel G.Adj] [DecidableRel (addEdge G a b).Adj]
    (w : V) : G.degree w ≤ (addEdge G a b).degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact card_le_card fun z hz =>
    (mem_neighborFinset _ _ _).mpr (Or.inl ((mem_neighborFinset _ _ _).mp hz))
lemma addEdge_doubleEdgesOffXY_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    doubleEdgesOffXY (addEdge G x y) x y = doubleEdgesOffXY G x y := by
  classical
  unfold doubleEdgesOffXY
  have hadj' : (addEdge G x y).Adj x y := Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
  rw [if_pos hadj', if_neg hnadj, Nat.sub_zero]
  have hdx : (addEdge G x y).degree x = G.degree x + 1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      addEdge_neighborFinset_left hxy, card_insert_of_notMem]
    simpa [mem_neighborFinset] using hnadj
  have hdy : (addEdge G x y).degree y = G.degree y + 1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      addEdge_neighborFinset_right hxy, card_insert_of_notMem]
    simpa [mem_neighborFinset] using fun h => hnadj h.symm
  have hdo : ∀ w : V, w ≠ x → w ≠ y → (addEdge G x y).degree w = G.degree w := fun w hwx hwy => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      addEdge_neighborFinset_other hwx hwy]
  have hsum : ∑ v : V, (addEdge G x y).degree v = (∑ v : V, G.degree v) + 2 := by
    let S : Finset V := univ.erase x |>.erase y
    have hsplit : ∀ f : V → ℕ, ∑ v : V, f v = f y + f x + ∑ v ∈ S, f v := fun f => by
      have h1 : ∑ v : V, f v = f y + ∑ v ∈ univ.erase y, f v :=
        (Finset.add_sum_erase univ f (mem_univ y)).symm
      have hx_in : x ∈ univ.erase y := mem_erase.mpr ⟨hxy, mem_univ x⟩
      have h2 : ∑ v ∈ univ.erase y, f v =
          f x + ∑ v ∈ (univ.erase y).erase x, f v :=
        (Finset.add_sum_erase (univ.erase y) f hx_in).symm
      have hSeq : (univ.erase y).erase x = S := Finset.erase_right_comm
      rw [h1, h2, hSeq]; omega
    rw [hsplit, hsplit, hdx, hdy]
    have hS : ∑ v ∈ S, (addEdge G x y).degree v = ∑ v ∈ S, G.degree v :=
      Finset.sum_congr rfl fun v hv =>
        hdo v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
    rw [hS]; omega
  rw [hsum]; omega
lemma addEdge_degSumSq_gt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    degSumSq G < degSumSq (addEdge G x y) := by
  classical
  unfold degSumSq
  have hdx : (addEdge G x y).degree x = G.degree x + 1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      addEdge_neighborFinset_left hxy, card_insert_of_notMem]
    simpa [mem_neighborFinset] using hnadj
  have hdy : (addEdge G x y).degree y = G.degree y + 1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      addEdge_neighborFinset_right hxy, card_insert_of_notMem]
    simpa [mem_neighborFinset] using fun h => hnadj h.symm
  have hdo : ∀ w : V, w ≠ x → w ≠ y → (addEdge G x y).degree w = G.degree w := fun w hwx hwy => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      addEdge_neighborFinset_other hwx hwy]
  let S : Finset V := univ.erase x |>.erase y
  have hsplit : ∀ f : V → ℕ, ∑ v : V, f v = f y + f x + ∑ v ∈ S, f v := fun f => by
    have h1 : ∑ v : V, f v = f y + ∑ v ∈ univ.erase y, f v :=
      (Finset.add_sum_erase univ f (mem_univ y)).symm
    have hx_in : x ∈ univ.erase y := mem_erase.mpr ⟨hxy, mem_univ x⟩
    have h2 : ∑ v ∈ univ.erase y, f v =
        f x + ∑ v ∈ (univ.erase y).erase x, f v :=
      (Finset.add_sum_erase (univ.erase y) f hx_in).symm
    have hSeq : (univ.erase y).erase x = S := Finset.erase_right_comm
    rw [h1, h2, hSeq]; omega
  rw [hsplit (fun v => (G.degree v) ^ 2), hsplit (fun v => ((addEdge G x y).degree v) ^ 2),
    hdx, hdy]
  have hS : ∑ v ∈ S, ((addEdge G x y).degree v) ^ 2 = ∑ v ∈ S, (G.degree v) ^ 2 :=
    Finset.sum_congr rfl fun v hv => by
      rw [hdo v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1]
  rw [hS]
  nlinarith
lemma delEdge_le {G : SimpleGraph V} {a b : V} : delEdge G a b ≤ G :=
  fun _ _ h => h.1
lemma delEdge_adj_iff {G : SimpleGraph V} {a b u v : V} :
    (delEdge G a b).Adj u v ↔ G.Adj u v ∧ ¬ (u = a ∧ v = b) ∧ ¬ (u = b ∧ v = a) :=
  Iff.rfl
lemma delEdge_neighborFinset_other [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b w : V} [DecidableRel G.Adj] [DecidableRel (delEdge G a b).Adj]
    (hwa : w ≠ a) (hwb : w ≠ b) :
    (delEdge G a b).neighborFinset w = G.neighborFinset w := by
  ext z
  simp only [mem_neighborFinset, delEdge_adj_iff, hwa, hwb, false_and,
    not_false_eq_true, and_true]
lemma delEdge_neighborFinset_left [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} [DecidableRel G.Adj] [DecidableRel (delEdge G a b).Adj]
    (hab : a ≠ b) :
    (delEdge G a b).neighborFinset a = (G.neighborFinset a).erase b := by
  ext z
  simp only [mem_neighborFinset, mem_erase, delEdge_adj_iff]
  constructor
  · rintro ⟨h, h1, _⟩
    exact ⟨fun hzb => h1 ⟨trivial, hzb⟩, h⟩
  · rintro ⟨hzb, h⟩
    exact ⟨h, fun ⟨_, h2⟩ => hzb h2, fun ⟨h1, _⟩ => hab h1⟩
lemma delEdge_neighborFinset_right [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} [DecidableRel G.Adj] [DecidableRel (delEdge G a b).Adj]
    (hab : a ≠ b) :
    (delEdge G a b).neighborFinset b = (G.neighborFinset b).erase a := by
  ext z
  simp only [mem_neighborFinset, mem_erase, delEdge_adj_iff]
  constructor
  · rintro ⟨h, _, h2⟩
    exact ⟨fun hza => h2 ⟨trivial, hza⟩, h⟩
  · rintro ⟨hza, h⟩
    exact ⟨h, fun ⟨h1, _⟩ => hab h1.symm, fun ⟨_, h2⟩ => hza h2⟩
lemma delEdge_doubleEdgesOffXY_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y u v : V} (huv : G.Adj u v)
    (hneq : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
    doubleEdgesOffXY (delEdge G u v) x y < doubleEdgesOffXY G x y := by
  classical
  unfold doubleEdgesOffXY
  have hxy_iff : (delEdge G u v).Adj x y ↔ G.Adj x y := by
    simp only [delEdge]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun ⟨h1, h2⟩ => hneq (Or.inl ⟨h1.symm, h2.symm⟩),
        fun ⟨h1, h2⟩ => hneq (Or.inr ⟨h2.symm, h1.symm⟩)⟩
  have hdu : (delEdge G u v).degree u + 1 = G.degree u := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      delEdge_neighborFinset_left huv.ne]
    exact card_erase_add_one ((mem_neighborFinset G u v).mpr huv)
  have hdv : (delEdge G u v).degree v + 1 = G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      delEdge_neighborFinset_right huv.ne]
    exact card_erase_add_one ((mem_neighborFinset G v u).mpr huv.symm)
  have hdo : ∀ w : V, w ≠ u → w ≠ v → (delEdge G u v).degree w = G.degree w := fun w hwu hwv => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      delEdge_neighborFinset_other hwu hwv]
  let S : Finset V := univ.erase u |>.erase v
  have hsplit : ∀ f : V → ℕ, ∑ w : V, f w = f v + f u + ∑ w ∈ S, f w := fun f => by
    have h1 : ∑ w : V, f w = f v + ∑ w ∈ univ.erase v, f w :=
      (Finset.add_sum_erase univ f (mem_univ v)).symm
    have hu_in : u ∈ univ.erase v := mem_erase.mpr ⟨huv.ne, mem_univ u⟩
    have h2 : ∑ w ∈ univ.erase v, f w =
        f u + ∑ w ∈ (univ.erase v).erase u, f w :=
      (Finset.add_sum_erase (univ.erase v) f hu_in).symm
    have hSeq : (univ.erase v).erase u = S := Finset.erase_right_comm
    rw [h1, h2, hSeq]; omega
  have hsum : (∑ w : V, (delEdge G u v).degree w) + 2 = ∑ w : V, G.degree w := by
    rw [hsplit, hsplit]
    have hS : ∑ w ∈ S, (delEdge G u v).degree w = ∑ w ∈ S, G.degree w :=
      Finset.sum_congr rfl fun w hw =>
        hdo w (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1
    rw [hS]; omega
  by_cases hxy : G.Adj x y
  · have hxy' : (delEdge G u v).Adj x y := hxy_iff.mpr hxy
    rw [if_pos hxy', if_pos hxy]
    have hdx' : 1 ≤ (delEdge G u v).degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y, (mem_neighborFinset _ x y).mpr hxy'⟩
    have hdy' : 1 ≤ (delEdge G u v).degree y := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨x, (mem_neighborFinset _ y x).mpr hxy'.symm⟩
    have h2 : 2 ≤ ∑ w : V, (delEdge G u v).degree w := by
      have hsub : ({x, y} : Finset V) ⊆ univ := subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun w => (delEdge G u v).degree w) hsub
      rw [Finset.sum_pair hxy'.ne] at hle
      omega
    omega
  · have hxy' : ¬ (delEdge G u v).Adj x y := fun h => hxy (hxy_iff.mp h)
    rw [if_neg hxy', if_neg hxy]
    omega
lemma kelmans_adj_uv [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (kelmans G u v).Adj u v := by
  change (if u = u ∧ v ≠ u ∧ v ≠ v then _ else _)
  simp [huv, huv.ne]
lemma kelmans_adj_other [DecidableEq V] {G : SimpleGraph V} {u v a b : V}
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (kelmans G u v).Adj a b ↔ G.Adj a b := by
  change (if a = u ∧ b ≠ u ∧ b ≠ v then _ else _) ↔ G.Adj a b
  simp [hau, hav, hbu, hbv]
lemma kelmans_adj_u [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (kelmans G u v).Adj u w ↔ G.Adj u w ∧ G.Adj v w := by
  change (if u = u ∧ w ≠ u ∧ w ≠ v then _ else _) ↔ _
  simp [hwu, hwv]
lemma kelmans_adj_v [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (kelmans G u v).Adj v w ↔ G.Adj v w ∨ G.Adj u w := by
  change (if v = u ∧ w ≠ u ∧ w ≠ v then _ else _) ↔ _
  by_cases huv : v = u
  · subst v; simp [hwu]
  · simp [huv, hwu, hwv]
lemma kelmans_adj_to_G_of_ne_v [DecidableEq V] {G : SimpleGraph V} {u v a b : V}
    (hav : a ≠ v) (hbv : b ≠ v) (h : (kelmans G u v).Adj a b) : G.Adj a b := by
  by_cases hau : a = u
  · subst a
    have hbu : b ≠ u := h.ne.symm
    exact ((kelmans_adj_u hbu hbv).mp h).1
  · by_cases hbu : b = u
    · subst b
      exact ((kelmans_adj_u hau hav).mp h.symm).1.symm
    · exact (kelmans_adj_other hau hav hbu hbv).mp h
lemma kelmans_deg_other [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v w : V} [DecidableRel G.Adj] [DecidableRel (kelmans G u v).Adj]
    (huv : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (kelmans G u v).degree w = G.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases h1 : G.Adj u w ∧ ¬ G.Adj v w
  · refine card_bij (fun z _ => Equiv.swap u v z) ?_ ?_ ?_
    · intro z hz
      have hzw : (kelmans G u v).Adj w z := (mem_neighborFinset _ _ _).mp hz
      rw [mem_neighborFinset]
      by_cases hzu : z = u
      · subst hzu
        have := (kelmans_adj_u hwu hwv).mp hzw.symm
        exact absurd this.2 h1.2
      · by_cases hzv : z = v
        · subst hzv
          simp only [Equiv.swap_apply_right]
          exact h1.1.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]
          exact (kelmans_adj_other hwu hwv hzu hzv).mp hzw
    · intro z1 _ z2 _ heq
      exact (Equiv.swap u v).injective heq
    · intro z hz
      have hzw : G.Adj w z := (mem_neighborFinset _ _ _).mp hz
      refine ⟨Equiv.swap u v z, ?_, Equiv.swap_apply_self u v z⟩
      rw [mem_neighborFinset]
      by_cases hzu : z = u
      · subst hzu
        simp only [Equiv.swap_apply_left]
        exact ((kelmans_adj_v hwu hwv).mpr (Or.inr h1.1)).symm
      · by_cases hzv : z = v
        · subst hzv
          exact absurd hzw.symm h1.2
        · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]
          exact (kelmans_adj_other hwu hwv hzu hzv).mpr hzw
  · congr 1
    ext z
    simp only [mem_neighborFinset]
    by_cases hzu : z = u
    · subst z
      rw [adj_comm, kelmans_adj_u hwu hwv, adj_comm G w u]
      tauto
    · by_cases hzv : z = v
      · subst z
        rw [adj_comm, kelmans_adj_v hwu hwv, adj_comm G w v]
        tauto
      · exact kelmans_adj_other hwu hwv hzu hzv
lemma kelmans_deg_u_v [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} [DecidableRel G.Adj] [DecidableRel (kelmans G u v).Adj]
    (huv : G.Adj u v) :
    let C := G.neighborFinset u ∩ G.neighborFinset v
    let P := (G.neighborFinset u \ G.neighborFinset v).erase v
    let Q := (G.neighborFinset v \ G.neighborFinset u).erase u
    G.degree u = C.card + P.card + 1 ∧
    G.degree v = C.card + Q.card + 1 ∧
    (kelmans G u v).degree u = C.card + 1 ∧
    (kelmans G u v).degree v = C.card + P.card + Q.card + 1 := by
  intro C P Q
  have hv_notC : v ∉ C := fun h => G.loopless.irrefl v ((mem_neighborFinset G v v).mp (mem_inter.mp h).2)
  have hu_notC : u ∉ C := fun h => G.loopless.irrefl u ((mem_neighborFinset G u u).mp (mem_inter.mp h).1)
  have hv_notP : v ∉ P := Finset.notMem_erase v _
  have hu_notQ : u ∉ Q := Finset.notMem_erase u _
  have hu_notP : u ∉ P := fun h =>
    G.loopless.irrefl u ((mem_neighborFinset G u u).mp (mem_sdiff.mp (mem_erase.mp h).2).1)
  have hv_notQ : v ∉ Q := fun h =>
    G.loopless.irrefl v ((mem_neighborFinset G v v).mp (mem_sdiff.mp (mem_erase.mp h).2).1)
  have hCP : Disjoint C P := Finset.disjoint_left.mpr fun w hwC hwP =>
    (mem_sdiff.mp (mem_erase.mp hwP).2).2 (mem_inter.mp hwC).2
  have hCQ : Disjoint C Q := Finset.disjoint_left.mpr fun w hwC hwQ =>
    (mem_sdiff.mp (mem_erase.mp hwQ).2).2 (mem_inter.mp hwC).1
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun w hwP hwQ =>
    (mem_sdiff.mp (mem_erase.mp hwQ).2).2
      (mem_sdiff.mp (mem_erase.mp hwP).2).1
  have hNu : G.neighborFinset u = insert v (C ∪ P) := by
    ext w
    simp only [C, P, mem_insert, mem_union, mem_inter, mem_erase,
      mem_sdiff, mem_neighborFinset]
    by_cases hwv : w = v
    · subst w; simp [huv]
    · by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [hwv, h1, h2]
  have hNv : G.neighborFinset v = insert u (C ∪ Q) := by
    ext w
    simp only [C, Q, mem_insert, mem_union, mem_inter, mem_erase,
      mem_sdiff, mem_neighborFinset]
    by_cases hwu : w = u
    · subst w; simp [huv.symm]
    · by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [hwu, h1, h2]
  have hNu' : (kelmans G u v).neighborFinset u = insert v C := by
    ext w
    simp only [C, mem_insert, mem_inter, mem_neighborFinset]
    by_cases hwu : w = u
    · subst w; simp [huv.ne]
    · by_cases hwv : w = v
      · subst w; simp [kelmans_adj_uv huv]
      · simp [kelmans_adj_u hwu hwv, hwv]
  have hNv' : (kelmans G u v).neighborFinset v = insert u ((C ∪ P) ∪ Q) := by
    ext w
    simp only [C, P, Q, mem_insert, mem_union, mem_inter, mem_erase,
      mem_sdiff, mem_neighborFinset]
    by_cases hwu : w = u
    · subst w; simp [(kelmans_adj_uv huv).symm]
    · by_cases hwv : w = v
      · subst w; simp [huv.ne.symm]
      · simp only [kelmans_adj_v hwu hwv, hwu, hwv, ne_eq, not_false_eq_true, true_and, false_or]
        by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree, hNu,
      card_insert_of_notMem (by simp [hv_notC, hv_notP]),
      card_union_of_disjoint hCP]
  · rw [← card_neighborFinset_eq_degree, hNv,
      card_insert_of_notMem (by simp [hu_notC, hu_notQ]),
      card_union_of_disjoint hCQ]
  · rw [← card_neighborFinset_eq_degree, hNu',
      card_insert_of_notMem hv_notC]
  · rw [← card_neighborFinset_eq_degree, hNv',
      card_insert_of_notMem (by simp [hu_notC, hu_notP, hu_notQ]),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hCQ, hPQ⟩),
      card_union_of_disjoint hCP]
lemma kelmans_deg_ge_of_ne_u [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v w : V} [DecidableRel G.Adj] [DecidableRel (kelmans G u v).Adj]
    (huv : G.Adj u v) (hwu : w ≠ u) :
    G.degree w ≤ (kelmans G u v).degree w := by
  by_cases hwv : w = v
  · subst hwv
    have h := kelmans_deg_u_v huv
    dsimp only at h
    omega
  · rw [kelmans_deg_other huv hwu hwv]
lemma kelmans_doubleEdgesOffXY_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y u v : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) (hux : u ≠ x) (huy : u ≠ y) :
    doubleEdgesOffXY (kelmans G u v) x y = doubleEdgesOffXY G x y := by
  classical
  unfold doubleEdgesOffXY
  have hxy' : (kelmans G u v).Adj x y := by
    by_cases hvx : v = x
    · subst hvx
      exact (kelmans_adj_v huy.symm hxy.ne.symm).mpr (Or.inl hxy)
    · by_cases hvy : v = y
      · subst hvy
        exact ((kelmans_adj_v hux.symm hxy.ne).mpr (Or.inl hxy.symm)).symm
      · exact (kelmans_adj_other hux.symm (Ne.symm hvx) huy.symm (Ne.symm hvy)).mpr hxy
  rw [if_pos hxy', if_pos hxy]
  have hduv := kelmans_deg_u_v huv
  dsimp only at hduv
  let S : Finset V := univ.erase u |>.erase v
  have hsplit : ∀ f : V → ℕ, ∑ w : V, f w = f v + f u + ∑ w ∈ S, f w := fun f => by
    have h1 : ∑ w : V, f w = f v + ∑ w ∈ univ.erase v, f w :=
      (Finset.add_sum_erase univ f (mem_univ v)).symm
    have hu_in : u ∈ univ.erase v := mem_erase.mpr ⟨huv.ne, mem_univ u⟩
    have h2 : ∑ w ∈ univ.erase v, f w =
        f u + ∑ w ∈ (univ.erase v).erase u, f w :=
      (Finset.add_sum_erase (univ.erase v) f hu_in).symm
    have hSeq : (univ.erase v).erase u = S := Finset.erase_right_comm
    rw [h1, h2, hSeq]; omega
  have hsum : ∑ w : V, (kelmans G u v).degree w = ∑ w : V, G.degree w := by
    rw [hsplit, hsplit]
    have hS : ∑ w ∈ S, (kelmans G u v).degree w = ∑ w ∈ S, G.degree w :=
      Finset.sum_congr rfl fun w hw =>
        kelmans_deg_other huv (mem_erase.mp (mem_erase.mp hw).2).1
          (mem_erase.mp hw).1
    rw [hS]; omega
  rw [hsum]
lemma kelmans_degSumSq_gt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hp : ∃ p : V, G.Adj u p ∧ ¬ G.Adj v p ∧ p ≠ v)
    (hq : ∃ q : V, G.Adj v q ∧ ¬ G.Adj u q ∧ q ≠ u) :
    degSumSq G < degSumSq (kelmans G u v) := by
  classical
  unfold degSumSq
  have hduv := kelmans_deg_u_v huv
  dsimp only at hduv
  obtain ⟨p, hup, hvp, hpv⟩ := hp
  obtain ⟨q, hvq, huq, hqu⟩ := hq
  have hp_pos : 1 ≤ ((G.neighborFinset u \ G.neighborFinset v).erase v).card :=
    card_pos.mpr ⟨p, mem_erase.mpr ⟨hpv, mem_sdiff.mpr
      ⟨(mem_neighborFinset G u p).mpr hup,
       fun h => hvp ((mem_neighborFinset G v p).mp h)⟩⟩⟩
  have hq_pos : 1 ≤ ((G.neighborFinset v \ G.neighborFinset u).erase u).card :=
    card_pos.mpr ⟨q, mem_erase.mpr ⟨hqu, mem_sdiff.mpr
      ⟨(mem_neighborFinset G v q).mpr hvq,
       fun h => huq ((mem_neighborFinset G u q).mp h)⟩⟩⟩
  let S : Finset V := univ.erase u |>.erase v
  have hsplit : ∀ f : V → ℕ, ∑ w : V, f w = f v + f u + ∑ w ∈ S, f w := fun f => by
    have h1 : ∑ w : V, f w = f v + ∑ w ∈ univ.erase v, f w :=
      (Finset.add_sum_erase univ f (mem_univ v)).symm
    have hu_in : u ∈ univ.erase v := mem_erase.mpr ⟨huv.ne, mem_univ u⟩
    have h2 : ∑ w ∈ univ.erase v, f w =
        f u + ∑ w ∈ (univ.erase v).erase u, f w :=
      (Finset.add_sum_erase (univ.erase v) f hu_in).symm
    have hSeq : (univ.erase v).erase u = S := Finset.erase_right_comm
    rw [h1, h2, hSeq]; omega
  rw [hsplit (fun w => (G.degree w) ^ 2), hsplit (fun w => ((kelmans G u v).degree w) ^ 2)]
  have hS : ∑ w ∈ S, ((kelmans G u v).degree w) ^ 2 = ∑ w ∈ S, (G.degree w) ^ 2 :=
    Finset.sum_congr rfl fun w hw => by
      rw [kelmans_deg_other huv (mem_erase.mp (mem_erase.mp hw).2).1
        (mem_erase.mp hw).1]
  rw [hS, hduv.1, hduv.2.1, hduv.2.2.1, hduv.2.2.2]
  nlinarith
private lemma isChain_of_kelmans_not_mem [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {M : List V} (hv : v ∉ M) (hch : M.IsChain (kelmans G u v).Adj) : M.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  have ha : M[i]'(by omega) ≠ v := fun h => hv (h ▸ List.getElem_mem (by omega))
  have hb : M[i + 1]'hi ≠ v := fun h => hv (h ▸ List.getElem_mem hi)
  exact kelmans_adj_to_G_of_ne_v ha hb (hch i hi)
private lemma isChain_mid {R : V → V → Prop} {A M B : List V} {p q : V}
    (hA : A.IsChain R) (hM : M.IsChain R) (hB : B.IsChain R)
    (hAp : ∀ a ∈ A.getLast?, R a p)
    (hpM : ∀ m ∈ M.head?, R p m)
    (hpq : M = [] → R p q)
    (hMq : ∀ m ∈ M.getLast?, R m q)
    (hqB : ∀ b ∈ B.head?, R q b) :
    (A ++ (p :: (M ++ (q :: B)))).IsChain R := by
  have hqB_ch : (q :: B).IsChain R := List.isChain_cons.mpr ⟨hqB, hB⟩
  have hMqB : (M ++ (q :: B)).IsChain R := List.isChain_append.mpr ⟨hM, hqB_ch, fun a ha b hb => by
    have hbq : b = q := (by simpa using hb : q = b).symm
    exact hbq ▸ hMq a ha⟩
  have hpMqB : (p :: (M ++ (q :: B))).IsChain R := by
    refine List.isChain_cons.mpr ⟨?_, hMqB⟩
    intro z hz
    cases M with
    | nil =>
      have hzq : z = q := (by simpa using hz : q = z).symm
      exact hzq ▸ hpq rfl
    | cons m0 mt =>
      have hzm : z = m0 := (by simpa using hz : m0 = z).symm
      exact hzm ▸ hpM m0 (by simp)
  exact List.isChain_append.mpr ⟨hA, hpMqB, fun a ha b hb => by
    have hbp : b = p := (by simpa using hb : p = b).symm
    exact hbp ▸ hAp a ha⟩
private lemma nodup_mid {A M B : List V} {p q : V}
    (hA : A.Nodup) (hM : M.Nodup) (hB : B.Nodup)
    (hpq : p ≠ q)
    (hpA : p ∉ A) (hpM : p ∉ M) (hpB : p ∉ B)
    (hqA : q ∉ A) (hqM : q ∉ M) (hqB : q ∉ B)
    (hAM : ∀ z ∈ A, z ∉ M) (hAB : ∀ z ∈ A, z ∉ B) (hMB : ∀ z ∈ M, z ∉ B) :
    (A ++ (p :: (M ++ (q :: B)))).Nodup := by
  have hqB : (q :: B).Nodup := List.nodup_cons.mpr ⟨hqB, hB⟩
  have hMqB : (M ++ (q :: B)).Nodup := List.nodup_append.mpr ⟨hM, hqB, fun a ha b hb hab => by
    subst hab
    rcases List.mem_cons.mp hb with rfl | hbB
    · exact hqM ha
    · exact hMB a ha hbB⟩
  have hpMqB : (p :: (M ++ (q :: B))).Nodup := List.nodup_cons.mpr ⟨fun hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact hpM h1
    · rcases List.mem_cons.mp h2 with h3 | h4
      · exact hpq h3
      · exact hpB h4, hMqB⟩
  exact List.nodup_append.mpr ⟨hA, hpMqB, fun a ha b hb hab => by
    subst hab
    rcases List.mem_cons.mp hb with rfl | h2
    · exact hpA ha
    · rcases List.mem_append.mp h2 with h3 | h4
      · exact hAM a ha h3
      · rcases List.mem_cons.mp h4 with rfl | h5
        · exact hqA ha
        · exact hAB a ha h5⟩
private lemma head?_mid {A M B : List V} {p q x : V}
    (h : (A ++ (p :: (M ++ (q :: B)))).head? = some x) :
    ∀ {M' : List V} {p' q' : V}, (A = [] → p' = p) →
      (A ++ (p' :: (M' ++ (q' :: B)))).head? = some x := by
  intro M' p' q' hAp
  cases A with
  | nil => simp [hAp rfl] at h ⊢; exact h
  | cons a t => simpa using h
private lemma getLast?_mid {A M B : List V} {p q y : V}
    (hBne : B ≠ []) (h : (A ++ (p :: (M ++ (q :: B)))).getLast? = some y) :
    ∀ {M' : List V} {p' q' : V},
      (A ++ (p' :: (M' ++ (q' :: B)))).getLast? = some y := by
  intro M' p' q'
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_cons_of_ne_nil hBne] at h ⊢
  exact h
private lemma kelmans_lift_path_v_before_u [DecidableEq V] {G : SimpleGraph V} {x y u v : V}
    (huv : G.Adj u v) (huy : u ≠ y)
    {A M B : List V}
    (hL : IsSimplePath (kelmans G u v) x y (A ++ (v :: (M ++ (u :: B))))) :
    ∃ L' : List V, IsSimplePath G x y L' ∧
      (A ++ (v :: (M ++ (u :: B)))).length ≤ L'.length := by
  have hnd1 := List.nodup_append.mp hL.1
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hnd3 := List.nodup_append.mp hnd2.2
  have hnd4 := List.nodup_cons.mp hnd3.2.1
  have hA_nd : A.Nodup := hnd1.1
  have hM_nd : M.Nodup := hnd3.1
  have hB_nd : B.Nodup := hnd4.2
  have hvA : v ∉ A := fun h => hnd1.2.2 v h v (List.mem_cons_self ..) rfl
  have hvM : v ∉ M := fun h => hnd2.1 (List.mem_append_left _ h)
  have hvB : v ∉ B := fun h => hnd2.1 (List.mem_append_right _ (List.mem_cons_of_mem u h))
  have huA : u ∉ A := fun h =>
    hnd1.2.2 u h u (List.mem_cons_of_mem v (List.mem_append_right _ (List.mem_cons_self ..))) rfl
  have huM : u ∉ M := fun h => hnd3.2.2 u h u (List.mem_cons_self ..) rfl
  have huB : u ∉ B := hnd4.1
  have hAM : ∀ z ∈ A, z ∉ M := fun z hzA hzM =>
    hnd1.2.2 z hzA z (List.mem_cons_of_mem v (List.mem_append_left _ hzM)) rfl
  have hAB : ∀ z ∈ A, z ∉ B := fun z hzA hzB =>
    hnd1.2.2 z hzA z (List.mem_cons_of_mem v (List.mem_append_right _ (List.mem_cons_of_mem u hzB))) rfl
  have hMB : ∀ z ∈ M, z ∉ B := fun z hzM hzB =>
    hnd3.2.2 z hzM z (List.mem_cons_of_mem u hzB) rfl
  have hBne : B ≠ [] := by
    intro hBnil
    have hlast := hL.2.2.1
    rw [hBnil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    exact huy (Option.some.inj (by simpa using hlast))
  have hch1 := List.isChain_append.mp hL.2.2.2
  have hch2 := List.isChain_cons.mp hch1.2.1
  have hch3 := List.isChain_append.mp hch2.2
  have hch4 := List.isChain_cons.mp hch3.2.1
  have hA_ch : A.IsChain G.Adj := isChain_of_kelmans_not_mem hvA hch1.1
  have hM_ch : M.IsChain G.Adj := isChain_of_kelmans_not_mem hvM hch3.1
  have hMrev_ch : M.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (hM_ch.imp fun _ _ h => h.symm)
  have hB_ch : B.IsChain G.Adj := isChain_of_kelmans_not_mem hvB hch4.2
  have huB_G : ∀ b ∈ B.head?, G.Adj u b ∧ G.Adj v b := fun b hb => by
    have h1 : (kelmans G u v).Adj u b := hch4.1 b hb
    have hbm : b ∈ B := List.mem_of_head? hb
    have hbu : b ≠ u := fun h => huB (h ▸ hbm)
    have hbv : b ≠ v := fun h => hvB (h ▸ hbm)
    exact (kelmans_adj_u hbu hbv).mp h1
  have hMu_G : ∀ m ∈ M.getLast?, G.Adj m u ∧ G.Adj m v := fun m hm => by
    have h1 : (kelmans G u v).Adj m u := hch3.2.2 m hm u (by simp)
    have hmm : m ∈ M := List.mem_of_getLast? hm
    have hmu : m ≠ u := fun h => huM (h ▸ hmm)
    have hmv : m ≠ v := fun h => hvM (h ▸ hmm)
    have h2 := (kelmans_adj_u hmu hmv).mp h1.symm
    exact ⟨h2.1.symm, h2.2.symm⟩
  have hAv_G' : ∀ a ∈ A.getLast?, (kelmans G u v).Adj a v := fun a ha =>
    hch1.2.2 a ha v (by simp)
  have hAv_or : ∀ a ∈ A.getLast?, G.Adj a v ∨ G.Adj a u := fun a ha => by
    have ham : a ∈ A := List.mem_of_getLast? ha
    have hau : a ≠ u := fun h => huA (h ▸ ham)
    have hav : a ≠ v := fun h => hvA (h ▸ ham)
    have h2 := (kelmans_adj_v hau hav).mp (hAv_G' a ha).symm
    exact h2.imp (fun h => h.symm) (fun h => h.symm)
  have hvM_or : ∀ m ∈ M.head?, G.Adj v m ∨ G.Adj u m := fun m hm => by
    have h1 : (kelmans G u v).Adj v m := by
      cases M with
      | nil => simp at hm
      | cons m0 mt =>
        have hmeq : m0 = m := Option.some.inj hm
        subst hmeq
        exact hch2.1 m0 (by simp)
    have hmm : m ∈ M := List.mem_of_head? hm
    have hmu : m ≠ u := fun h => huM (h ▸ hmm)
    have hmv : m ≠ v := fun h => hvM (h ▸ hmm)
    exact (kelmans_adj_v hmu hmv).mp h1
  by_cases hAv_ok : ∀ a ∈ A.getLast?, G.Adj a v
  · by_cases hvM_ok : ∀ m ∈ M.head?, G.Adj v m
    ·
      refine ⟨A ++ (v :: (M ++ (u :: B))), ⟨hL.1, hL.2.1, hL.2.2.1, ?_⟩, le_refl _⟩
      exact isChain_mid hA_ch hM_ch hB_ch hAv_ok hvM_ok (fun _ => huv.symm)
        (fun m hm => (hMu_G m hm).1) (fun b hb => (huB_G b hb).1)
    ·
      have hMne : M ≠ [] := by
        intro hnil; apply hvM_ok; intro m hm; simp [hnil] at hm
      have huM0 : ∀ m ∈ M.head?, G.Adj u m := by
        intro m hm
        have hnot : ¬ G.Adj v m := by
          intro hvm; apply hvM_ok; intro m' hm'
          have : m' = m := Option.some.inj (hm'.symm.trans hm)
          exact this ▸ hvm
        exact (hvM_or m hm).resolve_left hnot
      refine ⟨A ++ (v :: (M.reverse ++ (u :: B))), ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · exact nodup_mid hA_nd (List.nodup_reverse.mpr hM_nd) hB_nd huv.ne.symm
          hvA (by simpa using hvM) hvB huA (by simpa using huM) huB
          (fun z hz => by simpa using hAM z hz) hAB (fun z hz => hMB z (List.mem_reverse.mp hz))
      · exact head?_mid hL.2.1 (fun _ => rfl)
      · exact getLast?_mid hBne hL.2.2.1
      · refine isChain_mid hA_ch hMrev_ch hB_ch hAv_ok ?_ (fun h => absurd (List.reverse_eq_nil_iff.mp h) hMne) ?_
          (fun b hb => (huB_G b hb).1)
        · intro m hm
          rw [List.head?_reverse] at hm
          exact (hMu_G m hm).2.symm
        · intro m hm
          rw [List.getLast?_reverse] at hm
          exact (huM0 m hm).symm
  ·
    have hAne : A ≠ [] := by
      intro hnil; apply hAv_ok; intro a ha; simp [hnil] at ha
    have hAu : ∀ a ∈ A.getLast?, G.Adj a u := by
      intro a ha
      have hnot : ¬ G.Adj a v := by
        intro hav; apply hAv_ok; intro a' ha'
        have : a' = a := Option.some.inj (ha'.symm.trans ha)
        exact this ▸ hav
      exact (hAv_or a ha).resolve_left hnot
    by_cases hvM_ok : ∀ m ∈ M.head?, G.Adj v m
    ·
      refine ⟨A ++ (u :: (M.reverse ++ (v :: B))), ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · exact nodup_mid hA_nd (List.nodup_reverse.mpr hM_nd) hB_nd huv.ne
          huA (by simpa using huM) huB hvA (by simpa using hvM) hvB
          (fun z hz => by simpa using hAM z hz) hAB (fun z hz => hMB z (List.mem_reverse.mp hz))
      · exact head?_mid hL.2.1 (fun h => absurd h hAne)
      · exact getLast?_mid hBne hL.2.2.1
      · refine isChain_mid hA_ch hMrev_ch hB_ch hAu ?_ (fun _ => huv) ?_
          (fun b hb => (huB_G b hb).2)
        · intro m hm
          rw [List.head?_reverse] at hm
          exact (hMu_G m hm).1.symm
        · intro m hm
          rw [List.getLast?_reverse] at hm
          exact (hvM_ok m hm).symm
    ·
      have hMne : M ≠ [] := by
        intro hnil; apply hvM_ok; intro m hm; simp [hnil] at hm
      have huM0 : ∀ m ∈ M.head?, G.Adj u m := by
        intro m hm
        have hnot : ¬ G.Adj v m := by
          intro hvm; apply hvM_ok; intro m' hm'
          have : m' = m := Option.some.inj (hm'.symm.trans hm)
          exact this ▸ hvm
        exact (hvM_or m hm).resolve_left hnot
      refine ⟨A ++ (u :: (M ++ (v :: B))), ⟨?_, ?_, ?_, ?_⟩, by simp⟩
      · exact nodup_mid hA_nd hM_nd hB_nd huv.ne
          huA huM huB hvA hvM hvB hAM hAB hMB
      · exact head?_mid hL.2.1 (fun h => absurd h hAne)
      · exact getLast?_mid hBne hL.2.2.1
      · exact isChain_mid hA_ch hM_ch hB_ch hAu huM0 (fun h => absurd h hMne)
          (fun m hm => (hMu_G m hm).2) (fun b hb => (huB_G b hb).2)
lemma kelmans_lift_path [DecidableEq V] {G : SimpleGraph V} {x y u v : V}
    (huv : G.Adj u v) (hux : u ≠ x) (huy : u ≠ y) (_hxy : x ≠ y)
    {L : List V} (hL : IsSimplePath (kelmans G u v) x y L) :
    ∃ L' : List V, IsSimplePath G x y L' ∧ L.length ≤ L'.length := by
  by_cases hvL : v ∈ L
  · by_cases huL : u ∈ L
    · obtain ⟨A, R, hEq1, _, _, hdisj1⟩ := isSimplePath_split hL hvL
      by_cases huR : u ∈ R
      · obtain ⟨M, B, rfl⟩ := List.append_of_mem huR
        have hEq : L = A ++ (v :: (M ++ (u :: B))) := by simpa using hEq1
        rw [hEq] at hL ⊢
        exact kelmans_lift_path_v_before_u huv huy hL
      · have huA : u ∈ A := by
          rw [hEq1] at huL
          rcases List.mem_append.mp huL with h1 | h2
          · exact h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact absurd rfl huv.ne
            · exact absurd h3 huR
        obtain ⟨A', R', hEqR, _, _, _⟩ := isSimplePath_split hL.reverse (List.mem_reverse.mpr hvL)
        have huR' : u ∈ R' := by
          have hrev : L.reverse = R.reverse ++ v :: A.reverse := by
            rw [hEq1]; simp [List.reverse_append]
          have hnd := hL.reverse.1
          have hlenA' : A'.length = R.reverse.length := by
            have h1 : L.reverse[A'.length]'(by rw [hEqR]; simp) = v := by simp [hEqR]
            have h2 : L.reverse[R.reverse.length]'(by rw [hrev]; simp) = v := by simp [hrev]
            exact (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
          have hR'eq : R' = A.reverse := by
            have hdrop1 : L.reverse.drop A'.length = v :: R' := by rw [hEqR, List.drop_left]
            have hdrop2 : L.reverse.drop R.reverse.length = v :: A.reverse := by rw [hrev, List.drop_left]
            rw [hlenA'] at hdrop1
            exact List.cons.inj (hdrop1.symm.trans hdrop2) |>.2
          rw [hR'eq]; exact List.mem_reverse.mpr huA
        obtain ⟨M', B', rfl⟩ := List.append_of_mem huR'
        have hEq' : L.reverse = A' ++ (v :: (M' ++ (u :: B'))) := by simpa using hEqR
        have hLrev : IsSimplePath (kelmans G u v) y x (A' ++ (v :: (M' ++ (u :: B')))) :=
          hEq' ▸ hL.reverse
        obtain ⟨L', hL', hlen'⟩ := kelmans_lift_path_v_before_u huv hux hLrev
        refine ⟨L'.reverse, hL'.reverse, ?_⟩
        rw [List.length_reverse]
        rw [← hEq', List.length_reverse] at hlen'
        exact hlen'
    ·
      obtain ⟨A, B, hEq, _, _, _⟩ := isSimplePath_split hL hvL
      have hnd1 := List.nodup_append.mp (hEq ▸ hL.1)
      have hnd2 := List.nodup_cons.mp hnd1.2.1
      have hA_nd : A.Nodup := hnd1.1
      have hB_nd : B.Nodup := hnd2.2
      have hvA : v ∉ A := fun h => hnd1.2.2 v h v (List.mem_cons_self ..) rfl
      have hvB : v ∉ B := hnd2.1
      have huA : u ∉ A := fun h => huL (hEq ▸ List.mem_append_left _ h)
      have huB : u ∉ B := fun h => huL (hEq ▸ List.mem_append_right _ (List.mem_cons_of_mem v h))
      have hAB : ∀ z ∈ A, z ∉ B := fun z hzA hzB =>
        hnd1.2.2 z hzA z (List.mem_cons_of_mem v hzB) rfl
      have hch1 := List.isChain_append.mp (hEq ▸ hL.2.2.2)
      have hch2 := List.isChain_cons.mp hch1.2.1
      have hA_ch : A.IsChain G.Adj := isChain_of_kelmans_not_mem hvA hch1.1
      have hB_ch : B.IsChain G.Adj := isChain_of_kelmans_not_mem hvB hch2.2
      have hAv_or : ∀ a ∈ A.getLast?, G.Adj a v ∨ G.Adj a u := fun a ha => by
        have ham : a ∈ A := List.mem_of_getLast? ha
        have hau : a ≠ u := fun h => huA (h ▸ ham)
        have hav : a ≠ v := fun h => hvA (h ▸ ham)
        have h1 : (kelmans G u v).Adj a v := hch1.2.2 a ha v (by simp)
        exact ((kelmans_adj_v hau hav).mp h1.symm).imp
          (fun h => h.symm) (fun h => h.symm)
      have hvB_or : ∀ b ∈ B.head?, G.Adj v b ∨ G.Adj u b := fun b hb => by
        have hbm : b ∈ B := List.mem_of_head? hb
        have hbu : b ≠ u := fun h => huB (h ▸ hbm)
        have hbv : b ≠ v := fun h => hvB (h ▸ hbm)
        exact (kelmans_adj_v hbu hbv).mp (hch2.1 b hb)
      by_cases hAv_ok : ∀ a ∈ A.getLast?, G.Adj a v
      · by_cases hvB_ok : ∀ b ∈ B.head?, G.Adj v b
        · refine ⟨L, ⟨hL.1, hL.2.1, hL.2.2.1, ?_⟩, le_refl _⟩
          rw [hEq]
          exact List.isChain_append.mpr ⟨hA_ch, List.isChain_cons.mpr ⟨hvB_ok, hB_ch⟩,
            fun a ha b hb => ((by simpa using hb : v = b).symm) ▸ hAv_ok a ha⟩
        · have hBne : B ≠ [] := by intro hnil; apply hvB_ok; intro b hb; simp [hnil] at hb
          have huB0 : ∀ b ∈ B.head?, G.Adj u b := fun b hb => by
            have hnot : ¬ G.Adj v b := fun hvb => hvB_ok fun b' hb' =>
              (Option.some.inj (hb'.symm.trans hb)) ▸ hvb
            exact (hvB_or b hb).resolve_left hnot
          refine ⟨A ++ (v :: ([] ++ (u :: B))), ⟨?_, ?_, ?_, ?_⟩, by rw [hEq]; simp⟩
          · exact nodup_mid hA_nd List.nodup_nil hB_nd huv.ne.symm
              hvA (List.not_mem_nil) hvB huA (List.not_mem_nil) huB
              (fun _ _ => List.not_mem_nil) hAB (fun _ h => absurd h (List.not_mem_nil))
          · cases A with
            | nil => simpa [hEq] using hL.2.1
            | cons a t => simpa [hEq] using hL.2.1
          · rw [List.nil_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil hBne]
            have := hL.2.2.1
            rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil hBne] at this
            exact this
          · exact isChain_mid hA_ch List.IsChain.nil hB_ch hAv_ok
              (fun _ h => by simp at h) (fun _ => huv.symm) (fun _ h => by simp at h) huB0
      · have hAne : A ≠ [] := by intro hnil; apply hAv_ok; intro a ha; simp [hnil] at ha
        have hAu : ∀ a ∈ A.getLast?, G.Adj a u := fun a ha => by
          have hnot : ¬ G.Adj a v := fun hav => hAv_ok fun a' ha' =>
            (Option.some.inj (ha'.symm.trans ha)) ▸ hav
          exact (hAv_or a ha).resolve_left hnot
        by_cases hvB_ok : ∀ b ∈ B.head?, G.Adj v b
        · refine ⟨A ++ (u :: ([] ++ (v :: B))), ⟨?_, ?_, ?_, ?_⟩, by rw [hEq]; simp⟩
          · exact nodup_mid hA_nd List.nodup_nil hB_nd huv.ne
              huA (List.not_mem_nil) huB hvA (List.not_mem_nil) hvB
              (fun _ _ => List.not_mem_nil) hAB (fun _ h => absurd h (List.not_mem_nil))
          · cases A with
            | nil => exact absurd rfl hAne
            | cons a t => simpa [hEq] using hL.2.1
          · rw [List.nil_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]
            have := hL.2.2.1
            rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
            exact this
          · exact isChain_mid hA_ch List.IsChain.nil hB_ch hAu
              (fun _ h => by simp at h) (fun _ => huv) (fun _ h => by simp at h) hvB_ok
        · have hBne : B ≠ [] := by intro hnil; apply hvB_ok; intro b hb; simp [hnil] at hb
          have huB0 : ∀ b ∈ B.head?, G.Adj u b := fun b hb => by
            have hnot : ¬ G.Adj v b := fun hvb => hvB_ok fun b' hb' =>
              (Option.some.inj (hb'.symm.trans hb)) ▸ hvb
            exact (hvB_or b hb).resolve_left hnot
          refine ⟨A ++ u :: B, ⟨?_, ?_, ?_, ?_⟩, by rw [hEq]; simp⟩
          · exact List.nodup_append.mpr ⟨hA_nd, List.nodup_cons.mpr ⟨huB, hB_nd⟩,
              fun a ha b hb hab => by
                subst hab
                rcases List.mem_cons.mp hb with rfl | hbB
                · exact huA ha
                · exact hAB a ha hbB⟩
          · cases A with
            | nil => exact absurd rfl hAne
            | cons a t => simpa [hEq] using hL.2.1
          · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil hBne]
            have := hL.2.2.1
            rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil hBne] at this
            exact this
          · exact List.isChain_append.mpr ⟨hA_ch, List.isChain_cons.mpr ⟨huB0, hB_ch⟩,
              fun a ha b hb => ((by simpa using hb : u = b).symm) ▸ hAu a ha⟩
  · exact ⟨L, ⟨hL.1, hL.2.1, hL.2.2.1, isChain_of_kelmans_not_mem hvL hL.2.2.2⟩, le_refl _⟩
end Kelmans
section Blocks
variable {V : Type} [Fintype V] [DecidableEq V]
private lemma mk_connected {W : Type} {H : SimpleGraph W} (hne : Nonempty W)
    (h : ∀ a b : W, H.Reachable a b) : H.Connected :=
  @Connected.mk W H h hne
omit [Fintype V] [DecidableEq V] in
private lemma card_coe_finset (U : Finset V) : Fintype.card (U : Set V) = U.card := by
  simp
private lemma card_subtype_ne (u : V) : Fintype.card {v : V // v ≠ u} = Fintype.card V - 1 := by
  have h1 : Fintype.card {v : V // v = u} = 1 :=
    @Fintype.card_unique {v : V // v = u} ⟨⟨⟨u, rfl⟩⟩, fun ⟨x, hx⟩ => se hx⟩ _
  rw [Fintype.card_subtype_compl, h1]
private lemma nonempty_subtype_ne_of_two_le (h2 : 2 ≤ Fintype.card V) (u : V) :
    Nonempty {v : V // v ≠ u} := by
  rw [← Fintype.card_pos_iff, card_subtype_ne]; omega
private lemma reachable_induce_of_isSimplePath {W : Type} {H : SimpleGraph W} {S : Set W}
    {a b : {w : W // w ∈ S}} {L : List W}
    (hL : IsSimplePath H a.1 b.1 L) (hS : ∀ w ∈ L, w ∈ S) :
    (H.induce S).Reachable a b := by
  induction L generalizing a with
  | nil => exact absurd rfl hL.ne_nil
  | cons m0 mt ih =>
    have hm0 : m0 = a.1 := Option.some.inj hL.2.1
    cases mt with
    | nil =>
      have hm1 : m0 = b.1 := Option.some.inj hL.2.2.1
      have hab : a = b := se (hm0.symm.trans hm1)
      rw [hab]
    | cons m1 mt' =>
      have hch := List.isChain_cons_cons.mp hL.2.2.2
      have hnd := List.nodup_cons.mp hL.1
      have hm1S : m1 ∈ S := hS m1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hadj : (H.induce S).Adj a ⟨m1, hm1S⟩ := by
        change H.Adj a.1 m1; rw [← hm0]; exact hch.1
      have htail : IsSimplePath H m1 b.1 (m1 :: mt') :=
        ⟨hnd.2, rfl, by simpa using hL.2.2.1, hch.2⟩
      exact hadj.reachable.trans (ih (a := ⟨m1, hm1S⟩) htail
        (fun w hw => hS w (List.mem_cons_of_mem _ hw)))
private lemma reachable_induce_of_walk {W : Type} {H : SimpleGraph W} {S : Set W}
    {a b : {w : W // w ∈ S}} (p : H.Walk a.1 b.1) (hS : ∀ w ∈ p.support, w ∈ S) :
    (H.induce S).Reachable a b := by
  classical
  obtain ⟨L, hL, hsub⟩ := exists_isSimplePath_of_walk p
  exact reachable_induce_of_isSimplePath hL (fun w hw => hS w (hsub w hw))
private lemma reachable_induce2_of_isSimplePath {W : Type} {H : SimpleGraph W} {S : Set W}
    {T : Set {w : W // w ∈ S}} {a b : {v : {w : W // w ∈ S} // v ∈ T}} {L : List W}
    (hL : IsSimplePath H a.1.1 b.1.1 L)
    (hST : ∀ w ∈ L, ∃ hw : w ∈ S, (⟨w, hw⟩ : {x : W // x ∈ S}) ∈ T) :
    ((H.induce S).induce T).Reachable a b := by
  induction L generalizing a with
  | nil => exact absurd rfl hL.ne_nil
  | cons m0 mt ih =>
    have hm0 : m0 = a.1.1 := Option.some.inj hL.2.1
    cases mt with
    | nil =>
      have hm1 : m0 = b.1.1 := Option.some.inj hL.2.2.1
      have hab : a = b := se (se (hm0.symm.trans hm1))
      rw [hab]
    | cons m1 mt' =>
      have hch := List.isChain_cons_cons.mp hL.2.2.2
      have hnd := List.nodup_cons.mp hL.1
      obtain ⟨hm1S, hm1T⟩ := hST m1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hadj : ((H.induce S).induce T).Adj a ⟨⟨m1, hm1S⟩, hm1T⟩ := by
        change H.Adj a.1.1 m1; rw [← hm0]; exact hch.1
      have htail : IsSimplePath H m1 b.1.1 (m1 :: mt') :=
        ⟨hnd.2, rfl, by simpa using hL.2.2.1, hch.2⟩
      exact hadj.reachable.trans (ih (a := ⟨⟨m1, hm1S⟩, hm1T⟩) htail
        (fun w hw => hST w (List.mem_cons_of_mem _ hw)))
lemma IsTwoConn.connected {G : SimpleGraph V} (h2 : IsTwoConn G) : G.Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := h2.1; omega)
  refine mk_connected hne fun a b => ?_
  have hcard : 0 < (univ \ ({a, b} : Finset V)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have hle : ({a, b} : Finset V).card ≤ 2 := card_le_two
    have := h2.1; omega
  obtain ⟨z, hz⟩ := card_pos.mp hcard
  have haz : a ≠ z := fun h => (mem_sdiff.mp hz).2 (by simp [h])
  have hbz : b ≠ z := fun h => (mem_sdiff.mp hz).2 (by simp [h])
  obtain ⟨p⟩ := h2.2 z ⟨a, haz⟩ ⟨b, hbz⟩
  exact ⟨p.map (SimpleGraph.Embedding.induce {v : V | v ≠ z}).toHom⟩
omit [DecidableEq V] in
lemma IsTwoConn.mono {G H : SimpleGraph V} (hle : G ≤ H) (h2 : IsTwoConn G) : IsTwoConn H := by
  refine ⟨h2.1, fun u => ?_⟩
  have hG := h2.2 u
  refine mk_connected hG.nonempty fun a b => ?_
  obtain ⟨p⟩ := hG a b
  exact ⟨p.map (⟨id, fun hab => hle hab⟩ : (G.induce {v | v ≠ u}) →g (H.induce {v | v ≠ u}))⟩
omit [DecidableEq V] in
lemma isTwoConn_of_equiv {W : Type} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h2 : IsTwoConn G) : IsTwoConn H := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact h2.1, fun u => ?_⟩
  have hne : Nonempty {w : W // w ≠ u} := by
    obtain ⟨⟨v, hv⟩⟩ := (h2.2 (e.symm u)).nonempty
    exact ⟨⟨e v, fun h => hv (by simpa using congrArg e.symm h)⟩⟩
  refine mk_connected hne fun a b => ?_
  have ha : e.symm a.1 ≠ e.symm u := fun h => a.2 (e.symm.injective h)
  have hb : e.symm b.1 ≠ e.symm u := fun h => b.2 (e.symm.injective h)
  obtain ⟨p⟩ := h2.2 (e.symm u) ⟨e.symm a.1, ha⟩ ⟨e.symm b.1, hb⟩
  let f : {v : V // v ≠ e.symm u} → {w : W // w ≠ u} :=
    fun v => ⟨e v.1, fun h => v.2 (by simpa using congrArg e.symm h)⟩
  let hom : (G.induce {v | v ≠ e.symm u}) →g (H.induce {w | w ≠ u}) :=
    ⟨f, fun {_ _} h => (e.map_rel_iff).mpr h⟩
  have hp := p.map hom
  have hfa : f ⟨e.symm a.1, ha⟩ = a := se (e.apply_symm_apply a.1)
  have hfb : f ⟨e.symm b.1, hb⟩ = b := se (e.apply_symm_apply b.1)
  exact ⟨hp.copy hfa hfb⟩
lemma isTwoConn_addApex {G : SimpleGraph V} {S : Finset V}
    (h2 : IsTwoConn G) (hS : 2 ≤ S.card) : IsTwoConn (addApex G S) := by
  refine ⟨by simp only [Fintype.card_option]; have := h2.1; omega, fun u => ?_⟩
  cases u with
  | none =>
    obtain ⟨v0⟩ := h2.connected.nonempty
    refine mk_connected ⟨⟨some v0, Option.some_ne_none v0⟩⟩ fun a b => ?_
    obtain ⟨va, hva⟩ := Option.ne_none_iff_exists'.mp a.2
    obtain ⟨vb, hvb⟩ := Option.ne_none_iff_exists'.mp b.2
    obtain ⟨p⟩ := h2.connected va vb
    let f : V → {w : Option V // w ≠ none} := fun v => ⟨some v, Option.some_ne_none v⟩
    let hom : G →g ((addApex G S).induce {w | w ≠ none}) := ⟨f, fun {_ _} h => h⟩
    have hp := p.map hom
    exact ⟨hp.copy (se hva.symm) (se hvb.symm)⟩
  | some u0 =>
    have hGu : (G.induce {v : V | v ≠ u0}).Connected := h2.2 u0
    have hs_ex : ∃ s ∈ S, s ≠ u0 := by
      have hcard : 0 < (S.erase u0).card := by
        by_cases huS : u0 ∈ S
        · rw [card_erase_of_mem huS]; omega
        · rw [erase_eq_of_notMem huS]; omega
      obtain ⟨s, hs⟩ := card_pos.mp hcard
      exact ⟨s, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
    obtain ⟨s, hsS, hsu⟩ := hs_ex
    let noneV : {w : Option V // w ≠ some u0} := ⟨none, by simp⟩
    have reach_none : ∀ a : {w : Option V // w ≠ some u0},
        ((addApex G S).induce {w | w ≠ some u0}).Reachable a noneV := by
      intro a
      cases ha : a.1 with
      | none =>
        have : a = noneV := se ha
        rw [this]
      | some va =>
        have hvau : va ≠ u0 := fun h => a.2 (by rw [ha, h])
        obtain ⟨p⟩ := hGu ⟨va, hvau⟩ ⟨s, hsu⟩
        let f : {v : V // v ≠ u0} → {w : Option V // w ≠ some u0} :=
          fun v => ⟨some v.1, fun h => v.2 (Option.some.inj h)⟩
        let hom : (G.induce {v | v ≠ u0}) →g ((addApex G S).induce {w | w ≠ some u0}) :=
          ⟨f, fun {_ _} h => h⟩
        have hp := p.map hom
        have hadj : ((addApex G S).induce {w | w ≠ some u0}).Adj (f ⟨s, hsu⟩) noneV := hsS
        have hr1 : ((addApex G S).induce {w | w ≠ some u0}).Reachable a (f ⟨s, hsu⟩) :=
          ⟨hp.copy (se ha.symm) rfl⟩
        exact hr1.trans hadj.reachable
    exact mk_connected ⟨noneV⟩ fun a b => (reach_none a).trans (reach_none b).symm
lemma isTwoConn_insert_deg2 {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V}
    (h2 : IsTwoConn (G.induce (S : Set V))) (hu : u ∉ S)
    (hdeg : 2 ≤ (G.neighborFinset u ∩ S).card) :
    IsTwoConn (G.induce ((insert u S : Finset V) : Set V)) := by
  let S' : Finset {v : V // v ∈ S} := univ.filter fun v => G.Adj u v.1
  have hS'card : 2 ≤ S'.card := by
    have hbij : S'.card = (G.neighborFinset u ∩ S).card := by
      refine card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        exact mem_inter.mpr ⟨(mem_neighborFinset G u v.1).mpr
          (mem_filter.mp hv).2, v.2⟩
      · intro v1 _ v2 _ h; exact se h
      · intro w hw
        rcases mem_inter.mp hw with ⟨hwN, hwS⟩
        exact ⟨⟨w, hwS⟩, mem_filter.mpr ⟨mem_univ _,
          (mem_neighborFinset G u w).mp hwN⟩, rfl⟩
    omega
  have hAp : IsTwoConn (addApex (G.induce (S : Set V)) S') := isTwoConn_addApex h2 hS'card
  let toFun : Option {v : V // v ∈ S} → {v : V // v ∈ (insert u S : Finset V)}
    | none => ⟨u, miS u S⟩
    | some v => ⟨v.1, miM v.2⟩
  let invFun : {v : V // v ∈ (insert u S : Finset V)} → Option {v : V // v ∈ S} := fun v =>
    if h : v.1 = u then none else some ⟨v.1, (mem_insert.mp v.2).resolve_left h⟩
  let e : Option {v : V // v ∈ S} ≃ {v : V // v ∈ (insert u S : Finset V)} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun a => by
        cases a with
        | none => simp [toFun, invFun]
        | some v =>
          have hvu : v.1 ≠ u := fun h => hu (h ▸ v.2)
          simp [toFun, invFun, hvu]
      right_inv := fun a => by
        by_cases h : a.1 = u
        · simp [invFun, h, toFun]; exact Subtype.ext h.symm
        · simp [invFun, h, toFun] }
  let gIso : addApex (G.induce (S : Set V)) S' ≃g G.induce ((insert u S : Finset V) : Set V) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        cases a <;> cases b
        · simp [e, toFun, addApex]
        · simp [e, toFun, addApex, S']
        · simp [e, toFun, addApex, S', adj_comm]
        · simp [e, toFun, addApex] }
  exact isTwoConn_of_equiv gIso hAp
def IsCutVertex (H : SimpleGraph V) (c : V) : Prop :=
  ¬ (H.induce {w : V | w ≠ c}).Connected
def IsSeparable (H : SimpleGraph V) : Prop :=
  H.Connected ∧ ∃ c : V, IsCutVertex H c
omit [DecidableEq V] in
lemma isTwoConn_iff_not_separable {H : SimpleGraph V} (hconn : H.Connected)
    (hcard : 3 ≤ Fintype.card V) : IsTwoConn H ↔ ¬ IsSeparable H := by
  constructor
  · rintro h2 ⟨_, c, hc⟩
    exact hc (h2.2 c)
  · intro hns
    refine ⟨hcard, fun c => ?_⟩
    by_contra hnc
    exact hns ⟨hconn, c, hnc⟩
def IsCompWithout (H : SimpleGraph V) (c : V) (S : Finset V) : Prop :=
  S.Nonempty ∧ c ∉ S ∧
    (∀ a ∈ S, ∀ b : V, b ≠ c → H.Adj a b → b ∈ S) ∧
    (H.induce (S : Set V)).Connected
noncomputable def compWithout (H : SimpleGraph V) (c u : V) : Finset V := by
  classical
  exact univ.filter fun w =>
    ∃ (hu : u ≠ c) (hw : w ≠ c), (H.induce {z : V | z ≠ c}).Reachable ⟨u, hu⟩ ⟨w, hw⟩
lemma mem_compWithout_iff {H : SimpleGraph V} {c u w : V} (hu : u ≠ c) :
    w ∈ compWithout H c u ↔
      ∃ hw : w ≠ c, (H.induce {z : V | z ≠ c}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  classical
  simp only [compWithout, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hw, hr⟩ => ⟨hw, hr⟩, fun ⟨hw, hr⟩ => ⟨hu, hw, hr⟩⟩
lemma self_mem_compWithout {H : SimpleGraph V} {c u : V} (hu : u ≠ c) :
    u ∈ compWithout H c u :=
  (mem_compWithout_iff hu).mpr ⟨hu, Reachable.refl _⟩
lemma not_mem_compWithout_cut {H : SimpleGraph V} {c u : V} (hu : u ≠ c) :
    c ∉ compWithout H c u := fun h => ((mem_compWithout_iff hu).mp h).1 rfl
lemma isCompWithout_compWithout {H : SimpleGraph V} {c u : V} (hu : u ≠ c) :
    IsCompWithout H c (compWithout H c u) := by
  refine ⟨⟨u, self_mem_compWithout hu⟩, not_mem_compWithout_cut hu, ?_, ?_⟩
  · intro a ha b hbc hab
    obtain ⟨hac, hra⟩ := (mem_compWithout_iff hu).mp ha
    exact (mem_compWithout_iff hu).mpr ⟨hbc, hra.trans (SimpleGraph.Adj.reachable (show (H.induce {z | z ≠ c}).Adj ⟨a, hac⟩ ⟨b, hbc⟩ from hab))⟩
  · have reach_u : ∀ a : {w : V // w ∈ (compWithout H c u : Set V)},
        (H.induce (compWithout H c u : Set V)).Reachable ⟨u, self_mem_compWithout hu⟩ a := by
      intro a
      obtain ⟨_, ⟨p⟩⟩ := (mem_compWithout_iff hu).mp a.2
      obtain ⟨Lp, hLp, hsub⟩ := exists_isSimplePath_of_walk p
      have hL : IsSimplePath H u a.1 (Lp.map Subtype.val) :=
        hLp.map Subtype.val svi (fun _ _ h => h)
      exact reachable_induce_of_isSimplePath hL fun w hw => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact (mem_compWithout_iff hu).mpr ⟨v.2, ⟨p.takeUntil v (hsub v hv)⟩⟩
    exact mk_connected ⟨⟨u, self_mem_compWithout hu⟩⟩ fun a b => (reach_u a).symm.trans (reach_u b)
lemma compWithout_eq_of_mem {H : SimpleGraph V} {c u : V} {S : Finset V}
    (hS : IsCompWithout H c S) (huS : u ∈ S) :
    S = compWithout H c u := by
  have hu : u ≠ c := fun h => hS.2.1 (h ▸ huS)
  ext w
  rw [mem_compWithout_iff hu]
  constructor
  · intro hwS
    have hw : w ≠ c := fun h => hS.2.1 (h ▸ hwS)
    obtain ⟨p⟩ := hS.2.2.2 ⟨u, huS⟩ ⟨w, hwS⟩
    let f : {z : V // z ∈ (S : Set V)} → {z : V // z ≠ c} :=
      fun z => ⟨z.1, fun h => hS.2.1 (h ▸ z.2)⟩
    exact ⟨hw, ⟨p.map ⟨f, fun h => h⟩⟩⟩
  · rintro ⟨hw, ⟨p⟩⟩
    have hwalk : ∀ {a b : {z : V // z ≠ c}} (q : (H.induce {z | z ≠ c}).Walk a b),
        a.1 ∈ S → b.1 ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y _ hab _ ih => intro ha; exact ih (hS.2.2.1 x.1 ha y.1 y.2 hab)
    exact hwalk p huS
omit [Fintype V] in
lemma exists_adj_cut_of_compWithout {H : SimpleGraph V} (hconn : H.Connected)
    {c : V} {S : Finset V} (hS : IsCompWithout H c S) :
    ∃ w ∈ S, H.Adj w c := by
  obtain ⟨u, huS⟩ := hS.1
  obtain ⟨p⟩ := hconn u c
  have hwalk : ∀ {a b : V} (q : H.Walk a b), a ∈ S → b ∉ S → ∃ w ∈ S, H.Adj w c := by
    intro a b q
    induction q with
    | nil => intro ha hna; exact absurd ha hna
    | @cons x y z hxy q ih =>
      intro hx hnz
      by_cases hyc : y = c
      · exact ⟨x, hx, hyc ▸ hxy⟩
      · exact ih (hS.2.2.1 x hx y hyc hxy) hnz
  exact hwalk p huS hS.2.1
def IsEndBlock (H : SimpleGraph V) (S : Finset V) (c : V) : Prop :=
  IsCutVertex H c ∧ IsCompWithout H c S ∧
    ∀ d ∈ S, ∀ u ∈ S, ∀ (hud : u ≠ d) (hcd : c ≠ d),
      (H.induce {z : V | z ≠ d}).Reachable ⟨u, hud⟩ ⟨c, hcd⟩
lemma exists_endBlock_subset {H : SimpleGraph V} {c0 : V} {S0 : Finset V}
    (hc0 : IsCutVertex H c0) (hS0 : IsCompWithout H c0 S0) :
    ∃ (c : V) (S : Finset V), S ⊆ S0 ∧ IsEndBlock H S c := by
  classical
  have hex : ∃ n : ℕ, ∃ (c : V) (S : Finset V),
      S ⊆ S0 ∧ IsCutVertex H c ∧ IsCompWithout H c S ∧ S.card = n :=
    ⟨S0.card, c0, S0, Finset.Subset.refl _, hc0, hS0, rfl⟩
  obtain ⟨c, S, hsub, hc, hS, hcard⟩ := Nat.find_spec hex
  refine ⟨c, S, hsub, hc, hS, ?_⟩
  intro d hdS u huS hud hcd
  by_contra hnr
  let S' := compWithout H d u
  have hS'comp : IsCompWithout H d S' := isCompWithout_compWithout hud
  have hc_not_S' : c ∉ S' := fun hcS' => hnr ((mem_compWithout_iff hud).mp hcS').2
  have hS'_sub_S : S' ⊆ S := by
    intro w hw
    obtain ⟨hwd, ⟨p⟩⟩ := (mem_compWithout_iff hud).mp hw
    have hno_c : ∀ v ∈ p.support, v.1 ≠ c := fun v hv hvc =>
      hc_not_S' ((mem_compWithout_iff hud).mpr ⟨hvc ▸ v.2, ⟨(p.takeUntil v hv).copy rfl (se hvc)⟩⟩)
    have hwalk : ∀ {a b : {z : V // z ≠ d}} (q : (H.induce {z | z ≠ d}).Walk a b),
        (∀ v ∈ q.support, v.1 ≠ c) → a.1 ∈ S → b.1 ∈ S := by
      intro a b q
      induction q with
      | nil => intro _ ha; exact ha
      | @cons x y z hxy q ih =>
        intro hnc ha
        have hyc : y.1 ≠ c := hnc y (by simp)
        exact ih (fun v hv => hnc v (by simp [hv])) (hS.2.2.1 x.1 ha y.1 hyc hxy)
    exact hwalk p hno_c huS
  have hS'_ssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨hS'_sub_S, fun heq => hS'comp.2.1 (heq ▸ hdS)⟩
  have hlt : S'.card < Nat.find hex := by
    rw [← hcard]; exact Finset.card_lt_card hS'_ssub
  have hd_cut : IsCutVertex H d := fun hconn => hnr (hconn ⟨u, hud⟩ ⟨c, hcd⟩)
  exact Nat.find_min hex hlt ⟨d, S', hS'_sub_S.trans hsub, hd_cut, hS'comp, rfl⟩
omit [Fintype V] in
lemma IsEndBlock.not_cutVertex {H : SimpleGraph V} (hconn : H.Connected)
    {S : Finset V} {c d : V} (heb : IsEndBlock H S c) (hd : d ∈ S) :
    ¬ IsCutVertex H d := by
  intro hcut
  apply hcut
  have hcd : c ≠ d := fun h => heb.2.1.2.1 (h ▸ hd)
  have reach_c : ∀ a : {w : V // w ≠ d}, (H.induce {w | w ≠ d}).Reachable a ⟨c, hcd⟩ := by
    intro a
    by_cases haS : a.1 ∈ S
    · exact heb.2.2 d hd a.1 haS a.2 hcd
    · by_cases hac : a.1 = c
      · have : a = ⟨c, hcd⟩ := se hac; rw [this]
      · obtain ⟨p⟩ := hconn a.1 c
        obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
        have hpath : ∀ {M : List V} {x : V}, IsSimplePath H x c M → x ∉ S → x ≠ c →
            ∃ hx : x ≠ d, (H.induce {w | w ≠ d}).Reachable ⟨x, hx⟩ ⟨c, hcd⟩ := by
          intro M
          induction M with
          | nil => intro _ hM _ _; exact absurd rfl hM.ne_nil
          | cons m0 mt ih =>
            intro x hM hxS hxc
            have hm0 : m0 = x := Option.some.inj hM.2.1
            have hxd : x ≠ d := fun h => hxS (h ▸ hd)
            cases mt with
            | nil =>
              have hm1 : m0 = c := Option.some.inj hM.2.2.1
              exact absurd (hm0.symm.trans hm1) hxc
            | cons m1 mt' =>
              have hch := List.isChain_cons_cons.mp hM.2.2.2
              have hnd := List.nodup_cons.mp hM.1
              have hxm1 : H.Adj x m1 := hm0 ▸ hch.1
              by_cases hm1c : m1 = c
              · exact ⟨hxd, SimpleGraph.Adj.reachable (show (H.induce {w | w ≠ d}).Adj ⟨x, hxd⟩ ⟨c, hcd⟩ from hm1c ▸ hxm1)⟩
              · have hm1S : m1 ∉ S := fun hm1S => hxS (heb.2.1.2.2.1 m1 hm1S x hxc hxm1.symm)
                have htail : IsSimplePath H m1 c (m1 :: mt') :=
                  ⟨hnd.2, rfl, by simpa using hM.2.2.1, hch.2⟩
                obtain ⟨hm1d, hr⟩ := ih htail hm1S hm1c
                exact ⟨hxd, (SimpleGraph.Adj.reachable (show (H.induce {w | w ≠ d}).Adj ⟨x, hxd⟩ ⟨m1, hm1d⟩ from hxm1)).trans hr⟩
        obtain ⟨_, hr⟩ := hpath hL haS hac
        exact hr
  exact mk_connected ⟨⟨c, hcd⟩⟩ fun a b => (reach_c a).trans (reach_c b).symm
omit [DecidableEq V] in
lemma twoConn_del_endBlock_adj {G : SimpleGraph V} (h2 : IsTwoConn G) (u : V)
    {S : Finset {v : V // v ≠ u}} {c : {v : V // v ≠ u}}
    (heb : IsEndBlock (G.induce {v | v ≠ u}) S c) :
    ∃ w ∈ S, G.Adj u w.1 := by
  by_contra hno
  push Not at hno
  obtain ⟨a, haS⟩ := heb.2.1.1
  have hau : a.1 ≠ c.1 := fun h => heb.2.1.2.1 (se h ▸ haS)
  obtain ⟨p⟩ := h2.2 c.1 ⟨a.1, hau⟩ ⟨u, c.2.symm⟩
  let Sval : Finset V := S.map vEmb
  have ha_in : a.1 ∈ Sval := mem_map.mpr ⟨a, haS, rfl⟩
  have hu_not : u ∉ Sval := fun h => by
    obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2 hw
  have hwalk : ∀ {x y : {v : V // v ≠ c.1}} (q : (G.induce {v | v ≠ c.1}).Walk x y),
      x.1 ∈ Sval → y.1 ∈ Sval := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x y z hxy q ih =>
      intro hx
      obtain ⟨x', hx'S, hx'eq⟩ := mem_map.mp hx
      have hx'val : x'.1 = x.1 := hx'eq
      have hyu : y.1 ≠ u := fun hyu => by
        apply hno x' hx'S
        have h1 : G.Adj x.1 y.1 := hxy
        rw [← hx'val, hyu] at h1
        exact h1.symm
      have hyc : (⟨y.1, hyu⟩ : {v : V // v ≠ u}) ≠ c := fun h => y.2 (congrArg Subtype.val h)
      have hadj : (G.induce {v | v ≠ u}).Adj x' ⟨y.1, hyu⟩ := by
        change G.Adj x'.1 y.1; rw [hx'val]; exact hxy
      have hyS : ⟨y.1, hyu⟩ ∈ S := heb.2.1.2.2.1 x' hx'S ⟨y.1, hyu⟩ hyc hadj
      exact ih (mem_map.mpr ⟨⟨y.1, hyu⟩, hyS, rfl⟩)
  exact hu_not (hwalk p ha_in)
lemma isTwoConn_add_edges_to_endBlocks {H H' : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (_hconn : H.Connected) (hle : H ≤ H')
    {v : V} (hv : ¬ IsCutVertex H v)
    (hedges : ∀ (S : Finset V) (c : V), IsEndBlock H S c → v ∉ S → ∃ w ∈ S, H'.Adj v w) :
    IsTwoConn H' := by
  refine ⟨hcard, fun u => ?_⟩
  by_cases hcut : IsCutVertex H u
  · have huv : v ≠ u := fun h => hv (h ▸ hcut)
    have reach_v : ∀ a : {w : V // w ≠ u}, (H'.induce {w | w ≠ u}).Reachable a ⟨v, huv⟩ := by
      intro a
      let S0 := compWithout H u a.1
      have hS0 : IsCompWithout H u S0 := isCompWithout_compWithout a.2
      by_cases hvS0 : v ∈ S0
      · obtain ⟨_, ⟨p⟩⟩ := (mem_compWithout_iff a.2).mp hvS0
        exact ⟨p.map (⟨id, fun hab => hle hab⟩ : (H.induce {w | w ≠ u}) →g (H'.induce {w | w ≠ u}))⟩
      · obtain ⟨c, S, hsub, heb⟩ := exists_endBlock_subset hcut hS0
        have hvS : v ∉ S := fun h => hvS0 (hsub h)
        obtain ⟨w, hwS, hvw⟩ := hedges S c heb hvS
        have hwS0 : w ∈ S0 := hsub hwS
        obtain ⟨hwu, ⟨p⟩⟩ := (mem_compWithout_iff a.2).mp hwS0
        have hr1 : (H'.induce {z | z ≠ u}).Reachable a ⟨w, hwu⟩ :=
          ⟨p.map (⟨id, fun hab => hle hab⟩ : (H.induce {z | z ≠ u}) →g (H'.induce {z | z ≠ u}))⟩
        have hadj : (H'.induce {z | z ≠ u}).Adj ⟨w, hwu⟩ ⟨v, huv⟩ := hvw.symm
        exact hr1.trans hadj.reachable
    exact mk_connected ⟨⟨v, huv⟩⟩ fun a b => (reach_v a).trans (reach_v b).symm
  · have hHu : (H.induce {w | w ≠ u}).Connected := not_not.mp hcut
    refine mk_connected hHu.nonempty fun a b => ?_
    obtain ⟨p⟩ := hHu a b
    exact ⟨p.map (⟨id, fun hab => hle hab⟩ : (H.induce {w | w ≠ u}) →g (H'.induce {w | w ≠ u}))⟩
lemma isTwoConn_addApex_to_endBlocks {H : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hconn : H.Connected)
    {S_adj : Finset V} (hS2 : 2 ≤ S_adj.card)
    (hedges : ∀ (S : Finset V) (c : V), IsEndBlock H S c → ∃ w ∈ S, w ∈ S_adj) :
    IsTwoConn (addApex H S_adj) := by
  refine ⟨by simp only [Fintype.card_option]; omega, fun u => ?_⟩
  cases u with
  | none =>
    obtain ⟨v0⟩ := hconn.nonempty
    refine mk_connected ⟨⟨some v0, Option.some_ne_none v0⟩⟩ fun a b => ?_
    obtain ⟨va, hva⟩ := Option.ne_none_iff_exists'.mp a.2
    obtain ⟨vb, hvb⟩ := Option.ne_none_iff_exists'.mp b.2
    obtain ⟨p⟩ := hconn va vb
    let f : V → {w : Option V // w ≠ none} := fun v => ⟨some v, Option.some_ne_none v⟩
    exact ⟨(p.map ⟨f, fun h => h⟩).copy (se hva.symm) (se hvb.symm)⟩
  | some u0 =>
    let noneV : {w : Option V // w ≠ some u0} := ⟨none, by simp⟩
    have reach_none : ∀ a : {w : Option V // w ≠ some u0},
        ((addApex H S_adj).induce {w | w ≠ some u0}).Reachable a noneV := by
      intro a
      cases ha : a.1 with
      | none => exact (se ha : a = noneV) ▸ Reachable.refl _
      | some va =>
        have hvau : va ≠ u0 := fun h => a.2 (by rw [ha, h])
        let f : {v : V // v ≠ u0} → {w : Option V // w ≠ some u0} :=
          fun v => ⟨some v.1, fun h => v.2 (Option.some.inj h)⟩
        by_cases hcut : IsCutVertex H u0
        · let S0 := compWithout H u0 va
          obtain ⟨c, S, hsub, heb⟩ := exists_endBlock_subset hcut (isCompWithout_compWithout hvau)
          obtain ⟨w, hwS, hwAdj⟩ := hedges S c heb
          obtain ⟨hwu, ⟨p⟩⟩ := (mem_compWithout_iff hvau).mp (hsub hwS)
          have hr1 : ((addApex H S_adj).induce {w | w ≠ some u0}).Reachable a (f ⟨w, hwu⟩) :=
            ⟨(p.map ⟨f, fun h => h⟩).copy (se ha.symm) rfl⟩
          have hadj : ((addApex H S_adj).induce {w | w ≠ some u0}).Adj (f ⟨w, hwu⟩) noneV := hwAdj
          exact hr1.trans hadj.reachable
        · have hHu : (H.induce {v | v ≠ u0}).Connected := not_not.mp hcut
          have hs_ex : ∃ s ∈ S_adj, s ≠ u0 := by
            have hpos : 0 < (S_adj.erase u0).card := by
              by_cases hu : u0 ∈ S_adj
              · rw [card_erase_of_mem hu]; omega
              · rw [erase_eq_of_notMem hu]; omega
            obtain ⟨s, hs⟩ := card_pos.mp hpos
            exact ⟨s, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
          obtain ⟨s, hsAdj, hsu⟩ := hs_ex
          obtain ⟨p⟩ := hHu ⟨va, hvau⟩ ⟨s, hsu⟩
          have hr1 : ((addApex H S_adj).induce {w | w ≠ some u0}).Reachable a (f ⟨s, hsu⟩) :=
            ⟨(p.map ⟨f, fun h => h⟩).copy (se ha.symm) rfl⟩
          have hadj : ((addApex H S_adj).induce {w | w ≠ some u0}).Adj (f ⟨s, hsu⟩) noneV := hsAdj
          exact hr1.trans hadj.reachable
    exact mk_connected ⟨noneV⟩ fun a b => (reach_none a).trans (reach_none b).symm
lemma isTwoConn_twoCut_side {G : SimpleGraph V} (h2 : IsTwoConn G)
    {x y : V} (hxy : x ≠ y) {S : Finset V}
    (hSne : S.Nonempty) (hxS : x ∉ S) (hyS : y ∉ S)
    (hclosed : ∀ a ∈ S, ∀ b : V, b ≠ x → b ≠ y → G.Adj a b → b ∈ S) :
    let U : Finset V := insert x (insert y S)
    let xU : {v : V // v ∈ (U : Set V)} := ⟨x, miS ..⟩
    let yU : {v : V // v ∈ (U : Set V)} := ⟨y, miM (miS ..)⟩
    IsTwoConn (addEdge (G.induce (U : Set V)) xU yU) := by
  intro U xU yU
  have hUcard : 3 ≤ Fintype.card (U : Set V) := by
    rw [card_coe_finset]
    have h1 : x ∉ insert y S := by simp [hxy, hxS]
    rw [card_insert_of_notMem h1, card_insert_of_notMem hyS]
    have := card_pos.mpr hSne; omega
  refine ⟨hUcard, fun u => ?_⟩
  let G' := addEdge (G.induce (U : Set V)) xU yU
  refine mk_connected (nonempty_subtype_ne_of_two_le (by omega) u) fun a b => ?_
  have hau : a.1.1 ≠ u.1 := fun h => a.2 (se h)
  have hbu : b.1.1 ≠ u.1 := fun h => b.2 (se h)
  obtain ⟨p⟩ := h2.2 u.1 ⟨a.1.1, hau⟩ ⟨b.1.1, hbu⟩
  obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
  let L : List V := Lp.map Subtype.val
  have hL : IsSimplePath G a.1.1 b.1.1 L :=
    hLp.map Subtype.val svi (fun _ _ h => h)
  have huL : u.1 ∉ L := fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv
  have reach_or_exit : ∀ {M : List V} {p1 p2 : {v : {w : V // w ∈ (U : Set V)} // v ≠ u}},
      IsSimplePath G p1.1.1 p2.1.1 M → u.1 ∉ M →
      (G'.induce {w | w ≠ u}).Reachable p1 p2 ∨
      ∃ pv : {v : {w : V // w ∈ (U : Set V)} // v ≠ u},
        (pv.1.1 = x ∨ pv.1.1 = y) ∧ (G'.induce {w | w ≠ u}).Reachable p1 pv := by
    intro M
    induction M with
    | nil => intro _ _ hM _; exact absurd rfl hM.ne_nil
    | cons m0 mt ih =>
      intro p1 p2 hM huM
      have hm0 : m0 = p1.1.1 := Option.some.inj hM.2.1
      cases mt with
      | nil =>
        have hm1 : m0 = p2.1.1 := Option.some.inj hM.2.2.1
        have hp : p1 = p2 := se (se (hm0.symm.trans hm1))
        exact Or.inl (hp ▸ Reachable.refl _)
      | cons m1 mt' =>
        have hch := List.isChain_cons_cons.mp hM.2.2.2
        have hnd := List.nodup_cons.mp hM.1
        have hadjG : G.Adj p1.1.1 m1 := hm0 ▸ hch.1
        by_cases hm1U : m1 ∈ U
        · have hm1u : (⟨m1, hm1U⟩ : {w : V // w ∈ (U : Set V)}) ≠ u := fun h =>
            huM (congrArg Subtype.val h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
          let pm1 : {v : {w : V // w ∈ (U : Set V)} // v ≠ u} := ⟨⟨m1, hm1U⟩, hm1u⟩
          have hadj : (G'.induce {w | w ≠ u}).Adj p1 pm1 := Or.inl hadjG
          have htail : IsSimplePath G pm1.1.1 p2.1.1 (m1 :: mt') :=
            ⟨hnd.2, rfl, by simpa using hM.2.2.1, hch.2⟩
          rcases ih htail (fun h => huM (List.mem_cons_of_mem _ h)) with hr | ⟨pv, hxy_pv, hr⟩
          · exact Or.inl (hadj.reachable.trans hr)
          · exact Or.inr ⟨pv, hxy_pv, hadj.reachable.trans hr⟩
        ·
          have hp1_xy : p1.1.1 = x ∨ p1.1.1 = y := by
            rcases mem_insert.mp p1.1.2 with h1 | h2
            · exact Or.inl h1
            · rcases mem_insert.mp h2 with h3 | h4
              · exact Or.inr h3
              · have hnx : m1 ≠ x := fun h => hm1U (h ▸ miS ..)
                have hny : m1 ≠ y := fun h => hm1U (h ▸ miM (miS ..))
                exact absurd (miM (miM (hclosed _ h4 _ hnx hny hadjG))) hm1U
          exact Or.inr ⟨p1, hp1_xy, Reachable.refl _⟩
  rcases reach_or_exit hL huL with hr | ⟨pv1, hxy1, hr1⟩
  · exact hr
  · rcases reach_or_exit hL.reverse (by simpa using huL) with hr | ⟨pv2, hxy2, hr2⟩
    · exact hr.symm
    · have hr12 : (G'.induce {w | w ≠ u}).Reachable pv1 pv2 := by
        by_cases heq : pv1.1.1 = pv2.1.1
        · exact (se (se heq) : pv1 = pv2) ▸ Reachable.refl _
        · refine SimpleGraph.Adj.reachable (Or.inr ⟨fun h => heq (congrArg Subtype.val h), ?_⟩)
          rcases hxy1 with h1 | h1 <;> rcases hxy2 with h2 | h2
          · exact absurd (h1.trans h2.symm) heq
          · exact Or.inl ⟨se h1, se h2⟩
          · exact Or.inr ⟨se h1, se h2⟩
          · exact absurd (h1.trans h2.symm) heq
      exact (hr1.trans hr12).trans hr2.symm
lemma isTwoConn_del_clique_nhbd {G : SimpleGraph V} (h2 : IsTwoConn G)
    (hcard : 4 ≤ Fintype.card V) {u : V}
    (hclique : ∀ a b : V, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b) :
    IsTwoConn (G.induce {v : V | v ≠ u}) := by
  have hcard' : 3 ≤ Fintype.card ↑{v : V | v ≠ u} := by
    change 3 ≤ Fintype.card {v : V // v ≠ u}; rw [card_subtype_ne]; omega
  refine ⟨hcard', fun c => ?_⟩
  refine mk_connected (nonempty_subtype_ne_of_two_le (by omega) c) fun a b => ?_
  have hac : a.1.1 ≠ c.1 := fun h => a.2 (se h)
  have hbc : b.1.1 ≠ c.1 := fun h => b.2 (se h)
  obtain ⟨p⟩ := h2.2 c.1 ⟨a.1.1, hac⟩ ⟨b.1.1, hbc⟩
  obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
  let L : List V := Lp.map Subtype.val
  have hL : IsSimplePath G a.1.1 b.1.1 L :=
    hLp.map Subtype.val svi (fun _ _ h => h)
  have hcL : c.1 ∉ L := fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv
  have liftAvoid : ∀ {M : List V}, IsSimplePath G a.1.1 b.1.1 M → c.1 ∉ M → u ∉ M →
      ((G.induce {v | v ≠ u}).induce {w | w ≠ c}).Reachable a b := fun hM hcM huM =>
    reachable_induce2_of_isSimplePath hM fun w hw =>
      ⟨fun h => huM (h ▸ hw), fun h => hcM (congrArg Subtype.val h ▸ hw)⟩
  by_cases huL : u ∈ L
  · obtain ⟨A, B, hEq, _, _, hdisj⟩ := isSimplePath_split hL huL
    have hAne : A ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hEq
      have := hL.2.1; rw [hEq] at this; exact a.1.2 (Option.some.inj this).symm
    have hBne : B ≠ [] := by
      intro hnil; rw [hnil] at hEq
      have := hL.2.2.1; rw [hEq, List.getLast?_concat] at this; exact b.1.2 (Option.some.inj this).symm
    have hnd := List.nodup_append.mp (hEq ▸ hL.1)
    have hch := List.isChain_append.mp (hEq ▸ hL.2.2.2)
    have hch2 := List.isChain_cons.mp hch.2.1
    have hAB_ch : (A ++ B).IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨hch.1, hch2.2, fun p hp q hq => ?_⟩
      have hpu : G.Adj p u := hch.2.2 p hp u (by simp)
      have huq : G.Adj u q := hch2.1 q hq
      have hpq : p ≠ q := fun h => (hdisj p (List.mem_of_getLast? hp)).2 (h ▸ List.mem_of_head? hq)
      exact hclique p q hpu.symm huq hpq
    have hAB_path : IsSimplePath G a.1.1 b.1.1 (A ++ B) := by
      refine ⟨List.nodup_append.mpr ⟨hnd.1, (List.nodup_cons.mp hnd.2.1).2,
        fun p hp q hq hab => (hdisj p hp).2 (hab ▸ hq)⟩, ?_, ?_, hAB_ch⟩
      · cases A with
        | nil => exact absurd rfl hAne
        | cons x t => simpa [hEq] using hL.2.1
      · rw [List.getLast?_append_of_ne_nil _ hBne]
        have := hL.2.2.1
        rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil hBne] at this
        exact this
    have hcAB : c.1 ∉ A ++ B := fun h => hcL (by
      rw [hEq]; rcases List.mem_append.mp h with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem u h2))
    have huAB : u ∉ A ++ B := fun h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact (hdisj u h1).1 rfl
      · exact (List.nodup_cons.mp hnd.2.1).1 h2
    exact liftAvoid hAB_path hcAB huAB
  · exact liftAvoid hL hcL huL
lemma exists_cutVertex_one_nontrivial_comp {H : SimpleGraph V} [DecidableRel H.Adj]
    (hsep : IsSeparable H)
    (hnotStar : ¬ ∃ c : V, ∀ w : V, w ≠ c → H.degree w = 1)
    (hall2 : ∀ (S : Finset V) (c : V), IsEndBlock H S c → S.card = 1) :
    ∃ v : V, IsCutVertex H v ∧
      let Lv : Finset V := univ.filter fun w => H.Adj v w ∧ H.degree w = 1
      let C : Finset V := univ \ insert v Lv
      Lv.Nonempty ∧
      (∀ w ∈ Lv, H.neighborFinset w = {v}) ∧
      2 ≤ C.card ∧
      (H.induce (C : Set V)).Connected ∧
      (∀ (S : Finset {z : V // z ∈ (insert v C : Finset V)}) (c : {z : V // z ∈ (insert v C : Finset V)}),
        IsEndBlock (H.induce ((insert v C : Finset V) : Set V)) S c →
        ⟨v, miS ..⟩ ∉ S →
        IsEndBlock H (S.map vEmb) c.1) := by
  classical
  let L : Finset V := univ.filter fun w => H.degree w = 1
  let HstarV : Finset V := univ \ L
  have hconn := hsep.1
  have hcard3 : 3 ≤ Fintype.card V := by
    obtain ⟨c, hc⟩ := hsep.2
    by_contra hlt
    apply hc
    have hcard_lt : Fintype.card {w : V // w ≠ c} ≤ 1 := by
      rw [card_subtype_ne]; omega
    by_cases hne : Nonempty {w : V // w ≠ c}
    · refine mk_connected hne fun a b => ?_
      have hab : a = b := Fintype.card_le_one_iff.mp hcard_lt a b
      rw [hab]
    ·
      exfalso
      apply hnotStar
      refine ⟨c, fun w hwc => absurd ⟨⟨w, hwc⟩⟩ hne⟩
  have leaf_nb_not_leaf : ∀ w ∈ L, ∀ z : V, H.Adj w z → z ∉ L := by
    intro w hwL z hwz hzL
    have hdw : (H.neighborFinset w).card = 1 := by
      rw [card_neighborFinset_eq_degree]; exact (mem_filter.mp hwL).2
    have hdz : (H.neighborFinset z).card = 1 := by
      rw [card_neighborFinset_eq_degree]; exact (mem_filter.mp hzL).2
    have hNw : H.neighborFinset w = {z} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp hdw
      have hz_in : z ∈ H.neighborFinset w := (mem_neighborFinset H w z).mpr hwz
      rw [ha, mem_singleton] at hz_in; rw [ha, hz_in]
    have hNz : H.neighborFinset z = {w} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp hdz
      have hw_in : w ∈ H.neighborFinset z := (mem_neighborFinset H z w).mpr hwz.symm
      rw [ha, mem_singleton] at hw_in; rw [ha, hw_in]
    have hrem : (univ \ ({w, z} : Finset V)).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ,
        card_pair hwz.ne]; omega
    obtain ⟨t, ht⟩ := hrem
    have htw : t ≠ w := fun h => (mem_sdiff.mp ht).2 (by simp [h])
    have htz : t ≠ z := fun h => (mem_sdiff.mp ht).2 (by simp [h])
    obtain ⟨p⟩ := hconn w t
    have hstay : ∀ {a b : V} (q : H.Walk a b), (a = w ∨ a = z) → (b = w ∨ b = z) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y _ hxy _ ih =>
        rintro (rfl | rfl)
        · have hy : y ∈ H.neighborFinset x := (mem_neighborFinset H x y).mpr hxy
          rw [hNw, mem_singleton] at hy; exact ih (Or.inr hy)
        · have hy : y ∈ H.neighborFinset x := (mem_neighborFinset H x y).mpr hxy
          rw [hNz, mem_singleton] at hy; exact ih (Or.inl hy)
    rcases hstay p (Or.inl rfl) with rfl | rfl
    · exact htw rfl
    · exact htz rfl
  have hL_ne : L.Nonempty := by
    obtain ⟨c0, hc0⟩ := hsep.2
    have hex_u : ∃ u : V, u ≠ c0 := by
      have : 0 < (univ.erase c0).card := by rw [card_erase_of_mem (mem_univ _), card_univ]; omega
      obtain ⟨u, hu⟩ := card_pos.mp this; exact ⟨u, (mem_erase.mp hu).1⟩
    obtain ⟨u0, hu0⟩ := hex_u
    obtain ⟨c, S, _, heb⟩ := exists_endBlock_subset hc0 (isCompWithout_compWithout hu0)
    obtain ⟨w, hwEq⟩ := card_eq_one.mp (hall2 S c heb)
    have hwS : w ∈ S := by rw [hwEq]; exact mem_singleton_self w
    have hwc : w ≠ c := fun h => heb.2.1.2.1 (h ▸ hwS)
    have hNw : H.neighborFinset w = {c} := by
      ext z
      simp only [mem_neighborFinset, mem_singleton]
      constructor
      · intro hwz
        by_contra hzc
        have hzS : z ∈ S := heb.2.1.2.2.1 w hwS z hzc hwz
        rw [hwEq, mem_singleton] at hzS
        exact H.loopless.irrefl w (hzS ▸ hwz)
      · rintro rfl
        obtain ⟨w', hw'S, hw'c⟩ := exists_adj_cut_of_compWithout hconn heb.2.1
        rw [hwEq, mem_singleton] at hw'S
        exact hw'S ▸ hw'c
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [← card_neighborFinset_eq_degree, hNw, card_singleton]
  have hHstar_card2 : 2 ≤ HstarV.card := by
    by_contra hlt
    have hne : HstarV.Nonempty := by
      obtain ⟨w, hwL⟩ := hL_ne
      have hdw : 1 ≤ (H.neighborFinset w).card := by
        rw [card_neighborFinset_eq_degree, (mem_filter.mp hwL).2]
      obtain ⟨z, hz⟩ := card_pos.mp hdw
      exact ⟨z, mem_sdiff.mpr ⟨mem_univ _,
        leaf_nb_not_leaf w hwL z ((mem_neighborFinset H w z).mp hz)⟩⟩
    have h1 : HstarV.card = 1 := by have := card_pos.mpr hne; omega
    obtain ⟨c, hcEq⟩ := card_eq_one.mp h1
    apply hnotStar
    refine ⟨c, fun w hwc => ?_⟩
    have hw_not : w ∉ HstarV := by rw [hcEq, mem_singleton]; exact hwc
    have hwL : w ∈ L := by
      by_contra h; exact hw_not (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    exact (mem_filter.mp hwL).2
  have hHstar_conn : (H.induce (HstarV : Set V)).Connected := by
    have hHstar_ne : Nonempty {z : V // z ∈ (HstarV : Set V)} := by
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < HstarV.card)
      exact ⟨⟨w, hw⟩⟩
    refine mk_connected hHstar_ne fun a b => ?_
    obtain ⟨p⟩ := hconn a.1 b.1
    obtain ⟨M, hM, _⟩ := exists_isSimplePath_of_walk p
    have hM_in : ∀ z ∈ M, z ∈ HstarV := by
      intro z hz
      by_cases hza : z = a.1
      · exact hza ▸ a.2
      · by_cases hzb : z = b.1
        · exact hzb ▸ b.2
        · obtain ⟨M1, M2, hMeq, _, _, hdisj⟩ := isSimplePath_split hM hz
          have hM1ne : M1 ≠ [] := by
            intro hnil; rw [hnil, List.nil_append] at hMeq
            have := hM.2.1; rw [hMeq] at this; exact hza (Option.some.inj this)
          have hM2ne : M2 ≠ [] := by
            intro hnil; rw [hnil] at hMeq
            have := hM.2.2.1; rw [hMeq, List.getLast?_concat] at this; exact hzb (Option.some.inj this)
          have hch1 := List.isChain_append.mp (hMeq ▸ hM.2.2.2)
          have hch2 := List.isChain_cons.mp hch1.2.1
          have hp1_ne : M1.getLast? ≠ none := by cases M1; exact absurd rfl hM1ne; simp
          have hp2_ne : M2.head? ≠ none := by cases M2; exact absurd rfl hM2ne; simp
          obtain ⟨p1, hp1⟩ := Option.ne_none_iff_exists'.mp hp1_ne
          obtain ⟨p2, hp2⟩ := Option.ne_none_iff_exists'.mp hp2_ne
          have hadj1 : H.Adj z p1 := (hch1.2.2 p1 hp1 z (by simp)).symm
          have hadj2 : H.Adj z p2 := hch2.1 p2 hp2
          have hpne : p1 ≠ p2 := fun h => (hdisj p1 (List.mem_of_getLast? hp1)).2 (h ▸ List.mem_of_head? hp2)
          have hdeg2 : 2 ≤ H.degree z := by
            rw [← card_neighborFinset_eq_degree]
            have hsub : ({p1, p2} : Finset V) ⊆ H.neighborFinset z := by
              intro q hq; rcases mem_insert.mp hq with hq1 | hq'
              · rw [hq1]; exact (mem_neighborFinset H z p1).mpr hadj1
              · rw [mem_singleton.mp hq']; exact (mem_neighborFinset H z p2).mpr hadj2
            have := card_le_card hsub; rw [card_pair hpne] at this; exact this
          exact mem_sdiff.mpr ⟨mem_univ _, fun hzL => by
            have := (mem_filter.mp hzL).2; omega⟩
    exact reachable_induce_of_isSimplePath hM hM_in
  have hv_ex : ∃ v : {z : V // z ∈ (HstarV : Set V)},
      ¬ IsCutVertex (H.induce (HstarV : Set V)) v ∧ ∃ w ∈ L, H.Adj v.1 w := by
    let Hstar := H.induce (HstarV : Set V)
    by_cases hsepStar : IsSeparable Hstar
    · obtain ⟨c0, hc0⟩ := hsepStar.2
      have hex_u : ∃ u : {z : V // z ∈ (HstarV : Set V)}, u ≠ c0 := by
        have hpos : 0 < (univ.erase c0).card := by
          rw [card_erase_of_mem (mem_univ _), card_univ, card_coe_finset]; omega
        obtain ⟨u, hu⟩ := card_pos.mp hpos; exact ⟨u, (mem_erase.mp hu).1⟩
      obtain ⟨u0, hu0⟩ := hex_u
      obtain ⟨c, S, _, heb⟩ := exists_endBlock_subset hc0 (isCompWithout_compWithout hu0)
      by_cases hhasL : ∃ v ∈ S, ∃ w ∈ L, H.Adj v.1 w
      · obtain ⟨v, hvS, w, hwL, hvw⟩ := hhasL
        exact ⟨v, heb.not_cutVertex hHstar_conn hvS, w, hwL, hvw⟩
      ·
        push Not at hhasL
        let Sval : Finset V := S.map vEmb
        have hSval_comp : IsCompWithout H c.1 Sval := by
          refine ⟨⟨(heb.2.1.1.choose).1, mem_map.mpr ⟨_, heb.2.1.1.choose_spec, rfl⟩⟩,
            fun hc => by obtain ⟨a, haS, haEq⟩ := mem_map.mp hc; exact heb.2.1.2.1 (se haEq ▸ haS),
            ?_, ?_⟩
          · intro a ha b hbc hab
            obtain ⟨a', ha'S, rfl⟩ := mem_map.mp ha
            have hb_notL : b ∉ L := fun hbL => hhasL a' ha'S b hbL hab
            have hbH : b ∈ HstarV := mem_sdiff.mpr ⟨mem_univ _, hb_notL⟩
            have hbS : ⟨b, hbH⟩ ∈ S := heb.2.1.2.2.1 a' ha'S ⟨b, hbH⟩ (fun h => hbc (congrArg Subtype.val h)) hab
            exact mem_map.mpr ⟨⟨b, hbH⟩, hbS, rfl⟩
          · refine mk_connected ⟨⟨heb.2.1.1.choose.1, mem_map.mpr ⟨_, heb.2.1.1.choose_spec, rfl⟩⟩⟩ fun a b => ?_
            obtain ⟨a', ha'S, ha'eq⟩ := mem_map.mp a.2
            obtain ⟨b', hb'S, hb'eq⟩ := mem_map.mp b.2
            obtain ⟨p⟩ := heb.2.1.2.2.2 ⟨a', ha'S⟩ ⟨b', hb'S⟩
            let f : {x : {z // z ∈ (HstarV : Set V)} // x ∈ (S : Set _)} → {z : V // z ∈ (Sval : Set V)} :=
              fun x => ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            exact ⟨(p.map ⟨f, fun h => h⟩).copy (se ha'eq) (se hb'eq)⟩
        have hc_cutH : IsCutVertex H c.1 := by
          intro hHcc
          apply heb.1
          have hne_c : Nonempty {w : {z : V // z ∈ (HstarV : Set V)} // w ≠ c} :=
            ⟨⟨heb.2.1.1.choose, fun h => heb.2.1.2.1 (h ▸ heb.2.1.1.choose_spec)⟩⟩
          refine mk_connected hne_c fun a b => ?_
          have hac : a.1.1 ≠ c.1 := fun h => a.2 (se h)
          have hbc : b.1.1 ≠ c.1 := fun h => b.2 (se h)
          obtain ⟨p⟩ := hHcc ⟨a.1.1, hac⟩ ⟨b.1.1, hbc⟩
          obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
          let M := Lp.map Subtype.val
          have hM : IsSimplePath H a.1.1 b.1.1 M := hLp.map Subtype.val svi (fun _ _ h => h)
          have hcM : c.1 ∉ M := fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv
          have hMin : ∀ z ∈ M, z ∈ HstarV := by
            intro z hz
            by_cases hza : z = a.1.1
            · exact hza ▸ a.1.2
            · by_cases hzb : z = b.1.1
              · exact hzb ▸ b.1.2
              · obtain ⟨M1, M2, hMeq, _, _, hdisj⟩ := isSimplePath_split hM hz
                have hM1ne : M1 ≠ [] := by
                  intro hnil; rw [hnil, List.nil_append] at hMeq
                  have := hM.2.1; rw [hMeq] at this; exact hza (Option.some.inj this)
                have hM2ne : M2 ≠ [] := by
                  intro hnil; rw [hnil] at hMeq
                  have := hM.2.2.1; rw [hMeq, List.getLast?_concat] at this; exact hzb (Option.some.inj this)
                have hch1 := List.isChain_append.mp (hMeq ▸ hM.2.2.2)
                have hch2 := List.isChain_cons.mp hch1.2.1
                have hp1_ne : M1.getLast? ≠ none := by cases M1; exact absurd rfl hM1ne; simp
                have hp2_ne : M2.head? ≠ none := by cases M2; exact absurd rfl hM2ne; simp
                obtain ⟨p1, hp1⟩ := Option.ne_none_iff_exists'.mp hp1_ne
                obtain ⟨p2, hp2⟩ := Option.ne_none_iff_exists'.mp hp2_ne
                have hpne : p1 ≠ p2 := fun h => (hdisj p1 (List.mem_of_getLast? hp1)).2 (h ▸ List.mem_of_head? hp2)
                have hdeg2 : 2 ≤ H.degree z := by
                  rw [← card_neighborFinset_eq_degree]
                  have hsub : ({p1, p2} : Finset V) ⊆ H.neighborFinset z := by
                    intro q hq; rcases mem_insert.mp hq with hq1 | hq'
                    · rw [hq1]; exact (mem_neighborFinset H z p1).mpr (hch1.2.2 p1 hp1 z (by simp)).symm
                    · rw [mem_singleton.mp hq']; exact (mem_neighborFinset H z p2).mpr (hch2.1 p2 hp2)
                  have := card_le_card hsub; rw [card_pair hpne] at this; exact this
                exact mem_sdiff.mpr ⟨mem_univ _, fun hzL => by
                  have := (mem_filter.mp hzL).2; omega⟩
          exact reachable_induce2_of_isSimplePath hM fun z hz =>
            ⟨hMin z hz, fun h => hcM (congrArg Subtype.val h ▸ hz)⟩
        obtain ⟨c1, S1, hS1sub, heb1⟩ := exists_endBlock_subset hc_cutH hSval_comp
        obtain ⟨w, hwEq⟩ := card_eq_one.mp (hall2 S1 c1 heb1)
        have hwS1 : w ∈ S1 := by rw [hwEq]; exact mem_singleton_self w
        have hNw : H.neighborFinset w = {c1} := by
          ext z; simp only [mem_neighborFinset, mem_singleton]
          constructor
          · intro hwz; by_contra hzc
            have hzS : z ∈ S1 := heb1.2.1.2.2.1 w hwS1 z hzc hwz
            rw [hwEq, mem_singleton] at hzS; exact H.loopless.irrefl w (hzS ▸ hwz)
          · rintro rfl
            obtain ⟨w', hw'S, hw'c⟩ := exists_adj_cut_of_compWithout hconn heb1.2.1
            rw [hwEq, mem_singleton] at hw'S; exact hw'S ▸ hw'c
        have hwL : w ∈ L := mem_filter.mpr ⟨mem_univ _, by
          rw [← card_neighborFinset_eq_degree, hNw, card_singleton]⟩
        obtain ⟨w', _, hw'eq⟩ := mem_map.mp (hS1sub hwS1)
        have hw'val : w'.1 = w := hw'eq
        exfalso
        exact (mem_sdiff.mp (hw'val ▸ w'.2)).2 hwL
    ·
      obtain ⟨w, hwL⟩ := hL_ne
      have hdw : 1 ≤ (H.neighborFinset w).card := by
        rw [card_neighborFinset_eq_degree, (mem_filter.mp hwL).2]
      obtain ⟨v, hvN⟩ := card_pos.mp hdw
      have hvw : H.Adj v w := ((mem_neighborFinset H w v).mp hvN).symm
      have hvH : v ∈ HstarV := mem_sdiff.mpr ⟨mem_univ _, leaf_nb_not_leaf w hwL v hvw.symm⟩
      exact ⟨⟨v, hvH⟩, fun hcut => hsepStar ⟨hHstar_conn, ⟨v, hvH⟩, hcut⟩, w, hwL, hvw⟩
  obtain ⟨v, hv_notCut, w0, hw0L, hvw0⟩ := hv_ex
  let Lv : Finset V := univ.filter fun w => H.Adj v.1 w ∧ H.degree w = 1
  let C : Finset V := univ \ insert v.1 Lv
  have hLv_ne : Lv.Nonempty :=
    ⟨w0, mem_filter.mpr ⟨mem_univ _, hvw0, (mem_filter.mp hw0L).2⟩⟩
  have hLv_nb : ∀ w ∈ Lv, H.neighborFinset w = {v.1} := by
    intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hvw, hdw⟩
    have hcard1 : (H.neighborFinset w).card = 1 := by
      rw [card_neighborFinset_eq_degree]; exact hdw
    obtain ⟨a, ha⟩ := card_eq_one.mp hcard1
    have hv_in : v.1 ∈ H.neighborFinset w := (mem_neighborFinset H w v.1).mpr hvw.symm
    rw [ha, mem_singleton] at hv_in
    rw [ha, hv_in]
  have hHstar_sub_C : ∀ z : V, z ∈ HstarV → z ≠ v.1 → z ∈ C := by
    intro z hzH hzv
    refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
    rcases mem_insert.mp hmem with rfl | hzLv
    · exact hzv rfl
    · exact (mem_sdiff.mp hzH).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hzLv).2.2⟩)
  have hC_reach_Hstar : ∀ z ∈ C, ∃ z' ∈ HstarV, z' ≠ v.1 ∧ (z = z' ∨ H.Adj z z') := by
    intro z hzC
    have hzv : z ≠ v.1 := fun h => (mem_sdiff.mp hzC).2 (by simp [h])
    by_cases hzL : z ∈ L
    · have hdz : 1 ≤ (H.neighborFinset z).card := by
        rw [card_neighborFinset_eq_degree, (mem_filter.mp hzL).2]
      obtain ⟨z', hz'N⟩ := card_pos.mp hdz
      have hzz' : H.Adj z z' := (mem_neighborFinset H z z').mp hz'N
      have hz'H : z' ∈ HstarV := mem_sdiff.mpr ⟨mem_univ _, leaf_nb_not_leaf z hzL z' hzz'⟩
      have hz'v : z' ≠ v.1 := fun h => (mem_sdiff.mp hzC).2
        (miM (mem_filter.mpr ⟨mem_univ _, h ▸ hzz'.symm, (mem_filter.mp hzL).2⟩))
      exact ⟨z', hz'H, hz'v, Or.inr hzz'⟩
    · exact ⟨z, mem_sdiff.mpr ⟨mem_univ _, hzL⟩, hzv, Or.inl rfl⟩
  have hb0_ex : ∃ b0 ∈ HstarV, b0 ≠ v.1 := by
    have hpos : 0 < (HstarV.erase v.1).card := by rw [card_erase_of_mem v.2]; omega
    obtain ⟨b0, hb0⟩ := card_pos.mp hpos
    exact ⟨b0, (mem_erase.mp hb0).2, (mem_erase.mp hb0).1⟩
  obtain ⟨b0, hb0H, hb0v⟩ := hb0_ex
  have hb0C : b0 ∈ C := hHstar_sub_C b0 hb0H hb0v
  have hC_conn : (H.induce (C : Set V)).Connected := by
    have hHv_conn : ((H.induce (HstarV : Set V)).induce {w | w ≠ v}).Connected := not_not.mp hv_notCut
    have reach_b0 : ∀ a : {z : V // z ∈ (C : Set V)},
        (H.induce (C : Set V)).Reachable a ⟨b0, hb0C⟩ := by
      intro a
      obtain ⟨z', hz'H, hz'v, hz'rel⟩ := hC_reach_Hstar a.1 a.2
      have hz'C : z' ∈ C := hHstar_sub_C z' hz'H hz'v
      obtain ⟨p⟩ := hHv_conn ⟨⟨z', hz'H⟩, fun h => hz'v (congrArg Subtype.val h)⟩
        ⟨⟨b0, hb0H⟩, fun h => hb0v (congrArg Subtype.val h)⟩
      let f : {x : {w : V // w ∈ (HstarV : Set V)} // x ≠ v} → {w : V // w ∈ (C : Set V)} :=
        fun x => ⟨x.1.1, hHstar_sub_C x.1.1 x.1.2 (fun h => x.2 (se h))⟩
      have hr : (H.induce (C : Set V)).Reachable ⟨z', hz'C⟩ ⟨b0, hb0C⟩ := ⟨p.map ⟨f, fun h => h⟩⟩
      rcases hz'rel with rfl | hadj
      · exact hr
      · exact (SimpleGraph.Adj.reachable (show (H.induce (C : Set V)).Adj a ⟨z', hz'C⟩ from hadj)).trans hr
    exact mk_connected ⟨⟨b0, hb0C⟩⟩ fun a b => (reach_b0 a).trans (reach_b0 b).symm
  have hC_card2 : 2 ≤ C.card := by
    by_cases h3 : 3 ≤ HstarV.card
    · have hsub : HstarV.erase v.1 ⊆ C := fun z hz =>
        hHstar_sub_C z (mem_erase.mp hz).2 (mem_erase.mp hz).1
      have hle := card_le_card hsub
      rw [card_erase_of_mem v.2] at hle; omega
    · have hb0_deg2 : 2 ≤ (H.neighborFinset b0).card := by
        rw [card_neighborFinset_eq_degree]
        have hnotL : b0 ∉ L := (mem_sdiff.mp hb0H).2
        have hpos : 1 ≤ H.degree b0 := by
          obtain ⟨p⟩ := hconn b0 v.1
          cases p with
          | nil => exact absurd rfl hb0v
          | cons hxy _ =>
            rw [← card_neighborFinset_eq_degree]
            exact card_pos.mpr ⟨_, (mem_neighborFinset H b0 _).mpr hxy⟩
        have hne1 : H.degree b0 ≠ 1 := fun h => hnotL (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
      have hpos : 0 < ((H.neighborFinset b0).erase v.1).card := by
        by_cases hvN : v.1 ∈ H.neighborFinset b0
        · rw [card_erase_of_mem hvN]; omega
        · rw [erase_eq_of_notMem hvN]; omega
      obtain ⟨b1, hb1⟩ := card_pos.mp hpos
      rcases mem_erase.mp hb1 with ⟨hb1v, hb1N⟩
      have hb0b1 : H.Adj b0 b1 := (mem_neighborFinset H b0 b1).mp hb1N
      have hb1C : b1 ∈ C := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
        rcases mem_insert.mp hmem with rfl | hb1Lv
        · exact hb1v rfl
        · have hnb := hLv_nb b1 hb1Lv
          have hb0_in : b0 ∈ H.neighborFinset b1 := (mem_neighborFinset H b1 b0).mpr hb0b1.symm
          rw [hnb, mem_singleton] at hb0_in
          exact hb0v hb0_in
      have hsub : ({b0, b1} : Finset V) ⊆ C := by
        intro q hq; rcases mem_insert.mp hq with rfl | hq'
        · exact hb0C
        · rw [mem_singleton.mp hq']; exact hb1C
      have := card_le_card hsub; rw [card_pair hb0b1.ne] at this; exact this
  have hv_cutH : IsCutVertex H v.1 := by
    intro hconnV
    have hw0v : w0 ≠ v.1 := hvw0.ne.symm
    obtain ⟨p⟩ := hconnV ⟨w0, hw0v⟩ ⟨b0, hb0v⟩
    have hstay : ∀ {a b : {z : V // z ≠ v.1}} (q : (H.induce {z | z ≠ v.1}).Walk a b),
        a.1 = w0 → b.1 = w0 := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y _ hxy _ ih =>
        intro hx
        have hy_in : y.1 ∈ H.neighborFinset w0 := (mem_neighborFinset H w0 y.1).mpr (hx ▸ hxy)
        have hw0Lv : w0 ∈ Lv := mem_filter.mpr ⟨mem_univ _, hvw0, (mem_filter.mp hw0L).2⟩
        rw [hLv_nb w0 hw0Lv, mem_singleton] at hy_in
        exact absurd hy_in y.2
    have hb0w0 : b0 = w0 := hstay p rfl
    exact (mem_sdiff.mp hb0C).2 (miM (hb0w0 ▸
      mem_filter.mpr ⟨mem_univ _, hvw0, (mem_filter.mp hw0L).2⟩))
  refine ⟨v.1, hv_cutH, hLv_ne, hLv_nb, hC_card2, hC_conn, ?_⟩
  intro S c heb hvS
  let U : Finset V := insert v.1 C
  have hcv : c.1 ≠ v.1 := by
    intro hcv
    apply heb.1
    have hne_c : Nonempty {w : {z : V // z ∈ (U : Set V)} // w ≠ c} :=
      ⟨⟨⟨b0, miM hb0C⟩, fun h => hb0v ((congrArg Subtype.val h).trans hcv)⟩⟩
    refine mk_connected hne_c fun a b => ?_
    have haC : a.1.1 ∈ C := (mem_insert.mp a.1.2).resolve_left (fun h => a.2 (se (h.trans hcv.symm)))
    have hbC : b.1.1 ∈ C := (mem_insert.mp b.1.2).resolve_left (fun h => b.2 (se (h.trans hcv.symm)))
    obtain ⟨p⟩ := hC_conn ⟨a.1.1, haC⟩ ⟨b.1.1, hbC⟩
    let f : {z : V // z ∈ (C : Set V)} → {w : {z : V // z ∈ (U : Set V)} // w ≠ c} :=
      fun z => ⟨⟨z.1, miM z.2⟩, fun h => (mem_sdiff.mp z.2).2 (by
        have hz : z.1 = v.1 := (congrArg Subtype.val h).trans hcv
        simp [hz])⟩
    exact ⟨(p.map ⟨f, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
  let Sval : Finset V := S.map vEmb
  have hv_not_Sval : v.1 ∉ Sval := fun h => by
    obtain ⟨a, haS, haEq⟩ := mem_map.mp h
    have haVal : a = ⟨v.1, miS ..⟩ := se haEq
    exact hvS (haVal ▸ haS)
  have hSval_comp : IsCompWithout H c.1 Sval := by
    refine ⟨⟨heb.2.1.1.choose.1, mem_map.mpr ⟨_, heb.2.1.1.choose_spec, rfl⟩⟩,
      fun hc => by
        obtain ⟨a, haS, haEq⟩ := mem_map.mp hc
        have haVal : a.1 = c.1 := haEq
        exact heb.2.1.2.1 (se haVal ▸ haS),
      ?_, ?_⟩
    · intro a ha b hbc hab
      obtain ⟨a', ha'S, rfl⟩ := mem_map.mp ha
      have hb_not_Lv : b ∉ Lv := fun hbLv => by
        have ha_in : a'.1 ∈ H.neighborFinset b := (mem_neighborFinset H b a'.1).mpr hab.symm
        rw [hLv_nb b hbLv, mem_singleton] at ha_in
        exact hv_not_Sval (ha_in ▸ mem_map.mpr ⟨a', ha'S, rfl⟩)
      have hbU : b ∈ U := by
        by_cases hbv : b = v.1
        · exact hbv ▸ miS ..
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hbv, hb_not_Lv]⟩)
      have hbS : ⟨b, hbU⟩ ∈ S := heb.2.1.2.2.1 a' ha'S ⟨b, hbU⟩ (fun h => hbc (congrArg Subtype.val h)) hab
      exact mem_map.mpr ⟨⟨b, hbU⟩, hbS, rfl⟩
    · refine mk_connected ⟨⟨heb.2.1.1.choose.1, mem_map.mpr ⟨_, heb.2.1.1.choose_spec, rfl⟩⟩⟩ fun a b => ?_
      obtain ⟨a', ha'S, ha'eq⟩ := mem_map.mp a.2
      obtain ⟨b', hb'S, hb'eq⟩ := mem_map.mp b.2
      obtain ⟨p⟩ := heb.2.1.2.2.2 ⟨a', ha'S⟩ ⟨b', hb'S⟩
      let f : {x : {z // z ∈ (U : Set V)} // x ∈ (S : Set _)} → {z : V // z ∈ (Sval : Set V)} :=
        fun x => ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      exact ⟨(p.map ⟨f, fun h => h⟩).copy (se ha'eq) (se hb'eq)⟩
  have hc_cutH : IsCutVertex H c.1 := by
    intro hHcc
    obtain ⟨a, haS⟩ := heb.2.1.1
    have hac : a.1 ≠ c.1 := fun h => heb.2.1.2.1 (se h ▸ haS)
    obtain ⟨p⟩ := hHcc ⟨a.1, hac⟩ ⟨v.1, hcv.symm⟩
    have hstay : ∀ {x y : {z : V // z ≠ c.1}} (q : (H.induce {z | z ≠ c.1}).Walk x y),
        x.1 ∈ Sval → y.1 ∈ Sval := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x y _ hxy _ ih => intro hx; exact ih (hSval_comp.2.2.1 x.1 hx y.1 y.2 hxy)
    exact hv_not_Sval (hstay p (mem_map.mpr ⟨a, haS, rfl⟩))
  refine ⟨hc_cutH, hSval_comp, ?_⟩
  intro d hdS u huS hud hcd
  obtain ⟨d', hd'S, rfl⟩ := mem_map.mp hdS
  obtain ⟨u', hu'S, rfl⟩ := mem_map.mp huS
  have hu'd' : u' ≠ d' := fun h => hud (congrArg Subtype.val h)
  have hcd' : c ≠ d' := fun h => hcd (congrArg Subtype.val h)
  obtain ⟨p⟩ := heb.2.2 d' hd'S u' hu'S hu'd' hcd'
  let f : {w : {z // z ∈ (U : Set V)} // w ≠ d'} → {z : V // z ≠ d'.1} :=
    fun w => ⟨w.1.1, fun h => w.2 (se h)⟩
  exact ⟨p.map ⟨f, fun h => h⟩⟩
noncomputable def outComp (H : SimpleGraph V) (y z : V) : Finset V := by
  classical
  exact univ.filter fun w => w ≠ z ∧ w ∉ compWithout H z y
noncomputable def cutVertsOfBlock (H : SimpleGraph V) (y : V) : Finset V := by
  classical
  exact univ.filter fun z =>
    IsCutVertex H z ∧ ∀ z' : V, IsCutVertex H z' → z ∉ outComp H y z'
noncomputable def blockOf (H : SimpleGraph V) (y : V) : Finset V := by
  classical
  exact univ \ (cutVertsOfBlock H y).biUnion (outComp H y)
lemma outComp_nonempty {H : SimpleGraph V} {y z : V}
    (hy : ¬ IsCutVertex H y) (hz : IsCutVertex H z) : (outComp H y z).Nonempty := by
  classical
  have hyz : y ≠ z := fun h => hy (h ▸ hz)
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  apply hz
  have reach_y : ∀ a : {w : V // w ≠ z}, (H.induce {w | w ≠ z}).Reachable ⟨y, hyz⟩ a := by
    intro a
    by_contra hnr
    have ha : a.1 ∈ outComp H y z := mem_filter.mpr ⟨mem_univ _, a.2, fun h =>
      hnr ((mem_compWithout_iff hyz).mp h).2⟩
    rw [hemp] at ha
    exact Finset.notMem_empty _ ha
  exact mk_connected ⟨⟨y, hyz⟩⟩ fun a b => (reach_y a).symm.trans (reach_y b)
lemma outComp_closed {H : SimpleGraph V} {y z : V} (hyz : y ≠ z)
    {a b : V} (ha : a ∈ outComp H y z) (hbz : b ≠ z) (hab : H.Adj a b) :
    b ∈ outComp H y z := by
  classical
  refine mem_filter.mpr ⟨mem_univ _, hbz, fun hb => ?_⟩
  have haz : a ≠ z := (mem_filter.mp ha).2.1
  have ha_not : a ∉ compWithout H z y := (mem_filter.mp ha).2.2
  have hcomp := isCompWithout_compWithout (H := H) hyz
  exact ha_not (hcomp.2.2.1 b hb a haz hab.symm)
lemma outComp_subset_of_mem {H : SimpleGraph V} (hconn : H.Connected)
    {y z z' : V} (hy : ¬ IsCutVertex H y) (hz : IsCutVertex H z) (hz' : IsCutVertex H z')
    (hmem : z ∈ outComp H y z') :
    insert z (outComp H y z) ⊆ outComp H y z' := by
  classical
  have hyz : y ≠ z := fun h => hy (h ▸ hz)
  have hyz' : y ≠ z' := fun h => hy (h ▸ hz')
  intro w hw
  rcases mem_insert.mp hw with rfl | hw_out
  · exact hmem
  · have hwz : w ≠ z := (mem_filter.mp hw_out).2.1
    have hw_not : w ∉ compWithout H z y := (mem_filter.mp hw_out).2.2
    have hzz' : z ≠ z' := (mem_filter.mp hmem).2.1
    have hwz' : w ≠ z' := by
      intro heq; subst heq
      obtain ⟨p⟩ := hconn y w
      obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
      by_cases hzL : z ∈ L
      · obtain ⟨L1, L2, hEq, hL1, _, hdisj⟩ := isSimplePath_split hL hzL
        have hw_not1 : w ∉ L1 ++ [z] := by
          intro hw1
          rcases List.mem_append.mp hw1 with h1 | h2
          · have hw_in2 : w ∈ L2 := by
              have hlast := hL.2.2.1
              rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
              have hL2ne : L2 ≠ [] := by
                intro hnil; rw [hnil] at hlast; exact hwz (Option.some.inj (by simpa using hlast)).symm
              rw [List.getLast?_cons_of_ne_nil hL2ne] at hlast
              exact List.mem_of_getLast? hlast
            exact (hdisj w h1).2 hw_in2
          · exact hwz (List.mem_singleton.mp h2)
        have hr : (H.induce {t : V | t ≠ w}).Reachable ⟨y, hyz'⟩ ⟨z, hzz'⟩ :=
          reachable_induce_of_isSimplePath hL1 (fun t ht htw => hw_not1 (htw ▸ ht))
        exact (mem_filter.mp hmem).2.2 ((mem_compWithout_iff hyz').mpr ⟨hzz', hr⟩)
      · have hr : (H.induce {t : V | t ≠ z}).Reachable ⟨y, hyz⟩ ⟨w, hwz⟩ :=
          reachable_induce_of_isSimplePath hL (fun t ht htz => hzL (htz ▸ ht))
        exact hw_not ((mem_compWithout_iff hyz).mpr ⟨hwz, hr⟩)
    refine mem_filter.mpr ⟨mem_univ _, hwz', fun hw_in => ?_⟩
    obtain ⟨_, ⟨p⟩⟩ := (mem_compWithout_iff hyz').mp hw_in
    obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
    let L := Lp.map Subtype.val
    have hL : IsSimplePath H y w L := hLp.map Subtype.val svi (fun _ _ h => h)
    have hz'L : z' ∉ L := fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv
    by_cases hzL : z ∈ L
    · obtain ⟨L1, _, hEq, hL1, _, _⟩ := isSimplePath_split hL hzL
      have hz'1 : z' ∉ L1 ++ [z] := fun h => hz'L (by
        rw [hEq]; rcases List.mem_append.mp h with h1 | h2
        · exact List.mem_append_left _ h1
        · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_cons_self ..))
      have hr : (H.induce {t : V | t ≠ z'}).Reachable ⟨y, hyz'⟩ ⟨z, hzz'⟩ :=
        reachable_induce_of_isSimplePath hL1 (fun t ht htz' => hz'1 (htz' ▸ ht))
      exact (mem_filter.mp hmem).2.2 ((mem_compWithout_iff hyz').mpr ⟨hzz', hr⟩)
    · have hr : (H.induce {t : V | t ≠ z}).Reachable ⟨y, hyz⟩ ⟨w, hwz⟩ :=
        reachable_induce_of_isSimplePath hL (fun t ht htz => hzL (htz ▸ ht))
      exact hw_not ((mem_compWithout_iff hyz).mpr ⟨hwz, hr⟩)
lemma exists_cutVertOfBlock_covering {H : SimpleGraph V} (hconn : H.Connected)
    {y z0 : V} (hy : ¬ IsCutVertex H y) (hz0 : IsCutVertex H z0) :
    ∃ z ∈ cutVertsOfBlock H y, z0 = z ∨ z0 ∈ outComp H y z := by
  classical
  let C : Finset V := univ.filter fun z =>
    IsCutVertex H z ∧ (z0 = z ∨ z0 ∈ outComp H y z)
  have hCne : C.Nonempty := ⟨z0, mem_filter.mpr ⟨mem_univ _, hz0, Or.inl rfl⟩⟩
  obtain ⟨z, hzC, hzMax⟩ := Finset.exists_max_image C (fun z => (outComp H y z).card) hCne
  rcases (mem_filter.mp hzC).2 with ⟨hzCut, hz0Rel⟩
  refine ⟨z, mem_filter.mpr ⟨mem_univ _, hzCut, fun z' hz'Cut hzz' => ?_⟩, hz0Rel⟩
  have hsub := outComp_subset_of_mem hconn hy hzCut hz'Cut hzz'
  have hlt : (outComp H y z).card < (outComp H y z').card := by
    have hz_not : z ∉ outComp H y z := fun h => (mem_filter.mp h).2.1 rfl
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hz_not] at hle; omega
  have hz'C : z' ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, hz'Cut, Or.inr ?_⟩
    rcases hz0Rel with rfl | hz0in
    · exact hzz'
    · exact hsub (miM hz0in)
  have hle := hzMax z' hz'C
  omega
lemma cutVertsOfBlock_nonempty {H : SimpleGraph V} (hsep : IsSeparable H)
    {y : V} (hy : ¬ IsCutVertex H y) : (cutVertsOfBlock H y).Nonempty := by
  obtain ⟨z0, hz0⟩ := hsep.2
  obtain ⟨z, hzY, _⟩ := exists_cutVertOfBlock_covering hsep.1 hy hz0
  exact ⟨z, hzY⟩
lemma outComp_disjoint {H : SimpleGraph V} (hconn : H.Connected)
    {y z1 z2 : V} (hy : ¬ IsCutVertex H y)
    (hz1 : z1 ∈ cutVertsOfBlock H y) (hz2 : z2 ∈ cutVertsOfBlock H y) (hne : z1 ≠ z2) :
    Disjoint (outComp H y z1) (outComp H y z2) := by
  classical
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have hz1Cut := (mem_filter.mp hz1).2.1
  have hz2Cut := (mem_filter.mp hz2).2.1
  have hz1Not := (mem_filter.mp hz1).2.2 z2 hz2Cut
  have hz2Not := (mem_filter.mp hz2).2.2 z1 hz1Cut
  have hyz1 : y ≠ z1 := fun h => hy (h ▸ hz1Cut)
  have hyz2 : y ≠ z2 := fun h => hy (h ▸ hz2Cut)
  obtain ⟨p⟩ := hconn y w
  obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
  have hz1L : z1 ∈ L := by
    by_contra hnot
    have hr : (H.induce {t : V | t ≠ z1}).Reachable ⟨y, hyz1⟩ ⟨w, (mem_filter.mp hw1).2.1⟩ :=
      reachable_induce_of_isSimplePath hL (fun t ht htz1 => hnot (htz1 ▸ ht))
    exact (mem_filter.mp hw1).2.2 ((mem_compWithout_iff hyz1).mpr ⟨(mem_filter.mp hw1).2.1, hr⟩)
  have hz2L : z2 ∈ L := by
    by_contra hnot
    have hr : (H.induce {t : V | t ≠ z2}).Reachable ⟨y, hyz2⟩ ⟨w, (mem_filter.mp hw2).2.1⟩ :=
      reachable_induce_of_isSimplePath hL (fun t ht htz2 => hnot (htz2 ▸ ht))
    exact (mem_filter.mp hw2).2.2 ((mem_compWithout_iff hyz2).mpr ⟨(mem_filter.mp hw2).2.1, hr⟩)
  obtain ⟨L1, L2, hEq, _, hL2, _⟩ := isSimplePath_split hL hz1L
  by_cases hz2_in2 : z2 ∈ L2
  · have hz2_comp : z2 ∈ compWithout H z1 y := by
      by_contra hnot
      exact hz2Not (mem_filter.mpr ⟨mem_univ _, hne.symm, hnot⟩)
    obtain ⟨_, hr_yz2⟩ := (mem_compWithout_iff hyz1).mp hz2_comp
    obtain ⟨M1, M2, hEq2, _, hM2, _⟩ := isSimplePath_split hL2 (List.mem_cons_of_mem z1 hz2_in2)
    have hz1_not_M2 : z1 ∉ z2 :: M2 := by
      intro hmem
      have hnd := List.nodup_append.mp (hEq2 ▸ hL2.1)
      have hz1_in_M1 : z1 ∈ M1 := by
        cases M1 with
        | nil =>
          have := hL2.2.1; rw [hEq2] at this
          exact absurd (Option.some.inj (by simpa using this)) hne.symm
        | cons a t =>
          have := hL2.2.1; rw [hEq2] at this
          have : a = z1 := Option.some.inj (by simpa using this)
          exact this ▸ List.mem_cons_self ..
      exact hnd.2.2 z1 hz1_in_M1 z1 hmem rfl
    have hr2 : (H.induce {t : V | t ≠ z1}).Reachable ⟨z2, hne.symm⟩ ⟨w, (mem_filter.mp hw1).2.1⟩ :=
      reachable_induce_of_isSimplePath hM2 (fun t ht htz1 => hz1_not_M2 (htz1 ▸ ht))
    exact (mem_filter.mp hw1).2.2 ((mem_compWithout_iff hyz1).mpr ⟨(mem_filter.mp hw1).2.1, hr_yz2.trans hr2⟩)
  · have hz2_in1 : z2 ∈ L1 := by
      rw [hEq] at hz2L
      rcases List.mem_append.mp hz2L with h1 | h2
      · exact h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact absurd rfl hne
        · exact absurd h3 hz2_in2
    have hz1_comp : z1 ∈ compWithout H z2 y := by
      by_contra hnot
      exact hz1Not (mem_filter.mpr ⟨mem_univ _, hne, hnot⟩)
    obtain ⟨_, hr_yz1⟩ := (mem_compWithout_iff hyz2).mp hz1_comp
    have hz2_not_L2 : z2 ∉ z1 :: L2 := by
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | h3
      · exact hne rfl
      · exact hz2_in2 h3
    have hr2 : (H.induce {t : V | t ≠ z2}).Reachable ⟨z1, hne⟩ ⟨w, (mem_filter.mp hw2).2.1⟩ :=
      reachable_induce_of_isSimplePath hL2 (fun t ht htz2 => hz2_not_L2 (htz2 ▸ ht))
    exact (mem_filter.mp hw2).2.2 ((mem_compWithout_iff hyz2).mpr ⟨(mem_filter.mp hw2).2.1, hr_yz1.trans hr2⟩)
lemma mem_blockOf_self {H : SimpleGraph V} {y : V} (_hy : ¬ IsCutVertex H y) :
    y ∈ blockOf H y := by
  classical
  refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
  obtain ⟨z, hzY, hyz⟩ := mem_biUnion.mp h
  have hne : y ≠ z := (mem_filter.mp hyz).2.1
  exact (mem_filter.mp hyz).2.2 (self_mem_compWithout hne)
lemma cutVertsOfBlock_subset_blockOf {H : SimpleGraph V} {y : V} :
    cutVertsOfBlock H y ⊆ blockOf H y := by
  classical
  intro z hzY
  refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
  obtain ⟨z', hz'Y, hzz'⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hzY).2.2 z' (mem_filter.mp hz'Y).2.1 hzz'
lemma adj_outComp_blockOf {H : SimpleGraph V} {y z w v : V}
    (hy : ¬ IsCutVertex H y) (hz : z ∈ cutVertsOfBlock H y)
    (hw : w ∈ outComp H y z) (hv : v ∈ blockOf H y) (hwv : H.Adj w v) : v = z := by
  classical
  by_contra hvz
  have hyz : y ≠ z := fun h => hy (h ▸ (mem_filter.mp hz).2.1)
  have hv_out : v ∈ outComp H y z := outComp_closed hyz hw hvz hwv
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨z, hz, hv_out⟩)
lemma card_blockOf_add_sum_outComp {H : SimpleGraph V} (hconn : H.Connected)
    {y : V} (hy : ¬ IsCutVertex H y) :
    (blockOf H y).card + ∑ z ∈ cutVertsOfBlock H y, (outComp H y z).card = Fintype.card V := by
  classical
  have hdisj : Set.PairwiseDisjoint (cutVertsOfBlock H y : Set V) (outComp H y) := fun z1 hz1 z2 hz2 hne =>
    outComp_disjoint hconn hy hz1 hz2 hne
  rw [← card_biUnion hdisj]
  have hsub : (cutVertsOfBlock H y).biUnion (outComp H y) ⊆ univ := subset_univ _
  rw [blockOf, card_sdiff_of_subset hsub, card_univ]
  have hle := card_le_card hsub
  rw [card_univ] at hle
  omega
lemma isSimplePath_stays_in_blockOf {H : SimpleGraph V} {y a b : V} {L : List V}
    (hy : ¬ IsCutVertex H y) (ha : a ∈ blockOf H y) (hb : b ∈ blockOf H y)
    (hL : IsSimplePath H a b L) : ∀ w ∈ L, w ∈ blockOf H y := by
  classical
  intro w hwL
  by_contra hwB
  have hwU : w ∈ (cutVertsOfBlock H y).biUnion (outComp H y) := by
    by_contra hnot; exact hwB (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
  obtain ⟨z, hzY, hwz⟩ := mem_biUnion.mp hwU
  have hyz : y ≠ z := fun h => hy (h ▸ (mem_filter.mp hzY).2.1)
  obtain ⟨L1, L2, hEq, hL1, hL2, hdisj⟩ := isSimplePath_split hL hwL
  have hit_z : ∀ {p : V} {M : List V}, IsSimplePath H w p M → p ∈ blockOf H y → z ∈ M := by
    intro p M hM hpB
    have hstay : ∀ {M' : List V} {u : V}, IsSimplePath H u p M' → u ∈ outComp H y z → z ∉ M' → p ∈ outComp H y z := by
      intro M'
      induction M' with
      | nil => intro _ hM' _ _; exact absurd rfl hM'.ne_nil
      | cons m0 mt ih =>
        intro u hM' hu hzM'
        have hm0 : m0 = u := Option.some.inj hM'.2.1
        cases mt with
        | nil =>
          have hm1 : m0 = p := Option.some.inj hM'.2.2.1
          exact (hm0.symm.trans hm1) ▸ hu
        | cons m1 mt' =>
          have hch := List.isChain_cons_cons.mp hM'.2.2.2
          have hnd := List.nodup_cons.mp hM'.1
          have hm1z : m1 ≠ z := fun h => hzM' (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self ..))
          have hm1_out : m1 ∈ outComp H y z := outComp_closed hyz hu hm1z (hm0 ▸ hch.1)
          exact ih ⟨hnd.2, rfl, by simpa using hM'.2.2.1, hch.2⟩ hm1_out (fun h => hzM' (List.mem_cons_of_mem _ h))
    by_contra hnot
    exact (mem_sdiff.mp hpB).2 (mem_biUnion.mpr ⟨z, hzY, hstay hM hwz hnot⟩)
  have hz_in1 : z ∈ L1 ++ [w] := List.mem_reverse.mp (hit_z hL1.reverse ha)
  have hz_in2 : z ∈ w :: L2 := hit_z hL2 hb
  have hw_ne_z : w ≠ z := (mem_filter.mp hwz).2.1
  have hzL1 : z ∈ L1 := by
    rcases List.mem_append.mp hz_in1 with h1 | h2
    · exact h1
    · exact absurd (List.mem_singleton.mp h2).symm hw_ne_z
  have hzL2 : z ∈ L2 := by
    rcases List.mem_cons.mp hz_in2 with h1 | h2
    · exact absurd h1.symm hw_ne_z
    · exact h2
  exact (hdisj z hzL1).2 hzL2
lemma blockOf_connected_and_nonsep {H : SimpleGraph V} (hconn : H.Connected)
    {y : V} (hy : ¬ IsCutVertex H y) (hcard2 : 2 ≤ (blockOf H y).card) :
    (H.induce (blockOf H y : Set V)).Connected ∧
    ∀ u : {w : V // w ∈ (blockOf H y : Set V)},
      ((H.induce (blockOf H y : Set V)).induce {w | w ≠ u}).Connected := by
  classical
  have hB_conn : (H.induce (blockOf H y : Set V)).Connected := by
    refine mk_connected ⟨⟨y, mem_blockOf_self hy⟩⟩ fun a b => ?_
    obtain ⟨p⟩ := hconn a.1 b.1
    obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
    exact reachable_induce_of_isSimplePath hL (isSimplePath_stays_in_blockOf hy a.2 b.2 hL)
  refine ⟨hB_conn, fun u => ?_⟩
  have hne_u : Nonempty {w : {z : V // z ∈ (blockOf H y : Set V)} // w ≠ u} :=
    nonempty_subtype_ne_of_two_le (by rw [card_coe_finset]; exact hcard2) u
  refine mk_connected hne_u fun a b => ?_
  have liftPath : ∀ {L : List V}, IsSimplePath H a.1.1 b.1.1 L → u.1 ∉ L →
      ((H.induce (blockOf H y : Set V)).induce {w | w ≠ u}).Reachable a b := fun hL huL =>
    reachable_induce2_of_isSimplePath hL fun t ht =>
      ⟨isSimplePath_stays_in_blockOf hy a.1.2 b.1.2 hL t ht,
       fun h => huL (congrArg Subtype.val h ▸ ht)⟩
  by_cases hcut : IsCutVertex H u.1
  · have huY : u.1 ∈ cutVertsOfBlock H y := by
      obtain ⟨z, hzY, hrel⟩ := exists_cutVertOfBlock_covering hconn hy hcut
      rcases hrel with rfl | hu_out
      · exact hzY
      · exact absurd (mem_biUnion.mpr ⟨z, hzY, hu_out⟩) (mem_sdiff.mp u.2).2
    have hyu : y ≠ u.1 := fun h => hy (h ▸ hcut)
    have ha_comp : a.1.1 ∈ compWithout H u.1 y := by
      by_contra hnot
      exact (mem_sdiff.mp a.1.2).2 (mem_biUnion.mpr
        ⟨u.1, huY, mem_filter.mpr ⟨mem_univ _, fun h => a.2 (se h), hnot⟩⟩)
    have hb_comp : b.1.1 ∈ compWithout H u.1 y := by
      by_contra hnot
      exact (mem_sdiff.mp b.1.2).2 (mem_biUnion.mpr
        ⟨u.1, huY, mem_filter.mpr ⟨mem_univ _, fun h => b.2 (se h), hnot⟩⟩)
    obtain ⟨hau, hra⟩ := (mem_compWithout_iff hyu).mp ha_comp
    obtain ⟨hbu, hrb⟩ := (mem_compWithout_iff hyu).mp hb_comp
    obtain ⟨p⟩ := hra.symm.trans hrb
    obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
    have hLpV : IsSimplePath H a.1.1 b.1.1 (Lp.map Subtype.val) :=
      hLp.map Subtype.val svi (fun _ _ h => h)
    exact liftPath hLpV (fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv)
  · have hHu : (H.induce {w | w ≠ u.1}).Connected := not_not.mp hcut
    obtain ⟨p⟩ := hHu ⟨a.1.1, fun h => a.2 (se h)⟩ ⟨b.1.1, fun h => b.2 (se h)⟩
    obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
    have hLpV : IsSimplePath H a.1.1 b.1.1 (Lp.map Subtype.val) :=
      hLp.map Subtype.val svi (fun _ _ h => h)
    exact liftPath hLpV (fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv)
lemma blockOf_isTwoConn {H : SimpleGraph V} (hconn : H.Connected)
    {y : V} (hy : ¬ IsCutVertex H y) (hcard : 3 ≤ (blockOf H y).card) :
    IsTwoConn (H.induce (blockOf H y : Set V)) :=
  ⟨by rw [card_coe_finset]; exact hcard, (blockOf_connected_and_nonsep hconn hy (by omega)).2⟩
end Blocks
section BaseCases
variable {V : Type} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
lemma isSimplePath_two_le_length_of_ne {G : SimpleGraph V} {x y : V} {L : List V}
    (hL : IsSimplePath G x y L) (hxy : x ≠ y) : 2 ≤ L.length := by
  cases L with
  | nil => exact absurd rfl hL.ne_nil
  | cons a t =>
    cases t with
    | nil =>
      have h1 : a = x := Option.some.inj hL.2.1
      have h2 : a = y := Option.some.inj hL.2.2.1
      exact absurd (h1.symm.trans h2) hxy
    | cons b t' => simp
omit [Fintype V] [DecidableEq V] in
lemma isSimplePath_join_edge {G : SimpleGraph V} {x w1 w2 y : V} {P Q : List V}
    (hP : IsSimplePath G x w1 P) (hQ : IsSimplePath G w2 y Q)
    (hedge : G.Adj w1 w2) (hdisj : ∀ z ∈ P, z ∉ Q) :
    IsSimplePath G x y (P ++ Q) := by
  refine ⟨List.nodup_append.mpr ⟨hP.1, hQ.1, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩, ?_, ?_, ?_⟩
  · cases P with
    | nil => exact absurd rfl hP.ne_nil
    | cons a t => simpa using hP.2.1
  · rw [List.getLast?_append_of_ne_nil _ hQ.ne_nil]; exact hQ.2.2.1
  · refine List.isChain_append.mpr ⟨hP.2.2.2, hQ.2.2.2, fun a ha b hb => ?_⟩
    have haw1 : a = w1 := Option.some.inj (ha.symm.trans hP.2.2.1)
    have hbw2 : b = w2 := Option.some.inj (hb.symm.trans hQ.2.1)
    rw [haw1, hbw2]; exact hedge
lemma li_ning_k_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (hxy : x ≠ y) (h2 : IsTwoConn G)
    {k : ℕ} (hk : k ≤ 4)
    (hdeg : Fintype.card V - 1 ≤
      2 * (univ.filter fun v : V => v ≠ x ∧ v ≠ y ∧ k ≤ G.degree v).card)
    (hconn_xy : k = 4 → (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected) :
    ∃ L : List V, IsSimplePath G x y L ∧ k + 1 ≤ L.length := by
  classical
  by_cases hk1 : k ≤ 1
  · obtain ⟨p⟩ := h2.connected x y
    obtain ⟨L, hL, _⟩ := exists_isSimplePath_of_walk p
    have h2l := isSimplePath_two_le_length_of_ne hL hxy
    exact ⟨L, hL, by omega⟩
  · by_cases hk2 : k = 2
    · subst hk2
      have hcard : 0 < (univ \ ({x, y} : Finset V)).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ,
          card_pair hxy]; have := h2.1; omega
      obtain ⟨u, hu⟩ := card_pos.mp hcard
      have hux : u ≠ x := fun h => (mem_sdiff.mp hu).2 (by simp [h])
      have huy : u ≠ y := fun h => (mem_sdiff.mp hu).2 (by simp [h])
      obtain ⟨L, hL, huL⟩ := twoConn_path_through h2 hxy hux huy
      have hsub : ({x, y, u} : Finset V) ⊆ L.toFinset := by
        intro z hz
        rw [List.mem_toFinset]
        rcases mem_insert.mp hz with rfl | hz1
        · exact hL.head_mem
        · rcases mem_insert.mp hz1 with rfl | hz2
          · exact hL.last_mem
          · rw [mem_singleton.mp hz2]; exact huL
      have h3 : 3 ≤ L.length := by
        have h1 := card_le_card hsub
        have h2' : ({x, y, u} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hxy, hux.symm]), card_pair huy.symm]
        have h3' : L.toFinset.card ≤ L.length := List.toFinset_card_le L
        omega
      exact ⟨L, hL, h3⟩
    · by_cases hk3 : k = 3
      · subst hk3
        have hFpos : 0 < (univ.filter fun v : V => v ≠ x ∧ v ≠ y ∧ 3 ≤ G.degree v).card := by
          have := h2.1; omega
        obtain ⟨u, hu⟩ := card_pos.mp hFpos
        rcases (mem_filter.mp hu).2 with ⟨hux, huy, hdu⟩
        have hrem : 0 < (G.neighborFinset u \ ({x, y} : Finset V)).card := by
          have h1 := card_sdiff_add_card_inter (G.neighborFinset u) ({x, y} : Finset V)
          have h2' : (G.neighborFinset u ∩ ({x, y} : Finset V)).card ≤ ({x, y} : Finset V).card :=
            card_le_card inter_subset_right
          rw [card_pair hxy] at h2'
          rw [card_neighborFinset_eq_degree] at h1
          omega
        obtain ⟨w, hw⟩ := card_pos.mp hrem
        rcases mem_sdiff.mp hw with ⟨hwN, hwxy⟩
        have huw : G.Adj u w := (mem_neighborFinset G u w).mp hwN
        have hwx : w ≠ x := fun h => hwxy (by simp [h])
        have hwy : w ≠ y := fun h => hwxy (by simp [h])
        let S : Finset V := {u, w}
        have hxS : x ∉ S := by simp [S, hux.symm, hwx.symm]
        have hyS : y ∉ S := by simp [S, huy.symm, hwy.symm]
        have hS2 : 2 ≤ S.card := by rw [card_pair huw.ne]
        obtain ⟨s1, hs1, s2, hs2, hsne, P1, P2, hP1, hP2, hdisj, _, _⟩ :=
          twoConn_two_disjoint_paths h2 hxy hxS hyS hS2
        have hadj : G.Adj s1 s2 := by
          rcases mem_insert.mp hs1 with rfl | h1 <;>
            rcases mem_insert.mp hs2 with rfl | h2'
          · exact absurd rfl hsne
          · rw [mem_singleton.mp h2']; exact huw
          · rw [mem_singleton.mp h1]; exact huw.symm
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2').symm) hsne
        have hP : IsSimplePath G x y (P1 ++ P2.reverse) :=
          isSimplePath_join_edge hP1 hP2.reverse hadj (fun z hz1 hz2 => hdisj z hz1 (List.mem_reverse.mp hz2))
        have hlen1 : 2 ≤ P1.length := isSimplePath_two_le_length_of_ne hP1 (fun h => hxS (h ▸ hs1))
        have hlen2 : 2 ≤ P2.length := isSimplePath_two_le_length_of_ne hP2 (fun h => hyS (h ▸ hs2))
        exact ⟨P1 ++ P2.reverse, hP, by simp; omega⟩
      · have hk4 : k = 4 := by omega
        subst hk4
        by_contra hno
        push Not at hno
        have hno' : ∀ L : List V, IsSimplePath G x y L → L.length ≤ 4 := fun L hL => by
          have := hno L hL; omega
        let H := G.induce {v : V | v ≠ x ∧ v ≠ y}
        have hHconn : H.Connected := hconn_xy rfl
        have hxy_dom : ∀ u : {v : V // v ≠ x ∧ v ≠ y}, G.Adj x u.1 ∨ G.Adj y u.1 := by
          intro u
          by_contra hnot
          push Not at hnot
          obtain ⟨L, hL, huL⟩ := twoConn_path_through h2 hxy u.2.1 u.2.2
          obtain ⟨L1, L2, hEq, hL1, hL2, _⟩ := isSimplePath_split hL huL
          have hL1_2 : 2 ≤ L1.length := by
            cases L1 with
            | nil =>
              have := hL.2.1; rw [hEq] at this
              exact absurd (Option.some.inj (by simpa using this)) u.2.1
            | cons a t =>
              cases t with
              | nil =>
                have hax : a = x := Option.some.inj (by simpa [hEq] using hL.2.1)
                have hau : G.Adj a u.1 := (List.isChain_cons_cons.mp hL1.2.2.2).1
                exact absurd (hax ▸ hau) hnot.1
              | cons b t' => simp
          have hL2_2 : 2 ≤ L2.length := by
            cases L2 with
            | nil =>
              have := hL.2.2.1; rw [hEq, List.getLast?_concat] at this
              exact absurd (Option.some.inj this) u.2.2
            | cons a t =>
              cases t with
              | nil =>
                have hay : a = y := Option.some.inj (by simpa using hL2.2.2.1)
                have hua : G.Adj u.1 a := (List.isChain_cons_cons.mp hL2.2.2.2).1
                exact absurd (hay ▸ hua).symm hnot.2
              | cons b t' => simp
          have hlen : 5 ≤ L.length := by rw [hEq]; simp; omega
          have := hno' L hL; omega
        have no_4path_same_nb : ∀ {x0 y0 : V}, (x0 = x ∧ y0 = y) ∨ (x0 = y ∧ y0 = x) →
            ∀ {a b c d : V},
              a ≠ x0 → a ≠ y0 → b ≠ x0 → b ≠ y0 → c ≠ x0 → c ≠ y0 → d ≠ x0 → d ≠ y0 →
              [a, b, c, d].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
              G.Adj x0 a → G.Adj x0 d → False := by
          intro x0 y0 hxy0 a b c d hax0 hay0 hbx0 hby0 hcx0 hcy0 hdx0 hdy0 hnd4 hab hbc hcd hx0a hx0d
          have hno0 : ∀ L : List V, IsSimplePath G x0 y0 L → L.length ≤ 4 := by
            intro L hL
            rcases hxy0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hno' L hL
            · simpa using hno' L.reverse hL.reverse
          have hx0y0 : x0 ≠ y0 := by rcases hxy0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
          let Gx0 := G.induce {v : V | v ≠ x0}
          have hGx0 : Gx0.Connected := h2.2 x0
          let A0 : Finset {v : V // v ≠ x0} := {⟨y0, hx0y0.symm⟩}
          let B0 : Finset {v : V // v ≠ x0} := {⟨a, hax0⟩, ⟨b, hbx0⟩, ⟨c, hcx0⟩, ⟨d, hdx0⟩}
          have hdisjAB : Disjoint A0 B0 := by
            rw [Finset.disjoint_left]
            intro z hzA hzB
            rw [mem_singleton.mp hzA] at hzB
            simp only [B0, mem_insert, mem_singleton, Subtype.mk.injEq] at hzB
            rcases hzB with h | h | h | h
            · exact hay0 h.symm
            · exact hby0 h.symm
            · exact hcy0 h.symm
            · exact hdy0 h.symm
          obtain ⟨ay, hay, bq, hbq, Lq, hLq, _, hLq_B⟩ :=
            exists_minimal_bridge hGx0 A0 B0 (Finset.singleton_nonempty _)
              ⟨⟨a, hax0⟩, by simp [B0]⟩ hdisjAB
          have hay_eq : ay = ⟨y0, hx0y0.symm⟩ := mem_singleton.mp hay
          subst hay_eq
          let Q : List V := Lq.map Subtype.val
          have hQ : IsSimplePath G y0 bq.1 Q :=
            hLq.map Subtype.val svi (fun _ _ h => h)
          have hx0_notQ : x0 ∉ Q := fun h => by obtain ⟨v, _, hv⟩ := List.mem_map.mp h; exact v.2 hv
          have hQ_min : ∀ z ∈ Q, (z = a ∨ z = b ∨ z = c ∨ z = d) → z = bq.1 := by
            intro z hz hzin
            obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp hz
            have hvB : v ∈ B0 := by
              simp only [B0, mem_insert, mem_singleton]
              rcases hzin with h | h | h | h
              · exact Or.inl (se h)
              · exact Or.inr (Or.inl (se h))
              · exact Or.inr (Or.inr (Or.inl (se h)))
              · exact Or.inr (Or.inr (Or.inr (se h)))
            exact congrArg Subtype.val (hLq_B v hvL hvB)
          have hQ_len2 : 2 ≤ Q.length := by
            refine isSimplePath_two_le_length_of_ne hQ (fun h => ?_)
            have hbeq : (⟨y0, hx0y0.symm⟩ : {v : V // v ≠ x0}) = bq := se h
            exact Finset.disjoint_left.mp hdisjAB (mem_singleton_self _) (hbeq ▸ hbq)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
          rcases hnd4 with ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne, _⟩
          simp only [B0, mem_insert, mem_singleton] at hbq
          rcases hbq with hq | hq | hq | hq
          · have hqv : bq.1 = a := congrArg Subtype.val hq
            have hP1 : IsSimplePath G x0 a [x0, d, c, b, a] := by
              refine ⟨by simp [hdx0.symm, hcx0.symm, hbx0.symm, hax0.symm, Ne.symm hcd_ne, Ne.symm hbd_ne,
                Ne.symm had_ne, Ne.symm hbc_ne, Ne.symm hac_ne, Ne.symm hab_ne], rfl, rfl,
                by simp [hx0d, hcd.symm, hbc.symm, hab.symm]⟩
            obtain ⟨R, hR, _, hRlen, _⟩ := isSimplePath_splice_at hP1 (hqv ▸ hQ.reverse) (fun z hz1 hz2 => by
              have hzQ : z ∈ Q := List.mem_reverse.mp hz2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
              rcases hz1 with hzx | hzd | hzc | hzb | hza
              · exact absurd (hzx ▸ hzQ) hx0_notQ
              · rw [hzd] at hzQ ⊢; exact (hQ_min d hzQ (Or.inr (Or.inr (Or.inr rfl)))).trans hqv
              · rw [hzc] at hzQ ⊢; exact (hQ_min c hzQ (Or.inr (Or.inr (Or.inl rfl)))).trans hqv
              · rw [hzb] at hzQ ⊢; exact (hQ_min b hzQ (Or.inr (Or.inl rfl))).trans hqv
              · exact hza)
            have := hno0 R hR; simp at hRlen; omega
          · have hqv : bq.1 = b := congrArg Subtype.val hq
            have hP1 : IsSimplePath G x0 b [x0, d, c, b] := by
              refine ⟨by simp [hdx0.symm, hcx0.symm, hbx0.symm, Ne.symm hcd_ne, Ne.symm hbd_ne, Ne.symm hbc_ne],
                rfl, rfl, by simp [hx0d, hcd.symm, hbc.symm]⟩
            obtain ⟨R, hR, _, hRlen, _⟩ := isSimplePath_splice_at hP1 (hqv ▸ hQ.reverse) (fun z hz1 hz2 => by
              have hzQ : z ∈ Q := List.mem_reverse.mp hz2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
              rcases hz1 with hzx | hzd | hzc | hzb
              · exact absurd (hzx ▸ hzQ) hx0_notQ
              · rw [hzd] at hzQ ⊢; exact (hQ_min d hzQ (Or.inr (Or.inr (Or.inr rfl)))).trans hqv
              · rw [hzc] at hzQ ⊢; exact (hQ_min c hzQ (Or.inr (Or.inr (Or.inl rfl)))).trans hqv
              · exact hzb)
            have := hno0 R hR; simp at hRlen; omega
          · have hqv : bq.1 = c := congrArg Subtype.val hq
            have hP1 : IsSimplePath G x0 c [x0, a, b, c] := by
              refine ⟨by simp [hax0.symm, hbx0.symm, hcx0.symm, hab_ne, hac_ne, hbc_ne],
                rfl, rfl, by simp [hx0a, hab, hbc]⟩
            obtain ⟨R, hR, _, hRlen, _⟩ := isSimplePath_splice_at hP1 (hqv ▸ hQ.reverse) (fun z hz1 hz2 => by
              have hzQ : z ∈ Q := List.mem_reverse.mp hz2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
              rcases hz1 with hzx | hza | hzb | hzc
              · exact absurd (hzx ▸ hzQ) hx0_notQ
              · rw [hza] at hzQ ⊢; exact (hQ_min a hzQ (Or.inl rfl)).trans hqv
              · rw [hzb] at hzQ ⊢; exact (hQ_min b hzQ (Or.inr (Or.inl rfl))).trans hqv
              · exact hzc)
            have := hno0 R hR; simp at hRlen; omega
          · have hqv : bq.1 = d := congrArg Subtype.val hq
            have hP1 : IsSimplePath G x0 d [x0, a, b, c, d] := by
              refine ⟨by simp [hax0.symm, hbx0.symm, hcx0.symm, hdx0.symm, hab_ne, hac_ne, had_ne,
                hbc_ne, hbd_ne, hcd_ne], rfl, rfl, by simp [hx0a, hab, hbc, hcd]⟩
            obtain ⟨R, hR, _, hRlen, _⟩ := isSimplePath_splice_at hP1 (hqv ▸ hQ.reverse) (fun z hz1 hz2 => by
              have hzQ : z ∈ Q := List.mem_reverse.mp hz2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
              rcases hz1 with hzx | hza | hzb | hzc | hzd
              · exact absurd (hzx ▸ hzQ) hx0_notQ
              · rw [hza] at hzQ ⊢; exact (hQ_min a hzQ (Or.inl rfl)).trans hqv
              · rw [hzb] at hzQ ⊢; exact (hQ_min b hzQ (Or.inr (Or.inl rfl))).trans hqv
              · rw [hzc] at hzQ ⊢; exact (hQ_min c hzQ (Or.inr (Or.inr (Or.inl rfl)))).trans hqv
              · exact hzd)
            have := hno0 R hR; simp at hRlen; omega
        have no_4path_H : ∀ (a b c d : {v : V // v ≠ x ∧ v ≠ y}),
            [a, b, c, d].Nodup → H.Adj a b → H.Adj b c → H.Adj c d → False := by
          intro a b c d hnd hab hbc hcd
          have hndV : [a.1, b.1, c.1, d.1].Nodup := by
            have := hnd.map Subtype.val_injective; simpa using this
          rcases hxy_dom a with hxa | hya <;> rcases hxy_dom d with hxd | hyd
          · exact no_4path_same_nb (Or.inl ⟨rfl, rfl⟩) a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2
              d.2.1 d.2.2 hndV hab hbc hcd hxa hxd
          · have habG : G.Adj a.1 b.1 := hab
            have hbcG : G.Adj b.1 c.1 := hbc
            have hcdG : G.Adj c.1 d.1 := hcd
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV
            have hP : IsSimplePath G x y [x, a.1, b.1, c.1, d.1, y] :=
              ⟨by simp [a.2.1.symm, b.2.1.symm, c.2.1.symm, d.2.1.symm, hxy, a.2.2, b.2.2, c.2.2, d.2.2,
                hndV.1.1, hndV.1.2.1, hndV.1.2.2, hndV.2.1.1, hndV.2.1.2, hndV.2.2.1],
               rfl, rfl, by simp [hxa, habG, hbcG, hcdG, hyd.symm]⟩
            have := hno' _ hP; simp at this
          · have habG : G.Adj a.1 b.1 := hab
            have hbcG : G.Adj b.1 c.1 := hbc
            have hcdG : G.Adj c.1 d.1 := hcd
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV
            have hP : IsSimplePath G x y [x, d.1, c.1, b.1, a.1, y] :=
              ⟨by simp [d.2.1.symm, c.2.1.symm, b.2.1.symm, a.2.1.symm, hxy, d.2.2, c.2.2, b.2.2, a.2.2,
                Ne.symm hndV.1.1, Ne.symm hndV.1.2.1, Ne.symm hndV.1.2.2, Ne.symm hndV.2.1.1,
                Ne.symm hndV.2.1.2, Ne.symm hndV.2.2.1],
               rfl, rfl, by simp [hxd, hcdG.symm, hbcG.symm, habG.symm, hya.symm]⟩
            have := hno' _ hP; simp at this
          · exact no_4path_same_nb (Or.inr ⟨rfl, rfl⟩) a.2.2 a.2.1 b.2.2 b.2.1 c.2.2 c.2.1
              d.2.2 d.2.1 hndV hab hbc hcd hya hyd
        have no_tri_H : ∀ (a b c : {v : V // v ≠ x ∧ v ≠ y}),
            H.Adj a b → H.Adj b c → H.Adj c a → False := by
          intro a b c hab hbc hca
          let S : Finset V := {a.1, b.1, c.1}
          have hab' : a.1 ≠ b.1 := fun h => hab.ne (se h)
          have hbc' : b.1 ≠ c.1 := fun h => hbc.ne (se h)
          have hca' : c.1 ≠ a.1 := fun h => hca.ne (se h)
          have hxS : x ∉ S := by simp [S, a.2.1.symm, b.2.1.symm, c.2.1.symm]
          have hyS : y ∉ S := by simp [S, a.2.2.symm, b.2.2.symm, c.2.2.symm]
          have hS3 : S.card = 3 := by
            rw [card_insert_of_notMem (by simp [hab', hca'.symm]), card_pair hbc']
          obtain ⟨s1, hs1, s2, hs2, hsne, P1, P2, hP1, hP2, hdisj, hP1S, hP2S⟩ :=
            twoConn_two_disjoint_paths h2 hxy hxS hyS (by omega)
          have hrem : 0 < (S \ ({s1, s2} : Finset V)).card := by
            have hsub : ({s1, s2} : Finset V) ⊆ S := by
              intro z hz; rcases mem_insert.mp hz with rfl | h'
              · exact hs1
              · rw [mem_singleton.mp h']; exact hs2
            rw [card_sdiff_of_subset hsub, card_pair hsne, hS3]; omega
          obtain ⟨s3, hs3⟩ := card_pos.mp hrem
          rcases mem_sdiff.mp hs3 with ⟨hs3S, hs3_not⟩
          have hs3_ne1 : s3 ≠ s1 := fun h => hs3_not (by simp [h])
          have hs3_ne2 : s3 ≠ s2 := fun h => hs3_not (by simp [h])
          have hcliqueS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
            intro u hu v hv huv
            simp only [S, mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · exact hab
            · exact hca.symm
            · exact hab.symm
            · exact absurd rfl huv
            · exact hbc
            · exact hca
            · exact hbc.symm
            · exact absurd rfl huv
          have hs3_notP1 : s3 ∉ P1 := fun h => hs3_ne1 (hP1S s3 h hs3S)
          have hs3_notP2 : s3 ∉ P2 := fun h => hs3_ne2 (hP2S s3 h hs3S)
          have hQ2 : IsSimplePath G s3 y (s3 :: P2.reverse) :=
            isSimplePath_cons (hcliqueS s3 hs3S s2 hs2 hs3_ne2) (by simpa using hs3_notP2) hP2.reverse
          have hP : IsSimplePath G x y (P1 ++ (s3 :: P2.reverse)) :=
            isSimplePath_join_edge hP1 hQ2 (hcliqueS s1 hs1 s3 hs3S hs3_ne1.symm)
              (fun z hz1 hz2 => by
                rcases List.mem_cons.mp hz2 with rfl | hz2'
                · exact hs3_notP1 hz1
                · exact hdisj z hz1 (List.mem_reverse.mp hz2'))
          have hlen1 : 2 ≤ P1.length := isSimplePath_two_le_length_of_ne hP1 (fun h => hxS (h ▸ hs1))
          have hlen2 : 2 ≤ P2.length := isSimplePath_two_le_length_of_ne hP2 (fun h => hyS (h ▸ hs2))
          have := hno' _ hP; simp at this; omega
        have hH_at_most_one : ∀ u v : {w : V // w ≠ x ∧ w ≠ y},
            2 ≤ H.degree u → 2 ≤ H.degree v → u = v := by
          intro u v hdu hdv
          by_contra huv
          obtain ⟨p⟩ := hHconn u v
          obtain ⟨P, hP, _⟩ := exists_isSimplePath_of_walk p
          cases P with
          | nil => exact absurd rfl hP.ne_nil
          | cons a t =>
            have hau : a = u := Option.some.inj hP.2.1
            subst hau
            cases t with
            | nil => exact huv (Option.some.inj hP.2.2.1)
            | cons b t1 =>
              have hch1 := List.isChain_cons_cons.mp hP.2.2.2
              have hnd1 := List.nodup_cons.mp hP.1
              cases t1 with
              | nil =>
                have hbv : b = v := Option.some.inj (by simpa using hP.2.2.1)
                subst hbv
                have hremU : 0 < ((H.neighborFinset a).erase b).card := by
                  rw [card_erase_of_mem ((mem_neighborFinset H a b).mpr hch1.1),
                    card_neighborFinset_eq_degree]; omega
                have hremV : 0 < ((H.neighborFinset b).erase a).card := by
                  rw [card_erase_of_mem ((mem_neighborFinset H b a).mpr hch1.1.symm),
                    card_neighborFinset_eq_degree]; omega
                obtain ⟨u', hu'⟩ := card_pos.mp hremU
                obtain ⟨v', hv'⟩ := card_pos.mp hremV
                rcases mem_erase.mp hu' with ⟨hu'b, hu'N⟩
                rcases mem_erase.mp hv' with ⟨hv'a, hv'N⟩
                have hau' : H.Adj a u' := (mem_neighborFinset H a u').mp hu'N
                have hbv' : H.Adj b v' := (mem_neighborFinset H b v').mp hv'N
                by_cases heq : u' = v'
                · exact no_tri_H a b u' hch1.1 (heq ▸ hbv') hau'.symm
                · exact no_4path_H u' a b v'
                    (by simp [hau'.ne.symm, hu'b, heq, hch1.1.ne, hv'a.symm, hbv'.ne])
                    hau'.symm hch1.1 hbv'
              | cons c t2 =>
                have hch2 := List.isChain_cons_cons.mp hch1.2
                have hnd2 := List.nodup_cons.mp hnd1.2
                cases t2 with
                | nil =>
                  have hcv : c = v := Option.some.inj (by simpa using hP.2.2.1)
                  subst hcv
                  have hremU : 0 < ((H.neighborFinset a).erase b).card := by
                    rw [card_erase_of_mem ((mem_neighborFinset H a b).mpr hch1.1),
                      card_neighborFinset_eq_degree]; omega
                  obtain ⟨u', hu'⟩ := card_pos.mp hremU
                  rcases mem_erase.mp hu' with ⟨hu'b, hu'N⟩
                  have hau' : H.Adj a u' := (mem_neighborFinset H a u').mp hu'N
                  by_cases heq : u' = c
                  · exact no_tri_H a b c hch1.1 hch2.1 (heq ▸ hau').symm
                  · have hab_ne : a ≠ b := hch1.1.ne
                    have hac_ne : a ≠ c := fun h => hnd1.1 (by simp [h])
                    have hbc_ne : b ≠ c := hch2.1.ne
                    exact no_4path_H u' a b c
                      (by simp [hau'.ne.symm, hu'b, heq, hab_ne, hac_ne, hbc_ne])
                      hau'.symm hch1.1 hch2.1
                | cons d t3 =>
                  have hch3 := List.isChain_cons_cons.mp hch2.2
                  have hnd3 := List.nodup_cons.mp hnd2.2
                  have hnd4 : [a, b, c, d].Nodup := by
                    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd1 hnd2 hnd3
                    simp [hnd1.1.1, hnd1.1.2.1, hnd1.1.2.2.1, hnd2.1.1, hnd2.1.2.1, hnd3.1.1]
                  exact no_4path_H a b c d hnd4 hch1.1 hch2.1 hch3.1
        let Fset := univ.filter fun v : V => v ≠ x ∧ v ≠ y ∧ 4 ≤ G.degree v
        have hF_le1 : Fset.card ≤ 1 := by
          rw [card_le_one]
          intro u hu v hv
          rcases (mem_filter.mp hu).2 with ⟨hux, huy, hdu⟩
          rcases (mem_filter.mp hv).2 with ⟨hvx, hvy, hdv⟩
          have hHdeg : ∀ (w : V) (hwx : w ≠ x) (hwy : w ≠ y),
              4 ≤ G.degree w → 2 ≤ H.degree ⟨w, hwx, hwy⟩ := by
            intro w hwx hwy hdw
            rw [← card_neighborFinset_eq_degree]
            have hbij : (G.neighborFinset w \ ({x, y} : Finset V)).card ≤
                (H.neighborFinset ⟨w, hwx, hwy⟩).card := by
              refine card_le_card_of_injOn (fun z =>
                if h : z ≠ x ∧ z ≠ y then ⟨z, h⟩ else ⟨w, hwx, hwy⟩) ?_ ?_
              · intro z hz
                rcases mem_sdiff.mp hz with ⟨hzN, hzxy⟩
                have hzx : z ≠ x := fun h => hzxy (by simp [h])
                have hzy : z ≠ y := fun h => hzxy (by simp [h])
                simp only [dif_pos (And.intro hzx hzy), mem_coe, mem_neighborFinset]
                exact (mem_neighborFinset G w z).mp hzN
              · intro z1 hz1 z2 hz2 heq
                rcases mem_sdiff.mp hz1 with ⟨_, hz1xy⟩
                rcases mem_sdiff.mp hz2 with ⟨_, hz2xy⟩
                have h1 : z1 ≠ x ∧ z1 ≠ y := ⟨fun h => hz1xy (by simp [h]), fun h => hz1xy (by simp [h])⟩
                have h2' : z2 ≠ x ∧ z2 ≠ y := ⟨fun h => hz2xy (by simp [h]), fun h => hz2xy (by simp [h])⟩
                simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq
                exact heq
            have hdiff := card_sdiff_add_card_inter (G.neighborFinset w) ({x, y} : Finset V)
            have hinter : (G.neighborFinset w ∩ ({x, y} : Finset V)).card ≤ ({x, y} : Finset V).card :=
              card_le_card inter_subset_right
            rw [card_pair hxy] at hinter
            rw [card_neighborFinset_eq_degree] at hdiff
            omega
          exact congrArg Subtype.val (hH_at_most_one ⟨u, hux, huy⟩ ⟨v, hvx, hvy⟩
            (hHdeg u hux huy hdu) (hHdeg v hvx hvy hdv))
        have hcard_le3 : Fintype.card V ≤ 3 := by change Fintype.card V - 1 ≤ 2 * Fset.card at hdeg; omega
        have hF0 : Fset.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          have hdv : 4 ≤ G.degree v := (mem_filter.mp hv).2.2.2
          have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
          omega
        have := h2.1
        change Fintype.card V - 1 ≤ 2 * Fset.card at hdeg
        omega
end BaseCases
section LiNingMain
variable {V : Type}
noncomputable def gDeg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical exact G.degree v
lemma gDeg_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    gDeg G v = G.degree v := by
  classical
  unfold gDeg
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1; ext w; simp [mem_neighborFinset]
noncomputable def feasSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : V) (k : ℕ) :
    Finset V := by
  classical exact univ.filter fun v : V => v ≠ x ∧ v ≠ y ∧ k ≤ gDeg G v
lemma mem_feasSet_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y v : V} {k : ℕ} :
    v ∈ feasSet G x y k ↔ v ≠ x ∧ v ≠ y ∧ k ≤ gDeg G v := by
  classical simp [feasSet]
lemma feasSet_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : V) (k : ℕ) :
    feasSet G y x k = feasSet G x y k := by
  ext v; simp only [mem_feasSet_iff]; tauto
lemma doubleEdgesOffXY_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : V) :
    doubleEdgesOffXY G y x = doubleEdgesOffXY G x y := by
  classical
  unfold doubleEdgesOffXY
  have : G.Adj y x ↔ G.Adj x y := adj_comm G y x
  simp [this]
def LiNingProp (k n : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) {a b : W},
    a ≠ b → IsTwoConn H → Fintype.card W = n →
    n - 1 ≤ 2 * (feasSet H a b k).card →
    ∃ L : List W, IsSimplePath H a b L ∧ k + 1 ≤ L.length
structure LiNingContext (k n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : V) : Prop where
  hxy : x ≠ y
  h2 : IsTwoConn G
  hcard : Fintype.card V = n
  hdeg : n - 1 ≤ 2 * (feasSet G x y k).card
  hno : ∀ L : List V, IsSimplePath G x y L → L.length < k + 1
  ih_k : ∀ k' < k, ∀ n', LiNingProp k' n'
  ih_n : ∀ n' < n, LiNingProp k n'
  ih_e : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) {a b : W},
    a ≠ b → IsTwoConn H → Fintype.card W = n →
    doubleEdgesOffXY H a b < doubleEdgesOffXY G x y →
    n - 1 ≤ 2 * (feasSet H a b k).card →
    ∃ L : List W, IsSimplePath H a b L ∧ k + 1 ≤ L.length
  ih_p : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) {a b : W},
    a ≠ b → IsTwoConn H → Fintype.card W = n →
    doubleEdgesOffXY H a b = doubleEdgesOffXY G x y →
    degSumSq G < degSumSq H →
    n - 1 ≤ 2 * (feasSet H a b k).card →
    ∃ L : List W, IsSimplePath H a b L ∧ k + 1 ≤ L.length
lemma LiNingContext.symm [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) : LiNingContext k n G y x where
  hxy := ctx.hxy.symm
  h2 := ctx.h2
  hcard := ctx.hcard
  hdeg := by rw [feasSet_comm]; exact ctx.hdeg
  hno := fun L hL => by simpa using ctx.hno L.reverse hL.reverse
  ih_k := ctx.ih_k
  ih_n := ctx.ih_n
  ih_e := fun H a b hab h2H hcardH he hdegH =>
    ctx.ih_e H hab h2H hcardH (by rw [doubleEdgesOffXY_comm G x y] at he; exact he) hdegH
  ih_p := fun H a b hab h2H hcardH he hp hdegH =>
    ctx.ih_p H hab h2H hcardH (by rw [doubleEdgesOffXY_comm G x y] at he; exact he) hp hdegH
lemma gDeg_induce_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (w : {v : V // v ∈ (S : Set V)}) :
    gDeg (G.induce (S : Set V)) w = (G.neighborFinset w.1 ∩ S).card := by
  classical
  rw [gDeg_eq, ← card_neighborFinset_eq_degree]
  refine card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    exact mem_inter.mpr ⟨(mem_neighborFinset G w.1 z.1).mpr
      ((mem_neighborFinset _ w z).mp hz), z.2⟩
  · intro z1 _ z2 _ h; exact se h
  · intro z hz
    rcases mem_inter.mp hz with ⟨hzN, hzS⟩
    exact ⟨⟨z, hzS⟩, (mem_neighborFinset _ w ⟨z, hzS⟩).mpr
      ((mem_neighborFinset G w.1 z).mp hzN), rfl⟩
lemma gDeg_del_vertex_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u w : V} (hwu : w ≠ u) (hadj : G.Adj u w) :
    gDeg (G.induce {v : V | v ≠ u}) ⟨w, hwu⟩ + 1 = gDeg G w := by
  classical
  let H := G.induce {v : V | v ≠ u}
  change gDeg H ⟨w, hwu⟩ + 1 = gDeg G w
  rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hbij : (H.neighborFinset ⟨w, hwu⟩).card = ((G.neighborFinset w).erase u).card := by
    refine card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      exact mem_erase.mpr ⟨z.2, (mem_neighborFinset G w z.1).mpr
        ((mem_neighborFinset H ⟨w, hwu⟩ z).mp hz)⟩
    · intro z1 _ z2 _ h; exact se h
    · intro z hz
      rcases mem_erase.mp hz with ⟨hzu, hzN⟩
      exact ⟨⟨z, hzu⟩, (mem_neighborFinset H ⟨w, hwu⟩ ⟨z, hzu⟩).mpr
        ((mem_neighborFinset G w z).mp hzN), rfl⟩
  rw [hbij]
  exact card_erase_add_one ((mem_neighborFinset G w u).mpr hadj.symm)
lemma gDeg_del_vertex_not_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u w : V} (hwu : w ≠ u) (hnadj : ¬ G.Adj u w) :
    gDeg (G.induce {v : V | v ≠ u}) ⟨w, hwu⟩ = gDeg G w := by
  classical
  let H := G.induce {v : V | v ≠ u}
  change gDeg H ⟨w, hwu⟩ = gDeg G w
  rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hbij : (H.neighborFinset ⟨w, hwu⟩).card = ((G.neighborFinset w).erase u).card := by
    refine card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      exact mem_erase.mpr ⟨z.2, (mem_neighborFinset G w z.1).mpr
        ((mem_neighborFinset H ⟨w, hwu⟩ z).mp hz)⟩
    · intro z1 _ z2 _ h; exact se h
    · intro z hz
      rcases mem_erase.mp hz with ⟨hzu, hzN⟩
      exact ⟨⟨z, hzu⟩, (mem_neighborFinset H ⟨w, hwu⟩ ⟨z, hzu⟩).mpr
        ((mem_neighborFinset G w z).mp hzN), rfl⟩
  rw [hbij, erase_eq_of_notMem]
  simpa [mem_neighborFinset, adj_comm] using hnadj
lemma gDeg_del_vertex_ge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u w : V} (hwu : w ≠ u) :
    gDeg G w ≤ gDeg (G.induce {v : V | v ≠ u}) ⟨w, hwu⟩ + 1 := by
  by_cases h : G.Adj u w
  · have := gDeg_del_vertex_adj G hwu h; omega
  · have := gDeg_del_vertex_not_adj G hwu h; omega
lemma gDeg_addApex_some [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V) :
    gDeg (addApex G S) (some v) = gDeg G v + (if v ∈ S then 1 else 0) := by
  classical
  let A := addApex G S
  change gDeg A (some v) = gDeg G v + (if v ∈ S then 1 else 0)
  rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hbij : ((A.neighborFinset (some v)).erase none).card = (G.neighborFinset v).card := by
    refine card_bij (fun a _ => match a with | none => v | some b => b) ?_ ?_ ?_
    · intro a ha
      rcases mem_erase.mp ha with ⟨hane, haN⟩
      cases a with
      | none => exact absurd rfl hane
      | some b => exact (mem_neighborFinset G v b).mpr ((mem_neighborFinset A (some v) (some b)).mp haN)
    · intro a1 ha1 a2 ha2 heq
      cases a1 with
      | none => exact absurd rfl (mem_erase.mp ha1).1
      | some b1 =>
        cases a2 with
        | none => exact absurd rfl (mem_erase.mp ha2).1
        | some b2 => exact congrArg some heq
    · intro b hb
      exact ⟨some b, mem_erase.mpr ⟨Option.some_ne_none b,
        (mem_neighborFinset A (some v) (some b)).mpr ((mem_neighborFinset G v b).mp hb)⟩, rfl⟩
  by_cases hmem : v ∈ S
  · rw [if_pos hmem, ← hbij]
    exact (card_erase_add_one ((mem_neighborFinset A (some v) none).mpr hmem)).symm
  · rw [if_neg hmem, add_zero, ← hbij, erase_eq_of_notMem]
    intro h; exact hmem ((mem_neighborFinset A (some v) none).mp h)
lemma addApex_drop_none {W : Type} {G : SimpleGraph W} {S : Finset W}
    {b : W} : ∀ (pt : List (Option W)) (a : W),
    IsSimplePath (addApex G S) (some a) (some b) pt → none ∉ pt →
    ∃ P : List W, IsSimplePath G a b P ∧ P.length = pt.length ∧ ∀ w ∈ P, some w ∈ pt
  | [], _, h, _ => absurd rfl h.ne_nil
  | [x], a, h, _ => by
    have ha : x = some a := Option.some.inj h.2.1
    have hb : x = some b := Option.some.inj h.2.2.1
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab
    exact ⟨[a], ⟨List.nodup_singleton a, rfl, rfl, by simp⟩, rfl,
      fun w hw => by rw [List.mem_singleton.mp hw, ← ha]; exact List.mem_singleton_self _⟩
  | x :: y :: t, a, h, hnone => by
    have ha : x = some a := Option.some.inj h.2.1
    subst ha
    cases y with
    | none => exact absurd (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hnone
    | some c =>
      have hnd := List.nodup_cons.mp h.1
      have hch := List.isChain_cons_cons.mp h.2.2.2
      have hlast : (some c :: t).getLast? = some (some b) := by
        simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] using h.2.2.1
      have hsub : IsSimplePath (addApex G S) (some c) (some b) (some c :: t) :=
        ⟨hnd.2, rfl, hlast, hch.2⟩
      obtain ⟨P', hP', hP'len, hP'mem⟩ :=
        addApex_drop_none (some c :: t) c hsub (fun hn => hnone (List.mem_cons_of_mem _ hn))
      have ha_notP' : a ∉ P' := fun haP' => hnd.1 (hP'mem a haP')
      exact ⟨a :: P', isSimplePath_cons hch.1 ha_notP' hP', by simp [hP'len],
        fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hP'mem w hw')⟩
lemma isTwoConn_of_addApex_del [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : V)
    (h2 : IsTwoConn (addApex (G.induce {v : V | v ≠ u})
      (by classical exact univ.filter fun w : {v : V // v ≠ u} => G.Adj u w.1))) :
    IsTwoConn G := by
  classical
  let S_adj : Finset {v : V // v ≠ u} := univ.filter fun w => G.Adj u w.1
  let toFun : Option {v : V // v ≠ u} → V
    | none => u
    | some v => v.1
  let invFun : V → Option {v : V // v ≠ u} := fun v =>
    if h : v = u then none else some ⟨v, h⟩
  let e : Option {v : V // v ≠ u} ≃ V :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun a => by
        cases a with
        | none => simp [toFun, invFun]
        | some v => simp [toFun, invFun, v.2]
      right_inv := fun v => by
        by_cases h : v = u <;> simp [toFun, invFun, h] }
  let gIso : addApex (G.induce {v : V | v ≠ u}) S_adj ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        cases a <;> cases b
        · simp [e, toFun, addApex]
        · simp [e, toFun, addApex, S_adj]
        · simp [e, toFun, addApex, S_adj, adj_comm]
        · simp [e, toFun, addApex] }
  exact isTwoConn_of_equiv gIso h2
lemma isTwoConn_of_del_twoConn_deg2 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u : V}
    (hGu : IsTwoConn (G.induce {v : V | v ≠ u})) (hdeg : 2 ≤ gDeg G u) : IsTwoConn G := by
  classical
  let S_adj : Finset {v : V // v ≠ u} := univ.filter fun w => G.Adj u w.1
  have hcard : S_adj.card = gDeg G u := by
    rw [gDeg_eq, ← card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; exact (mem_neighborFinset G u w.1).mpr (mem_filter.mp hw).2
    · intro w1 _ w2 _ h; exact se h
    · intro w hw
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw
      exact ⟨⟨w, huw.ne.symm⟩, mem_filter.mpr ⟨mem_univ _, huw⟩, rfl⟩
  exact isTwoConn_of_addApex_del G u (by
    convert isTwoConn_addApex hGu (by omega : 2 ≤ S_adj.card))
lemma lift_path_subdivide_edge [DecidableEq V] {G : SimpleGraph V} {u : V}
    {v1 v2 x' y' : {v : V // v ≠ u}} (hv1 : G.Adj u v1.1) (hv2 : G.Adj u v2.1)
    {L' : List {v : V // v ≠ u}}
    (hL' : IsSimplePath (addEdge (G.induce {v : V | v ≠ u}) v1 v2) x' y' L') :
    ∃ L : List V, IsSimplePath G x'.1 y'.1 L ∧ L'.length ≤ L.length := by
  let L0 := L'.map Subtype.val
  have hu_not : u ∉ L0 := fun h => by obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact w.2 hw
  have hnd0 : L0.Nodup := hL'.1.map svi
  have hhead0 : L0.head? = some x'.1 := by rw [List.head?_map, hL'.2.1]; rfl
  have hlast0 : L0.getLast? = some y'.1 := by rw [List.getLast?_map, hL'.2.2.1]; rfl
  have hch_add : L0.IsChain (addEdge G v1.1 v2.1).Adj := by
    rw [List.isChain_map]
    refine hL'.2.2.2.imp fun a b hab => ?_
    rcases hab with hg | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl hg
    · exact Or.inr ⟨fun h => hne (se h), Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
    · exact Or.inr ⟨fun h => hne (se h), Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
  by_cases hchG : L0.IsChain G.Adj
  · exact ⟨L0, ⟨hnd0, hhead0, hlast0, hchG⟩, by simp [L0]⟩
  ·
    rw [List.isChain_iff_getElem] at hchG hch_add
    push Not at hchG
    obtain ⟨i, hi, hnotG⟩ := hchG
    have hpair : (L0[i]'(by omega) = v1.1 ∧ L0[i + 1]'hi = v2.1) ∨
        (L0[i]'(by omega) = v2.1 ∧ L0[i + 1]'hi = v1.1) := by
      rcases hch_add i hi with hg | ⟨_, hp⟩
      · exact absurd hg hnotG
      · exact hp
    let a := L0[i]'(by omega)
    let b := L0[i + 1]'hi
    have hua : G.Adj u a := by
      dsimp only [a]; rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hv1; exact hv2
    have hub : G.Adj u b := by
      dsimp only [b]; rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hv2; exact hv1
    let A := L0.take (i + 1)
    let B := L0.drop (i + 1)
    have hAB : A ++ B = L0 := List.take_append_drop (i + 1) L0
    have hAne : A ≠ [] := by intro h; have := congrArg List.length h; dsimp only [A] at this; rw [List.length_take, List.length_nil] at this; omega
    have hBne : B ≠ [] := by intro h; have := congrArg List.length h; dsimp only [B] at this; rw [List.length_drop, List.length_nil] at this; omega
    have hAlast : A.getLast? = some a := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [A]; omega)]
      congr 1; simp only [A, a, List.getElem_take]; congr 1; simp; omega
    have hBhead : B.head? = some b := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [B]; omega)]
      congr 1; simp [B, b]
    have hother : ∀ j (hj : j + 1 < L0.length), j ≠ i → G.Adj (L0[j]'(by omega)) (L0[j + 1]'hj) := by
      intro j hj hji
      rcases hch_add j hj with hg | ⟨_, hp⟩
      · exact hg
      · exfalso
        have hinj : ∀ {p q : ℕ} (hp : p < L0.length) (hq : q < L0.length), L0[p]'hp = L0[q]'hq → p = q :=
          fun hp hq h => (List.Nodup.getElem_inj_iff hnd0).mp h
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hji (hinj (by omega) (by omega) (h3.trans h1.symm))
        · have : j = i + 1 := hinj (by omega) hi (h3.trans h2.symm)
          have : j + 1 = i := hinj hj (by omega) (h4.trans h1.symm)
          omega
        · have : j = i + 1 := hinj (by omega) hi (h3.trans h2.symm)
          have : j + 1 = i := hinj hj (by omega) (h4.trans h1.symm)
          omega
        · exact hji (hinj (by omega) (by omega) (h3.trans h1.symm))
    have hAch : A.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      have hj' : j + 1 < i + 1 := by simp [A] at hj; omega
      simpa [A, List.getElem_take] using hother j (by omega) (by omega)
    have hBch : B.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      have hj' : i + 1 + j + 1 < L0.length := by simp [B] at hj; omega
      have h := hother (i + 1 + j) hj' (by omega)
      simpa [B, List.getElem_drop, Nat.add_assoc] using h
    have hndAB := List.nodup_append.mp (hAB ▸ hnd0)
    have huA : u ∉ A := fun h => hu_not (hAB ▸ List.mem_append_left _ h)
    have huB : u ∉ B := fun h => hu_not (hAB ▸ List.mem_append_right _ h)
    refine ⟨A ++ u :: B, ⟨?_, ?_, ?_, ?_⟩, by simp [A, B, L0]; omega⟩
    · exact List.nodup_append.mpr ⟨hndAB.1, List.nodup_cons.mpr ⟨huB, hndAB.2.1⟩,
        fun p hp q hq hab => by
          subst hab
          rcases List.mem_cons.mp hq with rfl | hqB
          · exact huA hp
          · exact hndAB.2.2 p hp p hqB rfl⟩
    · cases hAeq : A with
      | nil => exact absurd hAeq hAne
      | cons x0 xt =>
        have : L0 = x0 :: (xt ++ B) := by rw [← hAB, hAeq]; simp
        simpa [this] using hhead0
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hBne]
      rw [← hAB, List.getLast?_append_of_ne_nil _ hBne] at hlast0
      exact hlast0
    · refine List.isChain_append.mpr ⟨hAch, List.isChain_cons.mpr ⟨fun z hz => ?_, hBch⟩,
        fun p hp q hq => ?_⟩
      · have hzb : z = b := Option.some.inj (hz.symm.trans hBhead)
        exact hzb ▸ hub
      · have hpa : p = a := Option.some.inj (hp.symm.trans hAlast)
        have hqu : q = u := (by simpa using hq : u = q).symm
        rw [hpa, hqu]; exact hua.symm
private lemma claim0_adj_xy [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) (hk2 : 2 ≤ k) : G.Adj x y := by
  classical
  by_contra hnadj
  let G' := addEdge G x y
  have h2' : IsTwoConn G' := ctx.h2.mono addEdge_le
  have he' : doubleEdgesOffXY G' x y = doubleEdgesOffXY G x y :=
    addEdge_doubleEdgesOffXY_eq ctx.hxy hnadj
  have hp' : degSumSq G < degSumSq G' := addEdge_degSumSq_gt ctx.hxy hnadj
  have hsub : feasSet G x y k ⊆ feasSet G' x y k := by
    intro v hv
    rcases mem_feasSet_iff.mp hv with ⟨hvx, hvy, hdv⟩
    refine mem_feasSet_iff.mpr ⟨hvx, hvy, le_trans hdv ?_⟩
    rw [gDeg_eq, gDeg_eq]
    exact addEdge_degree_ge v
  have hdeg' : n - 1 ≤ 2 * (feasSet G' x y k).card :=
    le_trans ctx.hdeg (Nat.mul_le_mul_left 2 (card_le_card hsub))
  obtain ⟨L, hL, hlen⟩ := ctx.ih_p G' ctx.hxy h2' ctx.hcard he' hp' hdeg'
  have hLG : IsSimplePath G x y L := isSimplePath_addEdge_endpoints hL (by omega)
  have := ctx.hno L hLG
  omega
private lemma claim1_conn_minus_xy [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) (hk2 : 2 ≤ k) :
    (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected := by
  classical
  have h3 : 3 ≤ n := ctx.hcard ▸ ctx.h2.1
  have hne_rem : (univ \ ({x, y} : Finset V)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ,
      card_pair ctx.hxy, ctx.hcard]; omega
  obtain ⟨a0, ha0⟩ := hne_rem
  have ha0xy : a0 ≠ x ∧ a0 ≠ y := ⟨fun h => (mem_sdiff.mp ha0).2 (by simp [h]),
    fun h => (mem_sdiff.mp ha0).2 (by simp [h])⟩
  let H := G.induce {v : V | v ≠ x ∧ v ≠ y}
  by_contra hnc
  have hex_nr : ∃ b0 : {v : V // v ≠ x ∧ v ≠ y}, ¬ H.Reachable ⟨a0, ha0xy⟩ b0 := by
    by_contra hall; push Not at hall
    exact hnc (mk_connected ⟨⟨a0, ha0xy⟩⟩ fun p q => (hall p).symm.trans (hall q))
  obtain ⟨b0, hb0_nr⟩ := hex_nr
  let S1 : Finset V := univ.filter fun v =>
    ∃ hv : v ≠ x ∧ v ≠ y, H.Reachable ⟨a0, ha0xy⟩ ⟨v, hv⟩
  let S2 : Finset V := univ \ insert x (insert y S1)
  have hS1_ne : S1.Nonempty := ⟨a0, mem_filter.mpr ⟨mem_univ _, ha0xy, Reachable.refl _⟩⟩
  have hxS1 : x ∉ S1 := fun h => by obtain ⟨hv, _⟩ := (mem_filter.mp h).2; exact hv.1 rfl
  have hyS1 : y ∉ S1 := fun h => by obtain ⟨hv, _⟩ := (mem_filter.mp h).2; exact hv.2 rfl
  have hS2_ne : S2.Nonempty := by
    refine ⟨b0.1, mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩⟩
    rcases mem_insert.mp h with h1 | h2
    · exact b0.2.1 h1
    · rcases mem_insert.mp h2 with h3' | h4
      · exact b0.2.2 h3'
      · obtain ⟨_, hr⟩ := (mem_filter.mp h4).2
        exact hb0_nr hr
  have hxS2 : x ∉ S2 := fun h => (mem_sdiff.mp h).2 (miS ..)
  have hyS2 : y ∉ S2 := fun h => (mem_sdiff.mp h).2 (miM (miS ..))
  have hclosed1 : ∀ a ∈ S1, ∀ b : V, b ≠ x → b ≠ y → G.Adj a b → b ∈ S1 := by
    intro a ha b hbx hby hab
    obtain ⟨ha_xy, hr⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, ⟨hbx, hby⟩,
      hr.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨a, ha_xy⟩ ⟨b, hbx, hby⟩ from hab))⟩
  have hclosed2 : ∀ a ∈ S2, ∀ b : V, b ≠ x → b ≠ y → G.Adj a b → b ∈ S2 := by
    intro a ha b hbx hby hab
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h2
    · exact hbx rfl
    · rcases mem_insert.mp h2 with rfl | hbS1
      · exact hby rfl
      · have hax : a ≠ x := fun h => hxS2 (h ▸ ha)
        have hay : a ≠ y := fun h => hyS2 (h ▸ ha)
        exact (mem_sdiff.mp ha).2 (miM (miM
          (hclosed1 b hbS1 a hax hay hab.symm)))
  have hside : ∀ S : Finset V, S.Nonempty → x ∉ S → y ∉ S →
      (∀ a ∈ S, ∀ b : V, b ≠ x → b ≠ y → G.Adj a b → b ∈ S) →
      S.card + 2 < n → 2 * (feasSet G x y k ∩ S).card ≤ S.card := by
    intro S hSne hxS hyS hclosed hlt
    by_contra hbig
    let U : Finset V := insert x (insert y S)
    let xU : {v : V // v ∈ (U : Set V)} := ⟨x, miS ..⟩
    let yU : {v : V // v ∈ (U : Set V)} := ⟨y, miM (miS ..)⟩
    let G' := addEdge (G.induce (U : Set V)) xU yU
    have h2' : IsTwoConn G' := isTwoConn_twoCut_side ctx.h2 ctx.hxy hSne hxS hyS hclosed
    have hUcard : Fintype.card {v : V // v ∈ (U : Set V)} = S.card + 2 := by
      rw [card_coe_finset, card_insert_of_notMem (by simp [ctx.hxy, hxS]),
        card_insert_of_notMem hyS]
    have hF_le : (feasSet G x y k ∩ S).card ≤ (feasSet G' xU yU k).card := by
      refine card_le_card_of_injOn (fun v => if h : v ∈ U then ⟨v, h⟩ else xU) ?_ ?_
      · intro v hv
        rcases mem_inter.mp hv with ⟨hvF, hvS⟩
        rcases mem_feasSet_iff.mp hvF with ⟨hvx, hvy, hdv⟩
        have hvU : v ∈ U := miM (miM hvS)
        simp only [dif_pos hvU, mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hvx (congrArg Subtype.val h), fun h => hvy (congrArg Subtype.val h), ?_⟩
        rw [gDeg_eq, ← card_neighborFinset_eq_degree]
        have hnb_sub : G.neighborFinset v ⊆ U := by
          intro z hz
          have hvz : G.Adj v z := (mem_neighborFinset G v z).mp hz
          by_cases hzx : z = x
          · exact hzx ▸ miS ..
          · by_cases hzy : z = y
            · exact hzy ▸ miM (miS ..)
            · exact miM (miM (hclosed v hvS z hzx hzy hvz))
        have hbij : (G.neighborFinset v).card ≤ (G'.neighborFinset ⟨v, hvU⟩).card := by
          refine card_le_card_of_injOn (fun z => if h : z ∈ U then ⟨z, h⟩ else xU) ?_ ?_
          · intro z hz
            have hzU := hnb_sub hz
            simp only [dif_pos hzU, mem_coe, mem_neighborFinset]
            exact Or.inl ((mem_neighborFinset G v z).mp hz)
          · intro z1 hz1 z2 hz2 heq
            simp only [dif_pos (hnb_sub hz1), dif_pos (hnb_sub hz2), Subtype.mk.injEq] at heq
            exact heq
        rw [gDeg_eq, ← card_neighborFinset_eq_degree] at hdv
        omega
      · intro v1 hv1 v2 hv2 heq
        have h1 : v1 ∈ U := miM (miM (mem_inter.mp hv1).2)
        have h2' : v2 ∈ U := miM (miM (mem_inter.mp hv2).2)
        simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq
        exact heq
    obtain ⟨L', hL', hlen'⟩ := ctx.ih_n (S.card + 2) hlt G' (a := xU) (b := yU)
      (fun h => ctx.hxy (congrArg Subtype.val h)) h2' hUcard (by omega)
    have hL_ind : IsSimplePath (G.induce (U : Set V)) xU yU L' :=
      isSimplePath_addEdge_endpoints hL' (by omega)
    have hLG : IsSimplePath G x y (L'.map Subtype.val) :=
      hL_ind.map Subtype.val svi (fun _ _ h => h)
    have := ctx.hno _ hLG
    simp at this; omega
  have hsum : S1.card + S2.card + 2 = n := by
    have hsub : insert x (insert y S1) ⊆ univ := subset_univ _
    have h1 := card_sdiff_of_subset hsub
    rw [card_univ, ctx.hcard, card_insert_of_notMem (by simp [ctx.hxy, hxS1]),
      card_insert_of_notMem hyS1] at h1
    have hle := card_le_card hsub
    rw [card_univ, ctx.hcard, card_insert_of_notMem (by simp [ctx.hxy, hxS1]),
      card_insert_of_notMem hyS1] at hle
    change S2.card = n - (S1.card + 1 + 1) at h1
    omega
  have h1 := hside S1 hS1_ne hxS1 hyS1 hclosed1 (by have := card_pos.mpr hS2_ne; omega)
  have h2 := hside S2 hS2_ne hxS2 hyS2 hclosed2 (by have := card_pos.mpr hS1_ne; omega)
  have hF_part : feasSet G x y k = (feasSet G x y k ∩ S1) ∪ (feasSet G x y k ∩ S2) := by
    ext v
    simp only [mem_union, mem_inter, mem_feasSet_iff, S2, mem_sdiff,
      mem_univ, true_and, mem_insert, not_or]
    tauto
  have hdisj : Disjoint (feasSet G x y k ∩ S1) (feasSet G x y k ∩ S2) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 =>
      (mem_sdiff.mp (mem_inter.mp hv2).2).2
        (miM (miM (mem_inter.mp hv1).2))
  have hFcard : (feasSet G x y k).card =
      (feasSet G x y k ∩ S1).card + (feasSet G x y k ∩ S2).card := by
    conv_lhs => rw [hF_part]
    exact card_union_of_disjoint hdisj
  have := ctx.hdeg
  omega
private lemma claim2_five_le_k [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) : 5 ≤ k := by
  classical
  by_contra hlt
  have hk4 : k ≤ 4 := by omega
  have hdeg' : Fintype.card V - 1 ≤
      2 * (univ.filter fun v : V => v ≠ x ∧ v ≠ y ∧ k ≤ G.degree v).card := by
    have heq : (univ.filter fun v : V => v ≠ x ∧ v ≠ y ∧ k ≤ G.degree v) = feasSet G x y k := by
      ext v; simp [mem_feasSet_iff, gDeg_eq]
    rw [heq, ctx.hcard]; exact ctx.hdeg
  obtain ⟨L, hL, hlen⟩ := li_ning_k_le_four ctx.hxy ctx.h2 hk4 hdeg'
    (fun hk => claim1_conn_minus_xy ctx (by omega))
  have := ctx.hno L hL
  omega
private lemma kelmans_contradiction_of_del_u_twoConn [Fintype V] [DecidableEq V]
    {k n : ℕ} {G : SimpleGraph V} {x y u v : V}
    (ctx : LiNingContext k n G x y) (hxy_adj : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hnonfeas : gDeg G u < k) (huv : G.Adj u v)
    (hp : ∃ p : V, G.Adj u p ∧ ¬ G.Adj v p ∧ p ≠ v)
    (hq : ∃ q : V, G.Adj v q ∧ ¬ G.Adj u q ∧ q ≠ u)
    (hG'u2 : IsTwoConn ((kelmans G u v).induce {w : V | w ≠ u})) : False := by
  classical
  let G' := kelmans G u v
  have hdeg_ge : ∀ w : V, w ≠ u → gDeg G w ≤ gDeg G' w := fun w hwu => by
    rw [gDeg_eq, gDeg_eq]; exact kelmans_deg_ge_of_ne_u huv hwu
  by_cases hdu2 : 2 ≤ gDeg G' u
  · have h2' : IsTwoConn G' := isTwoConn_of_del_twoConn_deg2 hG'u2 hdu2
    have he' : doubleEdgesOffXY G' x y = doubleEdgesOffXY G x y :=
      kelmans_doubleEdgesOffXY_eq huv hxy_adj hux huy
    have hp' : degSumSq G < degSumSq G' := kelmans_degSumSq_gt huv hp hq
    have hsub : feasSet G x y k ⊆ feasSet G' x y k := by
      intro w hw
      rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
      have hwu : w ≠ u := fun h => by subst h; omega
      exact mem_feasSet_iff.mpr ⟨hwx, hwy, le_trans hdw (hdeg_ge w hwu)⟩
    have hdeg' : n - 1 ≤ 2 * (feasSet G' x y k).card :=
      le_trans ctx.hdeg (Nat.mul_le_mul_left 2 (card_le_card hsub))
    obtain ⟨L', hL', hlen'⟩ := ctx.ih_p G' ctx.hxy h2' ctx.hcard he' hp' hdeg'
    obtain ⟨L, hL, hlen⟩ := kelmans_lift_path huv hux huy ctx.hxy hL'
    have := ctx.hno L hL; omega
  ·
    have hdu1 : gDeg G' u = 1 := by
      have hpos : 1 ≤ gDeg G' u := by
        rw [gDeg_eq, ← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨v, (mem_neighborFinset G' u v).mpr (kelmans_adj_uv huv)⟩
      omega
    have hG'v_gt : gDeg G v + 1 ≤ gDeg G' v := by
      have hduv := kelmans_deg_u_v huv
      dsimp only at hduv
      obtain ⟨p, hup, hvp, hpv⟩ := hp
      have hp_pos : 1 ≤ ((G.neighborFinset u \ G.neighborFinset v).erase v).card :=
        card_pos.mpr ⟨p, mem_erase.mpr ⟨hpv, mem_sdiff.mpr
          ⟨(mem_neighborFinset G u p).mpr hup,
           fun h => hvp ((mem_neighborFinset G v p).mp h)⟩⟩⟩
      dsimp only [G']; rw [gDeg_eq, gDeg_eq]; omega
    let G'' := G'.induce {w : V | w ≠ u}
    let x'' : {w : V // w ≠ u} := ⟨x, hux.symm⟩
    let y'' : {w : V // w ≠ u} := ⟨y, huy.symm⟩
    have hcard'' : Fintype.card {w : V // w ≠ u} = n - 1 := by rw [card_subtype_ne, ctx.hcard]
    have hF_le : (feasSet G x y k).card ≤ (feasSet G'' x'' y'' k).card := by
      refine card_le_card_of_injOn (fun w => if h : w ≠ u then ⟨w, h⟩ else x'') ?_ ?_
      · intro w hw
        rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
        have hwu : w ≠ u := fun h => by subst h; omega
        simp only [dif_pos hwu, mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hwx (congrArg Subtype.val h), fun h => hwy (congrArg Subtype.val h), ?_⟩
        by_cases hwv : w = v
        · subst hwv
          have hdel := gDeg_del_vertex_ge G' hwu
          dsimp only [G'']; omega
        · have hnotadj : ¬ G'.Adj u w := by
            intro huw
            have hnb : G'.neighborFinset u = {v} := by
              have h1 : (G'.neighborFinset u).card = 1 := by
                rw [card_neighborFinset_eq_degree, ← gDeg_eq]; exact hdu1
              obtain ⟨a, ha⟩ := card_eq_one.mp h1
              have hv_in : v ∈ G'.neighborFinset u := (mem_neighborFinset G' u v).mpr (kelmans_adj_uv huv)
              rw [ha, mem_singleton] at hv_in; rw [ha, hv_in]
            have hw_in : w ∈ G'.neighborFinset u := (mem_neighborFinset G' u w).mpr huw
            rw [hnb, mem_singleton] at hw_in
            exact hwv hw_in
          have hdel := gDeg_del_vertex_not_adj G' hwu hnotadj
          have := hdeg_ge w hwu; dsimp only [G'']; omega
      · intro w1 hw1 w2 hw2 heq
        have h1 : w1 ≠ u := fun h => by subst h; have := (mem_feasSet_iff.mp hw1).2.2; omega
        have h2' : w2 ≠ u := fun h => by subst h; have := (mem_feasSet_iff.mp hw2).2.2; omega
        simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq
        exact heq
    have hn_pos : 0 < n := by have := ctx.h2.1; have := ctx.hcard; omega
    obtain ⟨L'', hL'', hlen''⟩ := ctx.ih_n (n - 1) (by omega) G'' (a := x'') (b := y'')
      (fun h => ctx.hxy (congrArg Subtype.val h)) hG'u2 hcard'' (by have := ctx.hdeg; omega)
    have hL' : IsSimplePath G' x y (L''.map Subtype.val) :=
      hL''.map Subtype.val svi (fun _ _ h => h)
    obtain ⟨L, hL, hlen⟩ := kelmans_lift_path huv hux huy ctx.hxy hL'
    have := ctx.hno L hL
    simp at hlen; omega
private lemma claim3_caseA [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y u : V}
    (ctx : LiNingContext k n G x y) (hxy_adj : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hnonfeas : gDeg G u < k)
    (hGu2 : IsTwoConn (G.induce {v : V | v ≠ u})) :
    ∀ a b : V, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b := by
  classical
  have hdu_ge2 : 2 ≤ gDeg G u := by rw [gDeg_eq]; exact ctx.h2.two_le_degree u
  by_cases hdu2 : gDeg G u = 2
  · intro v1 v2 huv1 huv2 hvne
    by_contra hnadj
    have hNu : G.neighborFinset u = {v1, v2} := by
      have hsub : ({v1, v2} : Finset V) ⊆ G.neighborFinset u := by
        intro z hz; rcases mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact (mem_neighborFinset G u v1).mpr huv1
        · rw [mem_singleton.mp hz']; exact (mem_neighborFinset G u v2).mpr huv2
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [card_neighborFinset_eq_degree, ← gDeg_eq, hdu2, card_pair hvne]
    let v1' : {v : V // v ≠ u} := ⟨v1, huv1.ne.symm⟩
    let v2' : {v : V // v ≠ u} := ⟨v2, huv2.ne.symm⟩
    let G' := addEdge (G.induce {v : V | v ≠ u}) v1' v2'
    have h2' : IsTwoConn G' := hGu2.mono addEdge_le
    let x' : {v : V // v ≠ u} := ⟨x, hux.symm⟩
    let y' : {v : V // v ≠ u} := ⟨y, huy.symm⟩
    have hcard' : Fintype.card {v : V // v ≠ u} = n - 1 := by rw [card_subtype_ne, ctx.hcard]
    have hF_le : (feasSet G x y k).card ≤ (feasSet G' x' y' k).card := by
      refine card_le_card_of_injOn (fun w => if h : w ≠ u then ⟨w, h⟩ else x') ?_ ?_
      · intro w hw
        rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
        have hwu : w ≠ u := fun h => by subst h; omega
        simp only [dif_pos hwu, mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hwx (congrArg Subtype.val h), fun h => hwy (congrArg Subtype.val h), ?_⟩
        by_cases hw1 : w = v1
        · subst hw1
          have hdel := gDeg_del_vertex_adj G hwu huv1
          have hadd : gDeg G' ⟨w, hwu⟩ = gDeg (G.induce {v : V | v ≠ u}) ⟨w, hwu⟩ + 1 := by
            rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree,
              ← card_neighborFinset_eq_degree]
            change ((addEdge (G.induce {v | v ≠ u}) v1' v2').neighborFinset v1').card = _
            rw [addEdge_neighborFinset_left (fun h => hvne (congrArg Subtype.val h)),
              card_insert_of_notMem]
            simpa [mem_neighborFinset] using hnadj
          omega
        · by_cases hw2 : w = v2
          · subst hw2
            have hdel := gDeg_del_vertex_adj G hwu huv2
            have hadd : gDeg G' ⟨w, hwu⟩ = gDeg (G.induce {v : V | v ≠ u}) ⟨w, hwu⟩ + 1 := by
              rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree,
                ← card_neighborFinset_eq_degree]
              change ((addEdge (G.induce {v | v ≠ u}) v1' v2').neighborFinset v2').card = _
              rw [addEdge_neighborFinset_right (fun h => hvne (congrArg Subtype.val h)),
                card_insert_of_notMem]
              simpa [mem_neighborFinset] using fun h => hnadj h.symm
            omega
          · have hnotu : ¬ G.Adj u w := fun huw => by
              have hw_in : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr huw
              rw [hNu] at hw_in
              rcases mem_insert.mp hw_in with rfl | h'
              · exact hw1 rfl
              · exact hw2 (mem_singleton.mp h')
            have hdel := gDeg_del_vertex_not_adj G hwu hnotu
            have hge : gDeg (G.induce {v : V | v ≠ u}) ⟨w, hwu⟩ ≤ gDeg G' ⟨w, hwu⟩ := by
              rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwu⟩ : {v : V // v ≠ u})
            omega
      · intro w1 hw1 w2 hw2 heq
        have h1 : w1 ≠ u := fun h => by subst h; have := (mem_feasSet_iff.mp hw1).2.2; omega
        have h2' : w2 ≠ u := fun h => by subst h; have := (mem_feasSet_iff.mp hw2).2.2; omega
        simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq
        exact heq
    have hn_pos : 0 < n := by have := ctx.h2.1; have := ctx.hcard; omega
    obtain ⟨L', hL', hlen'⟩ := ctx.ih_n (n - 1) (by omega) G' (a := x') (b := y')
      (fun h => ctx.hxy (congrArg Subtype.val h)) h2' hcard' (by have := ctx.hdeg; omega)
    obtain ⟨L, hL, hlen⟩ := lift_path_subdivide_edge huv1 huv2 hL'
    have := ctx.hno L hL; omega
  ·
    have hdu3 : 3 ≤ gDeg G u := by omega
    have hall_feas : ∀ v : V, G.Adj u v → v ∈ feasSet G x y k := by
      intro v huv
      by_contra hnf
      let G' := delEdge G u v
      have hG'u_eq : G'.induce {w : V | w ≠ u} = G.induce {w : V | w ≠ u} := by
        ext a b
        dsimp only [G']
        simp only [induce_adj, delEdge_adj_iff]
        have ha : a.1 ≠ u := a.2
        have hb : b.1 ≠ u := b.2
        simp [ha, hb]
      have hdu' : 2 ≤ gDeg G' u := by
        rw [gDeg_eq, ← card_neighborFinset_eq_degree, delEdge_neighborFinset_left huv.ne]
        have h1 := card_erase_add_one ((mem_neighborFinset G u v).mpr huv)
        rw [card_neighborFinset_eq_degree, ← gDeg_eq] at h1
        omega
      have h2' : IsTwoConn G' := isTwoConn_of_del_twoConn_deg2 (hG'u_eq ▸ hGu2) hdu'
      have hneq_xy : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := fun h => by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hux h1; exact huy h1
      have he' : doubleEdgesOffXY G' x y < doubleEdgesOffXY G x y :=
        delEdge_doubleEdgesOffXY_lt huv hneq_xy
      have hsub : feasSet G x y k ⊆ feasSet G' x y k := by
        intro w hw
        rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
        have hwu : w ≠ u := fun h => by subst h; omega
        have hwv : w ≠ v := fun h => hnf (h ▸ hw)
        refine mem_feasSet_iff.mpr ⟨hwx, hwy, ?_⟩
        rw [gDeg_eq, ← card_neighborFinset_eq_degree,
          delEdge_neighborFinset_other hwu hwv, card_neighborFinset_eq_degree, ← gDeg_eq]
        exact hdw
      have hdeg' : n - 1 ≤ 2 * (feasSet G' x y k).card :=
        le_trans ctx.hdeg (Nat.mul_le_mul_left 2 (card_le_card hsub))
      obtain ⟨L, hL, hlen⟩ := ctx.ih_e G' ctx.hxy h2' ctx.hcard he' hdeg'
      have := ctx.hno L (hL.mono delEdge_le)
      omega
    intro v w huv huw hvw_ne
    by_contra hnadj
    have hv_feas := mem_feasSet_iff.mp (hall_feas v huv)
    have hlt_deg : gDeg G u < gDeg G v := by omega
    have hq_ex : ∃ q : V, G.Adj v q ∧ ¬ G.Adj u q ∧ q ≠ u := by
      by_contra hnoq; push Not at hnoq
      have hsub : (G.neighborFinset v).erase u ⊆ (G.neighborFinset u).erase v := by
        intro q hq
        rcases mem_erase.mp hq with ⟨hqu, hqN⟩
        have hvq : G.Adj v q := (mem_neighborFinset G v q).mp hqN
        have huq : G.Adj u q := by by_contra hnu; exact hqu (hnoq q hvq hnu)
        exact mem_erase.mpr ⟨hvq.ne.symm, (mem_neighborFinset G u q).mpr huq⟩
      have hle := card_le_card hsub
      have h1 := card_erase_add_one ((mem_neighborFinset G v u).mpr huv.symm)
      have h2 := card_erase_add_one ((mem_neighborFinset G u v).mpr huv)
      rw [card_neighborFinset_eq_degree, ← gDeg_eq] at h1 h2
      omega
    have hG_le : G.induce {z : V | z ≠ u} ≤ (kelmans G u v).induce {z : V | z ≠ u} := by
      intro a b hab
      change G.Adj a.1 b.1 at hab
      change (kelmans G u v).Adj a.1 b.1
      by_cases hav : a.1 = v
      · rw [hav] at hab ⊢
        exact (kelmans_adj_v b.2 hab.ne.symm).mpr (Or.inl hab)
      · by_cases hbv : b.1 = v
        · rw [hbv] at hab ⊢
          exact ((kelmans_adj_v a.2 hab.ne).mpr (Or.inl hab.symm)).symm
        · exact (kelmans_adj_other a.2 hav b.2 hbv).mpr hab
    exact kelmans_contradiction_of_del_u_twoConn ctx hxy_adj hux huy hnonfeas huv
      ⟨w, huw, hnadj, hvw_ne.symm⟩ hq_ex (hGu2.mono hG_le)
private lemma claim3_subcaseB1 [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y u : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hnonfeas : gDeg G u < k)
    {S : Finset {v : V // v ≠ u}} {c : {v : V // v ≠ u}}
    (heb : IsEndBlock (G.induce {v : V | v ≠ u}) S c)
    (hcase : (∃ z ∈ insert c S, ¬ G.Adj u z.1) ∨ 2 ≤ S.card) : False := by
  classical
  let H := G.induce {v : V | v ≠ u}
  have hHconn : H.Connected := ctx.h2.2 u
  have hex_other : ∃ p : {v : V // v ≠ u}, p ∉ insert c S ∧ G.Adj u p.1 := by
    have hnot_all : ∃ w : {v : V // v ≠ u}, w ≠ c ∧ w ∉ S := by
      by_contra hall; push Not at hall
      apply heb.1
      have hS_eq : ∀ w : {v : V // v ≠ u}, w ≠ c → w ∈ S := hall
      obtain ⟨s0, hs0⟩ := heb.2.1.1
      have hs0c : s0 ≠ c := fun h => heb.2.1.2.1 (h ▸ hs0)
      refine mk_connected ⟨⟨s0, hs0c⟩⟩ fun a b => ?_
      obtain ⟨p⟩ := heb.2.1.2.2.2 ⟨a.1, hS_eq a.1 a.2⟩ ⟨b.1, hS_eq b.1 b.2⟩
      let f : {z : {v : V // v ≠ u} // z ∈ (S : Set _)} → {z : {v : V // v ≠ u} // z ≠ c} :=
        fun z => ⟨z.1, fun h => heb.2.1.2.1 (h ▸ z.2)⟩
      exact ⟨p.map ⟨f, fun h => h⟩⟩
    obtain ⟨w0, hw0c, hw0S⟩ := hnot_all
    let S0 := compWithout H c w0
    have hS0_disj : Disjoint S0 S := by
      rw [Finset.disjoint_left]
      intro z hz0 hzS
      have hSeq := compWithout_eq_of_mem heb.2.1 hzS
      have hS0eq := compWithout_eq_of_mem (isCompWithout_compWithout (H := H) hw0c) hz0
      have : w0 ∈ S := by rw [hSeq, ← hS0eq]; exact self_mem_compWithout hw0c
      exact hw0S this
    obtain ⟨c', S', hS'sub, heb'⟩ := exists_endBlock_subset heb.1 (isCompWithout_compWithout (H := H) hw0c)
    obtain ⟨p, hpS', hup⟩ := twoConn_del_endBlock_adj ctx.h2 u heb'
    have hpS0 : p ∈ S0 := hS'sub hpS'
    have hpc : p ≠ c := fun h => not_mem_compWithout_cut hw0c (h ▸ hpS0)
    have hpS : p ∉ S := Finset.disjoint_left.mp hS0_disj hpS0
    exact ⟨p, by simp [hpc, hpS], hup⟩
  have hno_edge_out : ∀ v ∈ S, ∀ p : {w : V // w ≠ u}, p ∉ insert c S → ¬ G.Adj v.1 p.1 := by
    intro v hvS p hp hadj
    have hpc : p ≠ c := fun h => hp (h ▸ miS ..)
    have hpS : p ∈ S := heb.2.1.2.2.1 v hvS p hpc hadj
    exact hp (miM hpS)
  by_cases hnot_sub : ∃ z ∈ insert c S, ¬ G.Adj u z.1
  ·
    have hvq_ex : ∃ v ∈ S, G.Adj u v.1 ∧ ∃ q : {w : V // w ≠ u}, G.Adj v.1 q.1 ∧ ¬ G.Adj u q.1 := by
      by_cases hallS : ∀ s ∈ S, G.Adj u s.1
      · obtain ⟨z, hz, hnu⟩ := hnot_sub
        have hzc : z = c := by
          rcases mem_insert.mp hz with rfl | hzS
          · rfl
          · exact absurd (hallS z hzS) hnu
        obtain ⟨v, hvS, hvc⟩ := exists_adj_cut_of_compWithout hHconn heb.2.1
        exact ⟨v, hvS, hallS v hvS, c, hvc, hzc ▸ hnu⟩
      · push Not at hallS
        obtain ⟨q0, hq0S, hnq0⟩ := hallS
        obtain ⟨v0, hv0S, huv0⟩ := twoConn_del_endBlock_adj ctx.h2 u heb
        obtain ⟨p⟩ := heb.2.1.2.2.2 ⟨v0, hv0S⟩ ⟨q0, hq0S⟩
        have hstep : ∀ {a b : {z : {w : V // w ≠ u} // z ∈ (S : Set {w : V // w ≠ u})}}
            (r : (H.induce (S : Set {w : V // w ≠ u})).Walk a b),
            G.Adj u a.1.1 → ¬ G.Adj u b.1.1 →
            ∃ v ∈ S, G.Adj u v.1 ∧ ∃ q : {w : V // w ≠ u}, G.Adj v.1 q.1 ∧ ¬ G.Adj u q.1 := by
          intro a b r
          induction r with
          | nil => intro ha hna; exact absurd ha hna
          | @cons x1 x2 _ h12 _ ih =>
            intro hx1 hnb
            by_cases hx2 : G.Adj u x2.1.1
            · exact ih hx2 hnb
            · exact ⟨x1.1, x1.2, hx1, x2.1, h12, hx2⟩
        exact hstep p huv0 hnq0
    obtain ⟨v, hvS, huv, q, hvq, hnuq⟩ := hvq_ex
    obtain ⟨p, hp_out, hup⟩ := hex_other
    have hnvp : ¬ G.Adj v.1 p.1 := hno_edge_out v hvS p hp_out
    have hpv : p.1 ≠ v.1 := fun h => hp_out (miM (se h ▸ hvS))
    have hHcard3 : 3 ≤ Fintype.card {w : V // w ≠ u} := by
      have hFpos : 0 < (feasSet G x y k).card := by have := ctx.h2.1; have := ctx.hcard; have := ctx.hdeg; omega
      obtain ⟨f0, hf0⟩ := card_pos.mp hFpos
      have hdf0 : k ≤ G.degree f0 := by rw [← gDeg_eq]; exact (mem_feasSet_iff.mp hf0).2.2
      have hlt : G.degree f0 < Fintype.card V := G.degree_lt_card_verts f0
      rw [card_subtype_ne]; omega
    have hH_le : H ≤ (kelmans G u v.1).induce {w : V | w ≠ u} := by
      intro a b hab
      change G.Adj a.1 b.1 at hab
      change (kelmans G u v.1).Adj a.1 b.1
      by_cases hav : a.1 = v.1
      · rw [hav] at hab ⊢; exact (kelmans_adj_v b.2 hab.ne.symm).mpr (Or.inl hab)
      · by_cases hbv : b.1 = v.1
        · rw [hbv] at hab ⊢; exact ((kelmans_adj_v a.2 hab.ne).mpr (Or.inl hab.symm)).symm
        · exact (kelmans_adj_other a.2 hav b.2 hbv).mpr hab
    have hG'u2 : IsTwoConn ((kelmans G u v.1).induce {w : V | w ≠ u}) := by
      refine isTwoConn_add_edges_to_endBlocks hHcard3 hHconn hH_le (heb.not_cutVertex hHconn hvS) ?_
      intro S1 c1 heb1 hvS1
      obtain ⟨w, hwS1, huw⟩ := twoConn_del_endBlock_adj ctx.h2 u heb1
      have hwv : w.1 ≠ v.1 := fun h => hvS1 (se h ▸ hwS1)
      exact ⟨w, hwS1, (kelmans_adj_v w.2 hwv).mpr (Or.inr huw)⟩
    exact kelmans_contradiction_of_del_u_twoConn ctx hxy_adj hux huy hnonfeas huv
      ⟨p.1, hup, hnvp, hpv⟩ ⟨q.1, hvq, hnuq, q.2⟩ hG'u2
  ·
    push Not at hnot_sub
    have hS2 : 2 ≤ S.card := hcase.resolve_left (fun ⟨z, hz, hnu⟩ => hnu (hnot_sub z hz))
    obtain ⟨v, hvS⟩ := heb.2.1.1
    have huv : G.Adj u v.1 := hnot_sub v (miM hvS)
    have hdv_lt_du : gDeg G v.1 < gDeg G u := by
      rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree,
        ← card_neighborFinset_eq_degree]
      obtain ⟨p, hp_out, hup⟩ := hex_other
      let Bval : Finset V := (insert c S).map vEmb
      have hNv_sub : (G.neighborFinset v.1).erase u ⊆ Bval.erase v.1 := by
        intro z hz
        rcases mem_erase.mp hz with ⟨hzu, hzN⟩
        have hvz : G.Adj v.1 z := (mem_neighborFinset G v.1 z).mp hzN
        refine mem_erase.mpr ⟨hvz.ne.symm, ?_⟩
        by_contra hnotB
        have hz_not : (⟨z, hzu⟩ : {w : V // w ≠ u}) ∉ insert c S := fun h =>
          hnotB (mem_map.mpr ⟨⟨z, hzu⟩, h, rfl⟩)
        exact hno_edge_out v hvS ⟨z, hzu⟩ hz_not hvz
      have hBval_sub : insert p.1 Bval ⊆ G.neighborFinset u := by
        intro z hz
        rw [mem_neighborFinset]
        rcases mem_insert.mp hz with rfl | hzB
        · exact hup
        · obtain ⟨z', hz', rfl⟩ := mem_map.mp hzB
          exact hnot_sub z' hz'
      have hp_notB : p.1 ∉ Bval := fun h => by
        obtain ⟨z', hz', hz'eq⟩ := mem_map.mp h
        have hz'val : z'.1 = p.1 := hz'eq
        exact hp_out (se hz'val ▸ hz')
      have hv_inB : v.1 ∈ Bval := mem_map.mpr ⟨v, miM hvS, rfl⟩
      have h1 := card_erase_add_one ((mem_neighborFinset G v.1 u).mpr huv.symm)
      have h2 := card_le_card hNv_sub
      have h3 := card_erase_add_one hv_inB
      have h4 := card_le_card hBval_sub
      rw [card_insert_of_notMem hp_notB] at h4
      omega
    let G' := delEdge G u v.1
    have hG'u_eq : G'.induce {w : V | w ≠ u} = H := by
      ext a b; dsimp only [G', H]; simp only [induce_adj, delEdge_adj_iff]
      have ha : a.1 ≠ u := a.2; have hb : b.1 ≠ u := b.2; simp [ha, hb]
    have hv'_ex : ∃ v' ∈ S, v' ≠ v := by
      have hpos : 0 < (S.erase v).card := by rw [card_erase_of_mem hvS]; omega
      obtain ⟨v', hv'⟩ := card_pos.mp hpos
      exact ⟨v', (mem_erase.mp hv').2, (mem_erase.mp hv').1⟩
    obtain ⟨v', hv'S, hv'ne⟩ := hv'_ex
    have hSadj_card2 : 2 ≤ (univ.filter fun w : {z : V // z ≠ u} => G'.Adj u w.1).card := by
      have hsub : ({c, v'} : Finset {z : V // z ≠ u}) ⊆
          univ.filter fun w : {z : V // z ≠ u} => G'.Adj u w.1 := by
        intro z hz
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_insert.mp hz with hzc | hz'
        · rw [hzc]
          have hcv : c.1 ≠ v.1 := fun h => heb.2.1.2.1 (se h ▸ hvS)
          exact ⟨hnot_sub c (miS ..), fun ⟨_, h2⟩ => hcv h2, fun ⟨h1, _⟩ => v.2 h1.symm⟩
        · rw [mem_singleton.mp hz']
          have hv'v : v'.1 ≠ v.1 := fun h => hv'ne (se h)
          exact ⟨hnot_sub v' (miM hv'S), fun ⟨_, h2⟩ => hv'v h2, fun ⟨h1, _⟩ => v.2 h1.symm⟩
      have hcv' : c ≠ v' := fun h => heb.2.1.2.1 (h ▸ hv'S)
      have := card_le_card hsub; rw [card_pair hcv'] at this; exact this
    have hHcard2 : 2 ≤ Fintype.card {w : V // w ≠ u} := by rw [card_subtype_ne]; have := ctx.h2.1; omega
    have h2' : IsTwoConn G' := by
      refine isTwoConn_of_addApex_del G' u ?_
      rw [hG'u_eq]
      refine isTwoConn_addApex_to_endBlocks hHcard2 hHconn hSadj_card2 ?_
      intro S1 c1 heb1
      by_cases hvS1 : v ∈ S1
      ·
        have hc1_notS : c1 ∉ S := fun hc1S => heb1.1 (not_not.mp (heb.not_cutVertex hHconn hc1S))
        obtain ⟨p⟩ := heb.2.1.2.2.2 ⟨v, hvS⟩ ⟨v', hv'S⟩
        obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
        have hL : IsSimplePath H v v' (Lp.map Subtype.val) :=
          hLp.map Subtype.val svi (fun _ _ h => h)
        have hvc1 : v ≠ c1 := fun h => hc1_notS (h ▸ hvS)
        have hv'c1 : v' ≠ c1 := fun h => hc1_notS (h ▸ hv'S)
        have hr : (H.induce {z | z ≠ c1}).Reachable ⟨v, hvc1⟩ ⟨v', hv'c1⟩ :=
          reachable_induce_of_isSimplePath hL fun z hz hzc1 => by
            obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
            exact hc1_notS (hzc1 ▸ w.2)
        have hv'S1 : v' ∈ S1 := by
          rw [compWithout_eq_of_mem heb1.2.1 hvS1]
          exact (mem_compWithout_iff hvc1).mpr ⟨hv'c1, hr⟩
        refine ⟨v', hv'S1, mem_filter.mpr ⟨mem_univ _,
          hnot_sub v' (miM hv'S),
          fun ⟨_, h2⟩ => hv'ne (se h2), fun ⟨h1, _⟩ => v.2 h1.symm⟩⟩
      · obtain ⟨w, hwS1, huw⟩ := twoConn_del_endBlock_adj ctx.h2 u heb1
        have hwv : w.1 ≠ v.1 := fun h => hvS1 (se h ▸ hwS1)
        exact ⟨w, hwS1, mem_filter.mpr ⟨mem_univ _, huw,
          fun ⟨_, h2⟩ => hwv h2, fun ⟨h1, _⟩ => v.2 h1.symm⟩⟩
    have hneq_xy : ¬ ((u = x ∧ v.1 = y) ∨ (u = y ∧ v.1 = x)) := fun h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hux h1; exact huy h1
    have he' : doubleEdgesOffXY G' x y < doubleEdgesOffXY G x y :=
      delEdge_doubleEdgesOffXY_lt huv hneq_xy
    have hsub : feasSet G x y k ⊆ feasSet G' x y k := by
      intro w hw
      rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
      have hwu : w ≠ u := fun h => by subst h; omega
      have hwv : w ≠ v.1 := fun h => by subst h; omega
      refine mem_feasSet_iff.mpr ⟨hwx, hwy, ?_⟩
      rw [gDeg_eq, ← card_neighborFinset_eq_degree,
        delEdge_neighborFinset_other hwu hwv, card_neighborFinset_eq_degree, ← gDeg_eq]
      exact hdw
    have hdeg' : n - 1 ≤ 2 * (feasSet G' x y k).card :=
      le_trans ctx.hdeg (Nat.mul_le_mul_left 2 (card_le_card hsub))
    obtain ⟨L, hL, hlen⟩ := ctx.ih_e G' ctx.hxy h2' ctx.hcard he' hdeg'
    have := ctx.hno L (hL.mono delEdge_le)
    omega
private lemma claim3_subcaseB2 [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y u : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hnonfeas : gDeg G u < k)
    (hsep : IsSeparable (G.induce {v : V | v ≠ u}))
    (hall2 : ∀ (S : Finset {v : V // v ≠ u}) (c : {v : V // v ≠ u}),
      IsEndBlock (G.induce {v : V | v ≠ u}) S c →
      S.card = 1 ∧ ∀ z ∈ insert c S, G.Adj u z.1) : False := by
  classical
  let H := G.induce {v : V | v ≠ u}
  have hHconn : H.Connected := hsep.1
  have hnotStar : ¬ ∃ c : {v : V // v ≠ u}, ∀ w : {v : V // v ≠ u}, w ≠ c → H.degree w = 1 := by
    rintro ⟨c, hc⟩
    have hxy_hits : x = c.1 ∨ y = c.1 := by
      by_contra hnot; push Not at hnot
      have hxc : (⟨x, hux.symm⟩ : {v : V // v ≠ u}) ≠ c := fun h => hnot.1 (congrArg Subtype.val h)
      have hyc : (⟨y, huy.symm⟩ : {v : V // v ≠ u}) ≠ c := fun h => hnot.2 (congrArg Subtype.val h)
      have hdx1 : H.degree ⟨x, hux.symm⟩ = 1 := hc ⟨x, hux.symm⟩ hxc
      have hdy1 : H.degree ⟨y, huy.symm⟩ = 1 := hc ⟨y, huy.symm⟩ hyc
      have hNx : H.neighborFinset ⟨x, hux.symm⟩ = {⟨y, huy.symm⟩} := by
        have h1 : (H.neighborFinset ⟨x, hux.symm⟩).card = 1 := by
          rw [card_neighborFinset_eq_degree]; exact hdx1
        obtain ⟨a, ha⟩ := card_eq_one.mp h1
        have hy_in : ⟨y, huy.symm⟩ ∈ H.neighborFinset ⟨x, hux.symm⟩ :=
          (mem_neighborFinset H _ _).mpr hxy_adj
        rw [ha, mem_singleton] at hy_in; rw [ha, hy_in]
      have hNy : H.neighborFinset ⟨y, huy.symm⟩ = {⟨x, hux.symm⟩} := by
        have h1 : (H.neighborFinset ⟨y, huy.symm⟩).card = 1 := by
          rw [card_neighborFinset_eq_degree]; exact hdy1
        obtain ⟨a, ha⟩ := card_eq_one.mp h1
        have hx_in : ⟨x, hux.symm⟩ ∈ H.neighborFinset ⟨y, huy.symm⟩ :=
          (mem_neighborFinset H _ _).mpr hxy_adj.symm
        rw [ha, mem_singleton] at hx_in; rw [ha, hx_in]
      obtain ⟨p⟩ := hHconn ⟨x, hux.symm⟩ c
      have hstay : ∀ {a b : {v : V // v ≠ u}} (q : H.Walk a b),
          (a = ⟨x, hux.symm⟩ ∨ a = ⟨y, huy.symm⟩) → (b = ⟨x, hux.symm⟩ ∨ b = ⟨y, huy.symm⟩) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a1 a2 _ h12 _ ih =>
          rintro (ha1 | ha1)
          · have h2 : a2 ∈ H.neighborFinset ⟨x, hux.symm⟩ := (mem_neighborFinset H _ _).mpr (ha1 ▸ h12)
            rw [hNx, mem_singleton] at h2; exact ih (Or.inr h2)
          · have h2 : a2 ∈ H.neighborFinset ⟨y, huy.symm⟩ := (mem_neighborFinset H _ _).mpr (ha1 ▸ h12)
            rw [hNy, mem_singleton] at h2; exact ih (Or.inl h2)
      rcases hstay p (Or.inl rfl) with h1 | h2
      · exact hxc h1.symm
      · exact hyc h2.symm
    have hF0 : (feasSet G x y k).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
      have hwu : w ≠ u := fun h => by subst h; omega
      have hwc : (⟨w, hwu⟩ : {v : V // v ≠ u}) ≠ c := fun h => by
        have hval : w = c.1 := congrArg Subtype.val h
        rcases hxy_hits with hxc | hyc
        · exact hwx (hval.trans hxc.symm)
        · exact hwy (hval.trans hyc.symm)
      have hdegH : gDeg H ⟨w, hwu⟩ = 1 := by rw [gDeg_eq]; exact hc ⟨w, hwu⟩ hwc
      have hdel := gDeg_del_vertex_ge G hwu
      dsimp only [H] at hdegH; omega
    have := ctx.h2.1; have := ctx.hcard; have := ctx.hdeg; omega
  obtain ⟨v, hvCut, hLv_ne, hLv_nb, hC_card2, hC_conn, hEB_core⟩ :=
    exists_cutVertex_one_nontrivial_comp hsep hnotStar (fun S c heb => (hall2 S c heb).1)
  let Lv : Finset ↑{v : V | v ≠ u} := univ.filter fun w => H.Adj v w ∧ H.degree w = 1
  let C : Finset ↑{v : V | v ≠ u} := univ \ insert v Lv
  change 2 ≤ C.card at hC_card2
  have hLv_eb : ∀ w ∈ Lv, IsEndBlock H {w} v := by
    intro w hw
    have hwv : w ≠ v := (mem_filter.mp hw).2.1.ne.symm
    have hnb := hLv_nb w hw
    refine ⟨hvCut, ⟨Finset.singleton_nonempty w, by simp [hwv.symm], ?_, ?_⟩, ?_⟩
    · intro a ha b hbv hab
      rw [mem_singleton.mp ha] at hab
      have hb_in : b ∈ H.neighborFinset w := (mem_neighborFinset H w b).mpr hab
      rw [hnb, mem_singleton] at hb_in
      exact absurd hb_in hbv
    · exact mk_connected ⟨⟨w, mem_singleton_self w⟩⟩ fun a b => by
        have ha : a.1 = w := mem_singleton.mp a.2
        have hb : b.1 = w := mem_singleton.mp b.2
        exact (se (ha.trans hb.symm) : a = b) ▸ Reachable.refl _
    · intro d hd a ha had _
      rw [mem_singleton.mp hd, mem_singleton.mp ha] at had
      exact absurd rfl had
  obtain ⟨w0, hw0Lv⟩ := hLv_ne
  have huv : G.Adj u v.1 := (hall2 {w0} v (hLv_eb w0 hw0Lv)).2 v (miS ..)
  have huLv : ∀ w ∈ Lv, G.Adj u w.1 := fun w hw =>
    (hall2 {w} v (hLv_eb w hw)).2 w (miM (mem_singleton_self w))
  have hp_ex : ∃ p ∈ C, G.Adj u p.1 ∧ ¬ G.Adj v.1 p.1 := by
    obtain ⟨aC, haC⟩ := card_pos.mp (by omega : 0 < C.card)
    have haCv : aC ≠ v := fun h => (mem_sdiff.mp haC).2 (by simp [h])
    have hC_comp : IsCompWithout H v C := by
      refine ⟨⟨aC, haC⟩, fun h => (mem_sdiff.mp h).2 (miS ..), ?_, hC_conn⟩
      intro a ha b hbv hab
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
      rcases mem_insert.mp hmem with rfl | hbLv
      · exact hbv rfl
      · have ha_in : a ∈ H.neighborFinset b := (mem_neighborFinset H b a).mpr hab.symm
        rw [hLv_nb b hbLv, mem_singleton] at ha_in
        exact (mem_sdiff.mp ha).2 (ha_in ▸ miS ..)
    obtain ⟨c1, S1, hS1sub, heb1⟩ := exists_endBlock_subset hvCut hC_comp
    obtain ⟨p, hpEq⟩ := card_eq_one.mp (hall2 S1 c1 heb1).1
    have hpS1 : p ∈ S1 := by rw [hpEq]; exact mem_singleton_self p
    have hup : G.Adj u p.1 := (hall2 S1 c1 heb1).2 p (miM hpS1)
    have hNp : H.neighborFinset p = {c1} := by
      ext z; simp only [mem_neighborFinset, mem_singleton]
      constructor
      · intro hpz; by_contra hzc1
        have hzS1 : z ∈ S1 := heb1.2.1.2.2.1 p hpS1 z hzc1 hpz
        rw [hpEq, mem_singleton] at hzS1; exact H.loopless.irrefl p (hzS1 ▸ hpz)
      · rintro rfl
        obtain ⟨w', hw'S1, hw'c1⟩ := exists_adj_cut_of_compWithout hHconn heb1.2.1
        rw [hpEq, mem_singleton] at hw'S1; exact hw'S1 ▸ hw'c1
    have hc1v : c1 ≠ v := by
      intro hc1eq
      have hvp : H.Adj v p := by
        have hc1_in : c1 ∈ H.neighborFinset p := by rw [hNp]; exact mem_singleton_self c1
        exact (hc1eq ▸ (mem_neighborFinset H p c1).mp hc1_in).symm
      have hdp1 : H.degree p = 1 := by
        rw [← card_neighborFinset_eq_degree, hNp, card_singleton]
      exact (mem_sdiff.mp (hS1sub hpS1)).2
        (miM (mem_filter.mpr ⟨mem_univ _, hvp, hdp1⟩))
    have hnvp : ¬ G.Adj v.1 p.1 := fun hvp => by
      have hv_in : v ∈ H.neighborFinset p := (mem_neighborFinset H p v).mpr hvp.symm
      rw [hNp, mem_singleton] at hv_in
      exact hc1v hv_in.symm
    exact ⟨p, hS1sub hpS1, hup, hnvp⟩
  obtain ⟨p, hpC, hup, hnvp⟩ := hp_ex
  have hv_feas : v.1 ∈ feasSet G x y k := by
    by_contra hnf
    let G' := delEdge G u v.1
    have hG'u_eq : G'.induce {w : V | w ≠ u} = H := by
      ext a b; dsimp only [G', H]; simp only [induce_adj, delEdge_adj_iff]
      have ha : a.1 ≠ u := a.2; have hb : b.1 ≠ u := b.2; simp [ha, hb]
    have hHcard2 : 2 ≤ Fintype.card {w : V // w ≠ u} := by rw [card_subtype_ne]; have := ctx.h2.1; omega
    have hSadj_card2 : 2 ≤ (univ.filter fun w : {z : V // z ≠ u} => G'.Adj u w.1).card := by
      have hw0v : w0 ≠ v := (mem_filter.mp hw0Lv).2.1.ne.symm
      have hpv : p ≠ v := fun h => (mem_sdiff.mp hpC).2 (h ▸ miS ..)
      have hw0p : w0 ≠ p := fun h => (mem_sdiff.mp hpC).2 (miM (h ▸ hw0Lv))
      have hsub : ({w0, p} : Finset {z : V // z ≠ u}) ⊆
          univ.filter fun w : {z : V // z ≠ u} => G'.Adj u w.1 := by
        intro z hz; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_insert.mp hz with hzw0 | hz'
        · rw [hzw0]
          exact ⟨huLv w0 hw0Lv, fun ⟨_, h2⟩ => hw0v (se h2), fun ⟨h1, _⟩ => v.2 h1.symm⟩
        · rw [mem_singleton.mp hz']
          exact ⟨hup, fun ⟨_, h2⟩ => hpv (se h2), fun ⟨h1, _⟩ => v.2 h1.symm⟩
      have := card_le_card hsub; rw [card_pair hw0p] at this; exact this
    have h2' : IsTwoConn G' := by
      refine isTwoConn_of_addApex_del G' u ?_
      rw [hG'u_eq]
      refine isTwoConn_addApex_to_endBlocks hHcard2 hHconn hSadj_card2 ?_
      intro S1 c1 heb1
      obtain ⟨w, hwS1, huw⟩ := twoConn_del_endBlock_adj ctx.h2 u heb1
      have hwv : w.1 ≠ v.1 := fun h => heb1.not_cutVertex hHconn hwS1 (se h ▸ hvCut)
      exact ⟨w, hwS1, mem_filter.mpr ⟨mem_univ _, huw,
        fun ⟨_, h2⟩ => hwv h2, fun ⟨h1, _⟩ => v.2 h1.symm⟩⟩
    have hneq_xy : ¬ ((u = x ∧ v.1 = y) ∨ (u = y ∧ v.1 = x)) := fun h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hux h1; exact huy h1
    have he' : doubleEdgesOffXY G' x y < doubleEdgesOffXY G x y :=
      delEdge_doubleEdgesOffXY_lt huv hneq_xy
    have hsub : feasSet G x y k ⊆ feasSet G' x y k := by
      intro w hw
      rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
      have hwu : w ≠ u := fun h => by subst h; omega
      have hwv : w ≠ v.1 := fun h => hnf (h ▸ hw)
      refine mem_feasSet_iff.mpr ⟨hwx, hwy, ?_⟩
      rw [gDeg_eq, ← card_neighborFinset_eq_degree,
        delEdge_neighborFinset_other hwu hwv, card_neighborFinset_eq_degree, ← gDeg_eq]
      exact hdw
    have hdeg' : n - 1 ≤ 2 * (feasSet G' x y k).card :=
      le_trans ctx.hdeg (Nat.mul_le_mul_left 2 (card_le_card hsub))
    obtain ⟨L, hL, hlen⟩ := ctx.ih_e G' ctx.hxy h2' ctx.hcard he' hdeg'
    have := ctx.hno L (hL.mono delEdge_le)
    omega
  have hv_f := mem_feasSet_iff.mp hv_feas
  have hLv_nbG : ∀ w ∈ Lv, G.neighborFinset w.1 = {u, v.1} := by
    intro w hw
    ext z; simp only [mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · intro hwz
      by_cases hzu : z = u
      · exact Or.inl hzu
      · have hz_in : ⟨z, hzu⟩ ∈ H.neighborFinset w := (mem_neighborFinset H w ⟨z, hzu⟩).mpr hwz
        rw [hLv_nb w hw, mem_singleton] at hz_in
        exact Or.inr (congrArg Subtype.val hz_in)
    · rintro (rfl | rfl)
      · exact (huLv w hw).symm
      · exact (mem_filter.mp hw).2.1.symm
  have hLv_not_xy : ∀ w ∈ Lv, w.1 ≠ x ∧ w.1 ≠ y := by
    intro w hw
    constructor
    · rintro rfl
      have hy_in : y ∈ G.neighborFinset w.1 := (mem_neighborFinset G w.1 y).mpr hxy_adj
      rw [hLv_nbG w hw] at hy_in
      rcases mem_insert.mp hy_in with hyu | hyv
      · exact huy hyu.symm
      · exact hv_f.2.1 (mem_singleton.mp hyv).symm
    · rintro rfl
      have hx_in : x ∈ G.neighborFinset w.1 := (mem_neighborFinset G w.1 x).mpr hxy_adj.symm
      rw [hLv_nbG w hw] at hx_in
      rcases mem_insert.mp hx_in with hxu | hxv
      · exact hux hxu.symm
      · exact hv_f.1 (mem_singleton.mp hxv).symm
  have hLv_nonfeas : ∀ w ∈ Lv, gDeg G w.1 < k := by
    intro w hw
    rw [gDeg_eq, ← card_neighborFinset_eq_degree, hLv_nbG w hw,
      card_pair huv.ne]; omega
  let G' := kelmans G u v.1
  have hq_ex : ∃ q : V, G.Adj v.1 q ∧ ¬ G.Adj u q ∧ q ≠ u := by
    by_contra hnoq; push Not at hnoq
    have hsub : (G.neighborFinset v.1).erase u ⊆ (G.neighborFinset u).erase v.1 := by
      intro q hq
      rcases mem_erase.mp hq with ⟨hqu, hqN⟩
      have hvq : G.Adj v.1 q := (mem_neighborFinset G v.1 q).mp hqN
      have huq : G.Adj u q := by by_contra hnu; exact hqu (hnoq q hvq hnu)
      exact mem_erase.mpr ⟨hvq.ne.symm, (mem_neighborFinset G u q).mpr huq⟩
    have hle := card_le_card hsub
    have h1 := card_erase_add_one ((mem_neighborFinset G v.1 u).mpr huv.symm)
    have h2 := card_erase_add_one ((mem_neighborFinset G u v.1).mpr huv)
    rw [card_neighborFinset_eq_degree, ← gDeg_eq] at h1 h2
    omega
  let CoreH : Finset ↑{v : V | v ≠ u} := insert v C
  let CoreV : Finset V := CoreH.map vEmb
  have hv_notC : v ∉ C := fun h => (mem_sdiff.mp h).2 (miS ..)
  have hCoreH_card3 : 3 ≤ Fintype.card {z : ↑{v : V | v ≠ u} // z ∈ (CoreH : Set ↑{v : V | v ≠ u})} := by
    rw [card_coe_finset, card_insert_of_notMem hv_notC]; omega
  have hHcore_conn : (H.induce (CoreH : Set ↑{v : V | v ≠ u})).Connected := by
    obtain ⟨aC, haC⟩ := card_pos.mp (by omega : 0 < C.card)
    have hC_comp : IsCompWithout H v C := by
      refine ⟨⟨aC, haC⟩, hv_notC, ?_, hC_conn⟩
      intro a ha b hbv hab
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
      rcases mem_insert.mp hmem with rfl | hbLv
      · exact hbv rfl
      · have ha_in : a ∈ H.neighborFinset b := (mem_neighborFinset H b a).mpr hab.symm
        rw [hLv_nb b hbLv, mem_singleton] at ha_in
        exact (mem_sdiff.mp ha).2 (ha_in ▸ miS ..)
    obtain ⟨wC, hwCC, hwCv⟩ := exists_adj_cut_of_compWithout hHconn hC_comp
    let vCore : {z : ↑{v : V | v ≠ u} // z ∈ (CoreH : Set ↑{v : V | v ≠ u})} := ⟨v, miS ..⟩
    have reach_v : ∀ a : {z : ↑{v : V | v ≠ u} // z ∈ (CoreH : Set ↑{v : V | v ≠ u})},
        (H.induce (CoreH : Set ↑{v : V | v ≠ u})).Reachable a vCore := by
      intro a
      rcases mem_insert.mp a.2 with ha | haC'
      · exact (se ha : a = vCore) ▸ Reachable.refl _
      · obtain ⟨r⟩ := hC_conn ⟨a.1, haC'⟩ ⟨wC, hwCC⟩
        let f : {z : ↑{v : V | v ≠ u} // z ∈ (C : Set ↑{v : V | v ≠ u})} →
            {z : ↑{v : V | v ≠ u} // z ∈ (CoreH : Set ↑{v : V | v ≠ u})} :=
          fun z => ⟨z.1, miM z.2⟩
        have hr1 : (H.induce (CoreH : Set ↑{v : V | v ≠ u})).Reachable a (f ⟨wC, hwCC⟩) := ⟨r.map ⟨f, fun h => h⟩⟩
        have hadj : (H.induce (CoreH : Set ↑{v : V | v ≠ u})).Adj (f ⟨wC, hwCC⟩) vCore := hwCv
        exact hr1.trans hadj.reachable
    exact mk_connected ⟨vCore⟩ fun a b => (reach_v a).trans (reach_v b).symm
  have hv_notCut_core : ¬ IsCutVertex (H.induce (CoreH : Set ↑{v : V | v ≠ u})) ⟨v, miS ..⟩ := by
    intro hcut; apply hcut
    obtain ⟨aC, haC⟩ := card_pos.mp (by omega : 0 < C.card)
    let vCore : {w : ↑{t : V | t ≠ u} // w ∈ (CoreH : Set ↑{t : V | t ≠ u})} := ⟨v, miS ..⟩
    have hne : Nonempty {z : {w : ↑{t : V | t ≠ u} // w ∈ (CoreH : Set ↑{t : V | t ≠ u})} // z ≠ vCore} :=
      ⟨⟨⟨aC, miM haC⟩, fun h => by
        have h1 : aC = v := congrArg Subtype.val h
        exact hv_notC (h1 ▸ haC)⟩⟩
    refine mk_connected hne fun a b => ?_
    have haC' : a.1.1 ∈ C := (mem_insert.mp a.1.2).resolve_left (fun h => a.2 (se h))
    have hbC' : b.1.1 ∈ C := (mem_insert.mp b.1.2).resolve_left (fun h => b.2 (se h))
    obtain ⟨r⟩ := hC_conn ⟨a.1.1, haC'⟩ ⟨b.1.1, hbC'⟩
    let f : {z : ↑{t : V | t ≠ u} // z ∈ (C : Set ↑{t : V | t ≠ u})} →
        {z : {w : ↑{t : V | t ≠ u} // w ∈ (CoreH : Set ↑{t : V | t ≠ u})} // z ≠ vCore} :=
      fun z => ⟨⟨z.1, miM z.2⟩, fun h => by
        have h1 : z.1 = v := congrArg Subtype.val h
        exact hv_notC (h1 ▸ z.2)⟩
    exact ⟨(r.map ⟨f, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
  have hG'core_2conn : IsTwoConn (G'.induce (CoreV : Set V)) := by
    let eCore : {z : ↑{t : V | t ≠ u} // z ∈ (CoreH : Set ↑{t : V | t ≠ u})} ≃ {z : V // z ∈ (CoreV : Set V)} :=
      { toFun := fun z => ⟨z.1.1, mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
        invFun := fun z =>
          let h := mem_map.mp z.2
          ⟨h.choose, h.choose_spec.1⟩
        left_inv := fun z => by
          apply se; apply se
          have h := (mem_map.mp (mem_map.mpr ⟨z.1, z.2, rfl⟩ : z.1.1 ∈ CoreV)).choose_spec.2
          exact h
        right_inv := fun z => by
          apply se
          exact (mem_map.mp z.2).choose_spec.2 }
    let G'onCoreH : SimpleGraph {z : ↑{t : V | t ≠ u} // z ∈ (CoreH : Set ↑{t : V | t ≠ u})} :=
      (G'.induce (CoreV : Set V)).comap eCore
    have hHcore_le : H.induce (CoreH : Set ↑{t : V | t ≠ u}) ≤ G'onCoreH := by
      intro a b hab
      change G.Adj a.1.1 b.1.1 at hab
      change (kelmans G u v.1).Adj a.1.1 b.1.1
      by_cases hav : a.1.1 = v.1
      · rw [hav] at hab ⊢; exact (kelmans_adj_v b.1.2 hab.ne.symm).mpr (Or.inl hab)
      · by_cases hbv : b.1.1 = v.1
        · rw [hbv] at hab ⊢; exact ((kelmans_adj_v a.1.2 hab.ne).mpr (Or.inl hab.symm)).symm
        · exact (kelmans_adj_other a.1.2 hav b.1.2 hbv).mpr hab
    have h2_onH : IsTwoConn G'onCoreH := by
      refine isTwoConn_add_edges_to_endBlocks hCoreH_card3 hHcore_conn hHcore_le hv_notCut_core ?_
      intro S1 c1 heb1 hvS1
      have hebH := hEB_core S1 c1 heb1 hvS1
      obtain ⟨w, hwS1, huw⟩ := twoConn_del_endBlock_adj ctx.h2 u hebH
      obtain ⟨w', hw'S1, hw'eq⟩ := mem_map.mp hwS1
      have hw'val : w'.1 = w := hw'eq
      have hw'v : w'.1.1 ≠ v.1 := fun h => by
        have h1 : w' = ⟨v, miS ..⟩ := se (se h)
        exact hvS1 (h1 ▸ hw'S1)
      refine ⟨w', hw'S1, ?_⟩
      change (kelmans G u v.1).Adj v.1 w'.1.1
      exact (kelmans_adj_v w'.1.2 hw'v).mpr (Or.inr (hw'val ▸ huw))
    let gIso : G'onCoreH ≃g G'.induce (CoreV : Set V) :=
      { toEquiv := eCore, map_rel_iff' := fun {_ _} => Iff.rfl }
    exact isTwoConn_of_equiv gIso h2_onH
  by_cases hcomm : ∃ z ∈ C, G.Adj u z.1 ∧ G.Adj v.1 z.1
  ·
    obtain ⟨z0, hz0C, huz0, hvz0⟩ := hcomm
    have hu_notCore : u ∉ CoreV := fun h => by
      obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2 hw
    have hu_degCore : 2 ≤ (G'.neighborFinset u ∩ CoreV).card := by
      have hvCore : v.1 ∈ CoreV := mem_map.mpr ⟨v, miS .., rfl⟩
      have hzCore : z0.1 ∈ CoreV := mem_map.mpr ⟨z0, miM hz0C, rfl⟩
      have hvz0_ne : v.1 ≠ z0.1 := hvz0.ne
      have hsub : ({v.1, z0.1} : Finset V) ⊆ G'.neighborFinset u ∩ CoreV := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht'
        · exact mem_inter.mpr ⟨(mem_neighborFinset G' u v.1).mpr (kelmans_adj_uv huv), hvCore⟩
        · rw [mem_singleton.mp ht']
          exact mem_inter.mpr ⟨(mem_neighborFinset G' u z0.1).mpr
            ((kelmans_adj_u z0.2 hvz0_ne.symm).mpr ⟨huz0, hvz0⟩), hzCore⟩
      have := card_le_card hsub; rw [card_pair hvz0_ne] at this; exact this
    have h2_uCore : IsTwoConn (G'.induce ((insert u CoreV : Finset V) : Set V)) :=
      isTwoConn_insert_deg2 hG'core_2conn hu_notCore hu_degCore
    let LvV : Finset V := Lv.map vEmb
    have hfold : ∀ (T : Finset V), T ⊆ LvV →
        IsTwoConn (G'.induce ((T ∪ insert u CoreV : Finset V) : Set V)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact h2_uCore
      | @insert a T' haT' ih =>
        intro hsub
        have hT'sub : T' ⊆ LvV := (subset_insert a T').trans hsub
        have haLvV : a ∈ LvV := hsub (miS a T')
        obtain ⟨a', ha'Lv, ha'eq⟩ := mem_map.mp haLvV
        have ha'val : a'.1 = a := ha'eq
        have ha_not_uCore : a ∉ insert u CoreV := by
          intro hmem
          rcases mem_insert.mp hmem with rfl | haCore
          · exact a'.2 ha'val
          · obtain ⟨b, hbCore, hbeq⟩ := mem_map.mp haCore
            have hb_eq : b = a' := se (hbeq.trans ha'val.symm)
            rw [hb_eq] at hbCore
            rcases mem_insert.mp hbCore with h1 | h2
            · exact (mem_filter.mp ha'Lv).2.1.ne.symm h1
            · exact (mem_sdiff.mp h2).2 (miM ha'Lv)
        have ha_not : a ∉ T' ∪ insert u CoreV := by
          simp only [mem_union, not_or]; exact ⟨haT', ha_not_uCore⟩
        have ha_deg : 2 ≤ (G'.neighborFinset a ∩ (T' ∪ insert u CoreV)).card := by
          have hua : G'.Adj a u := by
            have h1 : G.Adj u a := ha'val ▸ huLv a' ha'Lv
            have h2 : G.Adj v.1 a := ha'val ▸ (mem_filter.mp ha'Lv).2.1
            exact ((kelmans_adj_u h1.ne.symm h2.ne.symm).mpr ⟨h1, h2⟩).symm
          have hva : G'.Adj a v.1 := by
            have h2 : G.Adj v.1 a := ha'val ▸ (mem_filter.mp ha'Lv).2.1
            exact ((kelmans_adj_v (ha'val ▸ a'.2) h2.ne.symm).mpr (Or.inl h2)).symm
          have hsub_uv : ({u, v.1} : Finset V) ⊆ G'.neighborFinset a ∩ (T' ∪ insert u CoreV) := by
            intro t ht
            rcases mem_insert.mp ht with ht1 | ht'
            · rw [ht1]
              exact mem_inter.mpr ⟨(mem_neighborFinset G' a u).mpr hua,
                mem_union_right _ (miS ..)⟩
            · rw [mem_singleton.mp ht']
              exact mem_inter.mpr ⟨(mem_neighborFinset G' a v.1).mpr hva,
                mem_union_right _ (miM (mem_map.mpr ⟨v, miS .., rfl⟩))⟩
          have := card_le_card hsub_uv; rw [card_pair huv.ne] at this; exact this
        have hstep := isTwoConn_insert_deg2 (ih hT'sub) ha_not ha_deg
        rw [Finset.insert_union]; exact hstep
    have huniv : LvV ∪ insert u CoreV = univ := by
      ext z; simp only [mem_univ, iff_true, mem_union, mem_insert]
      by_cases hzu : z = u
      · exact Or.inr (Or.inl hzu)
      · by_cases hzLv : (⟨z, hzu⟩ : {w : V // w ≠ u}) ∈ Lv
        · exact Or.inl (mem_map.mpr ⟨⟨z, hzu⟩, hzLv, rfl⟩)
        · by_cases hzv : (⟨z, hzu⟩ : {w : V // w ≠ u}) = v
          · exact Or.inr (Or.inr (mem_map.mpr ⟨v, miS .., (congrArg Subtype.val hzv).symm⟩))
          · exact Or.inr (Or.inr (mem_map.mpr ⟨⟨z, hzu⟩,
              mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hzv, hzLv]⟩), rfl⟩))
    have h2_G' : IsTwoConn G' := by
      have h1 := hfold LvV (Finset.Subset.refl _)
      rw [huniv] at h1
      let gIso : G'.induce ((univ : Finset V) : Set V) ≃g G' :=
        { toEquiv := Equiv.subtypeUnivEquiv (fun _ => mem_univ _)
          map_rel_iff' := fun {_ _} => Iff.rfl }
      exact isTwoConn_of_equiv gIso h1
    have he' : doubleEdgesOffXY G' x y = doubleEdgesOffXY G x y :=
      kelmans_doubleEdgesOffXY_eq huv hxy_adj hux huy
    have hp' : degSumSq G < degSumSq G' :=
      kelmans_degSumSq_gt huv ⟨p.1, hup, hnvp, fun h => (mem_sdiff.mp hpC).2 (se h ▸ miS ..)⟩ hq_ex
    have hsub : feasSet G x y k ⊆ feasSet G' x y k := by
      intro w hw
      rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, hdw⟩
      have hwu : w ≠ u := fun h => by subst h; omega
      refine mem_feasSet_iff.mpr ⟨hwx, hwy, le_trans hdw ?_⟩
      rw [gDeg_eq, gDeg_eq]; exact kelmans_deg_ge_of_ne_u huv hwu
    have hdeg' : n - 1 ≤ 2 * (feasSet G' x y k).card :=
      le_trans ctx.hdeg (Nat.mul_le_mul_left 2 (card_le_card hsub))
    obtain ⟨L', hL', hlen'⟩ := ctx.ih_p G' ctx.hxy h2_G' ctx.hcard he' hp' hdeg'
    obtain ⟨L, hL, hlen⟩ := kelmans_lift_path huv hux huy ctx.hxy hL'
    have := ctx.hno L hL; omega
  ·
    push Not at hcomm
    let G'' := G'.induce (CoreV : Set V)
    have hxCore : x ∈ CoreV := by
      refine mem_map.mpr ⟨⟨x, hux.symm⟩, ?_, rfl⟩
      by_cases hxv : (⟨x, hux.symm⟩ : {w : V // w ≠ u}) = v
      · exact hxv ▸ miS ..
      · exact miM (mem_sdiff.mpr ⟨mem_univ _, by
          simp only [mem_insert, not_or]
          exact ⟨hxv, fun hxLv => (hLv_not_xy _ hxLv).1 rfl⟩⟩)
    have hyCore : y ∈ CoreV := by
      refine mem_map.mpr ⟨⟨y, huy.symm⟩, ?_, rfl⟩
      by_cases hyv : (⟨y, huy.symm⟩ : {w : V // w ≠ u}) = v
      · exact hyv ▸ miS ..
      · exact miM (mem_sdiff.mpr ⟨mem_univ _, by
          simp only [mem_insert, not_or]
          exact ⟨hyv, fun hyLv => (hLv_not_xy _ hyLv).2 rfl⟩⟩)
    let x'' : {z : V // z ∈ (CoreV : Set V)} := ⟨x, hxCore⟩
    let y'' : {z : V // z ∈ (CoreV : Set V)} := ⟨y, hyCore⟩
    have hCore_card : CoreV.card ≤ n - 2 := by
      have h1 : CoreV.card = CoreH.card := card_map _
      have h2 : CoreH.card + Lv.card = n - 1 := by
        have hdisj : Disjoint CoreH Lv := Finset.disjoint_left.mpr fun a ha haLv => by
          rcases mem_insert.mp ha with rfl | haC
          · exact (mem_filter.mp haLv).2.1.ne rfl
          · exact (mem_sdiff.mp haC).2 (miM haLv)
        have hun : CoreH ∪ Lv = univ := by
          ext a; simp only [CoreH, C, mem_union, mem_insert, mem_sdiff,
            mem_univ, true_and, iff_true, not_or]; tauto
        have h3 := card_union_of_disjoint hdisj
        rw [hun, card_univ] at h3
        change Fintype.card {v : V // v ≠ u} = CoreH.card + Lv.card at h3
        rw [card_subtype_ne, ctx.hcard] at h3; omega
      have hLv_pos : 1 ≤ Lv.card := card_pos.mpr ⟨w0, hw0Lv⟩
      omega
    have hF_le : ((feasSet G x y k).erase v.1).card ≤ (feasSet G'' x'' y'' k).card := by
      refine card_le_card_of_injOn (fun w => if h : w ∈ CoreV then ⟨w, h⟩ else x'') ?_ ?_
      · intro w hw
        rcases mem_erase.mp hw with ⟨hwv, hwF⟩
        rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
        have hwu : w ≠ u := fun h => by subst h; omega
        have hwC : (⟨w, hwu⟩ : ↑{t : V | t ≠ u}) ∈ C := by
          refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
          rcases mem_insert.mp hmem with h1 | hwLv
          · exact hwv (congrArg Subtype.val h1)
          · have := hLv_nonfeas ⟨w, hwu⟩ hwLv; dsimp only at this; omega
        have hwCore : w ∈ CoreV := mem_map.mpr ⟨⟨w, hwu⟩, miM hwC, rfl⟩
        simp only [dif_pos hwCore, mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hwx (congrArg Subtype.val h), fun h => hwy (congrArg Subtype.val h), ?_⟩
        rw [gDeg_induce_eq]
        have hnb_sub : G'.neighborFinset w ⊆ CoreV := by
          intro z hz
          have hwz : G'.Adj w z := (mem_neighborFinset G' w z).mp hz
          have hzu : z ≠ u := by
            rintro rfl
            have h1 := (kelmans_adj_u hwu hwv).mp hwz.symm
            exact hcomm ⟨w, hwu⟩ hwC h1.1 h1.2
          have hz_notLv : (⟨z, hzu⟩ : ↑{t : V | t ≠ u}) ∉ Lv := by
            intro hzLv
            have hzv : z ≠ v.1 := fun h => (mem_filter.mp hzLv).2.1.ne.symm (se h)
            have hG_wz : G.Adj w z := (kelmans_adj_other hwu hwv hzu hzv).mp hwz
            have hw_in : w ∈ G.neighborFinset z := (mem_neighborFinset G z w).mpr hG_wz.symm
            rw [hLv_nbG _ hzLv] at hw_in
            rcases mem_insert.mp hw_in with h1 | h2
            · exact hwu h1
            · exact hwv (mem_singleton.mp h2)
          refine mem_map.mpr ⟨⟨z, hzu⟩, ?_, rfl⟩
          by_cases hzv : (⟨z, hzu⟩ : ↑{t : V | t ≠ u}) = v
          · exact hzv ▸ miS ..
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hzv, hz_notLv]⟩)
        rw [inter_eq_left.mpr hnb_sub, card_neighborFinset_eq_degree, ← gDeg_eq]
        have hge : gDeg G w ≤ gDeg G' w := by rw [gDeg_eq, gDeg_eq]; exact kelmans_deg_ge_of_ne_u huv hwu
        omega
      · intro w1 hw1 w2 hw2 heq
        have h1 : w1 ∈ CoreV := by
          rcases mem_erase.mp hw1 with ⟨hwv, hwF⟩
          have hdw := (mem_feasSet_iff.mp hwF).2.2
          have hwu : w1 ≠ u := fun h => by subst h; omega
          refine mem_map.mpr ⟨⟨w1, hwu⟩, miM
            (mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩), rfl⟩
          rcases mem_insert.mp hmem with h1 | hwLv
          · exact hwv (congrArg Subtype.val h1)
          · have := hLv_nonfeas ⟨w1, hwu⟩ hwLv; dsimp only at this; omega
        have h2' : w2 ∈ CoreV := by
          rcases mem_erase.mp hw2 with ⟨hwv, hwF⟩
          have hdw := (mem_feasSet_iff.mp hwF).2.2
          have hwu : w2 ≠ u := fun h => by subst h; omega
          refine mem_map.mpr ⟨⟨w2, hwu⟩, miM
            (mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩), rfl⟩
          rcases mem_insert.mp hmem with h1 | hwLv
          · exact hwv (congrArg Subtype.val h1)
          · have := hLv_nonfeas ⟨w2, hwu⟩ hwLv; dsimp only at this; omega
        simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq
        exact heq
    have hcard'' : Fintype.card {z : V // z ∈ (CoreV : Set V)} = CoreV.card := card_coe_finset CoreV
    have hF_card : (feasSet G x y k).card - 1 ≤ (feasSet G'' x'' y'' k).card := by
      have := card_erase_add_one hv_feas; omega
    have hdeg'' : CoreV.card - 1 ≤ 2 * (feasSet G'' x'' y'' k).card := by
      have := ctx.hdeg; omega
    obtain ⟨L'', hL'', hlen''⟩ := ctx.ih_n CoreV.card (by have := ctx.h2.1; have := ctx.hcard; omega) G'' (a := x'') (b := y'')
      (fun h => ctx.hxy (congrArg Subtype.val h)) hG'core_2conn hcard'' hdeg''
    have hL' : IsSimplePath G' x y (L''.map Subtype.val) :=
      hL''.map Subtype.val svi (fun _ _ h => h)
    obtain ⟨L, hL, hlen⟩ := kelmans_lift_path huv hux huy ctx.hxy hL'
    have := ctx.hno L hL
    simp at hlen; omega
private lemma claim3_nonfeas_clique [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y u : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hnonfeas : gDeg G u < k) :
    ∀ a b : V, G.Adj u a → G.Adj u b → a ≠ b → G.Adj a b := by
  classical
  let H := G.induce {v : V | v ≠ u}
  have hHconn : H.Connected := ctx.h2.2 u
  have hHcard3 : 3 ≤ Fintype.card {v : V // v ≠ u} := by
    have hFpos : 0 < (feasSet G x y k).card := by have := ctx.h2.1; have := ctx.hcard; have := ctx.hdeg; omega
    obtain ⟨f0, hf0⟩ := card_pos.mp hFpos
    have hdf0 : k ≤ G.degree f0 := by rw [← gDeg_eq]; exact (mem_feasSet_iff.mp hf0).2.2
    have hlt : G.degree f0 < Fintype.card V := G.degree_lt_card_verts f0
    rw [card_subtype_ne]; omega
  by_cases hsep : IsSeparable H
  · exfalso
    by_cases hB1 : ∃ (S : Finset {v : V // v ≠ u}) (c : {v : V // v ≠ u}),
        IsEndBlock H S c ∧ ((∃ z ∈ insert c S, ¬ G.Adj u z.1) ∨ 2 ≤ S.card)
    · obtain ⟨S, c, heb, hcase⟩ := hB1
      exact claim3_subcaseB1 ctx hk5 hxy_adj hux huy hnonfeas heb hcase
    · push Not at hB1
      refine claim3_subcaseB2 ctx hk5 hxy_adj hux huy hnonfeas hsep (fun S c heb => ?_)
      have h1 := hB1 S c heb
      have hpos : 1 ≤ S.card := card_pos.mpr heb.2.1.1
      exact ⟨by omega, h1.1⟩
  · have hGu2 : IsTwoConn H := (isTwoConn_iff_not_separable hHconn hHcard3).mpr hsep
    exact claim3_caseA ctx hxy_adj hux huy hnonfeas hGu2
private lemma six_le_n [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) : 6 ≤ n := by
  classical
  have hFpos : 0 < (feasSet G x y k).card := by have := ctx.h2.1; have := ctx.hcard; have := ctx.hdeg; omega
  obtain ⟨f0, hf0⟩ := card_pos.mp hFpos
  have hdf0 : k ≤ G.degree f0 := by rw [← gDeg_eq]; exact (mem_feasSet_iff.mp hf0).2.2
  have hlt : G.degree f0 < Fintype.card V := G.degree_lt_card_verts f0
  have := ctx.hcard
  omega
private lemma claim4_xy_two_nb [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y) :
    2 ≤ (by classical exact ((G.neighborFinset x).erase y).card) := by
  classical
  have hn6 : 6 ≤ n := six_le_n ctx hk5
  by_contra hlt
  have hdx2 : 2 ≤ (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]; exact ctx.h2.two_le_degree x
  have hcard1 : ((G.neighborFinset x).erase y).card = 1 := by
    have := card_erase_add_one ((mem_neighborFinset G x y).mpr hxy_adj)
    omega
  obtain ⟨x', hx'Eq⟩ := card_eq_one.mp hcard1
  have hx'_in : x' ∈ (G.neighborFinset x).erase y := by rw [hx'Eq]; exact mem_singleton_self x'
  rcases mem_erase.mp hx'_in with ⟨hx'y, hx'N⟩
  have hxx' : G.Adj x x' := (mem_neighborFinset G x x').mp hx'N
  have hNx : G.neighborFinset x = {x', y} := by
    ext z; simp only [mem_insert, mem_singleton]
    by_cases hzy : z = y
    · subst z; simp [(mem_neighborFinset G x y).mpr hxy_adj]
    · have : z ∈ (G.neighborFinset x).erase y ↔ z ∈ G.neighborFinset x := by
        simp [mem_erase, hzy]
      rw [← this, hx'Eq, mem_singleton]; simp [hzy]
  let S : Finset V := univ \ ({x, x', y} : Finset V)
  have hScard : S.card = n - 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ctx.hcard,
      card_insert_of_notMem (by simp [hxx'.ne, ctx.hxy]), card_pair hx'y]
  have hSne : S.Nonempty := card_pos.mp (by omega)
  have hx'S : x' ∉ S := fun h => (mem_sdiff.mp h).2 (by simp)
  have hyS : y ∉ S := fun h => (mem_sdiff.mp h).2 (by simp)
  have hclosed : ∀ a ∈ S, ∀ b : V, b ≠ x' → b ≠ y → G.Adj a b → b ∈ S := by
    intro a ha b hbx' hby hab
    refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | h1 | h2
    · have ha_in : a ∈ G.neighborFinset b := (mem_neighborFinset G b a).mpr hab.symm
      rw [hNx] at ha_in
      rcases mem_insert.mp ha_in with rfl | h'
      · exact hx'S ha
      · exact hyS (mem_singleton.mp h' ▸ ha)
    · exact hbx' h1
    · exact hby h2
  let U : Finset V := insert x' (insert y S)
  let x'U : {v : V // v ∈ (U : Set V)} := ⟨x', miS ..⟩
  let yU : {v : V // v ∈ (U : Set V)} := ⟨y, miM (miS ..)⟩
  let G' := addEdge (G.induce (U : Set V)) x'U yU
  have h2' : IsTwoConn G' := isTwoConn_twoCut_side ctx.h2 hx'y hSne hx'S hyS hclosed
  have hU_eq : U = univ.erase x := by
    ext z; simp only [U, S, mem_insert, mem_sdiff, mem_univ, true_and,
      mem_singleton, mem_erase, not_or]
    by_cases hzx : z = x
    · subst z; simp [hxx'.ne, ctx.hxy]
    · by_cases hzx' : z = x' <;> by_cases hzy : z = y <;> simp [hzx, hzx', hzy, hxx'.ne.symm, ctx.hxy.symm]
  have hUcard : Fintype.card {v : V // v ∈ (U : Set V)} = n - 1 := by
    rw [card_coe_finset, hU_eq, card_erase_of_mem (mem_univ _), card_univ, ctx.hcard]
  have hx_notU : x ∉ U := by rw [hU_eq]; exact Finset.notMem_erase x _
  by_cases hall : ∀ v ∈ S, k ≤ gDeg G v
  ·
    have hF_le : S.card ≤ (feasSet G' x'U yU k).card := by
      refine card_le_card_of_injOn (fun v => if h : v ∈ U then ⟨v, h⟩ else x'U) ?_ ?_
      · intro v hvS
        have hvU : v ∈ U := miM (miM hvS)
        have hvx' : v ≠ x' := fun h => hx'S (h ▸ hvS)
        have hvy : v ≠ y := fun h => hyS (h ▸ hvS)
        simp only [dif_pos hvU, mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hvx' (congrArg Subtype.val h), fun h => hvy (congrArg Subtype.val h), ?_⟩
        have hdv := hall v hvS
        have hnb_sub : G.neighborFinset v ⊆ U := by
          intro z hz
          have hvz : G.Adj v z := (mem_neighborFinset G v z).mp hz
          rw [hU_eq]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
          rintro rfl
          have hv_in : v ∈ G.neighborFinset z := (mem_neighborFinset G z v).mpr hvz.symm
          rw [hNx] at hv_in
          rcases mem_insert.mp hv_in with rfl | h'
          · exact hvx' rfl
          · exact hvy (mem_singleton.mp h')
        have hge : gDeg (G.induce (U : Set V)) ⟨v, hvU⟩ ≤ gDeg G' ⟨v, hvU⟩ := by
          rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨v, hvU⟩ : {w : V // w ∈ (U : Set V)})
        rw [gDeg_induce_eq, inter_eq_left.mpr hnb_sub, card_neighborFinset_eq_degree,
          ← gDeg_eq] at hge
        omega
      · intro v1 hv1 v2 hv2 heq
        have h1 : v1 ∈ U := miM (miM hv1)
        have h2' : v2 ∈ U := miM (miM hv2)
        simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq
        exact heq
    obtain ⟨L', hL', hlen'⟩ := ctx.ih_n (n - 1) (by omega) G' (a := x'U) (b := yU)
      (fun h => hx'y (congrArg Subtype.val h)) h2' hUcard (by omega)
    have hL_ind : IsSimplePath (G.induce (U : Set V)) x'U yU L' :=
      isSimplePath_addEdge_endpoints hL' (by omega)
    have hLG : IsSimplePath G x' y (L'.map Subtype.val) :=
      hL_ind.map Subtype.val svi (fun _ _ h => h)
    have hx_notL : x ∉ L'.map Subtype.val := fun h => by
      obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact hx_notU (hw ▸ w.2)
    have hP := isSimplePath_cons hxx' hx_notL hLG
    have := ctx.hno _ hP; simp at this; omega
  ·
    push Not at hall
    obtain ⟨u, huS, hu_nf⟩ := hall
    have hux : u ≠ x := fun h => (mem_sdiff.mp huS).2 (by simp [h])
    have hux' : u ≠ x' := fun h => hx'S (h ▸ huS)
    have huy : u ≠ y := fun h => hyS (h ▸ huS)
    have huU : u ∈ U := miM (miM huS)
    let uU : {v : V // v ∈ (U : Set V)} := ⟨u, huU⟩
    have hclique_G' : ∀ a b : {v : V // v ∈ (U : Set V)},
        G'.Adj uU a → G'.Adj uU b → a ≠ b → G'.Adj a b := by
      intro a b hua hub hab
      have huaG : G.Adj u a.1 := by
        rcases hua with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact h
        · exact absurd (congrArg Subtype.val h1) hux'
        · exact absurd (congrArg Subtype.val h1) huy
      have hubG : G.Adj u b.1 := by
        rcases hub with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact h
        · exact absurd (congrArg Subtype.val h1) hux'
        · exact absurd (congrArg Subtype.val h1) huy
      exact Or.inl (claim3_nonfeas_clique ctx hk5 hxy_adj hux huy hu_nf a.1 b.1 huaG hubG
        (fun h => hab (se h)))
    let G'' := G'.induce {v : {z : V // z ∈ (U : Set V)} | v ≠ uU}
    have h2'' : IsTwoConn G'' := isTwoConn_del_clique_nhbd h2'
      (by change 4 ≤ Fintype.card {v : V // v ∈ (U : Set V)}; omega) hclique_G'
    let x'' : {w : {v : V // v ∈ (U : Set V)} // w ≠ uU} := ⟨x'U, fun h => hux' (congrArg Subtype.val h).symm⟩
    let y'' : {w : {v : V // v ∈ (U : Set V)} // w ≠ uU} := ⟨yU, fun h => huy (congrArg Subtype.val h).symm⟩
    have hcard'' : Fintype.card {w : {v : V // v ∈ (U : Set V)} // w ≠ uU} = n - 2 := by
      rw [card_subtype_ne, hUcard]; omega
    have hF_le : ((feasSet G x y k).erase x').card ≤ (feasSet G'' x'' y'' (k - 1)).card := by
      refine card_le_card_of_injOn (fun w =>
        if h1 : w ∈ U then if h2 : (⟨w, h1⟩ : {v : V // v ∈ (U : Set V)}) ≠ uU then ⟨⟨w, h1⟩, h2⟩ else x'' else x'') ?_ ?_
      · intro w hw
        rcases mem_erase.mp hw with ⟨hwx', hwF⟩
        rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
        have hwu : w ≠ u := fun h => by subst h; omega
        have hwU : w ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨hwx, mem_univ _⟩
        have hwuU : (⟨w, hwU⟩ : {v : V // v ∈ (U : Set V)}) ≠ uU := fun h => hwu (congrArg Subtype.val h)
        simp only [dif_pos hwU, dif_pos hwuU, mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hwx' (congrArg Subtype.val (congrArg Subtype.val h)),
          fun h => hwy (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
        have hdel := gDeg_del_vertex_ge G' hwuU
        have hnb_sub : G.neighborFinset w ⊆ U := by
          intro z hz
          have hwz : G.Adj w z := (mem_neighborFinset G w z).mp hz
          rw [hU_eq]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
          rintro rfl
          have hw_in : w ∈ G.neighborFinset z := (mem_neighborFinset G z w).mpr hwz.symm
          rw [hNx] at hw_in
          rcases mem_insert.mp hw_in with rfl | h'
          · exact hwx' rfl
          · exact hwy (mem_singleton.mp h')
        have hge : gDeg (G.induce (U : Set V)) ⟨w, hwU⟩ ≤ gDeg G' ⟨w, hwU⟩ := by
          rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwU⟩ : {v : V // v ∈ (U : Set V)})
        rw [gDeg_induce_eq, inter_eq_left.mpr hnb_sub, card_neighborFinset_eq_degree,
          ← gDeg_eq] at hge
        have hdel' : gDeg G' ⟨w, hwU⟩ ≤ gDeg G'' ⟨⟨w, hwU⟩, hwuU⟩ + 1 := by convert hdel
        omega
      · intro w1 hw1 w2 hw2 heq
        rcases mem_erase.mp hw1 with ⟨_, hw1F⟩
        rcases mem_erase.mp hw2 with ⟨_, hw2F⟩
        rcases mem_feasSet_iff.mp hw1F with ⟨hw1x, _, hdw1⟩
        rcases mem_feasSet_iff.mp hw2F with ⟨hw2x, _, hdw2⟩
        have h1U : w1 ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨hw1x, mem_univ _⟩
        have h2U : w2 ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨hw2x, mem_univ _⟩
        have h1u : (⟨w1, h1U⟩ : {v : V // v ∈ (U : Set V)}) ≠ uU := fun h => by
          have : w1 = u := congrArg Subtype.val h; subst this; omega
        have h2u : (⟨w2, h2U⟩ : {v : V // v ∈ (U : Set V)}) ≠ uU := fun h => by
          have : w2 = u := congrArg Subtype.val h; subst this; omega
        simp only [dif_pos h1U, dif_pos h1u, dif_pos h2U, dif_pos h2u, Subtype.mk.injEq] at heq
        exact heq
    have hF_ge : (feasSet G x y k).card - 1 ≤ (feasSet G'' x'' y'' (k - 1)).card := by
      have := card_erase_le (s := feasSet G x y k) (a := x')
      by_cases hx'F : x' ∈ feasSet G x y k
      · rw [card_erase_of_mem hx'F] at hF_le; exact hF_le
      · rw [erase_eq_of_notMem hx'F] at hF_le; omega
    obtain ⟨L'', hL'', hlen''⟩ := ctx.ih_k (k - 1) (by omega) (n - 2) G'' (a := x'') (b := y'')
      (fun h => hx'y (congrArg Subtype.val (congrArg Subtype.val h))) h2'' hcard''
      (by have := ctx.hdeg; omega)
    have hL' : IsSimplePath G' x'U yU (L''.map Subtype.val) :=
      hL''.map Subtype.val svi (fun _ _ h => h)
    have hL_ind : IsSimplePath (G.induce (U : Set V)) x'U yU (L''.map Subtype.val) :=
      isSimplePath_addEdge_endpoints hL' (by rw [List.length_map]; omega)
    have hLG : IsSimplePath G x' y ((L''.map Subtype.val).map Subtype.val) :=
      hL_ind.map Subtype.val svi (fun _ _ h => h)
    have hx_notL : x ∉ (L''.map Subtype.val).map Subtype.val := fun h => by
      obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact hx_notU (hw ▸ w.2)
    have hP := isSimplePath_cons hxx' hx_notL hLG
    have := ctx.hno _ hP; simp only [List.length_cons, List.length_map] at this; omega
private lemma isTwoConn_del_finset_clique_aux (m : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] {G0 : SimpleGraph W}
      (T : Finset W), T.card = m → IsTwoConn G0 → T.card + 3 ≤ Fintype.card W →
      (∀ u ∈ T, ∀ a b : W, G0.Adj u a → G0.Adj u b → a ≠ b → G0.Adj a b) →
      IsTwoConn (G0.induce ((univ \ T : Finset W) : Set W)) := by
  induction m with
  | zero =>
    intro W _ _ G0 T hT0 h2 _ _
    have hTe : T = ∅ := card_eq_zero.mp hT0
    subst hTe
    have hun : (univ \ (∅ : Finset W) : Finset W) = univ := by simp
    rw [hun]
    let gIso : G0 ≃g G0.induce ((univ : Finset W) : Set W) :=
      { toEquiv := (Equiv.subtypeUnivEquiv (fun _ => mem_univ _)).symm
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact isTwoConn_of_equiv gIso h2
  | succ m ih =>
    intro W _ _ G0 T hTm h2 hcard hclique
    classical
    obtain ⟨t, htT⟩ := card_pos.mp (by omega : 0 < T.card)
    let T' := T.erase t
    have htT' : t ∉ T' := Finset.notMem_erase t T
    have hT_eq : insert t T' = T := Finset.insert_erase htT
    have hT'card_m : T'.card = m := by rw [card_erase_of_mem htT]; omega
    have hG_t : IsTwoConn (G0.induce {v : W | v ≠ t}) :=
      isTwoConn_del_clique_nhbd h2 (by omega) (hclique t htT)
    let T'sub : Finset ↑{v : W | v ≠ t} := univ.filter fun v => v.1 ∈ T'
    have hT'card : T'sub.card = m := by
      have hbij : T'sub.card = T'.card := by
        refine card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact (mem_filter.mp hv).2
        · intro v1 _ v2 _ h; exact se h
        · intro w hw
          have hwt : w ≠ t := fun h => htT' (h ▸ hw)
          exact ⟨⟨w, hwt⟩, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      omega
    have hih : IsTwoConn ((G0.induce {v : W | v ≠ t}).induce
        ((univ \ T'sub : Finset ↑{v : W | v ≠ t}) : Set ↑{v : W | v ≠ t})) := by
      refine ih T'sub hT'card hG_t ?_ ?_
      · change T'sub.card + 3 ≤ Fintype.card {v : W // v ≠ t}
        rw [card_subtype_ne]; omega
      · intro u hu a b hua hub hab
        have huT : u.1 ∈ T := Finset.mem_of_mem_erase (mem_filter.mp hu).2
        exact hclique u.1 huT a.1 b.1 hua hub (fun h => hab (se h))
    let toFun : {w : ↑{v : W | v ≠ t} // w ∈ ((univ \ T'sub : Finset ↑{v : W | v ≠ t}) : Set ↑{v : W | v ≠ t})} →
        {v : W // v ∈ ((univ \ T : Finset W) : Set W)} := fun w =>
      ⟨w.1.1, mem_sdiff.mpr ⟨mem_univ _, fun hmem => by
        rw [← hT_eq] at hmem
        rcases mem_insert.mp hmem with h1 | h2'
        · exact w.1.2 h1
        · exact (mem_sdiff.mp w.2).2 (mem_filter.mpr ⟨mem_univ _, h2'⟩)⟩⟩
    let invFun : {v : W // v ∈ ((univ \ T : Finset W) : Set W)} →
        {w : ↑{v : W | v ≠ t} // w ∈ ((univ \ T'sub : Finset ↑{v : W | v ≠ t}) : Set ↑{v : W | v ≠ t})} := fun v =>
      let hvt : v.1 ≠ t := fun h => (mem_sdiff.mp v.2).2 (h ▸ htT)
      ⟨⟨v.1, hvt⟩, mem_sdiff.mpr ⟨mem_univ _, fun h =>
        (mem_sdiff.mp v.2).2 (Finset.mem_of_mem_erase (mem_filter.mp h).2)⟩⟩
    let gIso : (G0.induce {v : W | v ≠ t}).induce ((univ \ T'sub : Finset ↑{v : W | v ≠ t}) : Set ↑{v : W | v ≠ t}) ≃g
        G0.induce ((univ \ T : Finset W) : Set W) :=
      { toEquiv :=
          { toFun := toFun
            invFun := invFun
            left_inv := fun _ => se (se rfl)
            right_inv := fun _ => se rfl }
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact isTwoConn_of_equiv gIso hih
private lemma isTwoConn_del_finset_clique [Fintype V] [DecidableEq V] {G0 : SimpleGraph V}
    (T : Finset V) (h2 : IsTwoConn G0) (hcard : T.card + 3 ≤ Fintype.card V)
    (hclique : ∀ u ∈ T, ∀ a b : V, G0.Adj u a → G0.Adj u b → a ≠ b → G0.Adj a b) :
    IsTwoConn (G0.induce ((univ \ T : Finset V) : Set V)) :=
  isTwoConn_del_finset_clique_aux T.card T rfl h2 hcard hclique
private lemma claim5_del_x_twoConn [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y) :
    IsTwoConn (G.induce {v : V | v ≠ x}) := by
  classical
  have hn6 : 6 ≤ n := six_le_n ctx hk5
  let H := G.induce {v : V | v ≠ x}
  have hHconn : H.Connected := ctx.h2.2 x
  have hHcard : Fintype.card {v : V // v ≠ x} = n - 1 := by rw [card_subtype_ne, ctx.hcard]
  by_contra hnot2
  have hsep : IsSeparable H := by
    by_contra hns; exact hnot2 ((isTwoConn_iff_not_separable hHconn
      (by change 3 ≤ Fintype.card {v : V // v ≠ x}; omega)).mpr hns)
  let yH : {v : V // v ≠ x} := ⟨y, ctx.hxy.symm⟩
  have hy_notCut : ¬ IsCutVertex H yH := by
    intro hcut; apply hcut
    have hCxy := claim1_conn_minus_xy ctx (by omega)
    let toFun : {v : V // v ≠ x ∧ v ≠ y} → {w : {v : V // v ≠ x} // w ≠ yH} :=
      fun v => ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
    let invFun : {w : {v : V // v ≠ x} // w ≠ yH} → {v : V // v ≠ x ∧ v ≠ y} :=
      fun w => ⟨w.1.1, w.1.2, fun h => w.2 (se h)⟩
    have hne : Nonempty {w : {v : V // v ≠ x} // w ≠ yH} :=
      ⟨toFun hCxy.nonempty.some⟩
    refine mk_connected hne fun a b => ?_
    obtain ⟨p⟩ := hCxy (invFun a) (invFun b)
    exact ⟨(p.map (⟨toFun, fun h => h⟩ : _ →g _)).copy (se (se rfl)) (se (se rfl))⟩
  let B := blockOf H yH
  let Y := cutVertsOfBlock H yH
  have hYne : Y.Nonempty := cutVertsOfBlock_nonempty hsep hy_notCut
  have hyB : yH ∈ B := mem_blockOf_self hy_notCut
  have hYsubB : Y ⊆ B := cutVertsOfBlock_subset_blockOf
  have hB_card3 : 3 ≤ B.card := by
    have hy2 := claim4_xy_two_nb ctx.symm hk5 hxy_adj.symm
    have hnb_sub : ((G.neighborFinset y).erase x).card ≤ (B.erase yH).card := by
      refine card_le_card_of_injOn (fun w => if h : w ≠ x then ⟨w, h⟩ else yH) ?_ ?_
      · intro w hw
        rcases mem_erase.mp hw with ⟨hwx, hwN⟩
        have hyw : G.Adj y w := (mem_neighborFinset G y w).mp hwN
        simp only [dif_pos hwx, mem_coe, mem_erase]
        refine ⟨fun h => hyw.ne.symm (congrArg Subtype.val h), ?_⟩
        by_contra hnotB
        have hwU : (⟨w, hwx⟩ : {v : V // v ≠ x}) ∈ Y.biUnion (outComp H yH) := by
          by_contra h'; exact hnotB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
        obtain ⟨z, hzY, hwz⟩ := mem_biUnion.mp hwU
        have hyz := adj_outComp_blockOf hy_notCut hzY hwz hyB hyw.symm
        exact hy_notCut (hyz ▸ (mem_filter.mp hzY).2.1)
      · intro w1 hw1 w2 hw2 heq
        have h1 : w1 ≠ x := (mem_erase.mp hw1).1
        have h2' : w2 ≠ x := (mem_erase.mp hw2).1
        simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq; exact heq
    have := card_erase_add_one hyB; omega
  have hB2 : IsTwoConn (H.induce (B : Set _)) := blockOf_isTwoConn hHconn hy_notCut hB_card3
  have hGz_props : ∀ z ∈ Y,
      let SzV : Finset V := (outComp H yH z).map vEmb
      SzV.Nonempty ∧ x ∉ SzV ∧ z.1 ∉ SzV ∧ y ∉ SzV ∧
      (∀ a ∈ SzV, ∀ b : V, b ≠ x → b ≠ z.1 → G.Adj a b → b ∈ SzV) ∧
      (2 ≤ SzV.card → 2 * (feasSet G x y k ∩ SzV).card ≤ SzV.card - 2) ∧
      (SzV.card = 1 → (feasSet G x y k ∩ SzV).card = 0) := by
    intro z hzY SzV
    have hzCut : IsCutVertex H z := (mem_filter.mp hzY).2.1
    have hyz : yH ≠ z := fun h => hy_notCut (h ▸ hzCut)
    have hSz_ne : (outComp H yH z).Nonempty := outComp_nonempty hy_notCut hzCut
    have hSzV_ne : SzV.Nonempty := ⟨(hSz_ne.choose).1, mem_map.mpr ⟨_, hSz_ne.choose_spec, rfl⟩⟩
    have hx_not : x ∉ SzV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2 hw
    have hz_not : z.1 ∉ SzV := fun h => by
      obtain ⟨w, hw, hweq⟩ := mem_map.mp h
      exact (mem_filter.mp hw).2.1 (se hweq)
    have hy_not : y ∉ SzV := fun h => by
      obtain ⟨w, hw, hweq⟩ := mem_map.mp h
      have hwy : w = yH := se hweq
      exact (mem_filter.mp hw).2.2 (by rw [hwy]; exact self_mem_compWithout hyz)
    have hclosed : ∀ a ∈ SzV, ∀ b : V, b ≠ x → b ≠ z.1 → G.Adj a b → b ∈ SzV := by
      intro a ha b hbx hbz hab
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      refine mem_map.mpr ⟨⟨b, hbx⟩, outComp_closed hyz ha' (fun h => hbz (congrArg Subtype.val h)) hab, rfl⟩
    refine ⟨hSzV_ne, hx_not, hz_not, hy_not, hclosed, ?_, ?_⟩
    · intro hcard2
      by_contra hbig
      let Uz : Finset V := insert x (insert z.1 SzV)
      let xU : {v : V // v ∈ (Uz : Set V)} := ⟨x, miS ..⟩
      let zU : {v : V // v ∈ (Uz : Set V)} := ⟨z.1, miM (miS ..)⟩
      let Gz := addEdge (G.induce (Uz : Set V)) xU zU
      have hGz2 : IsTwoConn Gz := isTwoConn_twoCut_side ctx.h2 z.2.symm hSzV_ne hx_not hz_not hclosed
      have hUzcard : Fintype.card {v : V // v ∈ (Uz : Set V)} = SzV.card + 2 := by
        rw [card_coe_finset, card_insert_of_notMem (by simp [z.2.symm, hx_not]),
          card_insert_of_notMem hz_not]
      let NF : Finset V := SzV \ feasSet G x y k
      have hNF_card : (feasSet G x y k ∩ SzV).card + NF.card = SzV.card := by
        have h := card_sdiff_add_card_inter SzV (feasSet G x y k)
        rw [Finset.inter_comm] at h; dsimp only [NF]; omega
      obtain ⟨T, hTsub, hTcard⟩ : ∃ T : Finset V, T ⊆ NF ∧ T.card = min 2 NF.card :=
        Finset.exists_subset_card_eq (Nat.min_le_right 2 NF.card)
      have hTU_sub : T ⊆ SzV := hTsub.trans sdiff_subset
      let TU : Finset {v : V // v ∈ (Uz : Set V)} := univ.filter fun v => v.1 ∈ T
      have hTUcard : TU.card = T.card := by
        refine card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact (mem_filter.mp hv).2
        · intro v1 _ v2 _ h; exact se h
        · intro w hw
          exact ⟨⟨w, miM (miM (hTU_sub hw))⟩,
            mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      have hT_bound : TU.card + 3 ≤ Fintype.card {v : V // v ∈ (Uz : Set V)} := by
        rw [hTUcard, hUzcard, hTcard]
        by_cases h2nf : 2 ≤ NF.card
        ·
          omega
        · omega
      have hT_clique : ∀ u ∈ TU, ∀ a b : {v : V // v ∈ (Uz : Set V)},
          Gz.Adj u a → Gz.Adj u b → a ≠ b → Gz.Adj a b := by
        intro u hu a b hua hub hab
        have huT : u.1 ∈ T := (mem_filter.mp hu).2
        have huS : u.1 ∈ SzV := hTU_sub huT
        have hux : u.1 ≠ x := fun h => hx_not (h ▸ huS)
        have huz : u.1 ≠ z.1 := fun h => hz_not (h ▸ huS)
        have huy : u.1 ≠ y := fun h => hy_not (h ▸ huS)
        have hu_nf : gDeg G u.1 < k := by
          by_contra hge
          exact (mem_sdiff.mp (hTsub huT)).2 (mem_feasSet_iff.mpr ⟨hux, huy, by omega⟩)
        have huaG : G.Adj u.1 a.1 := by
          rcases hua with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact h
          · exact absurd (congrArg Subtype.val h1) hux
          · exact absurd (congrArg Subtype.val h1) huz
        have hubG : G.Adj u.1 b.1 := by
          rcases hub with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact h
          · exact absurd (congrArg Subtype.val h1) hux
          · exact absurd (congrArg Subtype.val h1) huz
        exact Or.inl (claim3_nonfeas_clique ctx hk5 hxy_adj hux huy hu_nf a.1 b.1 huaG hubG
          (fun h => hab (se h)))
      let Gz' := Gz.induce ((univ \ TU : Finset {v : V // v ∈ (Uz : Set V)}) : Set _)
      have hGz'2 : IsTwoConn Gz' := isTwoConn_del_finset_clique TU hGz2 hT_bound hT_clique
      have hxU_in : xU ∈ (univ \ TU : Finset _) :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => hx_not (hTU_sub (mem_filter.mp h).2)⟩
      have hzU_in : zU ∈ (univ \ TU : Finset _) :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => hz_not (hTU_sub (mem_filter.mp h).2)⟩
      let x' : {w : {v : V // v ∈ (Uz : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} := ⟨xU, hxU_in⟩
      let z' : {w : {v : V // v ∈ (Uz : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} := ⟨zU, hzU_in⟩
      have hcard' : Fintype.card {w : {v : V // v ∈ (Uz : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} =
          SzV.card + 2 - T.card := by
        rw [card_coe_finset, card_sdiff_of_subset (subset_univ _), card_univ,
          hUzcard, hTUcard]
      have hF_le : (feasSet G x y k ∩ SzV).card ≤ (feasSet Gz' x' z' (k - 2)).card := by
        refine card_le_card_of_injOn (fun w =>
          if h1 : w ∈ Uz then
            if h2 : (⟨w, h1⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) then
              ⟨⟨w, h1⟩, h2⟩ else x' else x') ?_ ?_
        · intro w hw
          rcases mem_inter.mp hw with ⟨hwF, hwS⟩
          rcases mem_feasSet_iff.mp hwF with ⟨hwx, _, hdw⟩
          have hwz : w ≠ z.1 := fun h => hz_not (h ▸ hwS)
          have hwU : w ∈ Uz := miM (miM hwS)
          have hw_notT : w ∉ T := fun h => (mem_sdiff.mp (hTsub h)).2 hwF
          have hw_in : (⟨w, hwU⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => hw_notT (mem_filter.mp h).2⟩
          simp only [dif_pos hwU, dif_pos hw_in, mem_coe, mem_feasSet_iff]
          refine ⟨fun h => hwx (congrArg Subtype.val (congrArg Subtype.val h)),
            fun h => hwz (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
          rw [gDeg_induce_eq]
          have hnb_sub : G.neighborFinset w ⊆ Uz := by
            intro q hq
            have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hq
            by_cases hqx : q = x
            · rw [hqx]; exact mem_insert_self ..
            · by_cases hqz : q = z.1
              · rw [hqz]; exact mem_insert_of_mem (mem_insert_self ..)
              · exact miM (miM (hclosed w hwS q hqx hqz hwq))
          have hge_Gz : gDeg G w ≤ (Gz.neighborFinset ⟨w, hwU⟩).card := by
            rw [gDeg_eq, ← card_neighborFinset_eq_degree]
            refine card_le_card_of_injOn (fun q => if h : q ∈ Uz then ⟨q, h⟩ else xU) ?_ ?_
            · intro q hq
              simp only [dif_pos (hnb_sub hq), mem_coe, mem_neighborFinset]
              exact Or.inl ((mem_neighborFinset G w q).mp hq)
            · intro q1 hq1 q2 hq2 heq
              simp only [dif_pos (hnb_sub hq1), dif_pos (hnb_sub hq2), Subtype.mk.injEq] at heq; exact heq
          have hdiff := card_sdiff_add_card_inter (Gz.neighborFinset ⟨w, hwU⟩) (univ \ TU)
          have hout_sub : Gz.neighborFinset ⟨w, hwU⟩ \ (univ \ TU) ⊆ TU := by
            intro q hq; rcases mem_sdiff.mp hq with ⟨_, hnot⟩
            by_contra hqT; exact hnot (mem_sdiff.mpr ⟨mem_univ _, hqT⟩)
          have hle_TU : (Gz.neighborFinset ⟨w, hwU⟩ \ (univ \ TU)).card ≤ TU.card :=
            card_le_card hout_sub
          dsimp only; omega
        · intro w1 hw1 w2 hw2 heq
          rcases mem_inter.mp hw1 with ⟨hw1F, hw1S⟩
          rcases mem_inter.mp hw2 with ⟨hw2F, hw2S⟩
          have h1U : w1 ∈ Uz := miM (miM hw1S)
          have h2U : w2 ∈ Uz := miM (miM hw2S)
          have h1in : (⟨w1, h1U⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hTsub (mem_filter.mp h).2)).2 hw1F⟩
          have h2in : (⟨w2, h2U⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hTsub (mem_filter.mp h).2)).2 hw2F⟩
          simp only [dif_pos h1U, dif_pos h1in, dif_pos h2U, dif_pos h2in, Subtype.mk.injEq] at heq
          exact heq
      have hdeg' : (SzV.card + 2 - T.card) - 1 ≤ 2 * (feasSet Gz' x' z' (k - 2)).card := by
        rw [hTcard]
        by_cases h2nf : 2 ≤ NF.card
        · have : min 2 NF.card = 2 := min_eq_left h2nf; omega
        · have : min 2 NF.card = NF.card := min_eq_right (by omega); omega
      obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (SzV.card + 2 - T.card) Gz' (a := x') (b := z')
        (fun h => z.2.symm (congrArg Subtype.val (congrArg Subtype.val h))) hGz'2 hcard' hdeg'
      have hLp_Gz : IsSimplePath Gz xU zU (Lp.map Subtype.val) :=
        hLp.map Subtype.val svi (fun _ _ h => h)
      have hLp_ind : IsSimplePath (G.induce (Uz : Set V)) xU zU (Lp.map Subtype.val) :=
        isSimplePath_addEdge_endpoints hLp_Gz (by rw [List.length_map]; omega)
      let P := (Lp.map Subtype.val).map Subtype.val
      have hP : IsSimplePath G x z.1 P := hLp_ind.map Subtype.val svi (fun _ _ h => h)
      have hP_in : ∀ w ∈ P, w ∈ Uz := fun w hw => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact v.2
      have hremB : 0 < (B \ ({z, yH} : Finset _)).card := by
        have hsub : ({z, yH} : Finset _) ⊆ B := by
          intro q hq; rcases mem_insert.mp hq with rfl | h'; exact hYsubB hzY
          rw [mem_singleton.mp h']; exact hyB
        rw [card_sdiff_of_subset hsub, card_pair hyz.symm]; omega
      obtain ⟨wB, hwB⟩ := card_pos.mp hremB
      rcases mem_sdiff.mp hwB with ⟨hwBB, hwB_not⟩
      have hwBz : (⟨wB, hwBB⟩ : {v // v ∈ (B : Set _)}) ≠ ⟨z, hYsubB hzY⟩ := fun h => by
        have h1 : wB = z := congrArg Subtype.val h
        exact hwB_not (by simp [h1])
      have hwBy : (⟨wB, hwBB⟩ : {v // v ∈ (B : Set _)}) ≠ ⟨yH, hyB⟩ := fun h => by
        have h1 : wB = yH := congrArg Subtype.val h
        exact hwB_not (by simp [h1])
      obtain ⟨Lq, hLq, hwB_inQ⟩ := twoConn_path_through hB2
        (fun h => hyz.symm (congrArg Subtype.val h)) hwBz hwBy
      let Q := (Lq.map Subtype.val).map Subtype.val
      have hLqH : IsSimplePath H z yH (Lq.map Subtype.val) :=
        hLq.map Subtype.val svi (fun _ _ h => h)
      have hQ : IsSimplePath G z.1 y Q :=
        hLqH.map Subtype.val svi (fun _ _ h => h)
      have hQ_len3 : 3 ≤ Q.length := by
        have hsub : ({z.1, y, wB.1} : Finset V) ⊆ Q.toFinset := by
          intro q hq; rw [List.mem_toFinset]
          rcases mem_insert.mp hq with rfl | h1
          · exact hQ.head_mem
          · rcases mem_insert.mp h1 with rfl | h2
            · exact hQ.last_mem
            · rw [mem_singleton.mp h2]
              exact List.mem_map.mpr ⟨wB, List.mem_map.mpr ⟨⟨wB, hwBB⟩, hwB_inQ, rfl⟩, rfl⟩
        have h3 : ({z.1, y, wB.1} : Finset V).card = 3 := by
          have hz_ne_y : z.1 ≠ y := fun h => hyz.symm (se h)
          have hz_ne_w : z.1 ≠ wB.1 := fun h => hwBz (se (se h.symm))
          have hy_ne_w : y ≠ wB.1 := fun h => hwBy (se (se h.symm))
          rw [card_insert_of_notMem (by simp [hz_ne_y, hz_ne_w]), card_pair hy_ne_w]
        have := card_le_card hsub
        have := List.toFinset_card_le Q
        omega
      have hmeet : ∀ w ∈ P, w ∈ Q → w = z.1 := by
        intro w hwP hwQ
        obtain ⟨wH, hwH_in, rfl⟩ := List.mem_map.mp hwQ
        obtain ⟨wB', _, rfl⟩ := List.mem_map.mp hwH_in
        rcases mem_insert.mp (hP_in wB'.1.1 hwP) with h1 | h2
        · exact absurd h1 wB'.1.2
        · rcases mem_insert.mp h2 with h3 | h4
          · exact h3
          · obtain ⟨q, hqOut, hqeq⟩ := mem_map.mp h4
            have hq_eq : q = wB'.1 := se hqeq
            exact absurd (mem_biUnion.mpr ⟨z, hzY, hq_eq ▸ hqOut⟩) (mem_sdiff.mp wB'.2).2
      obtain ⟨R, hR, _, hRlen, _⟩ := isSimplePath_splice_at hP hQ hmeet
      have := ctx.hno R hR
      simp only [P, List.length_map] at hRlen; omega
    · intro hcard1
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      rcases mem_inter.mp hw with ⟨hwF, hwS⟩
      have hdw := (mem_feasSet_iff.mp hwF).2.2
      obtain ⟨a, haEq⟩ := card_eq_one.mp hcard1
      have hwa : w = a := by rw [haEq, mem_singleton] at hwS; exact hwS
      have hnb_sub : G.neighborFinset w ⊆ {x, z.1} := by
        intro q hq
        have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hq
        by_cases hqx : q = x
        · rw [hqx]; exact mem_insert_self ..
        · by_cases hqz : q = z.1
          · rw [hqz]; exact mem_insert_of_mem (mem_singleton_self _)
          · have hqS : q ∈ SzV := hclosed w hwS q hqx hqz hwq
            rw [haEq, mem_singleton] at hqS
            exact absurd (hqS.trans hwa.symm ▸ hwq) (G.loopless.irrefl w)
      have hle := card_le_card hnb_sub
      rw [card_neighborFinset_eq_degree, ← gDeg_eq] at hle
      have : ({x, z.1} : Finset V).card ≤ 2 := card_le_two
      omega
  let S_adj : Finset {v : ↑{w : V | w ≠ x} // v ∈ (B : Set ↑{w : V | w ≠ x})} :=
    univ.filter fun v => v.1 = yH ∨ v.1 ∈ Y
  have hS_adj2 : 2 ≤ S_adj.card := by
    obtain ⟨z0, hz0Y⟩ := hYne
    have hyz0 : yH ≠ z0 := fun h => hy_notCut (h ▸ (mem_filter.mp hz0Y).2.1)
    have hsub : ({⟨yH, hyB⟩, ⟨z0, hYsubB hz0Y⟩} : Finset _) ⊆ S_adj := by
      intro q hq; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hq with rfl | h'
      · exact Or.inl rfl
      · rw [mem_singleton.mp h']; exact Or.inr hz0Y
    have := card_le_card hsub
    rw [card_pair (fun h => hyz0 (congrArg Subtype.val h))] at this; exact this
  let G' := addApex (H.induce (B : Set ↑{w : V | w ≠ x})) S_adj
  have h2' : IsTwoConn G' := isTwoConn_addApex hB2 hS_adj2
  let x' : Option {v : ↑{w : V | w ≠ x} // v ∈ (B : Set ↑{w : V | w ≠ x})} := none
  let y' : Option {v : ↑{w : V | w ≠ x} // v ∈ (B : Set ↑{w : V | w ≠ x})} := some ⟨yH, hyB⟩
  have hcard' : Fintype.card (Option {v : ↑{w : V | w ≠ x} // v ∈ (B : Set ↑{w : V | w ≠ x})}) = B.card + 1 := by
    rw [Fintype.card_option, card_coe_finset]
  let Ybig : Finset ↑{w : V | w ≠ x} := Y.filter fun z => 2 ≤ (outComp H yH z).card
  let Bval : Finset V := B.map vEmb
  let YbigV : Finset V := Ybig.map vEmb
  let Fkept : Finset V := (feasSet G x y k ∩ Bval) \ YbigV
  have hFkept_le : Fkept.card ≤ (feasSet G' x' y' (k - 1)).card := by
    refine card_le_card_of_injOn (fun w =>
      if h1 : w ≠ x then
        if h2 : (⟨w, h1⟩ : {v : V // v ≠ x}) ∈ B then some ⟨⟨w, h1⟩, h2⟩ else x' else x') ?_ ?_
    · intro w hw
      rcases mem_sdiff.mp hw with ⟨hwFB, hw_notYbig⟩
      rcases mem_inter.mp hwFB with ⟨hwF, hwBval⟩
      rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
      obtain ⟨wH, hwHB, hwHeq⟩ := mem_map.mp hwBval
      have hwH_eq : wH = ⟨w, hwx⟩ := se hwHeq
      have hwB : (⟨w, hwx⟩ : {v : V // v ≠ x}) ∈ B := hwH_eq ▸ hwHB
      simp only [dif_pos hwx, dif_pos hwB, mem_coe, mem_feasSet_iff]
      refine ⟨Option.some_ne_none _, fun h => hwy (congrArg Subtype.val (congrArg Subtype.val (Option.some.inj h))), ?_⟩
      have hdel_x := gDeg_del_vertex_ge G hwx
      have hHB_deg : gDeg H ⟨w, hwx⟩ - (if ⟨w, hwx⟩ ∈ Y then 1 else 0) ≤
          gDeg (H.induce (B : Set _)) ⟨⟨w, hwx⟩, hwB⟩ := by
        rw [gDeg_induce_eq, gDeg_eq, ← card_neighborFinset_eq_degree]
        dsimp only
        have hdiff := card_sdiff_add_card_inter (H.neighborFinset ⟨w, hwx⟩) B
        by_cases hwY : (⟨w, hwx⟩ : {v : V // v ≠ x}) ∈ Y
        · rw [if_pos hwY]
          have hout_card1 : (outComp H yH ⟨w, hwx⟩).card ≤ 1 := by
            by_contra hge2
            exact hw_notYbig (mem_map.mpr ⟨⟨w, hwx⟩, mem_filter.mpr ⟨hwY, by omega⟩, rfl⟩)
          have hout_sub : H.neighborFinset ⟨w, hwx⟩ \ B ⊆ outComp H yH ⟨w, hwx⟩ := by
            intro q hq
            rcases mem_sdiff.mp hq with ⟨hqN, hq_notB⟩
            have hqU : q ∈ Y.biUnion (outComp H yH) := by
              by_contra h'; exact hq_notB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
            obtain ⟨z, hzY, hqz⟩ := mem_biUnion.mp hqU
            have hw_eq_z := adj_outComp_blockOf hy_notCut hzY hqz hwB
              ((mem_neighborFinset H ⟨w, hwx⟩ q).mp hqN).symm
            exact hw_eq_z ▸ hqz
          have hle := card_le_card hout_sub
          omega
        · rw [if_neg hwY, Nat.sub_zero]
          have hsub : H.neighborFinset ⟨w, hwx⟩ ⊆ B := by
            intro q hq
            by_contra hq_notB
            have hqU : q ∈ Y.biUnion (outComp H yH) := by
              by_contra h'; exact hq_notB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
            obtain ⟨z, hzY, hqz⟩ := mem_biUnion.mp hqU
            have hw_eq_z := adj_outComp_blockOf hy_notCut hzY hqz hwB
              ((mem_neighborFinset H ⟨w, hwx⟩ q).mp hq).symm
            exact hwY (hw_eq_z ▸ hzY)
          rw [inter_eq_left.mpr hsub]
      have hG'_deg : gDeg G' (some ⟨⟨w, hwx⟩, hwB⟩) =
          gDeg (H.induce (B : Set ↑{t : V | t ≠ x})) ⟨⟨w, hwx⟩, hwB⟩ +
            (if (⟨⟨w, hwx⟩, hwB⟩ : {v : ↑{t : V | t ≠ x} // v ∈ (B : Set ↑{t : V | t ≠ x})}) ∈ S_adj then 1 else 0) :=
        gDeg_addApex_some (H.induce (B : Set ↑{t : V | t ≠ x})) S_adj ⟨⟨w, hwx⟩, hwB⟩
      have hS_iff : (⟨⟨w, hwx⟩, hwB⟩ : {v : ↑{t : V | t ≠ x} // v ∈ (B : Set ↑{t : V | t ≠ x})}) ∈ S_adj ↔
          (⟨w, hwx⟩ : ↑{t : V | t ≠ x}) ∈ Y := by
        simp only [S_adj, mem_filter, mem_univ, true_and]
        have hne : (⟨w, hwx⟩ : ↑{t : V | t ≠ x}) ≠ yH := fun h => hwy (congrArg Subtype.val h)
        simp [hne]
      rw [hG'_deg]
      by_cases hwY : (⟨w, hwx⟩ : ↑{t : V | t ≠ x}) ∈ Y
      · rw [if_pos hwY] at hHB_deg
        rw [if_pos (hS_iff.mpr hwY)]
        dsimp only [H] at hHB_deg ⊢; omega
      · rw [if_neg hwY, Nat.sub_zero] at hHB_deg
        rw [if_neg (fun h => hwY (hS_iff.mp h)), add_zero]
        dsimp only [H] at hHB_deg ⊢; omega
    · intro w1 hw1 w2 hw2 heq
      have hw1F := (mem_inter.mp (mem_sdiff.mp hw1).1).1
      have hw2F := (mem_inter.mp (mem_sdiff.mp hw2).1).1
      have h1x : w1 ≠ x := (mem_feasSet_iff.mp hw1F).1
      have h2x : w2 ≠ x := (mem_feasSet_iff.mp hw2F).1
      obtain ⟨w1H, hw1HB, hw1Heq⟩ := mem_map.mp (mem_inter.mp (mem_sdiff.mp hw1).1).2
      obtain ⟨w2H, hw2HB, hw2Heq⟩ := mem_map.mp (mem_inter.mp (mem_sdiff.mp hw2).1).2
      have h1B : (⟨w1, h1x⟩ : {v : V // v ≠ x}) ∈ B := (se hw1Heq : w1H = ⟨w1, h1x⟩) ▸ hw1HB
      have h2B : (⟨w2, h2x⟩ : {v : V // v ≠ x}) ∈ B := (se hw2Heq : w2H = ⟨w2, h2x⟩) ▸ hw2HB
      simp only [dif_pos h1x, dif_pos h1B, dif_pos h2x, dif_pos h2B, Option.some.injEq,
        Subtype.mk.injEq] at heq
      exact heq
  have hFkept_count : B.card ≤ 2 * Fkept.card := by
    have hpart := card_blockOf_add_sum_outComp hHconn hy_notCut
    change B.card + ∑ z ∈ Y, (outComp H yH z).card = Fintype.card {v : V // v ≠ x} at hpart
    rw [hHcard] at hpart
    have hdisj_Y : Set.PairwiseDisjoint (Y : Set ↑{w : V | w ≠ x})
        (fun z => feasSet G x y k ∩ (outComp H yH z).map vEmb) := by
      intro z1 hz1 z2 hz2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨a1, ha1, rfl⟩ := mem_map.mp (mem_inter.mp hw1).2
      obtain ⟨a2, ha2, haEq⟩ := mem_map.mp (mem_inter.mp hw2).2
      have h12 : a2 = a1 := se haEq
      exact Finset.disjoint_left.mp (outComp_disjoint hHconn hy_notCut hz1 hz2 hne) ha1 (h12 ▸ ha2)
    have hdisj_B : Disjoint (feasSet G x y k ∩ Bval)
        (Y.biUnion fun z => feasSet G x y k ∩ (outComp H yH z).map vEmb) := by
      rw [Finset.disjoint_left]
      intro w hwB hwU
      obtain ⟨z, hzY, hwz⟩ := mem_biUnion.mp hwU
      obtain ⟨a1, ha1, rfl⟩ := mem_map.mp (mem_inter.mp hwB).2
      obtain ⟨a2, ha2, haEq⟩ := mem_map.mp (mem_inter.mp hwz).2
      have h12 : a2 = a1 := se haEq
      exact (mem_sdiff.mp ha1).2 (mem_biUnion.mpr ⟨z, hzY, h12 ▸ ha2⟩)
    have hF_sub : feasSet G x y k ⊆ (feasSet G x y k ∩ Bval) ∪
        (Y.biUnion fun z => feasSet G x y k ∩ (outComp H yH z).map vEmb) := by
      intro w hw
      have hwx : w ≠ x := (mem_feasSet_iff.mp hw).1
      by_cases hwB : (⟨w, hwx⟩ : {v : V // v ≠ x}) ∈ B
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, mem_map.mpr ⟨⟨w, hwx⟩, hwB, rfl⟩⟩)
      · have hwU : (⟨w, hwx⟩ : {v : V // v ≠ x}) ∈ Y.biUnion (outComp H yH) := by
          by_contra h'; exact hwB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
        obtain ⟨z, hzY, hwz⟩ := mem_biUnion.mp hwU
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨z, hzY, mem_inter.mpr ⟨hw, mem_map.mpr ⟨⟨w, hwx⟩, hwz, rfl⟩⟩⟩)
    have hF_le_sum : (feasSet G x y k).card ≤ (feasSet G x y k ∩ Bval).card +
        ∑ z ∈ Y, (feasSet G x y k ∩ (outComp H yH z).map vEmb).card := by
      calc (feasSet G x y k).card
          ≤ ((feasSet G x y k ∩ Bval) ∪ _).card := card_le_card hF_sub
        _ = (feasSet G x y k ∩ Bval).card + _ := card_union_of_disjoint hdisj_B
        _ = _ := by rw [card_biUnion hdisj_Y]
    have hkept_ge : (feasSet G x y k ∩ Bval).card ≤ Fkept.card + Ybig.card := by
      have h1 := card_sdiff_add_card_inter (feasSet G x y k ∩ Bval) YbigV
      have h2 : ((feasSet G x y k ∩ Bval) ∩ YbigV).card ≤ YbigV.card := card_le_card inter_subset_right
      have h3 : YbigV.card = Ybig.card := card_map _
      change Fkept.card + _ = _ at h1; omega
    have hterm : ∀ z ∈ Y,
        2 * (feasSet G x y k ∩ (outComp H yH z).map vEmb).card +
          (if z ∈ Ybig then 2 else 0) ≤ (outComp H yH z).card := by
      intro z hzY
      have hp := hGz_props z hzY
      dsimp only at hp
      have hcm : ((outComp H yH z).map vEmb).card = (outComp H yH z).card :=
        card_map _
      have hpos : 1 ≤ (outComp H yH z).card := card_pos.mpr
        (outComp_nonempty hy_notCut (mem_filter.mp hzY).2.1)
      by_cases hbig : 2 ≤ (outComp H yH z).card
      · have hzbig : z ∈ Ybig := mem_filter.mpr ⟨hzY, hbig⟩
        rw [if_pos hzbig]
        have := hp.2.2.2.2.2.1 (by omega)
        omega
      · have hznbig : z ∉ Ybig := fun h => hbig (mem_filter.mp h).2
        rw [if_neg hznbig, add_zero]
        have := hp.2.2.2.2.2.2 (by omega)
        omega
    have hsum_le : ∑ z ∈ Y, (2 * (feasSet G x y k ∩ (outComp H yH z).map vEmb).card +
        (if z ∈ Ybig then 2 else 0)) ≤ ∑ z ∈ Y, (outComp H yH z).card :=
      sum_le_sum hterm
    rw [sum_add_distrib, ← mul_sum] at hsum_le
    have hsum_big : ∑ z ∈ Y, (if z ∈ Ybig then 2 else 0) = 2 * Ybig.card := by
      rw [← sum_filter]
      have hfeq : Y.filter (fun z => z ∈ Ybig) = Ybig := by
        ext z; simp [Ybig]
      rw [hfeq, sum_const, smul_eq_mul]; ring
    rw [hsum_big] at hsum_le
    have := ctx.hdeg
    omega
  obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 1) (by omega) (B.card + 1) G' (a := x') (b := y')
    (Option.some_ne_none _).symm h2' hcard' (by omega)
  cases Lp with
  | nil => exact absurd rfl hLp.ne_nil
  | cons p0 pt =>
    have hp0 : p0 = none := Option.some.inj hLp.2.1
    subst hp0
    cases pt with
    | nil => have h := hLp.2.2.1; simp [y'] at h
    | cons p1 pt' =>
      have hch1 := List.isChain_cons_cons.mp hLp.2.2.2
      have hnd1 := List.nodup_cons.mp hLp.1
      cases p1 with
      | none => exact absurd (List.mem_cons_self ..) hnd1.1
      | some zB =>
        have hzB_adj : zB ∈ S_adj := hch1.1
        have hzB_ne_y : zB.1 ≠ yH := by
          intro heq
          have h1 : some zB = y' := congrArg some (se heq)
          have htail : IsSimplePath G' (some zB) y' (some zB :: pt') :=
            ⟨hnd1.2, rfl, by simpa using hLp.2.2.1, hch1.2⟩
          cases pt' with
          | nil => simp at hLplen; omega
          | cons q qt =>
            have hy_mem : y' ∈ q :: qt := by
              have := htail.2.2.1; rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at this
              exact List.mem_of_getLast? this
            exact (List.nodup_cons.mp hnd1.2).1 (h1 ▸ hy_mem)
        have hzY : zB.1 ∈ Y := ((mem_filter.mp hzB_adj).2).resolve_left hzB_ne_y
        have hlast : (some zB :: pt').getLast? = some y' := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] using hLp.2.2.1
        obtain ⟨P2B, hP2B, hP2Blen, _⟩ := addApex_drop_none (some zB :: pt') zB
          ⟨hnd1.2, rfl, hlast, hch1.2⟩ hnd1.1
        have hP2H : IsSimplePath H zB.1 yH (P2B.map Subtype.val) :=
          hP2B.map Subtype.val svi (fun _ _ h => h)
        let P2 := (P2B.map Subtype.val).map Subtype.val
        have hP2 : IsSimplePath G zB.1.1 y P2 :=
          hP2H.map Subtype.val svi (fun _ _ h => h)
        have hP2len : k ≤ P2.length + 1 := by
          simp only [P2, List.length_map, hP2Blen]
          simp only [List.length_cons] at hLplen ⊢; omega
        have hp := hGz_props zB.1 hzY
        dsimp only at hp
        let SzV := (outComp H yH zB.1).map vEmb
        let Uz : Finset V := insert x (insert zB.1.1 SzV)
        let xU : {v : V // v ∈ (Uz : Set V)} := ⟨x, miS ..⟩
        let zU : {v : V // v ∈ (Uz : Set V)} := ⟨zB.1.1, miM (miS ..)⟩
        let Gz := addEdge (G.induce (Uz : Set V)) xU zU
        have hGz2 : IsTwoConn Gz := isTwoConn_twoCut_side ctx.h2 zB.1.2.symm hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1
        obtain ⟨w0, hw0S⟩ := hp.1
        let wU : {v : V // v ∈ (Uz : Set V)} := ⟨w0, miM (miM hw0S)⟩
        have hwUx : wU ≠ xU := fun h => hp.2.1 ((show w0 = x from congrArg Subtype.val h) ▸ hw0S)
        have hwUz : wU ≠ zU := fun h => hp.2.2.1 ((show w0 = zB.1.1 from congrArg Subtype.val h) ▸ hw0S)
        have hxzU : xU ≠ zU := fun h => zB.1.2.symm (congrArg Subtype.val h)
        obtain ⟨Lq, hLq, hwU_inQ⟩ := twoConn_path_through hGz2 hxzU hwUx hwUz
        have hLq_len3 : 3 ≤ Lq.length := by
          have hsub : ({xU, zU, wU} : Finset _) ⊆ Lq.toFinset := by
            intro q hq; rw [List.mem_toFinset]
            rcases mem_insert.mp hq with rfl | h1
            · exact hLq.head_mem
            · rcases mem_insert.mp h1 with rfl | h2
              · exact hLq.last_mem
              · rw [mem_singleton.mp h2]; exact hwU_inQ
          have h3 : ({xU, zU, wU} : Finset _).card = 3 := by
            rw [card_insert_of_notMem (by simp [hxzU, hwUx.symm]),
              card_pair hwUz.symm]
          have := card_le_card hsub; have := List.toFinset_card_le Lq; omega
        have hLq_ind : IsSimplePath (G.induce (Uz : Set V)) xU zU Lq :=
          isSimplePath_addEdge_endpoints hLq hLq_len3
        let Q := Lq.map Subtype.val
        have hQ : IsSimplePath G x zB.1.1 Q := hLq_ind.map Subtype.val svi (fun _ _ h => h)
        have hmeet : ∀ w ∈ Q, w ∈ P2 → w = zB.1.1 := by
          intro w hwQ hwP2
          obtain ⟨wU', _, rfl⟩ := List.mem_map.mp hwQ
          obtain ⟨wH, hwH_in, hwHeq⟩ := List.mem_map.mp hwP2
          obtain ⟨wB', _, rfl⟩ := List.mem_map.mp hwH_in
          have hweq : wB'.1.1 = wU'.1 := hwHeq
          rcases mem_insert.mp wU'.2 with h1 | h2
          · exact absurd (hweq.trans h1) wB'.1.2
          · rcases mem_insert.mp h2 with h3 | h4
            · exact h3
            · obtain ⟨q, hqOut, hqeq⟩ := mem_map.mp h4
              have hq_eq : q = wB'.1 := se (hqeq.trans hweq.symm)
              exact absurd (mem_biUnion.mpr ⟨zB.1, hzY, hq_eq ▸ hqOut⟩) (mem_sdiff.mp wB'.2).2
        obtain ⟨R, hR, _, hRlen, _⟩ := isSimplePath_splice_at hQ hP2 hmeet
        have := ctx.hno R hR
        simp only [Q, List.length_map] at hRlen; omega
private lemma claim6_feas_exact [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y) :
    2 * (feasSet G x y k).card = n - 1 ∧
      ∀ w : V, G.Adj x w → w ≠ y → w ∈ feasSet G x y k := by
  classical
  have h2del : IsTwoConn (G.induce {v : V | v ≠ x}) := claim5_del_x_twoConn ctx hk5 hxy_adj
  have hcard' : Fintype.card {v : V // v ≠ x} = n - 1 := by rw [card_subtype_ne, ctx.hcard]
  have hcontra : ∀ (x' : V), G.Adj x x' → x' ≠ y →
      (x' ∉ feasSet G x y k ∨ n ≤ 2 * (feasSet G x y k).card) → False := by
    intro x' hxx' hx'y hcond
    let G' := G.induce {v : V | v ≠ x}
    let x'H : {v : V // v ≠ x} := ⟨x', hxx'.ne.symm⟩
    let yH : {v : V // v ≠ x} := ⟨y, ctx.hxy.symm⟩
    have hF_le : ((feasSet G x y k).erase x').card ≤ (feasSet G' x'H yH (k - 1)).card := by
      refine card_le_card_of_injOn (fun w => if h : w ≠ x then ⟨w, h⟩ else x'H) ?_ ?_
      · intro w hw
        rcases mem_erase.mp hw with ⟨hwx', hwF⟩
        rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
        simp only [dif_pos hwx, mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hwx' (congrArg Subtype.val h), fun h => hwy (congrArg Subtype.val h), ?_⟩
        have hdel := gDeg_del_vertex_ge G hwx
        dsimp only [G']; omega
      · intro w1 hw1 w2 hw2 heq
        have h1 : w1 ≠ x := (mem_feasSet_iff.mp (mem_erase.mp hw1).2).1
        have h2' : w2 ≠ x := (mem_feasSet_iff.mp (mem_erase.mp hw2).2).1
        simp only [dif_pos h1, dif_pos h2', Subtype.mk.injEq] at heq; exact heq
    have hdeg' : (n - 1) - 1 ≤ 2 * (feasSet G' x'H yH (k - 1)).card := by
      rcases hcond with hnf | hbig
      · rw [erase_eq_of_notMem hnf] at hF_le; have := ctx.hdeg; omega
      · have := card_erase_le (s := feasSet G x y k) (a := x')
        by_cases hx'F : x' ∈ feasSet G x y k
        · rw [card_erase_of_mem hx'F] at hF_le; omega
        · rw [erase_eq_of_notMem hx'F] at hF_le; omega
    obtain ⟨L', hL', hlen'⟩ := ctx.ih_k (k - 1) (by omega) (n - 1) G' (a := x'H) (b := yH)
      (fun h => hx'y (congrArg Subtype.val h)) h2del hcard' hdeg'
    have hLG : IsSimplePath G x' y (L'.map Subtype.val) :=
      hL'.map Subtype.val svi (fun _ _ h => h)
    have hx_not : x ∉ L'.map Subtype.val := fun h => by
      obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact w.2 hw
    have hP := isSimplePath_cons hxx' hx_not hLG
    have := ctx.hno _ hP; simp at this; omega
  constructor
  · by_contra hne
    have hbig : n ≤ 2 * (feasSet G x y k).card := by have := ctx.hdeg; omega
    have hx2 := claim4_xy_two_nb ctx hk5 hxy_adj
    obtain ⟨x', hx'⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y).card)
    rcases mem_erase.mp hx' with ⟨hx'y, hx'N⟩
    exact hcontra x' ((mem_neighborFinset G x x').mp hx'N) hx'y (Or.inr hbig)
  · intro w hxw hwy
    by_contra hnf
    exact hcontra w hxw hwy (Or.inl hnf)
private lemma claim7_common_nb [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y u : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hnonfeas : gDeg G u < k) :
    2 ≤ (by classical exact (G.neighborFinset x ∩ G.neighborFinset u).card) := by
  classical
  have hn6 : 6 ≤ n := six_le_n ctx hk5
  have h6x := claim6_feas_exact ctx hk5 hxy_adj
  have h6y := claim6_feas_exact ctx.symm hk5 hxy_adj.symm
  have hnot_xu : ¬ G.Adj x u := fun hxu => by
    have := (mem_feasSet_iff.mp (h6x.2 u hxu huy)).2.2; omega
  have hnot_yu : ¬ G.Adj y u := fun hyu => by
    have := (mem_feasSet_iff.mp (h6y.2 u hyu hux)).2.2; omega
  by_contra hlt
  let I := G.neighborFinset x ∩ G.neighborFinset u
  have hltI : ¬ 2 ≤ I.card := hlt
  have hx'_ex : ∃ x' : V, G.Adj x x' ∧ x' ≠ y ∧ x' ≠ u ∧ ∀ z ∈ I, z = x' := by
    by_cases hIne : I.Nonempty
    · have hI1 : I.card = 1 := by have := card_pos.mpr hIne; omega
      obtain ⟨x', hx'Eq⟩ := card_eq_one.mp hI1
      have hx'I : x' ∈ I := by rw [hx'Eq]; exact mem_singleton_self x'
      rcases mem_inter.mp hx'I with ⟨hx'Nx, hx'Nu⟩
      have hxx' : G.Adj x x' := (mem_neighborFinset G x x').mp hx'Nx
      have hux' : G.Adj u x' := (mem_neighborFinset G u x').mp hx'Nu
      refine ⟨x', hxx', fun h => hnot_yu (h ▸ hux'.symm), hux'.ne.symm, fun z hz => ?_⟩
      rw [hx'Eq, mem_singleton] at hz; exact hz
    · rw [not_nonempty_iff_eq_empty] at hIne
      have hx2 := claim4_xy_two_nb ctx hk5 hxy_adj
      obtain ⟨x', hx'⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y).card)
      rcases mem_erase.mp hx' with ⟨hx'y, hx'N⟩
      have hxx' : G.Adj x x' := (mem_neighborFinset G x x').mp hx'N
      exact ⟨x', hxx', hx'y, fun h => hnot_xu (h ▸ hxx'), fun z hz => by rw [hIne] at hz; exact absurd hz (Finset.notMem_empty _)⟩
  obtain ⟨x', hxx', hx'y, hx'u, hI_only⟩ := hx'_ex
  let H := G.induce {v : V | v ≠ x}
  have hH2 : IsTwoConn H := claim5_del_x_twoConn ctx hk5 hxy_adj
  have hHcard : Fintype.card {v : V // v ≠ x} = n - 1 := by rw [card_subtype_ne, ctx.hcard]
  let uH : {v : V // v ≠ x} := ⟨u, hux⟩
  have hu_clique : ∀ a b : {v : V // v ≠ x}, H.Adj uH a → H.Adj uH b → a ≠ b → H.Adj a b :=
    fun a b hua hub hab => claim3_nonfeas_clique ctx hk5 hxy_adj hux huy hnonfeas a.1 b.1 hua hub
      (fun h => hab (se h))
  let G' := H.induce {v : ↑{w : V | w ≠ x} | v ≠ uH}
  have h2' : IsTwoConn G' := isTwoConn_del_clique_nhbd hH2
    (by change 4 ≤ Fintype.card {v : V // v ≠ x}; omega) hu_clique
  let x'' : {w : {v : V // v ≠ x} // w ≠ uH} := ⟨⟨x', hxx'.ne.symm⟩, fun h => hx'u (congrArg Subtype.val h)⟩
  let y'' : {w : {v : V // v ≠ x} // w ≠ uH} := ⟨⟨y, ctx.hxy.symm⟩, fun h => huy (congrArg Subtype.val h).symm⟩
  have hcard' : Fintype.card {w : {v : V // v ≠ x} // w ≠ uH} = n - 2 := by
    rw [card_subtype_ne, hHcard]; omega
  have hF_le : ((feasSet G x y k).erase x').card ≤ (feasSet G' x'' y'' (k - 1)).card := by
    refine card_le_card_of_injOn (fun w =>
      if h1 : w ≠ x then
        if h2 : (⟨w, h1⟩ : {v : V // v ≠ x}) ≠ uH then ⟨⟨w, h1⟩, h2⟩ else x'' else x'') ?_ ?_
    · intro w hw
      rcases mem_erase.mp hw with ⟨hwx', hwF⟩
      rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
      have hwu : w ≠ u := fun h => by subst h; omega
      have hwuH : (⟨w, hwx⟩ : {v : V // v ≠ x}) ≠ uH := fun h => hwu (congrArg Subtype.val h)
      simp only [dif_pos hwx, dif_pos hwuH, mem_coe, mem_feasSet_iff]
      refine ⟨fun h => hwx' (congrArg Subtype.val (congrArg Subtype.val h)),
        fun h => hwy (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
      have hnot_both : ¬ (G.Adj x w ∧ G.Adj u w) := fun ⟨hxw, huw⟩ =>
        hwx' (hI_only w (mem_inter.mpr
          ⟨(mem_neighborFinset G x w).mpr hxw,
           (mem_neighborFinset G u w).mpr huw⟩))
      by_cases hxw : G.Adj x w
      · have hnuw : ¬ H.Adj uH ⟨w, hwx⟩ := fun h => hnot_both ⟨hxw, h⟩
        have hdel1 := gDeg_del_vertex_adj G hwx hxw
        have hdel2 := gDeg_del_vertex_not_adj H hwuH hnuw
        dsimp only [G', H] at hdel2 ⊢; omega
      · have hdel1 := gDeg_del_vertex_not_adj G hwx hxw
        have hdel2 := gDeg_del_vertex_ge H hwuH
        dsimp only [G', H] at hdel2 ⊢; omega
    · intro w1 hw1 w2 hw2 heq
      rcases mem_feasSet_iff.mp (mem_erase.mp hw1).2 with ⟨h1x, _, hdw1⟩
      rcases mem_feasSet_iff.mp (mem_erase.mp hw2).2 with ⟨h2x, _, hdw2⟩
      have h1u : (⟨w1, h1x⟩ : {v : V // v ≠ x}) ≠ uH := fun h => by
        have : w1 = u := congrArg Subtype.val h; subst this; omega
      have h2u : (⟨w2, h2x⟩ : {v : V // v ≠ x}) ≠ uH := fun h => by
        have : w2 = u := congrArg Subtype.val h; subst this; omega
      simp only [dif_pos h1x, dif_pos h1u, dif_pos h2x, dif_pos h2u, Subtype.mk.injEq] at heq
      exact heq
  have hF_ge : (feasSet G x y k).card - 1 ≤ (feasSet G' x'' y'' (k - 1)).card := by
    by_cases hx'F : x' ∈ feasSet G x y k
    · rw [card_erase_of_mem hx'F] at hF_le; exact hF_le
    · rw [erase_eq_of_notMem hx'F] at hF_le; omega
  obtain ⟨L', hL', hlen'⟩ := ctx.ih_k (k - 1) (by omega) (n - 2) G' (a := x'') (b := y'')
    (fun h => hx'y (congrArg Subtype.val (congrArg Subtype.val h))) h2' hcard'
    (by have := ctx.hdeg; omega)
  have hLH : IsSimplePath H ⟨x', hxx'.ne.symm⟩ ⟨y, ctx.hxy.symm⟩ (L'.map Subtype.val) :=
    L'.map Subtype.val |> fun _ => hL'.map Subtype.val svi (fun _ _ h => h)
  have hLG : IsSimplePath G x' y ((L'.map Subtype.val).map Subtype.val) :=
    hLH.map Subtype.val svi (fun _ _ h => h)
  have hx_not : x ∉ (L'.map Subtype.val).map Subtype.val := fun h => by
    obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact w.2 hw
  have hP := isSimplePath_cons hxx' hx_not hLG
  have := ctx.hno _ hP; simp only [List.length_cons, List.length_map] at this; omega
private lemma del_xx'_props [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y x' : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y) (hxx' : G.Adj x x') :
    let H2 := G.induce {v : V | v ≠ x ∧ v ≠ x'}
    H2.Connected ∧
      Fintype.card {v : V // v ≠ x ∧ v ≠ x'} = n - 2 ∧
      (∀ (w : V) (hwx : w ≠ x) (hwx' : w ≠ x'),
        gDeg G w ≤ gDeg H2 ⟨w, hwx, hwx'⟩ + 2) := by
  classical
  intro H2
  have hGx2 : IsTwoConn (G.induce {v : V | v ≠ x}) := claim5_del_x_twoConn ctx hk5 hxy_adj
  have hconn2 : ((G.induce {v : V | v ≠ x}).induce {w | w ≠ ⟨x', hxx'.ne.symm⟩}).Connected :=
    hGx2.2 ⟨x', hxx'.ne.symm⟩
  have hH2_conn : H2.Connected := by
    let toFun : {w : ↑{v : V | v ≠ x} // w ≠ ⟨x', hxx'.ne.symm⟩} → {v : V // v ≠ x ∧ v ≠ x'} :=
      fun w => ⟨w.1.1, w.1.2, fun h => w.2 (se h)⟩
    let invFun : {v : V // v ≠ x ∧ v ≠ x'} → {w : ↑{v : V | v ≠ x} // w ≠ ⟨x', hxx'.ne.symm⟩} :=
      fun v => ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
    have hne : Nonempty {v : V // v ≠ x ∧ v ≠ x'} := ⟨toFun hconn2.nonempty.some⟩
    refine mk_connected hne fun a b => ?_
    obtain ⟨p⟩ := hconn2 (invFun a) (invFun b)
    exact ⟨(p.map (⟨toFun, fun h => h⟩ : _ →g H2)).copy (se rfl) (se rfl)⟩
  have hcard2 : Fintype.card {v : V // v ≠ x ∧ v ≠ x'} = n - 2 := by
    have h1 : Fintype.card {v : V // v ≠ x ∧ v ≠ x'} = (univ \ ({x, x'} : Finset V)).card := by
      rw [← card_coe_finset]
      refine Fintype.card_congr
        { toFun := fun v => ⟨v.1, mem_sdiff.mpr ⟨mem_univ _, by simp [v.2.1, v.2.2]⟩⟩
          invFun := fun v => ⟨v.1, by
            have h := (mem_sdiff.mp v.2).2
            simp only [mem_insert, mem_singleton, not_or] at h
            exact h⟩
          left_inv := fun _ => se rfl
          right_inv := fun _ => se rfl }
    rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, ctx.hcard,
      card_pair hxx'.ne]
  have hdeg2 : ∀ (w : V) (hwx : w ≠ x) (hwx' : w ≠ x'),
      gDeg G w ≤ gDeg H2 ⟨w, hwx, hwx'⟩ + 2 := by
    intro w hwx hwx'
    rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree]
    have hbij : (H2.neighborFinset ⟨w, hwx, hwx'⟩).card =
        (G.neighborFinset w \ ({x, x'} : Finset V)).card := by
      refine card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        exact mem_sdiff.mpr ⟨(mem_neighborFinset G w z.1).mpr
          ((mem_neighborFinset H2 ⟨w, hwx, hwx'⟩ z).mp hz),
          by simp [z.2.1, z.2.2]⟩
      · intro z1 _ z2 _ h; exact se h
      · intro z hz
        rcases mem_sdiff.mp hz with ⟨hzN, hzNot⟩
        simp only [mem_insert, mem_singleton, not_or] at hzNot
        exact ⟨⟨z, hzNot.1, hzNot.2⟩,
          (mem_neighborFinset H2 ⟨w, hwx, hwx'⟩ ⟨z, hzNot.1, hzNot.2⟩).mpr
            ((mem_neighborFinset G w z).mp hzN), rfl⟩
    rw [hbij]
    have hdiff := card_sdiff_add_card_inter (G.neighborFinset w) ({x, x'} : Finset V)
    have hle : (G.neighborFinset w ∩ ({x, x'} : Finset V)).card ≤ ({x, x'} : Finset V).card :=
      card_le_card inter_subset_right
    have h2c : ({x, x'} : Finset V).card ≤ 2 := card_le_two
    omega
  exact ⟨hH2_conn, hcard2, hdeg2⟩
private lemma isTwoConn_twoCut_side_del_x [Fintype V] [DecidableEq V] {k n : ℕ}
    {G : SimpleGraph V} {x y a b : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b)
    {S : Finset V} (hSne : S.Nonempty) (hxS : x ∉ S) (haS : a ∉ S) (hbS : b ∉ S)
    (hclosed : ∀ u ∈ S, ∀ w : V, w ≠ x → w ≠ a → w ≠ b → G.Adj u w → w ∈ S) :
    let U : Finset V := insert a (insert b S)
    IsTwoConn (addEdge (G.induce (U : Set V))
      ⟨a, miS ..⟩ ⟨b, miM (miS ..)⟩) := by
  classical
  intro U
  let Hx := G.induce {v : V | v ≠ x}
  have hHx2 : IsTwoConn Hx := claim5_del_x_twoConn ctx hk5 hxy_adj
  let aH : ↑{v : V | v ≠ x} := ⟨a, hax⟩
  let bH : ↑{v : V | v ≠ x} := ⟨b, hbx⟩
  let SH : Finset ↑{v : V | v ≠ x} := univ.filter fun v => v.1 ∈ S
  have hSH_ne : SH.Nonempty := by
    obtain ⟨w, hwS⟩ := hSne
    have hwx : w ≠ x := fun h => hxS (h ▸ hwS)
    exact ⟨⟨w, hwx⟩, mem_filter.mpr ⟨mem_univ _, hwS⟩⟩
  have haSH : aH ∉ SH := fun h => haS (mem_filter.mp h).2
  have hbSH : bH ∉ SH := fun h => hbS (mem_filter.mp h).2
  have hSH_closed : ∀ u ∈ SH, ∀ w : ↑{v : V | v ≠ x}, w ≠ aH → w ≠ bH → Hx.Adj u w → w ∈ SH := by
    intro u hu w hwa hwb huw
    exact mem_filter.mpr ⟨mem_univ _,
      hclosed u.1 (mem_filter.mp hu).2 w.1 w.2
        (fun h => hwa (se h)) (fun h => hwb (se h)) huw⟩
  let UH : Finset ↑{v : V | v ≠ x} := insert aH (insert bH SH)
  have h2H := isTwoConn_twoCut_side hHx2 (fun h => hab (congrArg Subtype.val h))
    hSH_ne haSH hbSH hSH_closed
  let aUH : {v : ↑{v : V | v ≠ x} // v ∈ (UH : Set _)} := ⟨aH, miS ..⟩
  let bUH : {v : ↑{v : V | v ≠ x} // v ∈ (UH : Set _)} := ⟨bH, miM (miS ..)⟩
  let aU : {v : V // v ∈ (U : Set V)} := ⟨a, miS ..⟩
  let bU : {v : V // v ∈ (U : Set V)} := ⟨b, miM (miS ..)⟩
  have hU_notx : ∀ v ∈ U, v ≠ x := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h1
    · exact hax
    · rcases mem_insert.mp h1 with rfl | hvS
      · exact hbx
      · exact fun h => hxS (h ▸ hvS)
  let toFun : {v : ↑{v : V | v ≠ x} // v ∈ (UH : Set _)} → {v : V // v ∈ (U : Set V)} := fun v =>
    ⟨v.1.1, by
      rcases mem_insert.mp v.2 with h1 | h2
      · rw [congrArg Subtype.val h1]; exact mem_insert_self ..
      · rcases mem_insert.mp h2 with h3 | h4
        · rw [congrArg Subtype.val h3]; exact mem_insert_of_mem (mem_insert_self ..)
        · exact miM (miM (mem_filter.mp h4).2)⟩
  let invFun : {v : V // v ∈ (U : Set V)} → {v : ↑{v : V | v ≠ x} // v ∈ (UH : Set _)} := fun v =>
    ⟨⟨v.1, hU_notx v.1 v.2⟩, by
      rcases mem_insert.mp v.2 with h1 | h2
      · exact (se h1 : (⟨v.1, hU_notx v.1 v.2⟩ : ↑{w : V | w ≠ x}) = aH) ▸ miS ..
      · rcases mem_insert.mp h2 with h3 | h4
        · exact (se h3 : (⟨v.1, hU_notx v.1 v.2⟩ : ↑{w : V | w ≠ x}) = bH) ▸
            miM (miS ..)
        · exact miM (miM
            (mem_filter.mpr ⟨mem_univ _, h4⟩))⟩
  let e : {v : ↑{v : V | v ≠ x} // v ∈ (UH : Set _)} ≃ {v : V // v ∈ (U : Set V)} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun _ => se (se rfl)
      right_inv := fun _ => se rfl }
  let gIso : addEdge (Hx.induce (UH : Set _)) aUH bUH ≃g addEdge (G.induce (U : Set V)) aU bU :=
    { toEquiv := e
      map_rel_iff' := by
        intro p q
        simp only [addEdge_adj_iff, induce_adj, Hx, e, toFun, aUH, bUH, aU, bU, aH, bH,
          Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff] }
  exact isTwoConn_of_equiv gIso h2H
private lemma exists_adj_of_closed_del_x [Fintype V] [DecidableEq V] {k n : ℕ}
    {G : SimpleGraph V} {x y a b : V}
    (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b)
    {S : Finset V} (hSne : S.Nonempty) (hxS : x ∉ S) (haS : a ∉ S) (hbS : b ∉ S)
    (hclosed : ∀ u ∈ S, ∀ w : V, w ≠ x → w ≠ a → w ≠ b → G.Adj u w → w ∈ S) :
    ∃ w ∈ S, G.Adj a w := by
  classical
  have hGx2 : IsTwoConn (G.induce {v : V | v ≠ x}) := claim5_del_x_twoConn ctx hk5 hxy_adj
  obtain ⟨u0, hu0S⟩ := hSne
  have hu0x : u0 ≠ x := fun h => hxS (h ▸ hu0S)
  have hu0b : u0 ≠ b := fun h => hbS (h ▸ hu0S)
  let bH : ↑{v : V | v ≠ x} := ⟨b, hbx⟩
  obtain ⟨p⟩ := hGx2.2 bH ⟨⟨u0, hu0x⟩, fun h => hu0b (congrArg Subtype.val h)⟩
    ⟨⟨a, hax⟩, fun h => hab (congrArg Subtype.val h)⟩
  have hstep : ∀ {p1 p2 : ↑{w : ↑{v : V | v ≠ x} | w ≠ bH}}
      (r : ((G.induce {v : V | v ≠ x}).induce {w : ↑{v : V | v ≠ x} | w ≠ bH}).Walk p1 p2),
      p1.1.1 ∈ S → p2.1.1 ∉ S → ∃ w ∈ S, G.Adj a w := by
    intro p1 p2 r
    induction r with
    | nil => intro h1 h2; exact absurd h1 h2
    | @cons q1 q2 _ h12 _ ih =>
      intro hq1 hnot
      by_cases hq2 : q2.1.1 ∈ S
      · exact ih hq2 hnot
      · have hq2a : q2.1.1 = a := by
          by_contra hne
          exact hq2 (hclosed q1.1.1 hq1 q2.1.1 q2.1.2 hne (fun h => q2.2 (se h)) h12)
        have h12G : G.Adj q1.1.1 q2.1.1 := h12
        exact ⟨q1.1.1, hq1, (hq2a ▸ h12G).symm⟩
  exact hstep p hu0S haS
private lemma claim8_del_xx'_sep [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V}
    {x y u0 x' : V} (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hu0x : u0 ≠ x) (hu0y : u0 ≠ y) (hu0_nf : gDeg G u0 < k)
    (hxx' : G.Adj x x') (hu0x' : G.Adj u0 x') (hx'y : x' ≠ y) :
    let H2 := G.induce {v : V | v ≠ x ∧ v ≠ x'}
    IsSeparable H2 ∧ ¬ IsCutVertex H2 ⟨y, ctx.hxy.symm, hx'y.symm⟩ := by
  classical
  intro H2
  have hn6 : 6 ≤ n := six_le_n ctx hk5
  have h6x := claim6_feas_exact ctx hk5 hxy_adj
  have h6y := claim6_feas_exact ctx.symm hk5 hxy_adj.symm
  have hx'F : x' ∈ feasSet G x y k := h6x.2 x' hxx' hx'y
  obtain ⟨hH2_conn, hH2_card, hH2_deg⟩ := del_xx'_props ctx hk5 hxy_adj hxx'
  let yH2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨y, ctx.hxy.symm, hx'y.symm⟩
  have hsep : IsSeparable H2 := by
    by_contra hns
    have hH2_2 : IsTwoConn H2 := (isTwoConn_iff_not_separable hH2_conn
      (by change 3 ≤ Fintype.card {v : V // v ≠ x ∧ v ≠ x'}; omega)).mpr hns
    let u0H2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨u0, hu0x, hu0x'.ne⟩
    have hF_le : ((feasSet G x y k).erase x').card ≤ (feasSet H2 u0H2 yH2 (k - 2)).card := by
      refine card_le_card_of_injOn (fun w =>
        if h : w ≠ x ∧ w ≠ x' then ⟨w, h⟩ else u0H2) ?_ ?_
      · intro w hw
        rcases mem_erase.mp hw with ⟨hwx', hwF⟩
        rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
        have hwu0 : w ≠ u0 := fun h => by subst h; omega
        simp only [dif_pos (And.intro hwx hwx'), mem_coe, mem_feasSet_iff]
        refine ⟨fun h => hwu0 (congrArg Subtype.val h), fun h => hwy (congrArg Subtype.val h), ?_⟩
        have hdrop := hH2_deg w hwx hwx'
        dsimp only [H2] at hdrop ⊢; omega
      · intro w1 hw1 w2 hw2 heq
        rcases mem_erase.mp hw1 with ⟨h1x', h1F⟩
        rcases mem_erase.mp hw2 with ⟨h2x', h2F⟩
        have h1x : w1 ≠ x := (mem_feasSet_iff.mp h1F).1
        have h2x : w2 ≠ x := (mem_feasSet_iff.mp h2F).1
        simp only [dif_pos (And.intro h1x h1x'), dif_pos (And.intro h2x h2x'), Subtype.mk.injEq] at heq
        exact heq
    rw [card_erase_of_mem hx'F] at hF_le
    obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (n - 2) H2 (a := u0H2) (b := yH2)
      (fun h => hu0y (congrArg Subtype.val h)) hH2_2 hH2_card (by omega)
    let P := Lp.map Subtype.val
    have hP : IsSimplePath G u0 y P := hLp.map Subtype.val svi (fun _ _ h => h)
    have hx_notP : x ∉ P := fun h => by obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact w.2.1 hw
    have hx'_notP : x' ∉ P := fun h => by obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact w.2.2 hw
    have hP1 : IsSimplePath G x' y (x' :: P) := isSimplePath_cons hu0x'.symm hx'_notP hP
    have hP2 : IsSimplePath G x y (x :: x' :: P) :=
      isSimplePath_cons hxx' (fun h => by
        rcases List.mem_cons.mp h with h1 | h2
        · exact hxx'.ne h1
        · exact hx_notP h2) hP1
    have := ctx.hno _ hP2
    simp only [P, List.length_cons, List.length_map] at this; omega
  have hy_notCut : ¬ IsCutVertex H2 yH2 := by
    intro hyCut
    have hclosed_nf : ∀ (S : Finset V), S.Nonempty → x ∉ S → x' ∉ S → y ∉ S →
        (∀ a ∈ S, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y → G.Adj a b → b ∈ S) →
        2 ≤ S.card ∧ ∃ v ∈ S, gDeg G v < k := by
      intro S hSne hxS hx'S hyS hclosed
      have hcard2 : 2 ≤ S.card := by
        by_contra hlt
        have h1 : S.card = 1 := by have := card_pos.mpr hSne; omega
        obtain ⟨w, hwEq⟩ := card_eq_one.mp h1
        have hwS : w ∈ S := by rw [hwEq]; exact mem_singleton_self w
        have hwx : w ≠ x := fun h => hxS (h ▸ hwS)
        have hwy : w ≠ y := fun h => hyS (h ▸ hwS)
        have hnb_sub : G.neighborFinset w ⊆ ({x, x', y} : Finset V) := by
          intro q hq
          have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hq
          by_cases hqx : q = x
          · exact hqx ▸ miS ..
          · by_cases hqx' : q = x'
            · exact hqx' ▸ miM (miS ..)
            · by_cases hqy : q = y
              · exact hqy ▸ miM (miM (mem_singleton_self _))
              · have hqS := hclosed w hwS q hqx hqx' hqy hwq
                rw [hwEq, mem_singleton] at hqS
                exact absurd (hqS ▸ hwq) (G.loopless.irrefl w)
        have hdw_le3 : gDeg G w ≤ 3 := by
          rw [gDeg_eq, ← card_neighborFinset_eq_degree]
          have hle := card_le_card hnb_sub
          have h3 : ({x, x', y} : Finset V).card ≤ 3 := by
            calc ({x, x', y} : Finset V).card ≤ ({x', y} : Finset V).card + 1 := card_insert_le ..
              _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
          omega
        have hnot_xw : ¬ G.Adj x w := fun hxw => by
          have := (mem_feasSet_iff.mp (h6x.2 w hxw hwy)).2.2; omega
        have hnot_yw : ¬ G.Adj y w := fun hyw => by
          have := (mem_feasSet_iff.mp (h6y.2 w hyw hwx)).2.2; omega
        have hnb_sub1 : G.neighborFinset w ⊆ {x'} := by
          intro q hq
          have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hq
          have hq3 := hnb_sub hq
          simp only [mem_insert, mem_singleton] at hq3 ⊢
          rcases hq3 with rfl | rfl | rfl
          · exact absurd hwq.symm hnot_xw
          · rfl
          · exact absurd hwq.symm hnot_yw
        have hdw2 : 2 ≤ (G.neighborFinset w).card := by
          rw [card_neighborFinset_eq_degree]; exact ctx.h2.two_le_degree w
        have := card_le_card hnb_sub1; rw [card_singleton] at this; omega
      refine ⟨hcard2, ?_⟩
      by_contra hall; push Not at hall
      let U : Finset V := insert x' (insert y S)
      let x'U : {v : V // v ∈ (U : Set V)} := ⟨x', miS ..⟩
      let yU : {v : V // v ∈ (U : Set V)} := ⟨y, miM (miS ..)⟩
      let Gs := addEdge (G.induce (U : Set V)) x'U yU
      have hGs2 : IsTwoConn Gs := isTwoConn_twoCut_side_del_x ctx hk5 hxy_adj hxx'.ne.symm ctx.hxy.symm hx'y
        hSne hxS hx'S hyS hclosed
      have hUcard : Fintype.card {v : V // v ∈ (U : Set V)} = S.card + 2 := by
        rw [card_coe_finset, card_insert_of_notMem (by simp [hx'y, hx'S]),
          card_insert_of_notMem hyS]
      have hF_le : S.card ≤ (feasSet Gs x'U yU (k - 1)).card := by
        refine card_le_card_of_injOn (fun w => if h : w ∈ U then ⟨w, h⟩ else x'U) ?_ ?_
        · intro w hwS
          have hwU : w ∈ U := miM (miM hwS)
          have hwx' : w ≠ x' := fun h => hx'S (h ▸ hwS)
          have hwy : w ≠ y := fun h => hyS (h ▸ hwS)
          simp only [dif_pos hwU, mem_coe, mem_feasSet_iff]
          refine ⟨fun h => hwx' (congrArg Subtype.val h), fun h => hwy (congrArg Subtype.val h), ?_⟩
          have hdw := hall w hwS
          have hnb_sub : (G.neighborFinset w).erase x ⊆ U := by
            intro q hq
            rcases mem_erase.mp hq with ⟨hqx, hqN⟩
            have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hqN
            by_cases hqx' : q = x'
            · exact hqx' ▸ miS ..
            · by_cases hqy : q = y
              · exact hqy ▸ miM (miS ..)
              · exact miM (miM (hclosed w hwS q hqx hqx' hqy hwq))
          have hge1 : gDeg (G.induce (U : Set V)) ⟨w, hwU⟩ ≤ gDeg Gs ⟨w, hwU⟩ := by
            rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwU⟩ : {v : V // v ∈ (U : Set V)})
          rw [gDeg_induce_eq] at hge1; dsimp only at hge1
          have hsub_inter : (G.neighborFinset w).erase x ⊆ G.neighborFinset w ∩ U :=
            Finset.subset_inter (erase_subset ..) hnb_sub
          have hle1 := card_le_card hsub_inter
          have hle2 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase x).card := by
            by_cases hxw : x ∈ G.neighborFinset w
            · rw [card_erase_of_mem hxw]
            · rw [erase_eq_of_notMem hxw]; omega
          rw [card_neighborFinset_eq_degree, ← gDeg_eq] at hle2
          omega
        · intro w1 hw1 w2 hw2 heq
          have h1 : w1 ∈ U := miM (miM hw1)
          have h2 : w2 ∈ U := miM (miM hw2)
          simp only [dif_pos h1, dif_pos h2, Subtype.mk.injEq] at heq; exact heq
      obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 1) (by omega) (S.card + 2) Gs (a := x'U) (b := yU)
        (fun h => hx'y (congrArg Subtype.val h)) hGs2 hUcard (by omega)
      have hLp_ind : IsSimplePath (G.induce (U : Set V)) x'U yU Lp :=
        isSimplePath_addEdge_endpoints hLp (by omega)
      let P := Lp.map Subtype.val
      have hP : IsSimplePath G x' y P := hLp_ind.map Subtype.val svi (fun _ _ h => h)
      have hx_notP : x ∉ P := fun h => by
        obtain ⟨w, _, hw⟩ := List.mem_map.mp h
        rcases mem_insert.mp w.2 with h1 | h2
        · exact hxx'.ne (hw.symm.trans h1)
        · rcases mem_insert.mp h2 with h3 | h4
          · exact ctx.hxy (hw.symm.trans h3)
          · exact hxS (hw ▸ h4)
      have hP2 := isSimplePath_cons hxx' hx_notP hP
      have := ctx.hno _ hP2; simp only [P, List.length_cons, List.length_map] at this; omega
    have hxx'_path : ∀ (S : Finset V), S.Nonempty → x ∉ S → x' ∉ S → y ∉ S →
        (∀ a ∈ S, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y → G.Adj a b → b ∈ S) →
        (G.induce (S : Set V)).Connected →
        ∃ Q : List V, IsSimplePath G x x' Q ∧ 3 ≤ Q.length ∧ ∀ w ∈ Q, w = x ∨ w = x' ∨ w ∈ S := by
      intro S hSne hxS hx'S hyS hclosed hSconn
      obtain ⟨_, v, hvS, hv_nf⟩ := hclosed_nf S hSne hxS hx'S hyS hclosed
      have hvx : v ≠ x := fun h => hxS (h ▸ hvS)
      have hvy : v ≠ y := fun h => hyS (h ▸ hvS)
      have hnot_yv : ¬ G.Adj y v := fun hyv => by
        have := (mem_feasSet_iff.mp (h6y.2 v hyv hvx)).2.2; omega
      have hcomm := claim7_common_nb ctx hk5 hxy_adj hvx hvy hv_nf
      have ha_ex : ∃ a ∈ S, G.Adj x a := by
        have hpos : 0 < ((G.neighborFinset x ∩ G.neighborFinset v).erase x').card := by
          have := card_erase_le (s := G.neighborFinset x ∩ G.neighborFinset v) (a := x')
          by_cases hx'I : x' ∈ G.neighborFinset x ∩ G.neighborFinset v
          · rw [card_erase_of_mem hx'I]; omega
          · rw [erase_eq_of_notMem hx'I]; omega
        obtain ⟨a, ha⟩ := card_pos.mp hpos
        rcases mem_erase.mp ha with ⟨hax', haI⟩
        rcases mem_inter.mp haI with ⟨haNx, haNv⟩
        have hxa : G.Adj x a := (mem_neighborFinset G x a).mp haNx
        have hva : G.Adj v a := (mem_neighborFinset G v a).mp haNv
        have hay : a ≠ y := fun h => hnot_yv (h ▸ hva.symm)
        exact ⟨a, hclosed v hvS a hxa.ne.symm hax' hay hva, hxa⟩
      obtain ⟨a, haS, hxa⟩ := ha_ex
      obtain ⟨b, hbS, hx'b⟩ := exists_adj_of_closed_del_x ctx hk5 hxy_adj hxx'.ne.symm ctx.hxy.symm hx'y
        hSne hxS hx'S hyS hclosed
      obtain ⟨p⟩ := hSconn ⟨a, haS⟩ ⟨b, hbS⟩
      obtain ⟨L0, hL0, _⟩ := exists_isSimplePath_of_walk p
      let Q0 := L0.map Subtype.val
      have hQ0 : IsSimplePath G a b Q0 := hL0.map Subtype.val svi (fun _ _ h => h)
      have hQ0_in : ∀ w ∈ Q0, w ∈ S := fun w hw => by obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw; exact z.2
      have hx_notQ0 : x ∉ Q0 := fun h => hxS (hQ0_in x h)
      have hx'_notQ0 : x' ∉ Q0 := fun h => hx'S (hQ0_in x' h)
      have hQ1 : IsSimplePath G a x' (Q0 ++ [x']) := by
        simpa using (isSimplePath_cons hx'b (by simpa using hx'_notQ0) hQ0.reverse).reverse
      have hQ : IsSimplePath G x x' (x :: (Q0 ++ [x'])) :=
        isSimplePath_cons hxa (fun h => by
          rcases List.mem_append.mp h with h1 | h2
          · exact hx_notQ0 h1
          · exact hxx'.ne (List.mem_singleton.mp h2)) hQ1
      refine ⟨x :: (Q0 ++ [x']), hQ, ?_, fun w hw => ?_⟩
      · have hpos : 1 ≤ Q0.length := by
          cases hq : Q0 with
          | nil => exact absurd hq hQ0.ne_nil
          | cons _ _ => simp
        simp only [List.length_cons, List.length_append]; omega
      · rcases List.mem_cons.mp hw with rfl | h1
        · exact Or.inl rfl
        · rcases List.mem_append.mp h1 with h2 | h3
          · exact Or.inr (Or.inr (hQ0_in w h2))
          · exact Or.inr (Or.inl (List.mem_singleton.mp h3))
    have hfact81 : ∀ (S Cother : Finset V), S.Nonempty → Cother.Nonempty →
        Disjoint S Cother → x ∉ S → x' ∉ S → y ∉ S → x ∉ Cother → x' ∉ Cother → y ∉ Cother →
        (∀ a ∈ S, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y → G.Adj a b → b ∈ S) →
        (∀ a ∈ Cother, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y → G.Adj a b → b ∈ Cother) →
        (G.induce (Cother : Set V)).Connected →
        2 * (feasSet G x y k ∩ S).card ≤ S.card - 1 := by
      intro S Cother hSne hCne hdisj hxS hx'S hyS hxC hx'C hyC hclS hclC hCconn
      by_contra hbig
      obtain ⟨hScard2, v, hvS, hv_nf⟩ := hclosed_nf S hSne hxS hx'S hyS hclS
      have hvx : v ≠ x := fun h => hxS (h ▸ hvS)
      have hvx' : v ≠ x' := fun h => hx'S (h ▸ hvS)
      have hvy : v ≠ y := fun h => hyS (h ▸ hvS)
      let U : Finset V := insert x' (insert y S)
      let x'U : {w : V // w ∈ (U : Set V)} := ⟨x', miS ..⟩
      let yU : {w : V // w ∈ (U : Set V)} := ⟨y, miM (miS ..)⟩
      let Gs := addEdge (G.induce (U : Set V)) x'U yU
      have hGs2 : IsTwoConn Gs := isTwoConn_twoCut_side_del_x ctx hk5 hxy_adj hxx'.ne.symm ctx.hxy.symm hx'y
        hSne hxS hx'S hyS hclS
      have hUcard : Fintype.card {w : V // w ∈ (U : Set V)} = S.card + 2 := by
        rw [card_coe_finset, card_insert_of_notMem (by simp [hx'y, hx'S]),
          card_insert_of_notMem hyS]
      let vU : {w : V // w ∈ (U : Set V)} := ⟨v, miM (miM hvS)⟩
      have hv_clique : ∀ a b : {w : V // w ∈ (U : Set V)},
          Gs.Adj vU a → Gs.Adj vU b → a ≠ b → Gs.Adj a b := by
        intro a b hva hvb hab
        have hvaG : G.Adj v a.1 := by
          rcases hva with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact h
          · exact absurd (congrArg Subtype.val h1) hvx'
          · exact absurd (congrArg Subtype.val h1) hvy
        have hvbG : G.Adj v b.1 := by
          rcases hvb with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact h
          · exact absurd (congrArg Subtype.val h1) hvx'
          · exact absurd (congrArg Subtype.val h1) hvy
        exact Or.inl (claim3_nonfeas_clique ctx hk5 hxy_adj hvx hvy hv_nf a.1 b.1 hvaG hvbG
          (fun h => hab (se h)))
      let Gs' := Gs.induce {v : {z : V // z ∈ (U : Set V)} | v ≠ vU}
      have hGs'2 : IsTwoConn Gs' := isTwoConn_del_clique_nhbd hGs2
        (by change 4 ≤ Fintype.card {w : V // w ∈ (U : Set V)}; omega) hv_clique
      let x'U' : {v : {z : V // z ∈ (U : Set V)} // v ≠ vU} := ⟨x'U, fun h => hvx' (congrArg Subtype.val h).symm⟩
      let yU' : {v : {z : V // z ∈ (U : Set V)} // v ≠ vU} := ⟨yU, fun h => hvy (congrArg Subtype.val h).symm⟩
      have hcard' : Fintype.card {v : {z : V // z ∈ (U : Set V)} // v ≠ vU} = S.card + 1 := by
        rw [card_subtype_ne, hUcard]; omega
      have hF_le : (feasSet G x y k ∩ S).card ≤ (feasSet Gs' x'U' yU' (k - 2)).card := by
        refine card_le_card_of_injOn (fun w =>
          if h1 : w ∈ U then if h2 : (⟨w, h1⟩ : {z : V // z ∈ (U : Set V)}) ≠ vU then ⟨⟨w, h1⟩, h2⟩ else x'U' else x'U') ?_ ?_
        · intro w hw
          rcases mem_inter.mp hw with ⟨hwF, hwS⟩
          rcases mem_feasSet_iff.mp hwF with ⟨_, hwy, hdw⟩
          have hwx' : w ≠ x' := fun h => hx'S (h ▸ hwS)
          have hwv : w ≠ v := fun h => by subst h; omega
          have hwU : w ∈ U := miM (miM hwS)
          have hwvU : (⟨w, hwU⟩ : {z : V // z ∈ (U : Set V)}) ≠ vU := fun h => hwv (congrArg Subtype.val h)
          simp only [dif_pos hwU, dif_pos hwvU, mem_coe, mem_feasSet_iff]
          refine ⟨fun h => hwx' (congrArg Subtype.val (congrArg Subtype.val h)),
            fun h => hwy (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
          have hdel := gDeg_del_vertex_ge Gs hwvU
          have hnb_sub : (G.neighborFinset w).erase x ⊆ U := by
            intro q hq
            rcases mem_erase.mp hq with ⟨hqx, hqN⟩
            have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hqN
            by_cases hqx' : q = x'
            · exact hqx' ▸ miS ..
            · by_cases hqy : q = y
              · exact hqy ▸ miM (miS ..)
              · exact miM (miM (hclS w hwS q hqx hqx' hqy hwq))
          have hge1 : gDeg (G.induce (U : Set V)) ⟨w, hwU⟩ ≤ gDeg Gs ⟨w, hwU⟩ := by
            rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwU⟩ : {z : V // z ∈ (U : Set V)})
          rw [gDeg_induce_eq] at hge1; dsimp only at hge1
          have hle1 := card_le_card (Finset.subset_inter (erase_subset ..) hnb_sub)
          have hle2 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase x).card := by
            by_cases hxw : x ∈ G.neighborFinset w
            · rw [card_erase_of_mem hxw]
            · rw [erase_eq_of_notMem hxw]; omega
          rw [card_neighborFinset_eq_degree, ← gDeg_eq] at hle2
          have hdel' : gDeg Gs ⟨w, hwU⟩ ≤ gDeg Gs' ⟨⟨w, hwU⟩, hwvU⟩ + 1 := by convert hdel
          omega
        · intro w1 hw1 w2 hw2 heq
          rcases mem_inter.mp hw1 with ⟨h1F, h1S⟩
          rcases mem_inter.mp hw2 with ⟨h2F, h2S⟩
          have h1U : w1 ∈ U := miM (miM h1S)
          have h2U : w2 ∈ U := miM (miM h2S)
          have h1v : (⟨w1, h1U⟩ : {z : V // z ∈ (U : Set V)}) ≠ vU := fun h => by
            have : w1 = v := congrArg Subtype.val h; subst this; have := (mem_feasSet_iff.mp h1F).2.2; omega
          have h2v : (⟨w2, h2U⟩ : {z : V // z ∈ (U : Set V)}) ≠ vU := fun h => by
            have : w2 = v := congrArg Subtype.val h; subst this; have := (mem_feasSet_iff.mp h2F).2.2; omega
          simp only [dif_pos h1U, dif_pos h1v, dif_pos h2U, dif_pos h2v, Subtype.mk.injEq] at heq
          exact heq
      obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (S.card + 1) Gs' (a := x'U') (b := yU')
        (fun h => hx'y (congrArg Subtype.val (congrArg Subtype.val h))) hGs'2 hcard' (by omega)
      have hLp_Gs : IsSimplePath Gs x'U yU (Lp.map Subtype.val) :=
        hLp.map Subtype.val svi (fun _ _ h => h)
      have hLp_ind : IsSimplePath (G.induce (U : Set V)) x'U yU (Lp.map Subtype.val) :=
        isSimplePath_addEdge_endpoints hLp_Gs (by rw [List.length_map]; omega)
      let P := (Lp.map Subtype.val).map Subtype.val
      have hP : IsSimplePath G x' y P := hLp_ind.map Subtype.val svi (fun _ _ h => h)
      have hP_in : ∀ w ∈ P, w = x' ∨ w = y ∨ w ∈ S := fun w hw => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
        rcases mem_insert.mp z.2 with h1 | h2
        · exact Or.inl h1
        · rcases mem_insert.mp h2 with h3 | h4
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4)
      obtain ⟨Q, hQ, hQlen, hQ_in⟩ := hxx'_path Cother hCne hxC hx'C hyC hclC hCconn
      have hmeet : ∀ w ∈ Q, w ∈ P → w = x' := by
        intro w hwQ hwP
        rcases hQ_in w hwQ with hwx1 | hwx2 | hwC
        · rw [hwx1] at hwP
          rcases hP_in x hwP with h1 | h2 | h3
          · exact absurd h1 hxx'.ne
          · exact absurd h2 ctx.hxy
          · exact absurd h3 hxS
        · exact hwx2
        · rcases hP_in w hwP with h1 | h2 | hwS
          · exact absurd (h1 ▸ hwC) hx'C
          · exact absurd (h2 ▸ hwC) hyC
          · exact absurd hwC (Finset.disjoint_left.mp hdisj hwS)
      obtain ⟨R, hR, _, hRlen, _⟩ := isSimplePath_splice_at hQ hP hmeet
      have := ctx.hno R hR
      simp only [P, List.length_map] at hRlen; omega
    let u0H2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨u0, hu0x, hu0x'.ne⟩
    have hu0_ne_y : u0H2 ≠ yH2 := fun h => hu0y (congrArg Subtype.val h)
    let S1H := compWithout H2 yH2 u0H2
    have hS1H_comp : IsCompWithout H2 yH2 S1H := isCompWithout_compWithout hu0_ne_y
    let S1 : Finset V := S1H.map vEmb
    let S2 : Finset V := univ \ insert x (insert x' (insert y S1))
    have hS1_ne : S1.Nonempty := ⟨u0, mem_map.mpr ⟨u0H2, self_mem_compWithout hu0_ne_y, rfl⟩⟩
    have hxS1 : x ∉ S1 := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.1 hw
    have hx'S1 : x' ∉ S1 := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.2 hw
    have hyS1 : y ∉ S1 := fun h => by
      obtain ⟨w, hw, hweq⟩ := mem_map.mp h
      exact hS1H_comp.2.1 ((se hweq : w = yH2) ▸ hw)
    have hcl1 : ∀ a ∈ S1, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y → G.Adj a b → b ∈ S1 := by
      intro a ha b hbx hbx' hby hab
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩,
        hS1H_comp.2.2.1 a' ha' ⟨b, hbx, hbx'⟩ (fun h => hby (congrArg Subtype.val h)) hab, rfl⟩
    have hS1_conn : (G.induce (S1 : Set V)).Connected := by
      obtain ⟨a0, ha0⟩ := hS1_ne
      refine mk_connected ⟨⟨a0, ha0⟩⟩ fun a b => ?_
      obtain ⟨a', ha', ha'eq⟩ := mem_map.mp a.2
      obtain ⟨b', hb', hb'eq⟩ := mem_map.mp b.2
      obtain ⟨p⟩ := hS1H_comp.2.2.2 ⟨a', ha'⟩ ⟨b', hb'⟩
      let f : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (S1H : Set _)} → {v : V // v ∈ (S1 : Set V)} :=
        fun z => ⟨z.1.1, mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
      exact ⟨(p.map ⟨f, fun h => h⟩).copy (se ha'eq) (se hb'eq)⟩
    have hb0_ex : ∃ b0 : ↑{v : V | v ≠ x ∧ v ≠ x'}, b0 ≠ yH2 ∧ b0 ∉ S1H := by
      by_contra hnone; push Not at hnone
      apply hyCut
      refine mk_connected ⟨⟨u0H2, hu0_ne_y⟩⟩ fun a b => ?_
      have haS := hnone a.1 a.2
      have hbS := hnone b.1 b.2
      obtain ⟨_, hra⟩ := (mem_compWithout_iff hu0_ne_y).mp haS
      obtain ⟨_, hrb⟩ := (mem_compWithout_iff hu0_ne_y).mp hbS
      exact hra.symm.trans hrb
    obtain ⟨b0, hb0y, hb0_notS1⟩ := hb0_ex
    have hS2_ne : S2.Nonempty := ⟨b0.1, mem_sdiff.mpr ⟨mem_univ _, fun hmem => by
      simp only [mem_insert] at hmem
      rcases hmem with h1 | h2 | h3 | h4
      · exact b0.2.1 h1
      · exact b0.2.2 h2
      · exact hb0y (se h3)
      · obtain ⟨w, hw, hweq⟩ := mem_map.mp h4
        exact hb0_notS1 ((se hweq : w = b0) ▸ hw)⟩⟩
    have hxS2 : x ∉ S2 := fun h => (mem_sdiff.mp h).2 (miS ..)
    have hx'S2 : x' ∉ S2 := fun h => (mem_sdiff.mp h).2 (miM (miS ..))
    have hyS2 : y ∉ S2 := fun h => (mem_sdiff.mp h).2 (miM (miM (miS ..)))
    have hcl2 : ∀ a ∈ S2, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y → G.Adj a b → b ∈ S2 := by
      intro a ha b hbx hbx' hby hab
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
      simp only [mem_insert] at hmem
      rcases hmem with h1 | h2 | h3 | h4
      · exact hbx h1
      · exact hbx' h2
      · exact hby h3
      · have haS1 := hcl1 b h4 a (fun h => hxS2 (h ▸ ha)) (fun h => hx'S2 (h ▸ ha)) (fun h => hyS2 (h ▸ ha)) hab.symm
        exact (mem_sdiff.mp ha).2 (miM (miM (miM haS1)))
    let C2H := compWithout H2 yH2 b0
    have hC2H_comp : IsCompWithout H2 yH2 C2H := isCompWithout_compWithout hb0y
    let C2 : Finset V := C2H.map vEmb
    have hC2_ne : C2.Nonempty := ⟨b0.1, mem_map.mpr ⟨b0, self_mem_compWithout hb0y, rfl⟩⟩
    have hxC2 : x ∉ C2 := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.1 hw
    have hx'C2 : x' ∉ C2 := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.2 hw
    have hyC2 : y ∉ C2 := fun h => by
      obtain ⟨w, hw, hweq⟩ := mem_map.mp h
      exact hC2H_comp.2.1 ((se hweq : w = yH2) ▸ hw)
    have hclC2 : ∀ a ∈ C2, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y → G.Adj a b → b ∈ C2 := by
      intro a ha b hbx hbx' hby hab
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩,
        hC2H_comp.2.2.1 a' ha' ⟨b, hbx, hbx'⟩ (fun h => hby (congrArg Subtype.val h)) hab, rfl⟩
    have hC2_conn : (G.induce (C2 : Set V)).Connected := by
      obtain ⟨a0, ha0⟩ := hC2_ne
      refine mk_connected ⟨⟨a0, ha0⟩⟩ fun a b => ?_
      obtain ⟨a', ha', ha'eq⟩ := mem_map.mp a.2
      obtain ⟨b', hb', hb'eq⟩ := mem_map.mp b.2
      obtain ⟨p⟩ := hC2H_comp.2.2.2 ⟨a', ha'⟩ ⟨b', hb'⟩
      let f : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (C2H : Set _)} → {v : V // v ∈ (C2 : Set V)} :=
        fun z => ⟨z.1.1, mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
      exact ⟨(p.map ⟨f, fun h => h⟩).copy (se ha'eq) (se hb'eq)⟩
    have hdisj1C2 : Disjoint S1 C2 := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨a1, ha1, rfl⟩ := mem_map.mp hw1
      obtain ⟨a2, ha2, haEq⟩ := mem_map.mp hw2
      have h12 : a2 = a1 := se haEq
      obtain ⟨_, hr1⟩ := (mem_compWithout_iff hu0_ne_y).mp ha1
      obtain ⟨_, hr2⟩ := (mem_compWithout_iff hb0y).mp (h12 ▸ ha2)
      exact hb0_notS1 ((mem_compWithout_iff hu0_ne_y).mpr ⟨hb0y, hr1.trans hr2.symm⟩)
    have hdisj21 : Disjoint S2 S1 := Finset.disjoint_left.mpr fun w hw2 hw1 =>
      (mem_sdiff.mp hw2).2 (miM (miM (miM hw1)))
    have hbd1 := hfact81 S1 C2 hS1_ne hC2_ne hdisj1C2 hxS1 hx'S1 hyS1 hxC2 hx'C2 hyC2 hcl1 hclC2 hC2_conn
    have hbd2 := hfact81 S2 S1 hS2_ne hS1_ne hdisj21 hxS2 hx'S2 hyS2 hxS1 hx'S1 hyS1 hcl2 hcl1 hS1_conn
    have hsum : S1.card + S2.card + 3 = n := by
      have hsub : insert x (insert x' (insert y S1)) ⊆ univ := subset_univ _
      have h1 := card_sdiff_of_subset hsub
      have hle := card_le_card hsub
      rw [card_univ, ctx.hcard,
        card_insert_of_notMem (by simp [hxx'.ne, ctx.hxy, hxS1]),
        card_insert_of_notMem (by simp [hx'y, hx'S1]),
        card_insert_of_notMem hyS1] at h1 hle
      change S2.card = n - (S1.card + 1 + 1 + 1) at h1
      omega
    have hF_sub : feasSet G x y k ⊆ insert x' ((feasSet G x y k ∩ S1) ∪ (feasSet G x y k ∩ S2)) := by
      intro w hw
      rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, _⟩
      by_cases hwx' : w = x'
      · rw [hwx']; exact mem_insert_self ..
      · refine miM ?_
        by_cases hw1 : w ∈ S1
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hw,
            mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwx', hwy, hw1]⟩⟩)
    have hF_le := card_le_card hF_sub
    have h1 := card_insert_le x' ((feasSet G x y k ∩ S1) ∪ (feasSet G x y k ∩ S2))
    have h2 := Finset.card_union_le (feasSet G x y k ∩ S1) (feasSet G x y k ∩ S2)
    have hS1pos : 1 ≤ S1.card := card_pos.mpr hS1_ne
    have hS2pos : 1 ≤ S2.card := card_pos.mpr hS2_ne
    have := h6x.1
    omega
  exact ⟨hsep, hy_notCut⟩
private lemma claim9_B_not_endBlock [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V}
    {x y u0 x' : V} (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hu0x : u0 ≠ x) (hu0y : u0 ≠ y) (hu0_nf : gDeg G u0 < k)
    (hxx' : G.Adj x x') (hu0x' : G.Adj u0 x') (hx'y : x' ≠ y) :
    let H2 := G.induce {v : V | v ≠ x ∧ v ≠ x'}
    2 ≤ (cutVertsOfBlock H2 ⟨y, ctx.hxy.symm, hx'y.symm⟩).card := by
  classical
  intro H2
  have hn6 : 6 ≤ n := six_le_n ctx hk5
  have h6x := claim6_feas_exact ctx hk5 hxy_adj
  have h6y := claim6_feas_exact ctx.symm hk5 hxy_adj.symm
  have hx'F : x' ∈ feasSet G x y k := h6x.2 x' hxx' hx'y
  obtain ⟨hH2_conn, hH2_card, hH2_deg⟩ := del_xx'_props ctx hk5 hxy_adj hxx'
  obtain ⟨hsep, hy_notCut⟩ := claim8_del_xx'_sep ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  let yH2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨y, ctx.hxy.symm, hx'y.symm⟩
  change ¬ IsCutVertex H2 yH2 at hy_notCut
  let B := blockOf H2 yH2
  let Y := cutVertsOfBlock H2 yH2
  have hYne : Y.Nonempty := cutVertsOfBlock_nonempty hsep hy_notCut
  have hyB : yH2 ∈ B := mem_blockOf_self hy_notCut
  have hYsubB : Y ⊆ B := cutVertsOfBlock_subset_blockOf
  have hB2card : 2 ≤ B.card := by
    obtain ⟨z0, hz0Y⟩ := hYne
    have hyz0 : yH2 ≠ z0 := fun h => hy_notCut (h ▸ (mem_filter.mp hz0Y).2.1)
    have hsub : ({yH2, z0} : Finset _) ⊆ B := by
      intro q hq; rcases mem_insert.mp hq with h1 | h2
      · rw [h1]; exact hyB
      · rw [mem_singleton.mp h2]; exact hYsubB hz0Y
    have := card_le_card hsub; rw [card_pair hyz0] at this; exact this
  have hBconn : (H2.induce (B : Set _)).Connected := (blockOf_connected_and_nonsep hH2_conn hy_notCut hB2card).1
  by_contra hlt2
  have hltY : ¬ 2 ≤ Y.card := hlt2
  have hY1 : Y.card = 1 := by have := card_pos.mpr hYne; omega
  obtain ⟨y', hy'Eq⟩ := card_eq_one.mp hY1
  have hy'Y : y' ∈ Y := by rw [hy'Eq]; exact mem_singleton_self y'
  have hy'B : y' ∈ B := hYsubB hy'Y
  have hy'Cut : IsCutVertex H2 y' := (mem_filter.mp hy'Y).2.1
  have hyy' : yH2 ≠ y' := fun h => hy_notCut (by rw [← h] at hy'Cut; exact hy'Cut)
  have hyy'_val : y ≠ y'.1 := fun h => hyy' (se h)
  let SallH := outComp H2 yH2 y'
  let SallV : Finset V := SallH.map vEmb
  let S'H : Finset ↑{v : V | v ≠ x ∧ v ≠ x'} := (B.erase yH2).erase y'
  let S'V : Finset V := S'H.map vEmb
  have hSallH_ne : SallH.Nonempty := outComp_nonempty hy_notCut hy'Cut
  have hSallV_ne : SallV.Nonempty := ⟨(hSallH_ne.choose).1, mem_map.mpr ⟨_, hSallH_ne.choose_spec, rfl⟩⟩
  have hB_part : B.card + SallH.card = n - 2 := by
    have hp := card_blockOf_add_sum_outComp hH2_conn hy_notCut
    change B.card + ∑ z ∈ Y, (outComp H2 yH2 z).card = Fintype.card ↑{v : V | v ≠ x ∧ v ≠ x'} at hp
    rw [hy'Eq, Finset.sum_singleton] at hp
    change Fintype.card {v : V // v ≠ x ∧ v ≠ x'} = n - 2 at hH2_card
    exact hp.trans hH2_card
  have hS'card : S'V.card + 2 = B.card := by
    have h1 : S'V.card = S'H.card := card_map _
    have h2 : S'H.card + 1 = (B.erase yH2).card :=
      card_erase_add_one (mem_erase.mpr ⟨hyy'.symm, hy'B⟩)
    have h3 : (B.erase yH2).card + 1 = B.card := card_erase_add_one hyB
    omega
  have hxSall : x ∉ SallV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.1 hw
  have hx'Sall : x' ∉ SallV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.2 hw
  have hy'Sall : y'.1 ∉ SallV := fun h => by
    obtain ⟨w, hw, hweq⟩ := mem_map.mp h
    exact (mem_filter.mp hw).2.1 (se hweq)
  have hySall : y ∉ SallV := fun h => by
    obtain ⟨w, hw, hweq⟩ := mem_map.mp h
    have hwy : w = yH2 := se hweq
    exact (mem_filter.mp hw).2.2 (by rw [hwy]; exact self_mem_compWithout hyy')
  have hQ_B : ∃ Q : List V, IsSimplePath G y'.1 y Q ∧ 2 ≤ Q.length ∧
      ∀ w ∈ Q, ∃ wH ∈ B, wH.1 = w := by
    obtain ⟨p⟩ := hBconn ⟨y', hy'B⟩ ⟨yH2, hyB⟩
    obtain ⟨Lq, hLq, _⟩ := exists_isSimplePath_of_walk p
    have hLqH : IsSimplePath H2 y' yH2 (Lq.map Subtype.val) :=
      hLq.map Subtype.val svi (fun _ _ h => h)
    let Q := (Lq.map Subtype.val).map Subtype.val
    have hQ : IsSimplePath G y'.1 y Q := hLqH.map Subtype.val svi (fun _ _ h => h)
    refine ⟨Q, hQ, isSimplePath_two_le_length_of_ne hQ hyy'_val.symm, fun w hw => ?_⟩
    obtain ⟨wH, hwH_in, rfl⟩ := List.mem_map.mp hw
    obtain ⟨wB, _, rfl⟩ := List.mem_map.mp hwH_in
    exact ⟨wB.1, wB.2, rfl⟩
  have hfact91 : ∀ (S : Finset V), S.Nonempty → S ⊆ SallV →
      (∀ a ∈ S, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y'.1 → G.Adj a b → b ∈ S) →
      2 * (feasSet G x y k ∩ S).card ≤ S.card - 1 := by
    intro S hSne hSsub hclS
    have hxS : x ∉ S := fun h => hxSall (hSsub h)
    have hx'S : x' ∉ S := fun h => hx'Sall (hSsub h)
    have hy'S : y'.1 ∉ S := fun h => hy'Sall (hSsub h)
    have hyS : y ∉ S := fun h => hySall (hSsub h)
    by_cases hcard1 : S.card = 1
    · obtain ⟨w, hwEq⟩ := card_eq_one.mp hcard1
      have hwS : w ∈ S := by rw [hwEq]; exact mem_singleton_self w
      have hnb_sub : G.neighborFinset w ⊆ ({x, x', y'.1} : Finset V) := by
        intro q hq
        have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hq
        by_cases hqx : q = x
        · rw [hqx]; exact mem_insert_self ..
        · by_cases hqx' : q = x'
          · rw [hqx']; exact mem_insert_of_mem (mem_insert_self ..)
          · by_cases hqy' : q = y'.1
            · rw [hqy']; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            · have hqS := hclS w hwS q hqx hqx' hqy' hwq
              rw [hwEq, mem_singleton] at hqS
              exact absurd (hqS ▸ hwq) (G.loopless.irrefl w)
      have hdw3 : gDeg G w ≤ 3 := by
        rw [gDeg_eq, ← card_neighborFinset_eq_degree]
        have hle := card_le_card hnb_sub
        have h3 : ({x, x', y'.1} : Finset V).card ≤ 3 := by
          calc ({x, x', y'.1} : Finset V).card ≤ ({x', y'.1} : Finset V).card + 1 := card_insert_le ..
            _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
        omega
      have h0 : (feasSet G x y k ∩ S).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro z hz
        rcases mem_inter.mp hz with ⟨hzF, hzS⟩
        rw [hwEq, mem_singleton] at hzS
        have := (mem_feasSet_iff.mp hzF).2.2; subst hzS; omega
      omega
    · have hcard2 : 2 ≤ S.card := by have := card_pos.mpr hSne; omega
      by_contra hbig
      let U : Finset V := insert x' (insert y'.1 S)
      let x'U : {w : V // w ∈ (U : Set V)} := ⟨x', miS ..⟩
      let y'U : {w : V // w ∈ (U : Set V)} := ⟨y'.1, miM (miS ..)⟩
      let Gs := addEdge (G.induce (U : Set V)) x'U y'U
      have hGs2 : IsTwoConn Gs := isTwoConn_twoCut_side_del_x ctx hk5 hxy_adj hxx'.ne.symm y'.2.1 y'.2.2.symm
        hSne hxS hx'S hy'S hclS
      have hUcard : Fintype.card {w : V // w ∈ (U : Set V)} = S.card + 2 := by
        rw [card_coe_finset, card_insert_of_notMem (by simp [y'.2.2.symm, hx'S]),
          card_insert_of_notMem hy'S]
      let NF : Finset V := S \ feasSet G x y k
      have hNF_card : (feasSet G x y k ∩ S).card + NF.card = S.card := by
        have h := card_sdiff_add_card_inter S (feasSet G x y k)
        rw [Finset.inter_comm] at h; dsimp only [NF]; omega
      obtain ⟨T, hTsub, hTcard⟩ : ∃ T : Finset V, T ⊆ NF ∧ T.card = min 1 NF.card :=
        Finset.exists_subset_card_eq (Nat.min_le_right 1 NF.card)
      have hTU_sub : T ⊆ S := hTsub.trans sdiff_subset
      let TU : Finset {w : V // w ∈ (U : Set V)} := univ.filter fun w => w.1 ∈ T
      have hTUcard : TU.card = T.card := by
        refine card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw; exact (mem_filter.mp hw).2
        · intro w1 _ w2 _ h; exact se h
        · intro w hw
          exact ⟨⟨w, miM (miM (hTU_sub hw))⟩,
            mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      have hT_bound : TU.card + 3 ≤ Fintype.card {w : V // w ∈ (U : Set V)} := by
        rw [hTUcard, hUcard, hTcard]; omega
      have hT_clique : ∀ u ∈ TU, ∀ a b : {w : V // w ∈ (U : Set V)},
          Gs.Adj u a → Gs.Adj u b → a ≠ b → Gs.Adj a b := by
        intro u hu a b hua hub hab
        have huT : u.1 ∈ T := (mem_filter.mp hu).2
        have huS : u.1 ∈ S := hTU_sub huT
        have hux : u.1 ≠ x := fun h => hxS (h ▸ huS)
        have hux' : u.1 ≠ x' := fun h => hx'S (h ▸ huS)
        have huy' : u.1 ≠ y'.1 := fun h => hy'S (h ▸ huS)
        have huy : u.1 ≠ y := fun h => hyS (h ▸ huS)
        have hu_nf : gDeg G u.1 < k := by
          by_contra hge
          exact (mem_sdiff.mp (hTsub huT)).2 (mem_feasSet_iff.mpr ⟨hux, huy, by omega⟩)
        have huaG : G.Adj u.1 a.1 := by
          rcases hua with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact h
          · exact absurd (congrArg Subtype.val h1) hux'
          · exact absurd (congrArg Subtype.val h1) huy'
        have hubG : G.Adj u.1 b.1 := by
          rcases hub with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact h
          · exact absurd (congrArg Subtype.val h1) hux'
          · exact absurd (congrArg Subtype.val h1) huy'
        exact Or.inl (claim3_nonfeas_clique ctx hk5 hxy_adj hux huy hu_nf a.1 b.1 huaG hubG
          (fun h => hab (se h)))
      let Gs' := Gs.induce ((univ \ TU : Finset {w : V // w ∈ (U : Set V)}) : Set _)
      have hGs'2 : IsTwoConn Gs' := isTwoConn_del_finset_clique TU hGs2 hT_bound hT_clique
      have hx'U_in : x'U ∈ (univ \ TU : Finset _) :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => hx'S (hTU_sub (mem_filter.mp h).2)⟩
      have hy'U_in : y'U ∈ (univ \ TU : Finset _) :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => hy'S (hTU_sub (mem_filter.mp h).2)⟩
      let x'' : {w : {z : V // z ∈ (U : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} := ⟨x'U, hx'U_in⟩
      let y'' : {w : {z : V // z ∈ (U : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} := ⟨y'U, hy'U_in⟩
      have hcard' : Fintype.card {w : {z : V // z ∈ (U : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} =
          S.card + 2 - T.card := by
        rw [card_coe_finset, card_sdiff_of_subset (subset_univ _), card_univ,
          hUcard, hTUcard]
      have hF_le : (feasSet G x y k ∩ S).card ≤ (feasSet Gs' x'' y'' (k - 2)).card := by
        refine card_le_card_of_injOn (fun w =>
          if h1 : w ∈ U then
            if h2 : (⟨w, h1⟩ : {z : V // z ∈ (U : Set V)}) ∈ (univ \ TU : Finset _) then
              ⟨⟨w, h1⟩, h2⟩ else x'' else x'') ?_ ?_
        · intro w hw
          rcases mem_inter.mp hw with ⟨hwF, hwS⟩
          have hdw := (mem_feasSet_iff.mp hwF).2.2
          have hwx' : w ≠ x' := fun h => hx'S (h ▸ hwS)
          have hwy' : w ≠ y'.1 := fun h => hy'S (h ▸ hwS)
          have hwU : w ∈ U := miM (miM hwS)
          have hw_notT : w ∉ T := fun h => (mem_sdiff.mp (hTsub h)).2 hwF
          have hw_in : (⟨w, hwU⟩ : {z : V // z ∈ (U : Set V)}) ∈ (univ \ TU : Finset _) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => hw_notT (mem_filter.mp h).2⟩
          simp only [dif_pos hwU, dif_pos hw_in, mem_coe, mem_feasSet_iff]
          refine ⟨fun h => hwx' (congrArg Subtype.val (congrArg Subtype.val h)),
            fun h => hwy' (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
          rw [gDeg_induce_eq]
          have hnb_sub : (G.neighborFinset w).erase x ⊆ U := by
            intro q hq
            rcases mem_erase.mp hq with ⟨hqx, hqN⟩
            have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hqN
            by_cases hqx' : q = x'
            · rw [hqx']; exact mem_insert_self ..
            · by_cases hqy' : q = y'.1
              · rw [hqy']; exact mem_insert_of_mem (mem_insert_self ..)
              · exact miM (miM (hclS w hwS q hqx hqx' hqy' hwq))
          have hge_Gs : gDeg G w - 1 ≤ (Gs.neighborFinset ⟨w, hwU⟩).card := by
            have h1 : gDeg (G.induce (U : Set V)) ⟨w, hwU⟩ ≤ gDeg Gs ⟨w, hwU⟩ := by
              rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwU⟩ : {z : V // z ∈ (U : Set V)})
            rw [gDeg_induce_eq, gDeg_eq, ← card_neighborFinset_eq_degree] at h1
            dsimp only at h1
            have hle1 := card_le_card (Finset.subset_inter (erase_subset ..) hnb_sub)
            have hle2 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase x).card := by
              by_cases hxw : x ∈ G.neighborFinset w
              · rw [card_erase_of_mem hxw]
              · rw [erase_eq_of_notMem hxw]; omega
            rw [card_neighborFinset_eq_degree, ← gDeg_eq] at hle2
            omega
          have hdiff := card_sdiff_add_card_inter (Gs.neighborFinset ⟨w, hwU⟩) (univ \ TU)
          have hout_sub : Gs.neighborFinset ⟨w, hwU⟩ \ (univ \ TU) ⊆ TU := by
            intro q hq; rcases mem_sdiff.mp hq with ⟨_, hnot⟩
            by_contra hqT; exact hnot (mem_sdiff.mpr ⟨mem_univ _, hqT⟩)
          have hle_TU : (Gs.neighborFinset ⟨w, hwU⟩ \ (univ \ TU)).card ≤ TU.card :=
            card_le_card hout_sub
          dsimp only; omega
        · intro w1 hw1 w2 hw2 heq
          rcases mem_inter.mp hw1 with ⟨h1F, h1S⟩
          rcases mem_inter.mp hw2 with ⟨h2F, h2S⟩
          have h1U : w1 ∈ U := miM (miM h1S)
          have h2U : w2 ∈ U := miM (miM h2S)
          have h1in : (⟨w1, h1U⟩ : {z : V // z ∈ (U : Set V)}) ∈ (univ \ TU : Finset _) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hTsub (mem_filter.mp h).2)).2 h1F⟩
          have h2in : (⟨w2, h2U⟩ : {z : V // z ∈ (U : Set V)}) ∈ (univ \ TU : Finset _) :=
            mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hTsub (mem_filter.mp h).2)).2 h2F⟩
          simp only [dif_pos h1U, dif_pos h1in, dif_pos h2U, dif_pos h2in, Subtype.mk.injEq] at heq
          exact heq
      have hdeg' : (S.card + 2 - T.card) - 1 ≤ 2 * (feasSet Gs' x'' y'' (k - 2)).card := by
        rw [hTcard]
        by_cases h1nf : 1 ≤ NF.card
        · have : min 1 NF.card = 1 := min_eq_left h1nf; omega
        · have : min 1 NF.card = 0 := by omega
          omega
      obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (S.card + 2 - T.card) Gs' (a := x'') (b := y'')
        (fun h => y'.2.2.symm (congrArg Subtype.val (congrArg Subtype.val h))) hGs'2 hcard' hdeg'
      have hLp_Gs : IsSimplePath Gs x'U y'U (Lp.map Subtype.val) :=
        hLp.map Subtype.val svi (fun _ _ h => h)
      have hLp_ind : IsSimplePath (G.induce (U : Set V)) x'U y'U (Lp.map Subtype.val) :=
        isSimplePath_addEdge_endpoints hLp_Gs (by rw [List.length_map]; omega)
      let P := (Lp.map Subtype.val).map Subtype.val
      have hP : IsSimplePath G x' y'.1 P := hLp_ind.map Subtype.val svi (fun _ _ h => h)
      obtain ⟨Q, hQ, hQlen, hQ_in⟩ := hQ_B
      have hmeet : ∀ w ∈ P, w ∈ Q → w = y'.1 := by
        intro w hwP hwQ
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hwP
        obtain ⟨wH, hwHB, hwHeq⟩ := hQ_in z.1 hwQ
        rcases mem_insert.mp z.2 with h1 | h2
        · exact absurd (hwHeq.trans h1) wH.2.2
        · rcases mem_insert.mp h2 with h3 | h4
          · exact h3
          · obtain ⟨q, hqSall, hqeq⟩ := mem_map.mp (hSsub h4)
            have hqw : q = wH := se (hqeq.trans hwHeq.symm)
            exact absurd (mem_biUnion.mpr ⟨y', hy'Y, hqw ▸ hqSall⟩) (mem_sdiff.mp hwHB).2
      obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hP hQ hmeet
      have hx_notR : x ∉ R := fun hxR => by
        rcases hRsub x hxR with hxP | hxQ
        · obtain ⟨z, _, hz⟩ := List.mem_map.mp hxP
          rcases mem_insert.mp z.2 with h1 | h2
          · exact hxx'.ne (hz.symm.trans h1)
          · rcases mem_insert.mp h2 with h3 | h4
            · exact y'.2.1 (hz.symm.trans h3).symm
            · exact hxS (hz ▸ h4)
        · obtain ⟨wH, _, hwHeq⟩ := hQ_in x hxQ
          exact wH.2.1 hwHeq
      have hR2 := isSimplePath_cons hxx' hx_notR hR
      have := ctx.hno _ hR2
      simp only [P, List.length_cons, List.length_map] at this hRlen; omega
  have hfact92 : 2 * (feasSet G x y k ∩ S'V).card ≤ S'V.card := by
    by_cases hS'ne : S'V.Nonempty
    · by_contra hbig
      have hB3 : 3 ≤ B.card := by have := card_pos.mpr hS'ne; omega
      have hB2 : IsTwoConn (H2.induce (B : Set _)) := blockOf_isTwoConn hH2_conn hy_notCut hB3
      have hBcard : Fintype.card {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (B : Set _)} = S'V.card + 2 := by
        rw [card_coe_finset]; omega
      let y'B : {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (B : Set _)} := ⟨y', hy'B⟩
      let yB : {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (B : Set _)} := ⟨yH2, hyB⟩
      have hF_le : (feasSet G x y k ∩ S'V).card ≤ (feasSet (H2.induce (B : Set _)) y'B yB (k - 2)).card := by
        refine card_le_card_of_injOn (fun w =>
          if h1 : w ≠ x ∧ w ≠ x' then
            if h2 : (⟨w, h1⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B then ⟨⟨w, h1⟩, h2⟩ else y'B else y'B) ?_ ?_
        · intro w hw
          rcases mem_inter.mp hw with ⟨hwF, hwS'⟩
          rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
          obtain ⟨wH, hwHS', hwHeq⟩ := mem_map.mp hwS'
          rcases mem_erase.mp hwHS' with ⟨hwHy', hwH_e⟩
          rcases mem_erase.mp hwH_e with ⟨_, hwHB⟩
          have hwx' : w ≠ x' := hwHeq ▸ wH.2.2
          have hwH_eq : wH = ⟨w, hwx, hwx'⟩ := se hwHeq
          have hwB : (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B := hwH_eq ▸ hwHB
          simp only [dif_pos (And.intro hwx hwx'), dif_pos hwB, mem_coe, mem_feasSet_iff]
          refine ⟨fun h => hwHy' (hwH_eq.trans (congrArg Subtype.val h)),
            fun h => hwy (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
          rw [gDeg_induce_eq]
          have hsubB : H2.neighborFinset ⟨w, hwx, hwx'⟩ ⊆ B := by
            intro q hq
            by_contra hq_notB
            have hqU : q ∈ Y.biUnion (outComp H2 yH2) := by
              by_contra h'; exact hq_notB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
            obtain ⟨z, hzY, hqz⟩ := mem_biUnion.mp hqU
            have hweq_z := adj_outComp_blockOf hy_notCut hzY hqz hwB
              ((mem_neighborFinset H2 _ _).mp hq).symm
            rw [hy'Eq, mem_singleton] at hzY
            exact hwHy' (hwH_eq.trans (hweq_z.trans hzY))
          rw [inter_eq_left.mpr hsubB, card_neighborFinset_eq_degree, ← gDeg_eq]
          have hdrop := hH2_deg w hwx hwx'
          dsimp only [H2] at hdrop ⊢; omega
        · intro w1 hw1 w2 hw2 heq
          obtain ⟨w1H, hw1S', hw1eq⟩ := mem_map.mp (mem_inter.mp hw1).2
          obtain ⟨w2H, hw2S', hw2eq⟩ := mem_map.mp (mem_inter.mp hw2).2
          have h1 : w1 ≠ x ∧ w1 ≠ x' := ⟨hw1eq ▸ w1H.2.1, hw1eq ▸ w1H.2.2⟩
          have h2 : w2 ≠ x ∧ w2 ≠ x' := ⟨hw2eq ▸ w2H.2.1, hw2eq ▸ w2H.2.2⟩
          have h1B : (⟨w1, h1⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B :=
            (se hw1eq : w1H = ⟨w1, h1⟩) ▸ (mem_erase.mp (mem_erase.mp hw1S').2).2
          have h2B : (⟨w2, h2⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B :=
            (se hw2eq : w2H = ⟨w2, h2⟩) ▸ (mem_erase.mp (mem_erase.mp hw2S').2).2
          simp only [dif_pos h1, dif_pos h1B, dif_pos h2, dif_pos h2B, Subtype.mk.injEq] at heq
          exact heq
      obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (S'V.card + 2) (H2.induce (B : Set _))
        (a := y'B) (b := yB) (fun h => hyy'.symm (congrArg Subtype.val h)) hB2 hBcard (by omega)
      have hLpH : IsSimplePath H2 y' yH2 (Lp.map Subtype.val) :=
        hLp.map Subtype.val svi (fun _ _ h => h)
      let P := (Lp.map Subtype.val).map Subtype.val
      have hP : IsSimplePath G y'.1 y P := hLpH.map Subtype.val svi (fun _ _ h => h)
      let Uall : Finset V := insert x' (insert y'.1 SallV)
      let x'U : {w : V // w ∈ (Uall : Set V)} := ⟨x', miS ..⟩
      let y'U : {w : V // w ∈ (Uall : Set V)} := ⟨y'.1, miM (miS ..)⟩
      have hclAll : ∀ a ∈ SallV, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y'.1 → G.Adj a b → b ∈ SallV := by
        intro a ha b hbx hbx' hby' hab
        obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
        exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩,
          outComp_closed hyy' ha' (fun h => hby' (congrArg Subtype.val h)) hab, rfl⟩
      have hGall2 : IsTwoConn (addEdge (G.induce (Uall : Set V)) x'U y'U) :=
        isTwoConn_twoCut_side_del_x ctx hk5 hxy_adj hxx'.ne.symm y'.2.1 y'.2.2.symm
          hSallV_ne hxSall hx'Sall hy'Sall hclAll
      obtain ⟨w0, hw0⟩ := hSallV_ne
      let w0U : {w : V // w ∈ (Uall : Set V)} := ⟨w0, miM (miM hw0)⟩
      obtain ⟨Lq, hLq, hw0_inQ⟩ := twoConn_path_through hGall2
        (show x'U ≠ y'U from fun h => y'.2.2.symm (congrArg Subtype.val h))
        (show w0U ≠ x'U from fun h => by
          have h1 : w0 = x' := congrArg Subtype.val h
          exact hx'Sall (h1 ▸ hw0))
        (show w0U ≠ y'U from fun h => by
          have h1 : w0 = y'.1 := congrArg Subtype.val h
          exact hy'Sall (h1 ▸ hw0))
      have hLq3 : 3 ≤ Lq.length := by
        have hsub : ({x'U, y'U, w0U} : Finset _) ⊆ Lq.toFinset := by
          intro q hq; rw [List.mem_toFinset]
          rcases mem_insert.mp hq with hq1 | h1
          · rw [hq1]; exact hLq.head_mem
          · rcases mem_insert.mp h1 with hq2 | h2
            · rw [hq2]; exact hLq.last_mem
            · rw [mem_singleton.mp h2]; exact hw0_inQ
        have h3 : ({x'U, y'U, w0U} : Finset _).card = 3 := by
          have h1 : x'U ≠ y'U := fun h => y'.2.2.symm (congrArg Subtype.val h)
          have h2 : x'U ≠ w0U := fun h => by
            have h1' : x' = w0 := congrArg Subtype.val h
            exact hx'Sall (h1'.symm ▸ hw0)
          have h3' : y'U ≠ w0U := fun h => by
            have h1' : y'.1 = w0 := congrArg Subtype.val h
            exact hy'Sall (h1'.symm ▸ hw0)
          rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3']
        have := card_le_card hsub; have := List.toFinset_card_le Lq; omega
      have hLq_ind : IsSimplePath (G.induce (Uall : Set V)) x'U y'U Lq :=
        isSimplePath_addEdge_endpoints hLq hLq3
      let Q := Lq.map Subtype.val
      have hQ : IsSimplePath G x' y'.1 Q := hLq_ind.map Subtype.val svi (fun _ _ h => h)
      have hmeet : ∀ w ∈ Q, w ∈ P → w = y'.1 := by
        intro w hwQ hwP
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hwQ
        obtain ⟨wH, hwH_in, hwHeq⟩ := List.mem_map.mp hwP
        obtain ⟨wB, _, rfl⟩ := List.mem_map.mp hwH_in
        rcases mem_insert.mp z.2 with h1 | h2
        · exact absurd (hwHeq.trans h1) wB.1.2.2
        · rcases mem_insert.mp h2 with h3 | h4
          · exact h3
          · obtain ⟨q, hqSall, hqeq⟩ := mem_map.mp h4
            have hqw : q = wB.1 := se (hqeq.trans hwHeq.symm)
            exact absurd (mem_biUnion.mpr ⟨y', hy'Y, hqw ▸ hqSall⟩) (mem_sdiff.mp wB.2).2
      obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hQ hP hmeet
      have hx_notR : x ∉ R := fun hxR => by
        rcases hRsub x hxR with hxQ | hxP
        · obtain ⟨z, _, hz⟩ := List.mem_map.mp hxQ
          rcases mem_insert.mp z.2 with h1 | h2
          · exact hxx'.ne (hz.symm.trans h1)
          · rcases mem_insert.mp h2 with h3 | h4
            · exact y'.2.1 (hz.symm.trans h3).symm
            · exact hxSall (hz ▸ h4)
        · obtain ⟨wH, _, hwHeq⟩ := List.mem_map.mp hxP
          exact wH.2.1 hwHeq
      have hR2 := isSimplePath_cons hxx' hx_notR hR
      have := ctx.hno _ hR2
      simp only [P, Q, List.length_cons, List.length_map] at this hRlen; omega
    · rw [not_nonempty_iff_eq_empty] at hS'ne
      simp [hS'ne]
  have hSallH_conn : (H2.induce (SallH : Set _)).Connected := by
    obtain ⟨a0, ha0⟩ := hSallH_ne
    have ha0y' : a0 ≠ y' := (mem_filter.mp ha0).2.1
    let C1H := compWithout H2 y' a0
    have hC1H_comp : IsCompWithout H2 y' C1H := isCompWithout_compWithout ha0y'
    have hC1_sub : C1H ⊆ SallH := by
      intro w hw
      obtain ⟨hwy', hr⟩ := (mem_compWithout_iff ha0y').mp hw
      refine mem_filter.mpr ⟨mem_univ _, hwy', fun hw_y => ?_⟩
      obtain ⟨_, hry⟩ := (mem_compWithout_iff hyy').mp hw_y
      exact (mem_filter.mp ha0).2.2 ((mem_compWithout_iff hyy').mpr ⟨ha0y', hry.trans hr.symm⟩)
    by_cases hC2_empty : SallH \ C1H = ∅
    · have heq : SallH = C1H := Finset.Subset.antisymm (sdiff_eq_empty_iff_subset.mp hC2_empty) hC1_sub
      rw [heq]; exact hC1H_comp.2.2.2
    · exfalso
      have hC2_ne : (SallH \ C1H).Nonempty := nonempty_iff_ne_empty.mpr hC2_empty
      let C1V : Finset V := C1H.map vEmb
      let C2V : Finset V := (SallH \ C1H).map vEmb
      have hC1V_ne : C1V.Nonempty := ⟨a0.1, mem_map.mpr ⟨a0, self_mem_compWithout ha0y', rfl⟩⟩
      have hC2V_ne : C2V.Nonempty := ⟨(hC2_ne.choose).1, mem_map.mpr ⟨_, hC2_ne.choose_spec, rfl⟩⟩
      have hC1V_sub : C1V ⊆ SallV := Finset.map_subset_map.mpr hC1_sub
      have hC2V_sub : C2V ⊆ SallV := Finset.map_subset_map.mpr sdiff_subset
      have hcl1 : ∀ a ∈ C1V, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y'.1 → G.Adj a b → b ∈ C1V := by
        intro a ha b hbx hbx' hby' hab
        obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
        exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩,
          hC1H_comp.2.2.1 a' ha' ⟨b, hbx, hbx'⟩ (fun h => hby' (congrArg Subtype.val h)) hab, rfl⟩
      have hcl2 : ∀ a ∈ C2V, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y'.1 → G.Adj a b → b ∈ C2V := by
        intro a ha b hbx hbx' hby' hab
        obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
        rcases mem_sdiff.mp ha' with ⟨ha'S, ha'not⟩
        let bH : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨b, hbx, hbx'⟩
        have hbS : bH ∈ outComp H2 yH2 y' := outComp_closed hyy' ha'S (fun h => hby' (congrArg Subtype.val h)) hab
        refine mem_map.mpr ⟨bH, mem_sdiff.mpr ⟨hbS, fun hbC1 => ?_⟩, rfl⟩
        exact ha'not (hC1H_comp.2.2.1 bH hbC1 a' (mem_filter.mp ha'S).2.1 hab.symm)
      have hbd1 := hfact91 C1V hC1V_ne hC1V_sub hcl1
      have hbd2 := hfact91 C2V hC2V_ne hC2V_sub hcl2
      have hC_sum : C1V.card + C2V.card = SallH.card := by
        rw [card_map, card_map, card_sdiff_of_subset hC1_sub]
        have := card_le_card hC1_sub; omega
      have hF_sub : feasSet G x y k ⊆
          ({x', y'.1} : Finset V) ∪ ((feasSet G x y k ∩ S'V) ∪ ((feasSet G x y k ∩ C1V) ∪ (feasSet G x y k ∩ C2V))) := by
        intro w hw
        rcases mem_feasSet_iff.mp hw with ⟨hwx, hwy, _⟩
        by_cases hwx' : w = x'
        · rw [hwx']; exact mem_union_left _ (mem_insert_self ..)
        · by_cases hwy' : w = y'.1
          · rw [hwy']; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
          · refine mem_union_right _ ?_
            let wH : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨w, hwx, hwx'⟩
            by_cases hwB : wH ∈ B
            · refine mem_union_left _ (mem_inter.mpr ⟨hw, mem_map.mpr ⟨wH, ?_, rfl⟩⟩)
              exact mem_erase.mpr ⟨fun h => hwy' (congrArg Subtype.val h),
                mem_erase.mpr ⟨fun h => hwy (congrArg Subtype.val h), hwB⟩⟩
            · have hwSall : wH ∈ SallH := by
                have hwU : wH ∈ Y.biUnion (outComp H2 yH2) := by
                  by_contra h'; exact hwB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
                obtain ⟨z, hzY, hwz⟩ := mem_biUnion.mp hwU
                rw [hy'Eq, mem_singleton] at hzY; subst hzY; exact hwz
              refine mem_union_right _ ?_
              by_cases hwC1 : wH ∈ C1H
              · exact mem_union_left _ (mem_inter.mpr ⟨hw, mem_map.mpr ⟨wH, hwC1, rfl⟩⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨hw,
                  mem_map.mpr ⟨wH, mem_sdiff.mpr ⟨hwSall, hwC1⟩, rfl⟩⟩)
      have hF_le := card_le_card hF_sub
      have hu1 := Finset.card_union_le ({x', y'.1} : Finset V)
        ((feasSet G x y k ∩ S'V) ∪ ((feasSet G x y k ∩ C1V) ∪ (feasSet G x y k ∩ C2V)))
      have hu2 := Finset.card_union_le (feasSet G x y k ∩ S'V)
        ((feasSet G x y k ∩ C1V) ∪ (feasSet G x y k ∩ C2V))
      have hu3 := Finset.card_union_le (feasSet G x y k ∩ C1V) (feasSet G x y k ∩ C2V)
      have hpair : ({x', y'.1} : Finset V).card ≤ 2 := card_le_two
      have h1pos : 1 ≤ C1V.card := card_pos.mpr hC1V_ne
      have h2pos : 1 ≤ C2V.card := card_pos.mpr hC2V_ne
      have := h6x.1
      omega
  have hnf_Sall_adj : ∀ v ∈ SallV, gDeg G v < k → G.Adj x' v ∧ G.Adj x' y ∧ G.Adj v y'.1 := by
    intro v hvSall hv_nf
    have hvx : v ≠ x := fun h => hxSall (h ▸ hvSall)
    have hvy : v ≠ y := fun h => hySall (h ▸ hvSall)
    have hnot_xv : ¬ G.Adj x v := fun hxv => by
      have := (mem_feasSet_iff.mp (h6x.2 v hxv hvy)).2.2; omega
    have hsub : G.neighborFinset y ∩ G.neighborFinset v ⊆ ({x', y'.1} : Finset V) := by
      intro q hq
      rcases mem_inter.mp hq with ⟨hqNy, hqNv⟩
      have hyq : G.Adj y q := (mem_neighborFinset G y q).mp hqNy
      have hvq : G.Adj v q := (mem_neighborFinset G v q).mp hqNv
      have hqx : q ≠ x := fun h => hnot_xv (h ▸ hvq.symm)
      by_cases hqx' : q = x'
      · rw [hqx']; exact mem_insert_self ..
      · refine miM (mem_singleton.mpr ?_)
        obtain ⟨vH, hvHSall, rfl⟩ := mem_map.mp hvSall
        let qH : ↑{w : V | w ≠ x ∧ w ≠ x'} := ⟨q, hqx, hqx'⟩
        by_contra hqy'
        have hqSall : qH ∈ SallH := outComp_closed hyy' hvHSall (fun h => hqy' (congrArg Subtype.val h)) hvq
        have hy_eq := adj_outComp_blockOf hy_notCut hy'Y hqSall hyB hyq.symm
        exact hyy' hy_eq
    have hcomm := claim7_common_nb ctx.symm hk5 hxy_adj.symm hvy hvx hv_nf
    have hpair_eq : G.neighborFinset y ∩ G.neighborFinset v = {x', y'.1} := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_pair y'.2.2.symm]; exact hcomm
    have hx'_in : x' ∈ G.neighborFinset y ∩ G.neighborFinset v := by rw [hpair_eq]; exact mem_insert_self ..
    have hy'_in : y'.1 ∈ G.neighborFinset y ∩ G.neighborFinset v := by
      rw [hpair_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    rcases mem_inter.mp hx'_in with ⟨h1, h2⟩
    rcases mem_inter.mp hy'_in with ⟨_, h4⟩
    exact ⟨((mem_neighborFinset G v x').mp h2).symm,
      ((mem_neighborFinset G y x').mp h1).symm,
      (mem_neighborFinset G v y'.1).mp h4⟩
  let B1S : Finset ↑{v : V | v ≠ x ∧ v ≠ x'} := insert y' SallH
  let B1 := H2.induce (B1S : Set _)
  let y'B1 : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (B1S : Set _)} := ⟨y', miS ..⟩
  have hy'_notSallH : y' ∉ SallH := fun h => (mem_filter.mp h).2.1 rfl
  have hy'_notCut_B1 : ¬ IsCutVertex B1 y'B1 := by
    intro hcut; apply hcut
    obtain ⟨a0, ha0⟩ := hSallH_ne
    have hne : Nonempty {w : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (B1S : Set _)} // w ≠ y'B1} :=
      ⟨⟨⟨a0, miM ha0⟩, fun h => by
        have h1 : a0 = y' := congrArg Subtype.val h
        exact hy'_notSallH (h1 ▸ ha0)⟩⟩
    refine mk_connected hne fun a b => ?_
    have haS : a.1.1 ∈ SallH := (mem_insert.mp a.1.2).resolve_left (fun h => a.2 (se h))
    have hbS : b.1.1 ∈ SallH := (mem_insert.mp b.1.2).resolve_left (fun h => b.2 (se h))
    obtain ⟨p⟩ := hSallH_conn ⟨a.1.1, haS⟩ ⟨b.1.1, hbS⟩
    let f : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (SallH : Set _)} →
        {w : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (B1S : Set _)} // w ≠ y'B1} :=
      fun z => ⟨⟨z.1, miM z.2⟩, fun h => by
        have h1 : z.1 = y' := congrArg Subtype.val h
        exact hy'_notSallH (h1 ▸ z.2)⟩
    exact ⟨(p.map ⟨f, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
  have hB1_nonsep : ¬ IsSeparable B1 := by
    intro hsepB1
    obtain ⟨c0, hc0⟩ := hsepB1.2
    have hc0y' : c0 ≠ y'B1 := fun h => hy'_notCut_B1 (h ▸ hc0)
    have hu_ex : ∃ u : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (B1S : Set _)},
        u ≠ c0 ∧ u ∉ compWithout B1 c0 y'B1 := by
      by_contra hnone; push Not at hnone
      apply hc0
      refine mk_connected ⟨⟨y'B1, hc0y'.symm⟩⟩ fun a b => ?_
      obtain ⟨_, hra⟩ := (mem_compWithout_iff hc0y'.symm).mp (hnone a.1 a.2)
      obtain ⟨_, hrb⟩ := (mem_compWithout_iff hc0y'.symm).mp (hnone b.1 b.2)
      exact hra.symm.trans hrb
    obtain ⟨u1, hu1c, hu1_not⟩ := hu_ex
    obtain ⟨zB1, I, hIsub, hebI⟩ := exists_endBlock_subset hc0 (isCompWithout_compWithout hu1c)
    have hy'_notI : y'B1 ∉ I := fun hyI => by
      have hy_in := hIsub hyI
      obtain ⟨_, hr⟩ := (mem_compWithout_iff hu1c).mp hy_in
      exact hu1_not ((mem_compWithout_iff hc0y'.symm).mpr ⟨hu1c, hr.symm⟩)
    have hz_ne_y' : zB1 ≠ y'B1 := fun h => hy'_notCut_B1 (h ▸ hebI.1)
    let IV : Finset V := I.map ⟨fun w => w.1.1, fun a b h => se (se h)⟩
    have hIV_sub_Sall : IV ⊆ SallV := by
      intro w hw
      obtain ⟨wB, hwI, rfl⟩ := mem_map.mp hw
      have hwSall : wB.1 ∈ SallH := (mem_insert.mp wB.2).resolve_left (fun h => hy'_notI ((se h : wB = y'B1) ▸ hwI))
      exact mem_map.mpr ⟨wB.1, hwSall, rfl⟩
    by_cases hhas_nf : ∃ v ∈ IV, gDeg G v < k
    · obtain ⟨v, hvIV, hv_nf⟩ := hhas_nf
      have hvy'_adj : G.Adj v y'.1 := (hnf_Sall_adj v (hIV_sub_Sall hvIV) hv_nf).2.2
      obtain ⟨vB, hvI, rfl⟩ := mem_map.mp hvIV
      exact hy'_notI (hebI.2.1.2.2.1 vB hvI y'B1 hz_ne_y'.symm hvy'_adj)
    ·
      push Not at hhas_nf
      have hIV_ne : IV.Nonempty := ⟨(hebI.2.1.1.choose).1.1, mem_map.mpr ⟨_, hebI.2.1.1.choose_spec, rfl⟩⟩
      have hxIV : x ∉ IV := fun h => hxSall (hIV_sub_Sall h)
      have hx'IV : x' ∉ IV := fun h => hx'Sall (hIV_sub_Sall h)
      have hzIV : zB1.1.1 ∉ IV := fun h => by
        obtain ⟨wB, hwI, hweq⟩ := mem_map.mp h
        exact hebI.2.1.2.1 ((se (se hweq) : wB = zB1) ▸ hwI)
      have hclIV : ∀ a ∈ IV, ∀ b : V, b ≠ x → b ≠ x' → b ≠ zB1.1.1 → G.Adj a b → b ∈ IV := by
        intro a ha b hbx hbx' hbz hab
        obtain ⟨aB, haI, rfl⟩ := mem_map.mp ha
        have haSall : aB.1 ∈ SallH := (mem_insert.mp aB.2).resolve_left (fun h => hy'_notI ((se h : aB = y'B1) ▸ haI))
        let bH : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨b, hbx, hbx'⟩
        have hbB1 : bH ∈ B1S := by
          by_cases hby' : bH = y'
          · exact hby' ▸ miS ..
          · exact miM (outComp_closed hyy' haSall hby' hab)
        have hbI := hebI.2.1.2.2.1 aB haI ⟨bH, hbB1⟩ (fun h => hbz (congrArg Subtype.val (congrArg Subtype.val h))) hab
        exact mem_map.mpr ⟨⟨bH, hbB1⟩, hbI, rfl⟩
      let UI : Finset V := insert x' (insert zB1.1.1 IV)
      let x'U : {w : V // w ∈ (UI : Set V)} := ⟨x', miS ..⟩
      let zU : {w : V // w ∈ (UI : Set V)} := ⟨zB1.1.1, miM (miS ..)⟩
      let GzI := addEdge (G.induce (UI : Set V)) x'U zU
      have hGzI2 : IsTwoConn GzI := isTwoConn_twoCut_side_del_x ctx hk5 hxy_adj hxx'.ne.symm zB1.1.2.1 zB1.1.2.2.symm
        hIV_ne hxIV hx'IV hzIV hclIV
      have hUIcard : Fintype.card {w : V // w ∈ (UI : Set V)} = IV.card + 2 := by
        rw [card_coe_finset, card_insert_of_notMem (by simp [zB1.1.2.2.symm, hx'IV]),
          card_insert_of_notMem hzIV]
      have hF_le : IV.card ≤ (feasSet GzI x'U zU (k - 1)).card := by
        refine card_le_card_of_injOn (fun w => if h : w ∈ UI then ⟨w, h⟩ else x'U) ?_ ?_
        · intro w hwIV
          have hwU : w ∈ UI := miM (miM hwIV)
          have hwx' : w ≠ x' := fun h => hx'IV (h ▸ hwIV)
          have hwz : w ≠ zB1.1.1 := fun h => hzIV (h ▸ hwIV)
          simp only [dif_pos hwU, mem_coe, mem_feasSet_iff]
          refine ⟨fun h => hwx' (congrArg Subtype.val h), fun h => hwz (congrArg Subtype.val h), ?_⟩
          have hdw := hhas_nf w hwIV
          have hnb_sub : (G.neighborFinset w).erase x ⊆ UI := by
            intro q hq
            rcases mem_erase.mp hq with ⟨hqx, hqN⟩
            have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hqN
            by_cases hqx' : q = x'
            · rw [hqx']; exact mem_insert_self ..
            · by_cases hqz : q = zB1.1.1
              · rw [hqz]; exact mem_insert_of_mem (mem_insert_self ..)
              · exact miM (miM (hclIV w hwIV q hqx hqx' hqz hwq))
          have hge1 : gDeg (G.induce (UI : Set V)) ⟨w, hwU⟩ ≤ gDeg GzI ⟨w, hwU⟩ := by
            rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwU⟩ : {v : V // v ∈ (UI : Set V)})
          rw [gDeg_induce_eq] at hge1; dsimp only at hge1
          have hle1 := card_le_card (Finset.subset_inter (erase_subset ..) hnb_sub)
          have hle2 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase x).card := by
            by_cases hxw : x ∈ G.neighborFinset w
            · rw [card_erase_of_mem hxw]
            · rw [erase_eq_of_notMem hxw]; omega
          rw [card_neighborFinset_eq_degree, ← gDeg_eq] at hle2
          omega
        · intro w1 hw1 w2 hw2 heq
          have h1 : w1 ∈ UI := miM (miM hw1)
          have h2 : w2 ∈ UI := miM (miM hw2)
          simp only [dif_pos h1, dif_pos h2, Subtype.mk.injEq] at heq; exact heq
      have hIVpos : 1 ≤ IV.card := card_pos.mpr hIV_ne
      obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 1) (by omega) (IV.card + 2) GzI (a := x'U) (b := zU)
        (fun h => zB1.1.2.2.symm (congrArg Subtype.val h)) hGzI2 hUIcard (by omega)
      have hLp_ind : IsSimplePath (G.induce (UI : Set V)) x'U zU Lp :=
        isSimplePath_addEdge_endpoints hLp (by omega)
      let P := Lp.map Subtype.val
      have hP : IsSimplePath G x' zB1.1.1 P := hLp_ind.map Subtype.val svi (fun _ _ h => h)
      obtain ⟨pq⟩ := hH2_conn zB1.1 yH2
      obtain ⟨Lq, hLq, _⟩ := exists_isSimplePath_of_walk pq
      let Q := Lq.map Subtype.val
      have hQ : IsSimplePath G zB1.1.1 y Q := hLq.map Subtype.val svi (fun _ _ h => h)
      have hzy_ne : zB1.1.1 ≠ y := fun h => by
        have hzB1_eq : zB1.1 = yH2 := se h
        have hz_inSall : zB1.1 ∈ SallH := (mem_insert.mp zB1.2).resolve_left (fun h' => hz_ne_y' (se h'))
        exact hySall (mem_map.mpr ⟨zB1.1, hz_inSall, h⟩)
      have hQ_len2 : 2 ≤ Q.length := isSimplePath_two_le_length_of_ne hQ hzy_ne
      have hQ_notIV : ∀ w ∈ Q, w ∉ IV := by
        intro w hwQ hwIV
        obtain ⟨L1, L2, hQeq, hL1, hL2, hdisj⟩ := isSimplePath_split hQ hwQ
        have hstep : ∀ (xs : List V), xs.IsChain G.Adj → (∀ q ∈ xs, q ≠ x ∧ q ≠ x') →
            xs.head? = some w → xs.getLast? = some y → w ∈ IV → y ∉ IV → zB1.1.1 ∈ xs := by
          intro xs
          induction xs with
          | nil => intro _ _ hh; simp at hh
          | cons a t ih =>
            intro hch hnotxx' hh hl haIV hyNot
            cases t with
            | nil =>
              have h1 := Option.some.inj hh; have h2 := Option.some.inj hl
              exact absurd (h1.symm.trans h2 ▸ haIV) hyNot
            | cons b t' =>
              have hch' := List.isChain_cons_cons.mp hch
              have haeq : a = w := Option.some.inj hh
              by_cases hbz : b = zB1.1.1
              · exact List.mem_cons_of_mem a (hbz ▸ List.mem_cons_self ..)
              · have hb_not := hnotxx' b (List.mem_cons_of_mem a (List.mem_cons_self ..))
                have hbIV : b ∈ IV := hclIV a (haeq ▸ haIV) b hb_not.1 hb_not.2 hbz hch'.1
                have hrec : zB1.1.1 ∈ b :: t' := by
                  exact List.mem_cons_of_mem _ (by
                    have : ∀ (m : List V) (u : V), m.IsChain G.Adj → (∀ q ∈ m, q ≠ x ∧ q ≠ x') →
                        m.head? = some u → m.getLast? = some y → u ∈ IV → zB1.1.1 ∈ m := by
                      intro m
                      induction m with
                      | nil => intro _ _ _ h; simp at h
                      | cons u1 r ihr =>
                        intro u hcm hnm hhm hlm huIV
                        cases r with
                        | nil =>
                          have h1' := Option.some.inj hhm; have h2' := Option.some.inj hlm
                          exact absurd (h1'.symm.trans h2' ▸ huIV) hyNot
                        | cons u2 r' =>
                          have hcm' := List.isChain_cons_cons.mp hcm
                          have hu1 : u1 = u := Option.some.inj hhm
                          by_cases hu2z : u2 = zB1.1.1
                          · exact List.mem_cons_of_mem u1 (hu2z ▸ List.mem_cons_self ..)
                          · have hu2n := hnm u2 (List.mem_cons_of_mem u1 (List.mem_cons_self ..))
                            have hu2IV := hclIV u1 (hu1 ▸ huIV) u2 hu2n.1 hu2n.2 hu2z hcm'.1
                            exact List.mem_cons_of_mem u1 (ihr u2 hcm'.2
                              (fun q hq => hnm q (List.mem_cons_of_mem u1 hq)) rfl
                              (by simpa using hlm) hu2IV)
                    have hz_in := this (b :: t') b hch'.2 (fun q hq => hnotxx' q (List.mem_cons_of_mem a hq)) rfl (by simpa using hl) hbIV
                    rcases List.mem_cons.mp hz_in with rfl | hrest
                    · exact absurd rfl hbz
                    · exact hrest)
                exact List.mem_cons_of_mem a hrec
        have hz_in_wL2 : zB1.1.1 ∈ w :: L2 := hstep (w :: L2) hL2.2.2.2
          (fun q hq => by
            have hqQ : q ∈ Q := hQeq ▸ List.mem_append_right _ hq
            obtain ⟨qH, _, rfl⟩ := List.mem_map.mp hqQ; exact qH.2)
          hL2.2.1 hL2.2.2.1 hwIV (fun h => hySall (hIV_sub_Sall h))
        rcases List.mem_cons.mp hz_in_wL2 with rfl | hzL2
        · exact hzIV hwIV
        · have hzL1 : zB1.1.1 ∈ L1 := by
            have hh := hQ.2.1; rw [hQeq] at hh
            cases L1 with
            | nil =>
              simp only [List.nil_append, List.head?_cons] at hh
              exact absurd (Option.some.inj hh ▸ hwIV) hzIV
            | cons a1 t1 =>
              simp only [List.cons_append, List.head?_cons] at hh
              exact (Option.some.inj hh) ▸ List.mem_cons_self ..
          exact (hdisj zB1.1.1 hzL1).2 hzL2
      have hmeet : ∀ w ∈ P, w ∈ Q → w = zB1.1.1 := by
        intro w hwP hwQ
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hwP
        obtain ⟨qH, _, hqeq⟩ := List.mem_map.mp hwQ
        rcases mem_insert.mp z.2 with h1 | h2
        · exact absurd (hqeq.trans h1) qH.2.2
        · rcases mem_insert.mp h2 with h3 | h4
          · exact h3
          · exact absurd h4 (hQ_notIV z.1 hwQ)
      obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hP hQ hmeet
      have hx_notR : x ∉ R := fun hxR => by
        rcases hRsub x hxR with hxP | hxQ
        · obtain ⟨z, _, hz⟩ := List.mem_map.mp hxP
          rcases mem_insert.mp z.2 with h1 | h2
          · exact hxx'.ne (hz.symm.trans h1)
          · rcases mem_insert.mp h2 with h3 | h4
            · exact zB1.1.2.1 (hz.symm.trans h3).symm
            · exact hxIV (hz ▸ h4)
        · obtain ⟨qH, _, hqeq⟩ := List.mem_map.mp hxQ
          exact qH.2.1 hqeq
      have hR2 := isSimplePath_cons hxx' hx_notR hR
      have := ctx.hno _ hR2
      simp only [P, List.length_cons, List.length_map] at this hRlen; omega
  have hclAll : ∀ a ∈ SallV, ∀ b : V, b ≠ x → b ≠ x' → b ≠ y'.1 → G.Adj a b → b ∈ SallV := by
    intro a ha b hbx hbx' hby' hab
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩,
      outComp_closed hyy' ha' (fun h => hby' (congrArg Subtype.val h)) hab, rfl⟩
  have hbdAll := hfact91 SallV hSallV_ne (Finset.Subset.refl _) hclAll
  have hx''_ex : ∃ x'' ∈ SallV, gDeg G x'' < k := by
    by_contra hall; push Not at hall
    have hsub : SallV ⊆ feasSet G x y k ∩ SallV := fun w hw =>
      mem_inter.mpr ⟨mem_feasSet_iff.mpr ⟨fun h => hxSall (h ▸ hw), fun h => hySall (h ▸ hw), hall w hw⟩, hw⟩
    have hle := card_le_card hsub
    have hpos : 1 ≤ SallV.card := card_pos.mpr hSallV_ne
    omega
  obtain ⟨x'', hx''SallV, hx''_nf⟩ := hx''_ex
  obtain ⟨hx'x'', _, _⟩ := hnf_Sall_adj x'' hx''SallV hx''_nf
  obtain ⟨x''H, hx''SallH, hx''eq⟩ := mem_map.mp hx''SallV
  let G' := addEdge H2 x''H yH2
  have hG'2 : IsTwoConn G' := by
    refine isTwoConn_add_edges_to_endBlocks
      (by change 3 ≤ Fintype.card {v : V // v ≠ x ∧ v ≠ x'}; omega) hH2_conn addEdge_le hy_notCut ?_
    intro E c hebE hy_notE
    have hc_eq : c = y' := by
      by_contra hcy'
      by_cases hcB : c ∈ B
      · obtain ⟨z, hzY, hcz⟩ := exists_cutVertOfBlock_covering hH2_conn hy_notCut hebE.1
        rcases hcz with rfl | h_out
        · change c ∈ Y at hzY; rw [hy'Eq, mem_singleton] at hzY; exact hcy' hzY
        · exact (mem_sdiff.mp hcB).2 (mem_biUnion.mpr ⟨z, hzY, h_out⟩)
      · have hcSall : c ∈ SallH := by
          have hcU : c ∈ Y.biUnion (outComp H2 yH2) := by
            by_contra h'; exact hcB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
          obtain ⟨z, hzY, hcz⟩ := mem_biUnion.mp hcU
          rw [hy'Eq, mem_singleton] at hzY; subst hzY; exact hcz
        have hB1_conn : B1.Connected := by
          obtain ⟨w0, hw0, hw0y'⟩ := exists_adj_cut_of_compWithout hH2_conn
            (show IsCompWithout H2 y' SallH from ⟨hSallH_ne, hy'_notSallH,
              fun a ha b hby' hab => outComp_closed hyy' ha hby' hab, hSallH_conn⟩)
          let y'B1 : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (B1S : Set _)} := ⟨y', miS ..⟩
          have reach : ∀ a : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (B1S : Set _)}, B1.Reachable a y'B1 := by
            intro a
            rcases mem_insert.mp a.2 with ha | haS
            · exact (se ha : a = y'B1) ▸ Reachable.refl _
            · obtain ⟨p⟩ := hSallH_conn ⟨a.1, haS⟩ ⟨w0, hw0⟩
              let f : {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (SallH : Set _)} →
                  {z : ↑{v : V | v ≠ x ∧ v ≠ x'} // z ∈ (B1S : Set _)} :=
                fun z => ⟨z.1, miM z.2⟩
              exact (Reachable.trans ⟨p.map ⟨f, fun h => h⟩⟩
                (SimpleGraph.Adj.reachable (show B1.Adj (f ⟨w0, hw0⟩) y'B1 from hw0y')))
          exact mk_connected ⟨y'B1⟩ fun a b => (reach a).trans (reach b).symm
        apply hB1_nonsep
        refine ⟨hB1_conn, ⟨c, miM hcSall⟩, fun hB1c => ?_⟩
        apply hebE.1
        have hy'c : y' ≠ c := Ne.symm hcy'
        have reach_y' : ∀ a : {w : ↑{v : V | v ≠ x ∧ v ≠ x'} // w ≠ c},
            (H2.induce {w | w ≠ c}).Reachable a ⟨y', hy'c⟩ := by
          intro a
          by_cases haB : a.1 ∈ B
          · obtain ⟨p⟩ := hBconn ⟨a.1, haB⟩ ⟨y', hy'B⟩
            obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
            have hL : IsSimplePath H2 a.1 y' (Lp.map Subtype.val) :=
              hLp.map Subtype.val svi (fun _ _ h => h)
            exact reachable_induce_of_isSimplePath hL fun w hw hwc => by
              obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw; exact hcB (hwc ▸ z.2)
          · have haSall : a.1 ∈ SallH := by
              have haU : a.1 ∈ Y.biUnion (outComp H2 yH2) := by
                by_contra h'; exact haB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
              obtain ⟨z, hzY, haz⟩ := mem_biUnion.mp haU
              rw [hy'Eq, mem_singleton] at hzY; subst hzY; exact haz
            obtain ⟨p⟩ := hB1c ⟨⟨a.1, miM haSall⟩, fun h => a.2 (congrArg Subtype.val h)⟩
              ⟨⟨y', miS ..⟩, fun h => hy'c (congrArg Subtype.val h)⟩
            obtain ⟨Lp, hLp, _⟩ := exists_isSimplePath_of_walk p
            have hL1 : IsSimplePath B1 ⟨a.1, miM haSall⟩ ⟨y', miS ..⟩ (Lp.map Subtype.val) :=
              hLp.map Subtype.val svi (fun _ _ h => h)
            have hL2 : IsSimplePath H2 a.1 y' ((Lp.map Subtype.val).map Subtype.val) :=
              hL1.map Subtype.val svi (fun _ _ h => h)
            exact reachable_induce_of_isSimplePath hL2 fun w hw hwc => by
              obtain ⟨zB, hzB, rfl⟩ := List.mem_map.mp hw
              obtain ⟨zC, _, rfl⟩ := List.mem_map.mp hzB
              exact zC.2 (se hwc)
        exact mk_connected ⟨⟨y', hy'c⟩⟩ fun a b => (reach_y' a).trans (reach_y' b).symm
    rw [hc_eq] at hebE
    have hE_eq : E = SallH := by
      obtain ⟨e0, he0E⟩ := hebE.2.1.1
      have he0y' : e0 ≠ y' := fun h => hebE.2.1.2.1 (h ▸ he0E)
      have he0Sall : e0 ∈ SallH := by
        refine mem_filter.mpr ⟨mem_univ _, he0y', fun he0_y => ?_⟩
        obtain ⟨_, hr⟩ := (mem_compWithout_iff hyy').mp he0_y
        have hy_in_E : yH2 ∈ compWithout H2 y' e0 := (mem_compWithout_iff he0y').mpr ⟨hyy', hr.symm⟩
        rw [← compWithout_eq_of_mem hebE.2.1 he0E] at hy_in_E
        exact hy_notE hy_in_E
      have hSall_comp : IsCompWithout H2 y' SallH :=
        ⟨hSallH_ne, hy'_notSallH, fun a ha b hby' hab => outComp_closed hyy' ha hby' hab, hSallH_conn⟩
      rw [compWithout_eq_of_mem hebE.2.1 he0E, ← compWithout_eq_of_mem hSall_comp he0Sall]
    refine ⟨x''H, hE_eq ▸ hx''SallH, ?_⟩
    exact Or.inr ⟨fun h => hySall (mem_map.mpr ⟨x''H, hx''SallH, (congrArg Subtype.val h).symm⟩),
      Or.inr ⟨rfl, rfl⟩⟩
  have hF_le : ((feasSet G x y k).erase x').card ≤ (feasSet G' x''H yH2 (k - 2)).card := by
    refine card_le_card_of_injOn (fun w =>
      if h : w ≠ x ∧ w ≠ x' then ⟨w, h⟩ else x''H) ?_ ?_
    · intro w hw
      rcases mem_erase.mp hw with ⟨hwx', hwF⟩
      rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
      have hwx'' : w ≠ x'' := fun h => by subst h; omega
      simp only [dif_pos (And.intro hwx hwx'), mem_coe, mem_feasSet_iff]
      refine ⟨fun h => hwx'' (hx''eq ▸ congrArg Subtype.val h),
        fun h => hwy (congrArg Subtype.val h), ?_⟩
      have hdrop := hH2_deg w hwx hwx'
      have hadd : gDeg H2 ⟨w, hwx, hwx'⟩ ≤ gDeg G' ⟨w, hwx, hwx'⟩ := by
        rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'})
      dsimp only [H2] at hdrop hadd; omega
    · intro w1 hw1 w2 hw2 heq
      rcases mem_erase.mp hw1 with ⟨h1x', h1F⟩
      rcases mem_erase.mp hw2 with ⟨h2x', h2F⟩
      have h1x : w1 ≠ x := (mem_feasSet_iff.mp h1F).1
      have h2x : w2 ≠ x := (mem_feasSet_iff.mp h2F).1
      simp only [dif_pos (And.intro h1x h1x'), dif_pos (And.intro h2x h2x'), Subtype.mk.injEq] at heq
      exact heq
  rw [card_erase_of_mem hx'F] at hF_le
  have hx''H_ne_y : x''H ≠ yH2 := fun h => hySall (mem_map.mpr ⟨x''H, hx''SallH, congrArg Subtype.val h⟩)
  obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (n - 2) G' (a := x''H) (b := yH2)
    hx''H_ne_y hG'2 hH2_card (by omega)
  have hLp_H2 : IsSimplePath H2 x''H yH2 Lp := isSimplePath_addEdge_endpoints hLp (by omega)
  let P := Lp.map Subtype.val
  have hx''val : x''H.1 = x'' := hx''eq
  have hP : IsSimplePath G x'' y P := by
    have := hLp_H2.map Subtype.val svi (fun _ _ h => h)
    rwa [hx''val] at this
  have hx_notP : x ∉ P := fun h => by obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact w.2.1 hw
  have hx'_notP : x' ∉ P := fun h => by obtain ⟨w, _, hw⟩ := List.mem_map.mp h; exact w.2.2 hw
  have hP1 : IsSimplePath G x' y (x' :: P) := isSimplePath_cons hx'x'' hx'_notP hP
  have hP2 : IsSimplePath G x y (x :: x' :: P) :=
    isSimplePath_cons hxx' (fun h => by
      rcases List.mem_cons.mp h with h1 | h2
      · exact hxx'.ne h1
      · exact hx_notP h2) hP1
  have := ctx.hno _ hP2
  simp only [P, List.length_cons, List.length_map] at this; omega
private lemma insert_outComp_connected [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (hconn : H.Connected) {y0 z : V} (hyz : y0 ≠ z) :
    (H.induce ((insert z (outComp H y0 z) : Finset V) : Set V)).Connected := by
  classical
  let S : Finset V := insert z (outComp H y0 z)
  let zS : {v : V // v ∈ (S : Set V)} := ⟨z, miS ..⟩
  have reach_z : ∀ a : {v : V // v ∈ (S : Set V)}, (H.induce (S : Set V)).Reachable a zS := by
    intro a
    rcases mem_insert.mp a.2 with ha | haOut
    · exact (se ha : a = zS) ▸ Reachable.refl _
    · have haz : a.1 ≠ z := (mem_filter.mp haOut).2.1
      let Ca := compWithout H z a.1
      have hCa_comp : IsCompWithout H z Ca := isCompWithout_compWithout haz
      have hCa_sub : Ca ⊆ outComp H y0 z := by
        intro w hw
        obtain ⟨hwz, hr⟩ := (mem_compWithout_iff haz).mp hw
        refine mem_filter.mpr ⟨mem_univ _, hwz, fun hw_y => ?_⟩
        obtain ⟨_, hry⟩ := (mem_compWithout_iff hyz).mp hw_y
        exact (mem_filter.mp haOut).2.2 ((mem_compWithout_iff hyz).mpr ⟨haz, hry.trans hr.symm⟩)
      obtain ⟨w0, hw0Ca, hw0z⟩ := exists_adj_cut_of_compWithout hconn hCa_comp
      obtain ⟨p⟩ := hCa_comp.2.2.2 ⟨a.1, self_mem_compWithout haz⟩ ⟨w0, hw0Ca⟩
      let f : {v : V // v ∈ (Ca : Set V)} → {v : V // v ∈ (S : Set V)} :=
        fun v => ⟨v.1, miM (hCa_sub v.2)⟩
      have hr1 : (H.induce (S : Set V)).Reachable a (f ⟨w0, hw0Ca⟩) :=
        ⟨(p.map ⟨f, fun h => h⟩).copy (se rfl) rfl⟩
      have hadj : (H.induce (S : Set V)).Adj (f ⟨w0, hw0Ca⟩) zS := hw0z
      exact hr1.trans hadj.reachable
  exact mk_connected ⟨zS⟩ fun a b => (reach_z a).trans (reach_z b).symm
private lemma two_cutVerts_facts [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V}
    {x y u0 x' : V} (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hu0x : u0 ≠ x) (hu0y : u0 ≠ y) (hu0_nf : gDeg G u0 < k)
    (hxx' : G.Adj x x') (hu0x' : G.Adj u0 x') (hx'y : x' ≠ y) :
    let H2 := G.induce {v : V | v ≠ x ∧ v ≠ x'}
    let yH2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨y, ctx.hxy.symm, hx'y.symm⟩
    let Y := cutVertsOfBlock H2 yH2
    7 ≤ k ∧
    ∀ z ∈ Y,
      let SzV : Finset V := (outComp H2 yH2 z).map vEmb
      (∃ v ∈ SzV, gDeg G v < k) ∧
      G.Adj y z.1 ∧
      (∃ Q : List V, IsSimplePath G x x' Q ∧ 4 ≤ Q.length ∧
        ∀ w ∈ Q, w = x ∨ w = x' ∨ w = z.1 ∨ w ∈ SzV) ∧
      (∃ P : List V, IsSimplePath G x' z.1 P ∧ 3 ≤ P.length ∧
        ∀ w ∈ P, w = x' ∨ w = z.1 ∨ w ∈ SzV) := by
  classical
  intro H2 yH2 Y
  have h6x := claim6_feas_exact ctx hk5 hxy_adj
  have h6y := claim6_feas_exact ctx.symm hk5 hxy_adj.symm
  obtain ⟨hH2_conn, _, _⟩ := del_xx'_props ctx hk5 hxy_adj hxx'
  obtain ⟨_, hy_notCut⟩ := claim8_del_xx'_sep ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  change ¬ IsCutVertex H2 yH2 at hy_notCut
  have hY2 : 2 ≤ Y.card := claim9_B_not_endBlock ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  let B := blockOf H2 yH2
  have hyB : yH2 ∈ B := mem_blockOf_self hy_notCut
  have hYsubB : Y ⊆ B := cutVertsOfBlock_subset_blockOf
  have hB2card : 2 ≤ B.card := by
    have hy_notY : yH2 ∉ Y := fun h => hy_notCut (mem_filter.mp h).2.1
    have hle := card_le_card (Finset.insert_subset hyB hYsubB)
    rw [card_insert_of_notMem hy_notY] at hle; omega
  have hBconn : (H2.induce (B : Set _)).Connected := (blockOf_connected_and_nonsep hH2_conn hy_notCut hB2card).1
  have hper_z : ∀ z ∈ Y,
      let SzV : Finset V := (outComp H2 yH2 z).map vEmb
      (∃ v ∈ SzV, gDeg G v < k) ∧
      G.Adj y z.1 ∧
      (∃ Q : List V, IsSimplePath G x x' Q ∧ 4 ≤ Q.length ∧
        ∀ w ∈ Q, w = x ∨ w = x' ∨ w = z.1 ∨ w ∈ SzV) ∧
      (∃ P : List V, IsSimplePath G x' z.1 P ∧ 3 ≤ P.length ∧
        ∀ w ∈ P, w = x' ∨ w = z.1 ∨ w ∈ SzV) := by
    intro z hzY SzV
    have hzCut : IsCutVertex H2 z := (mem_filter.mp hzY).2.1
    have hyz : yH2 ≠ z := fun h => hy_notCut (h ▸ hzCut)
    have hSz_ne : (outComp H2 yH2 z).Nonempty := outComp_nonempty hy_notCut hzCut
    have hSzV_ne : SzV.Nonempty := ⟨(hSz_ne.choose).1, mem_map.mpr ⟨_, hSz_ne.choose_spec, rfl⟩⟩
    have hxSz : x ∉ SzV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.1 hw
    have hx'Sz : x' ∉ SzV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.2 hw
    have hzSz : z.1 ∉ SzV := fun h => by
      obtain ⟨w, hw, hweq⟩ := mem_map.mp h
      exact (mem_filter.mp hw).2.1 (se hweq)
    have hySz : y ∉ SzV := fun h => by
      obtain ⟨w, hw, hweq⟩ := mem_map.mp h
      have hwy : w = yH2 := se hweq
      exact (mem_filter.mp hw).2.2 (by rw [hwy]; exact self_mem_compWithout hyz)
    have hclSz : ∀ a ∈ SzV, ∀ b : V, b ≠ x → b ≠ x' → b ≠ z.1 → G.Adj a b → b ∈ SzV := by
      intro a ha b hbx hbx' hbz hab
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩,
        outComp_closed hyz ha' (fun h => hbz (congrArg Subtype.val h)) hab, rfl⟩
    let Uz : Finset V := insert x' (insert z.1 SzV)
    let x'U : {w : V // w ∈ (Uz : Set V)} := ⟨x', miS ..⟩
    let zU : {w : V // w ∈ (Uz : Set V)} := ⟨z.1, miM (miS ..)⟩
    let Gz := addEdge (G.induce (Uz : Set V)) x'U zU
    have hGz2 : IsTwoConn Gz := isTwoConn_twoCut_side_del_x ctx hk5 hxy_adj hxx'.ne.symm z.2.1 z.2.2.symm
      hSzV_ne hxSz hx'Sz hzSz hclSz
    have hnf_ex : ∃ v ∈ SzV, gDeg G v < k := by
      by_contra hall; push Not at hall
      have hUzcard : Fintype.card {w : V // w ∈ (Uz : Set V)} = SzV.card + 2 := by
        rw [card_coe_finset, card_insert_of_notMem (by simp [z.2.2.symm, hx'Sz]),
          card_insert_of_notMem hzSz]
      have hF_le : SzV.card ≤ (feasSet Gz x'U zU (k - 1)).card := by
        refine card_le_card_of_injOn (fun w => if h : w ∈ Uz then ⟨w, h⟩ else x'U) ?_ ?_
        · intro w hwS
          have hwU : w ∈ Uz := miM (miM hwS)
          have hwx' : w ≠ x' := fun h => hx'Sz (h ▸ hwS)
          have hwz : w ≠ z.1 := fun h => hzSz (h ▸ hwS)
          simp only [dif_pos hwU, mem_coe, mem_feasSet_iff]
          refine ⟨fun h => hwx' (congrArg Subtype.val h), fun h => hwz (congrArg Subtype.val h), ?_⟩
          have hdw := hall w hwS
          have hnb_sub : (G.neighborFinset w).erase x ⊆ Uz := by
            intro q hq
            rcases mem_erase.mp hq with ⟨hqx, hqN⟩
            have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hqN
            by_cases hqx' : q = x'
            · rw [hqx']; exact mem_insert_self ..
            · by_cases hqz : q = z.1
              · rw [hqz]; exact mem_insert_of_mem (mem_insert_self ..)
              · exact miM (miM (hclSz w hwS q hqx hqx' hqz hwq))
          have hge1 : gDeg (G.induce (Uz : Set V)) ⟨w, hwU⟩ ≤ gDeg Gz ⟨w, hwU⟩ := by
            rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwU⟩ : {v : V // v ∈ (Uz : Set V)})
          rw [gDeg_induce_eq] at hge1; dsimp only at hge1
          have hle1 := card_le_card (Finset.subset_inter (erase_subset ..) hnb_sub)
          have hle2 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase x).card := by
            by_cases hxw : x ∈ G.neighborFinset w
            · rw [card_erase_of_mem hxw]
            · rw [erase_eq_of_notMem hxw]; omega
          rw [card_neighborFinset_eq_degree, ← gDeg_eq] at hle2
          omega
        · intro w1 hw1 w2 hw2 heq
          have h1 : w1 ∈ Uz := miM (miM hw1)
          have h2 : w2 ∈ Uz := miM (miM hw2)
          simp only [dif_pos h1, dif_pos h2, Subtype.mk.injEq] at heq; exact heq
      have hSzpos : 1 ≤ SzV.card := card_pos.mpr hSzV_ne
      obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 1) (by omega) (SzV.card + 2) Gz (a := x'U) (b := zU)
        (fun h => z.2.2.symm (congrArg Subtype.val h)) hGz2 hUzcard (by omega)
      have hLp_ind : IsSimplePath (G.induce (Uz : Set V)) x'U zU Lp :=
        isSimplePath_addEdge_endpoints hLp (by omega)
      let P := Lp.map Subtype.val
      have hP : IsSimplePath G x' z.1 P := hLp_ind.map Subtype.val svi (fun _ _ h => h)
      obtain ⟨pq⟩ := hBconn ⟨z, hYsubB hzY⟩ ⟨yH2, hyB⟩
      obtain ⟨Lq, hLq, _⟩ := exists_isSimplePath_of_walk pq
      have hLqH : IsSimplePath H2 z yH2 (Lq.map Subtype.val) :=
        hLq.map Subtype.val svi (fun _ _ h => h)
      let Q := (Lq.map Subtype.val).map Subtype.val
      have hQ : IsSimplePath G z.1 y Q := hLqH.map Subtype.val svi (fun _ _ h => h)
      have hQ2 : 2 ≤ Q.length := isSimplePath_two_le_length_of_ne hQ (fun h => hyz.symm (se h))
      have hmeet : ∀ w ∈ P, w ∈ Q → w = z.1 := by
        intro w hwP hwQ
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hwP
        obtain ⟨wH, hwH_in, hwHeq⟩ := List.mem_map.mp hwQ
        obtain ⟨wB, _, rfl⟩ := List.mem_map.mp hwH_in
        rcases mem_insert.mp u.2 with h1 | h2
        · exact absurd (hwHeq.trans h1) wB.1.2.2
        · rcases mem_insert.mp h2 with h3 | h4
          · exact h3
          · obtain ⟨q, hqOut, hqeq⟩ := mem_map.mp h4
            have hqw : q = wB.1 := se (hqeq.trans hwHeq.symm)
            exact absurd (mem_biUnion.mpr ⟨z, hzY, hqw ▸ hqOut⟩) (mem_sdiff.mp wB.2).2
      obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hP hQ hmeet
      have hx_notR : x ∉ R := fun hxR => by
        rcases hRsub x hxR with hxP | hxQ
        · obtain ⟨u, _, hu⟩ := List.mem_map.mp hxP
          rcases mem_insert.mp u.2 with h1 | h2
          · exact hxx'.ne (hu.symm.trans h1)
          · rcases mem_insert.mp h2 with h3 | h4
            · exact z.2.1 (hu.symm.trans h3).symm
            · exact hxSz (hu ▸ h4)
        · obtain ⟨wH, _, hwHeq⟩ := List.mem_map.mp hxQ
          exact wH.2.1 hwHeq
      have hR2 := isSimplePath_cons hxx' hx_notR hR
      have := ctx.hno _ hR2
      simp only [P, List.length_cons, List.length_map] at this hRlen; omega
    obtain ⟨v, hvSz, hv_nf⟩ := hnf_ex
    have hyz_adj : G.Adj y z.1 := by
      have hvx : v ≠ x := fun h => hxSz (h ▸ hvSz)
      have hvy : v ≠ y := fun h => hySz (h ▸ hvSz)
      have hnot_xv : ¬ G.Adj x v := fun hxv => by
        have := (mem_feasSet_iff.mp (h6x.2 v hxv hvy)).2.2; omega
      have hsub : G.neighborFinset y ∩ G.neighborFinset v ⊆ ({x', z.1} : Finset V) := by
        intro q hq
        rcases mem_inter.mp hq with ⟨hqNy, hqNv⟩
        have hyq : G.Adj y q := (mem_neighborFinset G y q).mp hqNy
        have hvq : G.Adj v q := (mem_neighborFinset G v q).mp hqNv
        have hqx : q ≠ x := fun h => hnot_xv (h ▸ hvq.symm)
        by_cases hqx' : q = x'
        · rw [hqx']; exact mem_insert_self ..
        · refine miM (mem_singleton.mpr ?_)
          obtain ⟨vH, hvOut, rfl⟩ := mem_map.mp hvSz
          let qH : ↑{w : V | w ≠ x ∧ w ≠ x'} := ⟨q, hqx, hqx'⟩
          by_contra hqz
          have hqOut : qH ∈ outComp H2 yH2 z := outComp_closed hyz hvOut (fun h => hqz (congrArg Subtype.val h)) hvq
          exact hyz (adj_outComp_blockOf hy_notCut hzY hqOut hyB hyq.symm)
      have hcomm := claim7_common_nb ctx.symm hk5 hxy_adj.symm hvy hvx hv_nf
      have hpair_eq : G.neighborFinset y ∩ G.neighborFinset v = {x', z.1} := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [card_pair z.2.2.symm]; exact hcomm
      have hz_in : z.1 ∈ G.neighborFinset y ∩ G.neighborFinset v := by
        rw [hpair_eq]; exact mem_insert_of_mem (mem_singleton_self _)
      exact (mem_neighborFinset G y z.1).mp (mem_inter.mp hz_in).1
    have hQ_ex : ∃ Q : List V, IsSimplePath G x x' Q ∧ 4 ≤ Q.length ∧
        ∀ w ∈ Q, w = x ∨ w = x' ∨ w = z.1 ∨ w ∈ SzV := by
      have hvx : v ≠ x := fun h => hxSz (h ▸ hvSz)
      have hvy : v ≠ y := fun h => hySz (h ▸ hvSz)
      have hcomm := claim7_common_nb ctx hk5 hxy_adj hvx hvy hv_nf
      obtain ⟨b0, hb0Sz, hx'b0⟩ := exists_adj_of_closed_del_x ctx hk5 hxy_adj hxx'.ne.symm z.2.1 z.2.2.symm
        hSzV_ne hxSz hx'Sz hzSz hclSz
      have hpair_ex : ∃ a ∈ insert z.1 SzV, ∃ b ∈ insert z.1 SzV, a ≠ b ∧ G.Adj x a ∧ G.Adj x' b := by
        by_contra hnone; push Not at hnone
        have ha0_ex : ∃ a0 ∈ insert z.1 SzV, G.Adj x a0 := by
          have hpos : 0 < ((G.neighborFinset x ∩ G.neighborFinset v).erase x').card := by
            by_cases hx'I : x' ∈ G.neighborFinset x ∩ G.neighborFinset v
            · rw [card_erase_of_mem hx'I]; omega
            · rw [erase_eq_of_notMem hx'I]; omega
          obtain ⟨a0, ha0⟩ := card_pos.mp hpos
          rcases mem_erase.mp ha0 with ⟨ha0x', ha0I⟩
          rcases mem_inter.mp ha0I with ⟨ha0Nx, ha0Nv⟩
          have hxa0 : G.Adj x a0 := (mem_neighborFinset G x a0).mp ha0Nx
          have hva0 : G.Adj v a0 := (mem_neighborFinset G v a0).mp ha0Nv
          by_cases ha0z : a0 = z.1
          · exact ⟨a0, by rw [ha0z]; exact mem_insert_self .., hxa0⟩
          · exact ⟨a0, miM (hclSz v hvSz a0 hxa0.ne.symm ha0x' ha0z hva0), hxa0⟩
        obtain ⟨a0, ha0S, hxa0⟩ := ha0_ex
        have ha0_eq_b0 : a0 = b0 := by
          by_contra hne; exact hnone a0 ha0S b0 (miM hb0Sz) hne hxa0 hx'b0
        have ha0_ne_y : a0 ≠ y := by
          rcases mem_insert.mp ha0S with rfl | h1
          · exact fun h => hyz.symm (se h)
          · exact fun h => hySz (h ▸ h1)
        have ha0_feas : k ≤ gDeg G a0 := (mem_feasSet_iff.mp (h6x.2 a0 hxa0 ha0_ne_y)).2.2
        have hva0_ne : v ≠ a0 := fun h => by subst h; omega
        have hnot_x'v : ¬ G.Adj x' v := fun hx'v =>
          hnone a0 ha0S v (miM hvSz) hva0_ne.symm hxa0 hx'v
        have hsub1 : G.neighborFinset x ∩ G.neighborFinset v ⊆ {a0} := by
          intro q hq
          rcases mem_inter.mp hq with ⟨hqNx, hqNv⟩
          have hxq : G.Adj x q := (mem_neighborFinset G x q).mp hqNx
          have hvq : G.Adj v q := (mem_neighborFinset G v q).mp hqNv
          have hqx' : q ≠ x' := fun h => hnot_x'v (h ▸ hvq.symm)
          have hqS : q ∈ insert z.1 SzV := by
            by_cases hqz : q = z.1
            · rw [hqz]; exact mem_insert_self ..
            · exact miM (hclSz v hvSz q hxq.ne.symm hqx' hqz hvq)
          rw [mem_singleton]
          by_contra hqa0
          exact hnone q hqS b0 (miM hb0Sz) (ha0_eq_b0 ▸ hqa0) hxq hx'b0
        have := card_le_card hsub1; rw [card_singleton] at this; omega
      obtain ⟨a, haS, b, hbS, hab_ne, hxa, hx'b⟩ := hpair_ex
      have hconn_zS : (H2.induce ((insert z (outComp H2 yH2 z) : Finset _) : Set _)).Connected :=
        insert_outComp_connected hH2_conn hyz
      have haH_ex : ∃ aH ∈ insert z (outComp H2 yH2 z), aH.1 = a := by
        rcases mem_insert.mp haS with rfl | ha1
        · exact ⟨z, miS .., rfl⟩
        · obtain ⟨aH, haH, rfl⟩ := mem_map.mp ha1
          exact ⟨aH, miM haH, rfl⟩
      have hbH_ex : ∃ bH ∈ insert z (outComp H2 yH2 z), bH.1 = b := by
        rcases mem_insert.mp hbS with rfl | hb1
        · exact ⟨z, miS .., rfl⟩
        · obtain ⟨bH, hbH, rfl⟩ := mem_map.mp hb1
          exact ⟨bH, miM hbH, rfl⟩
      obtain ⟨aH, haHin, rfl⟩ := haH_ex
      obtain ⟨bH, hbHin, rfl⟩ := hbH_ex
      obtain ⟨p⟩ := hconn_zS ⟨aH, haHin⟩ ⟨bH, hbHin⟩
      obtain ⟨L0, hL0, _⟩ := exists_isSimplePath_of_walk p
      have hL0H : IsSimplePath H2 aH bH (L0.map Subtype.val) :=
        hL0.map Subtype.val svi (fun _ _ h => h)
      let Q0 := (L0.map Subtype.val).map Subtype.val
      have hQ0 : IsSimplePath G aH.1 bH.1 Q0 := hL0H.map Subtype.val svi (fun _ _ h => h)
      have hQ0_len2 : 2 ≤ Q0.length := isSimplePath_two_le_length_of_ne hQ0 hab_ne
      have hQ0_in : ∀ w ∈ Q0, w = z.1 ∨ w ∈ SzV := fun w hw => by
        obtain ⟨wH, hwH_in, rfl⟩ := List.mem_map.mp hw
        obtain ⟨wS, _, rfl⟩ := List.mem_map.mp hwH_in
        rcases mem_insert.mp wS.2 with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr (mem_map.mpr ⟨wS.1, h2, rfl⟩)
      have hx_notQ0 : x ∉ Q0 := fun h => by
        obtain ⟨wH, _, hw⟩ := List.mem_map.mp h; exact wH.2.1 hw
      have hx'_notQ0 : x' ∉ Q0 := fun h => by
        obtain ⟨wH, _, hw⟩ := List.mem_map.mp h; exact wH.2.2 hw
      have hQ1 : IsSimplePath G aH.1 x' (Q0 ++ [x']) := by
        simpa using (isSimplePath_cons hx'b (by simpa using hx'_notQ0) hQ0.reverse).reverse
      have hQ : IsSimplePath G x x' (x :: (Q0 ++ [x'])) :=
        isSimplePath_cons hxa (fun h => by
          rcases List.mem_append.mp h with h1 | h2
          · exact hx_notQ0 h1
          · exact hxx'.ne (List.mem_singleton.mp h2)) hQ1
      refine ⟨x :: (Q0 ++ [x']), hQ, ?_, fun w hw => ?_⟩
      · simp only [List.length_cons, List.length_append]; omega
      · rcases List.mem_cons.mp hw with rfl | h1
        · exact Or.inl rfl
        · rcases List.mem_append.mp h1 with h2 | h3
          · rcases hQ0_in w h2 with h4 | h5
            · exact Or.inr (Or.inr (Or.inl h4))
            · exact Or.inr (Or.inr (Or.inr h5))
          · exact Or.inr (Or.inl (List.mem_singleton.mp h3))
    have hP_ex : ∃ P : List V, IsSimplePath G x' z.1 P ∧ 3 ≤ P.length ∧
        ∀ w ∈ P, w = x' ∨ w = z.1 ∨ w ∈ SzV := by
      let vU : {w : V // w ∈ (Uz : Set V)} := ⟨v, miM (miM hvSz)⟩
      obtain ⟨Lp, hLp, hv_in⟩ := twoConn_path_through hGz2
        (show x'U ≠ zU from fun h => z.2.2.symm (congrArg Subtype.val h))
        (show vU ≠ x'U from fun h => by
          have h1 : v = x' := congrArg Subtype.val h
          exact hx'Sz (h1 ▸ hvSz))
        (show vU ≠ zU from fun h => by
          have h1 : v = z.1 := congrArg Subtype.val h
          exact hzSz (h1 ▸ hvSz))
      have hLp3 : 3 ≤ Lp.length := by
        have hsub : ({x'U, zU, vU} : Finset _) ⊆ Lp.toFinset := by
          intro q hq; rw [List.mem_toFinset]
          rcases mem_insert.mp hq with hq1 | h1
          · rw [hq1]; exact hLp.head_mem
          · rcases mem_insert.mp h1 with hq2 | h2
            · rw [hq2]; exact hLp.last_mem
            · rw [mem_singleton.mp h2]; exact hv_in
        have h3 : ({x'U, zU, vU} : Finset _).card = 3 := by
          have h1 : x'U ≠ zU := fun h => z.2.2.symm (congrArg Subtype.val h)
          have h2 : x'U ≠ vU := fun h => by
            have h1' : x' = v := congrArg Subtype.val h
            exact hx'Sz (h1'.symm ▸ hvSz)
          have h3' : zU ≠ vU := fun h => by
            have h1' : z.1 = v := congrArg Subtype.val h
            exact hzSz (h1'.symm ▸ hvSz)
          rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3']
        have := card_le_card hsub; have := List.toFinset_card_le Lp; omega
      have hLp_ind : IsSimplePath (G.induce (Uz : Set V)) x'U zU Lp :=
        isSimplePath_addEdge_endpoints hLp hLp3
      refine ⟨Lp.map Subtype.val, hLp_ind.map Subtype.val svi (fun _ _ h => h),
        by rw [List.length_map]; exact hLp3, fun w hw => ?_⟩
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      rcases mem_insert.mp u.2 with h1 | h2
      · exact Or.inl h1
      · rcases mem_insert.mp h2 with h3 | h4
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h4)
    exact ⟨⟨v, hvSz, hv_nf⟩, hyz_adj, hQ_ex, hP_ex⟩
  have hk7 : 7 ≤ k := by
    obtain ⟨z1, hz1Y, z2, hz2Y, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
    obtain ⟨_, hyz1, _, ⟨P, hP, hPlen, hP_in⟩⟩ := hper_z z1 hz1Y
    obtain ⟨_, _, ⟨Q, hQ, hQlen, hQ_in⟩, _⟩ := hper_z z2 hz2Y
    have hdisjOut := outComp_disjoint hH2_conn hy_notCut hz1Y hz2Y hz12
    have hmeet : ∀ w ∈ Q, w ∈ P → w = x' := by
      intro w hwQ hwP
      rcases hQ_in w hwQ with hwx1 | hwx2 | hwz2 | hw2
      · rw [hwx1] at hwP
        rcases hP_in x hwP with h1 | h2 | h3
        · exact absurd h1 hxx'.ne
        · exact absurd h2 z1.2.1.symm
        · obtain ⟨u, _, hu⟩ := mem_map.mp h3; exact absurd hu u.2.1
      · exact hwx2
      · rw [hwz2] at hwP
        rcases hP_in z2.1 hwP with h1 | h2 | h3
        · exact absurd h1 z2.2.2
        · exact absurd (se h2) hz12.symm
        · obtain ⟨u, hu1, hueq⟩ := mem_map.mp h3
          have hu_eq : u = z2 := se hueq
          exact absurd (mem_biUnion.mpr ⟨z1, hz1Y, hu_eq ▸ hu1⟩) (mem_sdiff.mp (hYsubB hz2Y)).2
      · rcases hP_in w hwP with h1 | h2 | hw1
        · obtain ⟨u, _, hu⟩ := mem_map.mp (h1 ▸ hw2); exact absurd hu u.2.2
        · obtain ⟨u, hu2, hueq⟩ := mem_map.mp (h2 ▸ hw2)
          have hu_eq : u = z1 := se hueq
          exact absurd (mem_biUnion.mpr ⟨z2, hz2Y, hu_eq ▸ hu2⟩) (mem_sdiff.mp (hYsubB hz1Y)).2
        · obtain ⟨u1, hu1, rfl⟩ := mem_map.mp hw1
          obtain ⟨u2, hu2, hueq⟩ := mem_map.mp hw2
          exact absurd ((se hueq : u2 = u1) ▸ hu2) (Finset.disjoint_left.mp hdisjOut hu1)
    obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hQ hP hmeet
    have hy_notR : y ∉ R := fun hyR => by
      rcases hRsub y hyR with hyQ | hyP
      · rcases hQ_in y hyQ with h1 | h2 | h3 | h4
        · exact ctx.hxy h1.symm
        · exact hx'y h2.symm
        · exact hy_notCut ((se h3.symm : z2 = yH2) ▸ (mem_filter.mp hz2Y).2.1)
        · obtain ⟨u, hu2, hueq⟩ := mem_map.mp h4
          have huy : u = yH2 := se hueq
          have hyz2 : yH2 ≠ z2 := fun h => hy_notCut (h ▸ (mem_filter.mp hz2Y).2.1)
          exact (mem_filter.mp hu2).2.2 (by rw [huy]; exact self_mem_compWithout hyz2)
      · rcases hP_in y hyP with h1 | h2 | h3
        · exact hx'y h1.symm
        · exact hy_notCut ((se h2.symm : z1 = yH2) ▸ (mem_filter.mp hz1Y).2.1)
        · obtain ⟨u, hu1, hueq⟩ := mem_map.mp h3
          have huy : u = yH2 := se hueq
          have hyz1 : yH2 ≠ z1 := fun h => hy_notCut (h ▸ (mem_filter.mp hz1Y).2.1)
          exact (mem_filter.mp hu1).2.2 (by rw [huy]; exact self_mem_compWithout hyz1)
    have hR2 : IsSimplePath G x y (R ++ [y]) := by
      simpa using (isSimplePath_cons hyz1 (by simpa using hy_notR) hR.reverse).reverse
    have := ctx.hno _ hR2
    simp only [List.length_append, List.length_singleton] at this; omega
  exact ⟨hk7, hper_z⟩
private lemma claim10_Si_ne_two [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V}
    {x y u0 x' : V} (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hu0x : u0 ≠ x) (hu0y : u0 ≠ y) (hu0_nf : gDeg G u0 < k)
    (hxx' : G.Adj x x') (hu0x' : G.Adj u0 x') (hx'y : x' ≠ y) :
    let H2 := G.induce {v : V | v ≠ x ∧ v ≠ x'}
    let yH2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨y, ctx.hxy.symm, hx'y.symm⟩
    ∀ z1 ∈ cutVertsOfBlock H2 yH2, (outComp H2 yH2 z1).card ≠ 2 := by
  classical
  intro H2 yH2 z1 hz1Y hSz1_2
  have h6x := claim6_feas_exact ctx hk5 hxy_adj
  obtain ⟨hH2_conn, hH2_card, hH2_deg⟩ := del_xx'_props ctx hk5 hxy_adj hxx'
  obtain ⟨_, hy_notCut⟩ := claim8_del_xx'_sep ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  change ¬ IsCutVertex H2 yH2 at hy_notCut
  have hY2 : 2 ≤ (cutVertsOfBlock H2 yH2).card :=
    claim9_B_not_endBlock ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  obtain ⟨hk7, hper_z⟩ := two_cutVerts_facts ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  let B := blockOf H2 yH2
  let Y := cutVertsOfBlock H2 yH2
  have hY2' : 2 ≤ Y.card := hY2
  have hyB : yH2 ∈ B := mem_blockOf_self hy_notCut
  have hYsubB : Y ⊆ B := cutVertsOfBlock_subset_blockOf
  have hB3 : 3 ≤ B.card := by
    have hsub : insert yH2 Y ⊆ B := Finset.insert_subset hyB hYsubB
    have hy_notY : yH2 ∉ Y := fun h => hy_notCut (mem_filter.mp h).2.1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hy_notY] at hle; omega
  have hB2 : IsTwoConn (H2.induce (B : Set _)) := blockOf_isTwoConn hH2_conn hy_notCut hB3
  let Sz1 := outComp H2 yH2 z1
  let Sz1V : Finset V := Sz1.map vEmb
  have hSz1V_2 : Sz1V.card = 2 := by rw [card_map]; exact hSz1_2
  have hz1Cut : IsCutVertex H2 z1 := (mem_filter.mp hz1Y).2.1
  have hyz1 : yH2 ≠ z1 := fun h => hy_notCut (h ▸ hz1Cut)
  have hxSz1 : x ∉ Sz1V := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.1 hw
  have hx'Sz1 : x' ∉ Sz1V := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.2 hw
  have hz1Sz1 : z1.1 ∉ Sz1V := fun h => by
    obtain ⟨w, hw, hweq⟩ := mem_map.mp h; exact (mem_filter.mp hw).2.1 (se hweq)
  have hySz1 : y ∉ Sz1V := fun h => by
    obtain ⟨w, hw, hweq⟩ := mem_map.mp h
    exact (mem_filter.mp hw).2.2 (by rw [(se hweq : w = yH2)]; exact self_mem_compWithout hyz1)
  have hcl1 : ∀ a ∈ Sz1V, ∀ b : V, b ≠ x → b ≠ x' → b ≠ z1.1 → G.Adj a b → b ∈ Sz1V := by
    intro a ha b hbx hbx' hbz hab
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩, outComp_closed hyz1 ha' (fun h => hbz (congrArg Subtype.val h)) hab, rfl⟩
  have hall_nf : ∀ w ∈ Sz1V, gDeg G w < k := by
    intro w hw
    have hnb_sub : G.neighborFinset w ⊆ ({x, x', z1.1} : Finset V) ∪ Sz1V.erase w := by
      intro q hq
      have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hq
      by_cases hqx : q = x
      · rw [hqx]; exact mem_union_left _ (mem_insert_self ..)
      · by_cases hqx' : q = x'
        · rw [hqx']; exact mem_union_left _ (mem_insert_of_mem (mem_insert_self ..))
        · by_cases hqz : q = z1.1
          · rw [hqz]; exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          · exact mem_union_right _ (mem_erase.mpr ⟨hwq.ne.symm, hcl1 w hw q hqx hqx' hqz hwq⟩)
    rw [gDeg_eq, ← card_neighborFinset_eq_degree]
    have h1 := card_le_card hnb_sub
    have h2 := Finset.card_union_le ({x, x', z1.1} : Finset V) (Sz1V.erase w)
    have h3 : ({x, x', z1.1} : Finset V).card ≤ 3 := by
      calc ({x, x', z1.1} : Finset V).card ≤ ({x', z1.1} : Finset V).card + 1 := card_insert_le ..
        _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
    have h4 : (Sz1V.erase w).card = 1 := by rw [card_erase_of_mem hw, hSz1V_2]
    omega
  have hxz1 : G.Adj x z1.1 := by
    obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < Sz1V.card)
    have hw0x : w0 ≠ x := fun h => hxSz1 (h ▸ hw0)
    have hw0y : w0 ≠ y := fun h => hySz1 (h ▸ hw0)
    have hcomm := claim7_common_nb ctx hk5 hxy_adj hw0x hw0y (hall_nf w0 hw0)
    have hsub : G.neighborFinset x ∩ G.neighborFinset w0 ⊆ ({x', z1.1} : Finset V) := by
      intro q hq
      rcases mem_inter.mp hq with ⟨hqNx, hqNw⟩
      have hxq : G.Adj x q := (mem_neighborFinset G x q).mp hqNx
      have hwq : G.Adj w0 q := (mem_neighborFinset G w0 q).mp hqNw
      by_cases hqx' : q = x'
      · rw [hqx']; exact mem_insert_self ..
      · refine miM (mem_singleton.mpr ?_)
        by_contra hqz
        have hqSz : q ∈ Sz1V := hcl1 w0 hw0 q hxq.ne.symm hqx' hqz hwq
        have hqy : q ≠ y := fun h => hySz1 (h ▸ hqSz)
        have hqf : k ≤ gDeg G q := (mem_feasSet_iff.mp (h6x.2 q hxq hqy)).2.2
        have hqnf := hall_nf q hqSz
        omega
    have hpair_eq : G.neighborFinset x ∩ G.neighborFinset w0 = {x', z1.1} := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_pair z1.2.2.symm]; exact hcomm
    have hz1_in : z1.1 ∈ G.neighborFinset x ∩ G.neighborFinset w0 := by
      rw [hpair_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (mem_neighborFinset G x z1.1).mp (mem_inter.mp hz1_in).1
  let Keep : Finset ↑{v : V | v ≠ x ∧ v ≠ x'} := univ \ Sz1
  let H3 := H2.induce (Keep : Set _)
  have hKeep_card : Keep.card = n - 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    change Fintype.card {v : V // v ≠ x ∧ v ≠ x'} - Sz1.card = n - 4
    rw [hH2_card, hSz1_2]; omega
  have hH3_card : Fintype.card {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (Keep : Set _)} = n - 4 := by
    rw [card_coe_finset, hKeep_card]
  have hB_sub_Keep : B ⊆ Keep := fun w hwB =>
    mem_sdiff.mpr ⟨mem_univ _, fun hwSz =>
      (mem_sdiff.mp hwB).2 (mem_biUnion.mpr ⟨z1, hz1Y, hwSz⟩)⟩
  have hH3_card3 : 3 ≤ Fintype.card {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (Keep : Set _)} := by
    rw [card_coe_finset]; have := card_le_card hB_sub_Keep; omega
  let z1H3 : {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (Keep : Set _)} := ⟨z1, hB_sub_Keep (hYsubB hz1Y)⟩
  let yH3 : {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (Keep : Set _)} := ⟨yH2, hB_sub_Keep hyB⟩
  have hreach_yH3_avoid_z1 : ∀ (a : {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (Keep : Set _)})
      (haz1 : a ≠ z1H3), (H3.induce {v | v ≠ z1H3}).Reachable ⟨a, haz1⟩ ⟨yH3, fun h => hyz1 (congrArg Subtype.val h)⟩ := by
    intro a haz1
    have hay : yH3 ≠ z1H3 := fun h => hyz1 (congrArg Subtype.val h)
    by_cases haB : a.1 ∈ B
    · obtain ⟨p⟩ := hB2.2 ⟨z1, hYsubB hz1Y⟩
        ⟨⟨a.1, haB⟩, fun h => haz1 (se (show a.1 = z1 from congrArg Subtype.val h))⟩
        ⟨⟨yH2, hyB⟩, fun h => hyz1 (congrArg Subtype.val h)⟩
      let f : {v : {w : ↑{t : V | t ≠ x ∧ t ≠ x'} // w ∈ (B : Set _)} // v ≠ ⟨z1, hYsubB hz1Y⟩} →
          {v : {w : ↑{t : V | t ≠ x ∧ t ≠ x'} // w ∈ (Keep : Set _)} // v ≠ z1H3} :=
        fun v => ⟨⟨v.1.1, hB_sub_Keep v.1.2⟩, fun h => v.2 (se (show v.1.1 = z1 from congrArg Subtype.val h))⟩
      exact ⟨(p.map ⟨f, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
    · have haU : a.1 ∈ Y.biUnion (outComp H2 yH2) := by
        by_contra h'; exact haB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
      obtain ⟨z, hzY, haz⟩ := mem_biUnion.mp haU
      have hzz1 : z ≠ z1 := fun h => by rw [h] at haz; exact (mem_sdiff.mp a.2).2 haz
      have hyz : yH2 ≠ z := fun h => hy_notCut (h ▸ (mem_filter.mp hzY).2.1)
      have hSz_sub_Keep : insert z (outComp H2 yH2 z) ⊆ Keep := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hwOut
        · exact hB_sub_Keep (hYsubB hzY)
        · exact mem_sdiff.mpr ⟨mem_univ _,
            Finset.disjoint_left.mp (outComp_disjoint hH2_conn hy_notCut hzY hz1Y hzz1) hwOut⟩
      have hz1_not_zS : z1 ∉ insert z (outComp H2 yH2 z) := by
        intro hmem; rcases mem_insert.mp hmem with h1 | h2
        · exact hzz1 h1.symm
        · exact (mem_sdiff.mp (hYsubB hz1Y)).2 (mem_biUnion.mpr ⟨z, hzY, h2⟩)
      obtain ⟨p1⟩ := insert_outComp_connected hH2_conn hyz ⟨a.1, miM haz⟩ ⟨z, miS ..⟩
      let f1 : {w : ↑{t : V | t ≠ x ∧ t ≠ x'} // w ∈ ((insert z (outComp H2 yH2 z) : Finset _) : Set _)} →
          {v : {w : ↑{t : V | t ≠ x ∧ t ≠ x'} // w ∈ (Keep : Set _)} // v ≠ z1H3} :=
        fun w => ⟨⟨w.1, hSz_sub_Keep w.2⟩, fun h => by
          have h1 : w.1 = z1 := congrArg Subtype.val h
          exact hz1_not_zS (h1 ▸ w.2)⟩
      have hr1 : (H3.induce {v | v ≠ z1H3}).Reachable ⟨a, haz1⟩
          ⟨⟨z, hB_sub_Keep (hYsubB hzY)⟩, fun h => hzz1 (congrArg Subtype.val h)⟩ :=
        ⟨(p1.map ⟨f1, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
      obtain ⟨p2⟩ := hB2.2 ⟨z1, hYsubB hz1Y⟩ ⟨⟨z, hYsubB hzY⟩, fun h => hzz1 (congrArg Subtype.val h)⟩
        ⟨⟨yH2, hyB⟩, fun h => hyz1 (congrArg Subtype.val h)⟩
      let f2 : {v : {w : ↑{t : V | t ≠ x ∧ t ≠ x'} // w ∈ (B : Set _)} // v ≠ ⟨z1, hYsubB hz1Y⟩} →
          {v : {w : ↑{t : V | t ≠ x ∧ t ≠ x'} // w ∈ (Keep : Set _)} // v ≠ z1H3} :=
        fun v => ⟨⟨v.1.1, hB_sub_Keep v.1.2⟩, fun h => v.2 (se (show v.1.1 = z1 from congrArg Subtype.val h))⟩
      have hr2 : (H3.induce {v | v ≠ z1H3}).Reachable
          ⟨⟨z, hB_sub_Keep (hYsubB hzY)⟩, fun h => hzz1 (congrArg Subtype.val h)⟩ ⟨yH3, hay⟩ :=
        ⟨(p2.map ⟨f2, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
      exact hr1.trans hr2
  have hz1_notCut_H3 : ¬ IsCutVertex H3 z1H3 := fun hcut => hcut <|
    mk_connected ⟨⟨yH3, fun h => hyz1 (congrArg Subtype.val h)⟩⟩ fun a b =>
      (hreach_yH3_avoid_z1 a.1 a.2).trans (hreach_yH3_avoid_z1 b.1 b.2).symm
  have hH3_conn : H3.Connected := by
    obtain ⟨wB, hwB, hwBz1⟩ := exists_adj_cut_of_compWithout hB2.connected
      (isCompWithout_compWithout (show (⟨yH2, hyB⟩ : {w : ↑{t : V | t ≠ x ∧ t ≠ x'} // w ∈ (B : Set _)}) ≠
        ⟨z1, hYsubB hz1Y⟩ from fun h => hyz1 (congrArg Subtype.val h)))
    have reach_y : ∀ a : {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (Keep : Set _)}, H3.Reachable a yH3 := by
      intro a
      by_cases haz1 : a = z1H3
      · subst haz1
        have hwB_ne : (⟨wB.1, hB_sub_Keep wB.2⟩ : {v // v ∈ (Keep : Set _)}) ≠ z1H3 :=
          fun h => hwBz1.ne (se (show wB.1 = z1 from congrArg Subtype.val h))
        obtain ⟨p⟩ := hreach_yH3_avoid_z1 ⟨wB.1, hB_sub_Keep wB.2⟩ hwB_ne
        have hr1 : H3.Reachable z1H3 ⟨wB.1, hB_sub_Keep wB.2⟩ :=
          SimpleGraph.Adj.reachable (show H3.Adj z1H3 ⟨wB.1, hB_sub_Keep wB.2⟩ from hwBz1.symm)
        exact hr1.trans ⟨p.map (SimpleGraph.Embedding.induce {v | v ≠ z1H3}).toHom⟩
      · obtain ⟨p⟩ := hreach_yH3_avoid_z1 a haz1
        exact ⟨p.map (SimpleGraph.Embedding.induce {v | v ≠ z1H3}).toHom⟩
    exact mk_connected ⟨yH3⟩ fun a b => (reach_y a).trans (reach_y b).symm
  let G' : SimpleGraph {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (Keep : Set _)} :=
    { Adj := fun a b => H3.Adj a b ∨
        (a = z1H3 ∧ b.1 ∉ B ∧ G.Adj x' b.1.1) ∨
        (b = z1H3 ∧ a.1 ∉ B ∧ G.Adj x' a.1.1)
      symm := ⟨fun a b h => by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨fun a h => by
        rcases h with h | ⟨rfl, hnb, _⟩ | ⟨rfl, hnb, _⟩
        · exact H3.loopless.irrefl a h
        · exact hnb (hYsubB hz1Y)
        · exact hnb (hYsubB hz1Y)⟩ }
  have hH3_le_G' : H3 ≤ G' := fun _ _ h => Or.inl h
  have hG'2 : IsTwoConn G' := by
    refine isTwoConn_add_edges_to_endBlocks hH3_card3 hH3_conn hH3_le_G' hz1_notCut_H3 ?_
    intro E c hebE hz1_notE
    have hcz1 : c ≠ z1H3 := fun h => hz1_notCut_H3 (h ▸ hebE.1)
    have hE_disj_B : ∀ w ∈ E, w.1 ∉ B := by
      intro w hwE hwB
      have hwc : w ≠ c := fun h => hebE.2.1.2.1 (h ▸ hwE)
      have hr : (H3.induce {v | v ≠ c}).Reachable ⟨w, hwc⟩ ⟨z1H3, hcz1.symm⟩ := by
        by_cases hcB : c.1 ∈ B
        · obtain ⟨p⟩ := hB2.2 ⟨c.1, hcB⟩
            ⟨⟨w.1, hwB⟩, fun h => hwc (se (Subtype.mk.inj h))⟩
            ⟨⟨z1, hYsubB hz1Y⟩, fun h => hcz1.symm (se (Subtype.mk.inj h))⟩
          let f : {v : {t : ↑{s : V | s ≠ x ∧ s ≠ x'} // t ∈ (B : Set _)} // v ≠ ⟨c.1, hcB⟩} →
              {v : {t : ↑{s : V | s ≠ x ∧ s ≠ x'} // t ∈ (Keep : Set _)} // v ≠ c} :=
            fun v => ⟨⟨v.1.1, hB_sub_Keep v.1.2⟩, fun h => v.2 (se (show v.1.1 = c.1 from congrArg Subtype.val h))⟩
          exact ⟨(p.map ⟨f, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
        · obtain ⟨p⟩ := hB2.connected ⟨w.1, hwB⟩ ⟨z1, hYsubB hz1Y⟩
          let f : {t : ↑{s : V | s ≠ x ∧ s ≠ x'} // t ∈ (B : Set _)} →
              {v : {t : ↑{s : V | s ≠ x ∧ s ≠ x'} // t ∈ (Keep : Set _)} // v ≠ c} :=
            fun v => ⟨⟨v.1, hB_sub_Keep v.2⟩, fun h => hcB ((congrArg Subtype.val h) ▸ v.2)⟩
          exact ⟨(p.map ⟨f, fun h => h⟩).copy (se (se rfl)) (se (se rfl))⟩
      have hz1_in : z1H3 ∈ compWithout H3 c w := (mem_compWithout_iff hwc).mpr ⟨hcz1.symm, hr⟩
      rw [← compWithout_eq_of_mem hebE.2.1 hwE] at hz1_in
      exact hz1_notE hz1_in
    let EV : Finset V := E.map ⟨fun w => w.1.1, fun a b h => se (se h)⟩
    have hEV_ne : EV.Nonempty := ⟨(hebE.2.1.1.choose).1.1, mem_map.mpr ⟨_, hebE.2.1.1.choose_spec, rfl⟩⟩
    have hxEV : x ∉ EV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.1.2.1 hw
    have hx'EV : x' ∉ EV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.1.2.2 hw
    have hcEV : c.1.1 ∉ EV := fun h => by
      obtain ⟨w, hwE, hweq⟩ := mem_map.mp h
      exact hebE.2.1.2.1 ((se (se hweq) : w = c) ▸ hwE)
    have hclEV : ∀ a ∈ EV, ∀ b : V, b ≠ x → b ≠ x' → b ≠ c.1.1 → G.Adj a b → b ∈ EV := by
      intro a ha b hbx hbx' hbc hab
      obtain ⟨aE, haE, rfl⟩ := mem_map.mp ha
      let bH : ↑{t : V | t ≠ x ∧ t ≠ x'} := ⟨b, hbx, hbx'⟩
      have hbKeep : bH ∈ Keep := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hbSz1 => ?_⟩
        have ha_eq_z1 : aE.1 = z1 := by
          by_contra haz1'
          have haSz1 := outComp_closed hyz1 hbSz1 haz1' hab.symm
          exact (mem_sdiff.mp aE.2).2 haSz1
        exact hE_disj_B aE haE (ha_eq_z1 ▸ hYsubB hz1Y)
      have hbE := hebE.2.1.2.2.1 aE haE ⟨bH, hbKeep⟩ (fun h => hbc (congrArg Subtype.val (congrArg Subtype.val h))) hab
      exact mem_map.mpr ⟨⟨bH, hbKeep⟩, hbE, rfl⟩
    obtain ⟨w, hwEV, hx'w⟩ := exists_adj_of_closed_del_x ctx hk5 hxy_adj hxx'.ne.symm c.1.2.1 c.1.2.2.symm
      hEV_ne hxEV hx'EV hcEV hclEV
    obtain ⟨wE, hwE, rfl⟩ := mem_map.mp hwEV
    exact ⟨wE, hwE, Or.inr (Or.inl ⟨rfl, hE_disj_B wE hwE, hx'w⟩)⟩
  have hF_le : (((feasSet G x y k).erase x').erase z1.1).card ≤ (feasSet G' z1H3 yH3 (k - 2)).card := by
    refine card_le_card_of_injOn (fun w =>
      if h1 : w ≠ x ∧ w ≠ x' then
        if h2 : (⟨w, h1⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Keep then ⟨⟨w, h1⟩, h2⟩ else z1H3 else z1H3) ?_ ?_
    · intro w hw
      rcases mem_erase.mp hw with ⟨hwz1, hw1⟩
      rcases mem_erase.mp hw1 with ⟨hwx', hwF⟩
      rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
      have hwKeep : (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Keep := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hwSz => ?_⟩
        have := hall_nf w (mem_map.mpr ⟨⟨w, hwx, hwx'⟩, hwSz, rfl⟩); omega
      simp only [dif_pos (And.intro hwx hwx'), dif_pos hwKeep, mem_coe, mem_feasSet_iff]
      refine ⟨fun h => hwz1 (congrArg Subtype.val (congrArg Subtype.val h)),
        fun h => hwy (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
      have hnb_sub : H2.neighborFinset ⟨w, hwx, hwx'⟩ ⊆ Keep := by
        intro q hq
        refine mem_sdiff.mpr ⟨mem_univ _, fun hqSz => ?_⟩
        have hwSz := outComp_closed hyz1 hqSz (fun h => hwz1 (congrArg Subtype.val h))
          ((mem_neighborFinset H2 _ _).mp hq).symm
        exact (mem_sdiff.mp hwKeep).2 hwSz
      have hdegH3 : gDeg H2 ⟨w, hwx, hwx'⟩ = gDeg H3 ⟨⟨w, hwx, hwx'⟩, hwKeep⟩ := by
        rw [gDeg_induce_eq, inter_eq_left.mpr hnb_sub, card_neighborFinset_eq_degree, ← gDeg_eq]
      have hmono : gDeg H3 ⟨⟨w, hwx, hwx'⟩, hwKeep⟩ ≤ gDeg G' ⟨⟨w, hwx, hwx'⟩, hwKeep⟩ := by
        rw [gDeg_eq, gDeg_eq, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact card_le_card fun q hq =>
          (mem_neighborFinset G' _ _).mpr (hH3_le_G' ((mem_neighborFinset H3 _ _).mp hq))
      have hdrop := hH2_deg w hwx hwx'
      dsimp only [H2] at hdrop hdegH3; omega
    · intro w1 hw1 w2 hw2 heq
      rcases mem_erase.mp hw1 with ⟨_, h1'⟩
      rcases mem_erase.mp h1' with ⟨h1x', h1F⟩
      rcases mem_erase.mp hw2 with ⟨_, h2'⟩
      rcases mem_erase.mp h2' with ⟨h2x', h2F⟩
      have h1x : w1 ≠ x := (mem_feasSet_iff.mp h1F).1
      have h2x : w2 ≠ x := (mem_feasSet_iff.mp h2F).1
      have h1K : (⟨w1, h1x, h1x'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Keep :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => by
          have := hall_nf w1 (mem_map.mpr ⟨⟨w1, h1x, h1x'⟩, h, rfl⟩)
          have := (mem_feasSet_iff.mp h1F).2.2; omega⟩
      have h2K : (⟨w2, h2x, h2x'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Keep :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => by
          have := hall_nf w2 (mem_map.mpr ⟨⟨w2, h2x, h2x'⟩, h, rfl⟩)
          have := (mem_feasSet_iff.mp h2F).2.2; omega⟩
      simp only [dif_pos (And.intro h1x h1x'), dif_pos h1K, dif_pos (And.intro h2x h2x'), dif_pos h2K,
        Subtype.mk.injEq] at heq
      exact heq
  have hF_ge : (feasSet G x y k).card - 2 ≤ (feasSet G' z1H3 yH3 (k - 2)).card := by
    have hx'F : x' ∈ feasSet G x y k := h6x.2 x' hxx' hx'y
    by_cases hz1F : z1.1 ∈ (feasSet G x y k).erase x'
    · rw [card_erase_of_mem hz1F, card_erase_of_mem hx'F] at hF_le; omega
    · rw [erase_eq_of_notMem hz1F, card_erase_of_mem hx'F] at hF_le; omega
  obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (n - 4) G' (a := z1H3) (b := yH3)
    (fun h => hyz1.symm (congrArg Subtype.val h)) hG'2 hH3_card (by have := h6x.1; omega)
  cases Lp with
  | nil => exact absurd rfl hLp.ne_nil
  | cons p0 pt =>
    have hp0 : p0 = z1H3 := Option.some.inj hLp.2.1
    subst hp0
    cases pt with
    | nil => simp at hLplen; omega
    | cons v pt' =>
      have hch1 := List.isChain_cons_cons.mp hLp.2.2.2
      have hnd1 := List.nodup_cons.mp hLp.1
      have htail_H3 : (v :: pt').IsChain H3.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hst := List.isChain_iff_getElem.mp hch1.2 i hi
        rcases hst with h | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
        · exact h
        · exact absurd (h1 ▸ List.getElem_mem (by omega)) hnd1.1
        · exact absurd (h2 ▸ List.getElem_mem hi) hnd1.1
      have htail_last : (v :: pt').getLast? = some yH3 := by
        have := hLp.2.2.1; rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at this; exact this
      have hPtail_H3 : IsSimplePath H3 v yH3 (v :: pt') := ⟨hnd1.2, rfl, htail_last, htail_H3⟩
      have hPtail_H2 : IsSimplePath H2 v.1 yH2 ((v :: pt').map Subtype.val) :=
        hPtail_H3.map Subtype.val svi (fun _ _ h => h)
      let Ptail := ((v :: pt').map Subtype.val).map Subtype.val
      have hPtail : IsSimplePath G v.1.1 y Ptail :=
        hPtail_H2.map Subtype.val svi (fun _ _ h => h)
      obtain ⟨_, _, _, ⟨Q, hQ, hQlen, hQ_in⟩⟩ := hper_z z1 hz1Y
      have hPtail_disj_Q : ∀ w ∈ Ptail, w ∉ Q := by
        intro w hwP hwQ
        obtain ⟨wH, hwH_in, rfl⟩ := List.mem_map.mp hwP
        obtain ⟨wK, hwK_in, rfl⟩ := List.mem_map.mp hwH_in
        rcases hQ_in wK.1.1 hwQ with h1 | h2 | h3
        · exact wK.1.2.2 h1
        · exact hnd1.1 ((se (se h2) : wK = z1H3) ▸ hwK_in)
        · obtain ⟨u, huSz, hueq⟩ := mem_map.mp h3
          exact (mem_sdiff.mp wK.2).2 ((se hueq : u = wK.1) ▸ huSz)
      rcases hch1.1 with hadjH3 | ⟨_, _, hx'v⟩ | ⟨hbad, _, _⟩
      ·
        have hz1_notPtail : z1.1 ∉ Ptail := fun h => hPtail_disj_Q z1.1 h hQ.last_mem
        have hPfull : IsSimplePath G z1.1 y (z1.1 :: Ptail) := isSimplePath_cons hadjH3 hz1_notPtail hPtail
        have hmeet : ∀ w ∈ Q, w ∈ z1.1 :: Ptail → w = z1.1 := by
          intro w hwQ hwP
          rcases List.mem_cons.mp hwP with rfl | h1
          · rfl
          · exact absurd hwQ (hPtail_disj_Q w h1)
        obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hQ hPfull hmeet
        have hx_notR : x ∉ R := fun hxR => by
          rcases hRsub x hxR with hxQ | hxP
          · rcases hQ_in x hxQ with h1 | h2 | h3
            · exact hxx'.ne h1
            · exact z1.2.1 h2.symm
            · exact hxSz1 h3
          · rcases List.mem_cons.mp hxP with h1 | h2
            · exact z1.2.1 h1.symm
            · obtain ⟨wH, _, hw⟩ := List.mem_map.mp h2; exact wH.2.1 hw
        have hR2 := isSimplePath_cons hxx' hx_notR hR
        have := ctx.hno _ hR2
        simp only [Ptail, List.length_cons, List.length_map] at this hRlen hLplen; omega
      ·
        have hQP : IsSimplePath G z1.1 y (Q.reverse ++ Ptail) :=
          isSimplePath_join_edge hQ.reverse hPtail hx'v (fun w hw1 hw2 => hPtail_disj_Q w hw2 (List.mem_reverse.mp hw1))
        have hx_not : x ∉ Q.reverse ++ Ptail := fun hxMem => by
          rcases List.mem_append.mp hxMem with h1 | h2
          · rcases hQ_in x (List.mem_reverse.mp h1) with h3 | h4 | h5
            · exact hxx'.ne h3
            · exact z1.2.1 h4.symm
            · exact hxSz1 h5
          · obtain ⟨wH, _, hw⟩ := List.mem_map.mp h2; exact wH.2.1 hw
        have hR := isSimplePath_cons hxz1 hx_not hQP
        have := ctx.hno _ hR
        simp only [Ptail, List.length_cons, List.length_append, List.length_reverse, List.length_map] at this hLplen
        omega
      · exact absurd hbad.symm (fun h => hnd1.1 (h ▸ List.mem_cons_self ..))
private lemma claim11_Si_feas_bound [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V}
    {x y u0 x' : V} (ctx : LiNingContext k n G x y) (hk5 : 5 ≤ k) (hxy_adj : G.Adj x y)
    (hu0x : u0 ≠ x) (hu0y : u0 ≠ y) (hu0_nf : gDeg G u0 < k)
    (hxx' : G.Adj x x') (hu0x' : G.Adj u0 x') (hx'y : x' ≠ y) :
    let H2 := G.induce {v : V | v ≠ x ∧ v ≠ x'}
    let yH2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨y, ctx.hxy.symm, hx'y.symm⟩
    ∀ z ∈ cutVertsOfBlock H2 yH2, 3 ≤ (outComp H2 yH2 z).card →
      let SzV : Finset V := (outComp H2 yH2 z).map vEmb
      2 * (feasSet G x y k ∩ SzV).card ≤ SzV.card - 3 := by
  classical
  intro H2 yH2 z hzY hcard3 SzV
  obtain ⟨hH2_conn, _, _⟩ := del_xx'_props ctx hk5 hxy_adj hxx'
  obtain ⟨_, hy_notCut⟩ := claim8_del_xx'_sep ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  change ¬ IsCutVertex H2 yH2 at hy_notCut
  have hY2 : 2 ≤ (cutVertsOfBlock H2 yH2).card :=
    claim9_B_not_endBlock ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  obtain ⟨hk7, hper_z⟩ := two_cutVerts_facts ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  let B := blockOf H2 yH2
  let Y := cutVertsOfBlock H2 yH2
  have hYsubB : Y ⊆ B := cutVertsOfBlock_subset_blockOf
  have hzCut : IsCutVertex H2 z := (mem_filter.mp hzY).2.1
  have hyz : yH2 ≠ z := fun h => hy_notCut (h ▸ hzCut)
  have hSzV_card3 : 3 ≤ SzV.card := by rw [card_map]; exact hcard3
  have hSzV_ne : SzV.Nonempty := card_pos.mp (by omega)
  have hxSz : x ∉ SzV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.1 hw
  have hx'Sz : x' ∉ SzV := fun h => by obtain ⟨w, _, hw⟩ := mem_map.mp h; exact w.2.2 hw
  have hzSz : z.1 ∉ SzV := fun h => by
    obtain ⟨w, hw, hweq⟩ := mem_map.mp h; exact (mem_filter.mp hw).2.1 (se hweq)
  have hySz : y ∉ SzV := fun h => by
    obtain ⟨w, hw, hweq⟩ := mem_map.mp h
    exact (mem_filter.mp hw).2.2 (by rw [(se hweq : w = yH2)]; exact self_mem_compWithout hyz)
  have hclSz : ∀ a ∈ SzV, ∀ b : V, b ≠ x → b ≠ x' → b ≠ z.1 → G.Adj a b → b ∈ SzV := by
    intro a ha b hbx hbx' hbz hab
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    exact mem_map.mpr ⟨⟨b, hbx, hbx'⟩, outComp_closed hyz ha' (fun h => hbz (congrArg Subtype.val h)) hab, rfl⟩
  by_contra hbig
  let Uz : Finset V := insert x' (insert z.1 SzV)
  let x'U : {w : V // w ∈ (Uz : Set V)} := ⟨x', miS ..⟩
  let zU : {w : V // w ∈ (Uz : Set V)} := ⟨z.1, miM (miS ..)⟩
  let Gz := addEdge (G.induce (Uz : Set V)) x'U zU
  have hGz2 : IsTwoConn Gz := isTwoConn_twoCut_side_del_x ctx hk5 hxy_adj hxx'.ne.symm z.2.1 z.2.2.symm
    hSzV_ne hxSz hx'Sz hzSz hclSz
  have hUzcard : Fintype.card {w : V // w ∈ (Uz : Set V)} = SzV.card + 2 := by
    rw [card_coe_finset, card_insert_of_notMem (by simp [z.2.2.symm, hx'Sz]),
      card_insert_of_notMem hzSz]
  let NF : Finset V := SzV \ feasSet G x y k
  have hNF_card : (feasSet G x y k ∩ SzV).card + NF.card = SzV.card := by
    have h := card_sdiff_add_card_inter SzV (feasSet G x y k)
    rw [Finset.inter_comm] at h; dsimp only [NF]; omega
  obtain ⟨T, hTsub, hTcard⟩ : ∃ T : Finset V, T ⊆ NF ∧ T.card = min 3 NF.card :=
    Finset.exists_subset_card_eq (Nat.min_le_right 3 NF.card)
  have hTU_sub : T ⊆ SzV := hTsub.trans sdiff_subset
  let TU : Finset {w : V // w ∈ (Uz : Set V)} := univ.filter fun w => w.1 ∈ T
  have hTUcard : TU.card = T.card := by
    refine card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; exact (mem_filter.mp hw).2
    · intro w1 _ w2 _ h; exact se h
    · intro w hw
      exact ⟨⟨w, miM (miM (hTU_sub hw))⟩,
        mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
  have hT_bound : TU.card + 3 ≤ Fintype.card {w : V // w ∈ (Uz : Set V)} := by
    rw [hTUcard, hUzcard, hTcard]
    by_cases h3nf : 3 ≤ NF.card
    · have : min 3 NF.card = 3 := min_eq_left h3nf; omega
    · have : min 3 NF.card = NF.card := min_eq_right (by omega); omega
  have hT_clique : ∀ u ∈ TU, ∀ a b : {w : V // w ∈ (Uz : Set V)},
      Gz.Adj u a → Gz.Adj u b → a ≠ b → Gz.Adj a b := by
    intro u hu a b hua hub hab
    have huT : u.1 ∈ T := (mem_filter.mp hu).2
    have huS : u.1 ∈ SzV := hTU_sub huT
    have hux : u.1 ≠ x := fun h => hxSz (h ▸ huS)
    have hux' : u.1 ≠ x' := fun h => hx'Sz (h ▸ huS)
    have huz : u.1 ≠ z.1 := fun h => hzSz (h ▸ huS)
    have huy : u.1 ≠ y := fun h => hySz (h ▸ huS)
    have hu_nf : gDeg G u.1 < k := by
      by_contra hge
      exact (mem_sdiff.mp (hTsub huT)).2 (mem_feasSet_iff.mpr ⟨hux, huy, by omega⟩)
    have huaG : G.Adj u.1 a.1 := by
      rcases hua with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · exact h
      · exact absurd (congrArg Subtype.val h1) hux'
      · exact absurd (congrArg Subtype.val h1) huz
    have hubG : G.Adj u.1 b.1 := by
      rcases hub with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · exact h
      · exact absurd (congrArg Subtype.val h1) hux'
      · exact absurd (congrArg Subtype.val h1) huz
    exact Or.inl (claim3_nonfeas_clique ctx hk5 hxy_adj hux huy hu_nf a.1 b.1 huaG hubG
      (fun h => hab (se h)))
  let Gz' := Gz.induce ((univ \ TU : Finset {w : V // w ∈ (Uz : Set V)}) : Set _)
  have hGz'2 : IsTwoConn Gz' := isTwoConn_del_finset_clique TU hGz2 hT_bound hT_clique
  have hx'U_in : x'U ∈ (univ \ TU : Finset _) :=
    mem_sdiff.mpr ⟨mem_univ _, fun h => hx'Sz (hTU_sub (mem_filter.mp h).2)⟩
  have hzU_in : zU ∈ (univ \ TU : Finset _) :=
    mem_sdiff.mpr ⟨mem_univ _, fun h => hzSz (hTU_sub (mem_filter.mp h).2)⟩
  let x'' : {w : {v : V // v ∈ (Uz : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} := ⟨x'U, hx'U_in⟩
  let z'' : {w : {v : V // v ∈ (Uz : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} := ⟨zU, hzU_in⟩
  have hcard' : Fintype.card {w : {v : V // v ∈ (Uz : Set V)} // w ∈ ((univ \ TU : Finset _) : Set _)} =
      SzV.card + 2 - T.card := by
    rw [card_coe_finset, card_sdiff_of_subset (subset_univ _), card_univ, hUzcard, hTUcard]
  have hF_le : (feasSet G x y k ∩ SzV).card ≤ (feasSet Gz' x'' z'' (k - 4)).card := by
    refine card_le_card_of_injOn (fun w =>
      if h1 : w ∈ Uz then
        if h2 : (⟨w, h1⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) then
          ⟨⟨w, h1⟩, h2⟩ else x'' else x'') ?_ ?_
    · intro w hw
      rcases mem_inter.mp hw with ⟨hwF, hwS⟩
      have hdw := (mem_feasSet_iff.mp hwF).2.2
      have hwx' : w ≠ x' := fun h => hx'Sz (h ▸ hwS)
      have hwz : w ≠ z.1 := fun h => hzSz (h ▸ hwS)
      have hwU : w ∈ Uz := miM (miM hwS)
      have hw_notT : w ∉ T := fun h => (mem_sdiff.mp (hTsub h)).2 hwF
      have hw_in : (⟨w, hwU⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => hw_notT (mem_filter.mp h).2⟩
      simp only [dif_pos hwU, dif_pos hw_in, mem_coe, mem_feasSet_iff]
      refine ⟨fun h => hwx' (congrArg Subtype.val (congrArg Subtype.val h)),
        fun h => hwz (congrArg Subtype.val (congrArg Subtype.val h)), ?_⟩
      rw [gDeg_induce_eq]
      have hnb_sub : (G.neighborFinset w).erase x ⊆ Uz := by
        intro q hq
        rcases mem_erase.mp hq with ⟨hqx, hqN⟩
        have hwq : G.Adj w q := (mem_neighborFinset G w q).mp hqN
        by_cases hqx' : q = x'
        · rw [hqx']; exact mem_insert_self ..
        · by_cases hqz : q = z.1
          · rw [hqz]; exact mem_insert_of_mem (mem_insert_self ..)
          · exact miM (miM (hclSz w hwS q hqx hqx' hqz hwq))
      have hge_Gz : gDeg G w - 1 ≤ (Gz.neighborFinset ⟨w, hwU⟩).card := by
        have h1 : gDeg (G.induce (Uz : Set V)) ⟨w, hwU⟩ ≤ gDeg Gz ⟨w, hwU⟩ := by
          rw [gDeg_eq, gDeg_eq]; exact addEdge_degree_ge (⟨w, hwU⟩ : {v : V // v ∈ (Uz : Set V)})
        rw [gDeg_induce_eq, gDeg_eq, ← card_neighborFinset_eq_degree] at h1
        dsimp only at h1
        have hle1 := card_le_card (Finset.subset_inter (erase_subset ..) hnb_sub)
        have hle2 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase x).card := by
          by_cases hxw : x ∈ G.neighborFinset w
          · rw [card_erase_of_mem hxw]
          · rw [erase_eq_of_notMem hxw]; omega
        rw [card_neighborFinset_eq_degree, ← gDeg_eq] at hle2
        omega
      have hdiff := card_sdiff_add_card_inter (Gz.neighborFinset ⟨w, hwU⟩) (univ \ TU)
      have hout_sub : Gz.neighborFinset ⟨w, hwU⟩ \ (univ \ TU) ⊆ TU := by
        intro q hq; rcases mem_sdiff.mp hq with ⟨_, hnot⟩
        by_contra hqT; exact hnot (mem_sdiff.mpr ⟨mem_univ _, hqT⟩)
      have hle_TU : (Gz.neighborFinset ⟨w, hwU⟩ \ (univ \ TU)).card ≤ TU.card :=
        card_le_card hout_sub
      dsimp only; omega
    · intro w1 hw1 w2 hw2 heq
      rcases mem_inter.mp hw1 with ⟨h1F, h1S⟩
      rcases mem_inter.mp hw2 with ⟨h2F, h2S⟩
      have h1U : w1 ∈ Uz := miM (miM h1S)
      have h2U : w2 ∈ Uz := miM (miM h2S)
      have h1in : (⟨w1, h1U⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hTsub (mem_filter.mp h).2)).2 h1F⟩
      have h2in : (⟨w2, h2U⟩ : {v : V // v ∈ (Uz : Set V)}) ∈ (univ \ TU : Finset _) :=
        mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hTsub (mem_filter.mp h).2)).2 h2F⟩
      simp only [dif_pos h1U, dif_pos h1in, dif_pos h2U, dif_pos h2in, Subtype.mk.injEq] at heq
      exact heq
  have hdeg' : (SzV.card + 2 - T.card) - 1 ≤ 2 * (feasSet Gz' x'' z'' (k - 4)).card := by
    rw [hTcard]
    by_cases h3nf : 3 ≤ NF.card
    · have : min 3 NF.card = 3 := min_eq_left h3nf; omega
    · have : min 3 NF.card = NF.card := min_eq_right (by omega); omega
  obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 4) (by omega) (SzV.card + 2 - T.card) Gz' (a := x'') (b := z'')
    (fun h => z.2.2.symm (congrArg Subtype.val (congrArg Subtype.val h))) hGz'2 hcard' hdeg'
  have hLp_Gz : IsSimplePath Gz x'U zU (Lp.map Subtype.val) :=
    hLp.map Subtype.val svi (fun _ _ h => h)
  have hLp_ind : IsSimplePath (G.induce (Uz : Set V)) x'U zU (Lp.map Subtype.val) :=
    isSimplePath_addEdge_endpoints hLp_Gz (by rw [List.length_map]; omega)
  let P := (Lp.map Subtype.val).map Subtype.val
  have hP : IsSimplePath G x' z.1 P := hLp_ind.map Subtype.val svi (fun _ _ h => h)
  have hP_in : ∀ w ∈ P, w = x' ∨ w = z.1 ∨ w ∈ SzV := fun w hw => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    rcases mem_insert.mp u.2 with h1 | h2
    · exact Or.inl h1
    · rcases mem_insert.mp h2 with h3 | h4
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
  have hz2_ex : ∃ z2 ∈ Y, z2 ≠ z := by
    have hpos : 0 < (Y.erase z).card := by rw [card_erase_of_mem hzY]; omega
    obtain ⟨z2, hz2⟩ := card_pos.mp hpos
    exact ⟨z2, (mem_erase.mp hz2).2, (mem_erase.mp hz2).1⟩
  obtain ⟨z2, hz2Y, hz2ne⟩ := hz2_ex
  obtain ⟨_, hyz_adj, _, _⟩ := hper_z z hzY
  obtain ⟨_, _, ⟨Q, hQ, hQlen, hQ_in⟩, _⟩ := hper_z z2 hz2Y
  have hdisjOut := outComp_disjoint hH2_conn hy_notCut hzY hz2Y hz2ne.symm
  have hmeet : ∀ w ∈ Q, w ∈ P → w = x' := by
    intro w hwQ hwP
    rcases hQ_in w hwQ with hwx1 | hwx2 | hwz2 | hw2
    · rw [hwx1] at hwP
      rcases hP_in x hwP with h1 | h2 | h3
      · exact absurd h1 hxx'.ne
      · exact absurd h2 z.2.1.symm
      · exact absurd h3 hxSz
    · exact hwx2
    · rw [hwz2] at hwP
      rcases hP_in z2.1 hwP with h1 | h2 | h3
      · exact absurd h1 z2.2.2
      · exact absurd (se h2) hz2ne
      · obtain ⟨u, hu1, hueq⟩ := mem_map.mp h3
        exact absurd (mem_biUnion.mpr ⟨z, hzY, (se hueq : u = z2) ▸ hu1⟩) (mem_sdiff.mp (hYsubB hz2Y)).2
    · rcases hP_in w hwP with h1 | h2 | hw1
      · obtain ⟨u, _, hu⟩ := mem_map.mp (h1 ▸ hw2); exact absurd hu u.2.2
      · obtain ⟨u, hu2, hueq⟩ := mem_map.mp (h2 ▸ hw2)
        exact absurd (mem_biUnion.mpr ⟨z2, hz2Y, (se hueq : u = z) ▸ hu2⟩) (mem_sdiff.mp (hYsubB hzY)).2
      · obtain ⟨u1, hu1, rfl⟩ := mem_map.mp hw1
        obtain ⟨u2, hu2, hueq⟩ := mem_map.mp hw2
        exact absurd ((se hueq : u2 = u1) ▸ hu2) (Finset.disjoint_left.mp hdisjOut hu1)
  obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hQ hP hmeet
  have hy_notR : y ∉ R := fun hyR => by
    rcases hRsub y hyR with hyQ | hyP
    · rcases hQ_in y hyQ with h1 | h2 | h3 | h4
      · exact ctx.hxy h1.symm
      · exact hx'y h2.symm
      · exact hy_notCut ((se h3.symm : z2 = yH2) ▸ (mem_filter.mp hz2Y).2.1)
      · obtain ⟨u, hu2, hueq⟩ := mem_map.mp h4
        have hyz2 : yH2 ≠ z2 := fun h => hy_notCut (h ▸ (mem_filter.mp hz2Y).2.1)
        exact (mem_filter.mp hu2).2.2 (by rw [(se hueq : u = yH2)]; exact self_mem_compWithout hyz2)
    · rcases hP_in y hyP with h1 | h2 | h3
      · exact hx'y h1.symm
      · exact hyz (se h2)
      · exact hySz h3
  have hR2 : IsSimplePath G x y (R ++ [y]) := by
    simpa using (isSimplePath_cons hyz_adj (by simpa using hy_notR) hR.reverse).reverse
  have := ctx.hno _ hR2
  simp only [P, List.length_append, List.length_singleton, List.length_map] at this hRlen; omega
private lemma final_contradiction [Fintype V] [DecidableEq V] {k n : ℕ} {G : SimpleGraph V} {x y : V}
    (ctx : LiNingContext k n G x y) : False := by
  classical
  have hk5 : 5 ≤ k := claim2_five_le_k ctx
  have hxy_adj : G.Adj x y := claim0_adj_xy ctx (by omega)
  have hn6 : 6 ≤ n := six_le_n ctx hk5
  have h6x := claim6_feas_exact ctx hk5 hxy_adj
  have h6y := claim6_feas_exact ctx.symm hk5 hxy_adj.symm
  have hu0_ex : ∃ u0 : V, u0 ≠ x ∧ u0 ≠ y ∧ gDeg G u0 < k := by
    have hpos : 0 < ((univ \ ({x, y} : Finset V)) \ feasSet G x y k).card := by
      have hsub : feasSet G x y k ⊆ univ \ ({x, y} : Finset V) := fun w hw =>
        mem_sdiff.mpr ⟨mem_univ _, by
          have := mem_feasSet_iff.mp hw; simp [this.1, this.2.1]⟩
      rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ _),
        card_univ, ctx.hcard, card_pair ctx.hxy]
      have := h6x.1; omega
    obtain ⟨u0, hu0⟩ := card_pos.mp hpos
    rcases mem_sdiff.mp hu0 with ⟨hu0_notxy, hu0_notF⟩
    have hnotxy := (mem_sdiff.mp hu0_notxy).2
    simp only [mem_insert, mem_singleton, not_or] at hnotxy
    refine ⟨u0, hnotxy.1, hnotxy.2, ?_⟩
    by_contra hge
    exact hu0_notF (mem_feasSet_iff.mpr ⟨hnotxy.1, hnotxy.2, by omega⟩)
  obtain ⟨u0, hu0x, hu0y, hu0_nf⟩ := hu0_ex
  have hcomm := claim7_common_nb ctx hk5 hxy_adj hu0x hu0y hu0_nf
  obtain ⟨x', hx'I⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ G.neighborFinset u0).card)
  rcases mem_inter.mp hx'I with ⟨hx'Nx, hx'Nu⟩
  have hxx' : G.Adj x x' := (mem_neighborFinset G x x').mp hx'Nx
  have hu0x' : G.Adj u0 x' := (mem_neighborFinset G u0 x').mp hx'Nu
  have hx'y : x' ≠ y := fun h => by
    have hyu0 : G.Adj y u0 := (h ▸ hu0x').symm
    have := (mem_feasSet_iff.mp (h6y.2 u0 hyu0 hu0x)).2.2; omega
  let H2 := G.induce {v : V | v ≠ x ∧ v ≠ x'}
  let yH2 : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨y, ctx.hxy.symm, hx'y.symm⟩
  obtain ⟨hH2_conn, hH2_card, hH2_deg⟩ := del_xx'_props ctx hk5 hxy_adj hxx'
  obtain ⟨_, hy_notCut⟩ := claim8_del_xx'_sep ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  have hY2 : 2 ≤ (cutVertsOfBlock H2 yH2).card :=
    claim9_B_not_endBlock ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  obtain ⟨hk7, hper_z⟩ := two_cutVerts_facts ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  have h10 := claim10_Si_ne_two ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  have h11 := claim11_Si_feas_bound ctx hk5 hxy_adj hu0x hu0y hu0_nf hxx' hu0x' hx'y
  let B := blockOf H2 yH2
  let Y := cutVertsOfBlock H2 yH2
  change ¬ IsCutVertex H2 yH2 at hy_notCut
  have hY2' : 2 ≤ Y.card := hY2
  have hyB : yH2 ∈ B := mem_blockOf_self hy_notCut
  have hYsubB : Y ⊆ B := cutVertsOfBlock_subset_blockOf
  have hy_notY : yH2 ∉ Y := fun h => hy_notCut (mem_filter.mp h).2.1
  have hB3 : 3 ≤ B.card := by
    have hle := card_le_card (Finset.insert_subset hyB hYsubB)
    rw [card_insert_of_notMem hy_notY] at hle; omega
  have hB2 : IsTwoConn (H2.induce (B : Set ↑{v : V | v ≠ x ∧ v ≠ x'})) :=
    blockOf_isTwoConn hH2_conn hy_notCut hB3
  let S_adj : Finset {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (B : Set ↑{w : V | w ≠ x ∧ w ≠ x'})} :=
    univ.filter fun v => v.1 = yH2 ∨ v.1 ∈ Y
  have hS_adj2 : 2 ≤ S_adj.card := by
    obtain ⟨z0, hz0Y⟩ := card_pos.mp (by omega : 0 < Y.card)
    have hyz0 : yH2 ≠ z0 := fun h => hy_notY (h ▸ hz0Y)
    have hsub : ({⟨yH2, hyB⟩, ⟨z0, hYsubB hz0Y⟩} : Finset _) ⊆ S_adj := by
      intro q hq; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hq with hq1 | h'
      · rw [hq1]; exact Or.inl rfl
      · rw [mem_singleton.mp h']; exact Or.inr hz0Y
    have := card_le_card hsub
    rw [card_pair (fun h => hyz0 (congrArg Subtype.val h))] at this; exact this
  let G' := addApex (H2.induce (B : Set ↑{w : V | w ≠ x ∧ w ≠ x'})) S_adj
  have h2' : IsTwoConn G' := isTwoConn_addApex hB2 hS_adj2
  let x'' : Option {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (B : Set ↑{w : V | w ≠ x ∧ w ≠ x'})} := none
  let y'' : Option {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (B : Set ↑{w : V | w ≠ x ∧ w ≠ x'})} := some ⟨yH2, hyB⟩
  have hcard' : Fintype.card (Option {v : ↑{w : V | w ≠ x ∧ w ≠ x'} // v ∈ (B : Set ↑{w : V | w ≠ x ∧ w ≠ x'})}) =
      B.card + 1 := by rw [Fintype.card_option, card_coe_finset]
  let Ybig : Finset ↑{w : V | w ≠ x ∧ w ≠ x'} := Y.filter fun z => 3 ≤ (outComp H2 yH2 z).card
  let Bval : Finset V := B.map vEmb
  let YbigV : Finset V := Ybig.map vEmb
  let Fkept : Finset V := (feasSet G x y k ∩ Bval) \ YbigV
  have hFkept_le : Fkept.card ≤ (feasSet G' x'' y'' (k - 2)).card := by
    refine card_le_card_of_injOn (fun w =>
      if h1 : w ≠ x ∧ w ≠ x' then
        if h2 : (⟨w, h1⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B then some ⟨⟨w, h1⟩, h2⟩ else x'' else x'') ?_ ?_
    · intro w hw
      rcases mem_sdiff.mp hw with ⟨hwFB, hw_notYbig⟩
      rcases mem_inter.mp hwFB with ⟨hwF, hwBval⟩
      rcases mem_feasSet_iff.mp hwF with ⟨hwx, hwy, hdw⟩
      obtain ⟨wH, hwHB, hwHeq⟩ := mem_map.mp hwBval
      have hwx' : w ≠ x' := hwHeq ▸ wH.2.2
      have hwH_eq : wH = ⟨w, hwx, hwx'⟩ := se hwHeq
      have hwB : (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B := hwH_eq ▸ hwHB
      simp only [dif_pos (And.intro hwx hwx'), dif_pos hwB, mem_coe, mem_feasSet_iff]
      refine ⟨Option.some_ne_none _, fun h => hwy (congrArg Subtype.val (congrArg Subtype.val (Option.some.inj h))), ?_⟩
      have hdrop := hH2_deg w hwx hwx'
      have hHB_deg : gDeg H2 ⟨w, hwx, hwx'⟩ - (if (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Y then 1 else 0) ≤
          gDeg (H2.induce (B : Set ↑{v : V | v ≠ x ∧ v ≠ x'})) ⟨⟨w, hwx, hwx'⟩, hwB⟩ := by
        rw [gDeg_induce_eq, gDeg_eq, ← card_neighborFinset_eq_degree]
        dsimp only
        have hdiff := card_sdiff_add_card_inter (H2.neighborFinset ⟨w, hwx, hwx'⟩) B
        by_cases hwY : (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Y
        · rw [if_pos hwY]
          have hne2 : (outComp H2 yH2 ⟨w, hwx, hwx'⟩).card ≠ 2 := h10 ⟨w, hwx, hwx'⟩ hwY
          have hout_card1 : (outComp H2 yH2 ⟨w, hwx, hwx'⟩).card ≤ 1 := by
            by_contra hge2
            have hge3 : 3 ≤ (outComp H2 yH2 ⟨w, hwx, hwx'⟩).card := by omega
            exact hw_notYbig (mem_map.mpr ⟨⟨w, hwx, hwx'⟩, mem_filter.mpr ⟨hwY, hge3⟩, rfl⟩)
          have hout_sub : H2.neighborFinset ⟨w, hwx, hwx'⟩ \ B ⊆ outComp H2 yH2 ⟨w, hwx, hwx'⟩ := by
            intro q hq
            rcases mem_sdiff.mp hq with ⟨hqN, hq_notB⟩
            have hqU : q ∈ Y.biUnion (outComp H2 yH2) := by
              by_contra h'; exact hq_notB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
            obtain ⟨z, hzY, hqz⟩ := mem_biUnion.mp hqU
            have hw_eq_z := adj_outComp_blockOf hy_notCut hzY hqz hwB
              ((mem_neighborFinset H2 _ _).mp hqN).symm
            exact hw_eq_z ▸ hqz
          have hle := card_le_card hout_sub; omega
        · rw [if_neg hwY, Nat.sub_zero]
          have hsub : H2.neighborFinset ⟨w, hwx, hwx'⟩ ⊆ B := by
            intro q hq
            by_contra hq_notB
            have hqU : q ∈ Y.biUnion (outComp H2 yH2) := by
              by_contra h'; exact hq_notB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
            obtain ⟨z, hzY, hqz⟩ := mem_biUnion.mp hqU
            have hw_eq_z := adj_outComp_blockOf hy_notCut hzY hqz hwB
              ((mem_neighborFinset H2 _ _).mp hq).symm
            exact hwY (hw_eq_z ▸ hzY)
          rw [inter_eq_left.mpr hsub]
      have hG'_deg : gDeg G' (some ⟨⟨w, hwx, hwx'⟩, hwB⟩) =
          gDeg (H2.induce (B : Set ↑{v : V | v ≠ x ∧ v ≠ x'})) ⟨⟨w, hwx, hwx'⟩, hwB⟩ +
            (if (⟨⟨w, hwx, hwx'⟩, hwB⟩ : {v : ↑{t : V | t ≠ x ∧ t ≠ x'} // v ∈ (B : Set _)}) ∈ S_adj then 1 else 0) :=
        gDeg_addApex_some (H2.induce (B : Set ↑{v : V | v ≠ x ∧ v ≠ x'})) S_adj ⟨⟨w, hwx, hwx'⟩, hwB⟩
      have hS_iff : (⟨⟨w, hwx, hwx'⟩, hwB⟩ : {v : ↑{t : V | t ≠ x ∧ t ≠ x'} // v ∈ (B : Set _)}) ∈ S_adj ↔
          (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Y := by
        simp only [S_adj, mem_filter, mem_univ, true_and]
        have hne : (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ≠ yH2 := fun h => hwy (congrArg Subtype.val h)
        simp [hne]
      rw [hG'_deg]
      by_cases hwY : (⟨w, hwx, hwx'⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ Y
      · rw [if_pos hwY] at hHB_deg; rw [if_pos (hS_iff.mpr hwY)]
        dsimp only [H2] at hdrop hHB_deg ⊢; omega
      · rw [if_neg hwY, Nat.sub_zero] at hHB_deg; rw [if_neg (fun h => hwY (hS_iff.mp h)), add_zero]
        dsimp only [H2] at hdrop hHB_deg ⊢; omega
    · intro w1 hw1 w2 hw2 heq
      obtain ⟨w1H, hw1HB, hw1eq⟩ := mem_map.mp (mem_inter.mp (mem_sdiff.mp hw1).1).2
      obtain ⟨w2H, hw2HB, hw2eq⟩ := mem_map.mp (mem_inter.mp (mem_sdiff.mp hw2).1).2
      have h1 : w1 ≠ x ∧ w1 ≠ x' := ⟨hw1eq ▸ w1H.2.1, hw1eq ▸ w1H.2.2⟩
      have h2 : w2 ≠ x ∧ w2 ≠ x' := ⟨hw2eq ▸ w2H.2.1, hw2eq ▸ w2H.2.2⟩
      have h1B : (⟨w1, h1⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B := (se hw1eq : w1H = ⟨w1, h1⟩) ▸ hw1HB
      have h2B : (⟨w2, h2⟩ : ↑{v : V | v ≠ x ∧ v ≠ x'}) ∈ B := (se hw2eq : w2H = ⟨w2, h2⟩) ▸ hw2HB
      simp only [dif_pos h1, dif_pos h1B, dif_pos h2, dif_pos h2B, Option.some.injEq, Subtype.mk.injEq] at heq
      exact heq
  have hFkept_count : B.card ≤ 2 * Fkept.card := by
    have hpart := card_blockOf_add_sum_outComp hH2_conn hy_notCut
    change B.card + ∑ z ∈ Y, (outComp H2 yH2 z).card = Fintype.card {v : V // v ≠ x ∧ v ≠ x'} at hpart
    rw [hH2_card] at hpart
    have hdisj_Y : Set.PairwiseDisjoint (Y : Set ↑{w : V | w ≠ x ∧ w ≠ x'})
        (fun z => feasSet G x y k ∩ (outComp H2 yH2 z).map vEmb) := by
      intro z1 hz1 z2 hz2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨a1, ha1, rfl⟩ := mem_map.mp (mem_inter.mp hw1).2
      obtain ⟨a2, ha2, haEq⟩ := mem_map.mp (mem_inter.mp hw2).2
      exact Finset.disjoint_left.mp (outComp_disjoint hH2_conn hy_notCut hz1 hz2 hne) ha1 ((se haEq : a2 = a1) ▸ ha2)
    have hdisj_B : Disjoint (feasSet G x y k ∩ Bval)
        (Y.biUnion fun z => feasSet G x y k ∩ (outComp H2 yH2 z).map vEmb) := by
      rw [Finset.disjoint_left]
      intro w hwB hwU
      obtain ⟨z, hzY, hwz⟩ := mem_biUnion.mp hwU
      obtain ⟨a1, ha1, rfl⟩ := mem_map.mp (mem_inter.mp hwB).2
      obtain ⟨a2, ha2, haEq⟩ := mem_map.mp (mem_inter.mp hwz).2
      exact (mem_sdiff.mp ha1).2 (mem_biUnion.mpr ⟨z, hzY, (se haEq : a2 = a1) ▸ ha2⟩)
    have hF_sub : feasSet G x y k ⊆ insert x' ((feasSet G x y k ∩ Bval) ∪
        (Y.biUnion fun z => feasSet G x y k ∩ (outComp H2 yH2 z).map vEmb)) := by
      intro w hw
      have hwx : w ≠ x := (mem_feasSet_iff.mp hw).1
      by_cases hwx' : w = x'
      · rw [hwx']; exact mem_insert_self ..
      · refine miM ?_
        let wH : ↑{v : V | v ≠ x ∧ v ≠ x'} := ⟨w, hwx, hwx'⟩
        by_cases hwB : wH ∈ B
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, mem_map.mpr ⟨wH, hwB, rfl⟩⟩)
        · have hwU : wH ∈ Y.biUnion (outComp H2 yH2) := by
            by_contra h'; exact hwB (mem_sdiff.mpr ⟨mem_univ _, h'⟩)
          obtain ⟨z, hzY, hwz⟩ := mem_biUnion.mp hwU
          exact mem_union_right _ (mem_biUnion.mpr
            ⟨z, hzY, mem_inter.mpr ⟨hw, mem_map.mpr ⟨wH, hwz, rfl⟩⟩⟩)
    have hF_le_sum : (feasSet G x y k).card ≤ 1 + (feasSet G x y k ∩ Bval).card +
        ∑ z ∈ Y, (feasSet G x y k ∩ (outComp H2 yH2 z).map vEmb).card := by
      calc (feasSet G x y k).card
          ≤ (insert x' ((feasSet G x y k ∩ Bval) ∪ _)).card := card_le_card hF_sub
        _ ≤ ((feasSet G x y k ∩ Bval) ∪ _).card + 1 := card_insert_le ..
        _ = (feasSet G x y k ∩ Bval).card + (∑ z ∈ Y, _) + 1 := by
            rw [card_union_of_disjoint hdisj_B, card_biUnion hdisj_Y]
        _ = _ := by omega
    have hkept_ge : (feasSet G x y k ∩ Bval).card ≤ Fkept.card + Ybig.card := by
      have h1 := card_sdiff_add_card_inter (feasSet G x y k ∩ Bval) YbigV
      have h2 : ((feasSet G x y k ∩ Bval) ∩ YbigV).card ≤ YbigV.card := card_le_card inter_subset_right
      have h3 : YbigV.card = Ybig.card := card_map _
      change Fkept.card + _ = _ at h1; omega
    have hterm : ∀ z ∈ Y,
        2 * (feasSet G x y k ∩ (outComp H2 yH2 z).map vEmb).card +
          (if z ∈ Ybig then 2 else 0) + 1 ≤ (outComp H2 yH2 z).card := by
      intro z hzY
      have hcm : ((outComp H2 yH2 z).map vEmb).card = (outComp H2 yH2 z).card :=
        card_map _
      have hpos : 1 ≤ (outComp H2 yH2 z).card := card_pos.mpr
        (outComp_nonempty hy_notCut (mem_filter.mp hzY).2.1)
      have hne2 : (outComp H2 yH2 z).card ≠ 2 := h10 z hzY
      by_cases hbig : 3 ≤ (outComp H2 yH2 z).card
      · have hzbig : z ∈ Ybig := mem_filter.mpr ⟨hzY, hbig⟩
        rw [if_pos hzbig]
        have hbd : 2 * (feasSet G x y k ∩ (outComp H2 yH2 z).map vEmb).card ≤
            ((outComp H2 yH2 z).map vEmb).card - 3 := h11 z hzY hbig
        omega
      · have hznbig : z ∉ Ybig := fun h => hbig (mem_filter.mp h).2
        rw [if_neg hznbig, add_zero]
        have h1 : (outComp H2 yH2 z).card = 1 := by omega
        have h0 : (feasSet G x y k ∩ (outComp H2 yH2 z).map vEmb).card = 0 := by
          obtain ⟨v, hvSzV, hv_nf⟩ := (hper_z z hzY).1
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro w hw
          rcases mem_inter.mp hw with ⟨hwF, hwSzV⟩
          have hw_eq_v : w = v := by
            obtain ⟨a, haEq⟩ := card_eq_one.mp (hcm.trans h1)
            rw [haEq, mem_singleton] at hwSzV hvSzV
            exact hwSzV.trans hvSzV.symm
          have := (mem_feasSet_iff.mp hwF).2.2; subst hw_eq_v; omega
        omega
    have hsum_le := sum_le_sum hterm
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum_le
    have hsum_big : ∑ z ∈ Y, (if z ∈ Ybig then 2 else 0) = 2 * Ybig.card := by
      rw [← sum_filter]
      have hfeq : Y.filter (fun z => z ∈ Ybig) = Ybig := by ext z; simp [Ybig]
      rw [hfeq, sum_const, smul_eq_mul]; ring
    rw [hsum_big] at hsum_le
    simp only [sum_const, smul_eq_mul, mul_one] at hsum_le
    have := h6x.1
    omega
  obtain ⟨Lp, hLp, hLplen⟩ := ctx.ih_k (k - 2) (by omega) (B.card + 1) G' (a := x'') (b := y'')
    (Option.some_ne_none _).symm h2' hcard' (by omega)
  cases Lp with
  | nil => exact absurd rfl hLp.ne_nil
  | cons p0 pt =>
    have hp0 : p0 = none := Option.some.inj hLp.2.1
    subst hp0
    cases pt with
    | nil => have h := hLp.2.2.1; simp [y''] at h
    | cons p1 pt' =>
      have hch1 := List.isChain_cons_cons.mp hLp.2.2.2
      have hnd1 := List.nodup_cons.mp hLp.1
      cases p1 with
      | none => exact absurd (List.mem_cons_self ..) hnd1.1
      | some zB =>
        have hzB_adj : zB ∈ S_adj := hch1.1
        have hzB_ne_y : zB.1 ≠ yH2 := by
          intro heq
          have h1 : some zB = y'' := congrArg some (se heq)
          have htail : IsSimplePath G' (some zB) y'' (some zB :: pt') :=
            ⟨hnd1.2, rfl, by simpa using hLp.2.2.1, hch1.2⟩
          cases pt' with
          | nil => simp at hLplen; omega
          | cons q qt =>
            have hy_mem : y'' ∈ q :: qt := by
              have := htail.2.2.1; rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at this
              exact List.mem_of_getLast? this
            exact (List.nodup_cons.mp hnd1.2).1 (h1 ▸ hy_mem)
        have hzY : zB.1 ∈ Y := ((mem_filter.mp hzB_adj).2).resolve_left hzB_ne_y
        have hlast : (some zB :: pt').getLast? = some y'' := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] using hLp.2.2.1
        obtain ⟨P2B, hP2B, hP2Blen, _⟩ := addApex_drop_none (some zB :: pt') zB
          ⟨hnd1.2, rfl, hlast, hch1.2⟩ hnd1.1
        have hP2H : IsSimplePath H2 zB.1 yH2 (P2B.map Subtype.val) :=
          hP2B.map Subtype.val svi (fun _ _ h => h)
        let P2 := (P2B.map Subtype.val).map Subtype.val
        have hP2 : IsSimplePath G zB.1.1 y P2 :=
          hP2H.map Subtype.val svi (fun _ _ h => h)
        have hP2len : k - 1 ≤ P2.length + 1 := by
          simp only [P2, List.length_map, hP2Blen]
          simp only [List.length_cons] at hLplen ⊢; omega
        obtain ⟨_, _, _, ⟨Q, hQ, hQlen, hQ_in⟩⟩ := hper_z zB.1 hzY
        have hmeet : ∀ w ∈ Q, w ∈ P2 → w = zB.1.1 := by
          intro w hwQ hwP2
          obtain ⟨wH, hwH_in, rfl⟩ := List.mem_map.mp hwP2
          obtain ⟨wB, _, rfl⟩ := List.mem_map.mp hwH_in
          rcases hQ_in wB.1.1 hwQ with h1 | h2 | h3
          · exact absurd h1 wB.1.2.2
          · exact h2
          · obtain ⟨q, hqOut, hqeq⟩ := mem_map.mp h3
            exact absurd (mem_biUnion.mpr ⟨zB.1, hzY, (se hqeq : q = wB.1) ▸ hqOut⟩)
              (mem_sdiff.mp wB.2).2
        obtain ⟨R, hR, hRsub, hRlen, _⟩ := isSimplePath_splice_at hQ hP2 hmeet
        have hx_notR : x ∉ R := fun hxR => by
          rcases hRsub x hxR with hxQ | hxP2
          · rcases hQ_in x hxQ with h1 | h2 | h3
            · exact hxx'.ne h1
            · exact zB.1.2.1 h2.symm
            · obtain ⟨q, _, hq⟩ := mem_map.mp h3; exact q.2.1 hq
          · obtain ⟨wH, _, hw⟩ := List.mem_map.mp hxP2; exact wH.2.1 hw
        have hR2 := isSimplePath_cons hxx' hx_notR hR
        have := ctx.hno _ hR2
        simp only [List.length_cons] at this; omega
theorem li_ning_main : ∀ k n : ℕ, LiNingProp k n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih_k =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih_n =>
      have h_ep : ∀ (e r : ℕ) {W : Type} [Fintype W] [DecidableEq W]
          (H : SimpleGraph W) {a b : W},
          a ≠ b → IsTwoConn H → Fintype.card W = n →
          doubleEdgesOffXY H a b = e → n ^ 3 - degSumSq H = r →
          n - 1 ≤ 2 * (feasSet H a b k).card →
          ∃ L : List W, IsSimplePath H a b L ∧ k + 1 ≤ L.length := by
        intro e
        induction e using Nat.strong_induction_on with
        | h e ih_e =>
          intro r
          induction r using Nat.strong_induction_on with
          | h r ih_r =>
            intro W _ _ H a b hab h2 hcard he hr hdeg
            by_contra hno; push Not at hno
            refine final_contradiction ⟨hab, h2, hcard, hdeg, hno, ih_k, ih_n, ?_, ?_⟩
            · intro W' _ _ H' a' b' hab' h2' hcard' he' hdeg'
              exact ih_e (doubleEdgesOffXY H' a' b') (he ▸ he') (n ^ 3 - degSumSq H')
                H' hab' h2' hcard' rfl rfl hdeg'
            · intro W' _ _ H' a' b' hab' h2' hcard' he' hp' hdeg'
              have hcube : degSumSq H' ≤ n ^ 3 := hcard' ▸ degSumSq_le_cube H'
              have hr_lt : n ^ 3 - degSumSq H' < r := by omega
              exact ih_r (n ^ 3 - degSumSq H') hr_lt H' hab' h2' hcard' (he'.trans he) rfl hdeg'
      intro W _ _ H a b hab h2 hcard hdeg
      exact h_ep (doubleEdgesOffXY H a b) (n ^ 3 - degSumSq H) H hab h2 hcard rfl rfl hdeg
end LiNingMain
section LKSPathCorollary
private lemma exists_isPath_walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (M : List V) (a b : V), M.Nodup → M.head? = some a → M.getLast? = some b →
      M.IsChain G.Adj → ∃ p : G.Walk a b, p.IsPath ∧ p.support = M := by
  intro M
  induction M with
  | nil => intro _ _ _ h; simp at h
  | cons x t ih =>
    intro a b hnd hh hl hch
    have hax : a = x := (Option.some.inj hh).symm
    subst hax
    cases t with
    | nil =>
      have hba : b = a := (Option.some.inj hl).symm
      subst hba
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl⟩
    | cons y t' =>
      have hch' := List.isChain_cons_cons.mp hch
      have hnd' := List.nodup_cons.mp hnd
      have hl' : (y :: t').getLast? = some b := by simpa using hl
      obtain ⟨q, hq, hqsupp⟩ := ih y b hnd'.2 rfl hl' hch'.2
      refine ⟨Walk.cons hch'.1 q, ?_, by simp [hqsupp]⟩
      exact Walk.IsPath.cons hq (hqsupp ▸ hnd'.1)
private lemma tree_deg_le_two_is_path {k : ℕ} (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ 2) :
    ∃ (L : List (Fin (k + 1))) (hLlen : L.length = k + 1), L.Nodup ∧ L.IsChain T.Adj ∧
      ∀ (i j : ℕ) (hi : i < k + 1) (hj : j < k + 1),
        T.Adj (L[i]'(hLlen.symm ▸ hi)) (L[j]'(hLlen.symm ▸ hj)) → i + 1 = j ∨ j + 1 = i := by
  have hextend : ∀ (L : List (Fin (k + 1))), L ≠ [] → L.Nodup → L.IsChain T.Adj →
      L.length < k + 1 → ∃ L' : List (Fin (k + 1)), L'.Nodup ∧ L'.IsChain T.Adj ∧ L.length + 1 = L'.length := by
    intro L hLne hLnd hLch hLlt
    have hw_ex : ∃ w : Fin (k + 1), w ∉ L := by
      by_contra hall; push Not at hall
      have hsub : (univ : Finset (Fin (k + 1))) ⊆ L.toFinset := fun w _ => List.mem_toFinset.mpr (hall w)
      have h1 := card_le_card hsub
      have h2 := List.toFinset_card_le L
      rw [card_univ, Fintype.card_fin] at h1; omega
    obtain ⟨w, hwNot⟩ := hw_ex
    obtain ⟨a, haL⟩ : ∃ a, a ∈ L := List.exists_mem_of_ne_nil L hLne
    obtain ⟨p⟩ := hT.connected a w
    have hbridge : ∀ {u v : Fin (k + 1)} (r : T.Walk u v), u ∈ L → v ∉ L →
        ∃ z ∈ L, ∃ b, b ∉ L ∧ T.Adj z b := by
      intro u v r
      induction r with
      | nil => intro h1 h2; exact absurd h1 h2
      | @cons u1 u2 _ h12 _ ih =>
        intro hu1 hvNot
        by_cases hu2 : u2 ∈ L
        · exact ih hu2 hvNot
        · exact ⟨u1, hu1, u2, hu2, h12⟩
    obtain ⟨z, hzL, b, hbNot, hzb⟩ := hbridge p haL hwNot
    by_cases hhd : L.head? = some z
    · refine ⟨b :: L, List.nodup_cons.mpr ⟨hbNot, hLnd⟩, ?_, by simp⟩
      cases L with
      | nil => exact absurd rfl hLne
      | cons a0 t =>
        have ha0 : a0 = z := Option.some.inj hhd
        exact List.isChain_cons_cons.mpr ⟨ha0 ▸ hzb.symm, hLch⟩
    · by_cases hlt : L.getLast? = some z
      · refine ⟨L ++ [b], ?_, ?_, by simp⟩
        · rw [List.nodup_append]
          exact ⟨hLnd, List.nodup_singleton b, fun u hu1 u' hu2 h =>
            hbNot (by rw [← List.mem_singleton.mp hu2, ← h]; exact hu1)⟩
        · rw [List.isChain_append]
          refine ⟨hLch, List.isChain_singleton b, fun u hu v hv => ?_⟩
          have huz : u = z := Option.some.inj ((Option.mem_def.mp hu).symm.trans hlt)
          have hvb : v = b := (Option.some.inj (Option.mem_def.mp hv)).symm
          rw [huz, hvb]; exact hzb
      ·
        exfalso
        obtain ⟨a0, ha0⟩ := Option.ne_none_iff_exists'.mp (by cases L; exact absurd rfl hLne; simp : L.head? ≠ none)
        obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp (by cases L; exact absurd rfl hLne; simp : L.getLast? ≠ none)
        have hSP : IsSimplePath T a0 b0 L := ⟨hLnd, ha0, hb0, hLch⟩
        obtain ⟨L1, L2, hLeq, _, _, hdisj⟩ := isSimplePath_split hSP hzL
        have hL1ne : L1 ≠ [] := by
          intro hnil; rw [hnil, List.nil_append] at hLeq
          exact hhd (hLeq ▸ rfl)
        have hL2ne : L2 ≠ [] := by
          intro hnil; rw [hnil] at hLeq
          exact hlt (by rw [hLeq, List.getLast?_concat])
        have hch1 := List.isChain_append.mp (hLeq ▸ hLch)
        have hch2 := List.isChain_cons.mp hch1.2.1
        obtain ⟨p1, hp1⟩ := Option.ne_none_iff_exists'.mp (by cases L1; exact absurd rfl hL1ne; simp : L1.getLast? ≠ none)
        obtain ⟨p2, hp2⟩ := Option.ne_none_iff_exists'.mp (by cases L2; exact absurd rfl hL2ne; simp : L2.head? ≠ none)
        have hadj1 : T.Adj z p1 := (hch1.2.2 p1 hp1 z (by simp)).symm
        have hadj2 : T.Adj z p2 := hch2.1 p2 hp2
        have hp1L : p1 ∈ L := hLeq ▸ List.mem_append_left _ (List.mem_of_getLast? hp1)
        have hp2L : p2 ∈ L := hLeq ▸ List.mem_append_right _ (List.mem_cons_of_mem z (List.mem_of_head? hp2))
        have hp12 : p1 ≠ p2 := fun h => (hdisj p1 (List.mem_of_getLast? hp1)).2 (h ▸ List.mem_of_head? hp2)
        have hbp1 : b ≠ p1 := fun h => hbNot (h ▸ hp1L)
        have hbp2 : b ≠ p2 := fun h => hbNot (h ▸ hp2L)
        have hsub : ({b, p1, p2} : Finset (Fin (k + 1))) ⊆ T.neighborFinset z := by
          intro q hq
          rcases mem_insert.mp hq with hq1 | h1
          · rw [hq1]; exact (mem_neighborFinset T z b).mpr hzb
          · rcases mem_insert.mp h1 with hq2 | h2
            · rw [hq2]; exact (mem_neighborFinset T z p1).mpr hadj1
            · rw [mem_singleton.mp h2]; exact (mem_neighborFinset T z p2).mpr hadj2
        have h3 : ({b, p1, p2} : Finset (Fin (k + 1))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hbp1, hbp2]), card_pair hp12]
        have hle := card_le_card hsub
        rw [card_neighborFinset_eq_degree] at hle
        have := hdeg z; omega
  have hbuild : ∀ m : ℕ, m ≤ k + 1 → 1 ≤ m →
      ∃ L : List (Fin (k + 1)), L.Nodup ∧ L.IsChain T.Adj ∧ L.length = m := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨[⟨0, Nat.succ_pos k⟩], List.nodup_singleton _, List.isChain_singleton _, rfl⟩
      · obtain ⟨L, hLnd, hLch, hLlen⟩ := ih (by omega) (by omega)
        have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
        obtain ⟨L', hL'nd, hL'ch, hL'len⟩ := hextend L hLne hLnd hLch (by omega)
        exact ⟨L', hL'nd, hL'ch, by omega⟩
  obtain ⟨L, hLnd, hLch, hLlen⟩ := hbuild (k + 1) (le_refl _) (Nat.succ_pos k)
  refine ⟨L, hLlen, hLnd, hLch, ?_⟩
  have hdir : ∀ (i j : ℕ) (hi : i < k + 1) (hj : j < k + 1), i < j →
      T.Adj (L[i]'(hLlen.symm ▸ hi)) (L[j]'(hLlen.symm ▸ hj)) → i + 1 = j := by
    intro i j hi hj hij hadj
    let M := (L.drop i).take (j - i + 1)
    have hMlen : M.length = j - i + 1 := by simp only [M, List.length_take, List.length_drop, hLlen]; omega
    have hMnd : M.Nodup := (hLnd.sublist (List.drop_sublist i L)).sublist (List.take_sublist _ _)
    have hMch : M.IsChain T.Adj := (hLch.drop i).take (j - i + 1)
    have hMhead : M.head? = some (L[i]'(hLlen.symm ▸ hi)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hMlen]; omega)]
      congr 1; simp [M]
    have hMlast : M.getLast? = some (L[j]'(hLlen.symm ▸ hj)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hMlen]; omega)]
      congr 1; simp only [M, List.getElem_take, List.getElem_drop]
      congr 1; rw [hMlen]; omega
    obtain ⟨p, hp, hpsupp⟩ := exists_isPath_walk_of_chain M (L[i]'(hLlen.symm ▸ hi)) (L[j]'(hLlen.symm ▸ hj)) hMnd hMhead hMlast hMch
    let q : T.Walk (L[i]'(hLlen.symm ▸ hi)) (L[j]'(hLlen.symm ▸ hj)) := Walk.cons hadj Walk.nil
    have hq : q.IsPath := Walk.IsPath.cons Walk.IsPath.nil
      (by simp only [Walk.support_nil, List.mem_singleton]; exact hadj.ne)
    have hpq : p = q := (hT.existsUnique_path (L[i]'(hLlen.symm ▸ hi)) (L[j]'(hLlen.symm ▸ hj))).unique hp hq
    have hplen : p.support.length = q.support.length := congrArg (fun w => w.support.length) hpq
    rw [hpsupp, hMlen] at hplen
    simp [q] at hplen; omega
  intro i j hi hj hadj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Or.inl (hdir i j hi hj hlt hadj)
  · exact absurd hadj (T.loopless.irrefl _)
  · exact Or.inr (hdir j i hj hi hgt hadj.symm)
private lemma exists_dense_component {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) :
    ∀ (m : ℕ) (S : Finset V), S.card = m → S.Nonempty →
      (∀ a ∈ S, ∀ b : V, G.Adj a b → b ∈ S) → S.card ≤ 2 * (S ∩ L).card →
      ∃ C : Finset V, C.Nonempty ∧ (∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C) ∧
        (G.induce (C : Set V)).Connected ∧ C.card ≤ 2 * (C ∩ L).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    classical
    intro S hSm hSne hclS hdense
    obtain ⟨a0, ha0S⟩ := hSne
    let C : Finset V := S.filter fun w => G.Reachable a0 w
    have ha0C : a0 ∈ C := mem_filter.mpr ⟨ha0S, Reachable.refl a0⟩
    have hC_sub : C ⊆ S := filter_subset _ _
    have hclC : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C := by
      intro a ha b hab
      rcases mem_filter.mp ha with ⟨haS, hra⟩
      exact mem_filter.mpr ⟨hclS a haS b hab, hra.trans hab.reachable⟩
    have hC_conn : (G.induce (C : Set V)).Connected := by
      have reach : ∀ w : {v : V // v ∈ (C : Set V)}, (G.induce (C : Set V)).Reachable ⟨a0, ha0C⟩ w := by
        intro w
        obtain ⟨p⟩ := (mem_filter.mp w.2).2
        obtain ⟨Lp, hLp, hsub⟩ := exists_isSimplePath_of_walk p
        exact reachable_induce_of_isSimplePath hLp fun z hz => by
          have hz_supp := hsub z hz
          have hrz : G.Reachable a0 z := ⟨p.takeUntil z hz_supp⟩
          have hzS : z ∈ S := by
            have hwalk : ∀ {u v : V} (r : G.Walk u v), u ∈ S → v ∈ S := by
              intro u v r; induction r with
              | nil => exact id
              | @cons x1 x2 _ h12 _ ihw => intro hx1; exact ihw (hclS x1 hx1 x2 h12)
            exact hwalk (p.takeUntil z hz_supp) ha0S
          exact mem_filter.mpr ⟨hzS, hrz⟩
      exact mk_connected ⟨⟨a0, ha0C⟩⟩ fun u v => (reach u).symm.trans (reach v)
    by_cases hC_dense : C.card ≤ 2 * (C ∩ L).card
    · exact ⟨C, ⟨a0, ha0C⟩, hclC, hC_conn, hC_dense⟩
    · let R : Finset V := S \ C
      have hC_pos : 1 ≤ C.card := card_pos.mpr ⟨a0, ha0C⟩
      have hR_card : R.card + C.card = S.card := by
        have := card_sdiff_add_card_inter S C
        rw [inter_eq_right.mpr hC_sub] at this; exact this
      have hRL_card : (R ∩ L).card + (C ∩ L).card = (S ∩ L).card := by
        have hun : (R ∩ L) ∪ (C ∩ L) = S ∩ L := by
          ext w; simp only [R, mem_union, mem_inter, mem_sdiff]
          constructor
          · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2⟩; exact ⟨hC_sub h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hC : w ∈ C; exact Or.inr ⟨hC, h2⟩; exact Or.inl ⟨⟨h1, hC⟩, h2⟩
        have hdisj : Disjoint (R ∩ L) (C ∩ L) := Finset.disjoint_left.mpr fun w hw1 hw2 =>
          (mem_sdiff.mp (mem_inter.mp hw1).1).2 (mem_inter.mp hw2).1
        rw [← card_union_of_disjoint hdisj, hun]
      have hR_dense : R.card ≤ 2 * (R ∩ L).card := by omega
      have hR_ne : R.Nonempty := by
        by_contra hRe; rw [not_nonempty_iff_eq_empty] at hRe
        have hR0 : R.card = 0 := by rw [hRe]; rfl
        have hRL0 : (R ∩ L).card = 0 := by rw [hRe, Finset.empty_inter]; rfl
        omega
      have hclR : ∀ a ∈ R, ∀ b : V, G.Adj a b → b ∈ R := by
        intro a ha b hab
        rcases mem_sdiff.mp ha with ⟨haS, haNotC⟩
        exact mem_sdiff.mpr ⟨hclS a haS b hab, fun hbC => haNotC (hclC b hbC a hab.symm)⟩
      exact ih R.card (by omega) R rfl hR_ne hclR hR_dense
private lemma isTwoConn_addApex_univ {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    IsTwoConn (addApex G univ) := by
  refine ⟨by rw [Fintype.card_option]; omega, fun u => ?_⟩
  cases u with
  | none =>
    obtain ⟨v0⟩ := hconn.nonempty
    refine mk_connected ⟨⟨some v0, Option.some_ne_none v0⟩⟩ fun a b => ?_
    obtain ⟨va, hva⟩ := Option.ne_none_iff_exists'.mp a.2
    obtain ⟨vb, hvb⟩ := Option.ne_none_iff_exists'.mp b.2
    obtain ⟨p⟩ := hconn va vb
    let f : V → {w : Option V // w ≠ none} := fun v => ⟨some v, Option.some_ne_none v⟩
    exact ⟨(p.map (⟨f, fun h => h⟩ : G →g _)).copy (se hva.symm) (se hvb.symm)⟩
  | some u0 =>
    let noneV : {w : Option V // w ≠ some u0} := ⟨none, by simp⟩
    have reach_none : ∀ a : {w : Option V // w ≠ some u0},
        ((addApex G univ).induce {w | w ≠ some u0}).Reachable a noneV := by
      intro a
      cases ha : a.1 with
      | none => exact (se ha : a = noneV) ▸ Reachable.refl _
      | some va =>
        have hadj : ((addApex G univ).induce {w | w ≠ some u0}).Adj a noneV := by
          change (addApex G univ).Adj a.1 none
          rw [ha]; exact mem_univ va
        exact hadj.reachable
    exact mk_connected ⟨noneV⟩ fun a b => (reach_none a).trans (reach_none b).symm
private lemma copy_of_path_embed {n k : ℕ} {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin (k + 1))}
    (L_T : List (Fin (k + 1))) (hTnd : L_T.Nodup) (hTlen : L_T.length = k + 1)
    (hTadj : ∀ (i j : ℕ) (hi : i < k + 1) (hj : j < k + 1),
      T.Adj (L_T[i]'(by omega)) (L_T[j]'(by omega)) → i + 1 = j ∨ j + 1 = i)
    (P : List (Fin n)) (hPnd : P.Nodup) (hPch : P.IsChain G.Adj) (hPlen : k + 1 ≤ P.length) :
    Nonempty (T.Copy G) := by
  let fwd : Fin (k + 1) → Fin (k + 1) := fun i => L_T[i.1]'(by omega)
  have hfwd_inj : Function.Injective fwd := fun i j h => by
    have := (List.Nodup.getElem_inj_iff hTnd).mp h
    exact Fin.ext this
  let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
  let f : Fin (k + 1) → Fin n := fun v => P[(e.symm v).1]'(by omega)
  have hf_inj : Function.Injective f := fun u v h => by
    have hidx : (e.symm u).1 = (e.symm v).1 := (List.Nodup.getElem_inj_iff hPnd).mp h
    exact e.symm.injective (Fin.ext hidx)
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro u v huv
  let i := e.symm u
  let j := e.symm v
  have hui : L_T[i.1]'(by omega) = u := e.apply_symm_apply u
  have hvj : L_T[j.1]'(by omega) = v := e.apply_symm_apply v
  have hadj_ij : T.Adj (L_T[i.1]'(by omega)) (L_T[j.1]'(by omega)) := by rw [hui, hvj]; exact huv
  rcases hTadj i.1 j.1 i.2 j.2 hadj_ij with h1 | h2
  · have hstep := List.isChain_iff_getElem.mp hPch i.1 (by omega)
    change G.Adj (P[i.1]'(by omega)) (P[j.1]'(by omega))
    simpa [h1] using hstep
  · have hstep := List.isChain_iff_getElem.mp hPch j.1 (by omega)
    change G.Adj (P[i.1]'(by omega)) (P[j.1]'(by omega))
    simpa [h2] using hstep.symm
theorem lks_paths : OMA.R_aist_loebl_komlos_sos_conjecture_R5.H1 := by
  classical
  intro n k hn G _ hS T _ hT hdeg
  obtain ⟨L_T, hTlen, hTnd, _, hTadj⟩ := tree_deg_le_two_is_path T hT hdeg
  let L : Finset (Fin n) := univ.filter fun v : Fin n => k ≤ G.degree v
  have hL_pos : 0 < L.card := by dsimp only [L]; omega
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨u, _⟩ := card_pos.mp hL_pos
    exact copy_of_path_embed L_T hTnd hTlen hTadj [u] (List.nodup_singleton u) (List.isChain_singleton u) (by simp)
  · by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨u, huL⟩ := card_pos.mp hL_pos
      have hdu : 1 ≤ (G.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree]; exact (mem_filter.mp huL).2
      obtain ⟨v, hvN⟩ := card_pos.mp hdu
      have huv : G.Adj u v := (mem_neighborFinset G u v).mp hvN
      exact copy_of_path_embed L_T hTnd hTlen hTadj [u, v]
        (by simp [huv.ne]) (by simp [huv]) (by simp)
    · have hk2 : 2 ≤ k := by omega
      have hS_univ : (univ : Finset (Fin n)).card ≤ 2 * (univ ∩ L).card := by
        rw [card_univ, Fintype.card_fin, Finset.univ_inter]; exact hS
      obtain ⟨C, hCne, hclC, hCconn, hCdense⟩ := exists_dense_component G L n univ
        (by rw [card_univ, Fintype.card_fin]) (card_pos.mp (by rw [card_univ, Fintype.card_fin]; omega))
        (fun _ _ _ _ => mem_univ _) hS_univ
      have hCL_pos : 0 < (C ∩ L).card := by have := card_pos.mpr hCne; omega
      obtain ⟨v0, hv0CL⟩ := card_pos.mp hCL_pos
      rcases mem_inter.mp hv0CL with ⟨hv0C, hv0L⟩
      have hC_ge : k + 1 ≤ C.card := by
        have hsub : insert v0 (G.neighborFinset v0) ⊆ C := by
          intro w hw
          rcases mem_insert.mp hw with rfl | hwN
          · exact hv0C
          · exact hclC v0 hv0C w ((mem_neighborFinset G v0 w).mp hwN)
        have hv0_notN : v0 ∉ G.neighborFinset v0 := fun h =>
          G.loopless.irrefl v0 ((mem_neighborFinset G v0 v0).mp h)
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hv0_notN, card_neighborFinset_eq_degree] at hle
        have := (mem_filter.mp hv0L).2; omega
      have hu0_ex : ∃ u0 ∈ C, C.card ≤ 2 * ((C ∩ L).erase u0).card := by
        by_cases hdiff : (C \ L).Nonempty
        · obtain ⟨u0, hu0⟩ := hdiff
          rcases mem_sdiff.mp hu0 with ⟨hu0C, hu0NotL⟩
          have hu0_not : u0 ∉ C ∩ L := fun h => hu0NotL (mem_inter.mp h).2
          refine ⟨u0, hu0C, ?_⟩
          rw [erase_eq_of_notMem hu0_not]; exact hCdense
        · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hdiff
          have hCL_eq : C ∩ L = C := inter_eq_left.mpr hdiff
          refine ⟨v0, hv0C, ?_⟩
          rw [hCL_eq, card_erase_of_mem hv0C]; omega
      obtain ⟨u0, hu0C, hu0_dense⟩ := hu0_ex
      let H := addApex (G.induce (C : Set (Fin n))) univ
      have hH2 : IsTwoConn H := isTwoConn_addApex_univ hCconn (by rw [card_coe_finset]; omega)
      have hHcard : Fintype.card (Option {v : Fin n // v ∈ (C : Set (Fin n))}) = C.card + 1 := by
        rw [Fintype.card_option, card_coe_finset]
      let xH : Option {v : Fin n // v ∈ (C : Set (Fin n))} := none
      let yH : Option {v : Fin n // v ∈ (C : Set (Fin n))} := some ⟨u0, hu0C⟩
      have hF_le : ((C ∩ L).erase u0).card ≤ (feasSet H xH yH (k + 1)).card := by
        refine card_le_card_of_injOn (fun w => if h : w ∈ C then some ⟨w, h⟩ else xH) ?_ ?_
        · intro w hw
          rcases mem_erase.mp hw with ⟨hwu0, hwCL⟩
          rcases mem_inter.mp hwCL with ⟨hwC, hwL⟩
          simp only [dif_pos hwC, mem_coe, mem_feasSet_iff]
          refine ⟨Option.some_ne_none _, fun h => hwu0 (congrArg Subtype.val (Option.some.inj h)), ?_⟩
          rw [gDeg_eq, ← card_neighborFinset_eq_degree]
          have hsub_C : G.neighborFinset w ⊆ C := fun q hq =>
            hclC w hwC q ((mem_neighborFinset G w q).mp hq)
          have hcard_some : (G.neighborFinset w).card + 1 ≤ (H.neighborFinset (some ⟨w, hwC⟩)).card := by
            have hbij : (G.neighborFinset w).card = ((H.neighborFinset (some ⟨w, hwC⟩)).erase none).card := by
              refine card_bij (fun q hq => some ⟨q, hsub_C hq⟩) ?_ ?_ ?_
              · intro q hq
                exact mem_erase.mpr ⟨Option.some_ne_none _,
                  (mem_neighborFinset H _ _).mpr ((mem_neighborFinset G w q).mp hq)⟩
              · intro q1 _ q2 _ h; exact congrArg Subtype.val (Option.some.inj h)
              · intro a ha
                rcases mem_erase.mp ha with ⟨hane, haN⟩
                cases a with
                | none => exact absurd rfl hane
                | some q =>
                  exact ⟨q.1, (mem_neighborFinset G w q.1).mpr
                    ((mem_neighborFinset H _ _).mp haN), rfl⟩
            have hnone_in : none ∈ H.neighborFinset (some ⟨w, hwC⟩) :=
              (mem_neighborFinset H _ none).mpr (mem_univ _)
            have := card_erase_add_one hnone_in
            omega
          rw [card_neighborFinset_eq_degree] at hcard_some
          have := (mem_filter.mp hwL).2; omega
        · intro w1 hw1 w2 hw2 heq
          have h1 : w1 ∈ C := (mem_inter.mp (mem_erase.mp hw1).2).1
          have h2 : w2 ∈ C := (mem_inter.mp (mem_erase.mp hw2).2).1
          simp only [dif_pos h1, dif_pos h2, Option.some.injEq, Subtype.mk.injEq] at heq; exact heq
      obtain ⟨Lp, hLp, hLplen⟩ := li_ning_main (k + 1) (C.card + 1) H (a := xH) (b := yH)
        (Option.some_ne_none _).symm hH2 hHcard (by omega)
      cases Lp with
      | nil => exact absurd rfl hLp.ne_nil
      | cons p0 pt =>
        have hp0 : p0 = none := Option.some.inj hLp.2.1
        subst hp0
        cases pt with
        | nil => simp at hLplen
        | cons p1 pt' =>
          have hnd1 := List.nodup_cons.mp hLp.1
          have hch1 := List.isChain_cons_cons.mp hLp.2.2.2
          cases p1 with
          | none => exact absurd (List.mem_cons_self ..) hnd1.1
          | some aC =>
            have hlast : (some aC :: pt').getLast? = some yH := by
              simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] using hLp.2.2.1
            obtain ⟨PC, hPC, hPClen, _⟩ := addApex_drop_none (some aC :: pt') aC
              ⟨hnd1.2, rfl, hlast, hch1.2⟩ hnd1.1
            let P := PC.map Subtype.val
            have hP : IsSimplePath G aC.1 u0 P :=
              hPC.map Subtype.val svi (fun _ _ h => h)
            have hPlen : k + 1 ≤ P.length := by
              simp only [P, List.length_map, hPClen]
              simp only [List.length_cons] at hLplen ⊢; omega
            exact copy_of_path_embed L_T hTnd hTlen hTadj P hP.1 hP.2.2.2 hPlen
end LKSPathCorollary
end LKS_Paths
theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R5.H1 :=
  LKS_Paths.lks_paths

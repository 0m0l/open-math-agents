import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
open SimpleGraph Filter Finset
open scoped Topology Classical

namespace E713L

/-- The cube minus a vertex: root x = inl (), u_i = inr (inl i), w_j = inr (inr j). -/
abbrev L3 : SimpleGraph (Unit ⊕ (Fin 3 ⊕ Fin 3)) :=
  SimpleGraph.fromRel (fun a b => ∃ i, b = Sum.inr (Sum.inl i) ∧
    (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))

example (i j : Fin 3) : L3.Adj (Sum.inl ()) (Sum.inr (Sum.inl i)) ∧
    (L3.Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) ↔ i ≠ j) ∧
    ¬ L3.Adj (Sum.inl ()) (Sum.inr (Sum.inr j)) ∧
    ¬ L3.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) ∧
    ¬ L3.Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := by
  simp [SimpleGraph.fromRel_adj]

variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem emb (x : V) (u w : Fin 3 → V)
    (hinj : Function.Injective (Sum.elim (fun _ : Unit => x) (Sum.elim u w)))
    (h1 : ∀ i, G.Adj x (u i)) (h2 : ∀ i j, i ≠ j → G.Adj (w j) (u i)) : L3 ⊑ G := by
  refine ⟨⟨⟨Sum.elim (fun _ => x) (Sum.elim u w), ?_⟩, hinj⟩⟩
  intro a b hab
  rw [SimpleGraph.fromRel_adj] at hab
  obtain ⟨_, h | h⟩ := hab
  · obtain ⟨i, rfl, rfl | ⟨j, rfl, hij⟩⟩ := h
    · exact h1 i
    · exact h2 i j hij
  · obtain ⟨i, rfl, rfl | ⟨j, rfl, hij⟩⟩ := h
    · exact (h1 i).symm
    · exact (h2 i j hij).symm

omit [Fintype V] in
/-- (L1) copy from data; w_k is the private common neighbour of the two u's other than u_k. -/
theorem L1 (x u1 u2 u3 w1 w2 w3 : V)
    (hx1 : G.Adj x u1) (hx2 : G.Adj x u2) (hx3 : G.Adj x u3)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (a12 : G.Adj w1 u2) (a13 : G.Adj w1 u3) (a21 : G.Adj w2 u1) (a23 : G.Adj w2 u3)
    (a31 : G.Adj w3 u1) (a32 : G.Adj w3 u2)
    (b1 : w1 ≠ x) (b2 : w2 ≠ x) (b3 : w3 ≠ x)
    (c1 : w1 ≠ u1) (c2 : w2 ≠ u2) (c3 : w3 ≠ u3)
    (d12 : w1 ≠ w2) (d13 : w1 ≠ w3) (d23 : w2 ≠ w3) : L3 ⊑ G := by
  have e1 := G.ne_of_adj hx1
  have e2 := G.ne_of_adj hx2
  have e3 := G.ne_of_adj hx3
  have f12 := G.ne_of_adj a12
  have f13 := G.ne_of_adj a13
  have f21 := G.ne_of_adj a21
  have f23 := G.ne_of_adj a23
  have f31 := G.ne_of_adj a31
  have f32 := G.ne_of_adj a32
  refine emb G x ![u1, u2, u3] ![w1, w2, w3] ?_ ?_ ?_
  · clear hx1 hx2 hx3 a12 a13 a21 a23 a31 a32
    rintro (_ | i | j) (_ | i' | j') h
    · rfl
    · fin_cases i' <;> simp_all
    · fin_cases j' <;> simp_all
    · fin_cases i <;> simp_all
    · fin_cases i <;> fin_cases i' <;> simp_all
    · fin_cases i <;> fin_cases j' <;> simp_all
    · fin_cases j <;> simp_all
    · fin_cases j <;> fin_cases i' <;> simp_all
    · fin_cases j <;> fin_cases j' <;> simp_all
  · intro i
    fin_cases i
    exacts [hx1, hx2, hx3]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact a12
        | exact a13
        | exact a21
        | exact a23
        | exact a31
        | exact a32

omit [Fintype V] in
/-- (L0) three distinct vertices have at most three common neighbours. -/
theorem L0 (hfree : L3.Free G) (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (T : Finset V) (hT : ∀ q ∈ T, G.Adj q x ∧ G.Adj q y ∧ G.Adj q z) : T.card ≤ 3 := by
  by_contra hc
  push Not at hc
  have hpos : 0 < T.card := by omega
  obtain ⟨q0, hq0⟩ := card_pos.mp hpos
  have h2 : 2 < (T.erase q0).card := by
    rw [card_erase_of_mem hq0]
    omega
  obtain ⟨q1, m1, q2, m2, q3, m3, n12, n13, n23⟩ := two_lt_card.mp h2
  rw [mem_erase] at m1 m2 m3
  obtain ⟨ax, ay, az⟩ := hT q0 hq0
  obtain ⟨a1x, a1y, a1z⟩ := hT q1 m1.2
  obtain ⟨a2x, a2y, a2z⟩ := hT q2 m2.2
  obtain ⟨a3x, a3y, a3z⟩ := hT q3 m3.2
  exact hfree (L1 G q0 x y z q1 q2 q3 ax ay az hxy hxz hyz a1y a1z a2x a2z a3x a3y
    m1.1 m2.1 m3.1 (G.ne_of_adj a1x) (G.ne_of_adj a2y) (G.ne_of_adj a3z) n12 n13 n23)

/-- C_x(u,v): common neighbours of u and v other than x. -/
noncomputable def Cx (x u v : V) : Finset V :=
  (univ.filter (fun y => G.Adj y u ∧ G.Adj y v)).erase x

theorem mem_Cx {x u v y : V} : y ∈ Cx G x u v ↔ G.Adj y u ∧ G.Adj y v ∧ y ≠ x := by
  simp only [Cx, mem_erase, mem_filter, mem_univ, true_and]
  tauto

theorem Cx_comm (x u v : V) : Cx G x u v = Cx G x v u := by
  ext y
  rw [mem_Cx, mem_Cx]
  tauto

/-- (L2) Hall step. -/
theorem L2 (hfree : L3.Free G) (x u a b d y : V) (hu : G.Adj x u) (ha : G.Adj x a)
    (hb : G.Adj x b) (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) (nua : ¬ G.Adj u a)
    (nub : ¬ G.Adj u b) (h2 : 2 ≤ (Cx G x u b).card) (hd : d ∈ Cx G x a b)
    (hy : y ∈ Cx G x u a) : G.Adj y b := by
  rw [mem_Cx] at hd hy
  by_cases hyd : y = d
  · rw [hyd]
    exact hd.2.1
  by_contra hyb
  have hex : ∃ β ∈ Cx G x u b, β ≠ d ∧ β ≠ y := by
    by_contra hne
    push Not at hne
    have hsub : Cx G x u b ⊆ {d} := by
      intro β hβ
      rw [mem_singleton]
      by_contra hβd
      have h3 := hne β hβ hβd
      rw [h3, mem_Cx] at hβ
      exact hyb hβ.2.1
    have h4 := card_le_card hsub
    rw [card_singleton] at h4
    omega
  obtain ⟨β, hβ, hβd, hβy⟩ := hex
  rw [mem_Cx] at hβ
  refine hfree (L1 G x u a b d β y hu ha hb hua hub hab hd.1 hd.2.1 hβ.1 hβ.2.1 hy.1 hy.2.1
    hd.2.2 hβ.2.2 hy.2.2 ?_ ?_ ?_ (Ne.symm hβd) (Ne.symm hyd) hβy)
  · intro h
    rw [h] at hd
    exact nua hd.1
  · intro h
    rw [h] at hβ
    exact nua hβ.1.symm
  · intro h
    rw [h] at hy
    exact nub hy.1.symm

/-- (L2, uniqueness) at most one b. -/
theorem L2uniq (hfree : L3.Free G) (x u a b b' : V) (hu : G.Adj x u) (ha : G.Adj x a)
    (hb : G.Adj x b) (hb' : G.Adj x b') (hua : u ≠ a) (hub : u ≠ b) (hub' : u ≠ b')
    (hab : a ≠ b) (hab' : a ≠ b') (hbb : b ≠ b') (nua : ¬ G.Adj u a)
    (nub : ¬ G.Adj u b) (nub' : ¬ G.Adj u b') (h2a : 2 ≤ (Cx G x u a).card)
    (h2b : 2 ≤ (Cx G x u b).card) (h2b' : 2 ≤ (Cx G x u b').card)
    (hd : (Cx G x a b).Nonempty) (hd' : (Cx G x a b').Nonempty) : False := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨d', hd'⟩ := hd'
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by omega : 1 < (Cx G x u a).card)
  have yb := L2 G hfree x u a b d y hu ha hb hua hub hab nua nub h2b hd hy
  have yb' := L2 G hfree x u a b' d' y hu ha hb' hua hub' hab' nua nub' h2b' hd' hy
  have zb := L2 G hfree x u a b d z hu ha hb hua hub hab nua nub h2b hd hz
  have zb' := L2 G hfree x u a b' d' z hu ha hb' hua hub' hab' nua nub' h2b' hd' hz
  rw [mem_Cx] at hy hz
  have h0 := L0 G hfree x y z (Ne.symm hy.2.2) (Ne.symm hz.2.2) hyz {u, a, b, b'} (by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with h | h | h | h
    · rw [h]
      exact ⟨hu.symm, hy.1.symm, hz.1.symm⟩
    · rw [h]
      exact ⟨ha.symm, hy.2.1.symm, hz.2.1.symm⟩
    · rw [h]
      exact ⟨hb.symm, yb.symm, zb.symm⟩
    · rw [h]
      exact ⟨hb'.symm, yb'.symm, zb'.symm⟩)
  have hc : ({u, a, b, b'} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hua, hub, hub']),
      card_insert_of_notMem (by simp [hab, hab']), card_pair hbb]
  omega

/-- ordered pair count of a relation inside S -/
noncomputable def P (R : V → V → Prop) (S : Finset V) : ℕ := ∑ u ∈ S, (S.filter (R u)).card

omit [Fintype V] in
theorem P_insert (R : V → V → Prop) (hs : ∀ a b, R a b → R b a) (hi : ∀ a, ¬ R a a) (v : V)
    (S : Finset V) (hv : v ∉ S) :
    P R (insert v S) = P R S + 2 * (S.filter (R v)).card := by
  unfold P
  rw [sum_insert hv]
  have h1 : ((insert v S).filter (R v)).card = (S.filter (R v)).card := by
    rw [filter_insert, if_neg (hi v)]
  have h2 : ∀ u ∈ S, ((insert v S).filter (R u)).card =
      (S.filter (R u)).card + if R u v then 1 else 0 := by
    intro u hu
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hh => hv (mem_filter.mp hh).1)]
    · rfl
  rw [h1, sum_congr rfl h2, sum_add_distrib, ← card_filter]
  have h3 : S.filter (fun u => R u v) = S.filter (R v) :=
    filter_congr (fun u _ => ⟨hs u v, hs v u⟩)
  rw [h3]
  ring

omit [Fintype V] in
theorem filter_erase_irrefl (R : V → V → Prop) (hR : ∀ v w, R v w → v ≠ w) (v : V)
    (S : Finset V) : (S.erase v).filter (R v) = S.filter (R v) := by
  ext w
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, hf⟩
    exact ⟨h, hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨⟨fun e => hR v w hf e.symm, h⟩, hf⟩

def Fr (x u a : V) : Prop :=
  u ≠ a ∧ G.Adj x u ∧ G.Adj x a ∧ ¬ G.Adj u a ∧ 2 ≤ (Cx G x u a).card

def Lr (x u a : V) : Prop := u ≠ a ∧ Cx G x u a = ∅

theorem Fr_symm {x u a : V} (h : Fr G x u a) : Fr G x a u :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun k => h.2.2.2.1 k.symm, by rw [Cx_comm]; exact h.2.2.2.2⟩

theorem Lr_symm {x u a : V} (h : Lr G x u a) : Lr G x a u :=
  ⟨h.1.symm, by rw [Cx_comm]; exact h.2⟩

theorem L4step (hfree : L3.Free G) (x v : V) (S : Finset V) (hv : v ∈ S)
    (hmin : ∀ w ∈ S, (S.filter (Fr G x v)).card ≤ (S.filter (Fr G x w)).card) :
    (S.filter (Fr G x v)).card ≤ (S.filter (Lr G x v)).card + 2 := by
  by_cases h0 : (S.filter (Fr G x v)).card = 0
  · omega
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  rw [mem_filter] at hw
  obtain ⟨hwS, hvw⟩ := hw
  have hwv := Fr_symm G hvw
  have h1 := hmin w hwS
  have hB : ((((S.filter (Fr G x w)).erase v).filter
      (fun w' => (Cx G x v w').Nonempty))).card ≤ 1 := by
    rw [card_le_one]
    intro b hb b' hb'
    by_contra hbb
    rw [mem_filter, mem_erase, mem_filter] at hb hb'
    obtain ⟨⟨hbv, _, fb⟩, nb⟩ := hb
    obtain ⟨⟨hbv', _, fb'⟩, nb'⟩ := hb'
    exact L2uniq G hfree x w v b b' hwv.2.1 hwv.2.2.1 fb.2.2.1 fb'.2.2.1 hwv.1 fb.1 fb'.1
      (Ne.symm hbv) (Ne.symm hbv') hbb hwv.2.2.2.1 fb.2.2.2.1 fb'.2.2.2.1
      hwv.2.2.2.2 fb.2.2.2.2 fb'.2.2.2.2 nb nb'
  have hsub : (S.filter (Fr G x w)).erase v ⊆ S.filter (Lr G x v) ∪
      (((S.filter (Fr G x w)).erase v).filter (fun w' => (Cx G x v w').Nonempty)) := by
    intro w' hw'
    by_cases hne : (Cx G x v w').Nonempty
    · exact mem_union_right _ (mem_filter.mpr ⟨hw', hne⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨?_, ?_, not_nonempty_iff_eq_empty.mp hne⟩)
      · exact (mem_filter.mp (mem_of_mem_erase hw')).1
      · exact (ne_of_mem_erase hw').symm
  have hvA : v ∈ S.filter (Fr G x w) := mem_filter.mpr ⟨hv, hwv⟩
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_erase_of_mem hvA] at h3
  omega

/-- (L4), ordered pairs: twice the unordered statement. -/
theorem L4 (hfree : L3.Free G) (x : V) : ∀ k : ℕ, ∀ S : Finset V, S.card = k →
    P (Fr G x) S ≤ P (Lr G x) S + 4 * S.card := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [card_eq_zero] at hS
    subst hS
    simp [P]
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun v => (S.filter (Fr G x v)).card) hne
    have hstep := L4step G hfree x v S hv hmin
    have hvS : v ∉ S.erase v := notMem_erase v S
    have hins : insert v (S.erase v) = S := insert_erase hv
    have e1 := P_insert (Fr G x) (fun a b => Fr_symm G) (fun a h => h.1 rfl) v (S.erase v) hvS
    have e2 := P_insert (Lr G x) (fun a b => Lr_symm G) (fun a h => h.1 rfl) v (S.erase v) hvS
    rw [hins] at e1 e2
    rw [filter_erase_irrefl (Fr G x) (fun _ _ h => h.1)] at e1
    rw [filter_erase_irrefl (Lr G x) (fun _ _ h => h.1)] at e2
    have h5 := ih (S.erase v) (by rw [card_erase_of_mem hv]; omega)
    rw [card_erase_of_mem hv] at h5
    omega

def wt (c : ℕ) : ℕ := if c = 0 then 2 else if c = 1 then 1 else 0

noncomputable def Wx (x u v : V) : ℕ := if u ≠ v then wt (Cx G x u v).card else 0

noncomputable def gq (x q : V) : ℕ := ((G.neighborFinset x).filter (G.Adj q)).card

noncomputable def Ax (x : V) : ℕ := ∑ q ∈ G.neighborFinset x, gq G x q

/-- (L5) with the trichotomy of (L7) built in. -/
theorem L5 (hfree : L3.Free G) (x : V) : (G.degree x)^2 ≤
    ∑ u ∈ G.neighborFinset x, ∑ v ∈ G.neighborFinset x, Wx G x u v + 5 * G.degree x + Ax G x := by
  have h4 := L4 G hfree x _ (G.neighborFinset x) rfl
  rw [card_neighborFinset_eq_degree] at h4
  have hpt : ∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x,
      1 + (if Lr G x u v then 1 else 0) ≤ Wx G x u v + (if Fr G x u v then 1 else 0) +
        (if G.Adj u v then 1 else 0) + (if u = v then 1 else 0) := by
    intro u hu v hv
    rw [mem_neighborFinset] at hu hv
    by_cases huv : u = v
    · have hL : ¬ Lr G x u v := fun h => h.1 huv
      rw [if_neg hL, if_pos huv]
      omega
    · by_cases hc0 : (Cx G x u v).card = 0
      · have hW : Wx G x u v = 2 := by simp [Wx, wt, huv, hc0]
        rw [hW]
        split_ifs <;> omega
      · have hL : ¬ Lr G x u v := fun h => hc0 (by rw [h.2]; rfl)
        rw [if_neg hL]
        by_cases hc1 : (Cx G x u v).card = 1
        · have hW : Wx G x u v = 1 := by simp [Wx, wt, huv, hc1]
          rw [hW]
          omega
        · by_cases hadj : G.Adj u v
          · rw [if_pos hadj]
            omega
          · have hF : Fr G x u v := ⟨huv, hu, hv, hadj, by omega⟩
            rw [if_pos hF]
            omega
  have hrow : ∀ u ∈ G.neighborFinset x,
      G.degree x + ((G.neighborFinset x).filter (Lr G x u)).card ≤
        ∑ v ∈ G.neighborFinset x, Wx G x u v + ((G.neighborFinset x).filter (Fr G x u)).card +
          gq G x u + 1 := by
    intro u hu
    have h := sum_le_sum (fun v hv => hpt u hu v hv)
    simp only [sum_add_distrib, sum_ite_eq, hu, if_true, sum_const, smul_eq_mul, mul_one,
      card_neighborFinset_eq_degree] at h
    simp only [← card_filter] at h
    exact h
  have hall := sum_le_sum hrow
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    card_neighborFinset_eq_degree] at hall
  unfold P at h4
  unfold Ax
  rw [sq]
  linarith

/-- (L6) counting. -/
theorem L6a (hfree : L3.Free G) (x : V) :
    ∑ q ∈ G.neighborFinset x, (gq G x q)^2 ≤ 3 * (G.degree x)^2 + Ax G x := by
  have hinner : ∀ p ∈ G.neighborFinset x, ∀ p' ∈ G.neighborFinset x,
      ∑ q ∈ G.neighborFinset x, (if G.Adj q p then 1 else 0) * (if G.Adj q p' then 1 else 0) ≤
        3 + (if p = p' then gq G x p else 0) := by
    intro p hp p' hp'
    by_cases hpp : p = p'
    · subst hpp
      rw [if_pos rfl]
      have h1 : ∑ q ∈ G.neighborFinset x,
          (if G.Adj q p then 1 else 0) * (if G.Adj q p then 1 else 0) ≤ gq G x p := by
        unfold gq
        rw [card_filter]
        refine sum_le_sum (fun q _ => ?_)
        by_cases h : G.Adj q p
        · simp [h, h.symm]
        · simp [h]
      omega
    · rw [if_neg hpp]
      have e : ∑ q ∈ G.neighborFinset x,
          (if G.Adj q p then 1 else 0) * (if G.Adj q p' then 1 else 0) =
          ((G.neighborFinset x).filter (fun q => G.Adj q p ∧ G.Adj q p')).card := by
        rw [card_filter]
        refine sum_congr rfl (fun q _ => ?_)
        by_cases h1 : G.Adj q p <;> by_cases h2 : G.Adj q p' <;> simp [h1, h2]
      rw [e]
      rw [mem_neighborFinset] at hp hp'
      have h3 := L0 G hfree x p p' (G.ne_of_adj hp) (G.ne_of_adj hp') hpp
        ((G.neighborFinset x).filter (fun q => G.Adj q p ∧ G.Adj q p')) (fun q hq => by
        rw [mem_filter, mem_neighborFinset] at hq
        exact ⟨hq.1.symm, hq.2.1, hq.2.2⟩)
      omega
  have e1 : ∀ q, (gq G x q)^2 = ∑ p ∈ G.neighborFinset x, ∑ p' ∈ G.neighborFinset x,
      (if G.Adj q p then 1 else 0) * (if G.Adj q p' then 1 else 0) := by
    intro q
    unfold gq
    rw [sq, card_filter, sum_mul_sum]
  rw [sum_congr rfl (fun q _ => e1 q), sum_comm]
  have e2 : ∀ p ∈ G.neighborFinset x, ∑ q ∈ G.neighborFinset x, ∑ p' ∈ G.neighborFinset x,
      (if G.Adj q p then 1 else 0) * (if G.Adj q p' then 1 else 0) =
      ∑ p' ∈ G.neighborFinset x, ∑ q ∈ G.neighborFinset x,
      (if G.Adj q p then 1 else 0) * (if G.Adj q p' then 1 else 0) := fun p _ => sum_comm
  rw [sum_congr rfl e2]
  refine (sum_le_sum (fun p hp => sum_le_sum (fun p' hp' => hinner p hp p' hp'))).trans ?_
  have e3 : ∀ p ∈ G.neighborFinset x, ∑ p' ∈ G.neighborFinset x,
      (3 + (if p = p' then gq G x p else 0)) = 3 * G.degree x + gq G x p := by
    intro p hp
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, if_pos hp,
      card_neighborFinset_eq_degree]
    ring
  rw [sum_congr rfl e3, sum_add_distrib, sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
  unfold Ax
  apply le_of_eq
  ring

theorem L6c (A d η : ℝ) (hA : 0 ≤ A) (hd : 0 ≤ d) (hη : 0 < η) (hη1 : η ≤ 1)
    (h : A^2 ≤ d * (3 * d^2 + A)) : A ≤ 2 * η * d^2 + (2/η) * d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = d / η := ⟨_, rfl⟩
  have hrη : r * η = d := by
    rw [hr]
    field_simp
  have hr0 : 0 ≤ r := by
    rw [hr]
    positivity
  have hrd : d ≤ r := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hη1)]
  have e : (2/η) * d = 2 * r := by
    rw [hr]
    ring
  rw [e] at hlt
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = η * d^2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    positivity
  have hpr : p * r = d^3 := by
    rw [hp]
    calc η * d^2 * r = d^2 * (r * η) := by ring
      _ = d^3 := by rw [hrη]; ring
  have hlt' : 2 * (p + r) < A := by
    rw [hp]
    linarith
  have hB : 4 * d^3 ≤ (p + r)^2 := by nlinarith [sq_nonneg (p - r)]
  have hA2 : (2 * (p + r))^2 < A^2 := pow_lt_pow_left₀ hlt' (by positivity) (by norm_num)
  have hAd : A * d ≤ A * (A/2) := mul_le_mul_of_nonneg_left (by linarith) hA
  have hd3 : 0 ≤ d^3 := by positivity
  nlinarith

/-- (L7) double counting of light pairs and pairs of codegree two. -/
theorem L7 : ∑ x, ∑ u ∈ G.neighborFinset x, ∑ v ∈ G.neighborFinset x, Wx G x u v ≤
    2 * (Fintype.card V)^2 := by
  have hN : ∀ (x : V) (f : V → ℕ), ∑ u ∈ G.neighborFinset x, f u =
      ∑ u, if G.Adj x u then f u else 0 := by
    intro x f
    rw [← sum_filter]
    congr 1
    ext z
    simp
  have e1 : ∀ x, ∑ u ∈ G.neighborFinset x, ∑ v ∈ G.neighborFinset x, Wx G x u v =
      ∑ u, ∑ v, if G.Adj x u ∧ G.Adj x v then Wx G x u v else 0 := by
    intro x
    rw [hN]
    refine sum_congr rfl (fun u _ => ?_)
    rw [hN]
    by_cases h : G.Adj x u
    · simp [h]
    · simp [h]
  rw [sum_congr rfl (fun x _ => e1 x), sum_comm]
  have e2 : ∀ u, ∑ x, ∑ v, (if G.Adj x u ∧ G.Adj x v then Wx G x u v else 0) =
      ∑ v, ∑ x, (if G.Adj x u ∧ G.Adj x v then Wx G x u v else 0) := by
    intro u
    rw [sum_comm]
  rw [sum_congr rfl (fun u _ => e2 u)]
  have key : ∀ u v, ∑ x, (if G.Adj x u ∧ G.Adj x v then Wx G x u v else 0) ≤ 2 := by
    intro u v
    by_cases huv : u = v
    · refine le_trans (le_of_eq (sum_eq_zero (fun x _ => ?_))) (by norm_num)
      simp [Wx, huv]
    · rw [← sum_filter]
      have hc : ∀ x ∈ univ.filter (fun x => G.Adj x u ∧ G.Adj x v), Wx G x u v =
          wt ((univ.filter (fun x => G.Adj x u ∧ G.Adj x v)).card - 1) := by
        intro x hx
        unfold Wx Cx
        rw [if_pos huv, card_erase_of_mem hx]
      rw [sum_congr rfl hc, sum_const, smul_eq_mul]
      generalize (univ.filter (fun x => G.Adj x u ∧ G.Adj x v)).card = c
      unfold wt
      split_ifs <;> omega
  calc ∑ u : V, ∑ v : V, ∑ x, (if G.Adj x u ∧ G.Adj x v then Wx G x u v else 0)
      ≤ ∑ u : V, ∑ v : V, 2 := sum_le_sum (fun u _ => sum_le_sum (fun v _ => key u v))
    _ = 2 * (Fintype.card V)^2 := by
        simp only [sum_const, card_univ, smul_eq_mul]
        ring

/-- (L8) the global inequality. -/
theorem global (hfree : L3.Free G) (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1/2) :
    (1 - 2*η) * (∑ x, (G.degree x : ℝ))^2 ≤ 2 * (Fintype.card V : ℝ)^3 +
      (5 + 2/η) * (Fintype.card V : ℝ) * ∑ x, (G.degree x : ℝ) := by
  have hnat : ∑ x, (G.degree x)^2 ≤
      2 * (Fintype.card V)^2 + 5 * ∑ x, G.degree x + ∑ x, Ax G x := by
    have h := sum_le_sum (fun x (_ : x ∈ univ) => L5 G hfree x)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h
    have h7 := L7 G
    omega
  have hreal : ∑ x, (G.degree x : ℝ)^2 ≤ 2 * (Fintype.card V : ℝ)^2 +
      5 * ∑ x, (G.degree x : ℝ) + ∑ x, (Ax G x : ℝ) := by
    exact_mod_cast hnat
  have hA : ∀ x, (Ax G x : ℝ) ≤ 2 * η * (G.degree x : ℝ)^2 + (2/η) * (G.degree x : ℝ) := by
    intro x
    have h1 : (Ax G x : ℝ)^2 ≤
        (G.degree x : ℝ) * ∑ q ∈ G.neighborFinset x, (gq G x q : ℝ)^2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset x)
        (f := fun q => (gq G x q : ℝ))
      rw [card_neighborFinset_eq_degree] at h
      unfold Ax
      push_cast
      exact h
    have h2 : ∑ q ∈ G.neighborFinset x, (gq G x q : ℝ)^2 ≤
        3 * (G.degree x : ℝ)^2 + (Ax G x : ℝ) := by
      exact_mod_cast L6a G hfree x
    refine L6c _ _ η (Nat.cast_nonneg _) (Nat.cast_nonneg _) hη (by linarith) ?_
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hAs : ∑ x, (Ax G x : ℝ) ≤
      2 * η * ∑ x, (G.degree x : ℝ)^2 + (2/η) * ∑ x, (G.degree x : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun x _ => hA x)
  have hcs : (∑ x, (G.degree x : ℝ))^2 ≤
      ((univ : Finset V).card : ℝ) * ∑ x, (G.degree x:ℝ)^2 := sq_sum_le_card_mul_sum_sq
  rw [card_univ] at hcs
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ x, (G.degree x : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ x, (G.degree x : ℝ)^2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card V : ℝ) := ⟨_, rfl⟩
  rw [← hD, ← hQ, ← hn] at hcs
  rw [← hD, ← hQ] at hAs
  rw [← hD, ← hQ, ← hn] at hreal
  rw [← hD, ← hn]
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  have h3 : (1 - 2*η) * Q ≤ 2 * n^2 + (5 + 2/η) * D := by linarith
  calc (1 - 2*η) * D^2 ≤ (1 - 2*η) * (n * Q) := mul_le_mul_of_nonneg_left hcs (by linarith)
    _ = n * ((1 - 2*η) * Q) := by ring
    _ ≤ n * (2 * n^2 + (5 + 2/η) * D) := mul_le_mul_of_nonneg_left h3 hn0
    _ = 2 * n^3 + (5 + 2/η) * n * D := by ring

theorem quad2 (D a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : D^2 ≤ a^2 + b * D) : D ≤ a + b := by
  by_contra hlt
  push Not at hlt
  have h1 : 0 < D - a - b := by linarith
  have h2 : 0 < D := by linarith
  have h3 : 0 ≤ D - a := by linarith
  nlinarith [mul_pos h1 h2, mul_nonneg ha h3]

theorem final (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n L3 : ℝ) ≤
      (1+ε)*(Real.sqrt 2/2)*(n:ℝ)^(3/2:ℝ) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + ε/2 := ⟨_, rfl⟩
  have ht1 : 1 < t := by
    rw [ht]
    linarith
  have ht0 : 0 < t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - 1/t^2)/2 := ⟨_, rfl⟩
  have ht2 : 1 < t^2 := by nlinarith
  have hinv : 1/t^2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact ht2
  have hinv0 : 0 < 1/t^2 := by positivity
  have hη0 : 0 < η := by
    rw [hη]
    linarith
  have hη2 : η ≤ 1/2 := by
    rw [hη]
    linarith
  have h12 : 1 - 2*η = 1/t^2 := by
    rw [hη]
    ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 5 + 2/η := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * K * t^2 / ε := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈C^2⌉₊] with n hn1 hn2
  have npos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  have hn2' : C^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  obtain ⟨m, hme⟩ : ∃ m : ℝ, m = (n:ℝ)^(1/2:ℝ) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hme]
    exact Real.rpow_nonneg npos.le _
  have hm2 : m^2 = (n:ℝ) := by
    rw [hme, ← Real.rpow_natCast, ← Real.rpow_mul npos.le,
      show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hm3 : (n:ℝ)^(3/2:ℝ) = m^3 := by
    rw [hme, ← Real.rpow_natCast, ← Real.rpow_mul npos.le,
      show (1/2:ℝ) * ((3:ℕ):ℝ) = 3/2 by norm_num]
  have hCm : C ≤ m := by
    by_contra h
    push Not at h
    have h2 : m^2 < C^2 := pow_lt_pow_left₀ h hm0 (by norm_num)
    linarith
  have hKm : K * t^2 ≤ (ε/2) * m := by
    have h1 : C * ε = 2 * K * t^2 := by
      rw [hC]
      field_simp
    have h2 := mul_le_mul_of_nonneg_right hCm hε.le
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs2 : s^2 = 2 := by
    rw [hs]
    exact Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ s := by nlinarith
  rw [hm3, ← hs]
  have key : ∀ G : SimpleGraph (Fin n), L3.Free G →
      (∑ x, (G.degree x : ℝ)) ≤ (1+ε) * s * m^3 := by
    intro G hfree
    have h := global G hfree η hη0 hη2
    rw [h12, ← hK] at h
    simp only [Fintype.card_fin] at h
    rw [← hm2] at h
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ x, (G.degree x : ℝ) := ⟨_, rfl⟩
    rw [← hD] at h ⊢
    have h' : D^2 ≤ (t * s * m^3)^2 + (K * t^2 * m^2) * D := by
      have h6 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
      have e1 : t^2 * (1/t^2 * D^2) = D^2 := by field_simp
      have e2 : t^2 * (2 * (m^2)^3 + K * m^2 * D) =
          (t * s * m^3)^2 + (K * t^2 * m^2) * D := by
        linear_combination (-(t^2 * m^6)) * hs2
      rw [e1, e2] at h6
      exact h6
    have hq := quad2 D (t * s * m^3) (K * t^2 * m^2) (by positivity) (by positivity) h'
    have h5 : K * t^2 * m^2 ≤ (ε/2) * s * m^3 := by
      have a1 : K * t^2 * m^2 ≤ (ε/2) * m * m^2 :=
        mul_le_mul_of_nonneg_right hKm (by positivity)
      have a2 : (ε/2) * m * m^2 ≤ (ε/2) * m * m^2 * s :=
        le_mul_of_one_le_right (by positivity) hs1
      have a3 : (ε/2) * m * m^2 * s = (ε/2) * s * m^3 := by ring
      linarith
    rw [ht] at hq h5
    linarith
  have hnn : (0:ℝ) ≤ (1+ε)*(s/2)*m^3 := by positivity
  have main := (extremalNumber_le_iff_of_nonneg (V := Fin n) L3 hnn).mpr (by
    intro G _ hG
    have h1 : (∑ x, (G.degree x : ℝ)) ≤ (1+ε) * s * m^3 := by
      convert key G hG
    have h3 := G.sum_degrees_eq_twice_card_edges
    have h2 : (∑ x, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast h3
    linarith)
  simpa using main

end E713L

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 :=
  fun ε hε => E713L.final ε hε

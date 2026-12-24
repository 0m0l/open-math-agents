import OMAReductions.R_Erdos552_erdos_552_parts_ii_R1

open SimpleGraph Finset Projectivization Configuration

private def RS (m : ℕ) : Set ℕ :=
  {N | ∀ C : SimpleGraph (Fin N), (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin m)).IsContained Cᶜ}

private lemma c4_of_two {V : Type*} (G : SimpleGraph V) {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : (cycleGraph 4).IsContained G := by
  let F : Fin 4 → V := ![a, x, b, y]
  have h1 := G.ne_of_adj hax; have h2 := G.ne_of_adj hay; have h3 := G.ne_of_adj hbx; have h4 := G.ne_of_adj hby
  refine ⟨⟨⟨F, fun {i j} h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) |
      (simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
       first | exact hax | exact hax.symm | exact hbx | exact hbx.symm | exact hay | exact hay.symm | exact hby | exact hby.symm)⟩,
    fun i j h => by
      fin_cases i <;> fin_cases j <;> simp [F] at h ⊢ <;>
        first | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm | exact h3 h | exact h3 h.symm | exact h4 h | exact h4 h.symm | exact hab h | exact hab h.symm | exact hxy h | exact hxy h.symm⟩⟩

private lemma star_of_deg {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] {m : ℕ} {v : Fin N} (hv : m ≤ Hᶜ.degree v) :
    (completeBipartiteGraph (Fin 1) (Fin m)).IsContained Hᶜ := by
  classical
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hv; let g := t.orderEmbOfFin htc
  have hg (j : Fin m) : Hᶜ.Adj v (g j) := (mem_neighborFinset ..).1 (ht (t.orderEmbOfFin_mem htc j))
  refine ⟨⟨⟨Sum.elim (fun _ => v) g, fun {x y} h => ?_⟩, ?_⟩⟩
  · rcases x with i | i <;> rcases y with j | j
    · simp [completeBipartiteGraph] at h
    · exact hg j
    · exact (hg i).symm
    · simp [completeBipartiteGraph] at h
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · dsimp at h; exact absurd (h ▸ hg j) (Hᶜ.loopless.irrefl v)
    · dsimp at h; exact absurd (h.symm ▸ hg i) (Hᶜ.loopless.irrefl v)
    · exact congrArg Sum.inr (g.injective h)

private lemma deg_of_star {N m : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (h : (completeBipartiteGraph (Fin 1) (Fin m)).IsContained Hᶜ) : ∃ v, m ≤ Hᶜ.degree v := by
  classical
  obtain ⟨φ⟩ := h; refine ⟨φ (Sum.inl 0), ?_⟩
  have hsub : (univ.image fun j : Fin m => φ (Sum.inr j)) ⊆ Hᶜ.neighborFinset (φ (Sum.inl 0)) := fun x hx => by
    obtain ⟨j, _, rfl⟩ := mem_image.1 hx; exact (mem_neighborFinset ..).2 (φ.toHom.map_adj (by simp [completeBipartiteGraph]))
  have hc : (univ.image fun j : Fin m => φ (Sum.inr j)).card = m := by
    rw [card_image_of_injective (f := fun j : Fin m => φ (Sum.inr j)) univ fun _ _ h => Sum.inr_injective (φ.injective h)]; simp
  exact hc.symm.trans_le (card_le_card hsub)

private lemma upper_mem {p : ℕ} (hp : p.Prime) : p ^ 2 + p + 1 ∈ RS (p ^ 2) := by
  classical
  have hp2 := hp.two_le; have hq1 : 4 ≤ p ^ 2 := by nlinarith
  let N := p ^ 2 + p + 1
  intro C; by_contra hcon; obtain ⟨h4, hS⟩ := not_or.1 hcon
  have hdeg (v : Fin N) : p + 1 ≤ C.degree v := by
    have h1 : Cᶜ.degree v ≤ p ^ 2 - 1 := by by_contra h; exact hS (star_of_deg C (by omega : p ^ 2 ≤ Cᶜ.degree v))
    have h2 := degree_compl C (v := v); have h3 := C.degree_lt_card_verts v; simp only [Fintype.card_fin] at h2 h3; omega
  have hdisj : ((univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun v => (C.neighborFinset v).powersetCard 2 := by
    intro v _ w _ hvw; rw [Function.onFun, Finset.disjoint_left]; intro s hs hs'
    rw [mem_powersetCard] at hs hs'; obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs.2
    exact h4 (c4_of_two C hab hvw ((mem_neighborFinset ..).1 (hs.1 (by simp))).symm ((mem_neighborFinset ..).1 (hs.1 (by simp))).symm
      ((mem_neighborFinset ..).1 (hs'.1 (by simp))).symm ((mem_neighborFinset ..).1 (hs'.1 (by simp))).symm)
  have hsub : (univ.biUnion fun v => (C.neighborFinset v).powersetCard 2) ⊆ (univ.powersetCard 2 : Finset (Finset (Fin N))) :=
    fun s hs => by obtain ⟨v, _, hv⟩ := mem_biUnion.1 hs; exact mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hv).2⟩
  have hup : ∑ v, (C.degree v).choose 2 ≤ N.choose 2 := by
    have := card_le_card hsub; rwa [card_biUnion hdisj, card_powersetCard, card_univ, Fintype.card_fin,
      show ∑ v, ((C.neighborFinset v).powersetCard 2).card = ∑ v, (C.degree v).choose 2 by simp [card_powersetCard]] at this
  have h2c : ∀ n, 2 * n.choose 2 = n * (n - 1) := fun n => by
    induction n with | zero => simp | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; cases k with | zero => simp | succ j => simp only [Nat.add_sub_cancel] at ih ⊢; rw [mul_add, ih]; ring
  have hid : N.choose 2 = N * (p + 1).choose 2 := by
    have hA := h2c (p + 1); have hB := h2c N; rw [show p + 1 - 1 = p by omega] at hA; rw [show N - 1 = p ^ 2 + p by omega] at hB
    have : 2 * N.choose 2 = 2 * (N * (p + 1).choose 2) := by rw [hB, mul_left_comm, hA]; dsimp [N]; ring
    omega
  have hle : ∀ v ∈ (univ : Finset (Fin N)), (p + 1).choose 2 ≤ (C.degree v).choose 2 := fun v _ => Nat.choose_le_choose 2 (hdeg v)
  have hlow : N * (p + 1).choose 2 ≤ ∑ v, (C.degree v).choose 2 := by simpa using sum_le_sum hle
  have hreg (v : Fin N) : C.degree v = p + 1 := by
    have heq := (sum_eq_sum_iff_of_le hle).1 (le_antisymm (by simpa using hlow) (by simpa [← hid] using hup)) v (mem_univ v)
    by_contra hne; have h3 := Nat.choose_le_choose 2 (show p + 2 ≤ C.degree v by have := hdeg v; omega)
    have h4' : (p + 2).choose 2 = (p + 1).choose 1 + (p + 1).choose 2 := Nat.choose_succ_succ (p + 1) 1
    rw [Nat.choose_one_right] at h4'; omega
  have heqU := eq_of_subset_of_card_le hsub (by
    rw [card_biUnion hdisj, card_powersetCard, card_univ, Fintype.card_fin]
    simpa [card_powersetCard, hid] using hlow)
  have hone (u w : Fin N) (huw : u ≠ w) : ((C.neighborFinset u).filter (C.Adj · w)).card = 1 := by
    have hm : ({u, w} : Finset (Fin N)) ∈ univ.biUnion fun v => (C.neighborFinset v).powersetCard 2 :=
      heqU.symm ▸ mem_powersetCard.2 ⟨subset_univ _, card_pair huw⟩
    obtain ⟨x, _, hx⟩ := mem_biUnion.1 hm; rw [mem_powersetCard] at hx
    have hux : C.Adj u x := ((mem_neighborFinset ..).1 (hx.1 (by simp))).symm
    have hwx : C.Adj w x := ((mem_neighborFinset ..).1 (hx.1 (by simp))).symm
    exact card_eq_one.2 ⟨x, by ext y; simp only [mem_filter, mem_neighborFinset, mem_singleton]; exact
      ⟨fun ⟨huy, hyw⟩ => by by_contra hyx; exact h4 (c4_of_two C huw hyx huy hyw.symm hux hwx), fun h => h ▸ ⟨hux, hwx.symm⟩⟩⟩
  have := Fact.mk hp
  have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).2 dvd_rfl
  have hd1 : ((p + 1 : ℕ) : ZMod p) = 1 := by push_cast; rw [hp0, zero_add]
  have hAA : C.adjMatrix (ZMod p) * C.adjMatrix (ZMod p) = Matrix.of fun _ _ => 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [adjMatrix_mul_self_apply_self, hreg]; simp [hd1]
    · rw [adjMatrix_mul_apply]; simp only [adjMatrix_apply]; rw [sum_boole, hone i j hij]; simp
  have hAJ : C.adjMatrix (ZMod p) * (Matrix.of fun _ _ => (1 : ZMod p)) = Matrix.of fun _ _ => 1 := by
    ext i j; rw [adjMatrix_mul_apply]; simp only [Matrix.of_apply, sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, hreg, hd1]
  have hpow : ∀ k, C.adjMatrix (ZMod p) ^ (k + 2) = Matrix.of fun _ _ => 1 := by
    intro k; induction k with
    | zero => rw [zero_add, pow_two (C.adjMatrix (ZMod p)), hAA]
    | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ' (C.adjMatrix (ZMod p)), ih, hAJ]
  have htr : Matrix.trace (C.adjMatrix (ZMod p) ^ p) = 0 := by rw [ZMod.trace_pow_card, trace_adjMatrix, zero_pow hp.ne_zero]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have hAp := hpow k; rw [← hk] at hAp
  rw [hAp, show Matrix.trace (Matrix.of fun _ _ => (1 : ZMod p) : Matrix (Fin N) (Fin N) (ZMod p)) = N by simp [Matrix.trace]] at htr
  dsimp [N] at htr; push_cast at htr; rw [hp0] at htr; simp at htr

private lemma lower_not_mem {p : ℕ} (hp : p.Prime) : p ^ 2 + p ∉ RS (p ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have hp2 := hp.two_le
  let P := Projectivization (ZMod p) (Fin 3 → ZMod p); let _ : Fintype P := Fintype.ofFinite P
  have hcardP : Fintype.card P = p ^ 2 + p + 1 := by
    rw [← Nat.card_eq_fintype_card, card_of_finrank (ZMod p) (Fin 3 → ZMod p) (Module.finrank_fin_fun (ZMod p)), Nat.card_zmod]
    simp [sum_range_succ]; ring
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hne : (![a, b, 1] : Fin 3 → ZMod p) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  let v0 : P := mk (ZMod p) ![a, b, 1] hne
  have hv0 : v0.orthogonal v0 := by
    rw [orthogonal_mk]; simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
    linear_combination hab
  let s : Finset P := univ.erase v0
  have hs : s.card = p ^ 2 + p := by rw [card_erase_of_mem (mem_univ v0), card_univ, hcardP]; omega
  let eqv := s.equivFinOfCardEq hs; let ι (i : Fin (p ^ 2 + p)) : P := (eqv.symm i).1
  have hιinj : Function.Injective ι := fun _ _ h => eqv.symm.injective (Subtype.val_injective h)
  have hιv0 (i : Fin (p ^ 2 + p)) : ι i ≠ v0 := (mem_erase.1 (eqv.symm i).2).1
  let G : SimpleGraph (Fin (p ^ 2 + p)) := fromRel fun i j => (ι i).orthogonal (ι j)
  have hGadj {i j} (h : G.Adj i j) : (ι i).orthogonal (ι j) := h.2.elim id orthogonal_comm.1
  intro hmem; rcases hmem G with h4 | hS
  · obtain ⟨φ⟩ := h4
    rcases ofField.eq_or_eq_of_orthogonal (hGadj (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)))
      (hGadj (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1)))
      (hGadj (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3)))
      (hGadj (φ.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))) with h | h <;> exact absurd (φ.injective (hιinj h)) (by decide)
  · obtain ⟨i, hv⟩ := deg_of_star G hS
    set x := ι i; let T : Finset P := univ.filter fun z : P => z.orthogonal x
    have hT : T.card = p + 1 := by
      have h1 := ProjectivePlane.card_points P P; rw [hcardP] at h1
      have h2 := ProjectivePlane.pointCount_eq P x; set o := ProjectivePlane.order P P
      have ho : o = p := by
        rcases lt_trichotomy o p with h | h | h
        · have := Nat.pow_lt_pow_left h (by norm_num : 2 ≠ 0); omega
        · exact h
        · have := Nat.pow_lt_pow_left h (by norm_num : 2 ≠ 0); omega
      rw [ho] at h2; rw [← h2, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1
    have hT' : p ≤ ((T.erase x).erase v0).card := by
      by_cases hxx : x.orthogonal x
      · have hv0T : v0 ∉ T.erase x := fun h => by
          simp only [T, mem_erase, mem_filter, mem_univ, true_and] at h
          rcases ofField.eq_or_eq_of_orthogonal hxx h.2 (orthogonal_comm.1 h.2) hv0 with h' | h' <;> exact hιv0 i h'
        rw [erase_eq_of_notMem hv0T, card_erase_of_mem (by simp [T, hxx]), hT]; omega
      · rw [erase_eq_of_notMem (by simp [T, hxx] : x ∉ T)]; have := pred_card_le_card_erase (s := T) (a := v0); omega
    have hsub : (T.erase x).erase v0 ⊆ (G.neighborFinset i).image ι := fun z hz => by
      simp only [T, mem_erase, mem_filter, mem_univ, true_and] at hz
      refine mem_image.2 ⟨eqv ⟨z, by simp [s, hz.1]⟩, (mem_neighborFinset ..).2 ⟨fun hij => hz.2.1 (by simp [x, ι, hij]), Or.inr (by simpa [x, ι] using hz.2.2)⟩, by simp [ι]⟩
    have hdeg := card_le_card hsub; rw [card_image_of_injective _ hιinj, card_neighborFinset_eq_degree] at hdeg
    have h2 := degree_compl G (v := i); simp only [Fintype.card_fin] at h2; have : 4 ≤ p ^ 2 := by nlinarith
    have : p ≤ G.degree i := hT'.trans hdeg; omega

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R1.H1 := by
  classical
  intro p hp; show sInf (RS (p ^ 2)) = p ^ 2 + p + 1
  refine le_antisymm (Nat.sInf_le (upper_mem hp)) (le_csInf ⟨_, upper_mem hp⟩ fun N hN => by_contra fun hlt => lower_not_mem hp fun C => ?_)
  let e : Fin N ↪ Fin (p ^ 2 + p) := Fin.castLEEmb (by omega)
  rcases hN (C.comap e) with h4 | hS
  · exact Or.inl (h4.trans ⟨⟨⟨e, fun hab => hab⟩, e.injective⟩⟩)
  · obtain ⟨v, hv⟩ := deg_of_star (C.comap e) hS
    have hle : (C.comap e)ᶜ.degree v ≤ Cᶜ.degree (e v) := by
      have hsub : ((C.comap e)ᶜ.neighborFinset v).map e ⊆ Cᶜ.neighborFinset (e v) := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := mem_map.1 hx; rw [mem_neighborFinset, compl_adj, comap_adj] at hy
        exact (mem_neighborFinset ..).2 ⟨fun h => hy.1 (e.injective h), hy.2⟩
      have := card_le_card hsub; rwa [card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at this
    exact Or.inr (star_of_deg C (hv.trans hle))

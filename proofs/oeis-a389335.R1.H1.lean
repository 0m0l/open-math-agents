import OMAReductions.R_oeis_a389335_R1

-- Step oeis-a389335.R1.H1: hypothesis H1 of reduction oeis-a389335.R1
-- Credit: @mjkang-estrella
-- H1 := ForcesMonoCycle 4 13

open SimpleGraph SimpleGraph.Walk

def oma395N (c : Sym2 (Fin 13) → Fin 3) (i : Fin 3) (v : Fin 13) : Finset (Fin 13) :=
  Finset.univ.filter (fun u => u ≠ v ∧ c s(v, u) = i)

lemma oma395_mem {c : Sym2 (Fin 13) → Fin 3} {i : Fin 3} {v u : Fin 13} :
    u ∈ oma395N c i v ↔ u ≠ v ∧ c s(v, u) = i := by
  simp [oma395N]

lemma oma395_symm {c : Sym2 (Fin 13) → Fin 3} {i : Fin 3} {a b : Fin 13} :
    a ∈ oma395N c i b ↔ b ∈ oma395N c i a := by
  rw [oma395_mem, oma395_mem]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Ne.symm h1, by rw [Sym2.eq_swap]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Ne.symm h1, by rw [Sym2.eq_swap]; exact h2⟩

lemma oma395_deg_sum {c : Sym2 (Fin 13) → Fin 3} (v : Fin 13) :
    (oma395N c 0 v).card + (oma395N c 1 v).card + (oma395N c 2 v).card = 12 := by
  have hcol : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hdisj : ∀ i j : Fin 3, i ≠ j →
      Disjoint (oma395N c i v) (oma395N c j v) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    rw [oma395_mem] at hu0 hu1
    exact hij (hu0.2.symm.trans hu1.2)
  have hunion : oma395N c 0 v ∪ oma395N c 1 v ∪ oma395N c 2 v = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, oma395_mem]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
    · intro h
      rcases hcol (c s(v, u)) with h0 | h0 | h0
      · exact Or.inl (Or.inl ⟨h, h0⟩)
      · exact Or.inl (Or.inr ⟨h, h0⟩)
      · exact Or.inr ⟨h, h0⟩
  have hcard : (Finset.univ.erase v).card = 12 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact hdisj 0 1 (by decide)
  · rw [Finset.disjoint_union_left]
    exact ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩

lemma oma395_quad_aux : ∀ a ∈ Finset.range 13, ∀ b ∈ Finset.range 13,
    ∀ c ∈ Finset.range 13, a + b + c = 12 →
    36 ≤ a * (a - 1) + b * (b - 1) + c * (c - 1) ∧
    (a * (a - 1) + b * (b - 1) + c * (c - 1) = 36 → a = 4 ∧ b = 4 ∧ c = 4) := by
  decide

lemma oma395_double_count {N : Fin 13 → Finset (Fin 13)}
    (hsymm : ∀ a b, a ∈ N b ↔ b ∈ N a) :
    ∑ v, (N v).card * ((N v).card - 1) =
      ∑ x, ∑ y ∈ Finset.univ.erase x, (N x ∩ N y).card := by
  have h1 : (Finset.univ.sigma fun v => (N v).sigma fun x => (N v).erase x).card =
      ∑ v, (N v).card * ((N v).card - 1) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_sigma]
    trans (∑ x ∈ N v, ((N v).card - 1))
    · apply Finset.sum_congr rfl
      intro x hx
      exact Finset.card_erase_of_mem hx
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (Finset.univ.sigma fun x => (Finset.univ.erase x).sigma fun y => (N x ∩ N y)).card =
      ∑ x, ∑ y ∈ Finset.univ.erase x, (N x ∩ N y).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_sigma]
  have hbij : (Finset.univ.sigma fun v => (N v).sigma fun x => (N v).erase x).card =
      (Finset.univ.sigma fun x => (Finset.univ.erase x).sigma fun y => (N x ∩ N y)).card := by
    refine Finset.card_bij
      (fun (a : Σ v : Fin 13, Σ x : Fin 13, Fin 13) _ =>
        (⟨a.2.1, a.2.2, a.1⟩ : Σ x : Fin 13, Σ y : Fin 13, Fin 13)) ?_ ?_ ?_
    · intro a ha
      obtain ⟨v, x, y⟩ := a
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨hx, hy⟩ := ha
      rw [Finset.mem_erase] at hy
      refine ⟨Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ y⟩, ?_⟩
      exact Finset.mem_inter.mpr ⟨(hsymm x v).mp hx, (hsymm y v).mp hy.2⟩
    · intro a₁ _ a₂ _ heq
      obtain ⟨v1, x1, y1⟩ := a₁
      obtain ⟨v2, x2, y2⟩ := a₂
      have h1' : x1 = x2 := congrArg (fun a => a.1) heq
      have h2' : y1 = y2 := congrArg (fun a => a.2.1) heq
      have h3' : v1 = v2 := congrArg (fun a => a.2.2) heq
      subst h1'; subst h2'; subst h3'
      rfl
    · intro b hb
      obtain ⟨x, y, v⟩ := b
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hb
      obtain ⟨hy, hv⟩ := hb
      rw [Finset.mem_erase] at hy
      rw [Finset.mem_inter] at hv
      refine ⟨⟨v, x, y⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      exact ⟨(hsymm x v).mpr hv.1,
        Finset.mem_erase.mpr ⟨hy.1, (hsymm y v).mpr hv.2⟩⟩
  rw [← h1, ← h2]
  exact hbij

lemma oma395_three_dvd {O : Finset (Fin 13 × Fin 13 × Fin 13)}
    (hrot : ∀ t ∈ O, (t.2.1, t.2.2, t.1) ∈ O)
    (hfix : ∀ t ∈ O, t.2.1 ≠ t.1) : 3 ∣ O.card := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let σ : Equiv.Perm {t // t ∈ O} :=
    { toFun := fun t => ⟨(t.1.2.1, t.1.2.2, t.1.1), hrot t.1 t.2⟩
      invFun := fun t => ⟨(t.1.2.2, t.1.1, t.1.2.1), by
        have h1 := hrot t.1 t.2
        have h2 := hrot _ h1
        exact h2⟩
      left_inv := fun t => rfl
      right_inv := fun t => rfl }
  have hpow : σ ^ 3 ^ 1 = 1 := by
    apply Equiv.Perm.ext
    intro t
    obtain ⟨⟨x, y, z⟩, ht⟩ := t
    rfl
  by_contra hdiv
  have hcard : Fintype.card {t // t ∈ O} = O.card := Fintype.card_coe O
  obtain ⟨t, htfix⟩ := Equiv.Perm.exists_fixed_point_of_prime (σ := σ) (p := 3) (n := 1)
    (by rwa [hcard]) hpow
  have h1 : t.1.2.1 = t.1.1 := congrArg (fun s : {t // t ∈ O} => s.1.1) htfix
  exact (hfix t.1 t.2) h1

theorem OMA.solution : OMA.R_oeis_a389335_R1.H1 := by
  intro c
  by_contra hcon
  have hno : ∀ (i : Fin 3) (v : Fin 13) (w : (⊤ : SimpleGraph (Fin 13)).Walk v v),
      w.IsCycle → w.length = 4 → (∀ e ∈ w.edges, c e = i) → False :=
    fun i v w hc hl hm => hcon ⟨i, v, w, hc, hl, hm⟩
  have hA : ∀ (i : Fin 3) (u v : Fin 13), u ≠ v →
      (oma395N c i u ∩ oma395N c i v).card ≤ 1 := by
    intro i u v huv
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hxu, hux⟩ := oma395_mem.mp (Finset.mem_inter.mp hx).1
    obtain ⟨hxv, hvx⟩ := oma395_mem.mp (Finset.mem_inter.mp hx).2
    obtain ⟨hyu, huy⟩ := oma395_mem.mp (Finset.mem_inter.mp hy).1
    obtain ⟨hyv, hvy⟩ := oma395_mem.mp (Finset.mem_inter.mp hy).2
    refine hno i u
      (cons ((top_adj u x).mpr (Ne.symm hxu))
        (cons ((top_adj x v).mpr hxv)
          (cons ((top_adj v y).mpr (Ne.symm hyv))
            (cons ((top_adj y u).mpr hyu) nil)))) ?_ ?_ ?_
    · rw [cons_isCycle_iff]
      constructor
      · rw [isPath_def]
        simp only [support_cons, support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          not_or, not_false_eq_true, and_true, List.nodup_nil]
        refine ⟨⟨hxv, hxy, hxu⟩, ?_, hyu⟩
        exact ⟨Ne.symm hyv, Ne.symm huv⟩
      · simp only [edges_cons, edges_nil, List.mem_cons, List.not_mem_nil, not_or,
          not_false_eq_true, and_true]
        refine ⟨?_, ?_, ?_⟩ <;>
          · intro he
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · simp
    · intro e he
      simp only [edges_cons, edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hux
      · rw [Sym2.eq_swap]; exact hvx
      · exact hvy
      · rw [Sym2.eq_swap]; exact huy
  have herase : ∀ x : Fin 13, (Finset.univ.erase x).card = 12 := by
    intro x
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hdc : ∀ i : Fin 3, ∑ v, (oma395N c i v).card * ((oma395N c i v).card - 1) =
      ∑ x, ∑ y ∈ Finset.univ.erase x, (oma395N c i x ∩ oma395N c i y).card :=
    fun i => oma395_double_count (fun a b => oma395_symm)
  have hupper : ∀ i : Fin 3,
      ∑ v, (oma395N c i v).card * ((oma395N c i v).card - 1) ≤ 156 := by
    intro i
    rw [hdc i]
    calc ∑ x, ∑ y ∈ Finset.univ.erase x, (oma395N c i x ∩ oma395N c i y).card
        ≤ ∑ x, ∑ _y ∈ Finset.univ.erase x, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y hy
          exact hA i x y (Ne.symm (Finset.mem_erase.mp hy).1)
      _ = 156 := by
          have h1 : ∀ x : Fin 13, (∑ _y ∈ Finset.univ.erase x, (1 : ℕ)) = 12 := by
            intro x
            rw [Finset.sum_const, herase x, smul_eq_mul, mul_one]
          rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
  have hlower : ∀ v : Fin 13, 36 ≤
      (oma395N c 0 v).card * ((oma395N c 0 v).card - 1) +
      (oma395N c 1 v).card * ((oma395N c 1 v).card - 1) +
      (oma395N c 2 v).card * ((oma395N c 2 v).card - 1) := by
    intro v
    have hdeg := oma395_deg_sum (c := c) v
    exact (oma395_quad_aux _ (Finset.mem_range.mpr (by omega))
      _ (Finset.mem_range.mpr (by omega)) _ (Finset.mem_range.mpr (by omega)) hdeg).1
  have htot_le : ∑ v, ∑ i, (oma395N c i v).card * ((oma395N c i v).card - 1) ≤ 468 := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ v, (oma395N c i v).card * ((oma395N c i v).card - 1)
        ≤ ∑ _i : Fin 3, (156 : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          exact hupper i
      _ = 468 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htot_ge : 468 ≤ ∑ v, ∑ i, (oma395N c i v).card * ((oma395N c i v).card - 1) := by
    calc (468 : ℕ) = ∑ _v : Fin 13, (36 : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v, ∑ i, (oma395N c i v).card * ((oma395N c i v).card - 1) := by
          apply Finset.sum_le_sum
          intro v _
          rw [Fin.sum_univ_three]
          exact hlower v
  have htot : ∑ v, ∑ i, (oma395N c i v).card * ((oma395N c i v).card - 1) = 468 :=
    le_antisymm htot_le htot_ge
  have hsum36 : (∑ _v : Fin 13, (36 : ℕ)) =
      ∑ v, ∑ i, (oma395N c i v).card * ((oma395N c i v).card - 1) := by
    rw [htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hperv : ∀ v : Fin 13,
      ∑ i, (oma395N c i v).card * ((oma395N c i v).card - 1) = 36 := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun _v : Fin 13 => 36)
      (g := fun v => ∑ i, (oma395N c i v).card * ((oma395N c i v).card - 1))
      (fun v _ => by rw [Fin.sum_univ_three]; exact hlower v)).mp hsum36
    intro v
    exact (h v (Finset.mem_univ v)).symm
  have hdeg4 : ∀ (i : Fin 3) (v : Fin 13), (oma395N c i v).card = 4 := by
    intro i v
    have hdeg := oma395_deg_sum (c := c) v
    have hv36 := hperv v
    rw [Fin.sum_univ_three] at hv36
    obtain ⟨h0, h1, h2⟩ := (oma395_quad_aux _ (Finset.mem_range.mpr (by omega))
      _ (Finset.mem_range.mpr (by omega)) _ (Finset.mem_range.mpr (by omega)) hdeg).2 hv36
    have hcol : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hcol i with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hS0 : ∑ v, (oma395N c 0 v).card * ((oma395N c 0 v).card - 1) = 156 := by
    have hsum : (∑ i, ∑ v, (oma395N c i v).card * ((oma395N c i v).card - 1)) =
        ∑ _i : Fin 3, (156 : ℕ) := by
      rw [Finset.sum_comm, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun i => ∑ v, (oma395N c i v).card * ((oma395N c i v).card - 1))
      (g := fun _i : Fin 3 => 156)
      (fun i _ => hupper i)).mp hsum
    exact h 0 (Finset.mem_univ 0)
  have hinter1 : ∀ x y : Fin 13, x ≠ y → (oma395N c 0 x ∩ oma395N c 0 y).card = 1 := by
    have hsum : (∑ p ∈ Finset.univ.sigma (fun x : Fin 13 => Finset.univ.erase x),
        (oma395N c 0 p.1 ∩ oma395N c 0 p.2).card) =
        ∑ _p ∈ Finset.univ.sigma (fun x : Fin 13 => Finset.univ.erase x), (1 : ℕ) := by
      have h1 : (∑ p ∈ Finset.univ.sigma (fun x : Fin 13 => Finset.univ.erase x),
          (oma395N c 0 p.1 ∩ oma395N c 0 p.2).card) =
          ∑ x, ∑ y ∈ Finset.univ.erase x, (oma395N c 0 x ∩ oma395N c 0 y).card :=
        (Finset.sum_sigma' Finset.univ (fun x : Fin 13 => Finset.univ.erase x)
          (fun x y => (oma395N c 0 x ∩ oma395N c 0 y).card)).symm
      rw [h1, ← hdc 0, hS0, Finset.sum_const, Finset.card_sigma, smul_eq_mul, mul_one,
        Finset.sum_congr rfl (fun x _ => herase x), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have h := (Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ.sigma (fun x : Fin 13 => Finset.univ.erase x))
      (f := fun p => (oma395N c 0 p.1 ∩ oma395N c 0 p.2).card)
      (g := fun _p => 1)
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hp
        exact hA 0 p.1 p.2 (Ne.symm (Finset.mem_erase.mp hp).1))).mp hsum
    intro x y hxy
    have hmem : (⟨x, y⟩ : Σ x : Fin 13, Fin 13) ∈
        Finset.univ.sigma (fun x : Fin 13 => Finset.univ.erase x) := by
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      exact Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
    exact h ⟨x, y⟩ hmem
  set O : Finset (Fin 13 × Fin 13 × Fin 13) := Finset.univ.filter
    (fun t => t.2.1 ∈ oma395N c 0 t.1 ∧ t.2.2 ∈ oma395N c 0 t.1 ∧
      t.2.2 ∈ oma395N c 0 t.2.1) with hOdef
  have hOmem : ∀ t : Fin 13 × Fin 13 × Fin 13, t ∈ O ↔
      t.2.1 ∈ oma395N c 0 t.1 ∧ t.2.2 ∈ oma395N c 0 t.1 ∧ t.2.2 ∈ oma395N c 0 t.2.1 := by
    intro t
    simp only [hOdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hOcard : O.card = 52 := by
    have hbij : O.card =
        (Finset.univ.sigma fun x => (oma395N c 0 x).sigma fun y =>
          (oma395N c 0 x ∩ oma395N c 0 y)).card := by
      refine Finset.card_bij
        (fun (t : Fin 13 × Fin 13 × Fin 13) _ =>
          (⟨t.1, t.2.1, t.2.2⟩ : Σ x : Fin 13, Σ y : Fin 13, Fin 13)) ?_ ?_ ?_
      · intro t ht
        obtain ⟨x, y, z⟩ := t
        rw [hOmem] at ht
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
        exact ⟨ht.1, Finset.mem_inter.mpr ⟨ht.2.1, ht.2.2⟩⟩
      · intro t₁ _ t₂ _ heq
        obtain ⟨x1, y1, z1⟩ := t₁
        obtain ⟨x2, y2, z2⟩ := t₂
        have h1' : x1 = x2 := congrArg (fun a => a.1) heq
        have h2' : y1 = y2 := congrArg (fun a => a.2.1) heq
        have h3' : z1 = z2 := congrArg (fun a => a.2.2) heq
        subst h1'; subst h2'; subst h3'
        rfl
      · intro b hb
        obtain ⟨x, y, z⟩ := b
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hb
        obtain ⟨hy, hz⟩ := hb
        rw [Finset.mem_inter] at hz
        refine ⟨(x, y, z), ?_, rfl⟩
        rw [hOmem]
        exact ⟨hy, hz.1, hz.2⟩
    rw [hbij, Finset.card_sigma]
    trans (∑ x : Fin 13, (4 : ℕ))
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_sigma]
      trans (∑ _y ∈ oma395N c 0 x, (1 : ℕ))
      · apply Finset.sum_congr rfl
        intro y hy
        have hyx : y ≠ x := (oma395_mem.mp hy).1
        exact hinter1 x y (Ne.symm hyx)
      · rw [Finset.sum_const, smul_eq_mul, mul_one, hdeg4 0 x]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrotO : ∀ t ∈ O, (t.2.1, t.2.2, t.1) ∈ O := by
    intro t ht
    obtain ⟨x, y, z⟩ := t
    rw [hOmem] at ht ⊢
    obtain ⟨h1, h2, h3⟩ := ht
    exact ⟨h3, oma395_symm.mp h1, oma395_symm.mp h2⟩
  have hfixO : ∀ t ∈ O, t.2.1 ≠ t.1 := by
    intro t ht
    obtain ⟨x, y, z⟩ := t
    rw [hOmem] at ht
    exact (oma395_mem.mp ht.1).1
  have hdvd : 3 ∣ O.card := oma395_three_dvd hrotO hfixO
  rw [hOcard] at hdvd
  exact absurd hdvd (by decide)

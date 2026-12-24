import OMAStatements.S_arxiv_2204_08930

open OMA.S_arxiv_2204_08930

-- A family of r-sets on which phi is linearly independent over ZMod 2 has no 2-daisy:
-- modulo the span of the kernel the quotient is 2-dimensional, so it has 3 nonzero classes,
-- while the 4 petals would need 4 distinct nonzero classes.
private lemma no_daisy {n r : ℕ} (φ : Fin n → (Fin r → ZMod 2)) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, LinearIndepOn (ZMod 2) φ (A : Set (Fin n))) : ¬ HasDaisy 2 r F := by
  rintro ⟨s, u, hs, hu, hp⟩
  set W := Submodule.span (ZMod 2) (φ '' (s : Set (Fin n))) with hW
  have key : ∀ i j : Fin (2 * 2), i ≠ j →
      LinearIndepOn (ZMod 2) φ (s : Set (Fin n)) ∧
      LinearIndepOn (ZMod 2) (W.mkQ ∘ φ) ({u i, u j} : Set (Fin n)) := by
    intro i j hij
    have hmem := hF _ (hp {i, j} (Finset.card_pair hij))
    have hset : ((s ∪ ({i, j} : Finset (Fin (2 * 2))).map u : Finset (Fin n)) : Set (Fin n)) =
        (s : Set (Fin n)) ∪ {u i, u j} := by
      simp only [Finset.coe_union, Finset.coe_map, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_singleton]
    rw [hset] at hmem
    have hdisj : Disjoint (s : Set (Fin n)) {u i, u j} := by
      rw [Set.disjoint_right]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hu i
      · exact hu j
    exact (linearIndepOn_union_iff_quotient hdisj).mp hmem
  have hsLI : LinearIndepOn (ZMod 2) φ (s : Set (Fin n)) := (key 0 1 (by decide)).1
  have hWr : Module.finrank (ZMod 2) W = s.card := by
    rw [hW, Set.image_eq_range, finrank_span_eq_card hsLI]
    simp
  have hQ : Module.finrank (ZMod 2) ((Fin r → ZMod 2) ⧸ W) = 2 := by
    have h1 := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hWr] at h1
    omega
  have hcard : Nat.card ((Fin r → ZMod 2) ⧸ W) = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hQ, Nat.card_zmod]
    norm_num
  have hex : ∀ i : Fin (2 * 2), ∃ j : Fin (2 * 2), j ≠ i := by decide
  have hne : ∀ i : Fin (2 * 2), W.mkQ (φ (u i)) ≠ 0 := by
    intro i
    obtain ⟨j, hj⟩ := hex i
    exact (key i j (Ne.symm hj)).2.ne_zero (Set.mem_insert _ _)
  have hinj : ∀ i j : Fin (2 * 2), W.mkQ (φ (u i)) = W.mkQ (φ (u j)) → i = j := by
    intro i j h
    by_contra hij
    have := (key i j hij).2.injOn (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h
    exact hij (u.injective this)
  let g : Option (Fin (2 * 2)) → (Fin r → ZMod 2) ⧸ W :=
    fun o => o.elim 0 (fun i => W.mkQ (φ (u i)))
  have hg : Function.Injective g := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (hne j)
    · exact absurd h (hne i)
    · rw [hinj i j h]
  have := Nat.card_le_card_of_injective g hg
  rw [hcard] at this
  simp [Nat.card_eq_fintype_card] at this

-- independent r-tuples times maps on the complement inject into maps independent on A
private lemma fiber_ge {n r : ℕ} (A : Finset (Fin n)) (hA : A.card = r) :
    Nat.card {v : Fin r → (Fin r → ZMod 2) // LinearIndependent (ZMod 2) v} * 2 ^ (r * (n - r)) ≤
      Nat.card {φ : Fin n → (Fin r → ZMod 2) // LinearIndepOn (ZMod 2) φ (A : Set (Fin n))} := by
  classical
  have hcA : Fintype.card (A : Set (Fin n)) = r := by
    simp [hA]
  let e : (A : Set (Fin n)) ≃ Fin r := Fintype.equivFinOfCardEq hcA
  let G : {v : Fin r → (Fin r → ZMod 2) // LinearIndependent (ZMod 2) v} ×
      ({i : Fin n // i ∉ A} → (Fin r → ZMod 2)) →
      {φ : Fin n → (Fin r → ZMod 2) // LinearIndepOn (ZMod 2) φ (A : Set (Fin n))} :=
    fun p => ⟨fun i => if h : i ∈ A then p.1.1 (e ⟨i, h⟩) else p.2 ⟨i, h⟩, by
      have hfun : (fun x : (A : Set (Fin n)) =>
          (fun i => if h : i ∈ A then p.1.1 (e ⟨i, h⟩) else p.2 ⟨i, h⟩) (x : Fin n)) =
          p.1.1 ∘ e := by
        funext x
        have hx : (x : Fin n) ∈ A := x.2
        simp only [dif_pos hx, Function.comp]
      show LinearIndependent (ZMod 2) (fun x : (A : Set (Fin n)) =>
          (fun i => if h : i ∈ A then p.1.1 (e ⟨i, h⟩) else p.2 ⟨i, h⟩) (x : Fin n))
      rw [hfun]
      exact (linearIndependent_equiv e).mpr p.1.2⟩
  have hG : Function.Injective G := by
    rintro ⟨⟨v, hv⟩, w⟩ ⟨⟨v', hv'⟩, w'⟩ h
    have h' := congrArg Subtype.val h
    have h1 : v = v' := by
      funext j
      have hm : ((e.symm j : (A : Set (Fin n))) : Fin n) ∈ A := (e.symm j).2
      have := congrFun h' (e.symm j : Fin n)
      simp only [G, dif_pos hm] at this
      simpa using this
    have h2 : w = w' := by
      funext i
      have := congrFun h' (i : Fin n)
      simp only [G, dif_neg i.2] at this
      simpa using this
    subst h1
    subst h2
    rfl
  have hle := Nat.card_le_card_of_injective G hG
  rw [Nat.card_prod, Nat.card_fun] at hle
  have hc1 : Nat.card (Fin r → ZMod 2) = 2 ^ r := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc2 : Nat.card {i : Fin n // i ∉ A} = n - r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA]
  rw [hc1, hc2, ← pow_mul] at hle
  exact hle

private lemma prodZ_succ (r : ℕ) :
    ∏ i ∈ Finset.range (r + 1), ((2:ℤ) ^ (r + 1) - 2 ^ i) =
      (2 ^ (r + 1) - 1) * 2 ^ r * ∏ i ∈ Finset.range r, ((2:ℤ) ^ r - 2 ^ i) := by
  rw [Finset.prod_range_succ']
  have : ∀ i ∈ Finset.range r, ((2:ℤ) ^ (r + 1) - 2 ^ (i + 1)) = 2 * ((2:ℤ) ^ r - 2 ^ i) := by
    intro i _; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

private lemma prodZ_bound (r : ℕ) (hr : 1 ≤ r) :
    ((2:ℤ) ^ (r + 1) + 4) * 2 ^ (r * r) ≤
      2 ^ (r + 3) * ∏ i ∈ Finset.range r, ((2:ℤ) ^ r - 2 ^ i) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [prodZ_succ]
    have hy : (2:ℤ) ≤ 2 ^ r := by
      calc (2:ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
    have hz : (0:ℤ) ≤ 2 ^ (r * r) := by positivity
    have e1 : (2:ℤ) ^ (r + 1 + 1) = 4 * 2 ^ r := by ring
    have e2 : (2:ℤ) ^ ((r + 1) * (r + 1)) = 2 * 2 ^ (r * r) * (2 ^ r) ^ 2 := by
      rw [show (r + 1) * (r + 1) = r * r + r * 2 + 1 by ring, pow_add, pow_add, pow_mul]
      ring
    have e3 : (2:ℤ) ^ (r + 1 + 3) = 16 * 2 ^ r := by ring
    have e4 : (2:ℤ) ^ (r + 1) = 2 * 2 ^ r := by ring
    have e5 : (2:ℤ) ^ (r + 3) = 8 * 2 ^ r := by ring
    rw [e1, e2, e3, e4]
    rw [e4, e5] at ih
    set y : ℤ := 2 ^ r
    set z : ℤ := 2 ^ (r * r)
    set P : ℤ := ∏ i ∈ Finset.range r, ((2:ℤ) ^ r - 2 ^ i)
    have hc : 0 ≤ 2 * y * (2 * y - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left ih hc
    have h5 : 0 ≤ z * y * (y - 2) :=
      mul_nonneg (mul_nonneg hz (by linarith)) (by linarith)
    nlinarith [this, h5]

private lemma card_li_bound (r : ℕ) (hr : 1 ≤ r) :
    2 ^ (r * r) ≤ 4 * Nat.card {v : Fin r → (Fin r → ZMod 2) // LinearIndependent (ZMod 2) v} := by
  have h := card_linearIndependent (K := ZMod 2) (V := Fin r → ZMod 2) (k := r)
    (by rw [Module.finrank_fin_fun])
  rw [ZMod.card, Module.finrank_fin_fun] at h
  rw [h, Fin.prod_univ_eq_prod_range (fun i => 2 ^ r - 2 ^ i) r]
  have hcast : ((∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) : ℕ) : ℤ) =
      ∏ i ∈ Finset.range r, ((2:ℤ) ^ r - 2 ^ i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have : 2 ^ i ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hi).le
    push_cast [this]
    ring
  have hb := prodZ_bound r hr
  rw [← hcast] at hb
  have h8 : (0:ℤ) < 2 ^ (r + 1) := by positivity
  have key : (2:ℤ) ^ (r * r) ≤ 4 * ((∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) : ℕ) : ℤ) := by
    have e5 : (2:ℤ) ^ (r + 3) = 4 * 2 ^ (r + 1) := by ring
    rw [e5] at hb
    nlinarith
  exact_mod_cast key

private lemma exists_fam {n r : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    ∃ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = r) ∧ ¬ HasDaisy 2 r F ∧
      n.choose r ≤ 4 * F.card := by
  classical
  let fam : (Fin n → (Fin r → ZMod 2)) → Finset (Finset (Fin n)) := fun φ =>
    (Finset.univ.powersetCard r).filter (fun A => LinearIndepOn (ZMod 2) φ (A : Set (Fin n)))
  set N := Nat.card {v : Fin r → (Fin r → ZMod 2) // LinearIndependent (ZMod 2) v}
  have hsum : n.choose r * (N * 2 ^ (r * (n - r))) ≤ ∑ φ, (fam φ).card := by
    have h1 : ∑ φ, (fam φ).card = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (Finset.univ.filter (fun φ : Fin n → (Fin r → ZMod 2) =>
          LinearIndepOn (ZMod 2) φ (A : Set (Fin n)))).card := by
      simp only [fam, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, N * 2 ^ (r * (n - r)) ≤
        (Finset.univ.filter (fun φ : Fin n → (Fin r → ZMod 2) =>
          LinearIndepOn (ZMod 2) φ (A : Set (Fin n)))).card := by
      intro A hA
      have hAc : A.card = r := (Finset.mem_powersetCard.mp hA).2
      have := fiber_ge A hAc
      have e : Nat.card {φ : Fin n → (Fin r → ZMod 2) //
          LinearIndepOn (ZMod 2) φ (A : Set (Fin n))} =
          (Finset.univ.filter (fun φ : Fin n → (Fin r → ZMod 2) =>
            LinearIndepOn (ZMod 2) φ (A : Set (Fin n)))).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [e] at this
      exact this
    calc n.choose r * (N * 2 ^ (r * (n - r)))
        = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, N * 2 ^ (r * (n - r)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum h2
  obtain ⟨φ0, -, hφ0⟩ := Finset.exists_max_image Finset.univ (fun φ => (fam φ).card)
    Finset.univ_nonempty
  have hmax : ∑ φ, (fam φ).card ≤ 2 ^ (r * n) * (fam φ0).card := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun φ => (fam φ).card) (fam φ0).card
      (fun φ hφ => hφ0 φ hφ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul, ← pow_mul] at this
    exact this
  have hN := card_li_bound r hr
  refine ⟨fam φ0, fun A hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2,
    no_daisy φ0 _ (fun A hA => (Finset.mem_filter.mp hA).2), ?_⟩
  have hpow : 2 ^ (r * r) * 2 ^ (r * (n - r)) = 2 ^ (r * n) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hn]
  have hpos : 0 < 2 ^ (r * n) := by positivity
  have hfin : n.choose r * 2 ^ (r * n) ≤ 4 * (fam φ0).card * 2 ^ (r * n) := by
    calc n.choose r * 2 ^ (r * n) = n.choose r * (2 ^ (r * r) * 2 ^ (r * (n - r))) := by
          rw [hpow]
      _ ≤ n.choose r * (4 * N * 2 ^ (r * (n - r))) := by
          gcongr
      _ = 4 * (n.choose r * (N * 2 ^ (r * (n - r)))) := by ring
      _ ≤ 4 * (2 ^ (r * n) * (fam φ0).card) := Nat.mul_le_mul_left 4 (hsum.trans hmax)
      _ = 4 * (fam φ0).card * 2 ^ (r * n) := by ring
  exact Nat.le_of_mul_le_mul_right hfin hpos

private lemma density_ge {r : ℕ} (hr : 1 ≤ r) : (1:ℝ) / 4 ≤ density 2 r := by
  classical
  unfold density
  have : Nonempty {k : ℕ // r ≤ k} := ⟨⟨r, le_rfl⟩⟩
  apply le_ciInf
  rintro ⟨n, hn⟩
  show (1:ℝ) / 4 ≤ (extremal 2 r n : ℝ) / (n.choose r)
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_fam hr hn
  have hle : F.card ≤ extremal 2 r n := by
    unfold extremal
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF1, hF2⟩)
  have hpos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
  rw [le_div_iff₀ hpos]
  have h4 : n.choose r ≤ 4 * extremal 2 r n := hF3.trans (by omega)
  have h4' : (n.choose r : ℝ) ≤ 4 * (extremal 2 r n : ℝ) := by exact_mod_cast h4
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2204_08930.main) := by
  intro h
  have h2 := h 2 le_rfl
  have hev : ∀ᶠ r in Filter.atTop, density 2 r < 1 / 4 :=
    h2.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr1, hr2⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  linarith [density_ge hr2]

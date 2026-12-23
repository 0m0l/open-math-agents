import FormalConjectures.Wikipedia.HajosConjecture

/-
Catlin (1979): counterexamples to Hajos' conjecture for all k >= 7.
Join K_{k-7} with the 13-vertex C_5 blowup (3, 3, 2, 3, 2).
-/

open SimpleGraph HajosConjecture Finset

private def bag : Fin 13 → Fin 5 := ![0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4]
private def cp : Fin 5 → ℕ := ![3, 3, 2, 3, 2]
private def nb (i j : Fin 5) : Bool := decide (j = i - 1 ∨ j = i + 1)

private def catlin (r : ℕ) : SimpleGraph (Fin r ⊕ Fin 13) where
  Adj
    | .inl u, .inl v => u ≠ v
    | .inr x, .inr y => x ≠ y ∧ (bag x = bag y ∨ nb (bag x) (bag y))
    | _, _ => True
  symm := ⟨by
    rintro (u | x) (v | y) h
    · exact Ne.symm h
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.elim (.inl ∘ Eq.symm)
        fun e => .inr ((by decide : ∀ i j : Fin 5, nb i j → nb j i) _ _ e)⟩⟩
  loopless := ⟨by rintro (u | x) h; exact h rfl; exact h.1 rfl⟩

private theorem catlin_chrom (r : ℕ) : ((r + 7 : ℕ) : ℕ∞) ≤ (catlin r).chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr; intro m C; by_contra! hm
  have h1 : Function.Injective fun u : Fin r => C (.inl u) := fun _ _ h =>
    by_contra fun e => C.valid (v := .inl _) (w := .inl _) e h
  have hU : (univ \ univ.image fun u : Fin r => C (.inl u)).card = m - r := by
    rw [card_sdiff, inter_univ, card_univ, card_image_of_injective _ h1, Fintype.card_fin, card_fin]
  obtain ⟨c, _, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ) (n := 2)
    (f := fun x : Fin 13 => C (.inr x))
    (fun x _ => mem_sdiff.mpr ⟨mem_univ _, fun hx => by
      obtain ⟨u, _, hu⟩ := mem_image.mp hx; exact C.valid (v := .inl u) (w := .inr x) trivial hu⟩)
    (by rw [hU, card_fin]; omega)
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.mp hc
  simp only [mem_filter, mem_univ, true_and] at ha hb hd
  have hr {x y : Fin 13} (h : x ≠ y) (e : bag x = bag y ∨ nb (bag x) (bag y)) :
      C (.inr x) ≠ C (.inr y) := C.valid (v := .inr x) (w := .inr y) ⟨h, e⟩
  rcases (by decide : ∀ i j k : Fin 5, (i = j ∨ nb i j) ∨ (i = k ∨ nb i k) ∨ (j = k ∨ nb j k))
    (bag a) (bag b) (bag d) with h | h | h
  · exact hr hab h (ha.trans hb.symm)
  · exact hr had h (ha.trans hd.symm)
  · exact hr hbd h (hb.trans hd.symm)

private theorem im {X : Type*} {H : SimpleGraph X} {a b x : X}
    (p : H.Walk a b) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp_all
  | cons _ q =>
    have hq := (List.mem_cons.mp hx).resolve_left ha
    rw [← q.dropLast_support_concat] at hq
    exact (List.mem_append.mp hq).resolve_right (by simpa using hb)

private theorem we {r : ℕ} {u v : Fin r ⊕ Fin 13} (p : (catlin r).Walk u v) (i : Fin 5)
    (hp : ∀ w, .inl w ∉ p.support) :
    ∀ a b, u = .inr a → v = .inr b → bag a = i → bag b ≠ i →
    ∃ x, .inr x ∈ p.support ∧ nb i (bag x) := by
  induction p with
  | nil => rintro a b rfl h ha hb; exact (hb (Sum.inr.inj h ▸ ha)).elim
  | @cons u w v e p ih =>
    rintro a b rfl hb ha hbi
    have ht z h := hp z (List.mem_cons_of_mem _ h)
    cases w with
    | inl z => exact (ht z p.start_mem_support).elim
    | inr c =>
      if hc : bag c = i then
        obtain ⟨x, hx, hn⟩ := ih ht c b rfl hb hc hbi; exact ⟨x, by simp [hx], hn⟩
      else
        exact ⟨c, by simp, ha ▸ e.2.resolve_left fun h => hc (h.symm.trans ha)⟩

private theorem ar : ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 3, ∀ d : Fin 4, ∀ e : Fin 3,
    7 ≤ a.1 + b.1 + c.1 + d.1 + e.1 →
    ∃ i : Fin 5, let v : Fin 5 → ℕ := ![a.1, b.1, c.1, d.1, e.1]
      (cp (i - 1) - v (i - 1)) + (cp (i + 1) - v (i + 1)) < v i * (v (i + 2) + v (i + 3)) := by decide

private theorem catlin_no_sub (r : ℕ) :
    ¬ ContainsSubdivision (completeGraph (Fin (r + 7))) (catlin r) := by
  classical
  rintro ⟨f, P, M⟩
  have hbad (u : Fin r) : ∃ a, (∀ x, x ≠ a → f x ≠ .inl u) ∧
      ∀ x y h, x ≠ a → y ≠ a → .inl u ∉ (P x y h).support.tail.dropLast := by
    by_cases hf : ∃ a, f a = .inl u
    · obtain ⟨a, ha⟩ := hf
      exact ⟨a, fun _ hx h => hx (M.injective (h.trans ha.symm)),
        fun x y h _ _ hm => M.internal_avoid x y h _ hm ⟨a, ha⟩⟩
    by_cases he : ∃ a b h, .inl u ∈ (P a b h).support.tail.dropLast
    · obtain ⟨a, b, h, hm⟩ := he
      exact ⟨a, fun x _ h => hf ⟨x, h⟩, fun x y h' hx hy =>
        M.internal_disjoint a b h x y h' (by simp [hx.symm, hy.symm]) _ hm⟩
    exact ⟨0, fun x _ h => hf ⟨x, h⟩, fun x y h _ _ hm => he ⟨x, y, h, hm⟩⟩
  choose bad hbf hbp using hbad
  let S := univ \ univ.image bad
  have hS {a u} (ha : a ∈ S) : a ≠ bad u := fun hu =>
    (mem_sdiff.mp ha).2 (mem_image.mpr ⟨u, mem_univ _, hu.symm⟩)
  let g a := match f a with | .inr x => x | .inl _ => (0 : Fin 13)
  have hg {a} (ha : a ∈ S) : f a = .inr (g a) := by
    cases e : f a with | inl u => exact (hbf u a (hS ha) e).elim | inr x => simp [g, e]
  have hgi : Set.InjOn g S := fun _ ha _ hc h => M.injective ((hg ha).trans (h ▸ (hg hc).symm))
  let B := S.image g
  let b i := ((univ.filter fun x : Fin 13 => bag x = i).filter (· ∈ B)).card
  let u i := ((univ.filter fun x : Fin 13 => bag x = i).filter (· ∉ B)).card
  have hbu i : b i + u i = cp i :=
    (card_filter_add_card_filter_not _).trans
      ((by decide : ∀ k : Fin 5, (univ.filter fun x : Fin 13 => bag x = k).card = cp k) i)
  have hfib i : (S.filter fun a => bag (g a) = i).card = b i := by
    rw [show b i = (B.filter (bag · = i)).card from congrArg card (by ext; simp [and_comm]),
      show B = S.image g from rfl, filter_image,
      card_image_of_injOn (hgi.mono fun _ h => (mem_filter.mp h).1)]
  have hsum : 7 ≤ b 0 + b 1 + b 2 + b 3 + b 4 := by
    have h1 := card_image_le (s := (univ : Finset (Fin r))) (f := bad)
    have h2 := card_sdiff_add_card_eq_card (subset_univ (univ.image bad))
    have h3 := card_eq_sum_card_fiberwise (s := S) (t := univ) (f := fun a => bag (g a)) fun _ _ => mem_univ _
    simp only [card_fin, Fin.sum_univ_five, hfib] at h1 h2 h3; change S.card + _ = _ at h2; omega
  have hcut (i : Fin 5) : b i * (b (i + 2) + b (i + 3)) ≤ u (i - 1) + u (i + 1) := by
    let L := S.filter fun a => bag (g a) = i
    let R := S.filter fun a => bag (g a) = i + 2 ∨ bag (g a) = i + 3
    let D := (univ \ B).filter fun x => nb i (bag x)
    have hno {j : Fin 5} (h : j = i + 2 ∨ j = i + 3) :
        j ≠ i ∧ nb i j = false ∧ nb i i = false ∧ i + 2 ≠ i + 3 :=
      (by decide : ∀ k j : Fin 5, j = k + 2 ∨ j = k + 3 →
        j ≠ k ∧ nb k j = false ∧ nb k k = false ∧ k + 2 ≠ k + 3) i j h
    have hne (p : L × R) : p.1.1 ≠ p.2.1 := fun h =>
      (hno (mem_filter.mp p.2.2).2).1 (h ▸ (mem_filter.mp p.1.2).2)
    have hit (p : L × R) : ∃ z ∈ D, .inr z ∈ (P p.1 p.2 (hne p)).support.tail.dropLast := by
      obtain ⟨a1, h1⟩ := mem_filter.mp p.1.2; obtain ⟨a2, h2⟩ := mem_filter.mp p.2.2
      have hp w hx := hbp w _ _ (hne p) (hS a1) (hS a2)
        (im _ hx (by rw [hg a1]; simp) (by rw [hg a2]; simp))
      obtain ⟨z, hz, hn⟩ := we (P p.1 p.2 (hne p)) i hp _ _ (hg a1) (hg a2) h1 (hno h2).1
      have hz' := im _ hz (fun h => by rw [hg a1] at h; cases h; simp [h1, (hno h2).2.2.1] at hn)
        (fun h => by rw [hg a2] at h; cases h; simp [(hno h2).2.1] at hn)
      exact ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => by
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hm
        exact M.internal_avoid _ _ (hne p) _ hz' ⟨c, hg hc⟩⟩, hn⟩, hz'⟩
    choose z hz hw using hit
    have hmul := Fintype.card_le_of_injective (fun p : L × R => (⟨z p, hz p⟩ : D)) fun p q h => by
      have he : s((p.1 : Fin (r + 7)), p.2) = s((q.1 : Fin (r + 7)), q.2) := by
        by_contra hc
        exact M.internal_disjoint _ _ (hne p) _ _ (hne q) hc _ (hw p)
          (by rw [show z p = z q from congrArg Subtype.val h]; exact hw q)
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · exact (hne ⟨p.1, q.2⟩ h1).elim
    have hR : R.card = b (i + 2) + b (i + 3) := by
      dsimp only [R]
      rw [filter_or, card_union_of_disjoint (disjoint_filter.mpr fun _ _ x y =>
        (hno (.inl rfl)).2.2.2 (x.symm.trans y)), hfib, hfib]
    have hD : D.card ≤ u (i - 1) + u (i + 1) :=
      (card_le_card fun x hx => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hx
        simp [nb, mem_sdiff] at h1 h2 ⊢
        exact h2.elim (fun e => .inl ⟨e, h1⟩) fun e => .inr ⟨e, h1⟩).trans (card_union_le _ _)
    simp only [Fintype.card_prod, Fintype.card_coe] at hmul
    rw [show L.card = b i from hfib i, hR] at hmul; exact hmul.trans hD
  have hlt i : b i < cp i + 1 := by have := hbu i; omega
  obtain ⟨i, hi⟩ := ar ⟨b 0, hlt 0⟩ ⟨b 1, hlt 1⟩ ⟨b 2, hlt 2⟩ ⟨b 3, hlt 3⟩ ⟨b 4, hlt 4⟩ hsum
  dsimp only at hi
  rw [show (![b 0, b 1, b 2, b 3, b 4] : Fin 5 → ℕ) = b by ext j; fin_cases j <;> rfl] at hi
  have := hcut i; have := hbu (i - 1); have := hbu (i + 1); omega

theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture.variants.catlin := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨Fin r ⊕ Fin 13, inferInstance, catlin r, catlin_chrom r, catlin_no_sub r⟩

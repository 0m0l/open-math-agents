import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R2

-- Reduction LatinSquare.latinSquareNearTransversal.R1.H2.R2.H2.R1
-- Credit: @Falcury

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R2_H2_R1

open Finset

/- View each cell as an edge with coordinates row, column and symbol.
For each chosen edge, count the cells that touch it in just one coordinate
and are unused in both others. A one-for-two trade limits this count. -/

section Counting

variable {α : Type} {n : ℕ}

lemma extend [DecidableEq α] (P : Finset α) (f : α → Fin n) (hf : Set.InjOn f P)
    (a : α) (ha : f a ∉ P.image f) : Set.InjOn f (↑(insert a P : Finset α) : Set α) := by
  rw [coe_insert, Set.injOn_insert (show a ∉ (P : Set α) from
    fun h => ha (mem_image_of_mem f h))]
  exact ⟨hf, fun ⟨x, hx, e⟩ => ha (mem_image.mpr ⟨x, hx, e⟩)⟩

lemma fresh [DecidableEq α] (P : Finset α) (f : α → Fin n) (hf : Set.InjOn f P)
    {x a : α} (hx : x ∈ P) (ha : f a = f x) : f a ∉ (P.erase x).image f := by
  rintro h
  obtain ⟨z, hz, e⟩ := mem_image.mp h
  exact (mem_erase.mp hz).1 (hf (mem_erase.mp hz).2 hx (e.trans ha))

lemma separate [DecidableEq α] (P : Finset α) (f : α → Fin n) (x a b : α)
    (ha : f a ∉ P.image f) (hab : f a ≠ f b) :
    f a ∉ (insert b (P.erase x)).image f := by
  rw [image_insert, mem_insert]
  exact fun h => h.elim hab (fun e => ha (image_mono f (erase_subset x P) e))

/-- If two cells depend on the same edge in different coordinates, their
third coordinates coincide. Otherwise we could replace that edge by both. -/
lemma collision [DecidableEq α] (P : Finset α) (f g h : α → Fin n)
    (hf : Set.InjOn f P) (hg : Set.InjOn g P) (hh : Set.InjOn h P)
    (best : ∀ Q : Finset α, Set.InjOn f Q → Set.InjOn g Q → Set.InjOn h Q → Q.card ≤ P.card)
    {x : α} (hx : x ∈ P) (a b : α)
    (af : f a = f x) (ag : g a ∉ P.image g) (ah : h a ∉ P.image h)
    (bg : g b = g x) (bf : f b ∉ P.image f) (bh : h b ∉ P.image h) :
    h a = h b := by
  by_contra hab
  have fab : f b ≠ f a := fun e => bf (mem_image.mpr ⟨x, hx, (e.trans af).symm⟩)
  have gab : g a ≠ g b := fun e => ag (mem_image.mpr ⟨x, hx, (e.trans bg).symm⟩)
  let R := P.erase x
  have sub : (R : Set α) ⊆ P := coe_subset.mpr (erase_subset x P)
  have fa := fresh P f hf hx af
  have ga : g a ∉ R.image g := fun e => ag (image_mono g (erase_subset x P) e)
  have ha : h a ∉ R.image h := fun e => ah (image_mono h (erase_subset x P) e)
  have gb : g b ∉ (insert a R).image g := by
    rw [image_insert, mem_insert]
    exact fun e => e.elim gab.symm (fresh P g hg hx bg)
  have fb := separate P f x b a bf fab
  have bound := best (insert b (insert a R))
    (extend _ f (extend R f (hf.mono sub) a fa) b fb)
    (extend _ g (extend R g (hg.mono sub) a ga) b gb)
    (extend _ h (extend R h (hh.mono sub) a ha) b (separate P h x b a bh (fun e => hab e.symm)))
  rw [card_insert_of_notMem (fun e => fb (mem_image_of_mem f e)),
      card_insert_of_notMem (fun e => fa (mem_image_of_mem f e))] at bound
  change R.card + 1 + 1 ≤ P.card at bound
  rw [show R.card + 1 = P.card from card_erase_add_one hx] at bound
  exact Nat.not_succ_le_self _ bound

lemma countPairs [Fintype α] [DecidableEq α] (P : Finset α) (f g h : α → Fin n)
    (hf : Set.InjOn f P) (hg : Set.InjOn g P) (hh : Set.InjOn h P)
    (best : ∀ Q : Finset α, Set.InjOn f Q → Set.InjOn g Q → Set.InjOn h Q → Q.card ≤ P.card)
    (onto : ∀ i j, ∃ a, g a = i ∧ h a = j) :
    (n - P.card) * (n - P.card) ≤
      ∑ x ∈ P, (univ.filter fun a => f a = f x ∧ g a ∉ P.image g ∧ h a ∉ P.image h).card := by
  let W := fun x => univ.filter fun a => f a = f x ∧ g a ∉ P.image g ∧ h a ∉ P.image h
  have sub : (P.image g)ᶜ ×ˢ (P.image h)ᶜ ⊆
      (P.biUnion W).image (fun a => (g a, h a)) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨a, rfl, rfl⟩ := onto i j
    have ag := mem_compl.mp (mem_product.mp hij).1
    have ah := mem_compl.mp (mem_product.mp hij).2
    have af : f a ∈ P.image f := by
      by_contra e
      have bad := best (insert a P) (extend P f hf a e) (extend P g hg a ag)
        (extend P h hh a ah)
      rw [card_insert_of_notMem (fun m => e (mem_image_of_mem f m))] at bad
      omega
    obtain ⟨x, hx, ex⟩ := mem_image.mp af
    exact mem_image.mpr ⟨a, mem_biUnion.mpr ⟨x, hx,
      mem_filter.mpr ⟨mem_univ _, ex.symm, ag, ah⟩⟩, rfl⟩
  have bound := (card_le_card sub).trans
    (card_image_le.trans (card_biUnion_le (s := P) (t := W)))
  rw [card_product, card_compl, card_compl, card_image_of_injOn hg,
    card_image_of_injOn hh, Fintype.card_fin] at bound
  exact bound

lemma singleCap [Fintype α] (P : Finset α) (f g h : α → Fin n) (x : α)
    (gh : ∀ a b, f a = f b → g a = g b → a = b) (hg : Set.InjOn g P) :
    (univ.filter fun a => f a = f x ∧ g a ∉ P.image g ∧ h a ∉ P.image h).card ≤
      n - P.card := by
  let W := univ.filter fun a => f a = f x ∧ g a ∉ P.image g ∧ h a ∉ P.image h
  have inj : Set.InjOn g W := by
    intro a ha b hb e
    exact gh a b ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) e
  have sub : W.image g ⊆ (P.image g)ᶜ := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact mem_compl.mpr (mem_filter.mp ha).2.2.1
  have bound := card_le_card sub
  rw [card_compl, card_image_of_injOn hg, Fintype.card_fin, card_image_of_injOn inj] at bound
  exact bound

lemma pairCap [Fintype α] [DecidableEq α] (P : Finset α) (f g h : α → Fin n)
    (hf : Set.InjOn f P) (hg : Set.InjOn g P) (hh : Set.InjOn h P)
    (best : ∀ Q : Finset α, Set.InjOn f Q → Set.InjOn g Q → Set.InjOn h Q → Q.card ≤ P.card)
    {x : α} (hx : x ∈ P)
    (fh : ∀ a b, f a = f b → h a = h b → a = b)
    (gh : ∀ a b, g a = g b → h a = h b → a = b) :
    let A := univ.filter fun a => f a = f x ∧ g a ∉ P.image g ∧ h a ∉ P.image h
    let B := univ.filter fun b => g b = g x ∧ h b ∉ P.image h ∧ f b ∉ P.image f
    A.card = 0 ∨ B.card = 0 ∨ (A.card ≤ 1 ∧ B.card ≤ 1) := by
  intro A B
  by_cases ha : A.card = 0
  · exact Or.inl ha
  by_cases hb : B.card = 0
  · exact Or.inr (Or.inl hb)
  obtain ⟨a, ha'⟩ := card_pos.mp (Nat.pos_of_ne_zero ha)
  obtain ⟨b, hb'⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
  obtain ⟨af, ag, ah⟩ := (mem_filter.mp ha').2
  obtain ⟨bg, bh, bf⟩ := (mem_filter.mp hb').2
  have eq := collision P f g h hf hg hh best hx
  right
  right
  constructor
  · apply card_le_one.mpr
    intro c hc d hd
    obtain ⟨cf, cg, ch⟩ := (mem_filter.mp hc).2
    obtain ⟨df, dg, dh⟩ := (mem_filter.mp hd).2
    exact fh c d (cf.trans df.symm)
      ((eq c b cf cg ch bg bf bh).trans (eq d b df dg dh bg bf bh).symm)
  · apply card_le_one.mpr
    intro c hc d hd
    obtain ⟨cg, ch, cf⟩ := (mem_filter.mp hc).2
    obtain ⟨dg, dh, df⟩ := (mem_filter.mp hd).2
    exact gh c d (cg.trans dg.symm)
      ((eq a c af ag ah cg cf ch).symm.trans (eq a d af ag ah dg df dh))

lemma totalCap [Fintype α] [DecidableEq α] (P : Finset α) (f g h : α → Fin n)
    (hf : Set.InjOn f P) (hg : Set.InjOn g P) (hh : Set.InjOn h P)
    (best : ∀ Q : Finset α, Set.InjOn f Q → Set.InjOn g Q → Set.InjOn h Q → Q.card ≤ P.card)
    (fg : ∀ a b, f a = f b → g a = g b → a = b)
    (gh : ∀ a b, g a = g b → h a = h b → a = b)
    (hf' : ∀ a b, h a = h b → f a = f b → a = b)
    (ofg : ∀ i j, ∃ a, f a = i ∧ g a = j)
    (ogh : ∀ i j, ∃ a, g a = i ∧ h a = j)
    (ohf : ∀ i j, ∃ a, h a = i ∧ f a = j) :
    3 * ((n - P.card) * (n - P.card)) ≤ P.card * max 3 (n - P.card) := by
  have b2 := fun Q u v w => best Q w u v
  have b3 := fun Q u v w => best Q v w u
  have s1 := countPairs P f g h hf hg hh best ogh
  have s2 := countPairs P g h f hg hh hf b2 ohf
  have s3 := countPairs P h f g hh hf hg b3 ofg
  have bound := Nat.add_le_add (Nat.add_le_add s1 s2) s3
  rw [← sum_add_distrib, ← sum_add_distrib] at bound
  rw [show 3 * ((n - P.card) * (n - P.card)) =
      (n - P.card) * (n - P.card) + (n - P.card) * (n - P.card) +
      (n - P.card) * (n - P.card) by ring]
  refine bound.trans ?_
  have eq : P.card * max 3 (n - P.card) = ∑ _x ∈ P, max 3 (n - P.card) := by simp
  rw [eq]
  apply sum_le_sum
  intro x hx
  have c1 := singleCap P f g h x fg hg
  have c2 := singleCap P g h f x gh hh
  have c3 := singleCap P h f g x hf' hf
  have p1 := pairCap P f g h hf hg hh best hx (fun a b u v => hf' a b v u) gh
  have p2 := pairCap P g h f hg hh hf b2 hx (fun a b u v => fg a b v u) hf'
  have p3 := pairCap P h f g hh hf hg b3 hx (fun a b u v => gh a b v u) fg
  dsimp only at p1 p2 p3
  omega

end Counting

/-- A largest matching either misses at most one coordinate of each kind,
misses two and has order at least six, or misses at most a quarter. -/
lemma deficit {n : ℕ} (L : LatinSquare n) (P : Finset (Fin n × Fin n))
    (hr : Set.InjOn Prod.fst (P : Set (Fin n × Fin n))) (hc : Set.InjOn Prod.snd (P : Set (Fin n × Fin n)))
    (hs : Set.InjOn (fun a => L.mat a.1 a.2) (P : Set (Fin n × Fin n)))
    (best : ∀ Q : Finset (Fin n × Fin n), Set.InjOn Prod.fst (Q : Set (Fin n × Fin n)) →
      Set.InjOn Prod.snd (Q : Set (Fin n × Fin n)) →
      Set.InjOn (fun a => L.mat a.1 a.2) (Q : Set (Fin n × Fin n)) → Q.card ≤ P.card) :
    n - 1 ≤ P.card ∨ (P.card + 2 = n ∧ 6 ≤ n) ∨
      (3 ≤ n - P.card ∧ 4 * (n - P.card) ≤ n) := by
  let s : Fin n × Fin n → Fin n := fun a => L.mat a.1 a.2
  have cap := totalCap P Prod.fst Prod.snd s hr hc hs best
    (fun _ _ => Prod.ext)
    (by
      rintro ⟨i,j⟩ ⟨k,l⟩ (e : j = l) h
      subst l
      exact Prod.ext (L.col_injective j h) rfl)
    (by
      rintro ⟨i,j⟩ ⟨k,l⟩ h (e : i = k)
      subst k
      exact Prod.ext rfl (L.row_injective i h))
    (fun i j => ⟨(i,j), rfl, rfl⟩)
    (by
      intro j z
      obtain ⟨i, hi⟩ := Finite.surjective_of_injective (L.col_injective j) z
      exact ⟨(i,j), rfl, hi⟩)
    (by
      intro z i
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective (L.row_injective i) z
      exact ⟨(i,j), hj, rfl⟩)
  by_cases small : n - P.card ≤ 2
  · rw [max_eq_left (by omega)] at cap
    by_cases two : n - P.card = 2
    · rw [two] at cap
      omega
    · omega
  rw [max_eq_right (by omega), ← Nat.mul_assoc] at cap
  have := Nat.le_of_mul_le_mul_right cap (by omega)
  omega

/-- Grow a matching of defect between three and a quarter of the order.
The replacement need not contain the original matching. -/
def H1 : Prop := ∀ (n : ℕ) (L : LatinSquare n), ¬ (Odd n ∧ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
    ∀ i j, h (L.mat i j) = f i * g j) → ¬ (Even n ∧ ∃ f g h : Fin n ≃ Fin n, ∀ i j,
    (h (L.mat i j)).val = if (f i).val + (g j).val < n then (f i).val + (g j).val
      else (f i).val + (g j).val - n) →
    ∀ P : Finset (Fin n × Fin n), Set.InjOn Prod.fst (P : Set (Fin n × Fin n)) →
    Set.InjOn Prod.snd (P : Set (Fin n × Fin n)) →
    Set.InjOn (fun a => L.mat a.1 a.2) (P : Set (Fin n × Fin n)) →
    3 ≤ n - P.card → 4 * (n - P.card) ≤ n →
    ∃ Q : Finset (Fin n × Fin n), Set.InjOn Prod.fst (Q : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (Q : Set (Fin n × Fin n)) ∧
      Set.InjOn (fun a => L.mat a.1 a.2) (Q : Set (Fin n × Fin n)) ∧ P.card < Q.card

/-- Last step from a matching of size n−2. -/
def H2 : Prop := ∀ (n : ℕ) (L : LatinSquare n), ¬ (Odd n ∧ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
    ∀ i j, h (L.mat i j) = f i * g j) → ¬ (Even n ∧ ∃ f g h : Fin n ≃ Fin n, ∀ i j,
    (h (L.mat i j)).val = if (f i).val + (g j).val < n then (f i).val + (g j).val
      else (f i).val + (g j).val - n) →
    ∀ P : Finset (Fin n × Fin n), Set.InjOn Prod.fst (P : Set (Fin n × Fin n)) →
    Set.InjOn Prod.snd (P : Set (Fin n × Fin n)) →
    Set.InjOn (fun a => L.mat a.1 a.2) (P : Set (Fin n × Fin n)) →
    P.card + 2 = n → 6 ≤ n → ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R2.H2 := by
  classical
  intro grow finish n L ho he
  let valid := fun P : Finset (Fin n × Fin n) =>
    Set.InjOn Prod.fst (P : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (P : Set (Fin n × Fin n)) ∧
    Set.InjOn (fun a => L.mat a.1 a.2) (P : Set (Fin n × Fin n))
  have ne : (univ.filter valid).Nonempty := ⟨∅, by simp [valid]⟩
  obtain ⟨P, hp, hm⟩ := exists_max_image _ Finset.card ne
  obtain ⟨hr, hc, hs⟩ := (mem_filter.mp hp).2
  have best : ∀ Q : Finset (Fin n × Fin n), Set.InjOn Prod.fst (Q : Set (Fin n × Fin n)) →
      Set.InjOn Prod.snd (Q : Set (Fin n × Fin n)) →
      Set.InjOn (fun a => L.mat a.1 a.2) (Q : Set (Fin n × Fin n)) → Q.card ≤ P.card :=
    fun Q u v w => hm Q (mem_filter.mpr ⟨mem_univ _, u, v, w⟩)
  rcases deficit L P hr hc hs best with near | ⟨two, six⟩ | ⟨lo, hi⟩
  · have size : n - 1 ≤ Fintype.card ↥P := by simpa using near
    let e : Fin (n - 1) ↪ ↥P := (Fin.castLEEmb size).trans (Fintype.equivFin ↥P).symm.toEmbedding
    refine ⟨fun i => (e i).val.1, fun i => (e i).val.2, ?_, ?_, ?_⟩
    · exact fun i j h => e.injective (Subtype.ext (hr (e i).property (e j).property h))
    · exact fun i j h => e.injective (Subtype.ext (hc (e i).property (e j).property h))
    · exact fun i j h => e.injective (Subtype.ext (hs (e i).property (e j).property h))
  · exact finish n L ho he P hr hc hs two six
  · obtain ⟨Q, u, v, w, bigger⟩ := grow n L ho he P hr hc hs lo hi
    exact False.elim (Nat.not_lt_of_ge (best Q u v w) bigger)

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R2_H2_R1

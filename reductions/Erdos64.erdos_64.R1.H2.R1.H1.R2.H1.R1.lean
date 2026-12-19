import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R2

-- Credit: the Left to Solve reduction card and the supplied minimum-shore draft.
namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V), T.card = 3 →
    (∀ x, G.degree x = if x ∈ T then 2 else 3) →
    (∀ U : Finset V, 1 < U.card → U ≠ Finset.univ →
      4 ≤ ∑ x ∈ U, (((G.neighborFinset x).filter (fun y => y ∉ U)).card +
        (if x ∈ T then 1 else 0))) →
    (∃ f : V → Bool, (∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y)) →
    (¬ ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = 4) →
    (¬ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ z, G.Adj u z ∧ G.Adj v z) →
    ∃ (k : ℕ) (x : V) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V), T.card = 3 →
    (∀ x, G.degree x = if x ∈ T then 2 else 3) →
    (∀ U : Finset V, 1 < U.card → U ≠ Finset.univ →
      4 ≤ ∑ x ∈ U, (((G.neighborFinset x).filter (fun y => y ∉ U)).card +
        (if x ∈ T then 1 else 0))) →
    (∃ f : V → Bool, (∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y)) →
    (¬ ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = 4) →
    (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ z, G.Adj u z ∧ G.Adj v z) →
    ∃ (k : ℕ) (x : V) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2.H1 := by
  classical
  intro h₁ h₂ V D _ _ a b hab _ ha hb hd hcuts hcolor
  obtain ⟨f, hf⟩ := hcolor

  have insertCard {α : Type} (A : Finset α) (x : α) (hx : x ∉ A) :
      (insert x A).card = A.card + 1 := by
    first
    | exact Finset.card_insert_of_notMem hx
    | exact Finset.card_insert_of_not_mem hx
    | exact?

  have indicators {α : Type} (A : Finset α) (P : α → Prop) [DecidablePred P] :
      (∑ x ∈ A, if P x then (1 : ℕ) else 0) = (A.filter P).card := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih =>
      by_cases hp : P x
      · have he : (insert x A).filter P = insert x (A.filter P) := by
          ext y
          by_cases hy : y = x
          · subst y
            simp [hp]
          · simp [hy]
        have hnot : x ∉ A.filter P := fun h => hx (Finset.mem_filter.mp h).1
        rw [Finset.sum_insert hx, if_pos hp, ih, he, insertCard _ _ hnot] <;> omega
      · have he : (insert x A).filter P = A.filter P := by
          ext y
          by_cases hy : y = x
          · subst y
            simp [hp]
          · simp [hy]
        rw [Finset.sum_insert hx, if_neg hp, ih, he, Nat.zero_add]

  have oneSum (A : Finset V) (t : V) :
      (∑ x ∈ A, if x = t then (1 : ℕ) else 0) = if t ∈ A then 1 else 0 := by
    rw [indicators]
    by_cases ht : t ∈ A
    · have he : A.filter (fun x => x = t) = {t} := by
        ext x
        by_cases h : x = t
        · subst x
          simp [ht]
        · simp [h]
      simp [he, ht]
    · have he : A.filter (fun x => x = t) = ∅ := by
        ext x
        by_cases h : x = t
        · subst x
          simp [ht]
        · simp [h]
      simp [he, ht]

  have partition {α : Type} (A : Finset α) (P : α → Prop) [DecidablePred P] :
      (A.filter P).card + (A.filter (fun x => ¬ P x)).card = A.card := by
    have hdisj : Disjoint (A.filter P) (A.filter (fun x => ¬ P x)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
    have he : A.filter P ∪ A.filter (fun x => ¬ P x) = A := by
      ext x
      by_cases h : P x <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, he]

  have memDN {x y : V} : y ∈ D.neighborFinset x ↔ D.Adj x y := by
    simp only [SimpleGraph.mem_neighborFinset]

  let N (U : Finset V) (x : V) := (D.neighborFinset x).filter (fun y => y ∉ U)
  let M (U : Finset V) (x : V) := (D.neighborFinset x).filter (fun y => y ∈ U)
  let loss (U : Finset V) (x : V) := (N U x).card + (if x = b then 1 else 0)
  let w (U : Finset V) := ∑ x ∈ U, loss U x

  have lower (U : Finset V) (hU : U.Nonempty) (haU : a ∉ U) : 3 ≤ w U := by
    let E : Finset (Σ _ : V, V) := U.sigma (N U)
    let pair (e : Σ _ : V, V) : V × V := (e.1, e.2)
    have hEc : E.card = ∑ x ∈ U, (N U x).card := by
      simp only [E, Finset.card_sigma]
    have hwE : w U = E.card + (if b ∈ U then 1 else 0) := by
      change (∑ x ∈ U, ((N U x).card + (if x = b then 1 else 0))) = _
      rw [Finset.sum_add_distrib, ← hEc, oneSum]
    have findEdge (p q : V × V) :
        ∃ e ∈ E, pair e ≠ p ∧ (b ∉ U → pair e ≠ q) := by
      by_contra hn
      apply hcuts U p q hU (Or.inl haU)
      intro x hx y hy hxy
      by_cases hp : (x, y) = p
      · exact Or.inl hp
      have he : (⟨x, y⟩ : Σ _ : V, V) ∈ E :=
        Finset.mem_sigma.mpr ⟨hx, Finset.mem_filter.mpr ⟨memDN.mpr hxy, hy⟩⟩
      have hbU : b ∉ U := by
        intro hin
        exact hn ⟨⟨x, y⟩, he, hp, fun hout => (hout hin).elim⟩
      by_cases hq : (x, y) = q
      · exact Or.inr ⟨hq, haU, hbU⟩
      · exact (hn ⟨⟨x, y⟩, he, hp, fun _ => hq⟩).elim
    obtain ⟨p, hp, _, _⟩ := findEdge (a, a) (a, a)
    obtain ⟨q, hq, hqp, _⟩ := findEdge (pair p) (pair p)
    have hq' : q ∈ E.erase p :=
      Finset.mem_erase.mpr ⟨fun h => hqp (congrArg pair h), hq⟩
    by_cases hbU : b ∈ U
    · have hpos : 0 < (E.erase p).card := Finset.card_pos.mpr ⟨q, hq'⟩
      rw [Finset.card_erase_of_mem hp] at hpos
      rw [hwE, if_pos hbU]
      omega
    · obtain ⟨r, hr, hrp, hrq⟩ := findEdge (pair p) (pair q)
      have hr' : r ∈ E.erase p :=
        Finset.mem_erase.mpr ⟨fun h => hrp (congrArg pair h), hr⟩
      have hr'' : r ∈ (E.erase p).erase q :=
        Finset.mem_erase.mpr ⟨fun h => hrq hbU (congrArg pair h), hr'⟩
      have hpos : 0 < ((E.erase p).erase q).card := Finset.card_pos.mpr ⟨r, hr''⟩
      rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp] at hpos
      rw [hwE, if_neg hbU]
      omega

  have degreeSplit (U : Finset V) (x : V) (hxa : x ≠ a) :
      (M U x).card + loss U x = 3 := by
    have hc : (M U x).card + (N U x).card = D.degree x := by
      simpa only [M, N, SimpleGraph.card_neighborFinset_eq_degree] using
        partition (D.neighborFinset x) (fun y => y ∈ U)
    have hxDeg : D.degree x + (if x = b then 1 else 0) = 3 := by
      by_cases hxb : x = b
      · subst x
        simp [hb]
      · simp [hxb, hd x hxa hxb]
    change (M U x).card + ((N U x).card + (if x = b then 1 else 0)) = 3
    rw [← Nat.add_assoc, hc]
    exact hxDeg

  have moved (U : Finset V) (x : V) (hx : x ∈ U) :
      w (U.erase x) + loss U x = w U + (M U x).card := by
    have rise (y : V) :
        loss (U.erase x) y = loss U y + (if D.Adj y x then 1 else 0) := by
      change (N (U.erase x) y).card + (if y = b then 1 else 0) =
        (N U y).card + (if y = b then 1 else 0) + (if D.Adj y x then 1 else 0)
      by_cases h : D.Adj y x
      · have he : N (U.erase x) y = insert x (N U y) := by
          ext z
          by_cases hz : z = x
          · subst z
            simp [N, Finset.mem_erase, h]
          · simp [N, Finset.mem_erase, hz]
        have hn : x ∉ N U y := by simp [N, hx]
        rw [he, insertCard _ _ hn, if_pos h] <;> omega
      · have he : N (U.erase x) y = N U y := by
          ext z
          by_cases hz : z = x
          · subst z
            simp [N, Finset.mem_erase, h]
          · simp [N, Finset.mem_erase, hz]
        rw [he, if_neg h, Nat.add_zero]
    have hind : (∑ y ∈ U.erase x, if D.Adj y x then (1 : ℕ) else 0) =
        (M U x).card := by
      rw [indicators]
      have he : (U.erase x).filter (fun y => D.Adj y x) = M U x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, M, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hy⟩, hadj⟩ => ⟨hadj.symm, hy⟩,
          fun ⟨hadj, hy⟩ => ⟨⟨hadj.ne.symm, hy⟩, hadj.symm⟩⟩
      rw [he]
    have hsum : w (U.erase x) = (∑ y ∈ U.erase x, loss U y) + (M U x).card := by
      calc
        _ = ∑ y ∈ U.erase x, (loss U y + (if D.Adj y x then 1 else 0)) :=
          Finset.sum_congr rfl (fun y _ => rise y)
        _ = _ := by rw [Finset.sum_add_distrib, hind]
    have herase : (∑ y ∈ U.erase x, loss U y) + loss U x = w U :=
      Finset.sum_erase_add U (loss U) hx
    omega

  let U₀ := (Finset.univ : Finset V).erase a
  have full : w Finset.univ = 1 := by
    calc
      _ = ∑ x ∈ (Finset.univ : Finset V), (if x = b then 1 else 0) :=
        Finset.sum_congr rfl (fun x _ => by simp [loss, N])
      _ = 1 := by simpa using oneSum (Finset.univ : Finset V) b
  have initW : w U₀ = 3 := by
    have he : w U₀ + loss Finset.univ a = w Finset.univ + (M Finset.univ a).card :=
      moved Finset.univ a (Finset.mem_univ a)
    have hLa : loss Finset.univ a = 0 := by simp [loss, N, hab]
    have hMa : (M Finset.univ a).card = 2 := by
      simpa [M, SimpleGraph.card_neighborFinset_eq_degree] using ha
    omega
  have initSize : 1 < U₀.card := by
    have hs : D.neighborFinset a ⊆ U₀ := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨(memDN.mp hy).ne.symm, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hs
    rw [SimpleGraph.card_neighborFinset_eq_degree, ha] at hc
    omega

  have hex : ∃ n : ℕ, ∃ S : Finset V,
      S.card = n ∧ 1 < S.card ∧ a ∉ S ∧ w S ≤ 3 :=
    ⟨U₀.card, U₀, rfl, initSize, by simp [U₀], initW.le⟩
  obtain ⟨S, hSCard, hSSize, haS, hwS⟩ := Nat.find_spec hex
  have wS : w S = 3 :=
    le_antisymm hwS (lower S (Finset.card_pos.mp (by omega)) haS)
  have maxLoss (x : V) (hx : x ∈ S) : loss S x ≤ 1 := by
    have hne : (S.erase x).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hx]
      omega
    have hl := lower (S.erase x) hne (fun h => haS (Finset.mem_erase.mp h).2)
    have hm := moved S x hx
    have hs := degreeSplit S x (fun h => haS (h ▸ hx))
    omega

  let G : SimpleGraph ↥S :=
    { Adj := fun x y => D.Adj x.val y.val
      symm := by
        first
        | intro x y h
        | constructor
          intro x y h
        exact (show D.Adj x.val y.val from h).symm
      loopless := by
        first
        | intro x h
        | constructor
          intro x h
        exact (show D.Adj x.val x.val from h).ne rfl }
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have memGN {x y : ↥S} : y ∈ G.neighborFinset x ↔ G.Adj x y := by
    simp only [SimpleGraph.mem_neighborFinset]
  let emb : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have memMap (U : Finset ↥S) (x : ↥S) : x.val ∈ U.map emb ↔ x ∈ U := by
    constructor
    · intro hx
      obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hx
      exact (Subtype.ext he : z = x) ▸ hz
    · intro hx
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have mapSub (U : Finset ↥S) : U.map emb ⊆ S := by
    intro y hy
    obtain ⟨z, _, he⟩ := Finset.mem_map.mp hy
    change z.val = y at he
    exact he ▸ z.property
  have mapUniv : (Finset.univ : Finset ↥S).map emb = S := by
    ext y
    refine ⟨fun hy => mapSub _ hy, fun hy => ?_⟩
    exact Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
  have inner (U : Finset ↥S) (x : ↥S) :
      ((G.neighborFinset x).filter (fun y => y ∈ U)).card =
        (M (U.map emb) x.val).card := by
    have he : ((G.neighborFinset x).filter (fun y => y ∈ U)).map emb =
        M (U.map emb) x.val := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hy
        change z.val = y at he
        subst y
        obtain ⟨hzG, hzU⟩ := Finset.mem_filter.mp hz
        have hadj : G.Adj x z := memGN.mp hzG
        exact Finset.mem_filter.mpr ⟨memDN.mpr hadj, (memMap U z).mpr hzU⟩
      · intro hy
        obtain ⟨hyD, hyU⟩ := Finset.mem_filter.mp hy
        obtain ⟨z, hzU, he⟩ := Finset.mem_map.mp hyU
        change z.val = y at he
        subst y
        have hadj : G.Adj x z := memDN.mp hyD
        exact Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨memGN.mpr hadj, hzU⟩, rfl⟩
    rw [← he, Finset.card_map]
  have degLoss (x : ↥S) : G.degree x + loss S x.val = 3 := by
    have hi := inner (Finset.univ : Finset ↥S) x
    rw [mapUniv] at hi
    have he : G.degree x = (M S x.val).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hi
    rw [he]
    exact degreeSplit S x.val (fun h => haS (h ▸ x.property))

  let T : Finset ↥S := Finset.univ.filter (fun x => loss S x.val = 1)
  have flag (x : ↥S) : (if x ∈ T then (1 : ℕ) else 0) = loss S x.val := by
    have hl := maxLoss x.val x.property
    by_cases h : loss S x.val = 1
    · simp [T, h]
    · have hz : loss S x.val = 0 := by omega
      simp [T, hz]
  have degT (x : ↥S) : G.degree x = if x ∈ T then 2 else 3 := by
    have hd' := degLoss x
    have ht := flag x
    by_cases hx : x ∈ T <;> simp [hx] at ht ⊢ <;> omega
  have eT : T.map emb = S.filter (fun x => loss S x = 1) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hy
      change x.val = y at he
      subst y
      exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
    · intro hy
      obtain ⟨hyS, hyL⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_map.mpr
        ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL⟩, rfl⟩
  have hSsum : w S = (S.filter (fun x => loss S x = 1)).card := by
    rw [← indicators]
    apply Finset.sum_congr rfl
    intro x hx
    have hl := maxLoss x hx
    by_cases h : loss S x = 1
    · simp [h]
    · have hz : loss S x = 0 := by omega
      simp [hz]
  have hTc : T.card = 3 := by
    calc
      T.card = (T.map emb).card := by rw [Finset.card_map]
      _ = w S := by rw [eT, hSsum]
      _ = 3 := wS

  have cutsG (U : Finset ↥S) (hU : 1 < U.card) (hproper : U ≠ Finset.univ) :
      4 ≤ ∑ x ∈ U, (((G.neighborFinset x).filter (fun y => y ∉ U)).card +
        (if x ∈ T then 1 else 0)) := by
    have hsub : U.map emb ⊆ S := mapSub U
    have hlt : (U.map emb).card < S.card := by
      by_contra hn
      have he := Finset.eq_of_subset_of_card_le hsub (by omega)
      apply hproper
      ext x
      simp only [Finset.mem_univ, iff_true]
      apply (memMap U x).mp
      rw [he]
      exact x.property
    have hcard : 1 < (U.map emb).card := by simpa only [Finset.card_map] using hU
    have hout : a ∉ U.map emb := fun h => haS (hsub h)
    have hbound : 4 ≤ w (U.map emb) := by
      by_contra hn
      have hmin : Nat.find hex ≤ (U.map emb).card :=
        Nat.find_min' hex ⟨U.map emb, rfl, hcard, hout, by omega⟩
      omega
    have he : w (U.map emb) =
        ∑ x ∈ U, (((G.neighborFinset x).filter (fun y => y ∉ U)).card +
          (if x ∈ T then 1 else 0)) := by
      change (∑ x ∈ U.map emb, loss (U.map emb) x) = _
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      change loss (U.map emb) x.val = _
      have hs := degreeSplit (U.map emb) x.val (fun h => haS (h ▸ x.property))
      have hi := partition (G.neighborFinset x) (fun y => y ∈ U)
      rw [SimpleGraph.card_neighborFinset_eq_degree, inner U x] at hi
      have hg := degLoss x
      have ht := flag x
      omega
    exact he ▸ hbound

  let col (x : ↥S) := f x.val
  have proper (x y : ↥S) (h : G.Adj x y) : col x ≠ col y := hf _ _ h
  let L : Finset ↥S := Finset.univ.filter (fun x => col x = false)
  let R : Finset ↥S := Finset.univ.filter (fun x => col x = true)
  have neighbors (d : Bool) (x : ↥S) (hx : col x = d) :
      (∑ y ∈ (Finset.univ : Finset ↥S).filter (fun y => col y = !d),
        if G.Adj x y then (1 : ℕ) else 0) = G.degree x := by
    rw [indicators, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hy : col y ≠ d := fun h' => (proper x y h) (hx.trans h'.symm)
    cases d <;> cases he : col y <;> simp [he] at hy ⊢
  have balance : (∑ x ∈ L, G.degree x) = ∑ y ∈ R, G.degree y := by
    calc
      _ = ∑ x ∈ L, ∑ y ∈ R, if G.Adj x y then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (neighbors false x (Finset.mem_filter.mp hx).2).symm
      _ = ∑ y ∈ R, ∑ x ∈ L, if G.Adj x y then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ y ∈ R, ∑ x ∈ L, if G.Adj y x then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        by_cases hxy : G.Adj x y
        · simp [hxy, hxy.symm]
        · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
          simp [hxy, hyx]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y hy
        exact neighbors true y (Finset.mem_filter.mp hy).2
  have side (U : Finset ↥S) :
      (∑ x ∈ U, G.degree x) + (U.filter (fun x => x ∈ T)).card = 3 * U.card := by
    rw [← indicators, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [flag x]
        exact degLoss x
      _ = _ := by simp [Nat.mul_comm]
  have eL : L.filter (fun x => x ∈ T) = T.filter (fun x => col x = false) := by
    ext x
    simp [L, and_comm]
  have eR : R.filter (fun x => x ∈ T) = T.filter (fun x => ¬ col x = false) := by
    ext x
    cases h : col x <;> simp [R, h]
  have three := partition T (fun x => col x = false)
  rw [← eL, ← eR, hTc] at three
  have zeroSide : (L.filter (fun x => x ∈ T)).card = 0 ∨
      (R.filter (fun x => x ∈ T)).card = 0 := by
    have hL := side L
    have hR := side R
    rcases lt_trichotomy L.card R.card with h | h | h
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (by omega)
  have mono : ∀ x ∈ T, ∀ y ∈ T, col x = col y := by
    rcases zeroSide with hL | hR
    · have hc (x : ↥S) (hx : x ∈ T) : col x = true := by
        cases he : col x with
        | false =>
          have hp : 0 < (L.filter (fun z => z ∈ T)).card :=
            Finset.card_pos.mpr ⟨x, by simp [L, he, hx]⟩
          omega
        | true => rfl
      exact fun x hx y hy => (hc x hx).trans (hc y hy).symm
    · have hc (x : ↥S) (hx : x ∈ T) : col x = false := by
        cases he : col x with
        | false => rfl
        | true =>
          have hp : 0 < (R.filter (fun z => z ∈ T)).card :=
            Finset.card_pos.mpr ⟨x, by simp [R, he, hx]⟩
          omega
      exact fun x hx y hy => (hc x hx).trans (hc y hy).symm

  have sol : ∃ (k : ℕ) (x : ↥S) (c : G.Walk x x),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    by_cases h4 : ∃ (x : ↥S) (c : G.Walk x x), c.IsCycle ∧ c.length = 4
    · obtain ⟨x, c, hc, hl⟩ := h4
      exact ⟨2, x, c, by decide, hc, by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hl⟩
    · by_cases hcommon : ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ z, G.Adj u z ∧ G.Adj v z
      · exact h₂ ↥S G T hTc degT cutsG ⟨col, proper, mono⟩ h4 hcommon
      · exact h₁ ↥S G T hTc degT cutsG ⟨col, proper, mono⟩ h4 hcommon
  obtain ⟨k, x, c, hk, hc, hlen⟩ := sol
  let incl : SimpleGraph.Hom G D := ⟨Subtype.val, fun h => h⟩
  have hinj : Function.Injective incl := Subtype.val_injective
  refine ⟨k, x.val, c.map incl, hk, ?_, ?_⟩
  · first
    | exact hc.map hinj
    | exact (SimpleGraph.Walk.isCycle_map_iff_of_injective (f := incl) (p := c) hinj).mpr hc
    | exact (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := incl) (p := c) hinj).mpr hc
    | apply SimpleGraph.Walk.IsCycle.map <;> assumption
    | exact?
  · simpa only [SimpleGraph.Walk.length_map] using hlen

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1

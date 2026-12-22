import OMAStatements.S_mo_243955

-- Credit: @menelikbaye-digitalmethod

open Finset

private lemma saturated {n k m : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    (E : Fin n → Fin n → Prop) (a b : Fin m → Fin k ↪ Fin n)
    (hi : Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)))
    (he : ∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y))
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l)
    (hbig : n*(n+1-k) ≤ m*k) :
    ∀ i j y, ¬E (a i j) y → y ∈ Set.range (b i) := by
  classical
  let N (x : Fin n) := univ.filter (E x)
  let forbidden (i : Fin m) (j : Fin k) := (univ.erase j).map (b i)
  have avoid (i j) : N (a i j) ⊆ (forbidden i j)ᶜ := by
    intro y hy
    apply mem_compl.mpr
    rintro h
    obtain ⟨l,hl,rfl⟩ := mem_map.mp h
    exact (mem_erase.mp hl).1 (((hind i j l).mp (mem_filter.mp hy).2).symm)
  have room (i j) : ((forbidden i j)ᶜ).card = n+1-k := by
    simp [forbidden,Finset.card_compl]
    omega
  have cap (x : Fin n) : (N x).card ≤ n+1-k := by
    by_cases h : (N x).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨i,j,hh⟩ := (he x y).mp (mem_filter.mp hy).2
      rw [← (Prod.mk.inj hh).1]
      exact (card_le_card (avoid i j)).trans_eq (room i j)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have total : m*k = ∑ x, (N x).card := by
    rw [← card_sigma]
    convert card_bij (s := (univ : Finset (Fin m × Fin k))) (t := univ.sigma N)
      (fun p _ => Sigma.mk (a p.1 p.2) (b p.1 p.2))
      (fun p _ => mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _, (hind _ _ _).2 rfl⟩⟩)
      (fun p _ q _ h => hi (congrArg (fun z : (_ : Fin n) × Fin n => (z.1,z.2)) h))
      (fun z hz => by
        obtain ⟨i,j,h⟩ := (he _ _).mp (mem_filter.mp (mem_sigma.mp hz).2).2
        refine ⟨(i,j),mem_univ _,?_⟩
        cases z
        exact congrArg (fun w : Fin n × Fin n => (⟨w.1,w.2⟩ : (_ : Fin n) × Fin n)) h)
      using 1 <;> simp
  have regular (x : Fin n) : (N x).card = n+1-k := by
    by_contra h
    have hlt := sum_lt_sum (s := (univ : Finset (Fin n)))
      (g := fun _ => n+1-k) (fun i _ => cap i) ⟨x,mem_univ _,lt_of_le_of_ne (cap x) h⟩
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← total] at hlt
    omega
  intro i j y h
  have eqn := eq_of_subset_of_card_le (avoid i j) (le_of_eq ((room i j).trans (regular _).symm))
  have hn : y ∉ N (a i j) := by simpa [N] using h
  rw [eqn] at hn
  have hy : y ∈ forbidden i j := by simpa using hn
  obtain ⟨l,_,eq⟩ := mem_map.mp hy
  exact ⟨l,eq⟩

theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  classical
  intro n k m hk hkn _ E a b hi he hind
  by_contra! hbig
  have rows := saturated hk hkn E a b hi he hind hbig
  have cols := saturated hk hkn (fun x y => E y x) b a
    (fun p q h => hi (congrArg Prod.swap h))
    (fun x y => by simpa only [Prod.mk.injEq, and_comm] using he y x)
    (fun i j l => (hind i l j).trans eq_comm) hbig
  have hm : 0 < m := by
    by_contra! h
    have : m=0 := by omega
    rw [this,zero_mul] at hbig
    exact (not_le_of_gt (Nat.mul_pos (by omega) (by omega))) hbig
  let i : Fin m := ⟨0,hm⟩
  let j : Fin k := ⟨0,by omega⟩
  have hex : ∃ w, w ∉ Set.range (a i) := by
    by_contra! hall
    have := Fintype.card_le_of_surjective (a i) hall
    simp at this
    omega
  obtain ⟨w,hw⟩ := hex
  have crossEdge (r : Fin k) : E w (b i r) := by
    by_contra hn
    exact hw (cols i r w hn)
  obtain ⟨t,p,hp⟩ := (he _ _).mp (crossEdge j)
  obtain ⟨hw',hv'⟩ := Prod.mk.inj hp
  have hcard : 1 < ((univ : Finset (Fin k)).erase p).card := by simp; omega
  obtain ⟨r,hr,s,hs,hrs⟩ := one_lt_card.mp hcard
  have hn1 : ¬E (a t r) (b i j) := by
    rw [← hv',hind]
    exact (mem_erase.mp hr).1
  obtain ⟨l,hl⟩ := cols i j _ hn1
  have hn2 : ¬E (a i l) (b t s) := by rwa [hl,hind]
  obtain ⟨q,hq⟩ := rows i l _ hn2
  have hc := crossEdge q
  rw [hq,← hw',hind] at hc
  exact (mem_erase.mp hs).1 hc.symm

import OMAReductions.R_arxiv_2402_01471_R2_H4_R1

/-!
# Reduction arxiv-2402.01471.R2.H4.R1.H2.R1

Credit: @gityosnax

Step H2 of arxiv-2402.01471.R2.H4.R1: the base `8 ≤ k ≤ 11` of the induction for the case `l ≥ 2k - 2`,
`a_{k-2} ≥ 2k - 4` of the Freiman-Lev conjecture, given the bounds of the other three regimes. Proved here:
`k = 9` in full (collision-cover certificates), and for `k = 9, 10, 11` the bridge from a set `A` to its
increasing enumeration: either an end of `A` is exposed three times, and the set peels to a smaller one where the
other regimes or the smaller base apply, or both ends are generated and the cover statement applies. The steps
are the finite cover certificates for `k = 8, 10, 11`:

* H1: `k = 8` (no generation needed, diameter threshold 11);
* H2: the cover for `k = 10`;
* H3: the cover for `k = 11` with root `a_0 + a_4 = a_1 + a_3`;
* H4: the cover for `k = 11` with root `a_0 + a_4 = a_2 + a_3` (generation forces one of the two roots).

Written proof: Proposition 16 and Corollary 17 of the accompanying notes, with the certificates of Lemma 13.
-/

namespace OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1

/-- Proposition 16 at `n = 8`: a primitive 8-element set containing `0` and an element at least 11 has at least
17 restricted sums. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), A.card = 8 → 0 ∈ A → l ∈ A → A.gcd id = 1 → 11 ≤ l →
    17 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card

/-- The collision cover for `k = 10`: an increasing, normalized, primitive `a` with diameter at least 15 whose
elements from the fourth on are generated at both ends (each is a sum of two earlier elements, and reflected)
has at least 23 restricted sums. -/
def H2 : Prop :=
  ∀ (a : Fin 10 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 15 ≤ a 9 →
    (∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 10, i.val + 3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i + a 9 = a p + a q) →
    23 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card

/-- The collision cover for `k = 11` (diameter at least 17), first root family `a_0 + a_4 = a_1 + a_3`:
at least 26 restricted sums. -/
def H3 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 1 + a 3 →
    26 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card

/-- The collision cover for `k = 11` (diameter at least 17), second root family `a_0 + a_4 = a_2 + a_3`:
at least 26 restricted sums. -/
def H4 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 2 + a 3 →
    26 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card


/-! ## `k = 9`: the cover and the bridge -/

namespace H4Base9
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2



open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

-- Lemma 13: two different increasing pairs with equal sums are nested.
private lemma nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (p q : Fin k × Fin k) (hn : p ≠ q)
    (he : a p.1 + a p.2 = a q.1 + a q.2) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · left
    refine ⟨h, ?_⟩
    have hh := hs h
    apply hs.lt_iff_lt.mp
    omega
  · have ht : p.2 = q.2 := hs.injective (by rw [h] at he; omega)
    exact False.elim (hn (Prod.ext h ht))
  · right
    refine ⟨h, ?_⟩
    have hh := hs h
    apply hs.lt_iff_lt.mp
    omega

private lemma adjacent (a : Fin 9 → ℕ) (hs : StrictMono a) :
    a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 6 ∧ a 6 < a 7 ∧ a 7 < a 8 :=
  ⟨hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide)⟩

-- Lemma 15: primitive integer scaling, using an integral scale.
private lemma primitive_scale {k : ℕ} (a v : Fin k → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1)
    (hv : ∀ i, a i = v i * d) : a = v := by
  have hd : d ∣ (Finset.univ.image a).gcd id := Finset.dvd_gcd_iff.mpr (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change d ∣ a i
    rw [hv i]
    exact dvd_mul_left d (v i))
  rw [hg] at hd
  have hd := Nat.eq_one_of_dvd_one hd
  funext i
  rw [hv i, hd, Nat.mul_one]

private lemma terminal (a v : Fin 9 → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1) (hl : 13 ≤ a 8)
    (hb : (restrictedSumset (Finset.univ.image a)).card < 20)
    (hv : ∀ i, a i = v i * d)
    (hc : v 8 < 13 ∨ 20 ≤ (restrictedSumset (Finset.univ.image v)).card) : False := by
  have he := primitive_scale a v d hg hv
  subst a
  rcases hc with hc | hc <;> omega




open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
private lemma collision_auto {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin k × Fin k)) (hn : P.Nodup) (hv : ∀ p ∈ P, p.1 < p.2)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ p ∈ P, ∃ q ∈ P, p.1 < q.1 ∧ q.2 < p.2 ∧
      a p.1+a p.2=a q.1+a q.2 := by
  have hcard : (restrictedSumset (Finset.univ.image a)).card < P.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hn]
  obtain ⟨p, hp, q, hq, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun p => a p.1 + a p.2) (by
        intro p hp
        have hp := List.mem_toFinset.mp hp
        exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1, by simp, rfl⟩)
          (Finset.mem_image.mpr ⟨p.2, by simp, rfl⟩) (hs (hv p hp)).ne)
  have hp := List.mem_toFinset.mp hp
  have hq := List.mem_toFinset.mp hq
  rcases nested_collision a hs p q hne he with h | h
  · exact ⟨p,hp,q,hq,h.1,h.2,he⟩
  · exact ⟨q,hq,p,hp,h.1,h.2,he.symm⟩




open OMA.S_arxiv_2402_01471

private lemma collision_filtered {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin (k*k)))
    (hn : (P.map fun p => (p.divNat, p.modNat)).Nodup)
    (hv : ∀ p ∈ P, p.divNat < p.modNat)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ r ∈ P.flatMap (fun p =>
      (P.filter fun q => p.divNat < q.divNat ∧ q.modNat < p.modNat).map
        (fun q => (p.divNat,q.divNat,q.modNat,p.modNat))),
      a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs
    (P.map fun p => (p.divNat,p.modNat)) hn (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hv q hq) (by simpa using hb)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  refine ⟨(u.divNat,v.divNat,v.modNat,u.modNat), ?_, he⟩
  apply List.mem_flatMap.mpr
  refine ⟨u,hu,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨hv, by simpa using And.intro hi hj⟩





-- Lemma 13 in gap coordinates, once the interval sums are supplied.
private lemma gap_collision (ai aj ah ax left right : ℤ)
    (hl : left = aj-ai) (hr : right = ax-ah) :
    ai+ax=aj+ah ↔ right-left=0 := by omega

private lemma gap_interval_collision (a : ℕ → ℤ) (i j h t : ℕ)
    (hij : i ≤ j) (hht : h ≤ t) :
    a i+a t=a j+a h ↔
      (∑ q ∈ Finset.Ico h t, (a (q+1)-a q)) -
        (∑ q ∈ Finset.Ico i j, (a (q+1)-a q)) = 0 := by
  rw [Finset.sum_Ico_sub a hht, Finset.sum_Ico_sub a hij]
  omega

-- The four distinct indices can be labelled by four-element subsets.
private lemma candidate_count : ((Finset.range 8).powersetCard 4).card = 70 := by decide

private lemma common_divisor_gaps (a : ℕ → ℕ) (k d : ℕ) (hz : a 0 = 0)
    (ha : ∀ i, i < k → a i ≤ a (i+1)) :
    (∀ i, i ≤ k → d ∣ a i) ↔ (∀ i, i < k → d ∣ a (i+1)-a i) := by
  constructor
  · intro h i hi
    exact Nat.dvd_sub (h (i+1) (by omega)) (h i (by omega))
  · intro h i
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hd := Nat.dvd_add hp (h i (by omega))
      have he : a i+(a (i+1)-a i) = a (i+1) := by
        have := ha i (by omega)
        omega
      rwa [he] at hd

private lemma gap_gcd (a : ℕ → ℕ) (k : ℕ) (hz : a 0 = 0)
    (ha : ∀ i, i < k → a i ≤ a (i+1)) :
    ((Finset.range (k+1)).image a).gcd id =
      (Finset.range k).gcd (fun i => a (i+1)-a i) := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro i hi
    have hi := Finset.mem_range.mp hi
    exact Nat.dvd_sub
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr (by omega), rfl⟩)
        (f := id))
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
        (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have h := (common_divisor_gaps a k
      ((Finset.range k).gcd (fun i => a (i+1)-a i)) hz ha).mpr
      (fun j hj => Finset.gcd_dvd (Finset.mem_range.mpr hj))
    exact h i (by have := Finset.mem_range.mp hi; omega)

-- Lemma 14: well-founded replay of the cover rule.
private lemma cover_induction {V : Type*} (height : V → ℕ) (I : V → Prop)
    (step : ∀ u, I u → ∃ v, height v < height u ∧ I v) : ∀ u, ¬ I u := by
  have h : ∀ n, ∀ u, height u = n → ¬ I u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu hi
      obtain ⟨v,hv,hvi⟩ := step u hi
      exact ih (height v) (by omega) v rfl hvi
  exact fun u => h (height u) u rfl

-- Lemma 15: an integer linear witness preserves every annihilated row.
private lemma linear_witness {d m : ℕ} (g v : Fin d → ℤ)
    (r : Fin m → Fin d → ℤ) (z : Fin m → ℤ) (D : ℤ) (hD : 0 < D)
    (hc : ∀ j, D*v j = ∑ i, z i*r i j)
    (hr : ∀ i, ∑ j, r i j*g j = 0) : ∑ j, v j*g j = 0 := by
  have h : D*(∑ j, v j*g j) = 0 := by
    calc
      D*(∑ j, v j*g j) = ∑ j, (D*v j)*g j := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, z i*r i j)*g j := by simp_rw [hc]
      _ = ∑ i, z i*(∑ j, r i j*g j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hr]
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hD)

private lemma positive_rejection {d : ℕ} (g v : Fin d → ℤ)
    (hg : ∀ i, 0 < g i) (hv : ∀ i, 0 ≤ v i) (hp : ∃ i, 0 < v i)
    (hz : ∑ i, v i*g i = 0) : False := by
  have h : 0 < ∑ i, v i*g i := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hv i) (hg i).le
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i, Finset.mem_univ i, mul_pos hi (hg i)⟩
  omega



private lemma pair_count {k : ℕ} (a : Fin k → ℕ) (P : List (Fin (k*k)))
    (hv : ∀ p ∈ P, a p.divNat ≠ a p.modNat)
    (hn : (P.map fun p => a p.divNat+a p.modNat).Nodup) :
    P.length ≤ (restrictedSumset (Finset.univ.image a)).card := by
  have he : (P.map fun p => a p.divNat+a p.modNat).toFinset.card=P.length := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
  rw [← he]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.divNat,by simp,rfl⟩)
    (Finset.mem_image.mpr ⟨p.modNat,by simp,rfl⟩) (hv p hp)
private lemma third_left (a : Fin 9 → ℕ) (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 3=a 1+a 2 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 1 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_left (a : Fin 9 → ℕ) (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 4=a 1+a 2 ∨ a 0+a 4=a 1+a 3 ∨ a 0+a 4=a 2+a 3 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma generation_left (a : Fin 9 → ℕ) (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 5=a 1+a 2 ∨ a 0+a 5=a 1+a 3 ∨ a 0+a 5=a 1+a 4 ∨ a 0+a 5=a 2+a 3 ∨ a 0+a 5=a 2+a 4 ∨ a 0+a 5=a 3+a 4 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 5 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 4 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma third_right (a : Fin 9 → ℕ) (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    a 5+a 8=a 6+a 7 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 5 (by decide)
  have hpv : p.val ∈ Finset.Icc 6 6 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 7 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_right (a : Fin 9 → ℕ) (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    a 4+a 8=a 5+a 6 ∨ a 4+a 8=a 5+a 7 ∨ a 4+a 8=a 6+a 7 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 5 6 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 6 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma generation_right (a : Fin 9 → ℕ) (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    a 3+a 8=a 4+a 5 ∨ a 3+a 8=a 4+a 6 ∨ a 3+a 8=a 4+a 7 ∨ a 3+a 8=a 5+a 6 ∨ a 3+a 8=a 5+a 7 ∨ a 3+a 8=a 6+a 7 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 3 (by decide)
  have hpv : p.val ∈ Finset.Icc 4 6 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 5 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
section Nodes
variable (a : Fin 9 → ℕ)
  (H : StrictMono a ∧ a 0=0 ∧ (Finset.univ.image a).gcd id=1 ∧
    13 ≤ a 8 ∧ (restrictedSumset (Finset.univ.image a)).card < 20 ∧
    (∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) ∧ (∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q))
include H

private lemma n2 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,11,12,13,14,21,22,24,23,32,33,41,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega

private lemma n1 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,6,3,4,5,14,15,24,23,25,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n2 a H e0 e1 e2 e3 e4 (by omega)

private lemma n5 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 7) (e6: a 0+a 7=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n4 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,7,3,4,13,5,14,23,15,24,34,33,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n5 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n6 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,6,3,4,15,5,14,24,16,25,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega

private lemma n7 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [3,4,13,15,5,14,23,25,24,32,33,34,35,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n3 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n7 a H e0 e1 e2 e3 e4 (by omega) | exact n6 a H e0 e1 e2 e3 e4 (by omega) | exact n4 a H e0 e1 e2 e3 e4 (by omega)

private lemma n10 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 4+a 7) (e6: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n9 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,15,21,22,23,14,24,34,33,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he
  all_goals first | omega | exact n10 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n8 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n9 a H e0 e1 e2 e3 e4 (by omega)

private lemma n13 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 4+a 7) (e6: a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,7,8,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n12 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,4,14,21,22,23,25,5,24,34,33,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n13 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n11 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n12 a H e0 e1 e2 e3 e4 (by omega)

private lemma n0 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n1 a H e0 e1 e2 e3 (by omega) | exact n3 a H e0 e1 e2 e3 (by omega) | exact n8 a H e0 e1 e2 e3 (by omega) | exact n11 a H e0 e1 e2 e3 (by omega)

private lemma n17 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n18 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n19 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n20 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n21 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n16 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,7,3,4,16,5,6,25,15,24,34,33,42,43,51,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n17 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n18 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n19 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n20 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n21 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n23 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n24 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n25 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n26 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n22 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,4,5,17,14,15,25,23,24,26,33,42,35,51,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n23 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n24 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n25 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n26 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n28 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) (e6: a 1+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n29 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) (e6: a 1+a 7=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n30 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) (e6: a 1+a 8=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,6,7,8,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n27 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,15,16,17,21,22,23,24,25,26,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n17 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n23 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n28 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n29 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n30 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n32 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 6) (e6: a 0+a 7=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n33 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 6) (e6: a 0+a 7=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n31 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,7,3,4,5,6,15,21,22,23,24,33,25,35,34,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n32 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n33 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n24 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n18 a H e0 e1 e2 e3 e4 (by omega) (by omega)

private lemma n35 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 5+a 6) (e6: a 1+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n34 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,15,21,22,23,24,34,33,42,43,25,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n19 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n25 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n35 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n15 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,21,22,25,23,24,34,33,42,43,51,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n16 a H e0 e1 e2 e3 e4 (by omega) | exact n22 a H e0 e1 e2 e3 e4 (by omega) | exact n27 a H e0 e1 e2 e3 e4 (by omega) | exact n31 a H e0 e1 e2 e3 e4 (by omega) | exact n34 a H e0 e1 e2 e3 e4 (by omega)

private lemma n38 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 5+a 6) (e6: a 2+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,11,12] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n39 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 5+a 6) (e6: a 2+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,9,10,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n37 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,11,12,13,21,22,23,26,31,32,33,41,42,43,51,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n17 a H e0 e1 e2 e3 (by omega) (by omega) (by omega) | exact n38 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n39 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n41 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 6) (e6: a 2+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,10,11] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n40 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,11,12,13,21,22,23,24,31,32,33,41,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n41 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n42 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,6,3,4,13,5,14,15,24,25,26,33,34,35,42,51,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n36 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n42 a H e0 e1 e2 e3 e4 (by omega) | exact n40 a H e0 e1 e2 e3 e4 (by omega) | exact n16 a H e0 e1 e2 e3 (by omega) (by omega) | exact n37 a H e0 e1 e2 e3 e4 (by omega)

private lemma n45 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 5+a 6) (e6: a 2+a 6=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,8,9,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n44 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,4,21,5,6,24,26,14,15,25,16,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n45 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n43 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n44 a H e0 e1 e2 e3 e4 (by omega)

private lemma n47 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,3,4,14,21,22,23,24,26,5,6,25,15,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n46 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n47 a H e0 e1 e2 e3 e4 (by omega)

private lemma n14 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n15 a H e0 e1 e2 e3 (by omega) | exact n36 a H e0 e1 e2 e3 (by omega) | exact n43 a H e0 e1 e2 e3 (by omega) | exact n46 a H e0 e1 e2 e3 (by omega)

private lemma n50 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,3,12,13,14,4,22,24,23,32,33,34,35,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n49 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n50 a H e0 e1 e2 e3 e4 (by omega)

private lemma n53 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 2+a 8=a 4+a 5) (e6: a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n52 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 2+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,22,23,25,14,24,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n53 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n51 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,22,23,26,14,32,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n52 a H e0 e1 e2 e3 e4 (by omega)

private lemma n55 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,3,12,13,14,4,22,23,24,5,32,34,33,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n54 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n55 a H e0 e1 e2 e3 e4 (by omega)

private lemma n48 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n49 a H e0 e1 e2 e3 (by omega) | exact n51 a H e0 e1 e2 e3 (by omega) | exact n54 a H e0 e1 e2 e3 (by omega)

private lemma n59 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 5+a 6) (e6: a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n58 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,17,4,22,23,24,33,25,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n59 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n61 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 6) (e6: a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n60 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,4,22,25,23,24,33,34,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he
  all_goals first | omega | exact n61 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n63 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 5) (e6: a 4+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n62 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,4,22,23,32,33,34,41,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n63 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n57 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n62 a H e0 e1 e2 e3 e4 (by omega) | exact n60 a H e0 e1 e2 e3 e4 (by omega) | exact n58 a H e0 e1 e2 e3 e4 (by omega)

private lemma n65 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 2+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,22,23,24,14,32,34,33,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he
  all_goals first | omega

private lemma n64 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,5,23,24,25,26,14,15,34,33,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n65 a H e0 e1 e2 e3 e4 (by omega)

private lemma n67 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [12,13,14,15,17,4,22,23,25,5,32,33,24,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n66 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n67 a H e0 e1 e2 e3 e4 (by omega)

private lemma n56 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n57 a H e0 e1 e2 e3 (by omega) | exact n64 a H e0 e1 e2 e3 (by omega) | exact n66 a H e0 e1 e2 e3 (by omega)

end Nodes
theorem cover9 (a : Fin 9 → ℕ) (hs : StrictMono a) (hz : a 0=0)
    (hg : (Finset.univ.image a).gcd id=1) (hl : 13 ≤ a 8)
    (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    20 ≤ (restrictedSumset (Finset.univ.image a)).card := by
  by_contra hn
  have hb : (restrictedSumset (Finset.univ.image a)).card < 20 := by omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have et := third_left a hgl
  have er := third_right a hgr
  have fr := fourth_right a hgr
  have fl := fourth_left a hgl
  rcases fl with fl | fl | fl
  all_goals rcases fr with fr | fr | fr
  all_goals first | omega | exact n0 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n14 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n48 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n56 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega)
private lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  aesop

private lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

private lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

private lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      t + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

private lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

private lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

private lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

private lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

private lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

private lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

private lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

private lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hdl := Finset.gcd_dvd hlR (f := id)
    have hda := Finset.gcd_dvd haR (f := id)
    have hh := Nat.dvd_sub hdl hda
    simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))

private lemma restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    restrictedSumset (insert t A) = restrictedSumset A ∪ A.image (fun a => t+a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hat | haA
    · subst a
      have hbA := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hbA,rfl⟩)
    · rcases Finset.mem_insert.mp hb with hbt | hbA
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,haA,by omega⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haA hbA hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
        (fun he => ht (he ▸ ha))

private lemma endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at he
  rw [he]
  exact Finset.union_sdiff_self_eq_union.symm

private lemma endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)

private lemma left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [Nat.zero_add, Finset.image_id'] using endpoint_count A 0 h0

private lemma normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

private lemma pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

private lemma two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    ({x,y} : Finset ℕ) ⊆ A.erase 0 \ restrictedSumset (A.erase 0) := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hx⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hy⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega

private lemma left_exposure_ge_two (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    2 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  have hh := Finset.card_le_card (two_left_exposed A x y hx hy hx0 hxy hmin hnext)
  simpa [Finset.card_pair hxy.ne] using hh

private lemma left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card = 2 ↔
      ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0) := by
  have hsub := two_left_exposed A x y hx hy hx0 hxy hmin hnext
  have hp : ({x,y} : Finset ℕ).card = 2 := Finset.card_pair hxy.ne
  constructor
  · intro hc a ha ha0 hax hay
    have he : ({x,y} : Finset ℕ) = A.erase 0 \ restrictedSumset (A.erase 0) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hh
    have hm : a ∈ ({x,y} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨ha0,ha⟩,hh⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    tauto
  · intro hg
    have hrev : A.erase 0 \ restrictedSumset (A.erase 0) ⊆ ({x,y} : Finset ℕ) := by
      intro a ha
      obtain ⟨haP,hn⟩ := Finset.mem_sdiff.mp ha
      by_cases hax : a = x
      · simp [hax]
      by_cases hay : a = y
      · simp [hay]
      exact False.elim (hn (hg a (Finset.mem_of_mem_erase haP)
        (Finset.ne_of_mem_erase haP) hax hay))
    rw [Finset.Subset.antisymm hrev hsub, hp]

private lemma left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (_hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hg : A.gcd id = 1)
    (hd : 1 < ((A.erase 0).image (fun a => a-x)).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let P := A.erase 0
  let d := (P.image (fun a => a-x)).gcd id
  have hdx (a : ℕ) (ha : a ∈ P) : d ∣ a-x :=
    Finset.gcd_dvd (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (f := id)
  have hnd : ¬ d ∣ x := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have haP : a ∈ P := Finset.mem_erase.mpr ⟨ha0,ha⟩
        have hh := Nat.dvd_add h (hdx a haP)
        have hm := hmin a haP
        simpa only [id_eq, Nat.add_sub_of_le hm] using hh)
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hmod (a : ℕ) (ha : a ∈ P) : a % d = x % d := by
    have he : a = x+(a-x) := by have := hmin a ha; omega
    conv_lhs => rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdx a ha)]
    simp
  have hdis : Disjoint (restrictedSumset P) P := by
    apply Finset.disjoint_left.mpr
    intro s hs hp
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    have hh : (x+x) % d = x % d := by
      calc
        (x+x)%d = (a+b)%d := by rw [Nat.add_mod x x d, Nat.add_mod a b d, hmod a ha, hmod b hb]
        _ = x%d := by rw [he]; exact hmod s hp
    have hzero : x % d = 0 := by
      have hxlt : x % d < d := Nat.mod_lt x (by change 1 < d at hd; omega)
      rw [Nat.add_mod] at hh
      by_cases hr : d ≤ x%d+x%d
      · rw [Nat.mod_eq_sub_mod hr, Nat.mod_eq_of_lt (by omega)] at hh
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
    exact hnd (Nat.dvd_of_mod_eq_zero hzero)
  have hc : P.card = A.card-1 := Finset.card_erase_of_mem h0
  have hu : restrictedSumset A = restrictedSumset P ∪ P := by
    have he := restricted_insert P 0 (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h0] at he
    simpa only [Nat.zero_add, Finset.image_id'] using he
  have hb := two_mul_card_sub_three_le P (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis]
  omega

private lemma right_gcd_bound (A : Finset ℕ) (l : ℕ) (hk : 3 ≤ A.card) (hl : l ∈ A)
    (hg : A.gcd id = 1) (hd : 1 < (A.erase l).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let Q := A.erase l
  let d := Q.gcd id
  have hnd : ¬ d ∣ l := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases he : a = l
      · simpa [he] using h
      · exact Finset.gcd_dvd (Finset.mem_erase.mpr ⟨he,ha⟩) (f := id))
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hdis : Disjoint (restrictedSumset Q) (Q.image (fun a => l+a)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp ht
    have haD : d ∣ a := Finset.gcd_dvd ha (f := id)
    have hbD : d ∣ b := Finset.gcd_dvd hb (f := id)
    have hcD : d ∣ c := Finset.gcd_dvd hc (f := id)
    have hsD : d ∣ l+c := by rw [hce, ← he]; exact Nat.dvd_add haD hbD
    exact hnd (by simpa using Nat.dvd_sub hsD hcD)
  have hc : Q.card = A.card-1 := Finset.card_erase_of_mem hl
  have hu := restricted_insert Q l (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hl] at hu
  have hb := two_mul_card_sub_three_le Q (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (add_right_injective l)]
  omega

private lemma reflection_h3 (hH3 : OMA.R_arxiv_2402_01471_R2.H3) (A : Finset ℕ) (l x : ℕ)
    (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2*A.card ≤ l+2)
    (hmin : ∀ a ∈ A, a ≠ 0 → x ≤ a) (hsmall : l-x+5 ≤ 2*A.card) :
    3*A.card-7 ≤ (restrictedSumset A).card := by
  have hc := reflect_card A l hA
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
  have hgR : (A.image (fun a => l-a)).gcd id = 1 := by rw [reflect_gcd A l h0 hl hA,hg]
  have hh := hH3 (A.image (fun a => l-a)) l (by omega) h0R hlR
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; omega) hgR (by omega)
    (by
      intro a ha hne
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb0 : b ≠ 0 := by intro he; subst b; simp at hne
      have := hmin b hb hb0
      omega)
  rw [reflect_sum_card A l hA,hc] at hh
  exact hh

private lemma pair_upper (Q : Finset ℕ) (u v : ℕ) (hmax : ∀ a ∈ Q, a ≤ v)
    (hnext : ∀ a ∈ Q, a ≠ v → a ≤ u) {s : ℕ} (hs : s ∈ restrictedSumset Q) : s ≤ u+v := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hbv := hmax b hb
  have hau := hnext a ha (by omega)
  omega

private lemma two_right_exposed (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ({l+u,l+v} : Finset ℕ) ⊆
      (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) := by
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega

private lemma right_exposure_ge_two (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    2 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have hh := Finset.card_le_card (two_right_exposed A l u v hu hv huv hvl hmax hnext)
  have he : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  omega

private lemma right_generated_iff (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2 ↔
      ∀ a ∈ A.erase l, a ≠ u → a ≠ v → l+a ∈ restrictedSumset (A.erase l) := by
  have hsub := two_right_exposed A l u v hu hv huv hvl hmax hnext
  have hp : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  constructor
  · intro hc a ha hau hav
    have he : ({l+u,l+v} : Finset ℕ) =
        (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hn
    have hh : l+a ∈ ({l+u,l+v} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,hn⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    omega
  · intro hg
    have hrev : (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) ⊆
        ({l+u,l+v} : Finset ℕ) := by
      intro s hs
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      by_cases hau : a=u
      · simp [hau]
      by_cases hav : a=v
      · simp [hav]
      exact False.elim (hn (hg a ha hau hav))
    rw [Finset.Subset.antisymm hrev hsub,hp]

private lemma usable_induction (k : ℕ) (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega

private lemma gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := Finset.gcd_dvd ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

private lemma peeling (k : ℕ) (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x q : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hq : q ∈ A.erase l) (hqmax : ∀ a ∈ A.erase l, a ≤ q) (hsecond : 2*k ≤ q+4)
    (hbranch : l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  by_cases hs : l-x+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l x (by omega) h0 hl hb hg (by omega)
      (fun a ha hn => hmin a (Finset.mem_erase.mpr ⟨hn,ha⟩)) (by omega)
    omega
  by_cases hBg : 1 < ((A.erase 0).image (fun a => a-x)).gcd id
  · have hh := left_gcd_bound A x (by omega) h0 hx hmin hg hBg
    omega
  by_cases hQg : 1 < (A.erase l).gcd id
  · have hh := right_gcd_bound A l (by omega) hl hg hQg
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hx,by omega⟩
  have hBl : l-x ∈ B := Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨by omega,hl⟩,rfl⟩
  have hBb : ∀ a ∈ B, a ≤ l-x := by
    intro a ha
    obtain ⟨b,hbP,rfl⟩ := Finset.mem_image.mp ha
    have := hb b (Finset.mem_of_mem_erase hbP)
    omega
  have hBpos := gcd_pos_of_pos_mem B (l-x) hBl (by omega)
  have hBg1 : B.gcd id=1 := by change ¬ 1 < B.gcd id at hBg; omega
  have hQc : (A.erase l).card=k-1 := by rw [Finset.card_erase_of_mem hl,hc]
  have hQ0 : 0 ∈ A.erase l := Finset.mem_erase.mpr ⟨by omega,h0⟩
  have hQpos := gcd_pos_of_pos_mem (A.erase l) q hq (by omega)
  have hQg1 : (A.erase l).gcd id=1 := by omega
  rcases hbranch with hh | hh | hh | hleft | hright
  · exact False.elim (hs hh)
  · exact False.elim (hBg hh)
  · exact False.elim (hQg hh)
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 B (l-x)
      (by omega) (by omega) hB0 hBl hBb hBg1 (by omega)
    have he := normalized_left_count A x h0 hmin
    change (restrictedSumset A).card = (restrictedSumset B).card + _ at he
    omega
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 (A.erase l) q
      (by omega) (by omega) hQ0 hq hqmax hQg1 (by omega)
    have he := endpoint_count A l hl
    omega
private lemma base_from_cover
    (hCover : ∀ (a : Fin 9 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 13 ≤ a 8)
    (_hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q),
    20 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  9 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=9)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*9 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*9 ≤ x+4) :
    3*9-7 ≤ (restrictedSumset A).card := by
  let a : Fin 9 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i=x :=
    (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hm (i : Fin 9) : a i ∈ A := (hmem (a i)).mpr ⟨i,rfl⟩
  have hA : Finset.univ.image a=A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  have hz : a 0=0 := by
    obtain ⟨i,hi⟩ := (hmem 0).mp h0
    have := hs.monotone (Fin.zero_le i)
    omega
  have ht : a 8=l := by
    obtain ⟨i,hi⟩ := (hmem l).mp hl
    have hh := hs.monotone (Fin.le_last i)
    change a i ≤ a 8 at hh
    have := hb (a 8) (hm 8)
    omega
  have hx : a 1 ∈ A.erase 0 := by
    refine Finset.mem_erase.mpr ⟨?_,hm 1⟩
    have := hs (show (0 : Fin 9) < 1 by decide)
    omega
  have hy : a 2 ∈ A := hm 2
  have hmin : ∀ x ∈ A.erase 0, a 1 ≤ x := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    apply hs.monotone
    have hi : i ≠ 0 := by intro he; rw [he,hz] at hn; contradiction
    have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
    change 1 ≤ i.val
    omega
  have hnext : ∀ x ∈ A.erase 0, x ≠ a 1 → a 2 ≤ x := by
    intro x hx hn1
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hmin (a i) (by exact hx)
    have hi := hs.le_iff_le.mp hh
    have hn1 : i ≠ 1 := fun he => hn1 (congrArg a he)
    have hv : i.val ≠ 1 := fun he => hn1 (Fin.ext he)
    apply hs.monotone
    change 1 ≤ i.val at hi
    change 2 ≤ i.val
    omega
  have hq : a 7 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (7 : Fin 9) < 8 by decide); omega,hm 7⟩
  have hu : a 6 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (6 : Fin 9) < 8 by decide); omega,hm 6⟩
  have hmax : ∀ x ∈ A.erase l, x ≤ a 7 := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hi : i ≠ 8 := by intro he; rw [he,ht] at hn; contradiction
    have hv : i.val ≠ 8 := fun he => hi (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 7
    have := i.isLt
    omega
  have hprev : ∀ x ∈ A.erase l, x ≠ a 7 → x ≤ a 6 := by
    intro x hx hn
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hs.le_iff_le.mp (hmax (a i) hx)
    have hn : i ≠ 7 := fun he => hn (congrArg a he)
    have hv : i.val ≠ 7 := fun he => hn (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 7 at hh
    change i.val ≤ 6
    omega
  have hsecond : 2*9 ≤ a 7+4 := by
    obtain ⟨x,hx,hn,hs⟩ := hsecond
    have := hmax x (Finset.mem_erase.mpr ⟨hn,hx⟩)
    omega
  have peel := peeling 9 hH1 hH2 hH3 SmallerH4 A l (a 1) (a 7)
    (by decide) hc h0 hl hb hg hlarge hx hmin hq hmax hsecond
  by_cases hleft : 3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inl hleft))))
  by_cases hright : 3 ≤ ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inr hright))))
  have hpos : 0  <  a 1 := by have := hs (show (0 : Fin 9) < 1 by decide); omega
  have h12 : a 1 < a 2 := hs (by decide)
  have huv : a 6 < a 7 := hs (by decide)
  have hvl : a 7 < l := by have := hs (show (7 : Fin 9) < 8 by decide); omega
  have hleft2 : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
    have := left_exposure_ge_two A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext
    omega
  have hright2 : ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card=2 := by
    have := right_exposure_ge_two A l (a 6) (a 7) hu hq huv hvl hmax hprev
    omega
  have hgenL := (left_generated_iff A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext).mp hleft2
  have hgenR := (right_generated_iff A l (a 6) (a 7) hu hq huv hvl hmax hprev).mp hright2
  have hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0  <  p.val ∧ p.val  <  q.val ∧ q.val  <  i.val ∧ a 0+a i=a p+a q := by
    intro i hi
    have hi0 : a 0 < a i := hs (by change 0 < i.val; omega)
    have hi1 : a 1 < a i := hs (by change 1 < i.val; omega)
    have hi2 : a 2 < a i := hs (by change 2 < i.val; omega)
    have hsum := hgenL (a i) (hm i) (by omega) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hp0 := Finset.ne_of_mem_erase hx
    have hp : (0 : Fin 9) < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqi : q < i := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hp,hpq,hqi,by omega⟩
  have hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val  <  p.val ∧ p.val  <  q.val ∧ q.val  <  8 ∧ a i+a 8=a p+a q := by
    intro i hi
    have him : a i < a 8 := hs (by change i.val < 8; omega)
    have hiu : a i < a 6 := hs (by change i.val < 6; omega)
    have hiv : a i < a 7 := hs (by change i.val < 7; omega)
    have hsum := hgenR (a i) (Finset.mem_erase.mpr ⟨by omega,hm i⟩) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hqn := Finset.ne_of_mem_erase hy
    have hqb := hb (a q) (hm q)
    have hip : i < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqm : q < (8 : Fin 9) := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hip,hpq,hqm,by omega⟩
  have hh := hCover a hs hz (by rwa [hA]) (by omega) hgl hgr
  rwa [hA] at hh
theorem base9
    (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  9 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=9)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*9 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*9 ≤ x+4) :
    3*9-7 ≤ (restrictedSumset A).card := by
  exact base_from_cover cover9 hH1 hH2 hH3 SmallerH4 A l hc h0 hl hb hg hlarge hsecond

end H4Base9

/-! ## `k = 10`: the bridge (the cover is step H2) -/

namespace H4Base10
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2



open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

-- Lemma 13: two different increasing pairs with equal sums are nested.
private lemma nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (p q : Fin k × Fin k) (hn : p ≠ q)
    (he : a p.1 + a p.2 = a q.1 + a q.2) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · left
    refine ⟨h, ?_⟩
    have hh := hs h
    apply hs.lt_iff_lt.mp
    omega
  · have ht : p.2 = q.2 := hs.injective (by rw [h] at he; omega)
    exact False.elim (hn (Prod.ext h ht))
  · right
    refine ⟨h, ?_⟩
    have hh := hs h
    apply hs.lt_iff_lt.mp
    omega

private lemma adjacent (a : Fin 10 → ℕ) (hs : StrictMono a) :
    a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 6 ∧ a 6 < a 7 ∧ a 7 < a 8 ∧ a 8 < a 9 :=
  ⟨hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide)⟩

-- Lemma 15: primitive integer scaling, using an integral scale.
private lemma primitive_scale {k : ℕ} (a v : Fin k → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1)
    (hv : ∀ i, a i = v i * d) : a = v := by
  have hd : d ∣ (Finset.univ.image a).gcd id := Finset.dvd_gcd_iff.mpr (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change d ∣ a i
    rw [hv i]
    exact dvd_mul_left d (v i))
  rw [hg] at hd
  have hd := Nat.eq_one_of_dvd_one hd
  funext i
  rw [hv i, hd, Nat.mul_one]

private lemma terminal (a v : Fin 10 → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1) (hl : 15 ≤ a 9)
    (hb : (restrictedSumset (Finset.univ.image a)).card < 23)
    (hv : ∀ i, a i = v i * d)
    (hc : v 9 < 15 ∨ 23 ≤ (restrictedSumset (Finset.univ.image v)).card) : False := by
  have he := primitive_scale a v d hg hv
  subst a
  rcases hc with hc | hc <;> omega




open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
private lemma collision_auto {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin k × Fin k)) (hn : P.Nodup) (hv : ∀ p ∈ P, p.1 < p.2)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ p ∈ P, ∃ q ∈ P, p.1 < q.1 ∧ q.2 < p.2 ∧
      a p.1+a p.2=a q.1+a q.2 := by
  have hcard : (restrictedSumset (Finset.univ.image a)).card < P.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hn]
  obtain ⟨p, hp, q, hq, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun p => a p.1 + a p.2) (by
        intro p hp
        have hp := List.mem_toFinset.mp hp
        exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1, by simp, rfl⟩)
          (Finset.mem_image.mpr ⟨p.2, by simp, rfl⟩) (hs (hv p hp)).ne)
  have hp := List.mem_toFinset.mp hp
  have hq := List.mem_toFinset.mp hq
  rcases nested_collision a hs p q hne he with h | h
  · exact ⟨p,hp,q,hq,h.1,h.2,he⟩
  · exact ⟨q,hq,p,hp,h.1,h.2,he.symm⟩




open OMA.S_arxiv_2402_01471

private lemma collision_filtered {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin (k*k)))
    (hn : (P.map fun p => (p.divNat, p.modNat)).Nodup)
    (hv : ∀ p ∈ P, p.divNat < p.modNat)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ r ∈ P.flatMap (fun p =>
      (P.filter fun q => p.divNat < q.divNat ∧ q.modNat < p.modNat).map
        (fun q => (p.divNat,q.divNat,q.modNat,p.modNat))),
      a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs
    (P.map fun p => (p.divNat,p.modNat)) hn (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hv q hq) (by simpa using hb)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  refine ⟨(u.divNat,v.divNat,v.modNat,u.modNat), ?_, he⟩
  apply List.mem_flatMap.mpr
  refine ⟨u,hu,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨hv, by simpa using And.intro hi hj⟩





-- Lemma 13 in gap coordinates, once the interval sums are supplied.
private lemma gap_collision (ai aj ah ax left right : ℤ)
    (hl : left = aj-ai) (hr : right = ax-ah) :
    ai+ax=aj+ah ↔ right-left=0 := by omega

private lemma gap_interval_collision (a : ℕ → ℤ) (i j h t : ℕ)
    (hij : i ≤ j) (hht : h ≤ t) :
    a i+a t=a j+a h ↔
      (∑ q ∈ Finset.Ico h t, (a (q+1)-a q)) -
        (∑ q ∈ Finset.Ico i j, (a (q+1)-a q)) = 0 := by
  rw [Finset.sum_Ico_sub a hht, Finset.sum_Ico_sub a hij]
  omega

-- The four distinct indices can be labelled by four-element subsets.
private lemma candidate_count : ((Finset.range 8).powersetCard 4).card = 70 := by decide

private lemma common_divisor_gaps (a : ℕ → ℕ) (k d : ℕ) (hz : a 0 = 0)
    (ha : ∀ i, i < k → a i ≤ a (i+1)) :
    (∀ i, i ≤ k → d ∣ a i) ↔ (∀ i, i < k → d ∣ a (i+1)-a i) := by
  constructor
  · intro h i hi
    exact Nat.dvd_sub (h (i+1) (by omega)) (h i (by omega))
  · intro h i
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hd := Nat.dvd_add hp (h i (by omega))
      have he : a i+(a (i+1)-a i) = a (i+1) := by
        have := ha i (by omega)
        omega
      rwa [he] at hd

private lemma gap_gcd (a : ℕ → ℕ) (k : ℕ) (hz : a 0 = 0)
    (ha : ∀ i, i < k → a i ≤ a (i+1)) :
    ((Finset.range (k+1)).image a).gcd id =
      (Finset.range k).gcd (fun i => a (i+1)-a i) := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro i hi
    have hi := Finset.mem_range.mp hi
    exact Nat.dvd_sub
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr (by omega), rfl⟩)
        (f := id))
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
        (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have h := (common_divisor_gaps a k
      ((Finset.range k).gcd (fun i => a (i+1)-a i)) hz ha).mpr
      (fun j hj => Finset.gcd_dvd (Finset.mem_range.mpr hj))
    exact h i (by have := Finset.mem_range.mp hi; omega)

-- Lemma 14: well-founded replay of the cover rule.
private lemma cover_induction {V : Type*} (height : V → ℕ) (I : V → Prop)
    (step : ∀ u, I u → ∃ v, height v < height u ∧ I v) : ∀ u, ¬ I u := by
  have h : ∀ n, ∀ u, height u = n → ¬ I u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu hi
      obtain ⟨v,hv,hvi⟩ := step u hi
      exact ih (height v) (by omega) v rfl hvi
  exact fun u => h (height u) u rfl

-- Lemma 15: an integer linear witness preserves every annihilated row.
private lemma linear_witness {d m : ℕ} (g v : Fin d → ℤ)
    (r : Fin m → Fin d → ℤ) (z : Fin m → ℤ) (D : ℤ) (hD : 0 < D)
    (hc : ∀ j, D*v j = ∑ i, z i*r i j)
    (hr : ∀ i, ∑ j, r i j*g j = 0) : ∑ j, v j*g j = 0 := by
  have h : D*(∑ j, v j*g j) = 0 := by
    calc
      D*(∑ j, v j*g j) = ∑ j, (D*v j)*g j := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, z i*r i j)*g j := by simp_rw [hc]
      _ = ∑ i, z i*(∑ j, r i j*g j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hr]
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hD)

private lemma positive_rejection {d : ℕ} (g v : Fin d → ℤ)
    (hg : ∀ i, 0 < g i) (hv : ∀ i, 0 ≤ v i) (hp : ∃ i, 0 < v i)
    (hz : ∑ i, v i*g i = 0) : False := by
  have h : 0 < ∑ i, v i*g i := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hv i) (hg i).le
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i, Finset.mem_univ i, mul_pos hi (hg i)⟩
  omega



private lemma pair_count {k : ℕ} (a : Fin k → ℕ) (P : List (Fin (k*k)))
    (hv : ∀ p ∈ P, a p.divNat ≠ a p.modNat)
    (hn : (P.map fun p => a p.divNat+a p.modNat).Nodup) :
    P.length ≤ (restrictedSumset (Finset.univ.image a)).card := by
  have he : (P.map fun p => a p.divNat+a p.modNat).toFinset.card=P.length := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
  rw [← he]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.divNat,by simp,rfl⟩)
    (Finset.mem_image.mpr ⟨p.modNat,by simp,rfl⟩) (hv p hp)
private lemma third_left (a : Fin 10 → ℕ) (hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 3=a 1+a 2 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 1 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_left (a : Fin 10 → ℕ) (hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 4=a 1+a 2 ∨ a 0+a 4=a 1+a 3 ∨ a 0+a 4=a 2+a 3 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma generation_left (a : Fin 10 → ℕ) (hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 5=a 1+a 2 ∨ a 0+a 5=a 1+a 3 ∨ a 0+a 5=a 1+a 4 ∨ a 0+a 5=a 2+a 3 ∨ a 0+a 5=a 2+a 4 ∨ a 0+a 5=a 3+a 4 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 5 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 4 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma third_right (a : Fin 10 → ℕ) (hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q) :
    a 6+a 9=a 7+a 8 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 6 (by decide)
  have hpv : p.val ∈ Finset.Icc 7 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 8 8 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_right (a : Fin 10 → ℕ) (hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q) :
    a 5+a 9=a 6+a 7 ∨ a 5+a 9=a 6+a 8 ∨ a 5+a 9=a 7+a 8 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 5 (by decide)
  have hpv : p.val ∈ Finset.Icc 6 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 7 8 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma generation_right (a : Fin 10 → ℕ) (hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q) :
    a 4+a 9=a 5+a 6 ∨ a 4+a 9=a 5+a 7 ∨ a 4+a 9=a 5+a 8 ∨ a 4+a 9=a 6+a 7 ∨ a 4+a 9=a 6+a 8 ∨ a 4+a 9=a 7+a 8 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 5 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 6 8 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  aesop

private lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

private lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

private lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      t + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

private lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

private lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

private lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

private lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

private lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

private lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

private lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

private lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hdl := Finset.gcd_dvd hlR (f := id)
    have hda := Finset.gcd_dvd haR (f := id)
    have hh := Nat.dvd_sub hdl hda
    simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))

private lemma restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    restrictedSumset (insert t A) = restrictedSumset A ∪ A.image (fun a => t+a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hat | haA
    · subst a
      have hbA := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hbA,rfl⟩)
    · rcases Finset.mem_insert.mp hb with hbt | hbA
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,haA,by omega⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haA hbA hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
        (fun he => ht (he ▸ ha))

private lemma endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at he
  rw [he]
  exact Finset.union_sdiff_self_eq_union.symm

private lemma endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)

private lemma left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [Nat.zero_add, Finset.image_id'] using endpoint_count A 0 h0

private lemma normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

private lemma pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

private lemma two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    ({x,y} : Finset ℕ) ⊆ A.erase 0 \ restrictedSumset (A.erase 0) := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hx⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hy⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega

private lemma left_exposure_ge_two (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    2 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  have hh := Finset.card_le_card (two_left_exposed A x y hx hy hx0 hxy hmin hnext)
  simpa [Finset.card_pair hxy.ne] using hh

private lemma left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card = 2 ↔
      ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0) := by
  have hsub := two_left_exposed A x y hx hy hx0 hxy hmin hnext
  have hp : ({x,y} : Finset ℕ).card = 2 := Finset.card_pair hxy.ne
  constructor
  · intro hc a ha ha0 hax hay
    have he : ({x,y} : Finset ℕ) = A.erase 0 \ restrictedSumset (A.erase 0) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hh
    have hm : a ∈ ({x,y} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨ha0,ha⟩,hh⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    tauto
  · intro hg
    have hrev : A.erase 0 \ restrictedSumset (A.erase 0) ⊆ ({x,y} : Finset ℕ) := by
      intro a ha
      obtain ⟨haP,hn⟩ := Finset.mem_sdiff.mp ha
      by_cases hax : a = x
      · simp [hax]
      by_cases hay : a = y
      · simp [hay]
      exact False.elim (hn (hg a (Finset.mem_of_mem_erase haP)
        (Finset.ne_of_mem_erase haP) hax hay))
    rw [Finset.Subset.antisymm hrev hsub, hp]

private lemma left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (_hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hg : A.gcd id = 1)
    (hd : 1 < ((A.erase 0).image (fun a => a-x)).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let P := A.erase 0
  let d := (P.image (fun a => a-x)).gcd id
  have hdx (a : ℕ) (ha : a ∈ P) : d ∣ a-x :=
    Finset.gcd_dvd (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (f := id)
  have hnd : ¬ d ∣ x := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have haP : a ∈ P := Finset.mem_erase.mpr ⟨ha0,ha⟩
        have hh := Nat.dvd_add h (hdx a haP)
        have hm := hmin a haP
        simpa only [id_eq, Nat.add_sub_of_le hm] using hh)
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hmod (a : ℕ) (ha : a ∈ P) : a % d = x % d := by
    have he : a = x+(a-x) := by have := hmin a ha; omega
    conv_lhs => rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdx a ha)]
    simp
  have hdis : Disjoint (restrictedSumset P) P := by
    apply Finset.disjoint_left.mpr
    intro s hs hp
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    have hh : (x+x) % d = x % d := by
      calc
        (x+x)%d = (a+b)%d := by rw [Nat.add_mod x x d, Nat.add_mod a b d, hmod a ha, hmod b hb]
        _ = x%d := by rw [he]; exact hmod s hp
    have hzero : x % d = 0 := by
      have hxlt : x % d < d := Nat.mod_lt x (by change 1 < d at hd; omega)
      rw [Nat.add_mod] at hh
      by_cases hr : d ≤ x%d+x%d
      · rw [Nat.mod_eq_sub_mod hr, Nat.mod_eq_of_lt (by omega)] at hh
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
    exact hnd (Nat.dvd_of_mod_eq_zero hzero)
  have hc : P.card = A.card-1 := Finset.card_erase_of_mem h0
  have hu : restrictedSumset A = restrictedSumset P ∪ P := by
    have he := restricted_insert P 0 (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h0] at he
    simpa only [Nat.zero_add, Finset.image_id'] using he
  have hb := two_mul_card_sub_three_le P (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis]
  omega

private lemma right_gcd_bound (A : Finset ℕ) (l : ℕ) (hk : 3 ≤ A.card) (hl : l ∈ A)
    (hg : A.gcd id = 1) (hd : 1 < (A.erase l).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let Q := A.erase l
  let d := Q.gcd id
  have hnd : ¬ d ∣ l := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases he : a = l
      · simpa [he] using h
      · exact Finset.gcd_dvd (Finset.mem_erase.mpr ⟨he,ha⟩) (f := id))
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hdis : Disjoint (restrictedSumset Q) (Q.image (fun a => l+a)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp ht
    have haD : d ∣ a := Finset.gcd_dvd ha (f := id)
    have hbD : d ∣ b := Finset.gcd_dvd hb (f := id)
    have hcD : d ∣ c := Finset.gcd_dvd hc (f := id)
    have hsD : d ∣ l+c := by rw [hce, ← he]; exact Nat.dvd_add haD hbD
    exact hnd (by simpa using Nat.dvd_sub hsD hcD)
  have hc : Q.card = A.card-1 := Finset.card_erase_of_mem hl
  have hu := restricted_insert Q l (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hl] at hu
  have hb := two_mul_card_sub_three_le Q (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (add_right_injective l)]
  omega

private lemma reflection_h3 (hH3 : OMA.R_arxiv_2402_01471_R2.H3) (A : Finset ℕ) (l x : ℕ)
    (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2*A.card ≤ l+2)
    (hmin : ∀ a ∈ A, a ≠ 0 → x ≤ a) (hsmall : l-x+5 ≤ 2*A.card) :
    3*A.card-7 ≤ (restrictedSumset A).card := by
  have hc := reflect_card A l hA
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
  have hgR : (A.image (fun a => l-a)).gcd id = 1 := by rw [reflect_gcd A l h0 hl hA,hg]
  have hh := hH3 (A.image (fun a => l-a)) l (by omega) h0R hlR
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; omega) hgR (by omega)
    (by
      intro a ha hne
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb0 : b ≠ 0 := by intro he; subst b; simp at hne
      have := hmin b hb hb0
      omega)
  rw [reflect_sum_card A l hA,hc] at hh
  exact hh

private lemma pair_upper (Q : Finset ℕ) (u v : ℕ) (hmax : ∀ a ∈ Q, a ≤ v)
    (hnext : ∀ a ∈ Q, a ≠ v → a ≤ u) {s : ℕ} (hs : s ∈ restrictedSumset Q) : s ≤ u+v := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hbv := hmax b hb
  have hau := hnext a ha (by omega)
  omega

private lemma two_right_exposed (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ({l+u,l+v} : Finset ℕ) ⊆
      (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) := by
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega

private lemma right_exposure_ge_two (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    2 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have hh := Finset.card_le_card (two_right_exposed A l u v hu hv huv hvl hmax hnext)
  have he : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  omega

private lemma right_generated_iff (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2 ↔
      ∀ a ∈ A.erase l, a ≠ u → a ≠ v → l+a ∈ restrictedSumset (A.erase l) := by
  have hsub := two_right_exposed A l u v hu hv huv hvl hmax hnext
  have hp : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  constructor
  · intro hc a ha hau hav
    have he : ({l+u,l+v} : Finset ℕ) =
        (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hn
    have hh : l+a ∈ ({l+u,l+v} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,hn⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    omega
  · intro hg
    have hrev : (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) ⊆
        ({l+u,l+v} : Finset ℕ) := by
      intro s hs
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      by_cases hau : a=u
      · simp [hau]
      by_cases hav : a=v
      · simp [hav]
      exact False.elim (hn (hg a ha hau hav))
    rw [Finset.Subset.antisymm hrev hsub,hp]

private lemma usable_induction (k : ℕ) (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega

private lemma gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := Finset.gcd_dvd ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

private lemma peeling (k : ℕ) (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x q : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hq : q ∈ A.erase l) (hqmax : ∀ a ∈ A.erase l, a ≤ q) (hsecond : 2*k ≤ q+4)
    (hbranch : l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  by_cases hs : l-x+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l x (by omega) h0 hl hb hg (by omega)
      (fun a ha hn => hmin a (Finset.mem_erase.mpr ⟨hn,ha⟩)) (by omega)
    omega
  by_cases hBg : 1 < ((A.erase 0).image (fun a => a-x)).gcd id
  · have hh := left_gcd_bound A x (by omega) h0 hx hmin hg hBg
    omega
  by_cases hQg : 1 < (A.erase l).gcd id
  · have hh := right_gcd_bound A l (by omega) hl hg hQg
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hx,by omega⟩
  have hBl : l-x ∈ B := Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨by omega,hl⟩,rfl⟩
  have hBb : ∀ a ∈ B, a ≤ l-x := by
    intro a ha
    obtain ⟨b,hbP,rfl⟩ := Finset.mem_image.mp ha
    have := hb b (Finset.mem_of_mem_erase hbP)
    omega
  have hBpos := gcd_pos_of_pos_mem B (l-x) hBl (by omega)
  have hBg1 : B.gcd id=1 := by change ¬ 1 < B.gcd id at hBg; omega
  have hQc : (A.erase l).card=k-1 := by rw [Finset.card_erase_of_mem hl,hc]
  have hQ0 : 0 ∈ A.erase l := Finset.mem_erase.mpr ⟨by omega,h0⟩
  have hQpos := gcd_pos_of_pos_mem (A.erase l) q hq (by omega)
  have hQg1 : (A.erase l).gcd id=1 := by omega
  rcases hbranch with hh | hh | hh | hleft | hright
  · exact False.elim (hs hh)
  · exact False.elim (hBg hh)
  · exact False.elim (hQg hh)
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 B (l-x)
      (by omega) (by omega) hB0 hBl hBb hBg1 (by omega)
    have he := normalized_left_count A x h0 hmin
    change (restrictedSumset A).card = (restrictedSumset B).card + _ at he
    omega
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 (A.erase l) q
      (by omega) (by omega) hQ0 hq hqmax hQg1 (by omega)
    have he := endpoint_count A l hl
    omega
private lemma base_from_cover
    (hCover : ∀ (a : Fin 10 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 15 ≤ a 9)
    (_hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q),
    23 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  10 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=10)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*10 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*10 ≤ x+4) :
    3*10-7 ≤ (restrictedSumset A).card := by
  let a : Fin 10 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i=x :=
    (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hm (i : Fin 10) : a i ∈ A := (hmem (a i)).mpr ⟨i,rfl⟩
  have hA : Finset.univ.image a=A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  have hz : a 0=0 := by
    obtain ⟨i,hi⟩ := (hmem 0).mp h0
    have := hs.monotone (Fin.zero_le i)
    omega
  have ht : a 9=l := by
    obtain ⟨i,hi⟩ := (hmem l).mp hl
    have hh := hs.monotone (Fin.le_last i)
    change a i ≤ a 9 at hh
    have := hb (a 9) (hm 9)
    omega
  have hx : a 1 ∈ A.erase 0 := by
    refine Finset.mem_erase.mpr ⟨?_,hm 1⟩
    have := hs (show (0 : Fin 10) < 1 by decide)
    omega
  have hy : a 2 ∈ A := hm 2
  have hmin : ∀ x ∈ A.erase 0, a 1 ≤ x := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    apply hs.monotone
    have hi : i ≠ 0 := by intro he; rw [he,hz] at hn; contradiction
    have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
    change 1 ≤ i.val
    omega
  have hnext : ∀ x ∈ A.erase 0, x ≠ a 1 → a 2 ≤ x := by
    intro x hx hn1
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hmin (a i) (by exact hx)
    have hi := hs.le_iff_le.mp hh
    have hn1 : i ≠ 1 := fun he => hn1 (congrArg a he)
    have hv : i.val ≠ 1 := fun he => hn1 (Fin.ext he)
    apply hs.monotone
    change 1 ≤ i.val at hi
    change 2 ≤ i.val
    omega
  have hq : a 8 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (8 : Fin 10) < 9 by decide); omega,hm 8⟩
  have hu : a 7 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (7 : Fin 10) < 9 by decide); omega,hm 7⟩
  have hmax : ∀ x ∈ A.erase l, x ≤ a 8 := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hi : i ≠ 9 := by intro he; rw [he,ht] at hn; contradiction
    have hv : i.val ≠ 9 := fun he => hi (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 8
    have := i.isLt
    omega
  have hprev : ∀ x ∈ A.erase l, x ≠ a 8 → x ≤ a 7 := by
    intro x hx hn
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hs.le_iff_le.mp (hmax (a i) hx)
    have hn : i ≠ 8 := fun he => hn (congrArg a he)
    have hv : i.val ≠ 8 := fun he => hn (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 8 at hh
    change i.val ≤ 7
    omega
  have hsecond : 2*10 ≤ a 8+4 := by
    obtain ⟨x,hx,hn,hs⟩ := hsecond
    have := hmax x (Finset.mem_erase.mpr ⟨hn,hx⟩)
    omega
  have peel := peeling 10 hH1 hH2 hH3 SmallerH4 A l (a 1) (a 8)
    (by decide) hc h0 hl hb hg hlarge hx hmin hq hmax hsecond
  by_cases hleft : 3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inl hleft))))
  by_cases hright : 3 ≤ ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inr hright))))
  have hpos : 0  <  a 1 := by have := hs (show (0 : Fin 10) < 1 by decide); omega
  have h12 : a 1 < a 2 := hs (by decide)
  have huv : a 7 < a 8 := hs (by decide)
  have hvl : a 8 < l := by have := hs (show (8 : Fin 10) < 9 by decide); omega
  have hleft2 : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
    have := left_exposure_ge_two A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext
    omega
  have hright2 : ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card=2 := by
    have := right_exposure_ge_two A l (a 7) (a 8) hu hq huv hvl hmax hprev
    omega
  have hgenL := (left_generated_iff A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext).mp hleft2
  have hgenR := (right_generated_iff A l (a 7) (a 8) hu hq huv hvl hmax hprev).mp hright2
  have hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0  <  p.val ∧ p.val  <  q.val ∧ q.val  <  i.val ∧ a 0+a i=a p+a q := by
    intro i hi
    have hi0 : a 0 < a i := hs (by change 0 < i.val; omega)
    have hi1 : a 1 < a i := hs (by change 1 < i.val; omega)
    have hi2 : a 2 < a i := hs (by change 2 < i.val; omega)
    have hsum := hgenL (a i) (hm i) (by omega) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hp0 := Finset.ne_of_mem_erase hx
    have hp : (0 : Fin 10) < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqi : q < i := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hp,hpq,hqi,by omega⟩
  have hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val  <  p.val ∧ p.val  <  q.val ∧ q.val  <  9 ∧ a i+a 9=a p+a q := by
    intro i hi
    have him : a i < a 9 := hs (by change i.val < 9; omega)
    have hiu : a i < a 7 := hs (by change i.val < 7; omega)
    have hiv : a i < a 8 := hs (by change i.val < 8; omega)
    have hsum := hgenR (a i) (Finset.mem_erase.mpr ⟨by omega,hm i⟩) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hqn := Finset.ne_of_mem_erase hy
    have hqb := hb (a q) (hm q)
    have hip : i < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqm : q < (9 : Fin 10) := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hip,hpq,hqm,by omega⟩
  have hh := hCover a hs hz (by rwa [hA]) (by omega) hgl hgr
  rwa [hA] at hh
end H4Base10

/-! ## `k = 11`: the bridge and the root split (the covers are steps H3 and H4) -/

namespace H4Base11
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
private lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  aesop

private lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

private lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

private lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      t + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

private lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

private lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

private lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

private lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

private lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

private lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

private lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

private lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hdl := Finset.gcd_dvd hlR (f := id)
    have hda := Finset.gcd_dvd haR (f := id)
    have hh := Nat.dvd_sub hdl hda
    simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))

private lemma restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    restrictedSumset (insert t A) = restrictedSumset A ∪ A.image (fun a => t+a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hat | haA
    · subst a
      have hbA := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hbA,rfl⟩)
    · rcases Finset.mem_insert.mp hb with hbt | hbA
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,haA,by omega⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haA hbA hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
        (fun he => ht (he ▸ ha))

private lemma endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at he
  rw [he]
  exact Finset.union_sdiff_self_eq_union.symm

private lemma endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)

private lemma left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [Nat.zero_add, Finset.image_id'] using endpoint_count A 0 h0

private lemma normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

private lemma pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

private lemma two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    ({x,y} : Finset ℕ) ⊆ A.erase 0 \ restrictedSumset (A.erase 0) := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hx⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hy⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega

private lemma left_exposure_ge_two (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    2 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  have hh := Finset.card_le_card (two_left_exposed A x y hx hy hx0 hxy hmin hnext)
  simpa [Finset.card_pair hxy.ne] using hh

private lemma left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card = 2 ↔
      ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0) := by
  have hsub := two_left_exposed A x y hx hy hx0 hxy hmin hnext
  have hp : ({x,y} : Finset ℕ).card = 2 := Finset.card_pair hxy.ne
  constructor
  · intro hc a ha ha0 hax hay
    have he : ({x,y} : Finset ℕ) = A.erase 0 \ restrictedSumset (A.erase 0) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hh
    have hm : a ∈ ({x,y} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨ha0,ha⟩,hh⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    tauto
  · intro hg
    have hrev : A.erase 0 \ restrictedSumset (A.erase 0) ⊆ ({x,y} : Finset ℕ) := by
      intro a ha
      obtain ⟨haP,hn⟩ := Finset.mem_sdiff.mp ha
      by_cases hax : a = x
      · simp [hax]
      by_cases hay : a = y
      · simp [hay]
      exact False.elim (hn (hg a (Finset.mem_of_mem_erase haP)
        (Finset.ne_of_mem_erase haP) hax hay))
    rw [Finset.Subset.antisymm hrev hsub, hp]

private lemma left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (_hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hg : A.gcd id = 1)
    (hd : 1 < ((A.erase 0).image (fun a => a-x)).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let P := A.erase 0
  let d := (P.image (fun a => a-x)).gcd id
  have hdx (a : ℕ) (ha : a ∈ P) : d ∣ a-x :=
    Finset.gcd_dvd (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (f := id)
  have hnd : ¬ d ∣ x := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have haP : a ∈ P := Finset.mem_erase.mpr ⟨ha0,ha⟩
        have hh := Nat.dvd_add h (hdx a haP)
        have hm := hmin a haP
        simpa only [id_eq, Nat.add_sub_of_le hm] using hh)
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hmod (a : ℕ) (ha : a ∈ P) : a % d = x % d := by
    have he : a = x+(a-x) := by have := hmin a ha; omega
    conv_lhs => rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdx a ha)]
    simp
  have hdis : Disjoint (restrictedSumset P) P := by
    apply Finset.disjoint_left.mpr
    intro s hs hp
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    have hh : (x+x) % d = x % d := by
      calc
        (x+x)%d = (a+b)%d := by rw [Nat.add_mod x x d, Nat.add_mod a b d, hmod a ha, hmod b hb]
        _ = x%d := by rw [he]; exact hmod s hp
    have hzero : x % d = 0 := by
      have hxlt : x % d < d := Nat.mod_lt x (by change 1 < d at hd; omega)
      rw [Nat.add_mod] at hh
      by_cases hr : d ≤ x%d+x%d
      · rw [Nat.mod_eq_sub_mod hr, Nat.mod_eq_of_lt (by omega)] at hh
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
    exact hnd (Nat.dvd_of_mod_eq_zero hzero)
  have hc : P.card = A.card-1 := Finset.card_erase_of_mem h0
  have hu : restrictedSumset A = restrictedSumset P ∪ P := by
    have he := restricted_insert P 0 (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h0] at he
    simpa only [Nat.zero_add, Finset.image_id'] using he
  have hb := two_mul_card_sub_three_le P (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis]
  omega

private lemma right_gcd_bound (A : Finset ℕ) (l : ℕ) (hk : 3 ≤ A.card) (hl : l ∈ A)
    (hg : A.gcd id = 1) (hd : 1 < (A.erase l).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let Q := A.erase l
  let d := Q.gcd id
  have hnd : ¬ d ∣ l := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases he : a = l
      · simpa [he] using h
      · exact Finset.gcd_dvd (Finset.mem_erase.mpr ⟨he,ha⟩) (f := id))
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hdis : Disjoint (restrictedSumset Q) (Q.image (fun a => l+a)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp ht
    have haD : d ∣ a := Finset.gcd_dvd ha (f := id)
    have hbD : d ∣ b := Finset.gcd_dvd hb (f := id)
    have hcD : d ∣ c := Finset.gcd_dvd hc (f := id)
    have hsD : d ∣ l+c := by rw [hce, ← he]; exact Nat.dvd_add haD hbD
    exact hnd (by simpa using Nat.dvd_sub hsD hcD)
  have hc : Q.card = A.card-1 := Finset.card_erase_of_mem hl
  have hu := restricted_insert Q l (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hl] at hu
  have hb := two_mul_card_sub_three_le Q (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (add_right_injective l)]
  omega

private lemma reflection_h3 (hH3 : OMA.R_arxiv_2402_01471_R2.H3) (A : Finset ℕ) (l x : ℕ)
    (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2*A.card ≤ l+2)
    (hmin : ∀ a ∈ A, a ≠ 0 → x ≤ a) (hsmall : l-x+5 ≤ 2*A.card) :
    3*A.card-7 ≤ (restrictedSumset A).card := by
  have hc := reflect_card A l hA
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
  have hgR : (A.image (fun a => l-a)).gcd id = 1 := by rw [reflect_gcd A l h0 hl hA,hg]
  have hh := hH3 (A.image (fun a => l-a)) l (by omega) h0R hlR
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; omega) hgR (by omega)
    (by
      intro a ha hne
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb0 : b ≠ 0 := by intro he; subst b; simp at hne
      have := hmin b hb hb0
      omega)
  rw [reflect_sum_card A l hA,hc] at hh
  exact hh

private lemma pair_upper (Q : Finset ℕ) (u v : ℕ) (hmax : ∀ a ∈ Q, a ≤ v)
    (hnext : ∀ a ∈ Q, a ≠ v → a ≤ u) {s : ℕ} (hs : s ∈ restrictedSumset Q) : s ≤ u+v := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hbv := hmax b hb
  have hau := hnext a ha (by omega)
  omega

private lemma two_right_exposed (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ({l+u,l+v} : Finset ℕ) ⊆
      (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) := by
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega

private lemma right_exposure_ge_two (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    2 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have hh := Finset.card_le_card (two_right_exposed A l u v hu hv huv hvl hmax hnext)
  have he : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  omega

private lemma right_generated_iff (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2 ↔
      ∀ a ∈ A.erase l, a ≠ u → a ≠ v → l+a ∈ restrictedSumset (A.erase l) := by
  have hsub := two_right_exposed A l u v hu hv huv hvl hmax hnext
  have hp : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  constructor
  · intro hc a ha hau hav
    have he : ({l+u,l+v} : Finset ℕ) =
        (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hn
    have hh : l+a ∈ ({l+u,l+v} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,hn⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    omega
  · intro hg
    have hrev : (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) ⊆
        ({l+u,l+v} : Finset ℕ) := by
      intro s hs
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      by_cases hau : a=u
      · simp [hau]
      by_cases hav : a=v
      · simp [hav]
      exact False.elim (hn (hg a ha hau hav))
    rw [Finset.Subset.antisymm hrev hsub,hp]

private lemma usable_induction (k : ℕ) (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega

private lemma gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := Finset.gcd_dvd ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

private lemma peeling (k : ℕ) (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x q : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hq : q ∈ A.erase l) (hqmax : ∀ a ∈ A.erase l, a ≤ q) (hsecond : 2*k ≤ q+4)
    (hbranch : l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  by_cases hs : l-x+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l x (by omega) h0 hl hb hg (by omega)
      (fun a ha hn => hmin a (Finset.mem_erase.mpr ⟨hn,ha⟩)) (by omega)
    omega
  by_cases hBg : 1 < ((A.erase 0).image (fun a => a-x)).gcd id
  · have hh := left_gcd_bound A x (by omega) h0 hx hmin hg hBg
    omega
  by_cases hQg : 1 < (A.erase l).gcd id
  · have hh := right_gcd_bound A l (by omega) hl hg hQg
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hx,by omega⟩
  have hBl : l-x ∈ B := Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨by omega,hl⟩,rfl⟩
  have hBb : ∀ a ∈ B, a ≤ l-x := by
    intro a ha
    obtain ⟨b,hbP,rfl⟩ := Finset.mem_image.mp ha
    have := hb b (Finset.mem_of_mem_erase hbP)
    omega
  have hBpos := gcd_pos_of_pos_mem B (l-x) hBl (by omega)
  have hBg1 : B.gcd id=1 := by change ¬ 1 < B.gcd id at hBg; omega
  have hQc : (A.erase l).card=k-1 := by rw [Finset.card_erase_of_mem hl,hc]
  have hQ0 : 0 ∈ A.erase l := Finset.mem_erase.mpr ⟨by omega,h0⟩
  have hQpos := gcd_pos_of_pos_mem (A.erase l) q hq (by omega)
  have hQg1 : (A.erase l).gcd id=1 := by omega
  rcases hbranch with hh | hh | hh | hleft | hright
  · exact False.elim (hs hh)
  · exact False.elim (hBg hh)
  · exact False.elim (hQg hh)
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 B (l-x)
      (by omega) (by omega) hB0 hBl hBb hBg1 (by omega)
    have he := normalized_left_count A x h0 hmin
    change (restrictedSumset A).card = (restrictedSumset B).card + _ at he
    omega
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 (A.erase l) q
      (by omega) (by omega) hQ0 hq hqmax hQg1 (by omega)
    have he := endpoint_count A l hl
    omega
private lemma third_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 3=a 1+a 2 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 1 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 4=a 1+a 2 ∨ a 0+a 4=a 1+a 3 ∨ a 0+a 4=a 2+a 3 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma base_from_cover
    (hCover : ∀ (a : Fin 11 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 17 ≤ a 10)
    (_hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q),
    26 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  11 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=11)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*11 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*11 ≤ x+4) :
    3*11-7 ≤ (restrictedSumset A).card := by
  let a : Fin 11 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i=x :=
    (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hm (i : Fin 11) : a i ∈ A := (hmem (a i)).mpr ⟨i,rfl⟩
  have hA : Finset.univ.image a=A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  have hz : a 0=0 := by
    obtain ⟨i,hi⟩ := (hmem 0).mp h0
    have := hs.monotone (Fin.zero_le i)
    omega
  have ht : a 10=l := by
    obtain ⟨i,hi⟩ := (hmem l).mp hl
    have hh := hs.monotone (Fin.le_last i)
    change a i ≤ a 10 at hh
    have := hb (a 10) (hm 10)
    omega
  have hx : a 1 ∈ A.erase 0 := by
    refine Finset.mem_erase.mpr ⟨?_,hm 1⟩
    have := hs (show (0 : Fin 11) < 1 by decide)
    omega
  have hy : a 2 ∈ A := hm 2
  have hmin : ∀ x ∈ A.erase 0, a 1 ≤ x := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    apply hs.monotone
    have hi : i ≠ 0 := by intro he; rw [he,hz] at hn; contradiction
    have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
    change 1 ≤ i.val
    omega
  have hnext : ∀ x ∈ A.erase 0, x ≠ a 1 → a 2 ≤ x := by
    intro x hx hn1
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hmin (a i) (by exact hx)
    have hi := hs.le_iff_le.mp hh
    have hn1 : i ≠ 1 := fun he => hn1 (congrArg a he)
    have hv : i.val ≠ 1 := fun he => hn1 (Fin.ext he)
    apply hs.monotone
    change 1 ≤ i.val at hi
    change 2 ≤ i.val
    omega
  have hq : a 9 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (9 : Fin 11) < 10 by decide); omega,hm 9⟩
  have hu : a 8 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (8 : Fin 11) < 10 by decide); omega,hm 8⟩
  have hmax : ∀ x ∈ A.erase l, x ≤ a 9 := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hi : i ≠ 10 := by intro he; rw [he,ht] at hn; contradiction
    have hv : i.val ≠ 10 := fun he => hi (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 9
    have := i.isLt
    omega
  have hprev : ∀ x ∈ A.erase l, x ≠ a 9 → x ≤ a 8 := by
    intro x hx hn
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hs.le_iff_le.mp (hmax (a i) hx)
    have hn : i ≠ 9 := fun he => hn (congrArg a he)
    have hv : i.val ≠ 9 := fun he => hn (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 9 at hh
    change i.val ≤ 8
    omega
  have hsecond : 2*11 ≤ a 9+4 := by
    obtain ⟨x,hx,hn,hs⟩ := hsecond
    have := hmax x (Finset.mem_erase.mpr ⟨hn,hx⟩)
    omega
  have peel := peeling 11 hH1 hH2 hH3 SmallerH4 A l (a 1) (a 9)
    (by decide) hc h0 hl hb hg hlarge hx hmin hq hmax hsecond
  by_cases hleft : 3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inl hleft))))
  by_cases hright : 3 ≤ ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inr hright))))
  have hpos : 0  <  a 1 := by have := hs (show (0 : Fin 11) < 1 by decide); omega
  have h12 : a 1 < a 2 := hs (by decide)
  have huv : a 8 < a 9 := hs (by decide)
  have hvl : a 9 < l := by have := hs (show (9 : Fin 11) < 10 by decide); omega
  have hleft2 : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
    have := left_exposure_ge_two A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext
    omega
  have hright2 : ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card=2 := by
    have := right_exposure_ge_two A l (a 8) (a 9) hu hq huv hvl hmax hprev
    omega
  have hgenL := (left_generated_iff A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext).mp hleft2
  have hgenR := (right_generated_iff A l (a 8) (a 9) hu hq huv hvl hmax hprev).mp hright2
  have hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0  <  p.val ∧ p.val  <  q.val ∧ q.val  <  i.val ∧ a 0+a i=a p+a q := by
    intro i hi
    have hi0 : a 0 < a i := hs (by change 0 < i.val; omega)
    have hi1 : a 1 < a i := hs (by change 1 < i.val; omega)
    have hi2 : a 2 < a i := hs (by change 2 < i.val; omega)
    have hsum := hgenL (a i) (hm i) (by omega) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hp0 := Finset.ne_of_mem_erase hx
    have hp : (0 : Fin 11) < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqi : q < i := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hp,hpq,hqi,by omega⟩
  have hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val  <  p.val ∧ p.val  <  q.val ∧ q.val  <  10 ∧ a i+a 10=a p+a q := by
    intro i hi
    have him : a i < a 10 := hs (by change i.val < 10; omega)
    have hiu : a i < a 8 := hs (by change i.val < 8; omega)
    have hiv : a i < a 9 := hs (by change i.val < 9; omega)
    have hsum := hgenR (a i) (Finset.mem_erase.mpr ⟨by omega,hm i⟩) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hqn := Finset.ne_of_mem_erase hy
    have hqb := hb (a q) (hm q)
    have hip : i < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqm : q < (10 : Fin 11) := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hip,hpq,hqm,by omega⟩
  have hh := hCover a hs hz (by rwa [hA]) (by omega) hgl hgr
  rwa [hA] at hh
theorem base11
    (hRootA : ∀ (a : Fin 11 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 17 ≤ a 10)
    (_hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)
    (_hroot : a 0+a 4=a 1+a 3),
    26 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hRootB : ∀ (a : Fin 11 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 17 ≤ a 10)
    (_hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)
    (_hroot : a 0+a 4=a 2+a 3),
    26 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : OMA.R_arxiv_2402_01471_R2.H1) (hH2 : OMA.R_arxiv_2402_01471_R2.H2) (hH3 : OMA.R_arxiv_2402_01471_R2.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  11 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=11)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*11 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*11 ≤ x+4) :
    3*11-7 ≤ (restrictedSumset A).card := by
  apply base_from_cover ?_ hH1 hH2 hH3 SmallerH4 A l hc h0 hl hb hg hlarge hsecond
  intro a hs hz hg hl hgl hgr
  have et := third_left a hgl
  have ef := fourth_left a hgl
  have h34 := hs (show (3 : Fin 11)<4 by decide)
  rcases ef with ef | ef | ef
  · omega
  · exact hRootA a hs hz hg hl hgl hgr ef
  · exact hRootB a hs hz hg hl hgl hgr ef

end H4Base11

/-! ## Assembly -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2402_01471_R2_H4_R1.H2 := by
  intro c8 c10 cA cB g0
  obtain ⟨g1, g2, g3⟩ := g0
  have s9 : ∀ n, 8 ≤ n → n < 9 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id = 1 →
      2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) →
      3 * n - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset X).card := by
    intro n hn1 hn2 X d hX h0 hd hb hg hl hs
    obtain rfl : n = 8 := by omega
    have h17 := c8 X d hX h0 hd hg (by omega)
    omega
  have s10 : ∀ n, 8 ≤ n → n < 10 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id = 1 →
      2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) →
      3 * n - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset X).card := by
    intro n hn1 hn2 X d hX h0 hd hb hg hl hs
    by_cases h8 : n = 8
    · exact s9 n hn1 (by omega) X d hX h0 hd hb hg hl hs
    · obtain rfl : n = 9 := by omega
      exact H4Base9.base9 g1 g2 g3 s9 X d hX h0 hd hb hg hl hs
  have s11 : ∀ n, 8 ≤ n → n < 11 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id = 1 →
      2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) →
      3 * n - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset X).card := by
    intro n hn1 hn2 X d hX h0 hd hb hg hl hs
    by_cases h10 : n < 10
    · exact s10 n hn1 h10 X d hX h0 hd hb hg hl hs
    · obtain rfl : n = 10 := by omega
      exact H4Base10.base_from_cover c10 g1 g2 g3 s10 X d hX h0 hd hb hg hl hs
  intro A l hk hk11 h0 hl hle hg hd hx
  by_cases h11 : A.card < 11
  · exact s11 A.card (by omega) h11 A l rfl h0 hl hle hg hd hx
  · have hc : A.card = 11 := by omega
    rw [hc] at hd hx ⊢
    exact H4Base11.base11 cA cB g1 g2 g3 s11 A l hc h0 hl hle hg hd hx

end OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1

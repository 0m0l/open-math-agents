import OMAReductions.R_arxiv_2608_04760_R1_H4_R1_H2_R1
namespace H4Base10
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1



open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1

-- Lemma 13: two different increasing pairs with equal sums are nested.
private def nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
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

private def adjacent (a : Fin 10 → ℕ) (hs : StrictMono a) :
    a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 6 ∧ a 6 < a 7 ∧ a 7 < a 8 ∧ a 8 < a 9 :=
  ⟨hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel)⟩

-- Lemma 15: primitive integer scaling, using an integral scale.
private def primitive_scale {k : ℕ} (a v : Fin k → ℕ) (d : ℕ)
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

private def terminal (a v : Fin 10 → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1) (hl : 15 ≤ a 9)
    (hb : (restrictedSumset (Finset.univ.image a)).card < 23)
    (hv : ∀ i, a i = v i * d)
    (hc : v 9 < 15 ∨ 23 ≤ (restrictedSumset (Finset.univ.image v)).card) : False := by
  have he := primitive_scale a v d hg hv
  subst a
  rcases hc with hc | hc <;> omega




open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1
private def collision_auto {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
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




open OMA.S_arxiv_2608_04760

private def collision_filtered {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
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
private def gap_collision (ai aj ah ax left right : ℤ)
    (hl : left = aj-ai) (hr : right = ax-ah) :
    ai+ax=aj+ah ↔ right-left=0 := by omega

private def gap_interval_collision (a : ℕ → ℤ) (i j h t : ℕ)
    (hij : i ≤ j) (hht : h ≤ t) :
    a i+a t=a j+a h ↔
      (∑ q ∈ Finset.Ico h t, (a (q+1)-a q)) -
        (∑ q ∈ Finset.Ico i j, (a (q+1)-a q)) = 0 := by
  rw [Finset.sum_Ico_sub a hht, Finset.sum_Ico_sub a hij]
  omega

-- The four distinct indices can be labelled by four-element subsets.
private def candidate_count : ((Finset.range 8).powersetCard 4).card = 70 := by decide +kernel

private def common_divisor_gaps (a : ℕ → ℕ) (k d : ℕ) (hz : a 0 = 0)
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

private def gap_gcd (a : ℕ → ℕ) (k : ℕ) (hz : a 0 = 0)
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
private def cover_induction {V : Type*} (height : V → ℕ) (I : V → Prop)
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
private def linear_witness {d m : ℕ} (g v : Fin d → ℤ)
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

private def positive_rejection {d : ℕ} (g v : Fin d → ℤ)
    (hg : ∀ i, 0 < g i) (hv : ∀ i, 0 ≤ v i) (hp : ∃ i, 0 < v i)
    (hz : ∑ i, v i*g i = 0) : False := by
  have h : 0 < ∑ i, v i*g i := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hv i) (hg i).le
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i, Finset.mem_univ i, mul_pos hi (hg i)⟩
  omega



private def pair_count {k : ℕ} (a : Fin k → ℕ) (P : List (Fin (k*k)))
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
private def third_left (a : Fin 10 → ℕ) (hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 3=a 1+a 2 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide +kernel)
  have hpv : p.val ∈ Finset.Icc 1 1 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private def fourth_left (a : Fin 10 → ℕ) (hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 4=a 1+a 2 ∨ a 0+a 4=a 1+a 3 ∨ a 0+a 4=a 2+a 3 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 4 (by decide +kernel)
  have hpv : p.val ∈ Finset.Icc 1 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private def generation_left (a : Fin 10 → ℕ) (hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 5=a 1+a 2 ∨ a 0+a 5=a 1+a 3 ∨ a 0+a 5=a 1+a 4 ∨ a 0+a 5=a 2+a 3 ∨ a 0+a 5=a 2+a 4 ∨ a 0+a 5=a 3+a 4 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 5 (by decide +kernel)
  have hpv : p.val ∈ Finset.Icc 1 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 4 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private def third_right (a : Fin 10 → ℕ) (hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q) :
    a 6+a 9=a 7+a 8 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 6 (by decide +kernel)
  have hpv : p.val ∈ Finset.Icc 7 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 8 8 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private def fourth_right (a : Fin 10 → ℕ) (hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q) :
    a 5+a 9=a 6+a 7 ∨ a 5+a 9=a 6+a 8 ∨ a 5+a 9=a 7+a 8 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 5 (by decide +kernel)
  have hpv : p.val ∈ Finset.Icc 6 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 7 8 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private def generation_right (a : Fin 10 → ℕ) (hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q) :
    a 4+a 9=a 5+a 6 ∨ a 4+a 9=a 5+a 7 ∨ a 4+a 9=a 5+a 8 ∨ a 4+a 9=a 6+a 7 ∨ a 4+a 9=a 6+a 8 ∨ a 4+a 9=a 7+a 8 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 4 (by decide +kernel)
  have hpv : p.val ∈ Finset.Icc 5 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 6 8 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def collision_explicit {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin k × Fin k)) (R : List (Fin k × Fin k × Fin k × Fin k))
    (hn : P.Nodup) (hv : ∀ p ∈ P, p.1 < p.2)
    (hc : P.all (fun p => P.all (fun q =>
      decide ((p.1 < q.1 ∧ q.2 < p.2) → (p.1,q.1,q.2,p.2) ∈ R))) = true)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ r ∈ R, a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs P hn hv hb
  have hc := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq)
  exact ⟨(p.1,q.1,q.2,p.2),hc ⟨hi,hj⟩,he⟩

private def pair_bound {k : ℕ} (a : Fin k → ℕ) (P : List (Fin k × Fin k))
    (hv : ∀ p ∈ P, a p.1 ≠ a p.2)
    (hn : (P.map fun p => a p.1+a p.2).Nodup) :
    P.length ≤ (restrictedSumset (Finset.univ.image a)).card := by
  have he : (P.map fun p => a p.1+a p.2).toFinset.card=P.length := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
  rw [← he]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1,by simp,rfl⟩)
    (Finset.mem_image.mpr ⟨p.2,by simp,rfl⟩) (hv p hp)

section Nodes
variable (a : Fin 10 → ℕ)
  (H : StrictMono a ∧ a 0=0 ∧ (Finset.univ.image a).gcd id=1 ∧
    15 ≤ a 9 ∧ (restrictedSumset (Finset.univ.image a)).card < 23 ∧
    (∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) ∧ (∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q))
include H

private def n4 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 1+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n5 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 1+a 6=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n3 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,8),(4,7),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n5 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n5 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n7 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 4+a 5) (e7: a 0+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n8 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 4+a 5) (e7: a 0+a 6=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n9 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 4+a 5) (e7: a 1+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n6 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(0,5),(1,5),(1,6),(2,3),(2,4),(2,5),(3,5),(3,6),(2,6),(3,7),(3,8),(4,8),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(0,2,3,4),(0,2,3,5),(0,2,4,5),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,3,5,6),(2,3,5,6),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n7 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n8 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n4 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n8 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n4 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n9 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n7 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n8 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n4 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n11 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 7) (e7: a 1+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,9,10,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n10 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,8),(4,7),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n5 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n11 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n5 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n2 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,8),(4,7),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n3 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n6 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n6 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n10 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n6 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n13 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 1+a 7=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,7),(2,5),(2,6),(3,7),(3,6),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n12 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(0,5),(0,6),(1,6),(1,7),(2,7),(2,6),(3,7),(2,8),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,6,7),(0,2,6,7),(1,2,6,7),(2,3,7,8),(2,4,7,8),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n13 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n14 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,8),(0,3),(0,4),(0,5),(1,5),(1,6),(2,6),(2,8),(2,7),(3,6),(3,8),(3,7),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,5,8),(0,1,6,8),(0,2,6,8),(0,2,7,8),(0,3,6,8),(0,3,7,8),(0,4,7,8),(0,5,7,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,5,7,8),(2,3,6,7),(3,4,7,8),(3,5,7,8),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,5,8,9),(3,6,8,9),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n1 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n14 a H e0 e1 e2 e3 e4 he
  · exact n12 a H e0 e1 e2 e3 e4 he
  · exact n2 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n17 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n4 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · exact n4 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n19 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 3+a 5) (e7: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,10,11,12,13] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n18 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,7),(1,6),(2,6),(3,7),(3,6),(3,8),(4,8),(4,7),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,4,5),(2,3,6,7),(1,2,5,6),(3,4,7,8),(3,5,7,8),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n19 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n20 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(0,1,4,5),(2,3,6,7),(3,4,7,8),(3,4,7,9),(3,4,8,9),(3,6,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n4 a H e0 e1 e2 e3 he e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n4 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n4 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n19 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · exact n4 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n16 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,8),(4,7),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(0,1,4,5),(2,3,5,6),(3,4,6,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n17 a H e0 e1 e2 e3 e4 e5 he
  · exact n3 a H e0 e1 e2 e3 he e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n18 a H e0 e1 e2 e3 e4 e5 he
  · exact n3 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n20 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n22 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(1,7),(0,5),(0,6),(2,7),(1,6),(2,6),(3,7),(2,8),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,6,7),(0,2,6,7),(1,2,6,7),(2,3,7,8),(2,4,7,8),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n24 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 2+a 7=a 3+a 6) (e7: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n23 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,7,8),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n24 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n25 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,9),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,6,8,9),(4,5,6,7),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n24 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n21 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,6,7),(1,3,6,7),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n22 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n23 a H e0 e1 e2 e3 e4 e5 he
  · exact n25 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n27 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,4,6),(1,3,5,6),(1,4,5,6),(0,1,4,5),(0,3,4,5),(1,3,4,5),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n26 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,8),(0,5),(1,5),(1,7),(2,6),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,6,8),(1,3,6,8),(1,3,7,8),(1,4,7,8),(1,5,7,8),(1,2,6,7),(1,3,6,7),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n27 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n15 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n26 a H e0 e1 e2 e3 e4 he
  · exact n21 a H e0 e1 e2 e3 e4 he
  · exact n16 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n29 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(3,9),(4,6),(4,8),(4,7),(4,9),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(0,2,3,5),(2,3,5,6),(1,2,3,5),(3,4,6,7),(3,4,6,9),(3,4,8,9),(3,4,7,9),(3,6,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n32 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 8=a 4+a 7) (e7: a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n31 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(3,9),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,5,8,9),(3,6,8,9),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n32 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n32 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n33 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(1,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(2,3,5,6),(2,4,5,6),(1,2,3,5),(1,2,4,5),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n32 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n32 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n30 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,8),(3,4,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n31 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n33 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n35 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,6),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(0,1,3,6),(0,1,4,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n34 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,8),(2,3),(0,5),(2,5),(1,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,8),(1,2,5,8),(1,3,5,8),(1,3,6,8),(1,3,7,8),(1,4,6,8),(1,4,7,8),(1,5,7,8),(0,2,3,5),(1,2,3,5),(3,4,6,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n35 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n28 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n34 a H e0 e1 e2 e3 e4 he
  · exact n30 a H e0 e1 e2 e3 e4 he
  · exact n29 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n37 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(2,7),(2,9),(0,5),(3,5),(3,6),(3,7),(3,9),(4,5),(4,6),(4,8),(4,7),(4,9),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(2,3,5,9),(2,3,6,9),(2,3,7,9),(2,4,5,9),(2,4,6,9),(2,4,8,9),(2,4,7,9),(2,6,8,9),(0,2,3,5),(0,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,9),(3,4,6,9),(3,4,8,9),(3,4,7,9),(3,6,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n38 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(2,3),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(2,4,5,6),(0,2,3,5),(0,2,4,5),(3,4,5,6),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n39 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(2,3),(2,4),(2,5),(0,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,5),(1,2,4,5),(0,2,3,5),(0,2,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n36 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n39 a H e0 e1 e2 e3 e4 he
  · exact n38 a H e0 e1 e2 e3 e4 he
  · exact n37 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n0 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · exact n1 a H e0 e1 e2 e3 he
  · exact n15 a H e0 e1 e2 e3 he
  · exact n28 a H e0 e1 e2 e3 he
  · exact n36 a H e0 e1 e2 e3 he

private def n44 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 0+a 8=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n45 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 0+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n46 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 0+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n47 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 0+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n48 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 0+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n49 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) (e7: a 0+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n43 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,8),(0,3),(0,4),(1,8),(0,5),(0,6),(2,8),(0,7),(1,7),(3,8),(2,7),(3,7),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,7,8),(0,2,7,8),(0,3,7,8),(0,4,7,8),(0,5,7,8),(0,6,7,8),(1,2,7,8),(1,3,7,8),(1,4,7,8),(1,5,7,8),(1,6,7,8),(2,3,7,8),(2,4,7,8),(2,5,7,8),(2,6,7,8),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · exact n44 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n46 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n47 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n48 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n49 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n44 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n46 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n47 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n48 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n46 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n47 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n46 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n51 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 3) (e7: a 1+a 9=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n52 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 3) (e7: a 1+a 9=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n53 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 3) (e7: a 1+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n54 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 3) (e7: a 1+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n55 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 3) (e7: a 1+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n50 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,9),(0,6),(1,6),(2,8),(1,7),(2,6),(2,9),(2,7),(3,7),(3,9),(4,7),(5,7),(4,9),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,8,9),(1,2,6,9),(1,2,7,9),(1,3,7,9),(1,4,7,9),(1,5,7,9),(1,6,7,9),(2,3,7,8),(2,4,7,8),(2,5,7,8),(2,6,7,8),(1,2,6,7),(2,3,7,9),(2,4,7,9),(2,5,7,9),(2,6,7,9),(3,4,7,9),(3,5,7,9),(3,6,7,9),(4,5,7,9),(4,6,7,9),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n51 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n52 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n53 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n54 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n55 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n51 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n52 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n53 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n54 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n51 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n52 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n53 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n51 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n52 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n51 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n57 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 6=a 2+a 3) (e7: a 2+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n58 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 6=a 2+a 3) (e7: a 2+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n59 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 6=a 2+a 3) (e7: a 2+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,9,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n60 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 6=a 2+a 3) (e7: a 2+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,9,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n56 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6),(1,7),(2,8),(2,5),(2,6),(3,8),(2,7),(3,7),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,2,5,7),(1,2,6,7),(2,3,7,8),(2,4,7,8),(2,5,7,8),(2,6,7,8),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n57 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n58 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n59 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n60 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n57 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n58 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n59 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n57 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n58 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n57 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n62 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 6) (e7: a 1+a 7=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n63 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 6) (e7: a 1+a 8=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,6,7,8,9,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n64 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 6) (e7: a 1+a 9=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,7,8,9,10,11,12,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n61 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,2,3,7),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,2,3,8),(1,2,4,8),(1,2,5,8),(1,2,6,8),(1,2,7,8),(1,2,3,9),(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,2,7,9),(1,2,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · exact n44 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n51 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n57 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n51 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n62 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n57 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n51 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n63 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n62 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n57 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n51 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n64 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n63 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n62 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n57 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n51 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n66 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 7) (e7: a 0+a 8=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,6,7,8,9,10,11,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n67 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 7) (e7: a 0+a 8=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,10,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n65 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,8),(0,3),(0,4),(0,5),(0,6),(0,7),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,7),(2,8),(3,8),(4,9),(3,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,7,8),(0,2,3,8),(0,2,4,8),(0,2,5,8),(0,2,6,8),(0,2,7,8),(0,3,7,8),(0,2,3,4),(0,2,3,5),(0,2,4,5),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,2,3,7),(0,2,4,7),(0,2,5,7),(0,2,6,7),(1,2,3,7),(1,2,4,7),(1,2,5,7),(1,2,6,7),(2,3,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n66 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n67 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n58 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n52 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n45 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n52 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n58 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n52 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n67 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n58 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n52 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n69 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 6+a 7) (e7: a 1+a 7=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,10,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n68 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,7),(4,8),(4,7),(2,8),(4,9),(3,8),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,2,3,7),(1,2,4,7),(1,2,5,7),(1,2,6,7),(2,3,7,8),(2,4,7,8),(3,4,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · exact n46 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n53 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n46 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n59 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n53 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n46 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n69 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n59 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n53 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n46 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n42 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,8),(2,7),(3,7),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · exact n43 a H e0 e1 e2 e3 e4 e5 he
  · exact n50 a H e0 e1 e2 e3 e4 e5 he
  · exact n43 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n56 a H e0 e1 e2 e3 e4 e5 he
  · exact n50 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n43 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n61 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n65 a H e0 e1 e2 e3 e4 e5 he
  · exact n68 a H e0 e1 e2 e3 e4 e5 he
  · exact n61 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n65 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n61 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n72 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 4=a 2+a 3) (e7: a 0+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,7,9,10,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n71 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,6),(3,7),(3,9),(4,6),(3,8),(2,7),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,5,6),(0,2,5,6),(1,2,5,6),(3,4,6,7),(3,4,6,9),(3,4,8,9),(3,5,8,9),(3,4,6,8),(2,3,6,7),(2,4,6,7),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · exact n44 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n72 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n44 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n72 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n44 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n72 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 e4 he e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n74 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 5=a 2+a 3) (e7: a 3+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,8,10,11,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n75 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 5=a 2+a 3) (e7: a 3+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h5.le
  apply terminal a ![0,2,6,8,10,12,13,14,16,17] (a 6-a 5) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · right; exact pair_count ![0,2,6,8,10,12,13,14,16,17] [1,2,3,4,5,6,7,8,9,16,18,19,27,28,29,36,38,39,48,49,58,59,69] (by decide +kernel) (by decide +kernel)

private def n73 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,9),(4,6),(3,8),(5,6),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(2,3,5,6),(3,4,6,7),(3,5,6,7),(3,4,6,9),(3,5,6,9),(3,4,8,9),(3,5,8,9),(3,4,6,8),(3,5,6,8),(4,5,6,8),(4,5,6,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n51 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n51 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n74 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n75 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n51 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n74 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n51 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n51 a H e0 e1 e2 e3 e4 he e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n77 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 3+a 7=a 5+a 6) (e7: a 0+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,9,11,12,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n76 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 3+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(3,6),(2,6),(4,6),(4,7),(3,7),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(0,1,3,6),(0,1,4,6),(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(3,4,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n77 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n74 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · exact n72 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n72 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n74 a H e0 e1 e2 e3 e4 e5 he e6
  · exact n72 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n70 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n71 a H e0 e1 e2 e3 e4 e5 he
  · exact n73 a H e0 e1 e2 e3 e4 e5 he
  · exact n71 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n61 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n61 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n76 a H e0 e1 e2 e3 e4 e5 he
  · exact n61 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n61 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n80 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 7=a 4+a 5) (e7: a 1+a 7=a 2+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,9,10,11,12,13] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n81 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 7=a 4+a 5) (e7: a 1+a 7=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h5.le
  apply terminal a ![0,2,4,6,8,10,11,12,13,14] (a 6-a 5) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n79 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(0,5),(1,5),(1,6),(1,7),(2,6),(2,5),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,5,6),(0,2,5,6),(1,2,5,6),(1,2,6,7),(1,2,5,7),(2,3,7,8),(3,4,8,9),(3,5,8,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n80 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n80 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n81 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n78 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n79 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n79 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n82 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,6),(0,7),(0,3),(0,4),(0,5),(1,5),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,1,5,7),(0,2,6,7),(0,2,5,7),(0,3,5,7),(0,3,6,7),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,4,7,8),(3,5,7,8),(3,6,7,8),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,6,7,9),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,6,7,9),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n41 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n82 a H e0 e1 e2 e3 e4 he
  · exact n78 a H e0 e1 e2 e3 e4 he
  · exact n42 a H e0 e1 e2 e3 e4 he
  · exact n70 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n86 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 3+a 4) (e7: a 3+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,10,11,12] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n87 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 3+a 4) (e7: a 3+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,10,12,13] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n88 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 3+a 4) (e7: a 3+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,10,13,14] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n85 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,9),(3,7),(4,6),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(3,4,6,9),(3,4,8,9),(3,4,7,9),(3,5,7,9),(3,5,8,9),(3,6,7,9),(3,6,8,9),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n86 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n87 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n88 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n86 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n87 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n86 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n89 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,4),(0,5),(1,5),(1,6),(2,6),(3,5),(3,6),(3,7),(3,8),(3,9),(2,7),(4,7),(4,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,4,6),(0,1,5,6),(0,3,5,6),(0,1,4,5),(1,3,5,6),(2,3,5,6),(3,4,7,8),(3,4,7,9),(3,4,8,9),(2,3,5,7),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · exact n86 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n44 a H e0 e1 e2 e3 he e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n86 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n86 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n91 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 6+a 7) (e7: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,3,4,7,10,11,12,13,15,16] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · right; exact pair_count ![0,3,4,7,10,11,12,13,15,16] [1,2,3,4,5,6,7,8,9,15,18,19,27,29,38,39,45,48,49,57,59,69,79] (by decide +kernel) (by decide +kernel)

private def n90 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(5,7),(5,8),(4,8),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,5,7,8),(4,5,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · exact n45 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n87 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n91 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n87 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n45 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n84 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,6),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n43 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) e5 he
  · exact n43 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n85 a H e0 e1 e2 e3 e4 e5 he
  · exact n43 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n43 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n89 a H e0 e1 e2 e3 e4 e5 he
  · exact n90 a H e0 e1 e2 e3 e4 e5 he
  · exact n89 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n93 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 6+a 7) (e6: a 2+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n86 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n86 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n86 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n95 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 6+a 7) (e6: a 2+a 6=a 3+a 5) (e7: a 1+a 7=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n94 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 6+a 7) (e6: a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(2,5),(2,8),(1,6),(2,6),(2,7),(3,7),(4,7),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,5,7),(1,2,6,7),(0,1,4,5),(2,3,7,8),(2,4,7,8),(1,2,5,6),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n95 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n95 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n44 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n96 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 6+a 7) (e6: a 3+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,6),(2,7),(3,4),(1,6),(3,6),(3,8),(4,5),(4,6),(4,7),(3,7),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,3,4,5),(1,3,4,5),(2,3,4,6),(2,4,5,6),(2,3,4,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(1,3,4,6),(1,4,5,6),(3,4,5,6),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,7),(3,4,6,7),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n72 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n72 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n72 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n92 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n71 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) e5 he
  · exact n71 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n93 a H e0 e1 e2 e3 e4 e5 he
  · exact n94 a H e0 e1 e2 e3 e4 e5 he
  · exact n94 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n96 a H e0 e1 e2 e3 e4 e5 he
  · exact n89 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n89 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n99 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 1+a 7=a 2+a 5) (e7: a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n98 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 1+a 7=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(0,1,4,5),(2,3,5,6),(3,4,7,8),(3,4,7,9),(3,4,8,9),(3,5,8,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n81 a H e0 e1 e2 e3 he e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n99 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n99 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n81 a H e0 e1 e2 e3 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n99 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n100 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(2,5),(1,6),(2,6),(3,8),(2,7),(3,7),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,5,7),(1,2,6,7),(0,1,4,5),(1,2,5,6),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n99 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n99 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n99 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n101 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(3,9),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(3,4,6,7),(3,5,6,7),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,6,7,9),(3,6,8,9),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n99 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n99 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n99 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n97 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,5,6),(1,2,5,7),(1,2,6,7),(1,3,6,7),(2,3,6,7),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n98 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n100 a H e0 e1 e2 e3 e4 e5 he
  · exact n101 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n98 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n104 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 8=a 4+a 7) (e7: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,9,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n103 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(1,7),(0,5),(1,5),(2,5),(3,5),(3,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(1,2,5,7),(1,3,5,7),(1,3,6,7),(1,4,6,7),(1,5,6,7),(0,1,4,5),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n104 a H e0 e1 e2 e3 e4 e5 e6 he

private def n105 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 6) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(2,3,5,6),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n104 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · exact n104 a H e0 e1 e2 e3 e4 e5 he e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n102 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,5),(3,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,7),(5,8),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(1,2,5,7),(1,3,5,7),(1,3,6,7),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,5,8,9),(4,6,7,9),(5,6,7,8),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n103 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n105 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n83 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n102 a H e0 e1 e2 e3 e4 he
  · exact n97 a H e0 e1 e2 e3 e4 he
  · exact n84 a H e0 e1 e2 e3 e4 he
  · exact n92 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n109 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 7=a 4+a 6) (e7: a 2+a 8=a 3+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,8,10,11,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n110 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 7=a 4+a 6) (e7: a 2+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,8,10,12,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n108 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(0,6),(2,8),(1,5),(1,6),(1,7),(3,7),(3,8),(3,9),(2,6),(2,7),(4,8),(4,7),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,4,5),(0,1,4,6),(0,1,5,6),(2,3,7,8),(2,4,7,8),(1,2,6,7),(3,4,7,8),(3,4,8,9),(3,4,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n109 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n110 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n109 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n111 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,9),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(2,3,5,9),(2,3,6,9),(2,3,7,9),(2,4,5,9),(2,4,6,9),(2,4,8,9),(2,4,7,9),(2,5,7,9),(2,5,8,9),(2,6,7,9),(2,6,8,9),(1,2,3,5),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n109 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n107 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,8),(4,7),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(2,3,4,5),(2,3,4,7),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,9),(3,4,6,9),(3,4,8,9),(3,4,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n108 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n111 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n114 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 6=a 2+a 5) (e7: a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,8,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n113 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(3,5,6,7),(3,4,6,8),(3,4,7,8),(3,5,6,8),(3,5,7,8),(3,6,7,8),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n114 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n114 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n114 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n115 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,6),(2,3),(2,4),(2,5),(2,8),(1,5),(2,6),(2,7),(3,7),(4,7),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,6),(1,2,4,6),(1,2,5,6),(2,3,7,8),(2,4,7,8),(1,2,3,5),(1,2,4,5),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n114 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n114 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n114 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n117 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 2+a 8=a 4+a 7) (e7: a 3+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,9,12,14,17] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · right; exact pair_count ![0,1,2,3,4,6,9,12,14,17] [1,2,3,4,5,6,7,8,9,14,15,16,17,18,19,25,26,28,29,39,49,59,69] (by decide +kernel) (by decide +kernel)

private def n116 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 2+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,4),(0,5),(2,5),(2,6),(1,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(0,1,4,5),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n114 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n114 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n114 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n117 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n110 a H e0 e1 e2 e3 e4 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n118 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(2,3,4,5),(2,3,4,9),(2,3,5,9),(2,3,6,9),(2,3,7,9),(2,3,8,9),(2,4,5,9),(2,4,6,9),(2,4,7,9),(2,4,8,9),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n110 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n112 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(2,7),(2,8),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,6),(1,2,5,6),(0,2,3,5),(2,3,6,7),(2,3,6,8),(2,3,7,8),(2,4,7,8),(1,2,3,5),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n113 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n115 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n116 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n118 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n121 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 7=a 4+a 6) (e7: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n120 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,6),(2,3),(2,4),(2,5),(1,5),(2,6),(3,8),(2,7),(3,7),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,2,3,5),(1,2,4,5),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · exact n121 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n122 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(3,9),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(2,3,5,6),(1,2,3,5),(1,2,4,5),(3,4,6,7),(3,5,6,7),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,6,7,9),(3,6,8,9),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · exact n121 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n123 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n121 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n119 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(2,3,4,5),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,5,7,8),(3,6,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,5,8,9),(3,6,7,9),(3,6,8,9),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n120 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n122 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n120 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n123 a H e0 e1 e2 e3 e4 e5 he

private def n126 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 6=a 4+a 5) (e7: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,8,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n125 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 6=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,6),(2,3),(2,4),(2,5),(1,5),(2,6),(3,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,2,3,5),(1,2,4,5),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n126 a H e0 e1 e2 e3 e4 e5 e6 he

private def n128 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 5+a 8=a 6+a 7) (e7: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  apply terminal a ![0,3,6,9,12,18,20,22,24,26] ((a 1-a 0)-(a 6-a 5)) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> omega
  · right; exact pair_count ![0,3,6,9,12,18,20,22,24,26] [1,2,3,4,5,6,7,8,9,14,15,16,17,18,19,27,28,29,37,38,39,47,48] (by decide +kernel) (by decide +kernel)

private def n127 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(1,7),(2,3),(0,5),(1,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,4),(1,2,3,6),(1,3,5,6),(1,4,5,6),(1,2,3,7),(1,3,5,7),(1,3,6,7),(1,4,5,7),(1,4,6,7),(0,1,4,5),(0,2,3,5),(1,2,3,5),(3,4,5,6),(4,5,7,8),(4,5,7,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n128 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n126 a H e0 e1 e2 e3 e4 e5 he e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n124 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,7),(2,3),(0,5),(1,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,6),(1,3,5,6),(1,4,5,6),(1,2,3,7),(1,3,5,7),(1,3,6,7),(1,4,5,7),(1,4,6,7),(0,2,3,5),(1,2,3,5),(3,4,5,6),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,5,8,9),(4,6,7,9),(5,6,7,8),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n125 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n127 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n106 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n124 a H e0 e1 e2 e3 e4 he
  · exact n119 a H e0 e1 e2 e3 e4 he
  · exact n107 a H e0 e1 e2 e3 e4 he
  · exact n112 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n130 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,3),(0,4),(1,5),(2,3),(2,4),(2,5),(2,6),(2,7),(2,9),(0,5),(0,6),(3,6),(3,7),(3,9),(1,6),(4,6),(4,8),(4,7),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,6,7),(2,4,6,7),(2,3,6,9),(2,3,7,9),(2,4,6,9),(2,4,8,9),(2,4,7,9),(0,2,3,5),(0,2,4,5),(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(3,4,6,7),(3,4,6,9),(3,4,8,9),(3,4,7,9),(1,2,3,6),(1,2,4,6),(1,2,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n133 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 3+a 7=a 4+a 6) (e7: a 1+a 9=a 2+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,7,8,9,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n132 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(1,9),(2,3),(2,4),(2,5),(2,8),(0,5),(2,6),(2,7),(3,7),(4,7),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,9),(1,2,4,9),(1,2,5,9),(1,2,8,9),(1,2,6,9),(1,2,7,9),(1,3,7,9),(1,4,7,9),(1,3,8,9),(1,4,8,9),(1,5,8,9),(2,3,7,8),(2,4,7,8),(0,2,3,5),(0,2,4,5),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n133 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n134 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(1,5),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(0,5),(0,6),(3,6),(3,7),(3,8),(3,9),(1,6),(1,7),(4,7),(4,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,3,5),(1,2,4,5),(2,3,6,7),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,3,6,9),(2,3,7,9),(2,3,8,9),(2,4,7,9),(2,4,8,9),(0,2,3,5),(0,2,4,5),(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(3,4,7,8),(3,4,7,9),(3,4,8,9),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,2,3,7),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n131 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(2,3),(2,4),(2,5),(2,6),(2,8),(0,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,6,8),(2,3,7,8),(2,4,6,8),(2,4,7,8),(0,2,3,5),(0,2,4,5),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n132 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n134 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n137 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 9=a 5+a 6) (e7: a 2+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,7,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n136 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 3+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(2,3),(2,4),(2,5),(2,8),(0,5),(2,6),(3,8),(2,7),(3,7),(4,7),(4,8),(4,9),(5,8),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,7,8),(2,4,7,8),(2,6,7,8),(0,2,3,5),(0,2,4,5),(3,4,7,8),(3,6,7,8),(4,6,7,8),(4,5,8,9),(4,6,7,9),(5,6,7,8),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n137 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n138 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,6),(0,3),(0,4),(1,5),(2,3),(2,4),(2,5),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(0,4,5,6),(0,2,3,4),(1,2,3,5),(1,2,4,5),(0,2,3,5),(0,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n135 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(2,3),(2,4),(2,5),(2,8),(0,5),(3,5),(3,8),(3,9),(4,5),(4,6),(4,8),(4,9),(5,8),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,8),(2,4,5,8),(2,4,6,8),(2,6,7,8),(0,2,3,5),(0,2,4,5),(3,4,5,8),(3,4,6,8),(3,6,7,8),(3,4,5,9),(3,4,6,9),(3,4,8,9),(3,5,8,9),(3,6,7,9),(4,6,7,8),(4,5,8,9),(4,6,7,9),(5,6,7,8),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n136 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n138 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n141 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 9=a 4+a 8) (e7: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n140 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 3+a 9=a 4+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,8),(3,6),(3,7),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5),(3,4,7,8),(3,5,6,8),(3,5,7,8),(3,6,7,8),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n141 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n141 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n142 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 6) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,7,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,5,8,9),(4,5,7,8),(4,5,7,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n141 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n141 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n139 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,9),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,6,7,9),(3,6,8,9),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n140 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n142 a H e0 e1 e2 e3 e4 e5 he

private def n129 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n139 a H e0 e1 e2 e3 e4 he
  · exact n135 a H e0 e1 e2 e3 e4 he
  · exact n130 a H e0 e1 e2 e3 e4 he
  · exact n131 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n40 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 1+a 3) (e3: a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · exact n41 a H e0 e1 e2 e3 he
  · exact n83 a H e0 e1 e2 e3 he
  · exact n106 a H e0 e1 e2 e3 he
  · exact n129 a H e0 e1 e2 e3 he

private def n147 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 4) (e7: a 1+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n146 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,8),(4,7),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n147 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n147 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n148 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n147 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n147 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n145 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,8),(4,7),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n146 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n148 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n149 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,7),(0,3),(1,3),(0,5),(0,6),(1,6),(0,4),(2,7),(2,6),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,3,7),(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,4,6,7),(0,1,3,5),(0,1,3,6),(0,1,3,4),(2,3,6,7),(2,4,6,7),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n150 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,5),(1,6),(0,4),(2,6),(2,8),(2,7),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(2,3,6,8),(2,3,7,8),(2,4,6,8),(2,4,7,8),(2,5,7,8),(2,3,6,7),(2,4,6,7),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,5,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,5,8,9),(3,6,8,9),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n144 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n150 a H e0 e1 e2 e3 e4 he
  · exact n149 a H e0 e1 e2 e3 e4 he
  · exact n145 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n152 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(2,9),(1,5),(3,5),(3,6),(3,8),(3,7),(3,9),(4,9),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(1,3,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,3,5,9),(2,3,6,9),(2,3,8,9),(2,3,7,9),(2,6,8,9),(3,6,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n153 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,6),(1,5),(1,6),(3,7),(3,6),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(1,2,5,6),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n154 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(3,5),(3,6),(3,8),(3,7),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(1,2,4,5),(3,4,6,8),(3,4,7,8),(3,5,7,8),(3,4,6,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n151 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n154 a H e0 e1 e2 e3 e4 he
  · exact n153 a H e0 e1 e2 e3 e4 he
  · exact n152 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n156 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(1,4),(1,5),(1,6),(1,7),(1,9),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(2,7),(4,8),(4,9),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,3,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,2,7,9),(1,4,8,9),(1,6,8,9),(2,3,5,6),(0,1,4,5),(0,2,4,5),(3,4,8,9),(3,6,8,9),(2,3,5,7),(2,3,6,7),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n157 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(0,5),(3,5),(3,6),(2,6),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(2,3,5,6),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n158 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,7),(2,7),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,6,7),(2,3,5,7),(2,4,6,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n155 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n158 a H e0 e1 e2 e3 e4 he
  · exact n157 a H e0 e1 e2 e3 e4 he
  · exact n156 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n143 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · exact n144 a H e0 e1 e2 e3 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · exact n151 a H e0 e1 e2 e3 he
  · exact n155 a H e0 e1 e2 e3 he

private def n163 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 4) (e7: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n164 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 4) (e7: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n165 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 4) (e7: a 3+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n166 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 4) (e7: a 3+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n162 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(1,6),(2,6),(3,6),(3,8),(3,9),(3,7),(4,6),(4,8),(4,7),(5,7),(4,9),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(3,4,6,8),(3,4,7,8),(3,5,7,8),(3,6,7,8),(3,4,6,9),(3,4,8,9),(3,4,7,9),(3,5,7,9),(3,6,7,9),(3,4,6,7),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,6,7,9),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n164 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n165 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n166 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n164 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n165 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n164 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n168 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 5+a 7) (e7: a 1+a 6=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n167 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(2,6),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,4,5,6),(0,1,3,4),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · exact n163 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n168 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n163 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n168 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n163 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n170 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 6+a 7) (e7: a 2+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,10,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n169 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 4+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,8),(2,5),(2,6),(2,7),(3,7),(4,5),(4,6),(4,7),(5,7),(5,8),(4,8),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(0,1,3,4),(2,3,7,8),(2,4,5,8),(2,4,6,8),(2,4,7,8),(2,5,7,8),(2,4,5,6),(2,4,5,7),(2,4,6,7),(3,4,5,7),(3,4,6,7),(4,5,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · exact n164 a H e0 e1 e2 e3 e4 e5 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n170 a H e0 e1 e2 e3 e4 e5 e6 he
  · exact n164 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n164 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n161 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(0,1,3,4),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n162 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n162 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n167 a H e0 e1 e2 e3 e4 e5 he
  · exact n169 a H e0 e1 e2 e3 e4 e5 he
  · exact n167 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n173 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 5=a 2+a 4) (e7: a 0+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,10,11,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n172 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,6),(0,1,5,6),(0,2,5,6),(0,1,3,5),(1,2,5,6),(0,1,3,4),(2,3,6,7),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · exact n173 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 he e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n174 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,8),(0,4),(2,4),(2,6),(2,7),(2,5),(1,6),(3,6),(3,7),(4,7),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,8),(1,2,6,8),(1,2,7,8),(1,2,5,8),(1,3,6,8),(1,3,7,8),(1,4,7,8),(0,1,3,4),(2,3,6,7),(1,2,4,6),(1,2,5,6),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n173 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n175 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n163 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6
  · exact n163 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) e6

private def n171 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n172 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n167 a H e0 e1 e2 e3 e4 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · exact n174 a H e0 e1 e2 e3 e4 e5 he
  · exact n175 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n167 a H e0 e1 e2 e3 e4 he (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n176 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,5),(0,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,6),(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,1,3,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,6,7,8),(4,6,7,8),(4,6,7,9),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n177 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,5),(0,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,6,7,9),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n160 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n177 a H e0 e1 e2 e3 e4 he
  · exact n176 a H e0 e1 e2 e3 e4 he
  · exact n161 a H e0 e1 e2 e3 e4 he
  · exact n171 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n180 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) (e6: a 2+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,6),(2,7),(1,5),(1,6),(3,8),(3,6),(3,7),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(1,2,5,6),(3,4,7,8),(3,5,7,8),(3,6,7,8),(4,5,7,8),(4,6,7,8),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n179 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,9),(1,5),(1,6),(3,8),(1,7),(3,7),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(2,3,8,9),(2,3,7,9),(1,2,5,6),(1,2,5,7),(1,2,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n180 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n183 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 6=a 2+a 5) (e7: a 3+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n182 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(3,5),(3,6),(3,9),(4,5),(4,6),(4,7),(5,6),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,4,8,9),(3,5,8,9),(4,5,6,7),(4,5,6,8),(4,5,6,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n183 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n184 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,9),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,6,7,9),(3,6,8,9),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n183 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n185 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,9),(1,5),(1,6),(1,7),(3,7),(3,8),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(2,3,7,9),(2,3,8,9),(1,2,5,6),(1,2,5,7),(1,2,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n181 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(1,5),(3,6),(3,7),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(2,3,6,8),(2,3,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n182 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n184 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n185 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n188 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 2+a 9=a 4+a 6) (e7: a 3+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e0,e1,e2,e3,e4,e5,e6,e7]
  · left; decide +kernel

private def n187 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 2+a 9=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n188 a H e0 e1 e2 e3 e4 e5 e6 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n188 a H e0 e1 e2 e3 e4 e5 e6 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])

private def n189 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,8),(2,9),(1,5),(1,7),(1,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(2,3,7,9),(2,3,8,9),(2,4,8,9),(2,5,8,9),(1,2,5,7),(1,2,5,8),(1,3,7,8),(3,4,8,9),(3,5,8,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n188 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · exact n188 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]) (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n186 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,9),(1,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(2,3,5,9),(2,3,6,9),(2,3,7,9),(2,4,6,9),(2,4,7,9),(2,4,8,9),(2,5,8,9),(2,6,7,9),(1,2,4,5),(3,4,6,7),(4,6,7,8),(4,5,8,9),(4,6,7,9),(5,6,7,8),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n187 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n189 a H e0 e1 e2 e3 e4 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n190 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,6,7,9),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n178 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n190 a H e0 e1 e2 e3 e4 he
  · exact n186 a H e0 e1 e2 e3 e4 he
  · exact n179 a H e0 e1 e2 e3 e4 he
  · exact n181 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n192 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,5),(1,6),(1,7),(1,9),(0,4),(2,4),(2,5),(0,5),(0,6),(3,6),(3,7),(3,8),(3,9),(2,6),(2,7),(4,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,2,4,7),(1,2,5,7),(1,3,6,7),(1,2,6,7),(1,2,4,9),(1,2,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,2,6,9),(1,2,7,9),(1,4,8,9),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(0,1,3,6),(0,1,4,6),(0,1,5,6),(0,2,4,6),(0,2,5,6),(3,4,8,9),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n194 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 6+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(1,5),(1,6),(1,7),(1,8),(1,9),(0,4),(2,4),(2,5),(0,5),(0,6),(0,7),(3,7),(3,8),(3,9),(2,6),(2,7),(2,8),(2,9),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,2,4,8),(1,2,5,8),(1,3,7,8),(1,2,6,8),(1,2,7,8),(1,2,4,9),(1,2,5,9),(1,3,7,9),(1,3,8,9),(1,2,6,9),(1,2,7,9),(1,2,8,9),(0,2,4,5),(0,1,5,6),(0,2,4,6),(0,2,5,6),(0,1,5,7),(0,1,6,7),(0,2,4,7),(0,2,5,7),(0,2,6,7),(2,3,7,8),(2,3,7,9),(2,3,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n193 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,8),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(3,8),(2,8),(4,8),(5,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(1,2,4,8),(1,2,5,8),(1,2,6,8),(1,3,6,8),(1,3,7,8),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(2,3,6,8),(2,3,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n194 a H e0 e1 e2 e3 e4 e5 (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he])

private def n196 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) (e6: a 5+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(2,7),(2,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(3,4,7,9),(3,4,8,9),(3,5,8,9),(2,3,5,7),(2,3,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,e6,he]

private def n195 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,8),(0,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)]
    [(1,2,4,5),(1,3,4,5),(1,2,4,8),(1,2,5,8),(1,3,4,8),(1,3,5,8),(1,3,6,8),(1,4,6,8),(1,4,7,8),(1,5,6,8),(1,5,7,8),(1,6,7,8),(0,1,3,4),(2,3,4,5),(4,5,6,7),(5,6,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · exact n196 a H e0 e1 e2 e3 e4 e5 he

private def n197 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) (e5: a 4+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(6,7),(5,9),(6,9),(7,9),(8,9)]
    [(1,2,4,5),(1,3,4,5),(0,1,3,4),(2,3,4,5),(3,4,5,6),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,6,7,9),(5,6,7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,e5,he]

private def n191 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  · exact n197 a H e0 e1 e2 e3 e4 he
  · exact n195 a H e0 e1 e2 e3 e4 he
  · exact n192 a H e0 e1 e2 e3 e4 he
  · exact n193 a H e0 e1 e2 e3 e4 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,e4,he]

private def n159 (e0: a 0+a 3=a 1+a 2) (e1: a 6+a 9=a 7+a 8) (e2: a 0+a 4=a 2+a 3) (e3: a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · exact n160 a H e0 e1 e2 e3 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,e0,e1,e2,e3,he]
  · exact n178 a H e0 e1 e2 e3 he
  · exact n191 a H e0 e1 e2 e3 he

end Nodes
theorem cover10 (a : Fin 10 → ℕ) (hs : StrictMono a) (hz : a 0=0)
    (hg : (Finset.univ.image a).gcd id=1) (hl : 15 ≤ a 9)
    (hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q) :
    23 ≤ (restrictedSumset (Finset.univ.image a)).card := by
  by_contra hn
  have hb : (restrictedSumset (Finset.univ.image a)).card < 23 := by omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := adjacent a hs
  have et := third_left a hgl
  have er := third_right a hgr
  have fr := fourth_right a hgr
  have fl := fourth_left a hgl
  rcases fl with fl | fl | fl
  all_goals rcases fr with fr | fr | fr
  all_goals first | omega | exact n0 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n40 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n143 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n159 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega)
end H4Base10

theorem OMA.solution : OMA.R_arxiv_2608_04760_R1_H4_R1_H2_R1.H2 := by
  intro a hs hz hg hl hgl hgr
  exact H4Base10.cover10 a hs hz hg hl hgl hgr
